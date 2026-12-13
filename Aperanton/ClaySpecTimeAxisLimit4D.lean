/-
  Aperanton/ClaySpecTimeAxisLimit4D.lean -- THE LIMIT STATE ON THE ALGEBRA OF THE SMEARED FIELDS,
  AND THE TIME-AXIS DATUM IT CARRIES.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 15
  (staked before this module, commit 80d7423bda).

  Part 1.  The datum of a field state.
    `posAlg`: the polynomials in the symbols of positive time.
    `IsFieldState ev`: a linear functional on the polynomial algebra of the symbols that is
       normalised, positive on squares, invariant under the reflection and under every time
       translation, and reflection positive on `posAlg`.
    `fieldDatum ev h`: the `W4Bridge.TimeAxisDatum` of a field state: the algebra is the
       polynomial algebra of the symbols, the expectation is `ev`.
    `fieldDatum_vacuum_norm`: its Osterwalder–Schrader Hilbert space has a vacuum of norm one
       (the tree's `osVacuum_norm`).
    `fieldDatum_semigroup`: the time translations act on that Hilbert space by a semigroup of
       symmetric contractions that fix the vacuum (the tree's `osSemigroup`).
    `fieldDatum_inner`: the inner product of the vectors of two polynomials of positive time is
       the state at the reflected product.

  Part 2.  The limit.
    `exists_tendsto_of_prodX`: a sequence of additive, homogeneous functionals that converges on
       the monomials converges on every polynomial.
    `linear_ext_prodX`: two linear functionals that agree on the monomials are equal.
    `exists_fieldState`: under the hypotheses of `ClaySpecCompactness4D.
       exists_subseq_euclidean_limit`, there are a strictly increasing `ν` and a field state `ev`
       such that the states of the rungs along `ν` converge to `ev` at every polynomial.
    `exists_timeAxisDatum`: the same, with the Hilbert space of the datum of `ev`: a vacuum of
       norm one, contractions for the time translations, the vacuum fixed.
    `plaqCell_exists_timeAxisDatum`: the hypotheses are met by the plaquette cell field of every
       compact connected simple Lie group at every sequence of couplings.

  What is NOT in this module.  A mass gap on the datum; the real time; the Wightman
  distributions; the rotations; a field whose limit state is not a character.  No term of the
  structure.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClaySpecFieldAlgebra4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.ClaySpecTimeAxisLimit4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecCompactness4D

noncomputable section

/-! ## Part 1. The datum of a field state -/

/-- The symbols of positive time. -/
def posSyms : Set Sym := {x | IsPosSym x}

/-- The polynomials in the symbols of positive time. -/
def posAlg : Subalgebra ℝ (MvPolynomial Sym ℝ) := MvPolynomial.supported ℝ posSyms

/-- **A FIELD STATE**: a linear functional on the polynomial algebra of the symbols that is
normalised, positive on squares, invariant under the reflection and the time translations, and
reflection positive on the polynomials of positive time. -/
structure IsFieldState (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) : Prop where
  one : ev 1 = 1
  sq_nonneg : ∀ a : MvPolynomial Sym ℝ, 0 ≤ ev (a * a)
  refl : ∀ a : MvPolynomial Sym ℝ, ev (MvPolynomial.rename symRefl a) = ev a
  trans : ∀ (t : ℝ) (a : MvPolynomial Sym ℝ),
    ev (MvPolynomial.rename (symShift t) a) = ev a
  rp : ∀ a ∈ posAlg, 0 ≤ ev (MvPolynomial.rename symRefl a * a)

lemma rename_symRefl_symRefl (a : MvPolynomial Sym ℝ) :
    MvPolynomial.rename symRefl (MvPolynomial.rename symRefl a) = a := by
  rw [MvPolynomial.rename_rename]
  have h : symRefl ∘ symRefl = id := funext symRefl_symRefl
  rw [h, MvPolynomial.rename_id]
  rfl

lemma rename_symShift_zero (a : MvPolynomial Sym ℝ) :
    MvPolynomial.rename (symShift 0) a = a := by
  have h : symShift 0 = id := funext symShift_zero
  rw [h, MvPolynomial.rename_id]
  rfl

lemma rename_symShift_add (s t : ℝ) (a : MvPolynomial Sym ℝ) :
    MvPolynomial.rename (symShift (s + t)) a =
      MvPolynomial.rename (symShift s) (MvPolynomial.rename (symShift t) a) := by
  rw [MvPolynomial.rename_rename]
  have h : symShift (s + t) = symShift s ∘ symShift t := funext fun x ↦ symShift_add s t x
  rw [h]

lemma rename_symRefl_symShift (t : ℝ) (a : MvPolynomial Sym ℝ) :
    MvPolynomial.rename symRefl (MvPolynomial.rename (symShift t) a) =
      MvPolynomial.rename (symShift (-t)) (MvPolynomial.rename symRefl a) := by
  rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
  have h : symRefl ∘ symShift t = symShift (-t) ∘ symRefl :=
    funext fun x ↦ symRefl_symShift t x
  rw [h]

lemma rename_symShift_mem_posAlg {t : ℝ} (ht : 0 ≤ t) {a : MvPolynomial Sym ℝ}
    (ha : a ∈ posAlg) : MvPolynomial.rename (symShift t) a ∈ posAlg := by
  classical
  unfold posAlg at ha ⊢
  rw [MvPolynomial.mem_supported] at ha ⊢
  intro y hy
  have hy' := MvPolynomial.vars_rename (symShift t) a hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'
  exact isPosSym_symShift (ha hx) ht

/-- **THE TIME-AXIS DATUM OF A FIELD STATE.** -/
def fieldDatum (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsFieldState ev) :
    Aperanton.W4Bridge.TimeAxisDatum where
  Obs := MvPolynomial Sym ℝ
  ev := ev
  ev_one := h.one
  ev_sq_nonneg := h.sq_nonneg
  refl := MvPolynomial.rename symRefl
  refl_refl := rename_symRefl_symRefl
  ev_refl := h.refl
  trans := fun t ↦ MvPolynomial.rename (symShift t)
  trans_zero := rename_symShift_zero
  trans_add := rename_symShift_add
  ev_trans := h.trans
  refl_trans := rename_symRefl_symShift
  Pos := posAlg
  trans_pos := fun t ht a ha ↦ rename_symShift_mem_posAlg ht ha
  rp := h.rp

/-- The Osterwalder–Schrader Hilbert space of the datum of a field state has a vacuum of norm
one. -/
theorem fieldDatum_vacuum_norm (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsFieldState ev) :
    ‖osVacuum (fieldDatum ev h).toOSData‖ = 1 :=
  osVacuum_norm _

/-- **THE TIME TRANSLATIONS ON THE HILBERT SPACE OF A FIELD STATE**: a semigroup of symmetric
contractions that fix the vacuum (the tree's `osSemigroup` at the datum of the field state). -/
theorem fieldDatum_semigroup (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsFieldState ev) :
    osSemigroup (fieldDatum ev h).toOSData 0 =
        ContinuousLinearMap.id ℝ (OSHilbert (fieldDatum ev h).toOSData) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → osSemigroup (fieldDatum ev h).toOSData (s + t) =
        (osSemigroup (fieldDatum ev h).toOSData s).comp
          (osSemigroup (fieldDatum ev h).toOSData t)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ ψ χ : OSHilbert (fieldDatum ev h).toOSData,
        inner ℝ (osSemigroup (fieldDatum ev h).toOSData t ψ) χ =
          inner ℝ ψ (osSemigroup (fieldDatum ev h).toOSData t χ)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ ψ : OSHilbert (fieldDatum ev h).toOSData,
        ‖osSemigroup (fieldDatum ev h).toOSData t ψ‖ ≤ ‖ψ‖) ∧
      (∀ t : ℝ, 0 ≤ t → osSemigroup (fieldDatum ev h).toOSData t
        (osVacuum (fieldDatum ev h).toOSData) = osVacuum (fieldDatum ev h).toOSData) :=
  ⟨osSemigroup_zero _, fun s t hs ht ↦ osSemigroup_add _ hs ht,
    fun t ht ψ χ ↦ osSemigroup_symm _ ht ψ χ, fun t ht ψ ↦ osSemigroup_norm_le _ ht ψ,
    fun t ht ↦ osSemigroup_vacuum _ ht⟩

/-- The inner product of two vectors of the polynomials of positive time is the state at the
reflected product. -/
theorem fieldDatum_inner (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsFieldState ev)
    (a b : posAlg) :
    inner ℝ (osEmbed (fieldDatum ev h).toOSData a) (osEmbed (fieldDatum ev h).toOSData b) =
      ev (MvPolynomial.rename symRefl (a : MvPolynomial Sym ℝ) * (b : MvPolynomial Sym ℝ)) :=
  osEmbed_inner (fieldDatum ev h).toOSData a b

/-! ## Part 2. The limit -/

/-- A finite family of symbols has a common radius of support. -/
lemma exists_common_radius {n : ℕ} (x : Fin n → Sym) :
    ∃ R : ℝ, 0 < R ∧ ∀ (k : Fin n) (v : Spacetime4), (x k).1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 := by
  choose Rk hRk hk using fun k : Fin n ↦ (x k).2.2
  have hsum : 0 ≤ ∑ k : Fin n, Rk k := Finset.sum_nonneg fun k _ ↦ (hRk k).le
  refine ⟨1 + ∑ k : Fin n, Rk k, by linarith, fun k v hv ↦ ?_⟩
  have h1 := hk k v hv
  have h2 : Rk k ≤ 1 + ∑ k : Fin n, Rk k := by
    have h3 := Finset.single_le_sum (f := Rk) (fun i _ ↦ (hRk i).le) (Finset.mem_univ k)
    linarith
  calc euclidNormSq4 v ≤ Rk k ^ 2 := h1
    _ ≤ (1 + ∑ k : Fin n, Rk k) ^ 2 := pow_le_pow_left₀ (hRk k).le h2 2

lemma mul_X_mul_prod (p : MvPolynomial Sym ℝ) (y : Sym) {n : ℕ} (x : Fin n → Sym) :
    p * MvPolynomial.X y * ∏ k : Fin n, MvPolynomial.X (x k) =
      p * ∏ k : Fin (n + 1), MvPolynomial.X ((Fin.cons y x : Fin (n + 1) → Sym) k) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- **TWO LINEAR FUNCTIONALS THAT AGREE ON THE MONOMIALS ARE EQUAL.** -/
theorem linear_ext_prodX (F F' : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ)
    (h : ∀ (n : ℕ) (x : Fin n → Sym),
      F (∏ k : Fin n, MvPolynomial.X (x k)) = F' (∏ k : Fin n, MvPolynomial.X (x k))) :
    F = F' := by
  have key : ∀ p : MvPolynomial Sym ℝ, ∀ (n : ℕ) (x : Fin n → Sym),
      F (p * ∏ k : Fin n, MvPolynomial.X (x k)) =
        F' (p * ∏ k : Fin n, MvPolynomial.X (x k)) := by
    intro p
    refine MvPolynomial.induction_on
      (motive := fun p ↦ ∀ (n : ℕ) (x : Fin n → Sym),
        F (p * ∏ k : Fin n, MvPolynomial.X (x k)) =
          F' (p * ∏ k : Fin n, MvPolynomial.X (x k))) p ?_ ?_ ?_
    · intro c n x
      rw [← MvPolynomial.smul_eq_C_mul, map_smul, map_smul, h n x]
    · intro p q hp hq n x
      rw [add_mul, map_add, map_add, hp n x, hq n x]
    · intro p y hp n x
      rw [mul_X_mul_prod, hp (n + 1) (Fin.cons y x)]
  refine LinearMap.ext fun p ↦ ?_
  have h0 := key p 0 Fin.elim0
  simpa using h0

/-- **A SEQUENCE OF ADDITIVE, HOMOGENEOUS FUNCTIONALS THAT CONVERGES ON THE MONOMIALS CONVERGES ON
EVERY POLYNOMIAL.** -/
theorem exists_tendsto_of_prodX (E : ℕ → MvPolynomial Sym ℝ → ℝ)
    (hadd : ∀ (k : ℕ) (p q : MvPolynomial Sym ℝ), E k (p + q) = E k p + E k q)
    (hsmul : ∀ (k : ℕ) (c : ℝ) (p : MvPolynomial Sym ℝ), E k (c • p) = c * E k p)
    (hmono : ∀ (n : ℕ) (x : Fin n → Sym), ∃ L : ℝ,
      Tendsto (fun k : ℕ ↦ E k (∏ i : Fin n, MvPolynomial.X (x i))) atTop (𝓝 L))
    (p : MvPolynomial Sym ℝ) :
    ∃ L : ℝ, Tendsto (fun k : ℕ ↦ E k p) atTop (𝓝 L) := by
  have key : ∀ p : MvPolynomial Sym ℝ, ∀ (n : ℕ) (x : Fin n → Sym), ∃ L : ℝ,
      Tendsto (fun k : ℕ ↦ E k (p * ∏ i : Fin n, MvPolynomial.X (x i))) atTop (𝓝 L) := by
    intro p
    refine MvPolynomial.induction_on
      (motive := fun p ↦ ∀ (n : ℕ) (x : Fin n → Sym), ∃ L : ℝ,
        Tendsto (fun k : ℕ ↦ E k (p * ∏ i : Fin n, MvPolynomial.X (x i))) atTop (𝓝 L))
      p ?_ ?_ ?_
    · intro c n x
      obtain ⟨L, hL⟩ := hmono n x
      refine ⟨c * L, (hL.const_mul c).congr fun k ↦ ?_⟩
      rw [← MvPolynomial.smul_eq_C_mul, hsmul]
    · intro p q hp hq n x
      obtain ⟨L₁, h₁⟩ := hp n x
      obtain ⟨L₂, h₂⟩ := hq n x
      refine ⟨L₁ + L₂, (h₁.add h₂).congr fun k ↦ ?_⟩
      rw [add_mul, hadd]
    · intro p y hp n x
      obtain ⟨L, hL⟩ := hp (n + 1) (Fin.cons y x)
      refine ⟨L, hL.congr fun k ↦ ?_⟩
      rw [mul_X_mul_prod]
  obtain ⟨L, hL⟩ := key p 0 Fin.elim0
  refine ⟨L, hL.congr fun k ↦ ?_⟩
  simp

section Limit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE LIMIT STATE.**  Under the hypotheses of `exists_subseq_euclidean_limit` there are a
strictly increasing `ν` and a field state `ev` such that the states of the rungs along `ν`
converge to `ev` at every polynomial in the symbols. -/
theorem exists_fieldState
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (r_loc : ℕ → ℕ)
    (hr : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hloc : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hcov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (hcell : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (cellRefl0 x) U = φ_lat m x (reflLinkConfig0 U))
    (B : ℝ) (hB : 1 ≤ B)
    (hC : ∀ (n m : ℕ) (x : SpacetimeN n),
      |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x| ≤ B ^ n) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ, IsFieldState ev ∧
      ∀ p : MvPolynomial Sym ℝ,
        Tendsto (fun k : ℕ ↦ rungEv (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) s
          (β_lat (ν k)) p) atTop (𝓝 (ev p)) := by
  classical
  obtain ⟨ν, hν, S, hconv, _hzero, _htemp, hshift, _hperm, _hrp2⟩ :=
    exists_subseq_euclidean_limit N_lat hN_even a_lat ha_pos ha_zero hIR β_lat hs hs_conj hs_inv
      φ_lat r_loc hr hloc hcont hcov hcell B hB hC
  -- the states of the rungs along the subsequence
  obtain ⟨E, hE⟩ : ∃ E : ℕ → MvPolynomial Sym ℝ → ℝ, E = fun k p ↦
      rungEv (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) s (β_lat (ν k)) p := ⟨_, rfl⟩
  have hEadd : ∀ (k : ℕ) (p q : MvPolynomial Sym ℝ), E k (p + q) = E k p + E k q := by
    intro k p q
    rw [hE]
    exact rungEv_add hs (β_lat (ν k)) (hcont (ν k)) p q
  have hEsmul : ∀ (k : ℕ) (c : ℝ) (p : MvPolynomial Sym ℝ), E k (c • p) = c * E k p := by
    intro k c p
    rw [hE]
    exact rungEv_smul s (β_lat (ν k)) c p
  -- the monomials
  have hEprod : ∀ (n : ℕ) (x : Fin n → Sym) (R : ℝ) (hR : 0 < R)
      (hf : ∀ k : Fin n, ∀ v : Spacetime4, (x k).1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
      Tendsto (fun k : ℕ ↦ E k (∏ i : Fin n, MvPolynomial.X (x i))) atTop
        (𝓝 (S n (schwartzProdOfCpt n R (fun i ↦ (x i).1) hR hf)).re) := by
    intro n x R hR hf
    have h := (Complex.continuous_re.tendsto _).comp (hconv n
      (schwartzProdOfCpt n R (fun i ↦ (x i).1) hR hf))
    refine h.congr fun k ↦ ?_
    rw [hE]
    show (latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n
      (schwartzProdOfCpt n R (fun i ↦ (x i).1) hR hf)).re = _
    rw [← rungEv_prod_X hs (β_lat (ν k)) (hcont (ν k)) n x R hR hf, Complex.ofReal_re]
  have hmono : ∀ (n : ℕ) (x : Fin n → Sym), ∃ L : ℝ,
      Tendsto (fun k : ℕ ↦ E k (∏ i : Fin n, MvPolynomial.X (x i))) atTop (𝓝 L) := by
    intro n x
    obtain ⟨R, hR, hf⟩ := exists_common_radius x
    exact ⟨_, hEprod n x R hR hf⟩
  -- the limit at every polynomial
  have hex := exists_tendsto_of_prodX E hEadd hEsmul hmono
  choose evf hevf using hex
  -- the limit is linear
  let ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ :=
    { toFun := evf
      map_add' := fun p q ↦ by
        refine tendsto_nhds_unique (hevf (p + q)) (((hevf p).add (hevf q)).congr fun k ↦ ?_)
        rw [hEadd]
      map_smul' := fun c p ↦ by
        refine tendsto_nhds_unique (hevf (c • p)) (((hevf p).const_mul c).congr fun k ↦ ?_)
        rw [hEsmul] }
  have hev : ∀ p : MvPolynomial Sym ℝ, Tendsto (fun k : ℕ ↦ E k p) atTop (𝓝 (ev p)) := hevf
  have hev_prod : ∀ (n : ℕ) (x : Fin n → Sym) (R : ℝ) (hR : 0 < R)
      (hf : ∀ k : Fin n, ∀ v : Spacetime4, (x k).1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
      ev (∏ i : Fin n, MvPolynomial.X (x i)) =
        (S n (schwartzProdOfCpt n R (fun i ↦ (x i).1) hR hf)).re :=
    fun n x R hR hf ↦ tendsto_nhds_unique (hev _) (hEprod n x R hR hf)
  refine ⟨ν, hν, ev, ⟨?_, ?_, ?_, ?_, ?_⟩, fun p ↦ ?_⟩
  · -- normalised
    refine tendsto_nhds_unique (hev 1) ?_
    have h1 : (fun k : ℕ ↦ E k 1) = fun _ ↦ (1 : ℝ) := by
      funext k
      rw [hE]
      exact rungEv_one hs (β_lat (ν k))
    rw [h1]
    exact tendsto_const_nhds
  · -- positive on squares
    intro p
    refine ge_of_tendsto' (hev (p * p)) fun k ↦ ?_
    rw [hE]
    exact rungEv_mul_self_nonneg hs (β_lat (ν k)) p
  · -- invariant under the reflection
    intro p
    refine tendsto_nhds_unique (hev (MvPolynomial.rename symRefl p))
      ((hev p).congr fun k ↦ ?_)
    rw [hE]
    exact (rungEv_refl hs_conj hs_inv (β_lat (ν k)) (ha_pos (ν k)) (hcell (ν k)) p).symm
  · -- invariant under the time translations
    intro t p
    have hlin : ev.comp (MvPolynomial.rename (symShift t)).toLinearMap = ev := by
      refine linear_ext_prodX _ _ fun n x ↦ ?_
      show ev (MvPolynomial.rename (symShift t) (∏ k : Fin n, MvPolynomial.X (x k))) =
        ev (∏ k : Fin n, MvPolynomial.X (x k))
      obtain ⟨R, hR, hf⟩ := exists_common_radius x
      obtain ⟨R', hR', hf'⟩ := exists_common_radius (fun k ↦ symShift t (x k))
      have hren : MvPolynomial.rename (symShift t)
            (∏ k : Fin n, (MvPolynomial.X (x k) : MvPolynomial Sym ℝ)) =
          ∏ k : Fin n, (MvPolynomial.X (symShift t (x k)) : MvPolynomial Sym ℝ) := by
        rw [map_prod]
        exact Finset.prod_congr rfl fun k _ ↦ MvPolynomial.rename_X _ _
      rw [hren, hev_prod n (fun k ↦ symShift t (x k)) R' hR' hf', hev_prod n x R hR hf]
      have hfun : schwartzProdOfCpt n R' (fun i ↦ (symShift t (x i)).1) hR' hf' =
          schwartzShiftN n (timeVec t) (schwartzProdOfCpt n R (fun i ↦ (x i).1) hR hf) :=
        SchwartzMap.ext fun v ↦ rfl
      rw [hfun, hshift]
    have h := congrArg (fun F : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ ↦ F p) hlin
    exact h
  · -- reflection positive on the polynomials of positive time
    intro p hp
    unfold posAlg at hp
    rw [MvPolynomial.supported_eq_range_rename] at hp
    obtain ⟨q₀, rfl⟩ := hp
    obtain ⟨K, g, _, q, rfl⟩ := MvPolynomial.exists_fin_rename q₀
    obtain ⟨x, hx⟩ : ∃ x : Fin K → Sym, x = fun k ↦ ((g k : posSyms) : Sym) := ⟨_, rfl⟩
    have hpx : (MvPolynomial.rename ((↑) : posSyms → Sym)) (MvPolynomial.rename g q) =
        MvPolynomial.rename x q := by
      rw [MvPolynomial.rename_rename, hx]
      rfl
    show 0 ≤ ev (MvPolynomial.rename symRefl
      ((MvPolynomial.rename ((↑) : posSyms → Sym)) (MvPolynomial.rename g q)) *
      (MvPolynomial.rename ((↑) : posSyms → Sym)) (MvPolynomial.rename g q))
    rw [hpx]
    obtain ⟨R, hR, hbdd⟩ := exists_common_radius x
    have hposx : ∀ k : Fin K, IsPosSym (x k) := fun k ↦ by
      rw [hx]
      exact (g k).2
    choose tk htk hkpos using hposx
    have hsum : 0 ≤ ∑ k : Fin K, (tk k)⁻¹ :=
      Finset.sum_nonneg fun k _ ↦ (inv_pos.mpr (htk k)).le
    obtain ⟨t₀, ht₀def⟩ : ∃ t₀ : ℝ, t₀ = (1 + ∑ k : Fin K, (tk k)⁻¹)⁻¹ := ⟨_, rfl⟩
    have hden : 0 < 1 + ∑ k : Fin K, (tk k)⁻¹ := by linarith
    have ht₀ : 0 < t₀ := by
      rw [ht₀def]
      exact inv_pos.mpr hden
    have ht₀le : ∀ k : Fin K, t₀ ≤ tk k := by
      intro k
      rw [ht₀def]
      have h1 : (tk k)⁻¹ ≤ 1 + ∑ k : Fin K, (tk k)⁻¹ := by
        have h3 := Finset.single_le_sum (f := fun k : Fin K ↦ (tk k)⁻¹)
          (fun i _ ↦ (inv_pos.mpr (htk i)).le) (Finset.mem_univ k)
        linarith
      have h2 := inv_anti₀ (inv_pos.mpr (htk k)) h1
      rwa [inv_inv] at h2
    have hev1 : ∀ᶠ k : ℕ in atTop, (r_loc (ν k) : ℝ) * a_lat (ν k) ≤ t₀ :=
      (hr.comp hν.tendsto_atTop).eventually (eventually_le_nhds ht₀)
    have hev2 : ∀ᶠ k : ℕ in atTop, (r_loc (ν k) : ℝ) * a_lat (ν k) < 1 :=
      (hr.comp hν.tendsto_atTop).eventually (eventually_lt_nhds one_pos)
    have hev3 : ∀ᶠ k : ℕ in atTop, 2 * (R + 1) < (N_lat (ν k) : ℝ) * a_lat (ν k) :=
      (hIR.comp hν.tendsto_atTop).eventually (eventually_gt_atTop _)
    refine ge_of_tendsto (hev _) ?_
    filter_upwards [hev1, hev2, hev3] with k h1 h2 h3
    have hN0 : cube4 (N_lat (ν k)) 0 = 2 * (N_lat (ν k) / 2) :=
      (Nat.two_mul_div_two_of_even (hN_even (ν k))).symm
    have hcast : (N_lat (ν k) : ℝ) = 2 * ((N_lat (ν k) / 2 : ℕ) : ℝ) := by
      have h := Nat.two_mul_div_two_of_even (hN_even (ν k))
      exact_mod_cast h.symm
    have hhigh : R + (r_loc (ν k) : ℝ) * a_lat (ν k) <
        ((N_lat (ν k) / 2 : ℕ) : ℝ) * a_lat (ν k) := by
      rw [hcast] at h3
      linarith
    rw [hE]
    exact rungEv_refl_mul_self_nonneg hN0 hs hs_conj hs_inv (β_lat (ν k)) (ha_pos (ν k))
      (hcont (ν k)) (r_loc (ν k)) (hloc (ν k)) (hcell (ν k)) x hR hbdd
      (fun k' v hv ↦ (ht₀le k').trans (hkpos k' v hv)) h1 hhigh q
  · -- the convergence
    have h := hev p
    rw [hE] at h
    exact h

/-- **THE TIME-AXIS DATUM FROM THE LATTICE.**  Under the hypotheses of `exists_fieldState` there
are a strictly increasing `ν` and a field state `ev`, the limit of the states of the rungs along
`ν` at every polynomial, whose time-axis datum carries a Hilbert space with a vacuum of norm one
and a semigroup of contractions, the time translations, that fix the vacuum. -/
theorem exists_timeAxisDatum
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (r_loc : ℕ → ℕ)
    (hr : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hloc : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hcov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (hcell : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (cellRefl0 x) U = φ_lat m x (reflLinkConfig0 U))
    (B : ℝ) (hB : 1 ≤ B)
    (hC : ∀ (n m : ℕ) (x : SpacetimeN n),
      |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x| ≤ B ^ n) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsFieldState ev),
      (∀ p : MvPolynomial Sym ℝ,
        Tendsto (fun k : ℕ ↦ rungEv (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) s
          (β_lat (ν k)) p) atTop (𝓝 ((fieldDatum ev h).ev p))) ∧
      ‖osVacuum (fieldDatum ev h).toOSData‖ = 1 ∧
      (∀ t : ℝ, 0 ≤ t → ∀ ψ : OSHilbert (fieldDatum ev h).toOSData,
        ‖osSemigroup (fieldDatum ev h).toOSData t ψ‖ ≤ ‖ψ‖) ∧
      (∀ t : ℝ, 0 ≤ t → osSemigroup (fieldDatum ev h).toOSData t
        (osVacuum (fieldDatum ev h).toOSData) = osVacuum (fieldDatum ev h).toOSData) := by
  obtain ⟨ν, hν, ev, h, hconv⟩ := exists_fieldState N_lat hN_even a_lat ha_pos ha_zero hIR β_lat
    hs hs_conj hs_inv φ_lat r_loc hr hloc hcont hcov hcell B hB hC
  exact ⟨ν, hν, ev, h, hconv, fieldDatum_vacuum_norm ev h,
    fun t ht ψ ↦ osSemigroup_norm_le _ ht ψ, fun t ht ↦ osSemigroup_vacuum _ ht⟩

/-- **THE HYPOTHESES ARE MET BY THE PLAQUETTE CELL FIELD** of every compact connected simple Lie
group, at every sequence of couplings: the time-axis datum of the limit of its rungs exists. -/
theorem plaqCell_exists_timeAxisDatum
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsFieldState ev),
      (∀ p : MvPolynomial Sym ℝ,
        Tendsto (fun k : ℕ ↦ rungEv (cube4 (N_lat (ν k))) (a_lat (ν k))
          (fun x U ↦ plaqCellField L.carrier.wilsonPlaq x U) L.carrier.wilsonPlaq
          (β_lat (ν k)) p) atTop (𝓝 ((fieldDatum ev h).ev p))) ∧
      ‖osVacuum (fieldDatum ev h).toOSData‖ = 1 ∧
      (∀ t : ℝ, 0 ≤ t → ∀ ψ : OSHilbert (fieldDatum ev h).toOSData,
        ‖osSemigroup (fieldDatum ev h).toOSData t ψ‖ ≤ ‖ψ‖) ∧
      (∀ t : ℝ, 0 ≤ t → osSemigroup (fieldDatum ev h).toOSData t
        (osVacuum (fieldDatum ev h).toOSData) = osVacuum (fieldDatum ev h).toOSData) := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have habs : ∀ u : G, |L.carrier.wilsonPlaq u| ≤ L.carrier.wilsonPlaq 1 :=
    abs_wilsonPlaq_le L.carrier
  have hs1 : 0 < L.carrier.wilsonPlaq 1 := wilsonPlaq_one_pos L.carrier
  have hr : Tendsto (fun m : ℕ ↦ (((fun _ : ℕ ↦ (1 : ℕ)) m : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    simpa using ha_zero
  exact exists_timeAxisDatum N_lat hN_even a_lat ha_pos ha_zero hIR β_lat hs
    L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv
    (fun m x U ↦ plaqCellField L.carrier.wilsonPlaq x U)
    (fun _ ↦ 1) hr
    (fun m x U V h ↦ plaqCellField_local _ x U V h)
    (fun m x ↦ continuous_plaqCellField hs x)
    (fun m x v U ↦ plaqCellField_shift _ x v U)
    (fun m x U ↦ plaqCellField_cellRefl0 _
      L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv x U)
    1 le_rfl
    (fun n m x ↦ Aperanton.RungSchwingerLimit.abs_siteCorr_le_pow hs (β_lat m)
      (cube4 (N_lat m)) (a_lat m) _
      (fun y U ↦ Aperanton.ClaySpecLatticeVariance4D.abs_plaqCellField_le_one habs hs1 y U)
      n x)

end Limit

end

end Aperanton.ClaySpecTimeAxisLimit4D

#print axioms Aperanton.ClaySpecTimeAxisLimit4D.fieldDatum
#print axioms Aperanton.ClaySpecTimeAxisLimit4D.fieldDatum_vacuum_norm
#print axioms Aperanton.ClaySpecTimeAxisLimit4D.linear_ext_prodX
#print axioms Aperanton.ClaySpecTimeAxisLimit4D.exists_tendsto_of_prodX
#print axioms Aperanton.ClaySpecTimeAxisLimit4D.exists_fieldState
#print axioms Aperanton.ClaySpecTimeAxisLimit4D.fieldDatum_semigroup
#print axioms Aperanton.ClaySpecTimeAxisLimit4D.fieldDatum_inner
#print axioms Aperanton.ClaySpecTimeAxisLimit4D.exists_timeAxisDatum
#print axioms Aperanton.ClaySpecTimeAxisLimit4D.plaqCell_exists_timeAxisDatum
