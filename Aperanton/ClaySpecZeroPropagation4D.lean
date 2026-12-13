/-
  Aperanton/ClaySpecZeroPropagation4D.lean -- ON A RUNG, A CONNECTED REFLECTED CORRELATION THAT IS
  POSITIVE ONE LATTICE STEP UP IS POSITIVE AT EVERY HEIGHT.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 20
  (staked before this module, commit d3d85a373c).

  On a rung (a torus with `N 0 = 2n`, a spacing `a > 0`, any coupling), for a continuous local
  covariant site field that reads the cell.  `conn p q = E(refl p · q) − E(p) E(q)` is the
  connected reflected form of the state `E` of the rung on the polynomials in the symbols.

  Part 1.  A sequence.
    `zero_at_two_of_zero`: if `g(i + j)² ≤ g(2i) g(2j)` for `i, j ≤ J`, then `g(2k) = 0` for one
       `1 ≤ k ≤ J` gives `g(2) = 0`.
    `zero_of_zero_at_two`: the converse, `g(2) = 0` gives `g(m) = 0` for every `1 ≤ m < 2J`.

  Part 2.  The state of a rung and the lattice translations of the time.
    `rungEvL`: the state as a linear functional.
    `rungEv_shift_lattice`, `rungEv_shift_nat`: `E(τ^j p) = E(p)` (lane B3's
       `latticeSchwinger_shift_lattice` on the monomials).

  Part 3.  The polynomials that fit, and the Cauchy–Schwarz inequality.
    `boxAlg t₀ R`: the polynomials in the symbols supported in `t₀ ≤ v₀`, `|v| ≤ R`.
    `rungEv_rp_of_mem`: reflection positivity on `boxAlg t₀ R` when `r a ≤ t₀`, `R + r a < n a`.
    `refl_form_sq_le`: `E(refl p · q)² ≤ E(refl p · p) E(refl q · q)` there.
    `conn_self_nonneg`, `conn_sq_le`: the same for the connected form.

  Part 4.  The heights.
    `rename_symShift_mem_boxAlg`: a translation upward by `t ≥ 0` maps `boxAlg t₀ R` into
       `boxAlg t₀ (R + t)`.
    `conn_shift_shift`: `conn(τ^i p, τ^j p) = conn(p, τ^{i+j} p)`.
    `conn_shift_eq_zero_imp`: `conn(τ^k p, τ^k p) = 0` for one `1 ≤ k ≤ J` gives
       `conn(τ p, τ p) = 0`.
    `conn_shift_pos_of_pos`: `0 < conn(τ p, τ p)` gives `0 < conn(τ^k p, τ^k p)` for every
       `1 ≤ k ≤ J`.
    `conn_shift_eq_zero_of_one`, `conn_shift_pos_iff`: the converse, and the equivalence for
       `1 ≤ k < J`.  The one-step inequality is therefore not weaker than the inequality at any
       height: it is the same statement at a fixed size.

  Part 5.  The lattice variance functional of `ClaySpecLatticeVariance4D`.
    `latVar_eq_conn`: at a symbol `y`, `latVar` is `conn (X y) (X y)`.
    `latVar_shift_pos_of_pos`: if `latVar` is positive at `y` translated one lattice step upward,
       it is positive at `y` translated `k` steps upward, `1 ≤ k ≤ J`.

  What is NOT in this module.  The inequality `0 < conn(τ p, τ p)` for any field, any coupling,
  any polynomial.  Nothing uniform in the rung.  No term of the structure.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClaySpecExcitedCriterion4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.ClaySpecZeroPropagation4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecTimeAxisLimit4D

noncomputable section

/-! ## Part 1. A sequence -/

/-- A sequence with `g(i + j)² ≤ g(2i) g(2j)`: a zero at one even index `2k ≥ 2` forces a zero at
`2`. -/
theorem zero_at_two_of_zero {J : ℕ} (g : ℕ → ℝ)
    (hcs : ∀ i j : ℕ, i ≤ J → j ≤ J → g (i + j) ^ 2 ≤ g (2 * i) * g (2 * j)) :
    ∀ k : ℕ, 1 ≤ k → k ≤ J → g (2 * k) = 0 → g 2 = 0 := by
  intro k
  induction k with
  | zero =>
    intro h
    exact absurd h (by norm_num)
  | succ k ih =>
    intro _ hkJ hz
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      simpa using hz
    · have h := hcs (k - 1) (k + 1) (by omega) hkJ
      have he : k - 1 + (k + 1) = 2 * k := by omega
      rw [he, hz, mul_zero] at h
      have h0 : g (2 * k) = 0 :=
        (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
      exact ih hkpos (by omega) h0

/-- The converse: a zero at `2` forces a zero at every index `1 ≤ m < 2J`. -/
theorem zero_of_zero_at_two {J : ℕ} (g : ℕ → ℝ)
    (hcs : ∀ i j : ℕ, i ≤ J → j ≤ J → g (i + j) ^ 2 ≤ g (2 * i) * g (2 * j))
    (h2 : g 2 = 0) : ∀ m : ℕ, 1 ≤ m → m < 2 * J → g m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm1 hmJ
    by_cases hm : m ≤ J + 1
    · have h := hcs 1 (m - 1) (by omega) (by omega)
      have he : 1 + (m - 1) = m := by omega
      have h21 : g (2 * 1) = 0 := h2
      rw [he, h21, zero_mul] at h
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))
    · have hz := ih (2 * (m - J)) (by omega) (by omega) (by omega)
      have h := hcs (m - J) J (by omega) le_rfl
      have he : m - J + J = m := by omega
      rw [he, hz, zero_mul] at h
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))

/-! ## Part 2. The state of a rung and the lattice translations of the time -/

section Rung

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ}
  {φ : Site4D N → (Link4D N → G) → ℝ} {s : G → ℝ}

/-- The state of a rung as a linear functional on the polynomials in the symbols. -/
def rungEvL (hs : Continuous s) (β : ℝ) (hcont : ∀ x, Continuous (φ x)) :
    MvPolynomial Sym ℝ →ₗ[ℝ] ℝ where
  toFun := rungEv N a φ s β
  map_add' := rungEv_add hs β hcont
  map_smul' c p := by
    rw [rungEv_smul]
    rfl

lemma rungEvL_apply (hs : Continuous s) (β : ℝ) (hcont : ∀ x, Continuous (φ x))
    (p : MvPolynomial Sym ℝ) :
    rungEvL (N := N) (a := a) hs β hcont p = rungEv N a φ s β p := rfl

/-- **THE STATE OF A RUNG IS INVARIANT UNDER THE LATTICE TRANSLATIONS OF THE TIME.** -/
theorem rungEv_shift_lattice (hs : Continuous s) (β : ℝ) (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (j : ℤ) (p : MvPolynomial Sym ℝ) :
    rungEv N a φ s β (MvPolynomial.rename (symShift (a * (j : ℝ))) p) =
      rungEv N a φ s β p := by
  have hlin : (rungEvL (N := N) (a := a) hs β hcont).comp
      (MvPolynomial.rename (symShift (a * (j : ℝ)))).toLinearMap =
      rungEvL (N := N) (a := a) hs β hcont := by
    refine linear_ext_prodX _ _ fun n x ↦ ?_
    show rungEv N a φ s β (MvPolynomial.rename (symShift (a * (j : ℝ)))
        (∏ k : Fin n, MvPolynomial.X (x k))) =
      rungEv N a φ s β (∏ k : Fin n, MvPolynomial.X (x k))
    obtain ⟨R, hR, hf⟩ := exists_common_radius x
    obtain ⟨R', hR', hf'⟩ := exists_common_radius (fun k ↦ symShift (a * (j : ℝ)) (x k))
    have hren : MvPolynomial.rename (symShift (a * (j : ℝ)))
          (∏ k : Fin n, (MvPolynomial.X (x k) : MvPolynomial Sym ℝ)) =
        ∏ k : Fin n, (MvPolynomial.X (symShift (a * (j : ℝ)) (x k)) : MvPolynomial Sym ℝ) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun k _ ↦ MvPolynomial.rename_X _ _
    rw [hren]
    apply Complex.ofReal_injective
    rw [rungEv_prod_X hs β hcont n (fun k ↦ symShift (a * (j : ℝ)) (x k)) R' hR' hf',
      rungEv_prod_X hs β hcont n x R hR hf]
    have hfun : schwartzProdOfCpt n R' (fun i ↦ (symShift (a * (j : ℝ)) (x i)).1) hR' hf' =
        schwartzShiftN n (timeVec (a * (j : ℝ)))
          (schwartzProdOfCpt n R (fun i ↦ (x i).1) hR hf) :=
      SchwartzMap.ext fun v ↦ rfl
    have hvec : timeVec (a * (j : ℝ)) =
        fun μ : Fin 4 ↦ a * (((if μ = 0 then j else 0 : ℤ) : ℤ) : ℝ) := by
      funext μ
      by_cases hμ : μ = 0
      · simp [timeVec, hμ]
      · simp [timeVec, hμ]
    rw [hfun, hvec]
    exact Aperanton.RungSchwingerLimit.latticeSchwinger_shift_lattice s β N φ hcov n (fun μ : Fin 4 ↦ if μ = 0 then j else 0)
      _
  exact congrArg (fun F : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ ↦ F p) hlin

theorem rungEv_shift_nat (hs : Continuous s) (β : ℝ) (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (j : ℕ) (p : MvPolynomial Sym ℝ) :
    rungEv N a φ s β (MvPolynomial.rename (symShift (a * (j : ℝ))) p) =
      rungEv N a φ s β p := by
  have h := rungEv_shift_lattice (N := N) (a := a) hs β hcont hcov (j : ℤ) p
  rwa [Int.cast_natCast] at h

/-! ## Part 3. The polynomials that fit, and the Cauchy–Schwarz inequality -/

/-- The symbols supported in `t₀ ≤ v₀`, `|v| ≤ R`. -/
def boxSyms (t₀ R : ℝ) : Set Sym :=
  {x | (∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0) ∧
    ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2}

/-- The polynomials in the symbols supported in `t₀ ≤ v₀`, `|v| ≤ R`. -/
def boxAlg (t₀ R : ℝ) : Subalgebra ℝ (MvPolynomial Sym ℝ) :=
  MvPolynomial.supported ℝ (boxSyms t₀ R)

lemma C_mem_boxAlg (t₀ R c : ℝ) : MvPolynomial.C c ∈ boxAlg t₀ R := by
  have h := (boxAlg t₀ R).algebraMap_mem c
  rwa [MvPolynomial.algebraMap_eq] at h

lemma boxAlg_mono {t₀ R R' : ℝ} (hR0 : 0 ≤ R) (h : R ≤ R') : boxAlg t₀ R ≤ boxAlg t₀ R' := by
  refine MvPolynomial.supported_mono fun x hx ↦ ⟨hx.1, fun v hv ↦ ?_⟩
  exact (hx.2 v hv).trans (pow_le_pow_left₀ hR0 h 2)

/-- **REFLECTION POSITIVITY ON THE POLYNOMIALS THAT FIT.** -/
theorem rungEv_rp_of_mem {n : ℕ} (hN0 : N 0 = 2 * n)
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (ha : 0 < a)
    (hcont : ∀ x, Continuous (φ x)) (r : ℕ)
    (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀) (hhigh : R + (r : ℝ) * a < (n : ℝ) * a)
    {q : MvPolynomial Sym ℝ} (hq : q ∈ boxAlg t₀ R) :
    0 ≤ rungEv N a φ s β (MvPolynomial.rename symRefl q * q) := by
  classical
  unfold boxAlg at hq
  rw [MvPolynomial.supported_eq_range_rename] at hq
  obtain ⟨q₀, rfl⟩ := hq
  obtain ⟨K, g, _, q, rfl⟩ := MvPolynomial.exists_fin_rename q₀
  have hpx : (MvPolynomial.rename ((↑) : boxSyms t₀ R → Sym)) (MvPolynomial.rename g q) =
      MvPolynomial.rename (fun k : Fin K ↦ ((g k : boxSyms t₀ R) : Sym)) q := by
    rw [MvPolynomial.rename_rename]
    rfl
  show 0 ≤ rungEv N a φ s β (MvPolynomial.rename symRefl
    ((MvPolynomial.rename ((↑) : boxSyms t₀ R → Sym)) (MvPolynomial.rename g q)) *
    (MvPolynomial.rename ((↑) : boxSyms t₀ R → Sym)) (MvPolynomial.rename g q))
  rw [hpx]
  exact rungEv_refl_mul_self_nonneg hN0 hs hs_conj hs_inv β ha hcont r hloc hcell
    (fun k : Fin K ↦ ((g k : boxSyms t₀ R) : Sym)) hR (fun k v hv ↦ (g k).2.2 v hv)
    (fun k v hv ↦ (g k).2.1 v hv) hlow hhigh q

/-- The reflected form is symmetric. -/
lemma rungEv_refl_mul_comm (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (ha : 0 < a)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (p q : MvPolynomial Sym ℝ) :
    rungEv N a φ s β (MvPolynomial.rename symRefl p * q) =
      rungEv N a φ s β (MvPolynomial.rename symRefl q * p) := by
  have h := rungEv_refl hs_conj hs_inv β ha hcell (MvPolynomial.rename symRefl p * q)
  rw [map_mul, rename_symRefl_symRefl, mul_comm p (MvPolynomial.rename symRefl q)] at h
  exact h.symm

/-- **THE CAUCHY–SCHWARZ INEQUALITY OF THE REFLECTED FORM** on the polynomials that fit. -/
theorem refl_form_sq_le {n : ℕ} (hN0 : N 0 = 2 * n)
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (ha : 0 < a)
    (hcont : ∀ x, Continuous (φ x)) (r : ℕ)
    (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀) (hhigh : R + (r : ℝ) * a < (n : ℝ) * a)
    {p q : MvPolynomial Sym ℝ} (hp : p ∈ boxAlg t₀ R) (hq : q ∈ boxAlg t₀ R) :
    rungEv N a φ s β (MvPolynomial.rename symRefl p * q) ^ 2 ≤
      rungEv N a φ s β (MvPolynomial.rename symRefl p * p) *
        rungEv N a φ s β (MvPolynomial.rename symRefl q * q) := by
  have hquad : ∀ c : ℝ, 0 ≤ rungEv N a φ s β (MvPolynomial.rename symRefl q * q) * (c * c) +
      (2 * rungEv N a φ s β (MvPolynomial.rename symRefl p * q)) * c +
      rungEv N a φ s β (MvPolynomial.rename symRefl p * p) := by
    intro c
    have hmem : p + c • q ∈ boxAlg t₀ R :=
      (boxAlg t₀ R).add_mem hp ((boxAlg t₀ R).smul_mem hq c)
    have h := rungEv_rp_of_mem hN0 hs hs_conj hs_inv β ha hcont r hloc hcell hR hlow hhigh hmem
    have hexp : MvPolynomial.rename symRefl (p + c • q) * (p + c • q) =
        MvPolynomial.rename symRefl p * p + c • (MvPolynomial.rename symRefl p * q) +
          c • (MvPolynomial.rename symRefl q * p) +
          (c * c) • (MvPolynomial.rename symRefl q * q) := by
      simp only [MvPolynomial.smul_eq_C_mul, map_add, map_mul, MvPolynomial.rename_C,
        MvPolynomial.C_mul]
      ring
    rw [hexp, rungEv_add hs β hcont, rungEv_add hs β hcont, rungEv_add hs β hcont,
      rungEv_smul, rungEv_smul, rungEv_smul,
      rungEv_refl_mul_comm hs_conj hs_inv β ha hcell q p] at h
    linarith
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  nlinarith

/-- The connected reflected form of the state of a rung. -/
def conn (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ)
    (s : G → ℝ) (β : ℝ) (p q : MvPolynomial Sym ℝ) : ℝ :=
  rungEv N a φ s β (MvPolynomial.rename symRefl p * q) -
    rungEv N a φ s β p * rungEv N a φ s β q

/-- The connected form is the reflected form at the centred polynomials. -/
lemma conn_eq_centred (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (ha : 0 < a)
    (hcont : ∀ x, Continuous (φ x))
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (p q : MvPolynomial Sym ℝ) :
    rungEv N a φ s β (MvPolynomial.rename symRefl
        (p - MvPolynomial.C (rungEv N a φ s β p)) *
        (q - MvPolynomial.C (rungEv N a φ s β q))) = conn N a φ s β p q := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = rungEv N a φ s β p := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = rungEv N a φ s β q := ⟨_, rfl⟩
  unfold conn
  rw [← hA, ← hB]
  have hexp : MvPolynomial.rename symRefl (p - MvPolynomial.C A) * (q - MvPolynomial.C B) =
      MvPolynomial.rename symRefl p * q + (-B) • MvPolynomial.rename symRefl p +
        (-A) • q + (A * B) • (1 : MvPolynomial Sym ℝ) := by
    simp only [MvPolynomial.smul_eq_C_mul, map_sub, MvPolynomial.rename_C, MvPolynomial.C_mul,
      MvPolynomial.C_neg]
    ring
  rw [hexp, rungEv_add hs β hcont, rungEv_add hs β hcont, rungEv_add hs β hcont,
    rungEv_smul, rungEv_smul, rungEv_smul, rungEv_one hs β,
    rungEv_refl hs_conj hs_inv β ha hcell p, ← hA, ← hB]
  ring

section Fit

variable {n : ℕ} (hN0 : N 0 = 2 * n)
  (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
  (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (ha : 0 < a)
  (hcont : ∀ x, Continuous (φ x)) (r : ℕ)
  (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
    (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
  (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))

include hN0 hs hs_conj hs_inv ha hcont hloc hcell in
/-- **THE CONNECTED FORM IS NON-NEGATIVE** on the polynomials that fit. -/
theorem conn_self_nonneg {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀)
    (hhigh : R + (r : ℝ) * a < (n : ℝ) * a) {p : MvPolynomial Sym ℝ} (hp : p ∈ boxAlg t₀ R) :
    0 ≤ conn N a φ s β p p := by
  rw [← conn_eq_centred hs hs_conj hs_inv β ha hcont hcell p p]
  exact rungEv_rp_of_mem hN0 hs hs_conj hs_inv β ha hcont r hloc hcell hR hlow hhigh
    ((boxAlg t₀ R).sub_mem hp (C_mem_boxAlg t₀ R _))

include hN0 hs hs_conj hs_inv ha hcont hloc hcell in
/-- **THE CAUCHY–SCHWARZ INEQUALITY OF THE CONNECTED FORM** on the polynomials that fit. -/
theorem conn_sq_le {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀)
    (hhigh : R + (r : ℝ) * a < (n : ℝ) * a) {p q : MvPolynomial Sym ℝ}
    (hp : p ∈ boxAlg t₀ R) (hq : q ∈ boxAlg t₀ R) :
    conn N a φ s β p q ^ 2 ≤ conn N a φ s β p p * conn N a φ s β q q := by
  rw [← conn_eq_centred hs hs_conj hs_inv β ha hcont hcell p q,
    ← conn_eq_centred hs hs_conj hs_inv β ha hcont hcell p p,
    ← conn_eq_centred hs hs_conj hs_inv β ha hcont hcell q q]
  exact refl_form_sq_le hN0 hs hs_conj hs_inv β ha hcont r hloc hcell hR hlow hhigh
    ((boxAlg t₀ R).sub_mem hp (C_mem_boxAlg t₀ R _))
    ((boxAlg t₀ R).sub_mem hq (C_mem_boxAlg t₀ R _))

end Fit

/-! ## Part 4. The heights -/

/-- A translation upward by `t ≥ 0` maps the polynomials that fit in the radius `R` into those
that fit in the radius `R + t`. -/
lemma rename_symShift_mem_boxAlg {t₀ R : ℝ} (hR : 0 < R) {t : ℝ} (ht : 0 ≤ t)
    {p : MvPolynomial Sym ℝ} (hp : p ∈ boxAlg t₀ R) :
    MvPolynomial.rename (symShift t) p ∈ boxAlg t₀ (R + t) := by
  classical
  unfold boxAlg at hp ⊢
  rw [MvPolynomial.mem_supported] at hp ⊢
  intro y hy
  have hy' := MvPolynomial.vars_rename (symShift t) p hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'
  obtain ⟨hxpos, hxbdd⟩ := hp hx
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have h1 : t₀ ≤ (v - timeVec t) 0 := hxpos (v - timeVec t) hv
    have e0 : (v - timeVec t) 0 = v 0 - t := by simp [timeVec]
    rw [e0] at h1
    linarith
  · have h := shiftFn_bdd hR hxbdd t v hv
    rwa [abs_of_nonneg ht] at h

section Heights

variable {n : ℕ} (hN0 : N 0 = 2 * n)
  (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
  (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (ha : 0 < a)
  (hcont : ∀ x, Continuous (φ x)) (r : ℕ)
  (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
    (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
  (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
  (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))

include hs hs_conj hs_inv ha hcont hcov hcell in
/-- **THE CORRELATION OF TWO HEIGHTS DEPENDS ON THEIR SUM.** -/
theorem conn_shift_shift (p : MvPolynomial Sym ℝ) (i j : ℕ) :
    conn N a φ s β (MvPolynomial.rename (symShift (a * (i : ℝ))) p)
        (MvPolynomial.rename (symShift (a * (j : ℝ))) p) =
      conn N a φ s β p (MvPolynomial.rename (symShift (a * ((i + j : ℕ) : ℝ))) p) := by
  unfold conn
  have hE : ∀ m : ℕ, rungEv N a φ s β (MvPolynomial.rename (symShift (a * (m : ℝ))) p) =
      rungEv N a φ s β p := fun m ↦ rungEv_shift_nat hs β hcont hcov m p
  have hB : rungEv N a φ s β (MvPolynomial.rename symRefl
        (MvPolynomial.rename (symShift (a * (i : ℝ))) p) *
        MvPolynomial.rename (symShift (a * (j : ℝ))) p) =
      rungEv N a φ s β (MvPolynomial.rename symRefl p *
        MvPolynomial.rename (symShift (a * ((i + j : ℕ) : ℝ))) p) := by
    have h1 := rungEv_shift_nat (N := N) (a := a) hs β hcont hcov i
      (MvPolynomial.rename symRefl (MvPolynomial.rename (symShift (a * (i : ℝ))) p) *
        MvPolynomial.rename (symShift (a * (j : ℝ))) p)
    rw [← h1, map_mul, rename_symRefl_symShift, ← rename_symShift_add, ← rename_symShift_add]
    have e1 : a * (i : ℝ) + -(a * (i : ℝ)) = 0 := by ring
    have e2 : a * (i : ℝ) + a * (j : ℝ) = a * ((i + j : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e1, e2, rename_symShift_zero]
  rw [hB, hE i, hE j, hE (i + j)]

include hN0 hs hs_conj hs_inv ha hcont hloc hcov hcell in
/-- **THE PROPAGATION OF A ZERO.**  If the connected reflected form of a polynomial that fits
vanishes after `k` lattice steps upward, `1 ≤ k ≤ J`, it vanishes after one. -/
theorem conn_shift_eq_zero_imp {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀) (J : ℕ)
    (hhigh : R + a * (J : ℝ) + (r : ℝ) * a < (n : ℝ) * a)
    {p : MvPolynomial Sym ℝ} (hp : p ∈ boxAlg t₀ R) {k : ℕ} (hk1 : 1 ≤ k) (hkJ : k ≤ J)
    (hz : conn N a φ s β (MvPolynomial.rename (symShift (a * (k : ℝ))) p)
      (MvPolynomial.rename (symShift (a * (k : ℝ))) p) = 0) :
    conn N a φ s β (MvPolynomial.rename (symShift (a * ((1 : ℕ) : ℝ))) p)
      (MvPolynomial.rename (symShift (a * ((1 : ℕ) : ℝ))) p) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun m : ℕ ↦
      conn N a φ s β p (MvPolynomial.rename (symShift (a * (m : ℝ))) p) := ⟨_, rfl⟩
  have hgg : ∀ i j : ℕ, conn N a φ s β (MvPolynomial.rename (symShift (a * (i : ℝ))) p)
      (MvPolynomial.rename (symShift (a * (j : ℝ))) p) = g (i + j) := by
    intro i j
    rw [hg]
    exact conn_shift_shift hs hs_conj hs_inv β ha hcont hcov hcell p i j
  have hRJ : 0 < R + a * (J : ℝ) := by
    have h := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) J)
    linarith
  have hmem : ∀ i : ℕ, i ≤ J →
      MvPolynomial.rename (symShift (a * (i : ℝ))) p ∈ boxAlg t₀ (R + a * (J : ℝ)) := by
    intro i hi
    have h1 := rename_symShift_mem_boxAlg (t₀ := t₀) hR
      (mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) i)) hp
    have hle : R + a * (i : ℝ) ≤ R + a * (J : ℝ) := by
      have hc : (i : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hi
      have := mul_le_mul_of_nonneg_left hc ha.le
      linarith
    have hR0 : 0 ≤ R + a * (i : ℝ) := by
      have h := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) i)
      linarith
    exact boxAlg_mono hR0 hle h1
  have hcs : ∀ i j : ℕ, i ≤ J → j ≤ J → g (i + j) ^ 2 ≤ g (2 * i) * g (2 * j) := by
    intro i j hi hj
    have h := conn_sq_le hN0 hs hs_conj hs_inv β ha hcont r hloc hcell hRJ hlow hhigh
      (hmem i hi) (hmem j hj)
    rw [hgg i j, hgg i i, hgg j j] at h
    rwa [two_mul, two_mul]
  have hz' : g (2 * k) = 0 := by
    rw [two_mul, ← hgg k k]
    exact hz
  have h2 := zero_at_two_of_zero g hcs k hk1 hkJ hz'
  rw [hgg 1 1]
  exact h2

include hN0 hs hs_conj hs_inv ha hcont hloc hcov hcell in
/-- **POSITIVE ONE LATTICE STEP UP, POSITIVE AT EVERY HEIGHT.** -/
theorem conn_shift_pos_of_pos {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀) (J : ℕ)
    (hhigh : R + a * (J : ℝ) + (r : ℝ) * a < (n : ℝ) * a)
    {p : MvPolynomial Sym ℝ} (hp : p ∈ boxAlg t₀ R) {k : ℕ} (hk1 : 1 ≤ k) (hkJ : k ≤ J)
    (hpos : 0 < conn N a φ s β (MvPolynomial.rename (symShift (a * ((1 : ℕ) : ℝ))) p)
      (MvPolynomial.rename (symShift (a * ((1 : ℕ) : ℝ))) p)) :
    0 < conn N a φ s β (MvPolynomial.rename (symShift (a * (k : ℝ))) p)
      (MvPolynomial.rename (symShift (a * (k : ℝ))) p) := by
  have hRJ : 0 < R + a * (J : ℝ) := by
    have h := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) J)
    linarith
  have hmemk : MvPolynomial.rename (symShift (a * (k : ℝ))) p ∈ boxAlg t₀ (R + a * (J : ℝ)) := by
    have h1 := rename_symShift_mem_boxAlg (t₀ := t₀) hR
      (mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) k)) hp
    have hle : R + a * (k : ℝ) ≤ R + a * (J : ℝ) := by
      have hc : (k : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hkJ
      have := mul_le_mul_of_nonneg_left hc ha.le
      linarith
    have hR0 : 0 ≤ R + a * (k : ℝ) := by
      have h := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) k)
      linarith
    exact boxAlg_mono hR0 hle h1
  have hnn := conn_self_nonneg hN0 hs hs_conj hs_inv β ha hcont r hloc hcell hRJ hlow hhigh
    hmemk
  rcases eq_or_lt_of_le hnn with h0 | hlt
  · have h1 := conn_shift_eq_zero_imp hN0 hs hs_conj hs_inv β ha hcont r hloc hcov hcell hR hlow
      J hhigh hp hk1 hkJ h0.symm
    rw [h1] at hpos
    exact absurd hpos (lt_irrefl 0)
  · exact hlt

include hN0 hs hs_conj hs_inv ha hcont hloc hcov hcell in
/-- **THE CONVERSE.**  If the connected reflected form of a polynomial that fits vanishes one
lattice step upward, it vanishes after `k` steps, for every `1 ≤ k < J`. -/
theorem conn_shift_eq_zero_of_one {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀) (J : ℕ)
    (hhigh : R + a * (J : ℝ) + (r : ℝ) * a < (n : ℝ) * a)
    {p : MvPolynomial Sym ℝ} (hp : p ∈ boxAlg t₀ R) {k : ℕ} (hk1 : 1 ≤ k) (hkJ : k < J)
    (hz : conn N a φ s β (MvPolynomial.rename (symShift (a * ((1 : ℕ) : ℝ))) p)
      (MvPolynomial.rename (symShift (a * ((1 : ℕ) : ℝ))) p) = 0) :
    conn N a φ s β (MvPolynomial.rename (symShift (a * (k : ℝ))) p)
      (MvPolynomial.rename (symShift (a * (k : ℝ))) p) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun m : ℕ ↦
      conn N a φ s β p (MvPolynomial.rename (symShift (a * (m : ℝ))) p) := ⟨_, rfl⟩
  have hgg : ∀ i j : ℕ, conn N a φ s β (MvPolynomial.rename (symShift (a * (i : ℝ))) p)
      (MvPolynomial.rename (symShift (a * (j : ℝ))) p) = g (i + j) := by
    intro i j
    rw [hg]
    exact conn_shift_shift hs hs_conj hs_inv β ha hcont hcov hcell p i j
  have hRJ : 0 < R + a * (J : ℝ) := by
    have h := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) J)
    linarith
  have hmem : ∀ i : ℕ, i ≤ J →
      MvPolynomial.rename (symShift (a * (i : ℝ))) p ∈ boxAlg t₀ (R + a * (J : ℝ)) := by
    intro i hi
    have h1 := rename_symShift_mem_boxAlg (t₀ := t₀) hR
      (mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) i)) hp
    have hle : R + a * (i : ℝ) ≤ R + a * (J : ℝ) := by
      have hc : (i : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hi
      have := mul_le_mul_of_nonneg_left hc ha.le
      linarith
    have hR0 : 0 ≤ R + a * (i : ℝ) := by
      have h := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) i)
      linarith
    exact boxAlg_mono hR0 hle h1
  have hcs : ∀ i j : ℕ, i ≤ J → j ≤ J → g (i + j) ^ 2 ≤ g (2 * i) * g (2 * j) := by
    intro i j hi hj
    have h := conn_sq_le hN0 hs hs_conj hs_inv β ha hcont r hloc hcell hRJ hlow hhigh
      (hmem i hi) (hmem j hj)
    rw [hgg i j, hgg i i, hgg j j] at h
    rwa [two_mul, two_mul]
  have h2 : g 2 = 0 := by
    have h := hgg 1 1
    rw [hz] at h
    exact h.symm
  have hall := zero_of_zero_at_two g hcs h2 (2 * k) (by omega) (by omega)
  rw [hgg k k, ← two_mul]
  exact hall

include hN0 hs hs_conj hs_inv ha hcont hloc hcov hcell in
/-- **THE EQUIVALENCE.**  For `1 ≤ k < J`: positive after `k` lattice steps if and only if
positive after one. -/
theorem conn_shift_pos_iff {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀) (J : ℕ)
    (hhigh : R + a * (J : ℝ) + (r : ℝ) * a < (n : ℝ) * a)
    {p : MvPolynomial Sym ℝ} (hp : p ∈ boxAlg t₀ R) {k : ℕ} (hk1 : 1 ≤ k) (hkJ : k < J) :
    0 < conn N a φ s β (MvPolynomial.rename (symShift (a * (k : ℝ))) p)
        (MvPolynomial.rename (symShift (a * (k : ℝ))) p) ↔
      0 < conn N a φ s β (MvPolynomial.rename (symShift (a * ((1 : ℕ) : ℝ))) p)
        (MvPolynomial.rename (symShift (a * ((1 : ℕ) : ℝ))) p) := by
  constructor
  · intro hk
    have hRJ : 0 < R + a * (J : ℝ) := by
      have h := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) J)
      linarith
    have hmem1 : MvPolynomial.rename (symShift (a * ((1 : ℕ) : ℝ))) p ∈
        boxAlg t₀ (R + a * (J : ℝ)) := by
      have h1 := rename_symShift_mem_boxAlg (t₀ := t₀) hR
        (mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) 1)) hp
      have hle : R + a * ((1 : ℕ) : ℝ) ≤ R + a * (J : ℝ) := by
        have hc : ((1 : ℕ) : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr (by omega)
        have := mul_le_mul_of_nonneg_left hc ha.le
        linarith
      have hR0 : 0 ≤ R + a * ((1 : ℕ) : ℝ) := by
        have h := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) 1)
        linarith
      exact boxAlg_mono hR0 hle h1
    have hnn := conn_self_nonneg hN0 hs hs_conj hs_inv β ha hcont r hloc hcell hRJ hlow hhigh
      hmem1
    rcases eq_or_lt_of_le hnn with h0 | hlt
    · have h1 := conn_shift_eq_zero_of_one hN0 hs hs_conj hs_inv β ha hcont r hloc hcov hcell hR
        hlow J hhigh hp hk1 hkJ h0.symm
      rw [h1] at hk
      exact absurd hk (lt_irrefl 0)
    · exact hlt
  · intro h1
    exact conn_shift_pos_of_pos hN0 hs hs_conj hs_inv β ha hcont r hloc hcov hcell hR hlow J
      hhigh hp hk1 hkJ.le h1

end Heights

/-! ## Part 5. The lattice variance functional of `ClaySpecLatticeVariance4D` -/

/-- **THE LATTICE VARIANCE FUNCTIONAL AT A SYMBOL IS THE CONNECTED FORM AT ITS GENERATOR.** -/
theorem latVar_eq_conn (hs : Continuous s) (β : ℝ) (hcont : ∀ x, Continuous (φ x))
    (y : Sym) (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, y.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, y.1 v ≠ 0 → t₀ ≤ v 0) :
    Aperanton.ClaySpecLatticeVariance4D.latVar s β N a φ R hR t₀ ht₀ y.1 hbdd hpos =
      conn N a φ s β (MvPolynomial.X y) (MvPolynomial.X y) := by
  unfold Aperanton.ClaySpecLatticeVariance4D.latVar conn
  have h1 : latticeSchwinger s β N a φ 1
      (Aperanton.ClaySpecLatticeVariance4D.oneOffDiag R hR y.1 hbdd).1 =
      ((rungEv N a φ s β (MvPolynomial.X y) : ℝ) : ℂ) := by
    have h := rungEv_prod_X (N := N) (a := a) (φ := φ) hs β hcont 1 (fun _ ↦ y) R hR
      (fun _ ↦ hbdd)
    rw [Fin.prod_univ_one] at h
    exact h.symm
  have hbdd2 : ∀ k : Fin 2, ∀ v : Spacetime4,
      ((![symRefl y, y] : Fin 2 → Sym) k).1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 :=
    Fin.forall_fin_two.mpr ⟨reflFn_bdd hbdd, hbdd⟩
  have h2 : latticeSchwinger s β N a φ 2 (reflPairOffDiag R hR t₀ ht₀ y.1 hbdd hpos).1 =
      ((rungEv N a φ s β (MvPolynomial.rename symRefl (MvPolynomial.X y) *
        MvPolynomial.X y) : ℝ) : ℂ) := by
    have h := rungEv_prod_X (N := N) (a := a) (φ := φ) hs β hcont 2
      (![symRefl y, y] : Fin 2 → Sym) R hR hbdd2
    rw [Fin.prod_univ_two] at h
    have hF : (reflPairOffDiag R hR t₀ ht₀ y.1 hbdd hpos).1 =
        schwartzProdOfCpt 2 R (fun k ↦ ((![symRefl y, y] : Fin 2 → Sym) k).1) hR hbdd2 := by
      refine SchwartzMap.ext fun x ↦ ?_
      rw [reflPair_apply, schwartzProdOfCpt_apply, Fin.prod_univ_two]
      have hreal : (starRingEnd ℂ) (y.1 (timeReflEquiv4 (x 0))) = y.1 (timeReflEquiv4 (x 0)) :=
        Complex.conj_eq_iff_im.mpr (y.2.1 _)
      rw [hreal]
      rfl
    rw [hF, MvPolynomial.rename_X]
    exact h.symm
  rw [h1, h2, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

section Variance

variable {n : ℕ} (hN0 : N 0 = 2 * n)
  (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
  (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (ha : 0 < a)
  (hcont : ∀ x, Continuous (φ x)) (r : ℕ)
  (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
    (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
  (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
  (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))

include hN0 hs hs_conj hs_inv ha hcont hloc hcov hcell in
/-- **THE INPUT `0 < latVar`, ONE LATTICE STEP UP, GIVES IT AT EVERY HEIGHT.**  For a symbol `y`
supported in `t₀ ≤ v₀`, `|v| ≤ R`, and `J` with `r a ≤ t₀`, `R + J a + r a < n a`: if the lattice
variance functional is positive at `y` translated one lattice step upward, it is positive at `y`
translated `k` steps upward, for every `1 ≤ k ≤ J`. -/
theorem latVar_shift_pos_of_pos {t₀ R : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hlow : (r : ℝ) * a ≤ t₀) (J : ℕ)
    (hhigh : R + a * (J : ℝ) + (r : ℝ) * a < (n : ℝ) * a)
    (y : Sym) (hy : y ∈ boxSyms t₀ R) {k : ℕ} (hk1 : 1 ≤ k) (hkJ : k ≤ J)
    (R₁ : ℝ) (hR₁ : 0 < R₁)
    (hb₁ : ∀ v : Spacetime4, (symShift (a * ((1 : ℕ) : ℝ)) y).1 v ≠ 0 → euclidNormSq4 v ≤ R₁ ^ 2)
    (hp₁ : ∀ v : Spacetime4, (symShift (a * ((1 : ℕ) : ℝ)) y).1 v ≠ 0 → t₀ ≤ v 0)
    (R₂ : ℝ) (hR₂ : 0 < R₂)
    (hb₂ : ∀ v : Spacetime4, (symShift (a * (k : ℝ)) y).1 v ≠ 0 → euclidNormSq4 v ≤ R₂ ^ 2)
    (hp₂ : ∀ v : Spacetime4, (symShift (a * (k : ℝ)) y).1 v ≠ 0 → t₀ ≤ v 0)
    (hpos : 0 < Aperanton.ClaySpecLatticeVariance4D.latVar s β N a φ R₁ hR₁ t₀ ht₀
      (symShift (a * ((1 : ℕ) : ℝ)) y).1 hb₁ hp₁) :
    0 < Aperanton.ClaySpecLatticeVariance4D.latVar s β N a φ R₂ hR₂ t₀ ht₀
      (symShift (a * (k : ℝ)) y).1 hb₂ hp₂ := by
  rw [latVar_eq_conn hs β hcont, ← MvPolynomial.rename_X (R := ℝ)] at hpos ⊢
  exact conn_shift_pos_of_pos hN0 hs hs_conj hs_inv β ha hcont r hloc hcov hcell hR hlow J hhigh
    (MvPolynomial.X_mem_supported.mpr hy) hk1 hkJ hpos

end Variance

end Rung

end

end Aperanton.ClaySpecZeroPropagation4D

#print axioms Aperanton.ClaySpecZeroPropagation4D.zero_at_two_of_zero
#print axioms Aperanton.ClaySpecZeroPropagation4D.rungEv_shift_lattice
#print axioms Aperanton.ClaySpecZeroPropagation4D.rungEv_rp_of_mem
#print axioms Aperanton.ClaySpecZeroPropagation4D.refl_form_sq_le
#print axioms Aperanton.ClaySpecZeroPropagation4D.conn_sq_le
#print axioms Aperanton.ClaySpecZeroPropagation4D.conn_shift_shift
#print axioms Aperanton.ClaySpecZeroPropagation4D.conn_shift_eq_zero_imp
#print axioms Aperanton.ClaySpecZeroPropagation4D.conn_shift_pos_of_pos
#print axioms Aperanton.ClaySpecZeroPropagation4D.latVar_eq_conn
#print axioms Aperanton.ClaySpecZeroPropagation4D.latVar_shift_pos_of_pos
#print axioms Aperanton.ClaySpecZeroPropagation4D.zero_of_zero_at_two
#print axioms Aperanton.ClaySpecZeroPropagation4D.conn_shift_eq_zero_of_one
#print axioms Aperanton.ClaySpecZeroPropagation4D.conn_shift_pos_iff
