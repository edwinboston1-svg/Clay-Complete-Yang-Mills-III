/-
  Aperanton/ClaySpecFieldAlgebra4D.lean -- THE ALGEBRA OF THE SMEARED FIELDS AT ONE RUNG: THE
  SYMBOLS WITH THEIR REFLECTION AND THEIR TIME TRANSLATIONS, THE EVALUATION OF A POLYNOMIAL AT THE
  SMEARED FIELDS OF THE LATTICE, AND THE STATE OF THE RUNG.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 15
  (staked before this module, commit 80d7423bda).

  Part 1.  The symbols.
    `Sym`: a real-valued one-point test function of compact support.
    `symRefl`, `symShift t`: the time reflection and the time translations of the symbols;
       `symRefl_symRefl`, `symShift_zero`, `symShift_add`, `symRefl_symShift`.
    `IsPosSym`: the symbols supported in `{t₀ ≤ v₀}` for one `t₀ > 0`; `isPosSym_symShift`.

  Part 2.  One rung.
    `rungFn`: the evaluation of a polynomial in the symbols at the smeared fields, a function of
       the configuration; `continuous_rungFn`.
    `rungEv`: its expectation.  `rungEv_add`, `rungEv_smul`, `rungEv_one`,
       `rungEv_mul_self_nonneg`.
    `rungFn_refl`, `rungEv_refl`: for a field that reads the cell, the evaluation of the reflected
       polynomial is the evaluation at the reflected configuration, and the state is invariant.
    `rungEv_prod_X`: on a monomial the state is the lattice Schwinger distribution at the product
       test function.
    `rungEv_refl_mul_self_nonneg`: for a polynomial `q` in finitely many symbols supported in
       `t₀ ≤ v₀`, `|v| ≤ R` with `r a ≤ t₀`, `R + r a < n a`:
       `0 ≤ rungEv (refl (q) · q)`.

  What is NOT in this module.  A limit; the invariance under the time translations (it holds in
  the limit only); a Hilbert space.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClaySpecSmearedField4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.ClaySpecFieldAlgebra4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D

noncomputable section

/-! ## Part 1. The symbols -/

/-- **A SYMBOL**: a real-valued one-point test function of compact support. -/
def Sym : Type :=
  { f : SchwartzMap Spacetime4 ℂ //
    (∀ v : Spacetime4, (f v).im = 0) ∧
      ∃ R : ℝ, 0 < R ∧ ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 }

/-- The vector `t e₀`. -/
def timeVec (t : ℝ) : Spacetime4 := fun μ ↦ if μ = 0 then t else 0

lemma timeVec_zero : timeVec 0 = 0 := by
  funext μ
  simp [timeVec]

lemma timeVec_add (s t : ℝ) : timeVec (s + t) = timeVec s + timeVec t := by
  funext μ
  by_cases hμ : μ = 0
  · simp [timeVec, hμ]
  · simp [timeVec, hμ]

lemma timeRefl_sub_timeVec (v : Spacetime4) (t : ℝ) :
    timeReflEquiv4 (v - timeVec (-t)) = timeReflEquiv4 v - timeVec t := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ
    simp [timeRefl_apply, timeVec]
    ring
  · simp [timeRefl_apply, timeVec, hμ]

/-- The translate `f(· − t e₀)` of a one-point test function. -/
def shiftFn (t : ℝ) (f : SchwartzMap Spacetime4 ℂ) : SchwartzMap Spacetime4 ℂ :=
  SchwartzMap.compSubConstCLM ℂ (timeVec t) f

lemma shiftFn_apply (t : ℝ) (f : SchwartzMap Spacetime4 ℂ) (v : Spacetime4) :
    shiftFn t f v = f (v - timeVec t) := rfl

lemma shiftFn_bdd {f : SchwartzMap Spacetime4 ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) (t : ℝ) :
    ∀ v : Spacetime4, shiftFn t f v ≠ 0 → euclidNormSq4 v ≤ (R + |t|) ^ 2 := by
  intro v hv
  have h : euclidNormSq4 (v - timeVec t) ≤ R ^ 2 := hf (v - timeVec t) hv
  rw [euclidNormSq4_eq] at h ⊢
  have e0 : (v - timeVec t) 0 = v 0 - t := by simp [timeVec]
  have e1 : (v - timeVec t) 1 = v 1 := by simp [timeVec]
  have e2 : (v - timeVec t) 2 = v 2 := by simp [timeVec]
  have e3 : (v - timeVec t) 3 = v 3 := by simp [timeVec]
  rw [e0, e1, e2, e3] at h
  have hsq : (v 0 - t) ^ 2 ≤ R ^ 2 := by
    nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have hw : |v 0 - t| ≤ R := abs_le.mpr (abs_le_of_sq_le_sq' hsq hR.le)
  have h1 : (v 0 - t) * t ≤ |v 0 - t| * |t| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h2 : |v 0 - t| * |t| ≤ R * |t| := mul_le_mul_of_nonneg_right hw (abs_nonneg t)
  nlinarith [sq_abs t, abs_nonneg t]

/-- The time reflection of a symbol. -/
def symRefl (x : Sym) : Sym :=
  ⟨reflFn x.1, fun v ↦ x.2.1 _, by
    obtain ⟨R, hR, h⟩ := x.2.2
    exact ⟨R, hR, reflFn_bdd h⟩⟩

/-- The time translation of a symbol. -/
def symShift (t : ℝ) (x : Sym) : Sym :=
  ⟨shiftFn t x.1, fun v ↦ x.2.1 _, by
    obtain ⟨R, hR, h⟩ := x.2.2
    exact ⟨R + |t|, by positivity, shiftFn_bdd hR h t⟩⟩

lemma sym_ext {x y : Sym} (h : ∀ v : Spacetime4, x.1 v = y.1 v) : x = y :=
  Subtype.ext (SchwartzMap.ext h)

lemma symRefl_symRefl (x : Sym) : symRefl (symRefl x) = x :=
  sym_ext fun v ↦ by
    show x.1 (timeReflEquiv4 (timeReflEquiv4 v)) = x.1 v
    rw [timeRefl_timeRefl]

lemma symShift_zero (x : Sym) : symShift 0 x = x :=
  sym_ext fun v ↦ by
    show x.1 (v - timeVec 0) = x.1 v
    rw [timeVec_zero, sub_zero]

lemma symShift_add (s t : ℝ) (x : Sym) : symShift (s + t) x = symShift s (symShift t x) :=
  sym_ext fun v ↦ by
    show x.1 (v - timeVec (s + t)) = x.1 (v - timeVec s - timeVec t)
    rw [timeVec_add, sub_sub]

lemma symRefl_symShift (t : ℝ) (x : Sym) : symRefl (symShift t x) = symShift (-t) (symRefl x) :=
  sym_ext fun v ↦ by
    show x.1 (timeReflEquiv4 v - timeVec t) = x.1 (timeReflEquiv4 (v - timeVec (-t)))
    rw [timeRefl_sub_timeVec]

/-- A symbol of positive time: supported in `{t₀ ≤ v₀}` for one `t₀ > 0`. -/
def IsPosSym (x : Sym) : Prop :=
  ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0

lemma isPosSym_symShift {x : Sym} (hx : IsPosSym x) {t : ℝ} (ht : 0 ≤ t) :
    IsPosSym (symShift t x) := by
  obtain ⟨t₀, ht₀, h⟩ := hx
  refine ⟨t₀, ht₀, fun v hv ↦ ?_⟩
  have h1 : t₀ ≤ (v - timeVec t) 0 := h (v - timeVec t) hv
  have e0 : (v - timeVec t) 0 = v 0 - t := by simp [timeVec]
  rw [e0] at h1
  linarith

/-! ## Part 2. One rung -/

section Rung

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ)

/-- **THE EVALUATION OF A POLYNOMIAL AT THE SMEARED FIELDS**, a function of the configuration. -/
def rungFn (p : MvPolynomial Sym ℝ) (U : Link4D N → G) : ℝ :=
  MvPolynomial.eval (fun x : Sym ↦ smeared N a φ x.1 U) p

lemma rungFn_add (p q : MvPolynomial Sym ℝ) (U : Link4D N → G) :
    rungFn N a φ (p + q) U = rungFn N a φ p U + rungFn N a φ q U :=
  map_add _ _ _

lemma rungFn_mul (p q : MvPolynomial Sym ℝ) (U : Link4D N → G) :
    rungFn N a φ (p * q) U = rungFn N a φ p U * rungFn N a φ q U :=
  map_mul _ _ _

lemma rungFn_one (U : Link4D N → G) : rungFn N a φ 1 U = 1 :=
  map_one _

lemma rungFn_C (c : ℝ) (U : Link4D N → G) : rungFn N a φ (MvPolynomial.C c) U = c :=
  MvPolynomial.eval_C _

lemma rungFn_X (x : Sym) (U : Link4D N → G) :
    rungFn N a φ (MvPolynomial.X x) U = smeared N a φ x.1 U :=
  MvPolynomial.eval_X _

lemma rungFn_smul (c : ℝ) (p : MvPolynomial Sym ℝ) (U : Link4D N → G) :
    rungFn N a φ (c • p) U = c * rungFn N a φ p U := by
  rw [MvPolynomial.smul_eq_C_mul, rungFn_mul, rungFn_C]

lemma continuous_rungFn (hcont : ∀ x, Continuous (φ x)) (p : MvPolynomial Sym ℝ) :
    Continuous (rungFn N a φ p) := by
  refine MvPolynomial.induction_on (motive := fun p ↦ Continuous (rungFn N a φ p)) p
    (fun c ↦ ?_) (fun p q hp hq ↦ ?_) (fun p x hp ↦ ?_)
  · have h : rungFn N a φ (MvPolynomial.C c) = fun _ ↦ c := funext fun U ↦ rungFn_C N a φ c U
    rw [h]
    exact continuous_const
  · have h : rungFn N a φ (p + q) = fun U ↦ rungFn N a φ p U + rungFn N a φ q U :=
      funext fun U ↦ rungFn_add N a φ p q U
    rw [h]
    exact hp.add hq
  · have h : rungFn N a φ (p * MvPolynomial.X x) =
        fun U ↦ rungFn N a φ p U * smeared N a φ x.1 U :=
      funext fun U ↦ by rw [rungFn_mul, rungFn_X]
    rw [h]
    exact hp.mul (continuous_smeared N a φ hcont x.1)

/-- **THE STATE OF THE RUNG** on the polynomials in the symbols. -/
def rungEv (s : G → ℝ) (β : ℝ) (p : MvPolynomial Sym ℝ) : ℝ :=
  ymExpect4D G s β N (rungFn N a φ p)

variable {N a φ}

theorem rungEv_add {s : G → ℝ} (hs : Continuous s) (β : ℝ) (hcont : ∀ x, Continuous (φ x))
    (p q : MvPolynomial Sym ℝ) :
    rungEv N a φ s β (p + q) = rungEv N a φ s β p + rungEv N a φ s β q := by
  unfold rungEv
  have h : rungFn N a φ (p + q) = fun U ↦ rungFn N a φ p U + rungFn N a φ q U :=
    funext fun U ↦ rungFn_add N a φ p q U
  rw [h]
  exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
    (continuous_rungFn N a φ hcont p) (continuous_rungFn N a φ hcont q)

theorem rungEv_smul (s : G → ℝ) (β : ℝ) (c : ℝ) (p : MvPolynomial Sym ℝ) :
    rungEv N a φ s β (c • p) = c * rungEv N a φ s β p := by
  unfold rungEv
  have h : rungFn N a φ (c • p) = fun U ↦ c * rungFn N a φ p U :=
    funext fun U ↦ rungFn_smul N a φ c p U
  rw [h]
  exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N c _

theorem rungEv_one {s : G → ℝ} (hs : Continuous s) (β : ℝ) : rungEv N a φ s β 1 = 1 := by
  unfold rungEv
  have h : rungFn N a φ (1 : MvPolynomial Sym ℝ) = fun _ ↦ (1 : ℝ) :=
    funext fun U ↦ rungFn_one N a φ U
  rw [h]
  exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 1

theorem rungEv_mul_self_nonneg {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (p : MvPolynomial Sym ℝ) : 0 ≤ rungEv N a φ s β (p * p) := by
  unfold rungEv
  refine Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β N fun U ↦ ?_
  rw [rungFn_mul]
  exact mul_self_nonneg _

/-- For a field that reads the cell, the evaluation of the reflected polynomial is the evaluation
at the reflected configuration. -/
theorem rungFn_refl (ha : 0 < a)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (p : MvPolynomial Sym ℝ) (U : Link4D N → G) :
    rungFn N a φ (MvPolynomial.rename symRefl p) U = rungFn N a φ p (reflLinkConfig0 U) := by
  unfold rungFn
  rw [MvPolynomial.eval_rename]
  have hfun : ((fun x : Sym ↦ smeared N a φ x.1 U) ∘ symRefl) =
      fun x : Sym ↦ smeared N a φ x.1 (reflLinkConfig0 U) :=
    funext fun x ↦ smeared_timeRefl ha φ hcell x.1 U
  rw [hfun]

/-- **THE STATE OF THE RUNG IS INVARIANT UNDER THE REFLECTION**, for a field that reads the
cell. -/
theorem rungEv_refl {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (ha : 0 < a)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (p : MvPolynomial Sym ℝ) :
    rungEv N a φ s β (MvPolynomial.rename symRefl p) = rungEv N a φ s β p := by
  unfold rungEv
  have h : rungFn N a φ (MvPolynomial.rename symRefl p) =
      fun U ↦ rungFn N a φ p (reflLinkConfig0 U) :=
    funext fun U ↦ rungFn_refl ha hcell p U
  rw [h]
  exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N
    (rungFn N a φ p)

/-- **ON A MONOMIAL THE STATE IS THE LATTICE SCHWINGER DISTRIBUTION** at the product test
function. -/
theorem rungEv_prod_X {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (hcont : ∀ x, Continuous (φ x)) (n : ℕ) (x : Fin n → Sym) (R : ℝ) (hR : 0 < R)
    (hf : ∀ k : Fin n, ∀ v : Spacetime4, (x k).1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    ((rungEv N a φ s β (∏ k : Fin n, MvPolynomial.X (x k)) : ℝ) : ℂ) =
      latticeSchwinger s β N a φ n (schwartzProdOfCpt n R (fun k ↦ (x k).1) hR hf) := by
  rw [latticeSchwinger_prod_eq_expect hs β N a φ hcont n R hR (fun k ↦ (x k).1) hf
    (fun k v ↦ (x k).2.1 v)]
  unfold rungEv
  congr 2
  funext U
  unfold rungFn
  rw [map_prod]
  exact Finset.prod_congr rfl fun k _ ↦ MvPolynomial.eval_X _

/-- **THE REFLECTION POSITIVITY OF THE STATE OF THE RUNG** on the polynomials in finitely many
symbols supported in `t₀ ≤ v₀`, `|v| ≤ R` with `r a ≤ t₀` and `R + r a < n a`. -/
theorem rungEv_refl_mul_self_nonneg {n : ℕ} (hN0 : N 0 = 2 * n)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (ha : 0 < a)
    (hcont : ∀ x, Continuous (φ x)) (r : ℕ)
    (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    {K : ℕ} (x : Fin K → Sym) {R t₀ : ℝ} (hR : 0 < R)
    (hbdd : ∀ (k : Fin K) (v : Spacetime4), (x k).1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ (k : Fin K) (v : Spacetime4), (x k).1 v ≠ 0 → t₀ ≤ v 0)
    (hlow : (r : ℝ) * a ≤ t₀) (hhigh : R + (r : ℝ) * a < (n : ℝ) * a)
    (q : MvPolynomial (Fin K) ℝ) :
    0 ≤ rungEv N a φ s β
      (MvPolynomial.rename symRefl (MvPolynomial.rename x q) * MvPolynomial.rename x q) := by
  have hpos' := smeared_os_positive hN0 hs hs_conj hs_inv β ha φ hcont r hloc hcell
    (fun k ↦ (x k).1) hR hbdd hpos hlow hhigh (fun y : Fin K → ℝ ↦ MvPolynomial.eval y q)
    (MvPolynomial.continuous_eval q)
  unfold rungEv
  have hfun : rungFn N a φ
      (MvPolynomial.rename symRefl (MvPolynomial.rename x q) * MvPolynomial.rename x q) =
      fun U ↦ MvPolynomial.eval (fun k ↦ smeared N a φ (reflFn (x k).1) U) q *
        MvPolynomial.eval (fun k ↦ smeared N a φ (x k).1 U) q := by
    funext U
    rw [rungFn_mul]
    unfold rungFn
    rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    rfl
  rw [hfun]
  exact hpos'

end Rung

end

end Aperanton.ClaySpecFieldAlgebra4D

#print axioms Aperanton.ClaySpecFieldAlgebra4D.symRefl_symShift
#print axioms Aperanton.ClaySpecFieldAlgebra4D.rungEv_add
#print axioms Aperanton.ClaySpecFieldAlgebra4D.rungEv_mul_self_nonneg
#print axioms Aperanton.ClaySpecFieldAlgebra4D.rungEv_refl
#print axioms Aperanton.ClaySpecFieldAlgebra4D.rungEv_prod_X
#print axioms Aperanton.ClaySpecFieldAlgebra4D.rungEv_refl_mul_self_nonneg
