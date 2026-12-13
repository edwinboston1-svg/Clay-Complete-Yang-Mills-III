/-
  Aperanton/OffDiagSpectralCone4D.lean -- THE CONE AND THE SHELL FOR THE VECTOR OF A RADIAL BUMP:
  THE SPECTRAL CONDITION OF THE TWO-POINT FUNCTION FROM ITS INVARIANCE UNDER `O(4)`.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 45
  (staked alone, `12a2c435a0`, before any line of this file), rows C1 and C2.

  `u = bumpC hS ε t₁` is the vector of the radial bump of radius `ε` at `t₁e₀`, in the complexified
  space of the datum of a family with the four properties; `μ_v = momentumMeasure hL v`;
  `perpC v = v - ⟪Ω, v⟫Ω`.  The invariance is the family's at the order 2 (`O4Inv2 S`).

  What is proved.
   `rotProp_bump`: `μ_u` has the rotation property at `t₁` (L1 and B4).
   `momentumMeasure_eq_perp_add`: `μ_v = μ_{perpC v} + |⟪Ω, v⟫|²·δ₀`, for every datum with the laws.
   `rotProp_perp`: the rotation property passes from `μ_v` to `μ_{perpC v}`.
   C1  `bump_halfspace`: for `‖β‖ < 1`, `μ_u{q₀ - β·q⃗ < 0} = 0`.
       `bump_cone`: `μ_u` gives no mass to the complement of `ClosedForwardCone4D`.
   C2  `bump_perp_halfspace`: with the gap `Δ`, `μ_{u⊥}{q₀ - β·q⃗ < √(1 - ‖β‖²)·Δ} = 0`.
       `bump_perp_shell`: `μ_{u⊥}` gives no mass to the complement of `PositiveMassShell4D Δ`.

  NOT proved here: anything about a vector that is not a radial bump's (rows H1, H2); that a bump's
  vector is not `0`; anything about a lattice.  No operator of a rotation and no boost is built.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.RotationSupport4D
import Aperanton.OffDiagMomentumControl4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped Classical FourierTransform ComplexConjugate

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OSRealTime Aperanton.LorentzForwardTube4D Aperanton.BochnerUnitary
open Aperanton.StripMoment

noncomputable section

/-! ## The measure of a vector and of its part orthogonal to the vacuum -/

lemma minkowskiInner4_left_zero (x : Spacetime4) : minkowskiInner4 0 x = 0 := by
  unfold minkowskiInner4
  simp

lemma mPhase_at_zero (x : Spacetime4) : mPhase x 0 = 1 := by
  unfold mPhase
  rw [minkowskiInner4_left_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

lemma integrable_mPhase (ν : Measure Spacetime4) [IsFiniteMeasure ν] (x : Spacetime4) :
    Integrable (mPhase x) ν :=
  Integrable.of_bound (continuous_mPhase x).aestronglyMeasurable 1
    (Eventually.of_forall fun q ↦ (norm_mPhase x q).le)

section Laws

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {D : OSData E}
  {U : ℝ → (Fin 3 → ℝ) → (OSHilbertC D →L[ℂ] OSHilbertC D)}

/-- The component of a vector orthogonal to the vacuum. -/
def perpC (v : OSHilbertC D) : OSHilbertC D := v - inner ℂ (osVacuumC D) v • osVacuumC D

lemma inner_vac_vac (D : OSData E) : inner ℂ (osVacuumC D) (osVacuumC D) = 1 := by
  apply Complex.ext
  · rw [Complex.one_re]
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) (osVacuumC D)
    rw [norm_osVacuumC, one_pow] at h
    exact h
  · rw [Complex.one_im]
    exact inner_self_im (𝕜 := ℂ) (osVacuumC D)

lemma inner_vac_perpC (v : OSHilbertC D) : inner ℂ (osVacuumC D) (perpC v) = 0 := by
  unfold perpC
  rw [inner_sub_right, inner_smul_right, inner_vac_vac, mul_one, sub_self]

/-- **THE MEASURE OF A VECTOR IS THE MEASURE OF ITS PART ORTHOGONAL TO THE VACUUM PLUS THE MASS
`|⟪Ω, v⟫|²` AT THE ORIGIN.** -/
theorem momentumMeasure_eq_perp_add (hL : OSSpaceTimeLaws D U) (v : OSHilbertC D) :
    momentumMeasure hL v = momentumMeasure hL (perpC v) +
      ENNReal.ofReal (‖inner ℂ (osVacuumC D) v‖ ^ 2) • Measure.dirac (0 : Spacetime4) := by
  have hf2 : IsFiniteMeasure (ENNReal.ofReal (‖inner ℂ (osVacuumC D) v‖ ^ 2) •
      Measure.dirac (0 : Spacetime4)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine momentumMeasure_unique hL v fun x ↦ ?_
  show inner ℂ v (stOp U x v) = ∫ q : Spacetime4, mPhase x q ∂(momentumMeasure hL (perpC v) +
    ENNReal.ofReal (‖inner ℂ (osVacuumC D) v‖ ^ 2) • Measure.dirac (0 : Spacetime4))
  rw [integral_add_measure (integrable_mPhase _ x) (integrable_mPhase _ x),
    integral_smul_dirac _ (by positivity) _ _, mPhase_at_zero, mul_one]
  have hp0 : inner ℂ (osVacuumC D) (perpC v) = 0 := inner_vac_perpC v
  have hp0' : inner ℂ (perpC v) (osVacuumC D) = 0 := by
    rw [← inner_conj_symm, hp0, map_zero]
  have hΩU : inner ℂ (osVacuumC D) (stOp U x (perpC v)) = 0 := by
    have h := inner_stOp hL x (osVacuumC D) (perpC v)
    rw [stOp_vacuum hL x, hp0] at h
    exact h
  have hv : perpC v + inner ℂ (osVacuumC D) v • osVacuumC D = v := by
    unfold perpC
    exact sub_add_cancel _ _
  have key : inner ℂ (perpC v + inner ℂ (osVacuumC D) v • osVacuumC D)
        (stOp U x (perpC v + inner ℂ (osVacuumC D) v • osVacuumC D)) =
      inner ℂ (perpC v) (stOp U x (perpC v)) + ((‖inner ℂ (osVacuumC D) v‖ ^ 2 : ℝ) : ℂ) := by
    have hcc : conj (inner ℂ (osVacuumC D) v) * inner ℂ (osVacuumC D) v =
        ((‖inner ℂ (osVacuumC D) v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    simp only [map_add, map_smul, stOp_vacuum hL x, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, hp0', hΩU, inner_vac_vac]
    linear_combination hcc
  rw [hv] at key
  rw [key, momentumMeasure_spec hL (perpC v) x]
  rfl

/-- **THE ROTATION PROPERTY PASSES TO THE PART ORTHOGONAL TO THE VACUUM.** -/
theorem rotProp_perp (hL : OSSpaceTimeLaws D U)
    (h0 : ∀ w : OSHilbertC D, energyMeasure D w {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0)
    (v : OSHilbertC D) {t₁ : ℝ} (h : RotProp (momentumMeasure hL v) t₁) :
    RotProp (momentumMeasure hL (perpC v)) t₁ := by
  intro τ hτ y
  have hr := h τ hτ y
  have hae : ∀ᵐ q ∂(momentumMeasure hL (perpC v)), 0 ≤ q 0 :=
    ae_le_time _ (momentumMeasure_nonneg hL (perpC v) (h0 _))
  have hf2 : IsFiniteMeasure (ENNReal.ofReal (‖inner ℂ (osVacuumC D) v‖ ^ 2) •
      Measure.dirac (0 : Spacetime4)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  -- the two integrands are bounded by `1` where the energy is not negative
  have hbd : ∀ (ν : Measure Spacetime4) [IsFiniteMeasure ν], (∀ᵐ q ∂ν, 0 ≤ q 0) →
      ∀ (a : ℝ), 0 ≤ a → ∀ G : Spacetime4 → ℂ, Continuous G → (∀ q, ‖G q‖ ≤ 1) →
      Integrable (fun q : Spacetime4 ↦ ((Real.exp (-(a * q 0)) : ℝ) : ℂ) * G q) ν := by
    intro ν _ hν a ha G hG hG1
    refine Integrable.of_bound ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_apply 0)).neg)).mul hG).aestronglyMeasurable 1 ?_
    filter_upwards [hν] with q hq
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-(a * q 0)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [mul_nonneg ha hq]
    calc Real.exp (-(a * q 0)) * ‖G q‖ ≤ 1 * 1 :=
          mul_le_mul h1 (hG1 q) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hae0 : ∀ᵐ q ∂(ENNReal.ofReal (‖inner ℂ (osVacuumC D) v‖ ^ 2) •
      Measure.dirac (0 : Spacetime4)), 0 ≤ q 0 := by
    refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_iff (measurableSet_le measurable_const (measurable_pi_apply 0))]
    exact le_rfl
  have hy := spNormSq_nonneg y
  have hρ : 0 ≤ Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) - 2 * t₁ := by
    by_cases ht : 0 ≤ t₁
    · have hbase : 0 ≤ τ + 2 * t₁ := by linarith
      have hrge : τ + 2 * t₁ ≤ Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) :=
        (Real.le_sqrt hbase (by positivity)).mpr (by linarith)
      linarith
    · have h1 := Real.sqrt_nonneg ((τ + 2 * t₁) ^ 2 + spNormSq y)
      linarith [not_le.mp ht]
  have cG : Continuous fun q : Spacetime4 ↦ Complex.exp (-(Complex.I * ((spDot y q : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_spDot y))).neg
  have nG : ∀ q : Spacetime4, ‖Complex.exp (-(Complex.I * ((spDot y q : ℝ) : ℂ)))‖ ≤ 1 := by
    intro q
    have e : -(Complex.I * ((spDot y q : ℝ) : ℂ)) = ((-(spDot y q) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.norm_exp_ofReal_mul_I]
  have hF1 := hbd (momentumMeasure hL (perpC v)) hae τ hτ.le _ cG nG
  have hF2 := hbd (ENNReal.ofReal (‖inner ℂ (osVacuumC D) v‖ ^ 2) •
    Measure.dirac (0 : Spacetime4)) hae0 τ hτ.le _ cG nG
  have hG1 := hbd (momentumMeasure hL (perpC v)) hae
    (Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) - 2 * t₁) hρ (fun _ ↦ (1 : ℂ)) continuous_const
    (fun _ ↦ by rw [norm_one])
  have hG2 := hbd (ENNReal.ofReal (‖inner ℂ (osVacuumC D) v‖ ^ 2) •
    Measure.dirac (0 : Spacetime4)) hae0
    (Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) - 2 * t₁) hρ (fun _ ↦ (1 : ℂ)) continuous_const
    (fun _ ↦ by rw [norm_one])
  -- the right side of the property, written with the factor `1`
  have hone : ∀ ν : Measure Spacetime4, ∫ q : Spacetime4,
      ((Real.exp (-((Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) - 2 * t₁) * q 0)) : ℝ) : ℂ) ∂ν =
      ∫ q : Spacetime4,
        ((Real.exp (-((Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) - 2 * t₁) * q 0)) : ℝ) : ℂ) *
          (1 : ℂ) ∂ν := fun ν ↦
    integral_congr_ae (Eventually.of_forall fun q ↦ (mul_one _).symm)
  rw [hone] at hr ⊢
  rw [momentumMeasure_eq_perp_add hL v, integral_add_measure hF1 hF2,
    integral_add_measure hG1 hG2, integral_smul_dirac _ (by positivity) _ _,
    integral_smul_dirac _ (by positivity) _ _] at hr
  have h00 : (0 : Spacetime4) 0 = 0 := rfl
  rw [h00, spDot_right_zero, mul_zero, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_zero,
    mul_zero, neg_zero, Complex.exp_zero] at hr
  exact add_right_cancel hr

end Laws

/-! ## The vector of the bump of the time axis -/

section Family

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)

/-- The energy measures of the datum of a family have no mass at `λ = 0`. -/
lemma offDiag_h0 (v : OSHilbertC (osDataOfOffDiag hS)) :
    energyMeasure (osDataOfOffDiag hS) v {x : Set.Icc (0 : ℝ) 1 | (x : ℝ) = 0} = 0 :=
  energyMeasure_zero_eq_zero (osDataOfOffDiag hS) (offDiag_hcont hS) v

/-- The translation by a vector of the space, as `stOp` reads it. -/
lemma stOp_spaceVec (y : Fin 3 → ℝ) (v : OSHilbertC (osDataOfOffDiag hS)) :
    stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (spaceVec y) v = Cx.map (spaceOp hS y) v := by
  have e : spacePart (spaceVec y) = y := funext fun k ↦ rfl
  show osST (osDataOfOffDiag hS) (spaceOp hS) (-(spaceVec y 0)) (spacePart (spaceVec y)) v = _
  rw [e, spaceVec_time, neg_zero, osST_apply,
    osRealTime_zero (osDataOfOffDiag hS) (offDiag_hcont hS)]
  rfl

lemma minkowski_spaceVec (q : Spacetime4) (y : Fin 3 → ℝ) :
    minkowskiInner4 q (spaceVec y) = -spDot y q := by
  unfold minkowskiInner4 spDot
  rw [Fin.sum_univ_three]
  show q 0 * spaceVec y 0 - q 1 * spaceVec y 1 - q 2 * spaceVec y 2 - q 3 * spaceVec y 3 =
    -(y 0 * q 1 + y 1 * q 2 + y 2 * q 3)
  have h0 : spaceVec y 0 = 0 := rfl
  have h1 : spaceVec y 1 = y 0 := rfl
  have h2 : spaceVec y 2 = y 1 := rfl
  have h3 : spaceVec y 3 = y 2 := rfl
  rw [h0, h1, h2, h3]
  ring

/-- The vector of the radial bump of radius `ε` at `t₁e₀`, in the complexified space. -/
def bumpC (ε t₁ : ℝ) : OSHilbertC (osDataOfOffDiag hS) := Cx.ofReal (bumpVec hS ε (ctr t₁ 0))

/-- **THE MEASURE OF THE VECTOR OF A RADIAL BUMP HAS THE ROTATION PROPERTY**, for a family
invariant under `O(4)` at the order 2: L1 and B4. -/
theorem rotProp_bump (hinv : O4Inv2 S) {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁) :
    RotProp (momentumMeasure (offDiag_spaceTimeLaws hS) (bumpC hS ε t₁)) t₁ := by
  intro τ hτ y
  have hy := spNormSq_nonneg y
  have hbase : 0 ≤ τ + 2 * t₁ := by linarith
  have hrge : τ + 2 * t₁ ≤ Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) :=
    (Real.le_sqrt hbase (by positivity)).mpr (by linarith)
  have hρ : 0 < Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) - 2 * t₁ := by linarith
  have h1 := inner_semigroup_stOp_eq_integral (offDiag_spaceTimeLaws hS) (offDiag_h0 hS)
    (bumpC hS ε t₁) hτ (spaceVec y)
  have h2 := inner_semigroup_stOp_eq_integral (offDiag_spaceTimeLaws hS) (offDiag_h0 hS)
    (bumpC hS ε t₁) hρ (spaceVec 0)
  rw [stOp_spaceVec] at h1 h2
  have h3 := inner_bump_rot hS hinv hε ht₁ hτ.le y
  have e1 : ∫ q : Spacetime4, ((Real.exp (-(τ * q 0)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((spDot y q : ℝ) : ℂ)))
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS) (bumpC hS ε t₁)) =
      inner ℂ (bumpC hS ε t₁) (Cx.map (osSemigroup (osDataOfOffDiag hS) τ)
        (Cx.map (spaceOp hS y) (bumpC hS ε t₁))) := by
    rw [h1]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    show ((Real.exp (-(τ * q 0)) : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((spDot y q : ℝ) : ℂ))) =
      ((Real.exp (-(τ * q 0)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((minkowskiInner4 q (spaceVec y) : ℝ) : ℂ))
    rw [minkowski_spaceVec]
    congr 2
    push_cast
    ring
  have e2 : inner ℂ (bumpC hS ε t₁) (Cx.map (osSemigroup (osDataOfOffDiag hS)
        (Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) - 2 * t₁))
        (Cx.map (spaceOp hS 0) (bumpC hS ε t₁))) =
      ∫ q : Spacetime4, ((Real.exp (-((Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) - 2 * t₁) *
        q 0)) : ℝ) : ℂ) ∂(momentumMeasure (offDiag_spaceTimeLaws hS) (bumpC hS ε t₁)) := by
    rw [h2]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    show ((Real.exp (-((Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) - 2 * t₁) * q 0)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((minkowskiInner4 q (spaceVec 0) : ℝ) : ℂ)) =
      ((Real.exp (-((Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) - 2 * t₁) * q 0)) : ℝ) : ℂ)
    rw [spaceVec_zero, minkowskiInner4_right_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one]
  exact e1.trans (h3.trans e2)

/-! ## C1. The cone -/

/-- **C1: THE HALF-SPACES.**  For the vector `u` of a radial bump of the time axis and every
`β ∈ ℝ³` with `‖β‖ < 1`: `μ_u{q : q₀ - β·q⃗ < 0} = 0`. -/
theorem bump_halfspace (hinv : O4Inv2 S) {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁)
    {β : Fin 3 → ℝ} (hβ : spNormSq β < 1) :
    momentumMeasure (offDiag_spaceTimeLaws hS) (bumpC hS ε t₁)
      {q : Spacetime4 | q 0 - spDot β q < 0} = 0 := by
  have h := rot_null_halfspace (momentumMeasure (offDiag_spaceTimeLaws hS) (bumpC hS ε t₁))
    (lt_trans hε ht₁) le_rfl
    (momentumMeasure_nonneg (offDiag_spaceTimeLaws hS) (bumpC hS ε t₁) (offDiag_h0 hS _))
    (rotProp_bump hS hinv hε ht₁) hβ
  rw [mul_zero] at h
  exact h

/-- **C1: THE CONE.**  The measure of the vector of a radial bump gives no mass to the complement
of the closed forward cone. -/
theorem bump_cone (hinv : O4Inv2 S) {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁) :
    momentumMeasure (offDiag_spaceTimeLaws hS) (bumpC hS ε t₁) (ClosedForwardCone4D)ᶜ = 0 :=
  rot_cone (momentumMeasure (offDiag_spaceTimeLaws hS) (bumpC hS ε t₁)) (lt_trans hε ht₁)
    (momentumMeasure_nonneg (offDiag_spaceTimeLaws hS) (bumpC hS ε t₁) (offDiag_h0 hS _))
    (rotProp_bump hS hinv hε ht₁)

/-! ## C2. The shell -/

/-- **C2: THE HALF-SPACES WITH THE GAP.**  With the gap `Δ` and `u⊥ = u - ⟪Ω, u⟫Ω`:
`μ_{u⊥}{q : q₀ - β·q⃗ < √(1 - ‖β‖²)·Δ} = 0` for every `‖β‖ < 1`. -/
theorem bump_perp_halfspace (hinv : O4Inv2 S) {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁) {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ) {β : Fin 3 → ℝ}
    (hβ : spNormSq β < 1) :
    momentumMeasure (offDiag_spaceTimeLaws hS) (perpC (bumpC hS ε t₁))
      {q : Spacetime4 | q 0 - spDot β q < Real.sqrt (1 - spNormSq β) * Δ} = 0 :=
  rot_null_halfspace (momentumMeasure (offDiag_spaceTimeLaws hS) (perpC (bumpC hS ε t₁)))
    (lt_trans hε ht₁) hgap.1.le
    (momentumMeasure_gap (offDiag_spaceTimeLaws hS) (perpC (bumpC hS ε t₁)) (offDiag_h0 hS _)
      hgap (inner_vac_perpC _))
    (rotProp_perp (offDiag_spaceTimeLaws hS) (offDiag_h0 hS) (bumpC hS ε t₁)
      (rotProp_bump hS hinv hε ht₁)) hβ

/-- **C2: THE SHELL.**  With the gap `Δ`, the measure of the part of the bump's vector orthogonal
to the vacuum gives no mass to the complement of the positive mass shell at `Δ`. -/
theorem bump_perp_shell (hinv : O4Inv2 S) {ε t₁ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁) {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ) :
    momentumMeasure (offDiag_spaceTimeLaws hS) (perpC (bumpC hS ε t₁))
      (PositiveMassShell4D Δ)ᶜ = 0 :=
  rot_shell (momentumMeasure (offDiag_spaceTimeLaws hS) (perpC (bumpC hS ε t₁)))
    (lt_trans hε ht₁) hgap.1
    (momentumMeasure_gap (offDiag_spaceTimeLaws hS) (perpC (bumpC hS ε t₁)) (offDiag_h0 hS _)
      hgap (inner_vac_perpC _))
    (rotProp_perp (offDiag_spaceTimeLaws hS) (offDiag_h0 hS) (bumpC hS ε t₁)
      (rotProp_bump hS hinv hε ht₁))

end Family

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.momentumMeasure_eq_perp_add
#print axioms Aperanton.OffDiagOSDatum.rotProp_perp
#print axioms Aperanton.OffDiagOSDatum.rotProp_bump
#print axioms Aperanton.OffDiagOSDatum.bump_halfspace
#print axioms Aperanton.OffDiagOSDatum.bump_cone
#print axioms Aperanton.OffDiagOSDatum.bump_perp_halfspace
#print axioms Aperanton.OffDiagOSDatum.bump_perp_shell
