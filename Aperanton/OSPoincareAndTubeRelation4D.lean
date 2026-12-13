/-
  Aperanton/OSPoincareAndTubeRelation4D.lean -- CONTINUUM FORWARD-TUBE SEMIGROUP OPERATOR `osTubeOp`
  AND `(0, 1)`-BOOST--TRANSLATION SEMIDIRECT POINCARE GROUP LAWS ON `OSHilbertC (osDataOfOffDiag hS)`.

  Serves: `DOCS/III-OS-POINCARE-GROUP-LAW-AND-TUBE-SEMIGROUP-4D-PREREGISTRATION.md`,
          `DOCS/III-THE-YANG-MILLS-RECORD-OF-2026-11-18-WHAT-THE-KERNEL-HOLDS-AND-WHAT-IS-LEFT-TO-PROVE.md`
          Section 5.2 rows (ix) and (x).

  Unconditional (Clay Spec Section 105): zero conditional wrapper structures, zero open-wall
  binders (`(UNB)`, `hoffB`, `hrot`, `hUrsell4_lb`, `TubeWall`), strictly flat `ℝ⁴` (`G_Newton = 0`).
  Every theorem takes at most `(S, hS : OffDiagOSHyp S, ho4)` (plus `OSHasMassGap` solely for
  `osTubeOp_massGap`).

  Honest Scope Boundary (Law 51):
    Proves unconditionally the continuum forward-tube operator `osTubeOp` satisfying `hTube_real`,
    `hTube_semigroup`, `hTube_massGap`, weak continuity on `ℝ⁴ × ClosedForwardCone4D`, coordinatewise
    holomorphy on `ForwardCone4D`, `O(3)`/`SO(3)` covariance, `(0, 1)`-boost covariance, and
    compatibility with `osSemigroup`, together with the full `(0, 1)`-boost--translation semidirect
    law `osBoost01 χ ∘ stOp x ∘ osBoost01 (-χ) = stOp (boost01 χ *ᵥ x)`, `ℝ⁴ ⋊ A₀₁` group law,
    Lorentz covariance of `momentumMeasure`, `O(2)_{23}` commutation, and two-sided controls
    (`coin`, `tele`, `wave`).
    Does NOT prove the remaining non-abelian `SO(3)`--`A₀₁` Cartan double-coset relation for
    rotations not fixing axis 1, Wightman multi-point reconstruction (§5.2 (xi)), lattice limits,
    or the 4D non-abelian continuum mass gap.

  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.OffDiagConeAll4D
import Aperanton.OffDiagPoincareSub4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.maxHeartbeats false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped ComplexConjugate FourierTransform

namespace Aperanton.OSPoincareAndTube4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.OffDiagBoostCurves Aperanton.SymmetricJet Aperanton.PolarPoint
open Aperanton.LorentzForwardTube4D Aperanton.BochnerUnitary
open Aperanton.ClaySpecEuclideanModel4D (modelS modelS_o4)
open Aperanton.ContinuumO4Restoration4D (rot01Orthogonal rot01Angle rot01Angle_zero rot01Angle_add)

noncomputable section

/-! ## Part 1. 1D Poisson/Cauchy Fourier Identity and Minkowski Cone/Shell Bounds -/

/-- Helper: `t ↦ exp(-|t|)` is integrable on `ℝ`. -/
lemma integrable_exp_neg_abs : Integrable (fun t : ℝ ↦ ((Real.exp (-|t|) : ℝ) : ℂ)) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ ((Real.exp (-|t|) : ℝ) : ℂ)) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic one_pos 0).ofReal.congr_fun (fun t ht ↦ ?_)
      measurableSet_Iic
    have hle : t ≤ 0 := ht
    simp [abs_of_nonpos hle]
  have h2 : IntegrableOn (fun t : ℝ ↦ ((Real.exp (-|t|) : ℝ) : ℂ)) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0).ofReal.congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioi
    have hpos : 0 < t := ht
    simp [abs_of_pos hpos]
  have hu : (Set.Iic (0 : ℝ)) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
  rw [← integrableOn_univ, ← hu]
  exact h1.union h2

/-- The 1D Fourier transform of `t ↦ exp(-|t|)` is `2 / (1 + (2 π ξ)^2)`. -/
lemma fourier_exp_neg_abs (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ ((Real.exp (-|t|) : ℝ) : ℂ)) ξ =
      ((2 / (1 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := by
  rw [Real.fourier_eq']
  have hint : Integrable (fun t : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * inner ℝ t ξ) * Complex.I) •
        ((Real.exp (-|t|) : ℝ) : ℂ)) := by
    refine integrable_exp_neg_abs.norm.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul
            continuous_const)).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_abs.neg))).aestronglyMeasurable
    · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsplit : ∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * inner ℝ t ξ) * Complex.I) •
        ((Real.exp (-|t|) : ℝ) : ℂ) =
      (∫ t in Set.Iic (0 : ℝ), Complex.exp (↑(-2 * Real.pi * inner ℝ t ξ) * Complex.I) •
          ((Real.exp (-|t|) : ℝ) : ℂ)) +
      (∫ t in Set.Ioi (0 : ℝ), Complex.exp (↑(-2 * Real.pi * inner ℝ t ξ) * Complex.I) •
          ((Real.exp (-|t|) : ℝ) : ℂ)) := by
    have hu : (Set.Iic (0 : ℝ)) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
    rw [← setIntegral_univ, ← hu, setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  rw [hsplit]
  set c : ℂ := ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
  have hIic : ∫ t in Set.Iic (0 : ℝ), Complex.exp (↑(-2 * Real.pi * inner ℝ t ξ) * Complex.I) •
        ((Real.exp (-|t|) : ℝ) : ℂ) = 1 / (1 - c) := by
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ t ξ) * Complex.I) •
          ((Real.exp (-|t|) : ℝ) : ℂ))
        (fun t : ℝ ↦ Complex.exp ((1 - c) * (t : ℂ))) (Set.Iic 0) := by
      intro t ht
      dsimp only
      have hle : t ≤ 0 := ht
      rw [smul_eq_mul, abs_of_nonpos hle, neg_neg, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [c, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr]
    have hre : (1 - c).re = 1 := by
      simp [c]
    rw [integral_exp_mul_complex_Iic (by rw [hre]; norm_num), Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
  have hIoi : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (↑(-2 * Real.pi * inner ℝ t ξ) * Complex.I) •
        ((Real.exp (-|t|) : ℝ) : ℂ) = 1 / (1 + c) := by
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ t ξ) * Complex.I) •
          ((Real.exp (-|t|) : ℝ) : ℂ))
        (fun t : ℝ ↦ Complex.exp ((-(1 + c)) * (t : ℂ))) (Set.Ioi 0) := by
      intro t ht
      dsimp only
      have hpos : 0 < t := ht
      rw [smul_eq_mul, abs_of_pos hpos, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [c, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hre : (-(1 + c)).re = -1 := by
      simp [c]
    rw [integral_exp_mul_complex_Ioi (by rw [hre]; norm_num), Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, div_neg, neg_div, neg_neg]
  rw [hIic, hIoi]
  have hne1 : (1 : ℂ) - c ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [c] at hre
  have hne2 : (1 : ℂ) + c ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [c] at hre
  have hden : ((1 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) = (1 - c) * (1 + c) := by
    simp only [c]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, hden]
  field_simp [hne1, hne2]
  ring

/-- **1D POISSON / CAUCHY FOURIER INTEGRAL (`integral_exp_mul_I_div_one_add_sq`):**
    For every real `a`,
    `∫ s : ℝ, exp(i s a) / (1 + s^2) ds = π exp(-|a|)`. -/
theorem integral_exp_mul_I_div_one_add_sq (a : ℝ) :
    ∫ s : ℝ, Complex.exp (Complex.I * (s : ℂ) * (a : ℂ)) / ((1 + s ^ 2 : ℝ) : ℂ) =
      (Real.pi : ℂ) * ((Real.exp (-|a|) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun t ↦ ((Real.exp (-|t|) : ℝ) : ℂ)
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_abs.neg)
  have hf_int : Integrable f := integrable_exp_neg_abs
  have hF_eq : 𝓕 f = fun ξ : ℝ ↦ ((2 / (1 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) :=
    funext fourier_exp_neg_abs
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hF_int : Integrable (𝓕 f) := by
    rw [hF_eq]
    have h1 : Integrable (fun ξ : ℝ ↦ (1 + (2 * Real.pi * ξ) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_mul_left' h2pi_pos.ne'
    have h2 : Integrable (fun ξ : ℝ ↦ 2 / (1 + (2 * Real.pi * ξ) ^ 2)) := by
      simpa [div_eq_mul_inv] using h1.const_mul (2 : ℝ)
    exact h2.ofReal
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) a
  rw [hF_eq, Real.fourierInv_eq'] at hinv
  have hscale : ∫ ξ : ℝ,
      Complex.exp (↑(2 * Real.pi * inner ℝ ξ a) * Complex.I) •
        ((2 / (1 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) =
      ((|2 * Real.pi|⁻¹ : ℝ) : ℂ) *
        ∫ s : ℝ, Complex.exp (Complex.I * (s : ℂ) * (a : ℂ)) *
          ((2 / (1 + s ^ 2) : ℝ) : ℂ) := by
    have hg := Measure.integral_comp_mul_left
      (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (a : ℂ)) * ((2 / (1 + s ^ 2) : ℝ) : ℂ))
      (2 * Real.pi)
    rw [Complex.real_smul, abs_inv] at hg
    rw [← hg]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 2
    simp only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  rw [hscale, abs_of_pos h2pi_pos] at hinv
  have hpull : ∫ s : ℝ, Complex.exp (Complex.I * (s : ℂ) * (a : ℂ)) *
        ((2 / (1 + s ^ 2) : ℝ) : ℂ) =
      (2 : ℂ) * ∫ s : ℝ, Complex.exp (Complex.I * (s : ℂ) * (a : ℂ)) / ((1 + s ^ 2 : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  rw [hpull] at hinv
  set J : ℂ := ∫ s : ℝ, Complex.exp (Complex.I * (s : ℂ) * (a : ℂ)) / ((1 + s ^ 2 : ℝ) : ℂ)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hfact : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((2 : ℂ) * J) = (Real.pi : ℂ)⁻¹ * J := by
    push_cast
    field_simp [hpi_ne]
  rw [hfact] at hinv
  calc J = (Real.pi : ℂ) * ((Real.pi : ℂ)⁻¹ * J) := by field_simp [hpi_ne]
    _ = (Real.pi : ℂ) * ((Real.exp (-|a|) : ℝ) : ℂ) := by rw [hinv]

/-- Reverse Cauchy--Schwarz on `ClosedForwardCone4D`: `q, y ∈ V̄₊ ⇒ ⟨q, y⟩_M ≥ 0`. -/
theorem minkowskiInner4_nonneg_of_cone {q y : Spacetime4}
    (hq : q ∈ ClosedForwardCone4D) (hy : y ∈ ClosedForwardCone4D) :
    0 ≤ minkowskiInner4 q y := by
  have hq0 := hq.1
  have hy0 := hy.1
  have hqs : q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 ≤ q 0 ^ 2 := by
    have h := hq.2; unfold minkowskiSq4 at h; linarith
  have hys : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 ≤ y 0 ^ 2 := by
    have h := hy.2; unfold minkowskiSq4 at h; linarith
  let d : ℝ := q 1 * y 1 + q 2 * y 2 + q 3 * y 3
  have hcs : d ^ 2 ≤ (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
    dsimp [d]
    nlinarith [sq_nonneg (q 1 * y 2 - q 2 * y 1),
      sq_nonneg (q 2 * y 3 - q 3 * y 2), sq_nonneg (q 3 * y 1 - q 1 * y 3)]
  have hbd : d ^ 2 ≤ (q 0 * y 0) ^ 2 := by
    have hmul : (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ≤
        q 0 ^ 2 * y 0 ^ 2 :=
      mul_le_mul hqs hys (by positivity) (by positivity)
    linarith [show q 0 ^ 2 * y 0 ^ 2 = (q 0 * y 0) ^ 2 by ring]
  have hprod : 0 ≤ q 0 * y 0 := mul_nonneg hq0 hy0
  have hd : d ≤ q 0 * y 0 := by
    nlinarith [sq_nonneg (d - q 0 * y 0), sq_nonneg (d + q 0 * y 0)]
  unfold minkowskiInner4
  dsimp [d] at hd
  linarith

/-- Reverse Cauchy--Schwarz on `PositiveMassShell4D Δ`:
    `q ∈ M_Δ^+` (`0 ≤ Δ`) and `y ∈ V̄₊` imply `Δ * properTime4D y ≤ ⟨q, y⟩_M`. -/
theorem minkowskiInner4_ge_mul_properTime {Δ : ℝ} (hΔ : 0 ≤ Δ) {q y : Spacetime4}
    (hq : q ∈ PositiveMassShell4D Δ) (hy : y ∈ ClosedForwardCone4D) :
    Δ * properTime4D y ≤ minkowskiInner4 q y := by
  have hq0 : 0 ≤ q 0 := hq.1.le
  have hy0 : 0 ≤ y 0 := hy.1
  have hmsq_q : Δ ^ 2 ≤ minkowskiSq4 q := hq.2
  have hmsq_y : 0 ≤ minkowskiSq4 y := hy.2
  let sq : ℝ := q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2
  let sy : ℝ := y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2
  let d : ℝ := q 1 * y 1 + q 2 * y 2 + q 3 * y 3
  have hcs : d ^ 2 ≤ sq * sy := by
    dsimp [d, sq, sy]
    nlinarith [sq_nonneg (q 1 * y 2 - q 2 * y 1),
      sq_nonneg (q 2 * y 3 - q 3 * y 2), sq_nonneg (q 3 * y 1 - q 1 * y 3)]
  have hsq_le : sq ≤ q 0 ^ 2 - Δ ^ 2 := by
    dsimp [sq]; unfold minkowskiSq4 at hmsq_q; linarith
  have hsy_eq : sy = y 0 ^ 2 - (properTime4D y) ^ 2 := by
    dsimp [sy]; unfold properTime4D; rw [Real.sq_sqrt hmsq_y]; unfold minkowskiSq4; ring
  have hpt0 : 0 ≤ properTime4D y := Real.sqrt_nonneg _
  have hΔ_le_q0 : Δ ≤ q 0 := by
    have h1 : Δ ^ 2 ≤ q 0 ^ 2 := by nlinarith [show 0 ≤ sq by positivity]
    nlinarith [sq_nonneg (q 0 - Δ), sq_nonneg (q 0 + Δ)]
  have hpt_le_y0 : properTime4D y ≤ y 0 := by
    have h1 : (properTime4D y) ^ 2 ≤ y 0 ^ 2 := by nlinarith [show 0 ≤ sy by positivity]
    nlinarith [sq_nonneg (y 0 - properTime4D y), sq_nonneg (y 0 + properTime4D y)]
  have hterm : 0 ≤ q 0 * y 0 - Δ * properTime4D y := by
    have h1 : Δ * properTime4D y ≤ q 0 * y 0 := mul_le_mul hΔ_le_q0 hpt_le_y0 hpt0 hq0
    linarith
  have hdiff : sq * sy ≤ (q 0 * y 0 - Δ * properTime4D y) ^ 2 := by
    have h1 : sq * sy ≤ (q 0 ^ 2 - Δ ^ 2) * (y 0 ^ 2 - (properTime4D y) ^ 2) := by
      rw [← hsy_eq]
      exact mul_le_mul_of_nonneg_right hsq_le (by positivity)
    have h2 : (q 0 * y 0 - Δ * properTime4D y) ^ 2 -
        (q 0 ^ 2 - Δ ^ 2) * (y 0 ^ 2 - (properTime4D y) ^ 2) =
        (q 0 * properTime4D y - Δ * y 0) ^ 2 := by ring
    nlinarith [sq_nonneg (q 0 * properTime4D y - Δ * y 0)]
  have hd : d ≤ q 0 * y 0 - Δ * properTime4D y := by
    have hbd : d ^ 2 ≤ (q 0 * y 0 - Δ * properTime4D y) ^ 2 := hcs.trans hdiff
    nlinarith [sq_nonneg (d - (q 0 * y 0 - Δ * properTime4D y)),
      sq_nonneg (d + (q 0 * y 0 - Δ * properTime4D y))]
  unfold minkowskiInner4
  dsimp [d] at hd
  linarith

/-- On `ClosedForwardCone4D`, every coordinate satisfies `|q μ| ≤ q 0`. -/
lemma abs_coord_le_zero_of_cone {q : Spacetime4} (hq : q ∈ ClosedForwardCone4D) (μ : Fin 4) :
    |q μ| ≤ q 0 := by
  have hq0 := hq.1
  have hsq : q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 ≤ q 0 ^ 2 := by
    have h := hq.2; unfold minkowskiSq4 at h; linarith
  rcases fin4_cases' μ with rfl | rfl | rfl | rfl
  · exact (abs_of_nonneg hq0).le
  · exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (q 2), sq_nonneg (q 3)]) hq0
  · exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (q 1), sq_nonneg (q 3)]) hq0
  · exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]) hq0

/-- Margin of an open forward-cone vector: `y 0 - √(y 1^2 + y 2^2 + y 3^2) > 0`. -/
def coneMargin (y : Spacetime4) : ℝ :=
  y 0 - Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)

lemma coneMargin_pos {y : Spacetime4} (hy : y ∈ ForwardCone4D) : 0 < coneMargin y := by
  unfold coneMargin
  have hsq : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 < y 0 ^ 2 := by
    have h := hy.2; unfold minkowskiSq4 at h; linarith
  have hlt : Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) < y 0 := by
    rw [Real.sqrt_lt' hy.1]
    exact hsq
  linarith

lemma minkowskiInner4_ge_coneMargin {q y : Spacetime4} (hq : q ∈ ClosedForwardCone4D) :
    coneMargin y * q 0 ≤ minkowskiInner4 q y := by
  have hq0 := hq.1
  have hqs : q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 ≤ q 0 ^ 2 := by
    have h := hq.2; unfold minkowskiSq4 at h; linarith
  let ry : ℝ := Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)
  have hry0 : 0 ≤ ry := Real.sqrt_nonneg _
  have hry2 : ry ^ 2 = y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := Real.sq_sqrt (by positivity)
  let d : ℝ := q 1 * y 1 + q 2 * y 2 + q 3 * y 3
  have hcs : d ^ 2 ≤ (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) * ry ^ 2 := by
    rw [hry2]
    dsimp [d]
    nlinarith [sq_nonneg (q 1 * y 2 - q 2 * y 1),
      sq_nonneg (q 2 * y 3 - q 3 * y 2), sq_nonneg (q 3 * y 1 - q 1 * y 3)]
  have hbd : d ^ 2 ≤ (q 0 * ry) ^ 2 := by
    have hm : (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) * ry ^ 2 ≤ q 0 ^ 2 * ry ^ 2 :=
      mul_le_mul_of_nonneg_right hqs (by positivity)
    linarith [show q 0 ^ 2 * ry ^ 2 = (q 0 * ry) ^ 2 by ring]
  have hd : d ≤ q 0 * ry := by
    have hp : 0 ≤ q 0 * ry := mul_nonneg hq0 hry0
    nlinarith [sq_nonneg (d - q 0 * ry), sq_nonneg (d + q 0 * ry)]
  unfold minkowskiInner4 coneMargin
  dsimp [d, ry] at hd ⊢
  linarith

/-- Elementary decay bound: for `0 < ε` and `0 ≤ x`, `x * exp(-ε x) ≤ 1 / (e * ε)`. -/
lemma mul_exp_neg_le {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    x * Real.exp (-(ε * x)) ≤ 1 / (Real.exp 1 * ε) := by
  have h1 : ε * x ≤ Real.exp (ε * x - 1) := by
    have := Real.add_one_le_exp (ε * x - 1)
    linarith
  have h2 : Real.exp (ε * x - 1) = Real.exp (ε * x) / Real.exp 1 := Real.exp_sub _ _
  rw [h2, le_div_iff₀ (Real.exp_pos 1)] at h1
  have h3 : (Real.exp 1 * ε) * x ≤ Real.exp (ε * x) := by linarith
  have h4 : Real.exp (-(ε * x)) = (Real.exp (ε * x))⁻¹ := Real.exp_neg _
  rw [h4, le_div_iff₀ (mul_pos (Real.exp_pos 1) hε)]
  have hpos : 0 < Real.exp (ε * x) := Real.exp_pos _
  have h5 : (x * (Real.exp (ε * x))⁻¹) * (Real.exp 1 * ε) =
      ((Real.exp 1 * ε) * x) / Real.exp (ε * x) := by
    rw [div_eq_mul_inv]
    ring
  rw [h5, div_le_one hpos]
  exact h3

/-- Two bounded linear operators on a complex Hilbert space with equal diagonal matrix elements
    are equal (via polarization). -/
lemma clm_eq_of_inner_self_eq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {A B : K →L[ℂ] K} (h : ∀ v : K, inner ℂ v (A v) = inner ℂ v (B v)) : A = B := by
  have h0 : ∀ v : K, inner ℂ v ((A - B) v) = 0 := fun v ↦ by
    rw [sub_apply, inner_sub_right, h v, sub_self]
  have hab : ∀ a b : K, inner ℂ a ((A - B) b) = 0 := fun a b ↦ by
    rw [inner_polarization (A - B) a b, h0, h0, h0, h0]
    ring
  apply ContinuousLinearMap.ext
  intro v
  have hvv := hab ((A - B) v) v
  rw [inner_self_eq_zero] at hvv
  exact sub_eq_zero.mp hvv

/-- A `ℂ`-linear continuous map commutes with real scalar multiplication. -/
lemma clm_real_smul {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] (T : K →L[ℂ] K') (r : ℝ) (v : K) :
    T (r • v) = r • T v := by
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

/-- Left-slot inner product commutes with Bochner integration. -/
lemma integral_inner_left {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → K} (hf : Integrable f μ) (ψ : K) :
    inner ℂ (∫ x, f x ∂μ) ψ = ∫ x, inner ℂ (f x) ψ ∂μ := by
  have h1 : inner ℂ ψ (∫ x, f x ∂μ) = ∫ x, inner ℂ ψ (f x) ∂μ :=
    (ContinuousLinearMap.integral_comp_comm (innerSL ℂ ψ) hf).symm
  have h2 := congrArg (starRingEnd ℂ) h1
  rw [inner_conj_symm, ← integral_conj] at h2
  rw [h2]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact inner_conj_symm (f x) ψ

/-- Continuity of the forward-tube Fourier-Laplace phase in momentum `q`. -/
lemma continuous_tubeExp (x y : Spacetime4) :
    Continuous (fun q : Spacetime4 ↦
      Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ) - (minkowskiInner4 q y : ℂ))) :=
  Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_minkowski.comp (continuous_const.prodMk continuous_id)))).sub
      (Complex.continuous_ofReal.comp
        (continuous_minkowski.comp (continuous_const.prodMk continuous_id))))

/-- Algebraic linearity of `minkowskiInner4` in the second argument. -/
lemma minkowskiInner4_add_right (q x y : Spacetime4) :
    minkowskiInner4 q (x + y) = minkowskiInner4 q x + minkowskiInner4 q y := by
  unfold minkowskiInner4
  simp only [Pi.add_apply]
  ring

lemma minkowskiInner4_smul_right (q x : Spacetime4) (s : ℝ) :
    minkowskiInner4 q (s • x) = s * minkowskiInner4 q x := by
  unfold minkowskiInner4
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma minkowskiInner4_neg_right (q x : Spacetime4) :
    minkowskiInner4 q (-x) = -minkowskiInner4 q x := by
  unfold minkowskiInner4
  simp only [Pi.neg_apply]
  ring

/-- Minkowski metric sign `η μ`: `+1` at `μ = 0` and `-1` at `μ = 1, 2, 3`. -/
def etaSign (μ : Fin 4) : ℝ := if μ = 0 then 1 else -1

lemma minkowskiInner4_eq_sum_etaSign (q x : Spacetime4) :
    minkowskiInner4 q x = ∑ μ : Fin 4, etaSign μ * q μ * x μ := by
  rw [Fin.sum_univ_four]
  unfold minkowskiInner4 etaSign
  simp
  ring

/-- Real part of a complex 4-vector `ζ : Fin 4 → ℂ` as a `Spacetime4`. -/
def reVec4 (ζ : Fin 4 → ℂ) : Spacetime4 := fun μ ↦ (ζ μ).re

/-! ## Part 2. Explicit Continuum Forward-Tube Operator `osTubeOp` (§5.2 (x)) -/

section TubeOp

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- Integrability of the Bochner integrand `s ↦ (1 + s^2)⁻¹ • U(s y) v`. -/
lemma integrable_tubeDecay_integrand (hS : OffDiagOSHyp S) (y : Spacetime4)
    (v : OSHilbertC (osDataOfOffDiag hS)) :
    Integrable (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) •
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) v) := by
  have hL := offDiag_spaceTimeLaws hS
  have hc1 : Continuous (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ)) := by
    refine continuous_const.div (continuous_const.add (continuous_pow 2)) fun s ↦ by
      positivity
  have hc2 : Continuous (fun s : ℝ ↦ stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) v) :=
    (continuous_stOp hL v).comp (continuous_id.smul continuous_const)
  refine (integrable_inv_one_add_sq.mul_const ‖v‖).mono' (hc1.smul hc2).aestronglyMeasurable
    (Eventually.of_forall fun s ↦ ?_)
  rw [norm_smul, norm_stOp hL, Real.norm_eq_abs, one_div, abs_of_pos (by positivity)]

/-- Raw vector action of the forward-tube damping operator via the 1D Poisson Bochner integral. -/
def osTubeDecayFun (hS : OffDiagOSHyp S) (y : Spacetime4)
    (v : OSHilbertC (osDataOfOffDiag hS)) : OSHilbertC (osDataOfOffDiag hS) :=
  (1 / Real.pi : ℝ) •
    ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) •
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) v

lemma osTubeDecayFun_add (hS : OffDiagOSHyp S) (y : Spacetime4)
    (u v : OSHilbertC (osDataOfOffDiag hS)) :
    osTubeDecayFun hS y (u + v) = osTubeDecayFun hS y u + osTubeDecayFun hS y v := by
  unfold osTubeDecayFun
  have e : (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) •
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) (u + v)) =
      fun s ↦ (1 / (1 + s ^ 2) : ℝ) •
        stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) u +
      (1 / (1 + s ^ 2) : ℝ) •
        stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) v := by
    funext s
    rw [map_add, smul_add]
  rw [e, integral_add (integrable_tubeDecay_integrand hS y u)
    (integrable_tubeDecay_integrand hS y v), smul_add]

lemma osTubeDecayFun_smul (hS : OffDiagOSHyp S) (y : Spacetime4) (c : ℂ)
    (v : OSHilbertC (osDataOfOffDiag hS)) :
    osTubeDecayFun hS y (c • v) = c • osTubeDecayFun hS y v := by
  unfold osTubeDecayFun
  have e : (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) •
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) (c • v)) =
      fun s ↦ c • ((1 / (1 + s ^ 2) : ℝ) •
        stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) v) := by
    funext s
    rw [map_smul, smul_comm]
  rw [e, integral_smul, smul_comm]

lemma norm_osTubeDecayFun_le (hS : OffDiagOSHyp S) (y : Spacetime4)
    (v : OSHilbertC (osDataOfOffDiag hS)) :
    ‖osTubeDecayFun hS y v‖ ≤ 1 * ‖v‖ := by
  have hL := offDiag_spaceTimeLaws hS
  unfold osTubeDecayFun
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr Real.pi_pos), one_mul]
  have h1 : ‖∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) •
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) v‖ ≤
      ∫ s : ℝ, ‖(1 / (1 + s ^ 2) : ℝ) •
        stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) v‖ :=
    norm_integral_le_integral_norm _
  have h2 : ∫ s : ℝ, ‖(1 / (1 + s ^ 2) : ℝ) •
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) v‖ = Real.pi * ‖v‖ := by
    have e : (fun s : ℝ ↦ ‖(1 / (1 + s ^ 2) : ℝ) •
        stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) v‖) =
        fun s ↦ (1 + s ^ 2)⁻¹ * ‖v‖ := by
      funext s
      rw [norm_smul, norm_stOp hL, Real.norm_eq_abs, one_div, abs_of_pos (by positivity)]
    rw [e, integral_mul_const, integral_univ_inv_one_add_sq]
  calc (1 / Real.pi) * ‖∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) •
          stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) v‖
      ≤ (1 / Real.pi) * (Real.pi * ‖v‖) := by
          rw [← h2]
          exact mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr Real.pi_pos).le
    _ = ‖v‖ := by field_simp [Real.pi_pos.ne']

/-- **THE FORWARD-TUBE DAMPING OPERATOR `osTubeDecay hS y`** (`e^{-y · P}` on `V̄₊`),
    defined unconditionally as a bounded contraction via the Poisson Bochner integral. -/
def osTubeDecay (hS : OffDiagOSHyp S) (y : Spacetime4) :
    OSHilbertC (osDataOfOffDiag hS) →L[ℂ] OSHilbertC (osDataOfOffDiag hS) :=
  LinearMap.mkContinuous
    { toFun := osTubeDecayFun hS y
      map_add' := osTubeDecayFun_add hS y
      map_smul' := osTubeDecayFun_smul hS y }
    1
    (norm_osTubeDecayFun_le hS y)

/-- **THE CONTINUUM FORWARD-TUBE OPERATOR `osTubeOp hS x y`** (`e^{i(x + i y) · P}` on `ℝ⁴ × V̄₊`),
    defined unconditionally on `OSHilbertC (osDataOfOffDiag hS)` from `hS : OffDiagOSHyp S` alone. -/
def osTubeOp (hS : OffDiagOSHyp S) (x y : Spacetime4) :
    OSHilbertC (osDataOfOffDiag hS) →L[ℂ] OSHilbertC (osDataOfOffDiag hS) :=
  (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x).comp (osTubeDecay hS y)

lemma osTubeOp_apply (hS : OffDiagOSHyp S) (x y : Spacetime4)
    (v : OSHilbertC (osDataOfOffDiag hS)) :
    osTubeOp hS x y v =
      (1 / Real.pi : ℝ) •
        ∫ s : ℝ, (1 / (1 + s ^ 2) : ℝ) •
          stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (x + s • y) v := by
  have hL := offDiag_spaceTimeLaws hS
  show stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x (osTubeDecayFun hS y v) = _
  unfold osTubeDecayFun
  rw [clm_real_smul,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_tubeDecay_integrand hS y v)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [clm_real_smul, stOp_add hL, ContinuousLinearMap.comp_apply]

/-- Contraction bound: `‖osTubeOp hS x y ψ‖ ≤ ‖ψ‖` for all `x, y : Spacetime4`. -/
theorem osTubeOp_norm_le (hS : OffDiagOSHyp S) (x y : Spacetime4)
    (ψ : OSHilbertC (osDataOfOffDiag hS)) :
    ‖osTubeOp hS x y ψ‖ ≤ ‖ψ‖ := by
  have hL := offDiag_spaceTimeLaws hS
  show ‖stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x (osTubeDecay hS y ψ)‖ ≤ ‖ψ‖
  rw [norm_stOp hL]
  have h := norm_osTubeDecayFun_le hS y ψ
  rw [one_mul] at h
  exact h

/-- **TARGET `hTube_real` (`osTubeOp_real`):** at `y = 0`, `osTubeOp hS x 0 = stOp U x`. -/
theorem osTubeOp_real (hS : OffDiagOSHyp S) (x : Spacetime4) :
    osTubeOp hS x 0 = stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x := by
  have hL := offDiag_spaceTimeLaws hS
  apply ContinuousLinearMap.ext
  intro v
  rw [osTubeOp_apply]
  have e : (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) •
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (x + s • (0 : Spacetime4)) v) =
      fun s : ℝ ↦ (1 + s ^ 2)⁻¹ • stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x v := by
    funext s
    rw [smul_zero, add_zero, one_div]
  rw [e, integral_smul_const, integral_univ_inv_one_add_sq, smul_smul,
    one_div_mul_cancel Real.pi_pos.ne', one_smul]

/-- Compatibility with `upcSub` of `OffDiagPoincareSub4D`. -/
theorem osTubeOp_real_eq_upcSub (hS : OffDiagOSHyp S) (hrot : ∀ M : O3, SpaceRotInv S M)
    (x : Spacetime4) :
    osTubeOp hS x 0 = upcSub hS hrot x 1 := by
  rw [osTubeOp_real]
  unfold upcSub stOp
  rw [so3ToO3_one, (offDiag_e3Laws hS hrot).trans]

/-- Vacuum invariance: `osTubeOp hS x y Ω = Ω`. -/
theorem osTubeOp_vacuum (hS : OffDiagOSHyp S) (x y : Spacetime4) :
    osTubeOp hS x y (osVacuumC (osDataOfOffDiag hS)) = osVacuumC (osDataOfOffDiag hS) := by
  have hL := offDiag_spaceTimeLaws hS
  rw [osTubeOp_apply]
  have e : (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) •
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (x + s • y)
        (osVacuumC (osDataOfOffDiag hS))) =
      fun s : ℝ ↦ (1 + s ^ 2)⁻¹ • osVacuumC (osDataOfOffDiag hS) := by
    funext s
    rw [stOp_vacuum hL, one_div]
  rw [e, integral_smul_const, integral_univ_inv_one_add_sq, smul_smul,
    one_div_mul_cancel Real.pi_pos.ne', one_smul]

/-- `stOp U a` commutes with `osTubeOp hS x y`. -/
lemma osTubeOp_commute_stOp (hS : OffDiagOSHyp S) (x y a : Spacetime4) :
    (osTubeOp hS x y).comp (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) a) =
      (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) a).comp (osTubeOp hS x y) := by
  have hL := offDiag_spaceTimeLaws hS
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, osTubeOp_apply]
  rw [clm_real_smul]
  have hint : Integrable (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) •
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (x + s • y) v) := by
    have h1 := integrable_tubeDecay_integrand hS y v
    have h2 := (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x).integrable_comp h1
    refine h2.congr (Eventually.of_forall fun s ↦ ?_)
    show stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x
        ((1 / (1 + s ^ 2) : ℝ) • stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) v) = _
    dsimp only
    rw [clm_real_smul, ← ContinuousLinearMap.comp_apply, ← stOp_add hL]
  rw [← ContinuousLinearMap.integral_comp_comm _ hint]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [clm_real_smul]
  congr 1
  have h1 := stOp_add hL (x + s • y) a
  have h2 := stOp_add hL a (x + s • y)
  have heq : x + s • y + a = a + (x + s • y) := add_comm _ _
  rw [← ContinuousLinearMap.comp_apply, ← h1, heq, h2, ContinuousLinearMap.comp_apply]

/-- Adjoint of `stOp U a` is `stOp U (-a)`. -/
lemma inner_stOp_adj (hS : OffDiagOSHyp S) (a : Spacetime4)
    (φ ψ : OSHilbertC (osDataOfOffDiag hS)) :
    inner ℂ φ (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) a ψ) =
      inner ℂ (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (-a) φ) ψ := by
  have hL := offDiag_spaceTimeLaws hS
  have h := inner_stOp hL (-a) φ (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) a ψ)
  rw [← ContinuousLinearMap.comp_apply, ← stOp_add hL, neg_add_cancel, stOp_zero hL] at h
  exact h.symm

/-- Adjoint law: `⟪φ, osTubeOp hS x y ψ⟫ = ⟪osTubeOp hS (-x) y φ, ψ⟫`, and
    `(osTubeOp hS x y).adjoint = osTubeOp hS (-x) y`. -/
theorem osTubeOp_inner_adjoint (hS : OffDiagOSHyp S) (x y : Spacetime4)
    (φ ψ : OSHilbertC (osDataOfOffDiag hS)) :
    inner ℂ φ (osTubeOp hS x y ψ) = inner ℂ (osTubeOp hS (-x) y φ) ψ := by
  have hL := offDiag_spaceTimeLaws hS
  have hint : ∀ (a : Spacetime4) (w : OSHilbertC (osDataOfOffDiag hS)),
      Integrable (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) •
        stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (a + s • y) w) := fun a w ↦ by
    have h2 := (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) a).integrable_comp
      (integrable_tubeDecay_integrand hS y w)
    refine h2.congr (Eventually.of_forall fun s ↦ ?_)
    show stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) a
        ((1 / (1 + s ^ 2) : ℝ) • stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) w) = _
    dsimp only
    rw [clm_real_smul, ← ContinuousLinearMap.comp_apply, ← stOp_add hL]
  rw [osTubeOp_apply, osTubeOp_apply, inner_real_smul_right, inner_real_smul_left,
    ← integral_inner (hint x ψ) φ, integral_inner_left (hint (-x) φ) ψ]
  congr 1
  have hneg : ∫ s : ℝ, inner ℂ ((1 / (1 + (-s) ^ 2) : ℝ) •
        stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (-x + (-s) • y) φ) ψ =
      ∫ s : ℝ, inner ℂ ((1 / (1 + s ^ 2) : ℝ) •
        stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (-x + s • y) φ) ψ := by
    have h := Measure.integral_comp_mul_left
      (g := fun s : ℝ ↦ inner ℂ ((1 / (1 + s ^ 2) : ℝ) •
        stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (-x + s • y) φ) ψ) (-1 : ℝ)
    simpa using h
  rw [← hneg]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [inner_real_smul_right, inner_real_smul_left, inner_stOp_adj hS]
  congr 2
  · ring
  · have e : -(x + s • y) = -x + (-s) • y := by rw [neg_add, neg_smul]
    rw [e]

theorem osTubeOp_adjoint (hS : OffDiagOSHyp S) (x y : Spacetime4) :
    ContinuousLinearMap.adjoint (osTubeOp hS x y) = osTubeOp hS (-x) y := by
  apply ContinuousLinearMap.ext
  intro φ
  apply ext_inner_right ℂ
  intro ψ
  rw [ContinuousLinearMap.adjoint_inner_left, osTubeOp_inner_adjoint]

/-- **TARGET `hTube_lorentz` ON `O(3)` / `SO(3)` (`osTubeOp_rot_cov`):**
    Spatial rotations conjugate `osTubeOp hS x y` to `osTubeOp hS (blockSO3Mat M *ᵥ x) (blockSO3Mat M *ᵥ y)`. -/
theorem osTubeOp_rot_cov (hS : OffDiagOSHyp S) (M : O3)
    (hinv : SpaceRotInv S M) (hinv_inv : SpaceRotInv S M⁻¹) (x y : Spacetime4) :
    (Cx.map (rotOp hS M hinv_inv)).comp
        ((osTubeOp hS x y).comp (Cx.map (rotOp hS M⁻¹ (by rwa [inv_inv])))) =
      osTubeOp hS (Matrix.mulVec (blockSO3Mat M.1) x) (Matrix.mulVec (blockSO3Mat M.1) y) := by
  have hL := offDiag_spaceTimeLaws hS
  have hrot_st : ∀ (a : Spacetime4) (w : OSHilbertC (osDataOfOffDiag hS)),
      Cx.map (rotOp hS M hinv_inv) (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) a w) =
        stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (Matrix.mulVec (blockSO3Mat M.1) a)
          (Cx.map (rotOp hS M hinv_inv) w) := by
    intro a w
    show Cx.map (rotOp hS M hinv_inv)
        (osST (osDataOfOffDiag hS) (spaceOp hS) (-(a 0)) (spacePart a) w) =
      osST (osDataOfOffDiag hS) (spaceOp hS) (-(Matrix.mulVec (blockSO3Mat M.1) a 0))
        (spacePart (Matrix.mulVec (blockSO3Mat M.1) a)) (Cx.map (rotOp hS M hinv_inv) w)
    have hcomm : Cx.map (rotOp hS M hinv_inv) *
          osST (osDataOfOffDiag hS) (spaceOp hS) (-(a 0)) (spacePart a) =
        osST (osDataOfOffDiag hS) (spaceOp hS) (-(a 0)) (Matrix.mulVec M.1 (spacePart a)) *
          Cx.map (rotOp hS M hinv_inv) := by
      unfold osST
      calc Cx.map (rotOp hS M hinv_inv) *
            (osRealTime (osDataOfOffDiag hS) (-(a 0)) * Cx.map (spaceOp hS (spacePart a)))
          = (Cx.map (rotOp hS M hinv_inv) * osRealTime (osDataOfOffDiag hS) (-(a 0))) *
              Cx.map (spaceOp hS (spacePart a)) := by rw [mul_assoc]
        _ = (osRealTime (osDataOfOffDiag hS) (-(a 0)) * Cx.map (rotOp hS M hinv_inv)) *
              Cx.map (spaceOp hS (spacePart a)) := by rw [rotOp_commute_realTime]
        _ = osRealTime (osDataOfOffDiag hS) (-(a 0)) *
              (Cx.map (rotOp hS M hinv_inv) * Cx.map (spaceOp hS (spacePart a))) := by rw [mul_assoc]
        _ = osRealTime (osDataOfOffDiag hS) (-(a 0)) *
              (Cx.map (spaceOp hS (Matrix.mulVec M.1 (spacePart a))) *
                Cx.map (rotOp hS M hinv_inv)) := by
            rw [← Cx.map_mul, rotOp_spaceOp, Cx.map_mul]
        _ = osRealTime (osDataOfOffDiag hS) (-(a 0)) *
              Cx.map (spaceOp hS (Matrix.mulVec M.1 (spacePart a))) *
              Cx.map (rotOp hS M hinv_inv) := by rw [mul_assoc]
    have h0 : Matrix.mulVec (blockSO3Mat M.1) a 0 = a 0 := blockSO3Mat_mulVec_zero M.1 a
    have hs : spacePart (Matrix.mulVec (blockSO3Mat M.1) a) = Matrix.mulVec M.1 (spacePart a) := by
      funext k
      exact blockSO3Mat_mulVec_succ M.1 a k
    rw [h0, hs]
    exact congrFun (congrArg DFunLike.coe hcomm) w
  have hcancel : ∀ w : OSHilbertC (osDataOfOffDiag hS),
      Cx.map (rotOp hS M hinv_inv) (Cx.map (rotOp hS M⁻¹ (by rwa [inv_inv])) w) = w := by
    intro w
    have hmul : rotOp hS M hinv_inv * rotOp hS M⁻¹ (by rwa [inv_inv]) = 1 := by
      refine os_clm_ext (osDataOfOffDiag hS) fun z ↦ ?_
      show rotOp hS M hinv_inv (rotOp hS M⁻¹ (by rwa [inv_inv]) (osEmbed (osDataOfOffDiag hS) z)) =
        osEmbed (osDataOfOffDiag hS) z
      rw [rotOp_embed, rotOp_embed, ← rotLin_mul, mul_inv_cancel, rotLin_one]
    have h2 : (Cx.map (rotOp hS M hinv_inv) * Cx.map (rotOp hS M⁻¹ (by rwa [inv_inv]))) w = w := by
      rw [← Cx.map_mul, hmul, Cx.map_one]
      rfl
    exact h2
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, osTubeOp_apply]
  have hint : Integrable (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) •
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (x + s • y)
        (Cx.map (rotOp hS M⁻¹ (by rwa [inv_inv])) v)) := by
    have h2 := (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x).integrable_comp
      (integrable_tubeDecay_integrand hS y (Cx.map (rotOp hS M⁻¹ (by rwa [inv_inv])) v))
    refine h2.congr (Eventually.of_forall fun s ↦ ?_)
    show stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x
        ((1 / (1 + s ^ 2) : ℝ) • stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) _) = _
    dsimp only
    rw [clm_real_smul, ← ContinuousLinearMap.comp_apply, ← stOp_add hL]
  rw [clm_real_smul, ← ContinuousLinearMap.integral_comp_comm _ hint]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [clm_real_smul, hrot_st, hcancel, Matrix.mulVec_add, Matrix.mulVec_smul]

/-- **UNCONDITIONAL DIAGONAL SPECTRAL INTEGRAL (NO `ho4` NEEDED):**
    `⟪v, osTubeOp hS x y v⟫ = ∫ exp(i ⟨q, x⟩_M) * exp(-|⟨q, y⟩_M|) dμ_v(q)`. -/
theorem osTubeOp_inner_diag_abs (hS : OffDiagOSHyp S) (x y : Spacetime4)
    (v : OSHilbertC (osDataOfOffDiag hS)) :
    inner ℂ v (osTubeOp hS x y v) =
      ∫ q : Spacetime4,
        Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) *
          ((Real.exp (-|minkowskiInner4 q y|) : ℝ) : ℂ)
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS) v) := by
  have hL := offDiag_spaceTimeLaws hS
  have hint : Integrable (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) •
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (x + s • y) v) := by
    have h2 := (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x).integrable_comp
      (integrable_tubeDecay_integrand hS y v)
    refine h2.congr (Eventually.of_forall fun s ↦ ?_)
    show stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x
        ((1 / (1 + s ^ 2) : ℝ) • stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) v) = _
    dsimp only
    rw [clm_real_smul, ← ContinuousLinearMap.comp_apply, ← stOp_add hL]
  rw [osTubeOp_apply, inner_real_smul_right, ← integral_inner hint v]
  have hstep1 : ∫ s : ℝ, inner ℂ v ((1 / (1 + s ^ 2) : ℝ) •
        stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (x + s • y) v) =
      ∫ s : ℝ, ∫ q : Spacetime4,
        ((1 / (1 + s ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (minkowskiInner4 q (x + s • y) : ℂ))
        ∂(momentumMeasure hL v) := by
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [inner_real_smul_right, momentumMeasure_spec hL v (x + s • y), ← integral_const_mul]
  rw [hstep1]
  have hprod_int : Integrable (Function.uncurry fun (s : ℝ) (q : Spacetime4) ↦
      ((1 / (1 + s ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (minkowskiInner4 q (x + s • y) : ℂ)))
      ((volume : Measure ℝ).prod (momentumMeasure hL v)) := by
    have hcont : Continuous (Function.uncurry fun (s : ℝ) (q : Spacetime4) ↦
        ((1 / (1 + s ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (minkowskiInner4 q (x + s • y) : ℂ))) := by
      have hc1 : Continuous (fun p : ℝ × Spacetime4 ↦ ((1 / (1 + p.1 ^ 2) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_const.div (continuous_const.add (continuous_fst.pow 2)) fun p ↦ by
            positivity)
      have hc2 : Continuous (fun p : ℝ × Spacetime4 ↦
          minkowskiInner4 p.2 (x + p.1 • y)) :=
        continuous_minkowski.comp
          ((continuous_const.add (continuous_fst.smul continuous_const)).prodMk continuous_snd)
      exact hc1.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hc2)))
    have hdom : Integrable (fun p : ℝ × Spacetime4 ↦ (1 + p.1 ^ 2)⁻¹ * (1 : ℝ))
        ((volume : Measure ℝ).prod (momentumMeasure hL v)) :=
      integrable_inv_one_add_sq.mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ⟨s, q⟩ ↦ ?_)
    show ‖((1 / (1 + s ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (minkowskiInner4 q (x + s • y) : ℂ))‖ ≤
      (1 + s ^ 2)⁻¹ * 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_div, abs_of_pos (by positivity),
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [integral_integral_swap hprod_int, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  dsimp only
  have hinner : ∫ s : ℝ, ((1 / (1 + s ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (minkowskiInner4 q (x + s • y) : ℂ)) =
      Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) *
        ∫ s : ℝ, Complex.exp (Complex.I * (s : ℂ) * (minkowskiInner4 q y : ℂ)) /
          ((1 + s ^ 2 : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [minkowskiInner4_add_right, minkowskiInner4_smul_right]
    push_cast
    rw [mul_add, Complex.exp_add]
    have e : Complex.I * ((s : ℂ) * (minkowskiInner4 q y : ℂ)) =
        Complex.I * (s : ℂ) * (minkowskiInner4 q y : ℂ) := by ring
    rw [e]
    ring
  rw [hinner, integral_exp_mul_I_div_one_add_sq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [Complex.ofReal_div, Complex.ofReal_one]
  field_simp [hpi]

/-- **DIAGONAL SPECTRAL INTEGRAL OF `osTubeOp x₁ y₁ ∘ osTubeOp x₂ y₂` (NO `ho4` NEEDED):**
    `⟪v, osTubeOp x₁ y₁ (osTubeOp x₂ y₂ v)⟫ = ∫ exp(i ⟨q, x₁ + x₂⟩_M) exp(-|⟨q,y₁⟩_M| - |⟨q,y₂⟩_M|) dμ_v`. -/
lemma osTubeOp_comp_inner_diag_abs (hS : OffDiagOSHyp S) (x₁ y₁ x₂ y₂ : Spacetime4)
    (v : OSHilbertC (osDataOfOffDiag hS)) :
    inner ℂ v (((osTubeOp hS x₁ y₁).comp (osTubeOp hS x₂ y₂)) v) =
      ∫ q : Spacetime4,
        Complex.exp (Complex.I * (minkowskiInner4 q (x₁ + x₂) : ℂ)) *
          (((Real.exp (-|minkowskiInner4 q y₁|) : ℝ) : ℂ) *
            ((Real.exp (-|minkowskiInner4 q y₂|) : ℝ) : ℂ))
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS) v) := by
  have hL := offDiag_spaceTimeLaws hS
  have hint1 : Integrable (fun s₁ : ℝ ↦ (1 / (1 + s₁ ^ 2) : ℝ) •
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (x₁ + s₁ • y₁) (osTubeOp hS x₂ y₂ v)) := by
    have h2 := (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x₁).integrable_comp
      (integrable_tubeDecay_integrand hS y₁ (osTubeOp hS x₂ y₂ v))
    refine h2.congr (Eventually.of_forall fun s₁ ↦ ?_)
    show stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x₁
        ((1 / (1 + s₁ ^ 2) : ℝ) • stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s₁ • y₁) _) = _
    dsimp only
    rw [clm_real_smul, ← ContinuousLinearMap.comp_apply, ← stOp_add hL]
  rw [ContinuousLinearMap.comp_apply, osTubeOp_apply hS x₁ y₁, inner_real_smul_right,
    ← integral_inner hint1 v]
  have hstep1 : ∫ s₁ : ℝ, inner ℂ v ((1 / (1 + s₁ ^ 2) : ℝ) •
        stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (x₁ + s₁ • y₁) (osTubeOp hS x₂ y₂ v)) =
      ∫ s₁ : ℝ, ∫ q : Spacetime4,
        ((1 / (1 + s₁ ^ 2) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (minkowskiInner4 q ((x₁ + s₁ • y₁) + x₂) : ℂ)) *
            ((Real.exp (-|minkowskiInner4 q y₂|) : ℝ) : ℂ))
        ∂(momentumMeasure hL v) := by
    refine integral_congr_ae (Eventually.of_forall fun s₁ ↦ ?_)
    dsimp only
    rw [inner_real_smul_right]
    have hcomp_st : stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (x₁ + s₁ • y₁)
        (osTubeOp hS x₂ y₂ v) = osTubeOp hS ((x₁ + s₁ • y₁) + x₂) y₂ v := by
      unfold osTubeOp
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← stOp_add hL,
        ContinuousLinearMap.comp_apply]
    rw [hcomp_st, osTubeOp_inner_diag_abs hS, ← integral_const_mul]
  rw [hstep1]
  have hprod_int : Integrable (Function.uncurry fun (s₁ : ℝ) (q : Spacetime4) ↦
      ((1 / (1 + s₁ ^ 2) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (minkowskiInner4 q ((x₁ + s₁ • y₁) + x₂) : ℂ)) *
          ((Real.exp (-|minkowskiInner4 q y₂|) : ℝ) : ℂ)))
      ((volume : Measure ℝ).prod (momentumMeasure hL v)) := by
    have hcont : Continuous (Function.uncurry fun (s₁ : ℝ) (q : Spacetime4) ↦
        ((1 / (1 + s₁ ^ 2) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (minkowskiInner4 q ((x₁ + s₁ • y₁) + x₂) : ℂ)) *
            ((Real.exp (-|minkowskiInner4 q y₂|) : ℝ) : ℂ))) := by
      have hc1 : Continuous (fun p : ℝ × Spacetime4 ↦ ((1 / (1 + p.1 ^ 2) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_const.div (continuous_const.add (continuous_fst.pow 2)) fun p ↦ by
            positivity)
      have hc2 : Continuous (fun p : ℝ × Spacetime4 ↦
          minkowskiInner4 p.2 ((x₁ + p.1 • y₁) + x₂)) :=
        continuous_minkowski.comp
          (((continuous_const.add (continuous_fst.smul continuous_const)).add continuous_const).prodMk
            continuous_snd)
      have hc3 : Continuous (fun p : ℝ × Spacetime4 ↦
          ((Real.exp (-|minkowskiInner4 p.2 y₂|) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_minkowski.comp (continuous_const.prodMk continuous_snd)).abs.neg))
      exact hc1.mul ((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hc2))).mul hc3)
    have hdom : Integrable (fun p : ℝ × Spacetime4 ↦ (1 + p.1 ^ 2)⁻¹ * (1 : ℝ))
        ((volume : Measure ℝ).prod (momentumMeasure hL v)) :=
      integrable_inv_one_add_sq.mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ⟨s₁, q⟩ ↦ ?_)
    show ‖((1 / (1 + s₁ ^ 2) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (minkowskiInner4 q ((x₁ + s₁ • y₁) + x₂) : ℂ)) *
          ((Real.exp (-|minkowskiInner4 q y₂|) : ℝ) : ℂ))‖ ≤ (1 + s₁ ^ 2)⁻¹ * 1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, one_div,
      abs_of_pos (by positivity), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-|minkowskiInner4 q y₂|) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith [abs_nonneg (minkowskiInner4 q y₂)]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  rw [integral_integral_swap hprod_int, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  dsimp only
  have hinner : ∫ s₁ : ℝ, ((1 / (1 + s₁ ^ 2) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (minkowskiInner4 q ((x₁ + s₁ • y₁) + x₂) : ℂ)) *
          ((Real.exp (-|minkowskiInner4 q y₂|) : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * (minkowskiInner4 q (x₁ + x₂) : ℂ)) *
        ((Real.exp (-|minkowskiInner4 q y₂|) : ℝ) : ℂ)) *
        ∫ s₁ : ℝ, Complex.exp (Complex.I * (s₁ : ℂ) * (minkowskiInner4 q y₁ : ℂ)) /
          ((1 + s₁ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s₁ ↦ ?_)
    dsimp only
    have evec : (x₁ + s₁ • y₁) + x₂ = (x₁ + x₂) + s₁ • y₁ := by abel
    rw [evec, minkowskiInner4_add_right, minkowskiInner4_smul_right]
    push_cast
    rw [mul_add, Complex.exp_add]
    have e : Complex.I * ((s₁ : ℂ) * (minkowskiInner4 q y₁ : ℂ)) =
        Complex.I * (s₁ : ℂ) * (minkowskiInner4 q y₁ : ℂ) := by ring
    rw [e]
    ring
  rw [hinner, integral_exp_mul_I_div_one_add_sq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [Complex.ofReal_div, Complex.ofReal_one]
  field_simp [hpi]

/-- **DIAGONAL SPECTRAL IDENTITY ON THE CLOSED FORWARD CONE (`osTubeOp_inner_diag`):**
    Under `O(4)` invariance, for every `y ∈ ClosedForwardCone4D`,
    `⟪v, osTubeOp hS x y v⟫ = ∫ exp(i ⟨q, x⟩_M - ⟨q, y⟩_M) dμ_v(q)`. -/
theorem osTubeOp_inner_diag (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x : Spacetime4) {y : Spacetime4} (hy : y ∈ ClosedForwardCone4D)
    (v : OSHilbertC (osDataOfOffDiag hS)) :
    inner ℂ v (osTubeOp hS x y v) =
      ∫ q : Spacetime4,
        Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ) - (minkowskiInner4 q y : ℂ))
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS) v) := by
  rw [osTubeOp_inner_diag_abs hS x y v]
  have hae : ∀ᵐ q ∂(momentumMeasure (offDiag_spaceTimeLaws hS) v), q ∈ ClosedForwardCone4D := by
    rw [ae_iff]
    exact cone_all hS ho4 v
  refine integral_congr_ae ?_
  filter_upwards [hae] with q hq
  have hnn : 0 ≤ minkowskiInner4 q y := minkowskiInner4_nonneg_of_cone hq hy
  rw [abs_of_nonneg hnn, Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add,
    ← sub_eq_add_neg]

/-- **COMPATIBILITY WITH THE OS EUCLIDEAN SEMIGROUP (`osTubeOp_timeAxis_eq_osSemigroup`):**
    For `0 ≤ t`, `osTubeOp hS 0 (timeVec t) = Cx.map (osSemigroup (osDataOfOffDiag hS) t)`. -/
theorem osTubeOp_timeAxis_eq_osSemigroup (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {t : ℝ} (ht : 0 ≤ t) :
    osTubeOp hS 0 (timeVec t) = Cx.map (osSemigroup (osDataOfOffDiag hS) t) := by
  rcases ht.eq_or_lt with rfl | hpos
  · have htv0 : timeVec 0 = 0 := by
      funext μ; unfold timeVec; split_ifs <;> rfl
    rw [htv0, osTubeOp_real, stOp_zero (offDiag_spaceTimeLaws hS),
      osSemigroup_zero (osDataOfOffDiag hS)]
    change 1 = Cx.map 1
    rw [Cx.map_one]
  · refine clm_eq_of_inner_self_eq fun v ↦ ?_
    have hcone : timeVec t ∈ ClosedForwardCone4D := by
      refine ⟨hpos.le, ?_⟩
      unfold minkowskiSq4 timeVec
      simp
      positivity
    rw [osTubeOp_inner_diag hS ho4 0 hcone v]
    have hsem := inner_semigroup_stOp_eq_integral (offDiag_spaceTimeLaws hS) (offDiag_h0 hS) v hpos 0
    rw [stOp_zero (offDiag_spaceTimeLaws hS)] at hsem
    change _ = inner ℂ v (Cx.map (osSemigroup (osDataOfOffDiag hS) t)
        ((1 : OSHilbertC (osDataOfOffDiag hS) →L[ℂ] OSHilbertC (osDataOfOffDiag hS)) v))
    rw [hsem]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [minkowskiInner4_right_zero, minkowskiInner4_right_timeVec, Complex.ofReal_zero, mul_zero,
      zero_sub, Complex.exp_zero, mul_one, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_mul]
    congr 2
    rw [← Complex.ofReal_mul, mul_comm]

/-- **TARGET `hTube_semigroup` (`osTubeOp_semigroup`):**
    Under `O(4)` invariance, for all `y₁, y₂ ∈ ClosedForwardCone4D`,
    `osTubeOp hS (x₁ + x₂) (y₁ + y₂) = (osTubeOp hS x₁ y₁).comp (osTubeOp hS x₂ y₂)`. -/
theorem osTubeOp_semigroup (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x₁ y₁ x₂ y₂ : Spacetime4) (hy₁ : y₁ ∈ ClosedForwardCone4D)
    (hy₂ : y₂ ∈ ClosedForwardCone4D) :
    osTubeOp hS (x₁ + x₂) (y₁ + y₂) = (osTubeOp hS x₁ y₁).comp (osTubeOp hS x₂ y₂) := by
  refine clm_eq_of_inner_self_eq fun v ↦ ?_
  rw [osTubeOp_inner_diag hS ho4 (x₁ + x₂) (add_mem_closedForwardCone4D hy₁ hy₂) v,
    osTubeOp_comp_inner_diag_abs hS x₁ y₁ x₂ y₂ v]
  have hae : ∀ᵐ q ∂(momentumMeasure (offDiag_spaceTimeLaws hS) v), q ∈ ClosedForwardCone4D := by
    rw [ae_iff]
    exact cone_all hS ho4 v
  refine integral_congr_ae ?_
  filter_upwards [hae] with q hq
  have h1 : 0 ≤ minkowskiInner4 q y₁ := minkowskiInner4_nonneg_of_cone hq hy₁
  have h2 : 0 ≤ minkowskiInner4 q y₂ := minkowskiInner4_nonneg_of_cone hq hy₂
  rw [abs_of_nonneg h1, abs_of_nonneg h2, minkowskiInner4_add_right, minkowskiInner4_add_right,
    Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_neg,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **TARGET `hTube_massGap` (`osTubeOp_massGap`):**
    Under `O(4)` invariance and `OSHasMassGap (osDataOfOffDiag hS) Δ`, for every `ψ ⊥ Ω`,
    every `x : Spacetime4`, and every `y ∈ ClosedForwardCone4D`:
    `‖osTubeOp hS x y ψ‖ ≤ exp(-Δ * properTime4D y) * ‖ψ‖`. -/
theorem osTubeOp_massGap (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ)
    (ψ : OSHilbertC (osDataOfOffDiag hS))
    (hψ : inner ℂ (osVacuumC (osDataOfOffDiag hS)) ψ = 0)
    (x : Spacetime4) {y : Spacetime4} (hy : y ∈ ClosedForwardCone4D) :
    ‖osTubeOp hS x y ψ‖ ≤ Real.exp (-Δ * properTime4D y) * ‖ψ‖ := by
  have hL := offDiag_spaceTimeLaws hS
  have hnorm_sq : ‖osTubeOp hS x y ψ‖ ^ 2 =
      ∫ q : Spacetime4, Real.exp (-(2 * minkowskiInner4 q y))
        ∂(momentumMeasure hL ψ) := by
    have h1 : ((‖osTubeOp hS x y ψ‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (osTubeOp hS x y ψ) (osTubeOp hS x y ψ) := (inner_self_ofReal _).symm
    have h2 : inner ℂ (osTubeOp hS x y ψ) (osTubeOp hS x y ψ) =
        inner ℂ ψ (osTubeOp hS 0 (y + y) ψ) := by
      have hadj := osTubeOp_inner_adjoint hS (-x) y ψ (osTubeOp hS x y ψ)
      rw [neg_neg] at hadj
      rw [← hadj]
      have hsem := osTubeOp_semigroup hS ho4 (-x) y x y hy hy
      rw [neg_add_cancel] at hsem
      rw [← ContinuousLinearMap.comp_apply, ← hsem]
    have h3 := congrArg Complex.re (h1.trans (h2.trans
      (osTubeOp_inner_diag hS ho4 0 (add_mem_closedForwardCone4D hy hy) ψ)))
    rw [Complex.ofReal_re] at h3
    have hint_c : Integrable (fun q : Spacetime4 ↦
        Complex.exp (Complex.I * (minkowskiInner4 q 0 : ℂ) - (minkowskiInner4 q (y + y) : ℂ)))
        (momentumMeasure hL ψ) := by
      have hae : ∀ᵐ q ∂(momentumMeasure hL ψ), q ∈ ClosedForwardCone4D := by
        rw [ae_iff]
        exact cone_all hS ho4 ψ
      refine Integrable.of_bound (continuous_tubeExp 0 (y + y)).aestronglyMeasurable 1 ?_
      filter_upwards [hae] with q hq
      rw [minkowskiInner4_right_zero, Complex.ofReal_zero, mul_zero, zero_sub,
        ← Complex.ofReal_neg, Complex.norm_exp_ofReal, Real.exp_le_one_iff]
      linarith [minkowskiInner4_nonneg_of_cone hq (add_mem_closedForwardCone4D hy hy)]
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c] at h3
    rw [h3]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [Complex.reCLM_apply, minkowskiInner4_right_zero, Complex.ofReal_zero, mul_zero,
      zero_sub, minkowskiInner4_add_right, ← two_mul, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  have hae_shell : ∀ᵐ q ∂(momentumMeasure hL ψ), q ∈ PositiveMassShell4D Δ := by
    rw [ae_iff]
    exact shell_all hS ho4 hgap ψ hψ
  have hint_l : Integrable (fun q : Spacetime4 ↦ Real.exp (-(2 * minkowskiInner4 q y)))
      (momentumMeasure hL ψ) := by
    have hae : ∀ᵐ q ∂(momentumMeasure hL ψ), q ∈ ClosedForwardCone4D := by
      rw [ae_iff]
      exact cone_all hS ho4 ψ
    refine Integrable.of_bound
      (Real.continuous_exp.comp
        (continuous_const.mul
          (continuous_minkowski.comp (continuous_const.prodMk continuous_id))).neg).aestronglyMeasurable
      1 ?_
    filter_upwards [hae] with q hq
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [minkowskiInner4_nonneg_of_cone hq hy]
  have hle_int : ∫ q : Spacetime4, Real.exp (-(2 * minkowskiInner4 q y))
        ∂(momentumMeasure hL ψ) ≤
      ∫ _q : Spacetime4, Real.exp (-(2 * (Δ * properTime4D y)))
        ∂(momentumMeasure hL ψ) := by
    refine integral_mono_ae hint_l (integrable_const _) ?_
    filter_upwards [hae_shell] with q hq
    refine Real.exp_le_exp.mpr ?_
    linarith [minkowskiInner4_ge_mul_properTime hgap.1.le hq hy]
  rw [integral_const, smul_eq_mul, momentumMeasure_real_univ hL ψ] at hle_int
  have hsq_le : ‖osTubeOp hS x y ψ‖ ^ 2 ≤ (Real.exp (-Δ * properTime4D y) * ‖ψ‖) ^ 2 := by
    rw [hnorm_sq]
    have e : (Real.exp (-Δ * properTime4D y) * ‖ψ‖) ^ 2 =
        ‖ψ‖ ^ 2 * Real.exp (-(2 * (Δ * properTime4D y))) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_comm]
      congr 2
      push_cast
      ring
    rw [e]
    exact hle_int
  have hrhs0 : 0 ≤ Real.exp (-Δ * properTime4D y) * ‖ψ‖ :=
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  nlinarith [sq_nonneg (‖osTubeOp hS x y ψ‖ - Real.exp (-Δ * properTime4D y) * ‖ψ‖),
    norm_nonneg (osTubeOp hS x y ψ)]

/-- **WEAK CONTINUITY ON `ℝ⁴ × ClosedForwardCone4D` (`osTubeOp_weak_continuous`):**
    Under `O(4)` invariance, `(x, y) ↦ ⟪φ, osTubeOp hS x y ψ⟫_ℂ` is continuous on
    `Spacetime4 × {y : Spacetime4 // y ∈ ClosedForwardCone4D}`. -/
theorem osTubeOp_weak_continuous (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (φ ψ : OSHilbertC (osDataOfOffDiag hS)) :
    Continuous (fun p : Spacetime4 × {y : Spacetime4 // y ∈ ClosedForwardCone4D} ↦
      inner ℂ φ (osTubeOp hS p.1 p.2.1 ψ)) := by
  have hdiag : ∀ v : OSHilbertC (osDataOfOffDiag hS),
      Continuous (fun p : Spacetime4 × {y : Spacetime4 // y ∈ ClosedForwardCone4D} ↦
        inner ℂ v (osTubeOp hS p.1 p.2.1 v)) := by
    intro v
    have heq : (fun p : Spacetime4 × {y : Spacetime4 // y ∈ ClosedForwardCone4D} ↦
          inner ℂ v (osTubeOp hS p.1 p.2.1 v)) =
        fun p ↦ ∫ q : Spacetime4,
          Complex.exp (Complex.I * (minkowskiInner4 q p.1 : ℂ) - (minkowskiInner4 q p.2.1 : ℂ))
          ∂(momentumMeasure (offDiag_spaceTimeLaws hS) v) :=
      funext fun p ↦ osTubeOp_inner_diag hS ho4 p.1 p.2.2 v
    rw [heq]
    have hae : ∀ᵐ q ∂(momentumMeasure (offDiag_spaceTimeLaws hS) v), q ∈ ClosedForwardCone4D := by
      rw [ae_iff]
      exact cone_all hS ho4 v
    refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · intro p
      exact (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_minkowski.comp (continuous_const.prodMk continuous_id)))).sub
          (Complex.continuous_ofReal.comp
            (continuous_minkowski.comp (continuous_const.prodMk continuous_id))))).aestronglyMeasurable
    · intro p
      filter_upwards [hae] with q hq
      rw [Complex.norm_exp]
      have hre : (Complex.I * (minkowskiInner4 q p.1 : ℂ) - (minkowskiInner4 q p.2.1 : ℂ)).re =
          -minkowskiInner4 q p.2.1 := by
        simp
      rw [hre, Real.exp_le_one_iff]
      linarith [minkowskiInner4_nonneg_of_cone hq p.2.2]
    · filter_upwards with q
      have hc1 : Continuous (fun p : Spacetime4 × {y : Spacetime4 // y ∈ ClosedForwardCone4D} ↦
          minkowskiInner4 q p.1) :=
        continuous_minkowski.comp (continuous_fst.prodMk continuous_const)
      have hc2 : Continuous (fun p : Spacetime4 × {y : Spacetime4 // y ∈ ClosedForwardCone4D} ↦
          minkowskiInner4 q p.2.1) :=
        continuous_minkowski.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const)
      exact Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp hc1)).sub
          (Complex.continuous_ofReal.comp hc2))
  have hpol : (fun p : Spacetime4 × {y : Spacetime4 // y ∈ ClosedForwardCone4D} ↦
        inner ℂ φ (osTubeOp hS p.1 p.2.1 ψ)) =
      fun p ↦ (1 / 4 : ℂ) *
        (inner ℂ (φ + ψ) (osTubeOp hS p.1 p.2.1 (φ + ψ))
          - inner ℂ (φ - ψ) (osTubeOp hS p.1 p.2.1 (φ - ψ))
          - Complex.I * inner ℂ (φ + Complex.I • ψ) (osTubeOp hS p.1 p.2.1 (φ + Complex.I • ψ))
          + Complex.I * inner ℂ (φ - Complex.I • ψ) (osTubeOp hS p.1 p.2.1 (φ - Complex.I • ψ))) :=
    funext fun p ↦ inner_polarization (osTubeOp hS p.1 p.2.1) φ ψ
  rw [hpol]
  exact continuous_const.mul
    ((((hdiag (φ + ψ)).sub (hdiag (φ - ψ))).sub
      (continuous_const.mul (hdiag (φ + Complex.I • ψ)))).add
      (continuous_const.mul (hdiag (φ - Complex.I • ψ))))

/-- Single-coordinate perturbation of an open forward-cone vector stays inside `ForwardCone4D`
    with uniform `coneMargin` lower bound. -/
lemma update_imVec4_mem_cone {ζ₀ : Fin 4 → ℂ} (hζ₀ : imVec4 ζ₀ ∈ ForwardCone4D)
    (μ₀ : Fin 4) {z : ℂ} (hz : ‖z - ζ₀ μ₀‖ < coneMargin (imVec4 ζ₀) / 4) :
    imVec4 (Function.update ζ₀ μ₀ z) ∈ ClosedForwardCone4D ∧
      ∀ q ∈ ClosedForwardCone4D,
        (coneMargin (imVec4 ζ₀) / 2) * q 0 ≤
          minkowskiInner4 q (imVec4 (Function.update ζ₀ μ₀ z)) := by
  set y₀ : Spacetime4 := imVec4 ζ₀
  set y : Spacetime4 := imVec4 (Function.update ζ₀ μ₀ z)
  set m : ℝ := coneMargin y₀
  have hm : 0 < m := coneMargin_pos hζ₀
  have hm_def : m = coneMargin y₀ := rfl
  have hdiff_im : |(z - ζ₀ μ₀).im| < m / 4 :=
    (Complex.abs_im_le_norm (z - ζ₀ μ₀)).trans_lt hz
  have hy_bound : ∀ q ∈ ClosedForwardCone4D, (m / 2) * q 0 ≤ minkowskiInner4 q y := by
    intro q hq
    have h0 : m * q 0 ≤ minkowskiInner4 q y₀ := by
      rw [hm_def]; exact minkowskiInner4_ge_coneMargin (y := y₀) hq
    have hsub : minkowskiInner4 q y - minkowskiInner4 q y₀ =
        etaSign μ₀ * q μ₀ * (z - ζ₀ μ₀).im := by
      rw [minkowskiInner4_eq_sum_etaSign, minkowskiInner4_eq_sum_etaSign, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single μ₀]
      · show etaSign μ₀ * q μ₀ * (Function.update ζ₀ μ₀ z μ₀).im -
            etaSign μ₀ * q μ₀ * (ζ₀ μ₀).im = etaSign μ₀ * q μ₀ * (z - ζ₀ μ₀).im
        rw [Function.update_self, Complex.sub_im]
        ring
      · intro μ _ hne
        show etaSign μ * q μ * (Function.update ζ₀ μ₀ z μ).im -
            etaSign μ * q μ * (ζ₀ μ).im = 0
        rw [Function.update_of_ne hne, sub_self]
      · intro h; exact (h (Finset.mem_univ μ₀)).elim
    have heta : |etaSign μ₀| = 1 := by
      unfold etaSign; split_ifs <;> norm_num
    have habs : |etaSign μ₀ * q μ₀ * (z - ζ₀ μ₀).im| ≤ (m / 4) * q 0 := by
      rw [abs_mul, abs_mul, heta, one_mul]
      calc |q μ₀| * |(z - ζ₀ μ₀).im|
          ≤ q 0 * (m / 4) := mul_le_mul (abs_coord_le_zero_of_cone hq μ₀) hdiff_im.le
              (abs_nonneg _) hq.1
        _ = (m / 4) * q 0 := by ring
    have hneg : -((m / 4) * q 0) ≤ minkowskiInner4 q y - minkowskiInner4 q y₀ := by
      rw [hsub]
      exact (neg_le_neg habs).trans (neg_abs_le _)
    have hmq : 0 ≤ m * q 0 := mul_nonneg hm.le hq.1
    linarith
  refine ⟨?_, hy_bound⟩
  have hy0_pos : 0 < y 0 := by
    have h := hy_bound (timeVec 1) ⟨by simp [timeVec], by unfold minkowskiSq4 timeVec; simp⟩
    rw [minkowskiInner4_timeVec] at h
    have ht0 : timeVec 1 0 = 1 := by simp [timeVec]
    rw [ht0, mul_one, one_mul] at h
    linarith
  refine ⟨hy0_pos.le, ?_⟩
  let r : ℝ := Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)
  rcases (Real.sqrt_nonneg (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)).eq_or_lt with hr0 | hrpos
  · have hsum0 : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = 0 := by
      have := Real.sq_sqrt (show 0 ≤ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 by positivity)
      rw [← hr0] at this
      linarith
    unfold minkowskiSq4
    nlinarith [sq_nonneg (y 0)]
  · let q : Spacetime4 := ![r, y 1, y 2, y 3]
    have hq_cone : q ∈ ClosedForwardCone4D := by
      refine ⟨hrpos.le, ?_⟩
      unfold minkowskiSq4
      show r ^ 2 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2 ≥ 0
      have hr2 : r ^ 2 = y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := Real.sq_sqrt (by positivity)
      linarith
    have hq_bd := hy_bound q hq_cone
    have hmq : minkowskiInner4 q y = r * y 0 - r ^ 2 := by
      unfold minkowskiInner4
      have hr2 : r ^ 2 = y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := Real.sq_sqrt (by positivity)
      show r * y 0 - y 1 * y 1 - y 2 * y 2 - y 3 * y 3 = r * y 0 - r ^ 2
      linarith
    rw [hmq] at hq_bd
    have hq0 : q 0 = r := rfl
    rw [hq0] at hq_bd
    have hr_lt : r < y 0 := by nlinarith
    have hr2 : r ^ 2 = y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := Real.sq_sqrt (by positivity)
    unfold minkowskiSq4
    nlinarith

/-- **OPEN FORWARD-TUBE COORDINATEWISE HOLOMORPHY (`osTubeOp_holomorphic`):**
    Under `O(4)` invariance, for any `φ, ψ`, any `ζ₀ : Fin 4 → ℂ` with `imVec4 ζ₀ ∈ ForwardCone4D`,
    and any coordinate `μ₀ : Fin 4`, the map
    `z ↦ ⟪φ, osTubeOp hS (reVec4 (update ζ₀ μ₀ z)) (imVec4 (update ζ₀ μ₀ z)) ψ⟫_ℂ`
    is `ℂ`-differentiable at `ζ₀ μ₀`. -/
theorem osTubeOp_holomorphic (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (φ ψ : OSHilbertC (osDataOfOffDiag hS))
    (ζ₀ : Fin 4 → ℂ) (hζ₀ : imVec4 ζ₀ ∈ ForwardCone4D) (μ₀ : Fin 4) :
    DifferentiableAt ℂ
      (fun z : ℂ ↦ inner ℂ φ
        (osTubeOp hS (reVec4 (Function.update ζ₀ μ₀ z))
          (imVec4 (Function.update ζ₀ μ₀ z)) ψ))
      (ζ₀ μ₀) := by
  have hdiag : ∀ v : OSHilbertC (osDataOfOffDiag hS),
      DifferentiableAt ℂ
        (fun z : ℂ ↦ inner ℂ v
          (osTubeOp hS (reVec4 (Function.update ζ₀ μ₀ z))
            (imVec4 (Function.update ζ₀ μ₀ z)) v))
        (ζ₀ μ₀) := by
    intro v
    set μ := momentumMeasure (offDiag_spaceTimeLaws hS) v
    set m : ℝ := coneMargin (imVec4 ζ₀)
    have hm : 0 < m := coneMargin_pos hζ₀
    set r : ℝ := m / 4
    have hr : 0 < r := by positivity
    have hae : ∀ᵐ q ∂μ, q ∈ ClosedForwardCone4D := by
      rw [ae_iff]
      exact cone_all hS ho4 v
    let F : ℂ → Spacetime4 → ℂ := fun z q ↦
      Complex.exp (Complex.I * (minkowskiInner4 q (reVec4 (Function.update ζ₀ μ₀ z)) : ℂ) -
        (minkowskiInner4 q (imVec4 (Function.update ζ₀ μ₀ z)) : ℂ))
    let F' : ℂ → Spacetime4 → ℂ := fun z q ↦
      (Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ)) * F z q
    have hF_eq : ∀ z q, F z q =
        Complex.exp (∑ μ : Fin 4,
          Complex.I * ((etaSign μ * q μ : ℝ) : ℂ) * Function.update ζ₀ μ₀ z μ) := by
      intro z q
      dsimp [F]
      congr 1
      rw [minkowskiInner4_eq_sum_etaSign, minkowskiInner4_eq_sum_etaSign]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have hζ := (Complex.re_add_im (Function.update ζ₀ μ₀ z μ)).symm
      show Complex.I * ((etaSign μ : ℂ) * (q μ : ℂ) * ((Function.update ζ₀ μ₀ z μ).re : ℂ)) -
          (etaSign μ : ℂ) * (q μ : ℂ) * ((Function.update ζ₀ μ₀ z μ).im : ℂ) =
        Complex.I * ((etaSign μ : ℂ) * (q μ : ℂ)) * Function.update ζ₀ μ₀ z μ
      calc Complex.I * ((etaSign μ : ℂ) * (q μ : ℂ) * ((Function.update ζ₀ μ₀ z μ).re : ℂ)) -
            (etaSign μ : ℂ) * (q μ : ℂ) * ((Function.update ζ₀ μ₀ z μ).im : ℂ)
          = Complex.I * ((etaSign μ : ℂ) * (q μ : ℂ)) *
              (((Function.update ζ₀ μ₀ z μ).re : ℂ) +
                ((Function.update ζ₀ μ₀ z μ).im : ℂ) * Complex.I) := by
            linear_combination -((etaSign μ : ℂ) * (q μ : ℂ) *
              ((Function.update ζ₀ μ₀ z μ).im : ℂ)) * Complex.I_sq
        _ = Complex.I * ((etaSign μ : ℂ) * (q μ : ℂ)) * Function.update ζ₀ μ₀ z μ := by
            rw [Complex.re_add_im]
    have hderiv_pt : ∀ (q : Spacetime4) (z : ℂ), HasDerivAt (fun w ↦ F w q) (F' z q) z := by
      intro q z
      have hlin : HasDerivAt (fun w : ℂ ↦
            ∑ μ : Fin 4, Complex.I * ((etaSign μ * q μ : ℝ) : ℂ) * Function.update ζ₀ μ₀ w μ)
          (Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ)) z := by
        have hsum : (fun w : ℂ ↦ ∑ μ : Fin 4,
              Complex.I * ((etaSign μ * q μ : ℝ) : ℂ) * Function.update ζ₀ μ₀ w μ) =
            fun w : ℂ ↦ Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ) * w +
              ∑ μ ∈ Finset.univ.erase μ₀,
                Complex.I * ((etaSign μ * q μ : ℝ) : ℂ) * ζ₀ μ := by
          funext w
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ₀), Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun μ hμ ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hμ)]
        rw [hsum]
        simpa using ((hasDerivAt_id z).const_mul
          (Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ))).add_const
          (∑ μ ∈ Finset.univ.erase μ₀, Complex.I * ((etaSign μ * q μ : ℝ) : ℂ) * ζ₀ μ)
      have hexp := hlin.cexp
      have heq1 : (fun w ↦ F w q) =
          fun w ↦ Complex.exp (∑ μ : Fin 4,
            Complex.I * ((etaSign μ * q μ : ℝ) : ℂ) * Function.update ζ₀ μ₀ w μ) :=
        funext fun w ↦ hF_eq w q
      rw [heq1, show F' z q = Complex.exp (∑ μ : Fin 4,
          Complex.I * ((etaSign μ * q μ : ℝ) : ℂ) * Function.update ζ₀ μ₀ z μ) *
          (Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ)) by rw [← hF_eq z q]; dsimp [F']; ring]
      exact hexp
    have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) μ := fun z ↦
      (continuous_tubeExp (reVec4 (Function.update ζ₀ μ₀ z))
        (imVec4 (Function.update ζ₀ μ₀ z))).aestronglyMeasurable
    have hF_int : Integrable (F (ζ₀ μ₀)) μ := by
      refine Integrable.of_bound (hF_meas (ζ₀ μ₀)) 1 ?_
      filter_upwards [hae] with q hq
      dsimp [F]
      rw [Function.update_eq_self, Complex.norm_exp]
      have hre : (Complex.I * (minkowskiInner4 q (reVec4 ζ₀) : ℂ) -
          (minkowskiInner4 q (imVec4 ζ₀) : ℂ)).re = -minkowskiInner4 q (imVec4 ζ₀) := by simp
      rw [hre, Real.exp_le_one_iff]
      linarith [minkowskiInner4_nonneg_of_cone hq ⟨hζ₀.1.le, hζ₀.2.le⟩]
    have hF'_meas : AEStronglyMeasurable (F' (ζ₀ μ₀)) μ := by
      have hc : Continuous (fun q : Spacetime4 ↦ Complex.I * ((etaSign μ₀ * q μ₀ : ℝ) : ℂ)) :=
        continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply μ₀)))
      exact hc.aestronglyMeasurable.mul (hF_meas (ζ₀ μ₀))
    have hbd : ∀ᵐ q ∂μ, ∀ z ∈ Metric.ball (ζ₀ μ₀) r,
        ‖F' z q‖ ≤ 1 / (Real.exp 1 * (m / 2)) := by
      filter_upwards [hae] with q hq z hz
      have hdist : ‖z - ζ₀ μ₀‖ < m / 4 := by
        rwa [Metric.mem_ball, dist_eq_norm] at hz
      have hcone := (update_imVec4_mem_cone hζ₀ μ₀ hdist).2 q hq
      dsimp [F', F]
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, Complex.norm_exp]
      have heta : |etaSign μ₀| = 1 := by unfold etaSign; split_ifs <;> norm_num
      have hre : (Complex.I * (minkowskiInner4 q (reVec4 (Function.update ζ₀ μ₀ z)) : ℂ) -
          (minkowskiInner4 q (imVec4 (Function.update ζ₀ μ₀ z)) : ℂ)).re =
          -minkowskiInner4 q (imVec4 (Function.update ζ₀ μ₀ z)) := by simp
      rw [heta, one_mul, hre]
      calc |q μ₀| * Real.exp (-minkowskiInner4 q (imVec4 (Function.update ζ₀ μ₀ z)))
          ≤ q 0 * Real.exp (-((m / 2) * q 0)) :=
            mul_le_mul (abs_coord_le_zero_of_cone hq μ₀)
              (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hq.1
        _ ≤ 1 / (Real.exp 1 * (m / 2)) := mul_exp_neg_le (by positivity) hq.1
    have hIntDeriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (ζ₀ μ₀) hr)
      (Eventually.of_forall hF_meas) hF_int hF'_meas hbd (integrable_const _)
      (Eventually.of_forall fun q z _ ↦ hderiv_pt q z)).2
    refine hIntDeriv.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (ζ₀ μ₀) hr] with z hz
    have hdist : ‖z - ζ₀ μ₀‖ < m / 4 := by
      rwa [Metric.mem_ball, dist_eq_norm] at hz
    exact osTubeOp_inner_diag hS ho4 _ (update_imVec4_mem_cone hζ₀ μ₀ hdist).1 v
  have hpol : (fun z : ℂ ↦ inner ℂ φ
        (osTubeOp hS (reVec4 (Function.update ζ₀ μ₀ z))
          (imVec4 (Function.update ζ₀ μ₀ z)) ψ)) =
      fun z ↦ (1 / 4 : ℂ) *
        (inner ℂ (φ + ψ) (osTubeOp hS (reVec4 (Function.update ζ₀ μ₀ z))
            (imVec4 (Function.update ζ₀ μ₀ z)) (φ + ψ))
          - inner ℂ (φ - ψ) (osTubeOp hS (reVec4 (Function.update ζ₀ μ₀ z))
              (imVec4 (Function.update ζ₀ μ₀ z)) (φ - ψ))
          - Complex.I * inner ℂ (φ + Complex.I • ψ) (osTubeOp hS (reVec4 (Function.update ζ₀ μ₀ z))
              (imVec4 (Function.update ζ₀ μ₀ z)) (φ + Complex.I • ψ))
          + Complex.I * inner ℂ (φ - Complex.I • ψ) (osTubeOp hS (reVec4 (Function.update ζ₀ μ₀ z))
              (imVec4 (Function.update ζ₀ μ₀ z)) (φ - Complex.I • ψ))) :=
    funext fun z ↦ inner_polarization _ φ ψ
  rw [hpol]
  exact (differentiableAt_const _).mul
    ((((hdiag (φ + ψ)).sub (hdiag (φ - ψ))).sub
      ((differentiableAt_const _).mul (hdiag (φ + Complex.I • ψ)))).add
      ((differentiableAt_const _).mul (hdiag (φ - Complex.I • ψ))))

end TubeOp

/-! ## Part 3. Boost--Translation and Boost--Tube Semidirect Group Laws (§5.2 (ix) & (x)) -/

section BoostPoincare

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- **THE `(0, 1)`-BOOST UNITARY GROUP `osBoost01 hS ho4 χ`** on `OSHilbertC (osDataOfOffDiag hS)`. -/
def osBoost01 (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F) (χ : ℝ) :
    OSHilbertC (osDataOfOffDiag hS) →L[ℂ] OSHilbertC (osDataOfOffDiag hS) :=
  jetGroup (molFamily_jetFamily (datum_sumCurves hS ho4)) χ

/-- **THE `(ℝ⁴ ⋊ A₀₁)` POINCARÉ SUBGROUP OPERATOR `upcBoost01 hS ho4 a χ`.** -/
def upcBoost01 (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F) (a : Spacetime4) (χ : ℝ) :
    OSHilbertC (osDataOfOffDiag hS) →L[ℂ] OSHilbertC (osDataOfOffDiag hS) :=
  (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) a).comp (osBoost01 hS ho4 χ)

theorem osBoost01_zero (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F) :
    osBoost01 hS ho4 0 = 1 :=
  jetGroup_zero _

theorem osBoost01_add (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F) (χ₁ χ₂ : ℝ) :
    osBoost01 hS ho4 (χ₁ + χ₂) = (osBoost01 hS ho4 χ₁).comp (osBoost01 hS ho4 χ₂) :=
  jetGroup_add _ χ₁ χ₂

theorem osBoost01_unitary (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F) (χ : ℝ)
    (φ ψ : OSHilbertC (osDataOfOffDiag hS)) :
    inner ℂ (osBoost01 hS ho4 χ φ) (osBoost01 hS ho4 χ ψ) = inner ℂ φ ψ :=
  inner_boost hS ho4 χ φ ψ

theorem osBoost01_continuous (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F) (ψ : OSHilbertC (osDataOfOffDiag hS)) :
    Continuous fun χ : ℝ ↦ osBoost01 hS ho4 χ ψ :=
  jetGroup_continuous _ ψ

theorem osBoost01_vacuum (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F) (χ : ℝ) :
    osBoost01 hS ho4 χ (osVacuumC (osDataOfOffDiag hS)) = osVacuumC (osDataOfOffDiag hS) :=
  boost_fixes_vacuum hS ho4 χ

lemma osBoost01_inner_adj (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F) (χ : ℝ)
    (φ ψ : OSHilbertC (osDataOfOffDiag hS)) :
    inner ℂ φ (osBoost01 hS ho4 χ ψ) = inner ℂ (osBoost01 hS ho4 (-χ) φ) ψ := by
  have h := osBoost01_unitary hS ho4 (-χ) φ (osBoost01 hS ho4 χ ψ)
  rw [← ContinuousLinearMap.comp_apply, ← osBoost01_add, neg_add_cancel, osBoost01_zero] at h
  exact h.symm

/-! ### Step 3A. Two-vector rhombus continuation and boost covariance on the time axis -/

/-- Two-vector rhombus function for two arbitrary mollified generators `(x, k)` and `(y, l)`. -/
def gFun2 (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x y : RotGen) (k l : ℝ → ℝ) (τ : ℝ) (w : ℂ) : ℂ :=
  inner ℂ (stripF (datum_sumCurves hS ho4) x k (thetaC τ (conj w)))
    (hpow (osGen (osDataOfOffDiag hS)) (rhoC τ w)
      (stripF (datum_sumCurves hS ho4) y l (-thetaC τ w)))

lemma differentiableAt_gFun2 (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x y : RotGen) {r r' : ℝ} {k l : ℝ → ℝ} (hk : IsKer r k) (hl : IsKer r' l)
    {τ : ℝ} {w : ℂ} (hw : w ∈ rhombus τ (min (x.δ - r) (y.δ - r'))) :
    DifferentiableAt ℂ (gFun2 hS ho4 x y k l τ) w := by
  have hA := osGen_nonneg (osDataOfOffDiag hS)
  have hA1 := osGen_norm_le (osDataOfOffDiag hS)
  have hwc := rhombus_conj hw
  have him : |w.im| < τ := hw.1
  have himc : |(conj w).im| < τ := hwc.1
  have hre1 : |(thetaC τ (conj w)).re| < x.δ - r :=
    (abs_thetaC_re_lt hwc).trans_le (min_le_left _ _)
  have hre2 : |(-thetaC τ w).re| < y.δ - r' := by
    rw [Complex.neg_re, abs_neg]
    exact (abs_thetaC_re_lt hw).trans_le (min_le_right _ _)
  have hF : DifferentiableAt ℂ (stripF (datum_sumCurves hS ho4) x k ∘ thetaC τ) (conj w) :=
    DifferentiableAt.comp (conj w)
      (differentiableAt_stripF_of hS ho4 x hk hre1)
      (differentiableAt_thetaC himc)
  have hneg : DifferentiableAt ℂ (fun z : ℂ ↦ -thetaC τ z) w := (differentiableAt_thetaC him).neg
  have hu : DifferentiableAt ℂ
      (stripF (datum_sumCurves hS ho4) y l ∘ fun z : ℂ ↦ -thetaC τ z) w :=
    DifferentiableAt.comp w (differentiableAt_stripF_of hS ho4 y hl hre2) hneg
  have hc : DifferentiableAt ℂ (hpow (osGen (osDataOfOffDiag hS)) ∘ rhoC τ) w :=
    DifferentiableAt.comp w (hasDerivAt_hpow hA hA1 (rhoC_re_pos him)).differentiableAt
      (differentiableAt_rhoC him)
  exact differentiableAt_inner_conj hF (hc.clm_apply hu)

lemma gFun2_ofReal (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x y : RotGen) {r r' : ℝ} {k l : ℝ → ℝ} (hk : IsKer r k) (hl : IsKer r' l)
    {τ : ℝ} (hτ : 0 < τ) {u : ℝ} (hu : (u : ℂ) ∈ rhombus τ (min (x.δ - r) (y.δ - r'))) :
    gFun2 hS ho4 x y k l τ (u : ℂ) =
      inner ℂ (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0)
        (osTubeOp hS (spaceVec (sinVec u)) (timeVec τ)
          (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) y) l 0)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (zp τ (u : ℂ)).arg := ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = ‖zp τ (u : ℂ)‖ := ⟨_, rfl⟩
  obtain ⟨hcos, hsin⟩ := norm_zp_cos_sin τ u
  rw [← hρdef, ← hσ] at hcos hsin
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; exact norm_nonneg _
  have hρpos : 0 < ρ := by
    rcases hρ0.eq_or_lt with h | h
    · rw [← h, zero_mul] at hcos; linarith
    · exact h
  have hσabs : |σ| < min (x.δ - r) (y.δ - r') := by
    have h1 := abs_arg_zp_ofReal_le hτ u
    have h2 := abs_lt_of_ofReal_mem_rhombus hu
    rw [hσ]
    refine lt_of_le_of_lt h1 ?_
    rw [div_lt_iff₀ hτ, mul_comm]
    exact h2
  have hσx : |σ| < x.δ - r := hσabs.trans_le (min_le_left _ _)
  have hσy : |σ| < y.δ - r' := hσabs.trans_le (min_le_right _ _)
  have hD3 := inner_mol_boost hS ho4 x y hk hl hρpos.le
    (show 0 ≤ ρ * Real.cos σ by rw [hcos]; exact hτ.le)
    (show r + |σ| ≤ x.δ by linarith) (show r' + |σ| ≤ y.δ by linarith)
  rw [hcos, hsin] at hD3
  unfold gFun2
  rw [Complex.conj_ofReal, thetaC_ofReal hτ u, rhoC_ofReal hτ u, ← hσ, ← hρdef,
    ← Complex.ofReal_neg, stripF_ofReal, stripF_ofReal,
    hpow_osGen_ofReal (osDataOfOffDiag hS) hρpos, ← hD3]
  congr 1
  have hsem := osTubeOp_timeAxis_eq_osSemigroup hS ho4 hτ.le
  rw [← hsem, ← stOp_spaceVec hS]
  have hcomm := osTubeOp_commute_stOp hS 0 (timeVec τ) (spaceVec (sinVec u))
  have h1 := congrFun (congrArg DFunLike.coe hcomm)
    (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) y) l 0)
  simp only [ContinuousLinearMap.comp_apply] at h1
  rw [h1]
  have h2 : stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (spaceVec (sinVec u))
      (osTubeOp hS 0 (timeVec τ) (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) y) l 0)) =
      osTubeOp hS (spaceVec (sinVec u)) (timeVec τ)
        (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) y) l 0) := by
    unfold osTubeOp
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      stOp_zero (offDiag_spaceTimeLaws hS)]
    rfl
  exact h2

lemma gFun2_mul_I (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x y : RotGen) (k l : ℝ → ℝ) {τ s : ℝ} (hs : |s| < τ) :
    gFun2 hS ho4 x y k l τ ((s : ℂ) * Complex.I) =
      inner ℂ (osBoost01 hS ho4 (-chiR τ s)
          (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0))
        (osTubeOp hS 0 (timeVec (rhoR τ s))
          (osBoost01 hS ho4 (-chiR τ s)
            (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) y) l 0))) := by
  have e : ∀ (z : RotGen) (m : ℝ → ℝ) (χ : ℝ),
      stripF (datum_sumCurves hS ho4) z m (-(Complex.I * (χ : ℂ))) =
        osBoost01 hS ho4 (-χ) (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) z) m 0) := by
    intro z m χ
    unfold stripF osBoost01
    rw [Complex.neg_im, Complex.neg_re, Complex.I_mul_im, Complex.I_mul_re, Complex.ofReal_re,
      Complex.ofReal_im, neg_zero, neg_zero]
  unfold gFun2
  rw [thetaC_conj_mul_I hs, thetaC_mul_I hs, rhoC_mul_I hs, e, e,
    hpow_osGen_ofReal (osDataOfOffDiag hS) (rhoR_pos hs),
    ← osTubeOp_timeAxis_eq_osSemigroup hS ho4 (rhoR_pos hs).le]

/-- `rhombus τ T` is convex (hence preconnected) whenever `0 < T`. -/
lemma convex_rhombus {τ T : ℝ} (hT : 0 < T) : Convex ℝ (rhombus τ T) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  have him_eq : (a • w₁ + b • w₂).im = a * w₁.im + b * w₂.im := by
    simp [Complex.real_smul]
  have hre_eq : (a • w₁ + b • w₂).re = a * w₁.re + b * w₂.re := by
    simp [Complex.real_smul]
  refine ⟨?_, ?_⟩
  · rw [him_eq]
    calc |a * w₁.im + b * w₂.im|
        ≤ |a * w₁.im| + |b * w₂.im| := abs_add_le _ _
      _ = a * |w₁.im| + b * |w₂.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * τ + b * τ := by
          rcases ha.eq_or_lt with rfl | ha'
          · have hb1 : b = 1 := by linarith
            rw [hb1]; linarith [hw₂.1]
          · rcases hb.eq_or_lt with rfl | hb'
            · have ha1 : a = 1 := by linarith
              rw [ha1]; linarith [hw₁.1]
            · linarith [mul_lt_mul_of_pos_left hw₁.1 ha', mul_lt_mul_of_pos_left hw₂.1 hb']
      _ = τ := by rw [← add_mul, hab, one_mul]
  · rw [hre_eq, him_eq]
    have h1 : |w₁.re| + T * |w₁.im| < τ * T := by linarith [hw₁.2]
    have h2 : |w₂.re| + T * |w₂.im| < τ * T := by linarith [hw₂.2]
    have hre : |a * w₁.re + b * w₂.re| ≤ a * |w₁.re| + b * |w₂.re| := by
      calc |a * w₁.re + b * w₂.re| ≤ |a * w₁.re| + |b * w₂.re| := abs_add_le _ _
        _ = a * |w₁.re| + b * |w₂.re| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have him : |a * w₁.im + b * w₂.im| ≤ a * |w₁.im| + b * |w₂.im| := by
      calc |a * w₁.im + b * w₂.im| ≤ |a * w₁.im| + |b * w₂.im| := abs_add_le _ _
        _ = a * |w₁.im| + b * |w₂.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hlt : a * (|w₁.re| + T * |w₁.im|) + b * (|w₂.re| + T * |w₂.im|) < τ * T := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · rcases hb.eq_or_lt with rfl | hb'
        · have ha1 : a = 1 := by linarith
          rw [ha1]; linarith
        · have ha_lt := mul_lt_mul_of_pos_left h1 ha'
          have hb_lt := mul_lt_mul_of_pos_left h2 hb'
          have hsum : a * (τ * T) + b * (τ * T) = τ * T := by rw [← add_mul, hab, one_mul]
          linarith
    have hTle : T * |a * w₁.im + b * w₂.im| ≤ T * (a * |w₁.im| + b * |w₂.im|) :=
      mul_le_mul_of_nonneg_left him hT.le
    linarith

/-- Holomorphy of `w ↦ ⟪u, osTubeOp hS ![0, w.re, 0, 0] ![τ, w.im, 0, 0] v⟫` on `{w | |w.im| < τ}`. -/
lemma differentiableAt_tube_strip (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (u v : OSHilbertC (osDataOfOffDiag hS)) {τ : ℝ} {w₀ : ℂ} (hw₀ : |w₀.im| < τ) :
    DifferentiableAt ℂ
      (fun w : ℂ ↦ inner ℂ u
        (osTubeOp hS ![0, w.re, 0, 0] ![τ, w.im, 0, 0] v)) w₀ := by
  let ζ₀ : Fin 4 → ℂ := ![((τ : ℂ) * Complex.I), w₀, 0, 0]
  have hζ₀ : imVec4 ζ₀ ∈ ForwardCone4D := by
    have hτ : 0 < τ := lt_of_le_of_lt (abs_nonneg w₀.im) hw₀
    have him0 : imVec4 ζ₀ 0 = τ := by simp [imVec4, ζ₀]
    have him1 : imVec4 ζ₀ 1 = w₀.im := by simp [imVec4, ζ₀]
    have him2 : imVec4 ζ₀ 2 = 0 := by simp [imVec4, ζ₀]
    have him3 : imVec4 ζ₀ 3 = 0 := by simp [imVec4, ζ₀]
    refine ⟨by rw [him0]; exact hτ, ?_⟩
    unfold minkowskiSq4
    rw [him0, him1, him2, him3]
    have h1 : w₀.im ^ 2 < τ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hτ])
    linarith
  have hd := osTubeOp_holomorphic hS ho4 u v ζ₀ hζ₀ 1
  have heq : (fun w : ℂ ↦ inner ℂ u
        (osTubeOp hS (reVec4 (Function.update ζ₀ 1 w)) (imVec4 (Function.update ζ₀ 1 w)) v)) =
      fun w : ℂ ↦ inner ℂ u (osTubeOp hS ![0, w.re, 0, 0] ![τ, w.im, 0, 0] v) := by
    funext w
    have hre : reVec4 (Function.update ζ₀ 1 w) = ![0, w.re, 0, 0] := by
      funext μ; fin_cases μ <;> simp [reVec4, ζ₀]
    have him : imVec4 (Function.update ζ₀ 1 w) = ![τ, w.im, 0, 0] := by
      funext μ; fin_cases μ <;> simp [imVec4, ζ₀]
    rw [hre, him]
  rw [heq] at hd
  exact hd

/-- **BOOST COVARIANCE ON THE EUCLIDEAN TIME AXIS (`osBoost01_tube_timeAxis_conj`):**
    For every rapidity `χ : ℝ` and every `0 < ρ`,
    `osBoost01 χ ∘ osTubeOp 0 (timeVec ρ) ∘ osBoost01 (-χ) = osTubeOp 0 ![ρ cosh χ, ρ sinh χ, 0, 0]`. -/
theorem osBoost01_tube_timeAxis_conj (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (χ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (osBoost01 hS ho4 χ).comp
        ((osTubeOp hS 0 (timeVec ρ)).comp (osBoost01 hS ho4 (-χ))) =
      osTubeOp hS 0 ![ρ * Real.cosh χ, ρ * Real.sinh χ, 0, 0] := by
  set τ : ℝ := ρ * Real.cosh χ
  set s : ℝ := ρ * Real.sinh χ
  have hcosh_pos : 0 < Real.cosh χ := Real.cosh_pos χ
  have hτ : 0 < τ := mul_pos hρ hcosh_pos
  have hcs : Real.cosh χ ^ 2 - Real.sinh χ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq χ
  have hs_lt : |s| < τ := by
    have hsq : Real.sinh χ ^ 2 < Real.cosh χ ^ 2 := by linarith
    have habs : |Real.sinh χ| < Real.cosh χ := by
      have := sq_lt_sq.mp hsq
      rwa [abs_of_pos hcosh_pos] at this
    show |ρ * Real.sinh χ| < ρ * Real.cosh χ
    rw [abs_mul, abs_of_pos hρ]
    exact mul_lt_mul_of_pos_left habs hρ
  have hrho_eq : rhoR τ s = ρ := by
    unfold rhoR
    have e : τ ^ 2 - s ^ 2 = ρ ^ 2 := by
      dsimp [τ, s]
      linear_combination (ρ ^ 2) * hcs
    rw [e, Real.sqrt_sq hρ.le]
  have hchi_eq : chiR τ s = χ := by
    unfold chiR
    have hp : τ + s = ρ * Real.exp χ := by
      dsimp [τ, s]; rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hm : τ - s = ρ * Real.exp (-χ) := by
      dsimp [τ, s]; rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [hp, hm, Real.log_mul hρ.ne' (Real.exp_pos _).ne',
      Real.log_mul hρ.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    ring
  set A : OSHilbertC (osDataOfOffDiag hS) →L[ℂ] OSHilbertC (osDataOfOffDiag hS) :=
    (osBoost01 hS ho4 χ).comp ((osTubeOp hS 0 (timeVec ρ)).comp (osBoost01 hS ho4 (-χ)))
  set B : OSHilbertC (osDataOfOffDiag hS) →L[ℂ] OSHilbertC (osDataOfOffDiag hS) :=
    osTubeOp hS 0 ![τ, s, 0, 0]
  have hmol_eq : ∀ (x y : RotGen) (r r' : ℝ) (k l : ℝ → ℝ),
      IsKer r k → r < x.δ → IsKer r' l → r' < y.δ →
      inner ℂ (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0)
          (A (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) y) l 0)) =
        inner ℂ (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0)
          (B (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) y) l 0)) := by
    intro x y r r' k l hk hrx hl hry
    set T : ℝ := min (x.δ - r) (y.δ - r')
    have hT : 0 < T := lt_min (sub_pos.mpr hrx) (sub_pos.mpr hry)
    set vx := mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0
    set vy := mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) y) l 0
    let F : ℂ → ℂ := gFun2 hS ho4 x y k l τ
    let G : ℂ → ℂ := fun w ↦ inner ℂ vx (osTubeOp hS ![0, w.re, 0, 0] ![τ, w.im, 0, 0] vy)
    have hFA : AnalyticOnNhd ℂ F (rhombus τ T) :=
      DifferentiableOn.analyticOnNhd
        (fun w hw ↦ (differentiableAt_gFun2 hS ho4 x y hk hl hw).differentiableWithinAt)
        (isOpen_rhombus τ T)
    have hGA : AnalyticOnNhd ℂ G (rhombus τ T) :=
      DifferentiableOn.analyticOnNhd
        (fun w hw ↦ (differentiableAt_tube_strip hS ho4 vx vy hw.1).differentiableWithinAt)
        (isOpen_rhombus τ T)
    have h0 : (0 : ℂ) ∈ rhombus τ T :=
      ofReal_mem_rhombus hτ (by rw [abs_zero]; exact mul_pos hτ hT)
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F w = G w := by
      have ha : 0 < τ * T := mul_pos hτ hT
      have htend : Tendsto (fun n : ℕ ↦ (((τ * T / 2) * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ))
          atTop (𝓝[≠] (0 : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦
          Complex.ofReal_ne_zero.mpr (by positivity)⟩
        have h1 : Tendsto (fun n : ℕ ↦ (τ * T / 2) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((τ * T / 2) * 0)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (τ * T / 2)
        rw [mul_zero] at h1
        have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
        rwa [Complex.ofReal_zero] at h2
      refine htend.frequently (Eventually.frequently (Eventually.of_forall fun n ↦ ?_))
      set u : ℝ := (τ * T / 2) * (1 / ((n : ℝ) + 1))
      have hu_lt : |u| < τ * T := by
        have hn1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [abs_of_pos (by positivity)]
        dsimp [u]
        nlinarith
      have hu_mem : (u : ℂ) ∈ rhombus τ T := ofReal_mem_rhombus hτ hu_lt
      have hFu := gFun2_ofReal hS ho4 x y hk hl hτ hu_mem
      have hGu : G (u : ℂ) = inner ℂ vx (osTubeOp hS (spaceVec (sinVec u)) (timeVec τ) vy) := by
        dsimp [G]
        have ha1 : (![0, u, 0, 0] : Spacetime4) = spaceVec (sinVec u) := by
          funext μ; rcases fin4_cases' μ with rfl | rfl | rfl | rfl <;>
            simp [sv0, sv1, sv2, sv3, sinVec0, sinVec1, sinVec2]
        have ha2 : (![τ, 0, 0, 0] : Spacetime4) = timeVec τ := by
          funext μ; rcases fin4_cases' μ with rfl | rfl | rfl | rfl <;>
            simp [tv0, tv1, tv2, tv3]
        rw [ha1, ha2]
      exact hFu.trans hGu.symm
    have heq_rhomb := hFA.eqOn_of_preconnected_of_frequently_eq hGA
      (convex_rhombus hT).isPreconnected h0 hfreq
    have hmem_s : ((s : ℂ) * Complex.I) ∈ rhombus τ T := mul_I_mem_rhombus hT hs_lt
    have heq_s := heq_rhomb hmem_s
    have hFs := gFun2_mul_I hS ho4 x y k l hs_lt
    rw [hrho_eq, hchi_eq] at hFs
    have hGs : G ((s : ℂ) * Complex.I) = inner ℂ vx (B vy) := by
      dsimp [G, B]
      have ha1 : (![0, ((s : ℂ) * Complex.I).re, 0, 0] : Spacetime4) = 0 := by
        funext μ; fin_cases μ <;> simp
      have ha2 : (![τ, ((s : ℂ) * Complex.I).im, 0, 0] : Spacetime4) = ![τ, s, 0, 0] := by
        funext μ; fin_cases μ <;> simp
      rw [ha1, ha2]
    have hA_eq : inner ℂ vx (A vy) =
        inner ℂ (osBoost01 hS ho4 (-χ) vx) (osTubeOp hS 0 (timeVec ρ) (osBoost01 hS ho4 (-χ) vy)) := by
      exact osBoost01_inner_adj hS ho4 χ vx _
    rw [hA_eq, ← hFs]
    exact heq_s.trans hGs
  have h1 : ∀ (x : RotGen) (r : ℝ) (k : ℝ → ℝ), IsKer r k → r < x.δ →
      ∀ v : OSHilbertC (osDataOfOffDiag hS),
        inner ℂ (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0) ((A - B) v) = 0 := by
    intro x r k hk hrx v
    let N : Submodule ℂ (OSHilbertC (osDataOfOffDiag hS)) :=
      LinearMap.ker ((innerSL ℂ (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0)).comp
        (A - B)).toLinearMap
    have hclosed : IsClosed (N : Set (OSHilbertC (osDataOfOffDiag hS))) :=
      isClosed_eq ((innerSL ℂ _).comp (A - B)).continuous continuous_const
    exact mem_closed_of_mol hS ho4 N hclosed (fun y r' l hl hry ↦ by
      show inner ℂ (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0)
          ((A - B) (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) y) l 0)) = 0
      rw [sub_apply, inner_sub_right, hmol_eq x y r r' k l hk hrx hl hry,
        sub_self]) v
  apply ContinuousLinearMap.ext
  intro v
  have h2 : ∀ u : OSHilbertC (osDataOfOffDiag hS), inner ℂ u ((A - B) v) = 0 := by
    let M : Submodule ℂ (OSHilbertC (osDataOfOffDiag hS)) :=
      { carrier := {u | inner ℂ u ((A - B) v) = 0}
        add_mem' := fun ha hb ↦ by
          show inner ℂ (_ + _) ((A - B) v) = 0
          rw [inner_add_left, ha, hb, add_zero]
        zero_mem' := inner_zero_left _
        smul_mem' := fun c u hu ↦ by
          show inner ℂ (c • u) ((A - B) v) = 0
          rw [inner_smul_left, hu, mul_zero] }
    have hclosed : IsClosed (M : Set (OSHilbertC (osDataOfOffDiag hS))) :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    exact mem_closed_of_mol hS ho4 M hclosed (fun x r k hk hrx ↦ h1 x r k hk hrx v)
  have hvv := h2 ((A - B) v)
  rw [inner_self_eq_zero] at hvv
  exact sub_eq_zero.mp hvv

/-! ### Step 3B. Upper-half-plane continuation and boost covariance on real time translations -/

/-- General 1D upper-half-plane holomorphy of `z ↦ ∫ exp(i z α(q)) dμ(q)` when `0 ≤ α(q)` a.e. -/
lemma differentiableAt_laplace_uhp {μ : Measure Spacetime4} [IsFiniteMeasure μ]
    {α : Spacetime4 → ℝ} (hα_cont : Continuous α) (hα_nn : ∀ᵐ q ∂μ, 0 ≤ α q)
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    DifferentiableAt ℂ (fun z : ℂ ↦ ∫ q : Spacetime4,
      Complex.exp (Complex.I * z * (α q : ℂ)) ∂μ) z₀ := by
  set ε : ℝ := z₀.im / 2
  have hε : 0 < ε := half_pos hz₀
  let F : ℂ → Spacetime4 → ℂ := fun z q ↦ Complex.exp (Complex.I * z * (α q : ℂ))
  let F' : ℂ → Spacetime4 → ℂ := fun z q ↦ (Complex.I * (α q : ℂ)) * F z q
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) μ := fun z ↦
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hα_cont))).aestronglyMeasurable
  have hF_int : Integrable (F z₀) μ := by
    refine Integrable.of_bound (hF_meas z₀) 1 ?_
    filter_upwards [hα_nn] with q hq
    dsimp [F]
    rw [Complex.norm_exp]
    have hre : (Complex.I * z₀ * (α q : ℂ)).re = -z₀.im * α q := by simp
    rw [hre, Real.exp_le_one_iff]
    nlinarith
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hα_cont)).aestronglyMeasurable.mul
      (hF_meas z₀)
  have hbd : ∀ᵐ q ∂μ, ∀ z ∈ Metric.ball z₀ ε, ‖F' z q‖ ≤ 1 / (Real.exp 1 * ε) := by
    filter_upwards [hα_nn] with q hq z hz
    have hdist : |z.im - z₀.im| < ε := by
      have h1 := (Complex.abs_im_le_norm (z - z₀)).trans_lt (by rwa [Metric.mem_ball, dist_eq_norm] at hz)
      rwa [Complex.sub_im] at h1
    have hzim : ε ≤ z.im := by
      have h1 := (abs_lt.mp hdist).1
      have hεdef : ε = z₀.im / 2 := rfl
      linarith
    dsimp [F', F]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hq, Complex.norm_exp]
    have hre : (Complex.I * z * (α q : ℂ)).re = -z.im * α q := by simp
    rw [hre]
    calc α q * Real.exp (-z.im * α q)
        ≤ α q * Real.exp (-(ε * α q)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hq
      _ ≤ 1 / (Real.exp 1 * ε) := mul_exp_neg_le hε hq
  have hdiff : ∀ q z, HasDerivAt (fun w ↦ F w q) (F' z q) z := by
    intro q z
    have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * w * (α q : ℂ))
        (Complex.I * (α q : ℂ)) z := by
      have h1 : (fun w : ℂ ↦ Complex.I * w * (α q : ℂ)) =
          fun w ↦ (Complex.I * (α q : ℂ)) * w := funext fun w ↦ by ring
      rw [h1]
      simpa using (hasDerivAt_id z).const_mul (Complex.I * (α q : ℂ))
    simpa [F, F', mul_comm] using hlin.cexp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hε)
    (Eventually.of_forall hF_meas) hF_int hF'_meas hbd (integrable_const _)
    (Eventually.of_forall fun q z _ ↦ hdiff q z)).2.differentiableAt

/-- **BOOST COVARIANCE ON REAL TIME TRANSLATIONS (`osBoost01_stOp_timeAxis_conj`):**
    For all `χ, t : ℝ`,
    `osBoost01 χ ∘ stOp (timeVec t) ∘ osBoost01 (-χ) = stOp ![t cosh χ, t sinh χ, 0, 0]`. -/
theorem osBoost01_stOp_timeAxis_conj (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (χ t : ℝ) :
    (osBoost01 hS ho4 χ).comp
        ((stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (timeVec t)).comp
          (osBoost01 hS ho4 (-χ))) =
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) ![t * Real.cosh χ, t * Real.sinh χ, 0, 0] := by
  have hL := offDiag_spaceTimeLaws hS
  have hcone_boost : ∀ {r : ℝ}, 0 ≤ r →
      (![r * Real.cosh χ, r * Real.sinh χ, 0, 0] : Spacetime4) ∈ ClosedForwardCone4D := by
    intro r hr
    refine ⟨mul_nonneg hr (Real.cosh_pos χ).le, ?_⟩
    unfold minkowskiSq4
    show (r * Real.cosh χ) ^ 2 - (r * Real.sinh χ) ^ 2 - 0 ^ 2 - 0 ^ 2 ≥ 0
    have hcs := Real.cosh_sq_sub_sinh_sq χ
    nlinarith [sq_nonneg r]
  have hcone_time : ∀ {r : ℝ}, 0 ≤ r → timeVec r ∈ ClosedForwardCone4D := by
    intro r hr
    refine ⟨hr, ?_⟩
    unfold minkowskiSq4 timeVec; simp; positivity
  refine clm_eq_of_inner_self_eq fun v ↦ ?_
  set w := osBoost01 hS ho4 (-χ) v
  let F₁ : ℂ → ℂ := fun z ↦
    inner ℂ v (osTubeOp hS ![z.re * Real.cosh χ, z.re * Real.sinh χ, 0, 0]
      ![z.im * Real.cosh χ, z.im * Real.sinh χ, 0, 0] v)
  let F₂ : ℂ → ℂ := fun z ↦
    inner ℂ w (osTubeOp hS (timeVec z.re) (timeVec z.im) w)
  let UHP : Set ℂ := {z : ℂ | 0 < z.im}
  have hUHP_open : IsOpen UHP := isOpen_lt continuous_const Complex.continuous_im
  have hUHP_conv : Convex ℝ UHP := convex_halfSpace_im_gt 0
  let α₁ : Spacetime4 → ℝ := fun q ↦ q 0 * Real.cosh χ - q 1 * Real.sinh χ
  have hα₁_cont : Continuous α₁ :=
    ((continuous_apply 0).mul continuous_const).sub ((continuous_apply 1).mul continuous_const)
  have hα₁_nn : ∀ᵐ q ∂(momentumMeasure hL v), 0 ≤ α₁ q := by
    have hae : ∀ᵐ q ∂(momentumMeasure hL v), q ∈ ClosedForwardCone4D := by
      rw [ae_iff]; exact cone_all hS ho4 v
    filter_upwards [hae] with q hq
    have h := minkowskiInner4_nonneg_of_cone hq (hcone_boost zero_le_one)
    unfold minkowskiInner4 at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val, one_mul, mul_zero, sub_zero] at h
    exact h
  have hα₂_nn : ∀ᵐ q ∂(momentumMeasure hL w), 0 ≤ q 0 := by
    have hae : ∀ᵐ q ∂(momentumMeasure hL w), q ∈ ClosedForwardCone4D := by
      rw [ae_iff]; exact cone_all hS ho4 w
    filter_upwards [hae] with q hq
    exact hq.1
  have hF₁_eq : ∀ z ∈ UHP, F₁ z = ∫ q : Spacetime4,
      Complex.exp (Complex.I * z * (α₁ q : ℂ)) ∂(momentumMeasure hL v) := by
    intro z hz
    dsimp [F₁]
    rw [osTubeOp_inner_diag hS ho4 _ (hcone_boost (le_of_lt hz)) v]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    congr 1
    unfold minkowskiInner4
    dsimp [α₁]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val, mul_zero, sub_zero, Complex.ofReal_sub, Complex.ofReal_mul]
    calc Complex.I * ((q 0 : ℂ) * ((z.re : ℂ) * (Real.cosh χ : ℂ)) -
            (q 1 : ℂ) * ((z.re : ℂ) * (Real.sinh χ : ℂ))) -
          ((q 0 : ℂ) * ((z.im : ℂ) * (Real.cosh χ : ℂ)) -
            (q 1 : ℂ) * ((z.im : ℂ) * (Real.sinh χ : ℂ)))
        = Complex.I * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) *
            ((q 0 : ℂ) * (Real.cosh χ : ℂ) - (q 1 : ℂ) * (Real.sinh χ : ℂ)) := by
          linear_combination -(((z.im : ℂ) * ((q 0 : ℂ) * (Real.cosh χ : ℂ) -
            (q 1 : ℂ) * (Real.sinh χ : ℂ)))) * Complex.I_sq
      _ = Complex.I * z * ((q 0 : ℂ) * (Real.cosh χ : ℂ) - (q 1 : ℂ) * (Real.sinh χ : ℂ)) := by
          rw [Complex.re_add_im]
  have hF₂_eq : ∀ z ∈ UHP, F₂ z = ∫ q : Spacetime4,
      Complex.exp (Complex.I * z * (q 0 : ℂ)) ∂(momentumMeasure hL w) := by
    intro z hz
    dsimp [F₂]
    rw [osTubeOp_inner_diag hS ho4 _ (hcone_time (le_of_lt hz)) w]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    congr 1
    rw [minkowskiInner4_right_timeVec, minkowskiInner4_right_timeVec]
    calc Complex.I * ((q 0 * z.re : ℝ) : ℂ) - ((q 0 * z.im : ℝ) : ℂ)
        = Complex.I * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) * (q 0 : ℂ) := by
          push_cast
          linear_combination -(((z.im : ℂ) * (q 0 : ℂ))) * Complex.I_sq
      _ = Complex.I * z * (q 0 : ℂ) := by rw [Complex.re_add_im]
  have hF₁A : AnalyticOnNhd ℂ F₁ UHP := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hUHP_open
    have hd := differentiableAt_laplace_uhp hα₁_cont hα₁_nn hz
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hUHP_open.mem_nhds hz] with ζ hζ
    exact hF₁_eq ζ hζ
  have hF₂A : AnalyticOnNhd ℂ F₂ UHP := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hUHP_open
    have hd := differentiableAt_laplace_uhp (continuous_apply 0) hα₂_nn hz
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hUHP_open.mem_nhds hz] with ζ hζ
    exact hF₂_eq ζ hζ
  have him_eq : ∀ {ρ : ℝ}, 0 < ρ → F₁ ((ρ : ℂ) * Complex.I) = F₂ ((ρ : ℂ) * Complex.I) := by
    intro ρ hρ
    have hconj := osBoost01_tube_timeAxis_conj hS ho4 χ hρ
    have h1 := congrFun (congrArg DFunLike.coe hconj) v
    simp only [ContinuousLinearMap.comp_apply] at h1
    have h2 : inner ℂ v (osTubeOp hS 0 ![ρ * Real.cosh χ, ρ * Real.sinh χ, 0, 0] v) =
        inner ℂ w (osTubeOp hS 0 (timeVec ρ) w) := by
      rw [← h1]
      exact osBoost01_inner_adj hS ho4 χ v _
    dsimp [F₁, F₂]
    have e1 : ![((ρ : ℂ) * Complex.I).re * Real.cosh χ, ((ρ : ℂ) * Complex.I).re * Real.sinh χ, 0, 0] =
        (0 : Spacetime4) := by
      funext μ; fin_cases μ <;> simp
    have e2 : ![((ρ : ℂ) * Complex.I).im * Real.cosh χ, ((ρ : ℂ) * Complex.I).im * Real.sinh χ, 0, 0] =
        ![ρ * Real.cosh χ, ρ * Real.sinh χ, 0, 0] := by
      funext μ; fin_cases μ <;> simp
    have e3 : timeVec ((ρ : ℂ) * Complex.I).re = 0 := by
      funext μ; unfold timeVec; split_ifs <;> simp
    have e4 : timeVec ((ρ : ℂ) * Complex.I).im = timeVec ρ := by
      funext μ; unfold timeVec; split_ifs <;> simp
    rw [e1, e2, e3, e4]
    exact h2
  have hI_mem : Complex.I ∈ UHP := by show 0 < Complex.I.im; simp
  have hfreq : ∃ᶠ z in 𝓝[≠] Complex.I, F₁ z = F₂ z := by
    have htend : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
        atTop (𝓝[≠] Complex.I) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n h ↦ ?_⟩
      · have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h1
        simpa using ((Complex.continuous_ofReal.tendsto 1).comp h1).mul_const Complex.I
      · have him := congrArg Complex.im h
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, mul_zero, add_zero] at him
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine htend.frequently (Eventually.frequently (Eventually.of_forall fun n ↦
      him_eq (by positivity)))
  have hUHP_eq := hF₁A.eqOn_of_preconnected_of_frequently_eq hF₂A hUHP_conv.isPreconnected
    hI_mem hfreq
  -- Take ρ = 1/(n+1) → 0⁺ along z_n = t + i/(n+1)
  have hlim1 : Tendsto (fun n : ℕ ↦ F₁ ((t : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 (inner ℂ v
        (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) ![t * Real.cosh χ, t * Real.sinh χ, 0, 0] v))) := by
    have hcont := (osTubeOp_weak_continuous hS ho4 v v).tendsto
      (![t * Real.cosh χ, t * Real.sinh χ, 0, 0], ⟨0, ⟨le_rfl, by unfold minkowskiSq4; simp⟩⟩)
    have hpath : Tendsto
        (fun n : ℕ ↦ ((![t * Real.cosh χ, t * Real.sinh χ, 0, 0] : Spacetime4),
          (⟨![(1 / ((n : ℝ) + 1)) * Real.cosh χ, (1 / ((n : ℝ) + 1)) * Real.sinh χ, 0, 0],
            hcone_boost (by positivity)⟩ : {y : Spacetime4 // y ∈ ClosedForwardCone4D})))
        atTop
        (𝓝 ((![t * Real.cosh χ, t * Real.sinh χ, 0, 0] : Spacetime4),
          (⟨0, ⟨le_rfl, by unfold minkowskiSq4; simp⟩⟩ : {y : Spacetime4 // y ∈ ClosedForwardCone4D}))) := by
      refine tendsto_const_nhds.prodMk_nhds ?_
      rw [tendsto_subtype_rng]
      rw [tendsto_pi_nhds]
      intro μ
      fin_cases μ
      · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (Real.cosh χ)
      · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (Real.sinh χ)
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
    have hcomp := hcont.comp hpath
    rw [osTubeOp_real] at hcomp
    refine hcomp.congr fun n ↦ ?_
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    show inner ℂ v (osTubeOp hS ![t * Real.cosh χ, t * Real.sinh χ, 0, 0]
        ![ε * Real.cosh χ, ε * Real.sinh χ, 0, 0] v) =
      inner ℂ v (osTubeOp hS ![((t : ℂ) + (ε : ℂ) * Complex.I).re * Real.cosh χ,
        ((t : ℂ) + (ε : ℂ) * Complex.I).re * Real.sinh χ, 0, 0]
        ![((t : ℂ) + (ε : ℂ) * Complex.I).im * Real.cosh χ,
        ((t : ℂ) + (ε : ℂ) * Complex.I).im * Real.sinh χ, 0, 0] v)
    have hre_z : ((t : ℂ) + (ε : ℂ) * Complex.I).re = t := by simp
    have him_z : ((t : ℂ) + (ε : ℂ) * Complex.I).im = ε := by simp
    rw [hre_z, him_z]
  have hlim2 : Tendsto (fun n : ℕ ↦ F₂ ((t : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 (inner ℂ w
        (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (timeVec t) w))) := by
    have hcont := (osTubeOp_weak_continuous hS ho4 w w).tendsto
      (timeVec t, ⟨0, ⟨le_rfl, by unfold minkowskiSq4; simp⟩⟩)
    have hpath : Tendsto
        (fun n : ℕ ↦ (timeVec t,
          (⟨timeVec (1 / ((n : ℝ) + 1)), hcone_time (by positivity)⟩ :
            {y : Spacetime4 // y ∈ ClosedForwardCone4D})))
        atTop
        (𝓝 (timeVec t, (⟨0, ⟨le_rfl, by unfold minkowskiSq4; simp⟩⟩ :
          {y : Spacetime4 // y ∈ ClosedForwardCone4D}))) := by
      refine tendsto_const_nhds.prodMk_nhds ?_
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      intro μ
      rcases fin4_cases' μ with rfl | rfl | rfl | rfl
      · have h0 : (fun n : ℕ ↦ timeVec (1 / ((n : ℝ) + 1)) 0) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) :=
          funext fun n ↦ tv0 _
        show Tendsto (fun n : ℕ ↦ timeVec (1 / ((n : ℝ) + 1)) 0) atTop (𝓝 0)
        rw [h0]
        exact tendsto_one_div_add_atTop_nhds_zero_nat
      · show Tendsto (fun n : ℕ ↦ timeVec (1 / ((n : ℝ) + 1)) 1) atTop (𝓝 0)
        simp only [tv1]; exact tendsto_const_nhds
      · show Tendsto (fun n : ℕ ↦ timeVec (1 / ((n : ℝ) + 1)) 2) atTop (𝓝 0)
        simp only [tv2]; exact tendsto_const_nhds
      · show Tendsto (fun n : ℕ ↦ timeVec (1 / ((n : ℝ) + 1)) 3) atTop (𝓝 0)
        simp only [tv3]; exact tendsto_const_nhds
    have hcomp := hcont.comp hpath
    rw [osTubeOp_real] at hcomp
    refine hcomp.congr fun n ↦ ?_
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    show inner ℂ w (osTubeOp hS (timeVec t) (timeVec ε) w) =
      inner ℂ w (osTubeOp hS (timeVec ((t : ℂ) + (ε : ℂ) * Complex.I).re)
        (timeVec ((t : ℂ) + (ε : ℂ) * Complex.I).im) w)
    have hre_z : ((t : ℂ) + (ε : ℂ) * Complex.I).re = t := by simp
    have him_z : ((t : ℂ) + (ε : ℂ) * Complex.I).im = ε := by simp
    rw [hre_z, him_z]
  have hlim1' : Tendsto (fun n : ℕ ↦ F₂ ((t : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 (inner ℂ v
        (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) ![t * Real.cosh χ, t * Real.sinh χ, 0, 0] v))) :=
    hlim1.congr fun n ↦ hUHP_eq (by
      set ε : ℝ := 1 / ((n : ℝ) + 1)
      have him_z : ((t : ℂ) + (ε : ℂ) * Complex.I).im = ε := by simp
      show 0 < ((t : ℂ) + (ε : ℂ) * Complex.I).im
      rw [him_z]
      positivity)
  have hfinal := tendsto_nhds_unique hlim2 hlim1'
  simp only [ContinuousLinearMap.comp_apply]
  rw [osBoost01_inner_adj hS ho4 χ v]
  exact hfinal

/-! ### Step 3C. Axis-1 translations via `boost01 1` linear combination -/

lemma boost01Mat_mulVec_timeVec (χ t : ℝ) :
    Matrix.mulVec (boost01 χ).mat (timeVec t) = ![t * Real.cosh χ, t * Real.sinh χ, 0, 0] := by
  funext μ
  fin_cases μ <;>
    simp [boost01, boost01Mat, timeVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

lemma boost01Mat_mulVec_axis1 (χ s : ℝ) :
    Matrix.mulVec (boost01 χ).mat ![0, s, 0, 0] = ![s * Real.sinh χ, s * Real.cosh χ, 0, 0] := by
  funext μ
  fin_cases μ <;>
    simp [boost01, boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

lemma boost01Mat_mulVec_transverse (χ a₂ a₃ : ℝ) :
    Matrix.mulVec (boost01 χ).mat ![0, 0, a₂, a₃] = ![0, 0, a₂, a₃] := by
  funext μ
  fin_cases μ <;>
    simp [boost01, boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- **BOOST COVARIANCE ON AXIS-1 SPACE TRANSLATIONS (`osBoost01_stOp_axis1_conj`):**
    For all `χ, s : ℝ`,
    `osBoost01 χ ∘ stOp ![0, s, 0, 0] ∘ osBoost01 (-χ) = stOp ![s sinh χ, s cosh χ, 0, 0]`. -/
theorem osBoost01_stOp_axis1_conj (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (χ s : ℝ) :
    (osBoost01 hS ho4 χ).comp
        ((stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) ![0, s, 0, 0]).comp
          (osBoost01 hS ho4 (-χ))) =
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) ![s * Real.sinh χ, s * Real.cosh χ, 0, 0] := by
  have hL := offDiag_spaceTimeLaws hS
  have hsh1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr one_pos).ne'
  set t₁ : ℝ := s / Real.sinh 1
  set t₀ : ℝ := -(s * Real.cosh 1 / Real.sinh 1)
  have hdecomp : (![0, s, 0, 0] : Spacetime4) =
      ![t₁ * Real.cosh 1, t₁ * Real.sinh 1, 0, 0] + timeVec t₀ := by
    funext μ
    rcases fin4_cases' μ with rfl | rfl | rfl | rfl
    · simp [tv0, t₁, t₀]; ring
    · simp [tv1, t₁]
    · simp [tv2]
    · simp [tv3]
  have hconj1 : (osBoost01 hS ho4 χ).comp
        ((stOp (osST (osDataOfOffDiag hS) (spaceOp hS))
          ![t₁ * Real.cosh 1, t₁ * Real.sinh 1, 0, 0]).comp (osBoost01 hS ho4 (-χ))) =
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS))
        ![t₁ * Real.cosh (χ + 1), t₁ * Real.sinh (χ + 1), 0, 0] := by
    rw [← osBoost01_stOp_timeAxis_conj hS ho4 1 t₁,
      ← osBoost01_stOp_timeAxis_conj hS ho4 (χ + 1) t₁]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply]
    have h1 := osBoost01_add hS ho4 χ 1
    have h2 := osBoost01_add hS ho4 (-1) (-χ)
    have e : (-1 : ℝ) + -χ = -(χ + 1) := by ring
    rw [e] at h2
    rw [h1, h2]
    rfl
  have hconj0 := osBoost01_stOp_timeAxis_conj hS ho4 χ t₀
  have hcancel : (osBoost01 hS ho4 (-χ)).comp (osBoost01 hS ho4 χ) = 1 := by
    rw [← osBoost01_add, neg_add_cancel, osBoost01_zero]
  rw [hdecomp, stOp_add hL]
  have hsplit : (osBoost01 hS ho4 χ).comp
        (((stOp (osST (osDataOfOffDiag hS) (spaceOp hS))
            ![t₁ * Real.cosh 1, t₁ * Real.sinh 1, 0, 0]).comp
          (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (timeVec t₀))).comp
          (osBoost01 hS ho4 (-χ))) =
      ((osBoost01 hS ho4 χ).comp
        ((stOp (osST (osDataOfOffDiag hS) (spaceOp hS))
          ![t₁ * Real.cosh 1, t₁ * Real.sinh 1, 0, 0]).comp (osBoost01 hS ho4 (-χ)))).comp
      ((osBoost01 hS ho4 χ).comp
        ((stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (timeVec t₀)).comp
          (osBoost01 hS ho4 (-χ)))) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply]
    have hc := congrFun (congrArg DFunLike.coe hcancel)
      (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (timeVec t₀) (osBoost01 hS ho4 (-χ) v))
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at hc
    rw [hc]
  rw [hsplit, hconj1, hconj0, ← stOp_add hL]
  congr 1
  funext μ
  rcases fin4_cases' μ with rfl | rfl | rfl | rfl
  · simp only [Pi.add_apply, Matrix.cons_val_zero, t₁, t₀, Real.cosh_add]
    field_simp [hsh1]
    ring
  · simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
      t₁, t₀, Real.sinh_add]
    field_simp [hsh1]
    ring
  · simp
  · simp

/-! ### Step 3D. Transverse translations `![0, 0, a₂, a₃]` and `O(2)_{23}` via `jetGroup_intertwine` -/

lemma rot01Angle_fix_transverse (σ a₂ a₃ : ℝ) :
    o4Equiv4 (rot01Angle σ) (spaceVec ![0, a₂, a₃]) = spaceVec ![0, a₂, a₃] := by
  have hrot : rot01Angle σ =
      rot01Orthogonal (Real.cos σ) (Real.sin σ) (Real.cos_sq_add_sin_sq σ) := rfl
  funext μ
  rcases fin4_cases' μ with rfl | rfl | rfl | rfl
  · rw [hrot, rot01_apply_zero, sv0, sv1]; simp
  · rw [hrot, rot01_apply_one, sv0, sv1]; simp
  · rw [hrot, rot01_apply_two]
  · rw [hrot, rot01_apply_three]

/-- Shifting a `RotGen` along transverse directions `(0, 0, a₂, a₃)` preserves its exact rotation
    radius `x.δ`! -/
def rotGenTransverseShift (x : RotGen) (a₂ a₃ : ℝ) : RotGen := by
  let a : Spacetime4 := spaceVec ![0, a₂, a₃]
  let B : ℝ := Real.sqrt (a₂ ^ 2 + a₃ ^ 2)
  let N : ℕ := x.n + Nat.ceil B + 1
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hN_ge : (x.n : ℝ) ≤ (N : ℝ) := by
    dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil B)]
  have hN_rad : ((x.n : ℝ) + 1) + B ≤ (N : ℝ) + 1 := by
    dsimp [N]; push_cast; linarith [Nat.le_ceil B]
  refine ⟨x.P.strans ![0, a₂, a₃], x.δ, N, x.hδ, fun σ hσ ↦ ?_⟩
  obtain ⟨tLow, tHigh, hsb, hgb⟩ := x.hcls σ hσ
  have hfn : ∀ k : Fin x.P.r, o4Fn (rot01Angle σ) (transFn a (x.P.f k)) =
      transFn a (o4Fn (rot01Angle σ) (x.P.f k)) := fun k ↦ by
    rw [o4Fn_transFn, rot01Angle_fix_transverse]
  refine ⟨tLow, tHigh, ⟨by positivity, ?_, ?_, ?_, hsb.2.2.2.2.1, hsb.2.2.2.2.2.1,
    hsb.2.2.2.2.2.2⟩, ⟨?_, ?_⟩⟩
  · intro k v
    show (o4Fn (rot01Angle σ) (transFn a (x.P.f k)) v).im = 0
    rw [hfn k, transFn_apply]
    exact hsb.2.1 k (v - a)
  · intro k v hv
    change o4Fn (rot01Angle σ) (transFn a (x.P.f k)) v ≠ 0 at hv
    rw [hfn k, transFn_apply] at hv
    have hb := hsb.2.2.1 k (v - a) hv
    have ha_norm : euclidNormSq4 a = B ^ 2 := by
      rw [euclidNormSq4_eq, Real.sq_sqrt (by positivity)]
      dsimp only [a]
      rw [sv0, sv1, sv2, sv3]
      simp
    have htri : euclidNormSq4 v ≤ (((x.n : ℝ) + 1) + B) ^ 2 := by
      have hsub : v = (v - a) + a := (sub_add_cancel v a).symm
      let r₁ : ℝ := Real.sqrt (euclidNormSq4 (v - a))
      have hr₁_le : r₁ ≤ (x.n : ℝ) + 1 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, hb⟩
      have hcs : (∑ μ : Fin 4, (v - a) μ * a μ) ^ 2 ≤ euclidNormSq4 (v - a) * euclidNormSq4 a := by
        rw [euclidNormSq4_eq, euclidNormSq4_eq, Fin.sum_univ_four]
        nlinarith [sq_nonneg ((v - a) 0 * a 1 - (v - a) 1 * a 0),
          sq_nonneg ((v - a) 0 * a 2 - (v - a) 2 * a 0),
          sq_nonneg ((v - a) 0 * a 3 - (v - a) 3 * a 0),
          sq_nonneg ((v - a) 1 * a 2 - (v - a) 2 * a 1),
          sq_nonneg ((v - a) 1 * a 3 - (v - a) 3 * a 1),
          sq_nonneg ((v - a) 2 * a 3 - (v - a) 3 * a 2)]
      have hdot : ∑ μ : Fin 4, (v - a) μ * a μ ≤ ((x.n : ℝ) + 1) * B := by
        have h1 : (∑ μ : Fin 4, (v - a) μ * a μ) ^ 2 ≤ (((x.n : ℝ) + 1) * B) ^ 2 := by
          rw [mul_pow, ← ha_norm]
          exact hcs.trans (mul_le_mul_of_nonneg_right hb (by rw [ha_norm]; positivity))
        have hp : 0 ≤ ((x.n : ℝ) + 1) * B := by positivity
        nlinarith [sq_nonneg ((∑ μ : Fin 4, (v - a) μ * a μ) - ((x.n : ℝ) + 1) * B),
          sq_nonneg ((∑ μ : Fin 4, (v - a) μ * a μ) + ((x.n : ℝ) + 1) * B)]
      have hexp : euclidNormSq4 v = euclidNormSq4 (v - a) + 2 * (∑ μ : Fin 4, (v - a) μ * a μ) +
          euclidNormSq4 a := by
        rw [euclidNormSq4_eq, euclidNormSq4_eq, euclidNormSq4_eq, Fin.sum_univ_four]
        simp only [Pi.sub_apply]
        ring
      rw [hexp, ha_norm]
      nlinarith
    exact htri.trans (pow_le_pow_left₀ (by positivity) hN_rad 2)
  · intro k v hv
    change o4Fn (rot01Angle σ) (transFn a (x.P.f k)) v ≠ 0 at hv
    rw [hfn k, transFn_apply] at hv
    have hs := hsb.2.2.2.1 k (v - a) hv
    have ha0 : (v - a) 0 = v 0 := by simp [a, spaceVec]
    rwa [ha0] at hs
  · intro k
    have hinv : 1 / ((N : ℝ) + 1) ≤ 1 / ((x.n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact hinv.trans (hgb.1 k)
  · intro i j hij
    have hinv : 1 / ((N : ℝ) + 1) ≤ 1 / ((x.n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith [hgb.2 i j hij]

/-- **TRANSVERSE TRANSLATIONS COMMUTE WITH `osBoost01` (`osBoost01_stOp_transverse_commute`):**
    Via `jetGroup_intertwine`, `stOp ![0, 0, a₂, a₃]` commutes with `osBoost01 hS ho4 χ`. -/
theorem osBoost01_stOp_transverse_commute (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (χ a₂ a₃ : ℝ) :
    (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) ![0, 0, a₂, a₃]).comp (osBoost01 hS ho4 χ) =
      (osBoost01 hS ho4 χ).comp
        (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) ![0, 0, a₂, a₃]) := by
  have hST_eq : stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) ![0, 0, a₂, a₃] =
      Cx.map (spaceOp hS ![0, a₂, a₃]) := by
    apply ContinuousLinearMap.ext
    intro v
    have hvec : (![0, 0, a₂, a₃] : Spacetime4) = spaceVec ![0, a₂, a₃] := by
      funext μ; rcases fin4_cases' μ with rfl | rfl | rfl | rfl <;> rfl
    rw [hvec, stOp_spaceVec]
  rw [hST_eq]
  set T : OSHilbertC (osDataOfOffDiag hS) →L[ℂ] OSHilbertC (osDataOfOffDiag hS) :=
    Cx.map (spaceOp hS ![0, a₂, a₃])
  have hSC := datum_sumCurves hS ho4
  refine jetGroup_intertwine (molFamily_jetFamily hSC) (molFamily_jetFamily hSC) T ?_ χ
  rintro _ ⟨x, r, k, hr, hk, rfl⟩
  let x' : RotGen := rotGenTransverseShift x a₂ a₃
  have hx'_δ : x'.δ = x.δ := rfl
  have hwc_eq : (fun θ : ℝ ↦ T (wc (curveV hS) (fun z : RotGen ↦ z.δ) x θ)) =
      wc (curveV hS) (fun z : RotGen ↦ z.δ) x' := by
    funext θ
    by_cases hθ : |θ| ≤ x.δ
    · rw [wc_of_abs_le hθ, wc_of_abs_le (by rwa [hx'_δ])]
      unfold curveV T
      rw [map_spaceOp_chainVec]
      congr 1
      have hA : o4Equiv4 (rot01Angle θ) (timeVec 0 + spaceVec ![0, a₂, a₃]) =
          timeVec 0 + spaceVec ![0, a₂, a₃] := by
        have ht0 : timeVec 0 = 0 := by funext μ; unfold timeVec; split_ifs <;> rfl
        rw [ht0, zero_add, rot01Angle_fix_transverse]
      have htr := PChain.o4_translate (x.adm hθ) (le_refl 0) (le_refl 0) ![0, a₂, a₃] ![0, a₂, a₃] hA
      rw [PChain.shift_zero, PChain.shift_zero] at htr
      exact htr.symm
    · have hnot : θ ∉ Set.Icc (-x.δ) x.δ := fun h ↦ hθ (abs_le.mpr h)
      have h1 : wc (curveV hS) (fun z : RotGen ↦ z.δ) x θ = 0 := by
        change (Set.Icc (-x.δ) x.δ).indicator (curveV hS x) θ = 0
        exact Set.indicator_of_notMem hnot _
      have h2 : wc (curveV hS) (fun z : RotGen ↦ z.δ) x' θ = 0 := by
        change (Set.Icc (-x'.δ) x'.δ).indicator (curveV hS x') θ = 0
        rw [hx'_δ]
        exact Set.indicator_of_notMem hnot _
      rw [h1, h2, map_zero]
  refine ⟨x', r, k, by show r < x'.δ; rwa [hx'_δ], hk, ?_⟩
  funext n
  unfold molJet mol
  have hint := integrable_mol_integrand (hSC.integrable_wc x) (hk.iterate n) 0
  rw [← ContinuousLinearMap.integral_comp_comm T hint]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [clm_real_smul]
  have hθ := congrFun hwc_eq θ
  exact congrArg (((kD^[n] k) (θ - 0)) • ·) hθ

lemma spaceO4_comm_rot01_of_fix0 {M : O3} (hM : Matrix.mulVec M.1 ![1, 0, 0] = ![1, 0, 0])
    (σ : ℝ) : spaceO4 M * rot01Angle σ = rot01Angle σ * spaceO4 M := by
  have hcol0 : ∀ i : Fin 3, M.1 i 0 = if i = 0 then 1 else 0 := by
    intro i
    have hi := congrFun hM i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
    fin_cases i <;> simpa using hi
  have hrow0 : ∀ j : Fin 3, M.1 0 j = if j = 0 then 1 else 0 := by
    have h00 : (M.1 * M.1.transpose) 0 0 = 1 := by
      have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp M.2) 0) 0
      simpa using h
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h00
    simp only [Matrix.transpose_apply, hcol0 0, ↓reduceIte] at h00
    have h01 : M.1 0 1 = 0 := by nlinarith [sq_nonneg (M.1 0 1), sq_nonneg (M.1 0 2)]
    have h02 : M.1 0 2 = 0 := by nlinarith [sq_nonneg (M.1 0 1), sq_nonneg (M.1 0 2)]
    intro j
    fin_cases j
    · simpa using hcol0 0
    · simpa using h01
    · simpa using h02
  have hB00 : blockSO3Mat M.1 0 0 = 1 := blockSO3Mat_zero_zero M.1
  have hB01 : blockSO3Mat M.1 0 1 = 0 := blockSO3Mat_zero_succ M.1 0
  have hB02 : blockSO3Mat M.1 0 2 = 0 := blockSO3Mat_zero_succ M.1 1
  have hB03 : blockSO3Mat M.1 0 3 = 0 := blockSO3Mat_zero_succ M.1 2
  have hB10 : blockSO3Mat M.1 1 0 = 0 := blockSO3Mat_succ_zero M.1 0
  have hB20 : blockSO3Mat M.1 2 0 = 0 := blockSO3Mat_succ_zero M.1 1
  have hB30 : blockSO3Mat M.1 3 0 = 0 := blockSO3Mat_succ_zero M.1 2
  have hB11 : blockSO3Mat M.1 1 1 = 1 := by simpa [hcol0 0] using blockSO3Mat_succ_succ M.1 0 0
  have hB12 : blockSO3Mat M.1 1 2 = 0 := by simpa [hrow0 1] using blockSO3Mat_succ_succ M.1 0 1
  have hB13 : blockSO3Mat M.1 1 3 = 0 := by simpa [hrow0 2] using blockSO3Mat_succ_succ M.1 0 2
  have hB21 : blockSO3Mat M.1 2 1 = 0 := by simpa [hcol0 1] using blockSO3Mat_succ_succ M.1 1 0
  have hB31 : blockSO3Mat M.1 3 1 = 0 := by simpa [hcol0 2] using blockSO3Mat_succ_succ M.1 2 0
  apply Subtype.ext
  change (spaceO4 M).1 * (rot01Angle σ).1 = (rot01Angle σ).1 * (spaceO4 M).1
  ext i j
  have hrot_mat : (rot01Angle σ).1 = !![Real.cos σ, -Real.sin σ, 0, 0;
      Real.sin σ, Real.cos σ, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := rfl
  simp only [spaceO4_val, hrot_mat, Matrix.mul_apply, Fin.sum_univ_four]
  rcases fin4_cases' i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases' j with rfl | rfl | rfl | rfl <;>
    simp [hB00, hB01, hB02, hB03, hB10, hB20, hB30, hB11, hB12, hB13, hB21, hB31]

/-- Rotating a `RotGen` by an element `M ∈ O(3)` fixing axis 1 preserves BOTH `x.δ` and `x.n`. -/
def rotGenRot23 (x : RotGen) (M : O3) (hM : Matrix.mulVec M.1 ![1, 0, 0] = ![1, 0, 0]) :
    RotGen := by
  refine ⟨x.P.rot M, x.δ, x.n, x.hδ, fun σ hσ ↦ ?_⟩
  obtain ⟨tLow, tHigh, hsb, hgb⟩ := x.hcls σ hσ
  have hcomm : rot01Angle σ * spaceO4 M = spaceO4 M * rot01Angle σ :=
    (spaceO4_comm_rot01_of_fix0 hM σ).symm
  have hfn : ∀ k : Fin x.P.r, o4Fn (rot01Angle σ) (rotFn M (x.P.f k)) =
      rotFn M (o4Fn (rot01Angle σ) (x.P.f k)) := fun k ↦ by
    ext v
    show x.P.f k (o4Equiv4 (spaceO4 M⁻¹) (o4Equiv4 (rot01Angle σ)⁻¹ v)) =
      x.P.f k (o4Equiv4 (rot01Angle σ)⁻¹ (o4Equiv4 (spaceO4 M⁻¹) v))
    rw [← o4Equiv4_mul, ← o4Equiv4_mul]
    congr 2
    have h1 : spaceO4 M⁻¹ * (rot01Angle σ)⁻¹ = (rot01Angle σ * spaceO4 M)⁻¹ := by
      rw [mul_inv_rev]
      congr 1
      apply Subtype.ext
      have hinv : (spaceO4 M)⁻¹ * spaceO4 M = 1 := inv_mul_cancel _
      have hinv2 : spaceO4 M⁻¹ * spaceO4 M = 1 := by
        rw [← spaceO4_mul, inv_mul_cancel, spaceO4_one]
      have heq := eq_inv_of_mul_eq_one_left hinv2
      exact congrArg Subtype.val heq
    have h2 : (rot01Angle σ)⁻¹ * spaceO4 M⁻¹ = (spaceO4 M * rot01Angle σ)⁻¹ := by
      rw [mul_inv_rev]
      congr 1
      apply Subtype.ext
      have hinv2 : spaceO4 M⁻¹ * spaceO4 M = 1 := by
        rw [← spaceO4_mul, inv_mul_cancel, spaceO4_one]
      exact congrArg Subtype.val (eq_inv_of_mul_eq_one_left hinv2)
    rw [h1, h2, hcomm]
  refine ⟨tLow, tHigh, ⟨hsb.1, ?_, ?_, ?_, hsb.2.2.2.2.1, hsb.2.2.2.2.2.1, hsb.2.2.2.2.2.2⟩,
    hgb⟩
  · intro k v
    show (o4Fn (rot01Angle σ) (rotFn M (x.P.f k)) v).im = 0
    rw [hfn k, rotFn_apply]
    exact hsb.2.1 k _
  · intro k v hv
    change o4Fn (rot01Angle σ) (rotFn M (x.P.f k)) v ≠ 0 at hv
    rw [hfn k, rotFn_apply] at hv
    have hb := hsb.2.2.1 k _ hv
    rwa [euclidNormSq4_o4Equiv4] at hb
  · intro k v hv
    change o4Fn (rot01Angle σ) (rotFn M (x.P.f k)) v ≠ 0 at hv
    rw [hfn k, rotFn_apply] at hv
    have hs := hsb.2.2.2.1 k _ hv
    rwa [rotVec_zero] at hs

/-- **`O(2)_{23}` ROTATIONS FIXING AXIS 1 COMMUTE WITH `osBoost01` (`osBoost01_rot23_commute`):**
    For every `M : O3` with `M *ᵥ ![1, 0, 0] = ![1, 0, 0]`, `Cx.map (rotOp hS M _)` commutes
    with `osBoost01 hS ho4 χ` (via `jetGroup_intertwine`). -/
theorem osBoost01_rot23_commute (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (M : O3) (hM : Matrix.mulVec M.1 ![1, 0, 0] = ![1, 0, 0]) (χ : ℝ) :
    (Cx.map (rotOp hS M (spaceRotInv_of_o4 ho4 M⁻¹))).comp (osBoost01 hS ho4 χ) =
      (osBoost01 hS ho4 χ).comp (Cx.map (rotOp hS M (spaceRotInv_of_o4 ho4 M⁻¹))) := by
  set T : OSHilbertC (osDataOfOffDiag hS) →L[ℂ] OSHilbertC (osDataOfOffDiag hS) :=
    Cx.map (rotOp hS M (spaceRotInv_of_o4 ho4 M⁻¹))
  have hSC := datum_sumCurves hS ho4
  refine jetGroup_intertwine (molFamily_jetFamily hSC) (molFamily_jetFamily hSC) T ?_ χ
  rintro _ ⟨x, r, k, hr, hk, rfl⟩
  let x' : RotGen := rotGenRot23 x M hM
  have hx'_δ : x'.δ = x.δ := rfl
  have hwc_eq : (fun θ : ℝ ↦ T (wc (curveV hS) (fun z : RotGen ↦ z.δ) x θ)) =
      wc (curveV hS) (fun z : RotGen ↦ z.δ) x' := by
    funext θ
    by_cases hθ : |θ| ≤ x.δ
    · rw [wc_of_abs_le hθ, wc_of_abs_le (by rwa [hx'_δ])]
      unfold curveV T chainVec
      rw [Cx.map_ofReal, rotOp_embed, rotLin_apply, Finsupp.mapDomain_single]
      have hPeq : (x.P.o4 (rot01Angle θ)).rot M = x'.P.o4 (rot01Angle θ) := by
        have hcomm : rot01Angle θ * spaceO4 M = spaceO4 M * rot01Angle θ :=
          (spaceO4_comm_rot01_of_fix0 hM θ).symm
        have hadm_x' : x'.P.O4Adm (rot01Angle θ) := x'.adm (by rwa [hx'_δ])
        rw [PChain.o4_of (x.adm hθ), PChain.o4_of hadm_x']
        refine PChain.eq_of_f (funext fun i ↦ ?_)
        ext v
        show x.P.f i (o4Equiv4 (rot01Angle θ)⁻¹ (o4Equiv4 (spaceO4 M⁻¹) v)) =
          x.P.f i (o4Equiv4 (spaceO4 M⁻¹) (o4Equiv4 (rot01Angle θ)⁻¹ v))
        rw [← o4Equiv4_mul, ← o4Equiv4_mul]
        congr 2
        have hinv2 : spaceO4 M⁻¹ = (spaceO4 M)⁻¹ :=
          eq_inv_of_mul_eq_one_left (by rw [← spaceO4_mul, inv_mul_cancel, spaceO4_one])
        rw [hinv2, ← mul_inv_rev, ← mul_inv_rev, hcomm]
      rw [hPeq]
    · have hnot : θ ∉ Set.Icc (-x.δ) x.δ := fun h ↦ hθ (abs_le.mpr h)
      have h1 : wc (curveV hS) (fun z : RotGen ↦ z.δ) x θ = 0 := by
        change (Set.Icc (-x.δ) x.δ).indicator (curveV hS x) θ = 0
        exact Set.indicator_of_notMem hnot _
      have h2 : wc (curveV hS) (fun z : RotGen ↦ z.δ) x' θ = 0 := by
        change (Set.Icc (-x'.δ) x'.δ).indicator (curveV hS x') θ = 0
        rw [hx'_δ]
        exact Set.indicator_of_notMem hnot _
      rw [h1, h2, map_zero]
  refine ⟨x', r, k, by show r < x'.δ; rwa [hx'_δ], hk, ?_⟩
  funext n
  unfold molJet mol
  have hint := integrable_mol_integrand (hSC.integrable_wc x) (hk.iterate n) 0
  rw [← ContinuousLinearMap.integral_comp_comm T hint]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [clm_real_smul]
  exact congrArg (((kD^[n] k) (θ - 0)) • ·) (congrFun hwc_eq θ)

/-! ### Step 3E. Full 4D `(0, 1)`-boost covariance of translations, spectral measure, and `osTubeOp` -/

/-- **FULL 4D `(0, 1)`-BOOST--TRANSLATION SEMIDIRECT LAW (`osBoost01_stOp_conj`):**
    For ALL `χ : ℝ` and ALL `x : Spacetime4`,
    `osBoost01 χ ∘ stOp x ∘ osBoost01 (-χ) = stOp (boost01 χ *ᵥ x)`. -/
theorem osBoost01_stOp_conj (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (χ : ℝ) (x : Spacetime4) :
    (osBoost01 hS ho4 χ).comp
        ((stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x).comp (osBoost01 hS ho4 (-χ))) =
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (Matrix.mulVec (boost01 χ).mat x) := by
  have hL := offDiag_spaceTimeLaws hS
  have hdecomp : x = timeVec (x 0) + ![0, x 1, 0, 0] + ![0, 0, x 2, x 3] := by
    funext μ
    rcases fin4_cases' μ with rfl | rfl | rfl | rfl
    · simp only [Pi.add_apply, tv0]; change x 0 = x 0 + 0 + 0; ring
    · simp only [Pi.add_apply, tv1]; change x 1 = 0 + x 1 + 0; ring
    · simp only [Pi.add_apply, tv2]; change x 2 = 0 + 0 + x 2; ring
    · simp only [Pi.add_apply, tv3]; change x 3 = 0 + 0 + x 3; ring
  have hcancel : (osBoost01 hS ho4 (-χ)).comp (osBoost01 hS ho4 χ) = 1 := by
    rw [← osBoost01_add, neg_add_cancel, osBoost01_zero]
  have hcancel' : (osBoost01 hS ho4 χ).comp (osBoost01 hS ho4 (-χ)) = 1 := by
    rw [← osBoost01_add, add_neg_cancel, osBoost01_zero]
  have hconj_tr : (osBoost01 hS ho4 χ).comp
        ((stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) ![0, 0, x 2, x 3]).comp
          (osBoost01 hS ho4 (-χ))) =
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) ![0, 0, x 2, x 3] := by
    rw [← ContinuousLinearMap.comp_assoc, ← osBoost01_stOp_transverse_commute hS ho4 χ (x 2) (x 3),
      ContinuousLinearMap.comp_assoc, hcancel']
    exact ContinuousLinearMap.comp_id _
  have hconj_add : ∀ a b : Spacetime4,
      (osBoost01 hS ho4 χ).comp
          ((stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (a + b)).comp
            (osBoost01 hS ho4 (-χ))) =
        ((osBoost01 hS ho4 χ).comp
          ((stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) a).comp
            (osBoost01 hS ho4 (-χ)))).comp
        ((osBoost01 hS ho4 χ).comp
          ((stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) b).comp
            (osBoost01 hS ho4 (-χ)))) := by
    intro a b
    rw [stOp_add hL]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply]
    have hc := congrFun (congrArg DFunLike.coe hcancel)
      (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) b (osBoost01 hS ho4 (-χ) v))
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at hc
    rw [hc]
  conv_lhs => rw [hdecomp]
  rw [hconj_add, hconj_add, osBoost01_stOp_timeAxis_conj hS ho4 χ (x 0),
    osBoost01_stOp_axis1_conj hS ho4 χ (x 1), hconj_tr,
    ← boost01Mat_mulVec_timeVec χ (x 0), ← boost01Mat_mulVec_axis1 χ (x 1),
    ← boost01Mat_mulVec_transverse χ (x 2) (x 3), ← stOp_add hL, ← stOp_add hL,
    ← Matrix.mulVec_add, ← Matrix.mulVec_add, ← hdecomp]

/-- **TARGET `hU_mul` ON THE `(ℝ⁴ ⋊ A₀₁)` POINCARÉ SUBGROUP (`osBoost01_poincare_mul`):**
    In `PoincareProper4D`'s own shape, `upcBoost01` satisfies exact semidirect multiplication. -/
theorem osBoost01_poincare_mul (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (g₁ g₂ : PoincareProper4D) (χ₁ χ₂ : ℝ)
    (h₁ : g₁.Λ = boost01 χ₁) (h₂ : g₂.Λ = boost01 χ₂) :
    (g₁ * g₂).Λ = boost01 (χ₁ + χ₂) ∧
      upcBoost01 hS ho4 (g₁ * g₂).a (χ₁ + χ₂) =
        (upcBoost01 hS ho4 g₁.a χ₁).comp (upcBoost01 hS ho4 g₂.a χ₂) := by
  have hL := offDiag_spaceTimeLaws hS
  refine ⟨?_, ?_⟩
  · show g₁.Λ * g₂.Λ = boost01 (χ₁ + χ₂)
    rw [h₁, h₂, boost01_add]
  · have ha : (g₁ * g₂).a = g₁.a + Matrix.mulVec (boost01 χ₁).mat g₂.a := by
      show g₁.a + Matrix.mulVec g₁.Λ.mat g₂.a = _
      rw [h₁]
    unfold upcBoost01
    rw [ha, stOp_add hL, ← osBoost01_stOp_conj hS ho4 χ₁ g₂.a, osBoost01_add]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply]
    have hcancel : osBoost01 hS ho4 (-χ₁) (osBoost01 hS ho4 χ₁ (osBoost01 hS ho4 χ₂ v)) =
        osBoost01 hS ho4 χ₂ v := by
      rw [← ContinuousLinearMap.comp_apply, ← osBoost01_add, neg_add_cancel, osBoost01_zero]
      rfl
    rw [hcancel]

/-- **LORENTZ BOOST COVARIANCE OF THE SPECTRAL MEASURE (`osBoost01_momentumMeasure`):**
    `momentumMeasure (osBoost01 χ v) = (momentumMeasure v).map (boost01 χ *ᵥ ·)`. -/
theorem osBoost01_momentumMeasure (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (χ : ℝ) (v : OSHilbertC (osDataOfOffDiag hS)) :
    momentumMeasure (offDiag_spaceTimeLaws hS) (osBoost01 hS ho4 χ v) =
      (momentumMeasure (offDiag_spaceTimeLaws hS) v).map (Matrix.mulVec (boost01 χ).mat) := by
  have hL := offDiag_spaceTimeLaws hS
  have hmeas : Measurable (Matrix.mulVec (boost01 χ).mat) :=
    (Matrix.mulVecLin (boost01 χ).mat).continuous_of_finiteDimensional.measurable
  have hfin : IsFiniteMeasure ((momentumMeasure hL v).map (Matrix.mulVec (boost01 χ).mat)) :=
    Measure.isFiniteMeasure_map _ _
  refine momentumMeasure_unique hL _ fun x ↦ ?_
  have hc : Continuous fun q : Spacetime4 ↦ Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) :=
    continuous_mPhase x
  rw [integral_map hmeas.aemeasurable hc.aestronglyMeasurable]
  have hconj := osBoost01_stOp_conj hS ho4 (-χ) x
  have h1 : inner ℂ (osBoost01 hS ho4 χ v)
      (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x (osBoost01 hS ho4 χ v)) =
      inner ℂ v (stOp (osST (osDataOfOffDiag hS) (spaceOp hS))
        (Matrix.mulVec (boost01 (-χ)).mat x) v) := by
    have h0 := osBoost01_inner_adj hS ho4 (-χ) v
      (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x (osBoost01 hS ho4 χ v))
    rw [neg_neg] at h0
    rw [← h0]
    have h2 := congrFun (congrArg DFunLike.coe hconj) v
    simp only [ContinuousLinearMap.comp_apply, neg_neg] at h2
    rw [h2]
  rw [h1, momentumMeasure_spec hL v]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  dsimp only
  have hmink := minkowskiInner4_mulVec (boost01 χ) q (Matrix.mulVec (boost01 (-χ)).mat x)
  rw [Matrix.mulVec_mulVec] at hmink
  have hid : (boost01 χ).mat * (boost01 (-χ)).mat = 1 := (boost01 χ).hmul_inv
  rw [hid, Matrix.one_mulVec] at hmink
  rw [hmink]

/-- **TARGET `hTube_lorentz` ON `(0, 1)`-BOOSTS (`osTubeOp_boost01_cov`):**
    For ALL `χ : ℝ` and ALL `x, y : Spacetime4`,
    `osBoost01 χ ∘ osTubeOp x y ∘ osBoost01 (-χ) = osTubeOp (boost01 χ *ᵥ x) (boost01 χ *ᵥ y)`. -/
theorem osTubeOp_boost01_cov (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (χ : ℝ) (x y : Spacetime4) :
    (osBoost01 hS ho4 χ).comp ((osTubeOp hS x y).comp (osBoost01 hS ho4 (-χ))) =
      osTubeOp hS (Matrix.mulVec (boost01 χ).mat x) (Matrix.mulVec (boost01 χ).mat y) := by
  have hL := offDiag_spaceTimeLaws hS
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, osTubeOp_apply]
  have hint : Integrable (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) •
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (x + s • y) (osBoost01 hS ho4 (-χ) v)) := by
    have h2 := (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x).integrable_comp
      (integrable_tubeDecay_integrand hS y (osBoost01 hS ho4 (-χ) v))
    refine h2.congr (Eventually.of_forall fun s ↦ ?_)
    show stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x
        ((1 / (1 + s ^ 2) : ℝ) • stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (s • y) _) = _
    rw [clm_real_smul, ← ContinuousLinearMap.comp_apply, ← stOp_add hL]
  rw [clm_real_smul, ← ContinuousLinearMap.integral_comp_comm _ hint]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [clm_real_smul]
  congr 1
  have hconj := congrFun (congrArg DFunLike.coe (osBoost01_stOp_conj hS ho4 χ (x + s • y))) v
  simp only [ContinuousLinearMap.comp_apply] at hconj
  rw [hconj, Matrix.mulVec_add, Matrix.mulVec_smul]

end BoostPoincare

/-! ## Part 4. Two-Sided Controls and Indispensability Witnesses (`coin`, `tele`, `wave`) -/

section Controls

/-- **DEAD CONTROL 1 (`coin_osTubeOp_eq_one`):**
    On the fair-sign family `coin_osHyp`, `osTubeOp` is identically `1` on all of `ℝ⁴ × ℝ⁴`. -/
theorem coin_osTubeOp_eq_one (x y : Spacetime4) :
    osTubeOp coin_osHyp x y = 1 := by
  have hst : ∀ a : Spacetime4,
      stOp (osST (osDataOfOffDiag coin_osHyp) (spaceOp coin_osHyp)) a = 1 := fun a ↦ by
    apply ContinuousLinearMap.ext
    intro v
    show osST (osDataOfOffDiag coin_osHyp) (spaceOp coin_osHyp) (-(a 0)) (spacePart a) v = v
    rw [osST_apply, coin_realTime_eq_one, coin_spaceOp_eq_one, Cx.map_one]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  rw [osTubeOp_apply]
  have e : (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) •
      stOp (osST (osDataOfOffDiag coin_osHyp) (spaceOp coin_osHyp)) (x + s • y) v) =
      fun s : ℝ ↦ (1 + s ^ 2)⁻¹ • v := by
    funext s
    rw [hst, one_apply_eq_self, one_div]
  rw [e, integral_smul_const, integral_univ_inv_one_add_sq, smul_smul,
    one_div_mul_cancel Real.pi_pos.ne', one_smul]
  rfl

/-- **DEAD CONTROL 2 (`coin_osBoost01_eq_one`):**
    On the fair-sign family `coin_osHyp` (`modelS_o4`), `osBoost01` is identically `1`. -/
theorem coin_osBoost01_eq_one (χ : ℝ) :
    osBoost01 coin_osHyp modelS_o4 χ = 1 := by
  have hchainRe_o4 : ∀ (A : Matrix.orthogonalGroup (Fin 4) ℝ) (P : PChain),
      P.O4Adm A → chainRe (P.o4 A) = chainRe P := by
    intro A P hA
    rw [PChain.o4_of hA]
    show (∏ i : Fin P.r, ∫ v : Spacetime4, o4Fn A (P.f i) v).re =
      (∏ i : Fin P.r, ∫ v : Spacetime4, P.f i v).re
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact MeasurePreserving.integral_comp'
      (f := (o4Equiv4 A⁻¹).toHomeomorph.toMeasurableEquiv)
      (Aperanton.Peristrophe.measurePreserving_o4Equiv4 A⁻¹) (fun v ↦ P.f i v)
  have hcurve_const : ∀ (x : RotGen) {σ : ℝ}, |σ| ≤ x.δ →
      curveV coin_osHyp x σ = chainVec coin_osHyp x.P := by
    intro x σ hσ
    have hnorm : ‖chainVec coin_osHyp (x.P.o4 (rot01Angle σ)) - chainVec coin_osHyp x.P‖ ^ 2 = 0 := by
      rw [norm_chainVec_sub]
      have he : osEmbed (osDataOfOffDiag coin_osHyp) (Finsupp.single (x.P.o4 (rot01Angle σ)) 1) -
          osEmbed (osDataOfOffDiag coin_osHyp) (Finsupp.single x.P 1) =
          osEmbed (osDataOfOffDiag coin_osHyp)
            (Finsupp.single (x.P.o4 (rot01Angle σ)) 1 - Finsupp.single x.P 1) :=
        (map_sub _ _ _).symm
      rw [he, osEmbed_norm_sq]
      show form modelS (Finsupp.single (x.P.o4 (rot01Angle σ)) 1 - Finsupp.single x.P 1)
        (Finsupp.single (x.P.o4 (rot01Angle σ)) 1 - Finsupp.single x.P 1) = 0
      simp only [map_sub, LinearMap.sub_apply, form_single, weight_kern coin_hSW]
      have hr : (x.P.o4 (rot01Angle σ)).r = x.P.r := by
        rw [PChain.o4_of (x.adm hσ)]
      rw [hr, hchainRe_o4 _ _ (x.adm hσ)]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hnorm))
  have hSC := datum_sumCurves coin_osHyp modelS_o4
  have hmol_const : ∀ (x : RotGen) {r : ℝ} {κ : ℝ → ℝ} (hκ : IsKer r κ) {s : ℝ},
      r + |s| ≤ x.δ →
      mol (wc (curveV coin_osHyp) (fun z : RotGen ↦ z.δ) x) κ s =
        (∫ u, κ u) • chainVec coin_osHyp x.P := by
    intro x r κ hκ s hs
    unfold mol
    have h1 : (fun θ : ℝ ↦ κ (θ - s) • wc (curveV coin_osHyp) (fun z : RotGen ↦ z.δ) x θ) =
        fun θ ↦ κ (θ - s) • chainVec coin_osHyp x.P := by
      funext θ
      by_cases hz : κ (θ - s) = 0
      · rw [hz, zero_smul, zero_smul]
      · have h2 : |θ - s| ≤ r := hκ.supp _ hz
        have h3 : |θ| ≤ |θ - s| + |s| := by
          rw [abs_le]
          constructor <;>
            linarith [le_abs_self (θ - s), neg_abs_le (θ - s), le_abs_self s, neg_abs_le s]
        rw [wc_of_abs_le (by linarith), hcurve_const x (by linarith)]
    rw [h1, integral_smul_const, integral_sub_right_eq_self (fun u ↦ κ u) s]
  have hjet_succ : ∀ (x : RotGen) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k), r < x.δ →
      ∀ n : ℕ, molJet (wc (curveV coin_osHyp) (fun z : RotGen ↦ z.δ) x) k (n + 1) = 0 := by
    intro x r k hk hr n
    have hd := hasDerivAt_mol_iterate (hSC.integrable_wc x) hk n 0
    have hpos : 0 < x.δ - r := by linarith
    have hconst : mol (wc (curveV coin_osHyp) (fun z : RotGen ↦ z.δ) x) (kD^[n] k) =ᶠ[𝓝 0]
        fun _ ↦ (∫ u, (kD^[n] k) u) • chainVec coin_osHyp x.P := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hpos] with s hs
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      exact hmol_const x (hk.iterate n) (by linarith)
    exact hd.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hconst)
  have hser : HasJetSeries (molFamily (curveV coin_osHyp) (fun z : RotGen ↦ z.δ))
      (fun _ ↦ (1 : OSHilbertC (osDataOfOffDiag coin_osHyp) →L[ℂ]
        OSHilbertC (osDataOfOffDiag coin_osHyp))) := by
    rintro _ ⟨x, r, k, hr, hk, rfl⟩ C ρ _ _ t _
    unfold jetF
    rw [tsum_eq_single 0 (fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [hjet_succ x hk hr m, smul_zero])]
    unfold jcoef
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
    rfl
  exact (jetGroup_unique (molFamily_jetFamily hSC) (fun _ _ ↦ rfl) hser χ).symm

/-- **LIVE MASSIVE CONTROL (`tele_osTubeOp_perp`):**
    On the flipping-sign family `tele_osHyp Δ hΔ` (`0 ≤ Δ`), every `v ⊥ Ω` is an exact eigenvector
    of `osTubeOp (tele_osHyp Δ hΔ) x y` with eigenvalue `exp(-Δ |y 0|) * exp(i Δ x 0)`. -/
theorem tele_osTubeOp_perp (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (v : OSHilbertC (osDataOfOffDiag (tele_osHyp Δ hΔ)))
    (hv : inner ℂ (osVacuumC (osDataOfOffDiag (tele_osHyp Δ hΔ))) v = 0)
    (x y : Spacetime4) :
    osTubeOp (tele_osHyp Δ hΔ) x y v =
      (((Real.exp (-(Δ * |y 0|)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Δ * x 0 : ℝ) : ℂ))) • v := by
  rw [osTubeOp_apply]
  have hst : ∀ a : Spacetime4,
      stOp (osST (osDataOfOffDiag (tele_osHyp Δ hΔ)) (spaceOp (tele_osHyp Δ hΔ))) a v =
        Complex.exp (Complex.I * ((Δ * a 0 : ℝ) : ℂ)) • v := fun a ↦ by
    show osST (osDataOfOffDiag (tele_osHyp Δ hΔ)) (spaceOp (tele_osHyp Δ hΔ))
        (-(a 0)) (spacePart a) v = _
    rw [tele_osST_apply Δ hΔ v hv]
    congr 2
    push_cast
    ring
  have e : (fun s : ℝ ↦ (1 / (1 + s ^ 2) : ℝ) •
      stOp (osST (osDataOfOffDiag (tele_osHyp Δ hΔ)) (spaceOp (tele_osHyp Δ hΔ))) (x + s • y) v) =
      fun s : ℝ ↦ ((Complex.exp (Complex.I * ((Δ * x 0 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (s : ℂ) * ((Δ * y 0 : ℝ) : ℂ)) / ((1 + s ^ 2 : ℝ) : ℂ))) • v) := by
    funext s
    rw [hst (x + s • y), ← Complex.coe_smul, smul_smul]
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]
    have e1 : Complex.I * ((Δ * (s * y 0) : ℝ) : ℂ) =
        Complex.I * (s : ℂ) * ((Δ * y 0 : ℝ) : ℂ) := by push_cast; ring
    rw [e1, Complex.ofReal_div, Complex.ofReal_one]
    ring
  rw [e, integral_smul_const, integral_const_mul, integral_exp_mul_I_div_one_add_sq,
    ← Complex.coe_smul, smul_smul]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [abs_mul, abs_of_nonneg hΔ]
  push_cast
  field_simp [hpi]

/-- At `Δ > 0`, `osTubeOp` on `tele_osHyp Δ` is strictly contracting (`≠ 1`), and violates the
    semigroup law when `y₂ ∉ ClosedForwardCone4D` (`y₁ = timeVec 1`, `y₂ = timeVec (-1)`). -/
theorem tele_osTubeOp_live_and_cone_needed (Δ : ℝ) (hΔ : 0 < Δ) :
    osTubeOp (tele_osHyp Δ hΔ.le) 0 (timeVec 1) ≠ 1 ∧
      osTubeOp (tele_osHyp Δ hΔ.le) 0 (timeVec 1 + timeVec (-1)) ≠
        (osTubeOp (tele_osHyp Δ hΔ.le) 0 (timeVec 1)).comp
          (osTubeOp (tele_osHyp Δ hΔ.le) 0 (timeVec (-1))) := by
  obtain ⟨ψ, hperp, hne⟩ := tele_excited Δ hΔ.le
  set v : OSHilbertC (osDataOfOffDiag (tele_osHyp Δ hΔ.le)) := Cx.ofReal ψ
  have hv_perp : inner ℂ (osVacuumC (osDataOfOffDiag (tele_osHyp Δ hΔ.le))) v = 0 := by
    unfold osVacuumC
    rw [Cx.inner_ofReal, hperp, Complex.ofReal_zero]
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hne
    have := congrArg norm h0
    rw [Cx.norm_ofReal, norm_zero] at this
    exact norm_eq_zero.mp this
  refine ⟨?_, ?_⟩
  · intro heq
    have h1 := congrFun (congrArg DFunLike.coe heq) v
    rw [tele_osTubeOp_perp Δ hΔ.le v hv_perp 0 (timeVec 1)] at h1
    have htv0 : timeVec 1 0 = 1 := by simp [timeVec]
    have h00 : (0 : Spacetime4) 0 = 0 := rfl
    rw [htv0, h00, abs_one, mul_one, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, one_apply_eq_self] at h1
    have hsc : (((Real.exp (-Δ) : ℝ) : ℂ) - 1) • v = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    rcases smul_eq_zero.mp hsc with hc | hv0
    · have hre := congrArg Complex.re (sub_eq_zero.mp hc)
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      have hlt : Real.exp (-Δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    · exact hv_ne hv0
  · intro heq
    have h1 := congrFun (congrArg DFunLike.coe heq) v
    have hsum0 : timeVec 1 + timeVec (-1) = 0 := by
      funext μ; simp only [Pi.add_apply, Pi.zero_apply]; unfold timeVec; split_ifs <;> ring
    rw [hsum0, osTubeOp_real, stOp_zero (offDiag_spaceTimeLaws (tele_osHyp Δ hΔ.le)),
      one_apply_eq_self, ContinuousLinearMap.comp_apply,
      tele_osTubeOp_perp Δ hΔ.le v hv_perp 0 (timeVec (-1)),
      map_smul, tele_osTubeOp_perp Δ hΔ.le v hv_perp 0 (timeVec 1), smul_smul] at h1
    have htv1 : timeVec 1 0 = 1 := by simp [timeVec]
    have htvm1 : timeVec (-1) 0 = -1 := by simp [timeVec]
    have h00 : (0 : Spacetime4) 0 = 0 := rfl
    rw [htv1, htvm1, h00, abs_one, abs_neg, abs_one, mul_one, mul_zero, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one, ← Complex.ofReal_mul, ← Real.exp_add] at h1
    have hsc : (((Real.exp (-Δ + -Δ) : ℝ) : ℂ) - 1) • v = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    rcases smul_eq_zero.mp hsc with hc | hv0
    · have hre := congrArg Complex.re (sub_eq_zero.mp hc)
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      have hlt : Real.exp (-Δ + -Δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    · exact hv_ne hv0

/-- **INDISPENSABILITY OF `ho4` (`wave_osTubeOp_semigroup_fails`):**
    On the spatial-wave family `wave_osHyp 1` (which satisfies `OffDiagOSHyp` but NOT `ho4`),
    the semigroup law `osTubeOp 0 (y₁ + y₂) = osTubeOp 0 y₁ ∘ osTubeOp 0 y₂` FAILS even for two
    vectors `y₁ = ![1, 1, 0, 0]`, `y₂ = ![1, -1, 0, 0]` INSIDE `ClosedForwardCone4D`! -/
theorem wave_osTubeOp_semigroup_fails :
    (![1, 1, 0, 0] : Spacetime4) ∈ ClosedForwardCone4D ∧
      (![1, -1, 0, 0] : Spacetime4) ∈ ClosedForwardCone4D ∧
      osTubeOp (wave_osHyp 1) 0 ((![1, 1, 0, 0] : Spacetime4) + ![1, -1, 0, 0]) ≠
        (osTubeOp (wave_osHyp 1) 0 ![1, 1, 0, 0]).comp
          (osTubeOp (wave_osHyp 1) 0 ![1, -1, 0, 0]) := by
  have hy₁ : (![1, 1, 0, 0] : Spacetime4) ∈ ClosedForwardCone4D := by
    refine ⟨by norm_num, ?_⟩; unfold minkowskiSq4; norm_num
  have hy₂ : (![1, -1, 0, 0] : Spacetime4) ∈ ClosedForwardCone4D := by
    refine ⟨by norm_num, ?_⟩; unfold minkowskiSq4; norm_num
  refine ⟨hy₁, hy₂, fun heq ↦ ?_⟩
  have h1 := congrArg (fun T : OSHilbertC (osDataOfOffDiag (wave_osHyp 1)) →L[ℂ] _ ↦
    inner ℂ vW (T vW)) heq
  rw [osTubeOp_inner_diag_abs (wave_osHyp 1), osTubeOp_comp_inner_diag_abs (wave_osHyp 1),
    wave_momentumMeasure, integral_smul_two_dirac _ (by positivity),
    integral_smul_two_dirac _ (by positivity)] at h1
  simp only [add_zero, minkowskiInner4_right_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, minkowski_waveMom] at h1
  have hre := congrArg Complex.re h1
  have h12 : ((![1, 1, 0, 0] + ![1, -1, 0, 0] : Spacetime4)) 1 = 0 := by
    simp only [Pi.add_apply]; norm_num
  have ha1 : (![1, 1, 0, 0] : Spacetime4) 1 = 1 := rfl
  have ha2 : (![1, -1, 0, 0] : Spacetime4) 1 = -1 := rfl
  rw [h12, ha1, ha2] at hre
  simp only [mul_zero, neg_zero, abs_zero, Real.exp_zero, mul_one, mul_neg, neg_neg, abs_neg,
    abs_one, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, add_zero] at hre
  have hpos : 0 < ‖vW‖ ^ 2 := norm_sq_vW_pos
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_sq : Real.exp (-1) * Real.exp (-1) < 1 := by
    nlinarith [Real.exp_pos (-1)]
  nlinarith

end Controls

end

end Aperanton.OSPoincareAndTube4D

#print axioms Aperanton.OSPoincareAndTube4D.integral_exp_mul_I_div_one_add_sq
#print axioms Aperanton.OSPoincareAndTube4D.minkowskiInner4_nonneg_of_cone
#print axioms Aperanton.OSPoincareAndTube4D.minkowskiInner4_ge_mul_properTime
#print axioms Aperanton.OSPoincareAndTube4D.osTubeOp_norm_le
#print axioms Aperanton.OSPoincareAndTube4D.osTubeOp_real
#print axioms Aperanton.OSPoincareAndTube4D.osTubeOp_real_eq_upcSub
#print axioms Aperanton.OSPoincareAndTube4D.osTubeOp_vacuum
#print axioms Aperanton.OSPoincareAndTube4D.osTubeOp_inner_adjoint
#print axioms Aperanton.OSPoincareAndTube4D.osTubeOp_adjoint
#print axioms Aperanton.OSPoincareAndTube4D.osTubeOp_rot_cov
#print axioms Aperanton.OSPoincareAndTube4D.osTubeOp_inner_diag_abs
#print axioms Aperanton.OSPoincareAndTube4D.osTubeOp_inner_diag
#print axioms Aperanton.OSPoincareAndTube4D.osTubeOp_timeAxis_eq_osSemigroup
#print axioms Aperanton.OSPoincareAndTube4D.osTubeOp_semigroup
#print axioms Aperanton.OSPoincareAndTube4D.osTubeOp_massGap
#print axioms Aperanton.OSPoincareAndTube4D.osTubeOp_weak_continuous
#print axioms Aperanton.OSPoincareAndTube4D.osTubeOp_holomorphic
#print axioms Aperanton.OSPoincareAndTube4D.osBoost01_zero
#print axioms Aperanton.OSPoincareAndTube4D.osBoost01_add
#print axioms Aperanton.OSPoincareAndTube4D.osBoost01_unitary
#print axioms Aperanton.OSPoincareAndTube4D.osBoost01_continuous
#print axioms Aperanton.OSPoincareAndTube4D.osBoost01_vacuum
#print axioms Aperanton.OSPoincareAndTube4D.osBoost01_tube_timeAxis_conj
#print axioms Aperanton.OSPoincareAndTube4D.osBoost01_stOp_timeAxis_conj
#print axioms Aperanton.OSPoincareAndTube4D.osBoost01_stOp_axis1_conj
#print axioms Aperanton.OSPoincareAndTube4D.osBoost01_stOp_transverse_commute
#print axioms Aperanton.OSPoincareAndTube4D.osBoost01_rot23_commute
#print axioms Aperanton.OSPoincareAndTube4D.osBoost01_stOp_conj
#print axioms Aperanton.OSPoincareAndTube4D.osBoost01_poincare_mul
#print axioms Aperanton.OSPoincareAndTube4D.osBoost01_momentumMeasure
#print axioms Aperanton.OSPoincareAndTube4D.osTubeOp_boost01_cov
#print axioms Aperanton.OSPoincareAndTube4D.coin_osTubeOp_eq_one
#print axioms Aperanton.OSPoincareAndTube4D.coin_osBoost01_eq_one
#print axioms Aperanton.OSPoincareAndTube4D.tele_osTubeOp_perp
#print axioms Aperanton.OSPoincareAndTube4D.tele_osTubeOp_live_and_cone_needed
#print axioms Aperanton.OSPoincareAndTube4D.wave_osTubeOp_semigroup_fails
