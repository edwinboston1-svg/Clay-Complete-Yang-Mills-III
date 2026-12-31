/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CovarianceOfALevelFromTheRelativeMixingOfItsStepOffAnExceptionalSet4D

/-!
# The covariance of a level in second moments, from the relative mixing of its step

Namespace `Aperanton.CovarianceOfALevelInSecondMomentsFromTheRelativeMixingOfItsStep4D`.

## What it binds

`levelMean`, `levelStep`, `towerBlock`, `levelCov` of root 2589 (the mean of a level of a ladder
of block steps, the mean of one block step at the weight of the level above, the blocks of a
function of the finest field, the covariance of a level); the law of one step `stepLaw`, a
probability measure whose integral is `weightCondFluctExpect` (root 2604); the relative mixing
`RelativeW` of a step with `RelativeW.abs_cov_step_le` (root 2624); the covariance of a level
from that mixing off an exceptional set with sup bounds of the two local functions
(`abs_levelCov_le_of_relativeW_off_exception`, root 2629).

## What it holds

1. A RULE OF NUMBERS (`le_mul_sqrt_mul_sqrt_of_forall`). For `k, a, c ≥ 0` and a real `b` with
   `2 τ b ≤ k (a + τ² c)` at every `τ > 0`: `b ≤ k √a √c`.
2. A PROBABILITY MEASURE (`integrable_of_measurable_of_abs_le`, `prob_sq_integral_le`,
   `prob_two_mul_abs_cov_le`, `prob_two_mul_mean_abs_mul_mean_abs_le`, `prob_cov_split`). For
   bounded measurable functions: `(E Z)² ≤ E Z²`; `2 τ |E (X Y) - E X E Y| ≤ E X² + τ² E Y²`
   at every `τ ≥ 0`; `2 τ E |X| E |Y| ≤ E X² + τ² E Y²`; and the covariance of `A`, `B` is the
   covariance of `P`, `Q` plus that of `A - P`, `B` plus that of `P`, `B - Q`.
3. MEANS UNDER A DENSITY (`density_mean_le_sqrt`, `density_mean_abs_le_sqrt`,
   `density_mean_abs_le_sqrt_of_exception`). With `M f = (∫ D f) / (∫ D)` for a density
   `D ≥ 0`: if `2 τ g ≤ k (p + τ² q)` at every point and every `τ > 0`, then
   `M g ≤ k √(M p) √(M q)`; if `2 τ |c| ≤ p + τ² q`, then `|M c| ≤ √(M p) √(M q)`; and if
   moreover `2 τ |c| ≤ k (p + τ² q)` off a measurable set `E`, then
   `|M c| ≤ k √(M p) √(M q) + √(M (1_E p)) √(M q)`.
4. THE MEAN OF ONE BLOCK STEP (`two_mul_abs_weightCondFluctExpect_cov_le`,
   `two_mul_weightCondFluctExpect_abs_mul_abs_le`, `weightCondFluctExpect_cov_split`,
   `sq_weightCondFluctExpect_sq_le`): the statements of 2 for the mean `m_V` of one block step
   at any continuous positive fine weight, and `(m_V X²)² ≤ m_V X⁴`.
5. THE COVARIANCE OF A LEVEL IN SECOND MOMENTS (`abs_levelMean_step_cov_le_second_moments`,
   `abs_levelCov_le_second_moments`). For `j < r`, continuous `H`, `F` of the finest field with
   the blocks `A`, `B` at the level `j + 1`, a continuous `P` that reads the tree gauge on a
   region, a continuous `Q` constant along the links of a set `T`, and a measurable set `E` of
   fields of the level `j` off which the step from the level `j + 1` has the relative mixing
   `RelativeW` with the number `δ`:

       |levelCov H F j| ≤ (exp (2 δ) - 1) ‖P‖ ‖Q‖ + √(E_j (1_E · m (P²))) ‖Q‖
                            + ‖A - P‖ ‖B‖ + ‖P‖ ‖B - Q‖,

   `‖f‖` the root of the mean of `f²` at the level `j + 1`, `E_j` the mean of the level `j`,
   `m` the mean of one step. The first statement is the same for any continuous `A`, `B`.
6. THE TERM OF THE EXCEPTIONAL SET (`levelMean_indicator_mul_step_sq_le`):
   `E_j (1_E · m (P²)) ≤ √(E_j 1_E) √(E_{j+1} P⁴)`.

## From which hypotheses

Statements 1 to 4: what the statements name. Statement 5: the hypotheses of root 2629 on `P`,
`Q`, `E` and the relative mixing, with continuity in the place of the four sup bounds; no sup
bound stands in the statement. Statement 6: a measurable set and a continuous `P`.

## The constants at the values the hypotheses force

With `δ ≤ 1/2`: `exp (2 δ) - 1 ≤ 4 δ`. With statement 6 the term of the exceptional set is at
most `w^(1/4) (E_{j+1} P⁴)^(1/4) ‖Q‖`, `w` the weight of the set under the mean of the level
`j`. For functions bounded by `CA`, `CB`, `CP`, `CQ` the four terms are at most
`(exp (2 δ) - 1) CP CQ`, `√w CP CQ`, `CB ‖A - P‖`, `CP ‖B - Q‖`: the first is the first term of
root 2629, the second has `√w` where root 2629 has `2 w`, the last two have distances in the
second moment where root 2629 has twice the distances in the mean.

## The controls

`E` empty, `P = A`, `Q = B`: the bound is `(exp (2 δ) - 1) ‖A‖ ‖B‖`, and it is zero at
`δ = 0`. `P = 0`, `Q = 0`: the bound is `‖A‖ ‖B‖`, the bound of a covariance by the second
moments. `E` the whole space, `P = A`, `Q = B`: the bound is `exp (2 δ) ‖A‖ ‖B‖`, above
`‖A‖ ‖B‖`. In `le_mul_sqrt_mul_sqrt_of_forall` at `k = 1`, `a = c = 1`: `2 τ b ≤ 1 + τ²` at
every `τ > 0` gives `b ≤ 1`, attained at `τ = 1`.

## The row

Root 2629 holds the covariance of a level with the product `CP CQ` of two sup bounds, the
weight of the exceptional set and distances in the mean times sup bounds; root 2624 holds the
covariance of one step relative to the means of the absolute values of the two functions; root
2612 holds `2 τ |levelCov H F j| ≤ levelCov H H j + τ² levelCov F F j`. This text holds the
covariance of a level with second moments under the mean of the level `j + 1` in the place of
every sup bound.

## The field it works towards

The four-point conjunct of the second premise in the form of the excess of the third cumulant
with the stress field (`StressExcessAtLargeRungs`, root 2489): by root 2597 each of its three
numbers at a rung is a term of a lower level plus the covariances `levelCov` of the levels
between. The smeared fields of a rung are sums over the cells of fields with the scale of the
rung (the sup bounds `|Z| · 2` and `|Z| · 6` of root 2619, `Z` the inverse of the constant of
the carrier times the inverse fourth power of the spacing of the rung); the second moments of
their blocks at a level are means under the weight of that level. Statement 5 bounds the
covariance of a level by those second moments.

## The names it supplies

`le_mul_sqrt_mul_sqrt_of_forall`; `integrable_of_measurable_of_abs_le`; `prob_sq_integral_le`;
`prob_two_mul_abs_cov_le`; `prob_two_mul_mean_abs_mul_mean_abs_le`; `prob_cov_split`;
`density_mean_le_sqrt`; `density_mean_abs_le_sqrt`; `density_mean_abs_le_sqrt_of_exception`;
`two_mul_abs_weightCondFluctExpect_cov_le`; `two_mul_weightCondFluctExpect_abs_mul_abs_le`;
`weightCondFluctExpect_cov_split`; `sq_weightCondFluctExpect_sq_le`;
`abs_levelMean_step_cov_le_second_moments`; `abs_levelCov_le_second_moments`;
`levelMean_indicator_mul_step_sq_le`.

## The domain of the statements

Statements 1 to 3: real numbers, any measurable space. Statement 4: every compact group, every
doubled lattice, every continuous positive fine weight, every sharpness. Statements 5, 6: every
compact group with a continuous class function, every ladder of block steps, every level below
the top.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceOfALevelInSecondMomentsFromTheRelativeMixingOfItsStep4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D

open Aperanton.CovarianceOfALevelOfAPairingIsBilinearAndPositiveAndItsSumOverTheLevels4D
  (levelCov_eq_sub levelMean_add levelMean_const_mul levelMean_nonneg)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
  (stepLaw stepLaw_isProbabilityMeasure integral_stepLaw)
open Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D
  (RelativeW)
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.CovarianceOfALevelFromTheRelativeMixingOfItsStepOffAnExceptionalSet4D
  (weightCondFluctExpect_nonneg_of_nonneg)

/-! ## Section 1. A rule of numbers -/

/-- **(1) `le_mul_sqrt_mul_sqrt_of_forall`.** For `k, a, c ≥ 0` and a real `b` with
    `2 τ b ≤ k (a + τ² c)` at every `τ > 0`: `b ≤ k √a √c`. -/
theorem le_mul_sqrt_mul_sqrt_of_forall {a b c k : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ τ : ℝ, 0 < τ → 2 * τ * b ≤ k * (a + τ ^ 2 * c)) :
    b ≤ k * (Real.sqrt a * Real.sqrt c) := by
  have hX0 : 0 ≤ k * (Real.sqrt a * Real.sqrt c) :=
    mul_nonneg hk (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rcases le_or_gt b 0 with hb | hb
  · exact hb.trans hX0
  have hk0 : 0 < k := by
    rcases hk.eq_or_lt with hk0 | hk0
    · exfalso
      have h1 := h 1 one_pos
      rw [← hk0, zero_mul] at h1
      linarith
    · exact hk0
  have hc0 : 0 < c := by
    rcases hc.eq_or_lt with hc0 | hc0
    · exfalso
      have h2b : (2 * b) ≠ 0 := (mul_pos two_pos hb).ne'
      have hτ : 0 < (k * a + 1) / (2 * b) :=
        div_pos (add_pos_of_nonneg_of_pos (mul_nonneg hk ha) one_pos) (mul_pos two_pos hb)
      have h1 := h _ hτ
      rw [← hc0, mul_zero, add_zero] at h1
      have e : 2 * ((k * a + 1) / (2 * b)) * b = (k * a + 1) / (2 * b) * (2 * b) := by ring
      rw [e, div_mul_cancel₀ _ h2b] at h1
      linarith
    · exact hc0
  have hkc : 0 < k * c := mul_pos hk0 hc0
  obtain ⟨τ, hτd⟩ : ∃ τ : ℝ, τ = b / (k * c) := ⟨_, rfl⟩
  have hτ : 0 < τ := by
    rw [hτd]
    exact div_pos hb hkc
  have hτe : τ * (k * c) = b := by
    rw [hτd]
    exact div_mul_cancel₀ b hkc.ne'
  have h1 := h τ hτ
  have e2 : k * (a + τ ^ 2 * c) = k * a + τ * (τ * (k * c)) := by ring
  rw [e2, hτe] at h1
  have h2 : τ * b ≤ k * a := by linarith
  have h3 : b * b ≤ k * a * (k * c) := by
    have h4 := mul_le_mul_of_nonneg_right h2 hkc.le
    have e : τ * b * (k * c) = b * b := by rw [mul_right_comm, hτe]
    rw [e] at h4
    exact h4
  by_contra hlt
  rw [not_le] at hlt
  have h5 := mul_self_lt_mul_self hX0 hlt
  have sa := Real.mul_self_sqrt ha
  have sc := Real.mul_self_sqrt hc
  have e5 : k * (Real.sqrt a * Real.sqrt c) * (k * (Real.sqrt a * Real.sqrt c)) =
      k * (Real.sqrt a * Real.sqrt a) * (k * (Real.sqrt c * Real.sqrt c)) := by ring
  rw [e5, sa, sc] at h5
  linarith

/-! ## Section 2. A probability measure -/

/-- **(2) `integrable_of_measurable_of_abs_le`.** A measurable function bounded by a constant is
    integrable under a finite measure. -/
theorem integrable_of_measurable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact hb ω)

/-- **(2) `prob_sq_integral_le`.** Under a probability measure the square of the mean of a
    bounded measurable function is at most the mean of its square. -/
theorem prob_sq_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Measurable Z) {C : ℝ}
    (hZb : ∀ ω, |Z ω| ≤ C) : (∫ ω, Z ω ∂μ) ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂μ := by
  have iZ := integrable_of_measurable_of_abs_le μ hZ hZb
  have hZ2b : ∀ ω, |Z ω ^ 2| ≤ C ^ 2 := fun ω ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hZb ω) 2
  have iZ2 : Integrable (fun ω ↦ Z ω ^ 2) μ :=
    integrable_of_measurable_of_abs_le μ (hZ.pow_const 2) hZ2b
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ∫ ω, Z ω ∂μ := ⟨_, rfl⟩
  have i1 : Integrable (fun ω ↦ 2 * z * Z ω) μ := iZ.const_mul (2 * z)
  have i2 : Integrable (fun _ω : Ω ↦ z ^ 2) μ := integrable_const _
  have i3 : Integrable (fun ω ↦ 2 * z * Z ω - z ^ 2) μ := i1.sub i2
  have h0 : 0 ≤ ∫ ω, (Z ω - z) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  have e1 : (fun ω ↦ (Z ω - z) ^ 2) = fun ω ↦ Z ω ^ 2 - (2 * z * Z ω - z ^ 2) := by
    funext ω
    ring
  rw [e1, integral_sub iZ2 i3, integral_sub i1 i2, integral_const_mul, integral_const,
    probReal_univ, one_smul, ← hz] at h0
  rw [← hz]
  nlinarith [h0]

/-- **(2) `prob_two_mul_abs_cov_le`.** Under a probability measure, for bounded measurable `X`,
    `Y` and `τ ≥ 0`: `2 τ |E (X Y) - E X E Y| ≤ E X² + τ² E Y²`. -/
theorem prob_two_mul_abs_cov_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {CX CY : ℝ} (hXb : ∀ ω, |X ω| ≤ CX) (hYb : ∀ ω, |Y ω| ≤ CY) {τ : ℝ} (hτ : 0 ≤ τ) :
    2 * τ * |(∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ| ≤
      (∫ ω, X ω ^ 2 ∂μ) + τ ^ 2 * ∫ ω, Y ω ^ 2 ∂μ := by
  have iX := integrable_of_measurable_of_abs_le μ hX hXb
  have iY := integrable_of_measurable_of_abs_le μ hY hYb
  have hX2b : ∀ ω, |X ω ^ 2| ≤ CX ^ 2 := fun ω ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hXb ω) 2
  have hY2b : ∀ ω, |Y ω ^ 2| ≤ CY ^ 2 := fun ω ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hYb ω) 2
  have hXYb : ∀ ω, |X ω * Y ω| ≤ |CX| * |CY| := fun ω ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hXb ω).trans (le_abs_self _)) ((hYb ω).trans (le_abs_self _))
      (abs_nonneg _) (abs_nonneg _)
  have iX2 : Integrable (fun ω ↦ X ω ^ 2) μ :=
    integrable_of_measurable_of_abs_le μ (hX.pow_const 2) hX2b
  have iY2 : Integrable (fun ω ↦ Y ω ^ 2) μ :=
    integrable_of_measurable_of_abs_le μ (hY.pow_const 2) hY2b
  have iXY : Integrable (fun ω ↦ X ω * Y ω) μ :=
    integrable_of_measurable_of_abs_le μ (hX.mul hY) hXYb
  have key : ∀ t : ℝ, ((∫ ω, X ω ∂μ) + t * ∫ ω, Y ω ∂μ) ^ 2 ≤
      (∫ ω, X ω ^ 2 ∂μ) + 2 * t * (∫ ω, X ω * Y ω ∂μ) + t ^ 2 * ∫ ω, Y ω ^ 2 ∂μ := by
    intro t
    have hZ : Measurable (fun ω ↦ X ω + t * Y ω) := hX.add (hY.const_mul t)
    have hZb : ∀ ω, |X ω + t * Y ω| ≤ |CX| + |t| * |CY| := fun ω ↦ by
      refine (abs_add_le _ _).trans (add_le_add ((hXb ω).trans (le_abs_self _)) ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hYb ω).trans (le_abs_self _)) (abs_nonneg _)
    have h := prob_sq_integral_le μ hZ hZb
    have i1 : Integrable (fun ω ↦ t * Y ω) μ := iY.const_mul t
    have i2 : Integrable (fun ω ↦ 2 * t * (X ω * Y ω)) μ := iXY.const_mul (2 * t)
    have i3 : Integrable (fun ω ↦ t ^ 2 * Y ω ^ 2) μ := iY2.const_mul (t ^ 2)
    have i4 : Integrable (fun ω ↦ X ω ^ 2 + 2 * t * (X ω * Y ω)) μ := iX2.add i2
    have e1 : ∫ ω, (X ω + t * Y ω) ∂μ = (∫ ω, X ω ∂μ) + t * ∫ ω, Y ω ∂μ := by
      rw [integral_add iX i1, integral_const_mul]
    have e2 : ∫ ω, (X ω + t * Y ω) ^ 2 ∂μ =
        (∫ ω, X ω ^ 2 ∂μ) + 2 * t * (∫ ω, X ω * Y ω ∂μ) + t ^ 2 * ∫ ω, Y ω ^ 2 ∂μ := by
      have e : (fun ω ↦ (X ω + t * Y ω) ^ 2) =
          fun ω ↦ X ω ^ 2 + 2 * t * (X ω * Y ω) + t ^ 2 * Y ω ^ 2 := by
        funext ω
        ring
      rw [e, integral_add i4 i3, integral_add iX2 i2, integral_const_mul, integral_const_mul]
    rw [e1, e2] at h
    exact h
  have kp := key τ
  have km := key (-τ)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ∫ ω, X ω ∂μ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ∫ ω, Y ω ∂μ := ⟨_, rfl⟩
  obtain ⟨xx, hxx⟩ : ∃ xx : ℝ, xx = ∫ ω, X ω ^ 2 ∂μ := ⟨_, rfl⟩
  obtain ⟨yy, hyy⟩ : ∃ yy : ℝ, yy = ∫ ω, Y ω ^ 2 ∂μ := ⟨_, rfl⟩
  obtain ⟨xy, hxy⟩ : ∃ xy : ℝ, xy = ∫ ω, X ω * Y ω ∂μ := ⟨_, rfl⟩
  rw [← hx, ← hy, ← hxx, ← hyy, ← hxy] at kp km
  rw [← hx, ← hy, ← hxx, ← hyy, ← hxy]
  have e : 2 * τ * |xy - x * y| = |2 * τ * (xy - x * y)| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hτ)]
  rw [e, abs_le]
  constructor
  · nlinarith [kp, sq_nonneg x, sq_nonneg (τ * y)]
  · nlinarith [km, sq_nonneg x, sq_nonneg (τ * y)]

/-- **(2) `prob_two_mul_mean_abs_mul_mean_abs_le`.** Under a probability measure, for bounded
    measurable `X`, `Y` and every real `τ`: `2 τ E |X| E |Y| ≤ E X² + τ² E Y²`. -/
theorem prob_two_mul_mean_abs_mul_mean_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {CX CY : ℝ} (hXb : ∀ ω, |X ω| ≤ CX) (hYb : ∀ ω, |Y ω| ≤ CY) (τ : ℝ) :
    2 * τ * ((∫ ω, |X ω| ∂μ) * ∫ ω, |Y ω| ∂μ) ≤
      (∫ ω, X ω ^ 2 ∂μ) + τ ^ 2 * ∫ ω, Y ω ^ 2 ∂μ := by
  have hXa : ∀ ω, |(|X ω|)| ≤ CX := fun ω ↦ by
    rw [abs_abs]
    exact hXb ω
  have hYa : ∀ ω, |(|Y ω|)| ≤ CY := fun ω ↦ by
    rw [abs_abs]
    exact hYb ω
  have h1 := prob_sq_integral_le μ hX.abs hXa
  have h2 := prob_sq_integral_le μ hY.abs hYa
  simp only [sq_abs] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg τ)
  nlinarith [h1, h3, sq_nonneg ((∫ ω, |X ω| ∂μ) - τ * ∫ ω, |Y ω| ∂μ)]

/-- **(2) `prob_cov_split`.** THE SPLIT OF A COVARIANCE: under a finite measure, for bounded
    measurable `A`, `B`, `P`, `Q`, the covariance of `A`, `B` is the covariance of `P`, `Q`
    plus that of `A - P`, `B` plus that of `P`, `B - Q`. -/
theorem prob_cov_split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {A B P Q : Ω → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hP : Measurable P) (hQ : Measurable Q) {CA CB CP CQ : ℝ} (hAb : ∀ ω, |A ω| ≤ CA)
    (hBb : ∀ ω, |B ω| ≤ CB) (hPb : ∀ ω, |P ω| ≤ CP) (hQb : ∀ ω, |Q ω| ≤ CQ) :
    (∫ ω, A ω * B ω ∂μ) - (∫ ω, A ω ∂μ) * ∫ ω, B ω ∂μ =
      ((∫ ω, P ω * Q ω ∂μ) - (∫ ω, P ω ∂μ) * ∫ ω, Q ω ∂μ) +
          ((∫ ω, (A ω - P ω) * B ω ∂μ) - (∫ ω, (A ω - P ω) ∂μ) * ∫ ω, B ω ∂μ) +
        ((∫ ω, P ω * (B ω - Q ω) ∂μ) - (∫ ω, P ω ∂μ) * ∫ ω, (B ω - Q ω) ∂μ) := by
  have hmul : ∀ {f g : Ω → ℝ} {Cf Cg : ℝ}, Measurable f → Measurable g →
      (∀ ω, |f ω| ≤ Cf) → (∀ ω, |g ω| ≤ Cg) → Integrable (fun ω ↦ f ω * g ω) μ :=
    fun {f g Cf Cg} hf hg hfb hgb ↦ by
      have hb : ∀ ω, |f ω * g ω| ≤ |Cf| * |Cg| := fun ω ↦ by
        rw [abs_mul]
        exact mul_le_mul ((hfb ω).trans (le_abs_self _)) ((hgb ω).trans (le_abs_self _))
          (abs_nonneg _) (abs_nonneg _)
      exact integrable_of_measurable_of_abs_le μ (hf.mul hg) hb
  have iA := integrable_of_measurable_of_abs_le μ hA hAb
  have iB := integrable_of_measurable_of_abs_le μ hB hBb
  have iP := integrable_of_measurable_of_abs_le μ hP hPb
  have iQ := integrable_of_measurable_of_abs_le μ hQ hQb
  have hDb : ∀ ω, |A ω - P ω| ≤ |CA| + |CP| := fun ω ↦
    (abs_sub _ _).trans
      (add_le_add ((hAb ω).trans (le_abs_self _)) ((hPb ω).trans (le_abs_self _)))
  have hEb : ∀ ω, |B ω - Q ω| ≤ |CB| + |CQ| := fun ω ↦
    (abs_sub _ _).trans
      (add_le_add ((hBb ω).trans (le_abs_self _)) ((hQb ω).trans (le_abs_self _)))
  have hDm : Measurable fun ω ↦ A ω - P ω := hA.sub hP
  have hEm : Measurable fun ω ↦ B ω - Q ω := hB.sub hQ
  have iAB : Integrable (fun ω ↦ A ω * B ω) μ := hmul hA hB hAb hBb
  have iPQ : Integrable (fun ω ↦ P ω * Q ω) μ := hmul hP hQ hPb hQb
  have iDB : Integrable (fun ω ↦ (A ω - P ω) * B ω) μ := hmul hDm hB hDb hBb
  have iPE : Integrable (fun ω ↦ P ω * (B ω - Q ω)) μ := hmul hP hEm hPb hEb
  have e1 : (∫ ω, A ω * B ω ∂μ) - ∫ ω, P ω * Q ω ∂μ =
      (∫ ω, (A ω - P ω) * B ω ∂μ) + ∫ ω, P ω * (B ω - Q ω) ∂μ := by
    rw [← integral_sub iAB iPQ, ← integral_add iDB iPE]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    change A ω * B ω - P ω * Q ω = (A ω - P ω) * B ω + P ω * (B ω - Q ω)
    ring
  have e2 : (∫ ω, A ω ∂μ) - ∫ ω, P ω ∂μ = ∫ ω, (A ω - P ω) ∂μ := (integral_sub iA iP).symm
  have e3 : (∫ ω, B ω ∂μ) - ∫ ω, Q ω ∂μ = ∫ ω, (B ω - Q ω) ∂μ := (integral_sub iB iQ).symm
  rw [← e2, ← e3]
  linear_combination e1

/-! ## Section 3. Means under a density -/

/-- **(3) `density_mean_le_sqrt`.** For a density `D ≥ 0` and functions `g`, `p ≥ 0`, `q ≥ 0`
    with `2 τ g ≤ k (p + τ² q)` at every point and every `τ > 0`: the mean of `g` under `D` is
    at most `k` times the product of the roots of the means of `p` and of `q`. -/
theorem density_mean_le_sqrt {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {D g p q : α → ℝ} (hD0 : ∀ x, 0 ≤ D x)
    (hDg : Integrable (fun x ↦ D x * g x) ν) (hDp : Integrable (fun x ↦ D x * p x) ν)
    (hDq : Integrable (fun x ↦ D x * q x) ν) (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ x, ∀ τ : ℝ, 0 < τ → 2 * τ * g x ≤ k * (p x + τ ^ 2 * q x)) :
    (∫ x, D x * g x ∂ν) / (∫ x, D x ∂ν) ≤
      k * (Real.sqrt ((∫ x, D x * p x ∂ν) / ∫ x, D x ∂ν) *
        Real.sqrt ((∫ x, D x * q x ∂ν) / ∫ x, D x ∂ν)) := by
  have hZ0 : 0 ≤ ∫ x, D x ∂ν := integral_nonneg hD0
  have hP0 : 0 ≤ (∫ x, D x * p x ∂ν) / ∫ x, D x ∂ν :=
    div_nonneg (integral_nonneg fun x ↦ mul_nonneg (hD0 x) (hp0 x)) hZ0
  have hQ0 : 0 ≤ (∫ x, D x * q x ∂ν) / ∫ x, D x ∂ν :=
    div_nonneg (integral_nonneg fun x ↦ mul_nonneg (hD0 x) (hq0 x)) hZ0
  refine le_mul_sqrt_mul_sqrt_of_forall hk hP0 hQ0 fun τ hτ ↦ ?_
  have hpt : ∀ x, 2 * τ * (D x * g x) ≤ k * (D x * p x) + k * τ ^ 2 * (D x * q x) :=
    fun x ↦ by
      have h1 := mul_le_mul_of_nonneg_left (h x τ hτ) (hD0 x)
      have e1 : 2 * τ * (D x * g x) = D x * (2 * τ * g x) := by ring
      have e2 : k * (D x * p x) + k * τ ^ 2 * (D x * q x) =
          D x * (k * (p x + τ ^ 2 * q x)) := by ring
      rw [e1, e2]
      exact h1
  have i1 : Integrable (fun x ↦ 2 * τ * (D x * g x)) ν := hDg.const_mul (2 * τ)
  have i2 : Integrable (fun x ↦ k * (D x * p x)) ν := hDp.const_mul k
  have i3 : Integrable (fun x ↦ k * τ ^ 2 * (D x * q x)) ν := hDq.const_mul (k * τ ^ 2)
  have i4 : Integrable (fun x ↦ k * (D x * p x) + k * τ ^ 2 * (D x * q x)) ν := i2.add i3
  have hint : ∫ x, 2 * τ * (D x * g x) ∂ν ≤
      ∫ x, (k * (D x * p x) + k * τ ^ 2 * (D x * q x)) ∂ν := integral_mono i1 i4 hpt
  rw [integral_const_mul, integral_add i2 i3, integral_const_mul, integral_const_mul] at hint
  have h2 := div_le_div_of_nonneg_right hint hZ0
  have e1 : 2 * τ * ((∫ x, D x * g x ∂ν) / ∫ x, D x ∂ν) =
      2 * τ * (∫ x, D x * g x ∂ν) / ∫ x, D x ∂ν := by ring
  have e2 : k * ((∫ x, D x * p x ∂ν) / (∫ x, D x ∂ν) +
        τ ^ 2 * ((∫ x, D x * q x ∂ν) / ∫ x, D x ∂ν)) =
      (k * (∫ x, D x * p x ∂ν) + k * τ ^ 2 * ∫ x, D x * q x ∂ν) / ∫ x, D x ∂ν := by ring
  rw [e1, e2]
  exact h2

/-- **(3) `density_mean_abs_le_sqrt`.** For a density `D ≥ 0` and functions `c`, `p ≥ 0`,
    `q ≥ 0` with `2 τ |c| ≤ p + τ² q` at every point and every `τ > 0`: the mean of `c` under
    `D` is at most the product of the roots of the means of `p` and of `q` in size. -/
theorem density_mean_abs_le_sqrt {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {D c p q : α → ℝ} (hD0 : ∀ x, 0 ≤ D x)
    (hDc : Integrable (fun x ↦ D x * c x) ν) (hDp : Integrable (fun x ↦ D x * p x) ν)
    (hDq : Integrable (fun x ↦ D x * q x) ν) (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hall : ∀ x, ∀ τ : ℝ, 0 < τ → 2 * τ * |c x| ≤ p x + τ ^ 2 * q x) :
    |(∫ x, D x * c x ∂ν) / ∫ x, D x ∂ν| ≤
      Real.sqrt ((∫ x, D x * p x ∂ν) / ∫ x, D x ∂ν) *
        Real.sqrt ((∫ x, D x * q x ∂ν) / ∫ x, D x ∂ν) := by
  have hZ0 : 0 ≤ ∫ x, D x ∂ν := integral_nonneg hD0
  have eabs : (fun x ↦ |D x * c x|) = fun x ↦ D x * |c x| := by
    funext x
    rw [abs_mul, abs_of_nonneg (hD0 x)]
  have hDa : Integrable (fun x ↦ D x * |c x|) ν := by
    rw [← eabs]
    exact hDc.abs
  have h1 : |∫ x, D x * c x ∂ν| ≤ ∫ x, D x * |c x| ∂ν := by
    have h : |∫ x, D x * c x ∂ν| ≤ ∫ x, |D x * c x| ∂ν := abs_integral_le_integral_abs
    rw [eabs] at h
    exact h
  have h2 : (∫ x, D x * |c x| ∂ν) / (∫ x, D x ∂ν) ≤
      Real.sqrt ((∫ x, D x * p x ∂ν) / ∫ x, D x ∂ν) *
        Real.sqrt ((∫ x, D x * q x ∂ν) / ∫ x, D x ∂ν) := by
    have h := density_mean_le_sqrt ν hD0 hDa hDp hDq hp0 hq0 zero_le_one (fun x τ hτ ↦ by
      rw [one_mul]
      exact hall x τ hτ)
    rw [one_mul] at h
    exact h
  rw [abs_div, abs_of_nonneg hZ0]
  exact (div_le_div_of_nonneg_right h1 hZ0).trans h2

/-- **(3) `density_mean_abs_le_sqrt_of_exception`.** THE MEAN WITH AN EXCEPTION, IN SECOND
    MOMENTS: for a density `D ≥ 0`, a measurable set `E` and functions `c`, `p ≥ 0`, `q ≥ 0`
    with `2 τ |c| ≤ k (p + τ² q)` off `E` and `2 τ |c| ≤ p + τ² q` everywhere, at every
    `τ > 0`: the mean of `c` under `D` is at most `k √(M p) √(M q) + √(M (1_E p)) √(M q)` in
    size, `M` the mean under `D`. -/
theorem density_mean_abs_le_sqrt_of_exception {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {D c p q : α → ℝ} (hD0 : ∀ x, 0 ≤ D x)
    (hDc : Integrable (fun x ↦ D x * c x) ν) (hDp : Integrable (fun x ↦ D x * p x) ν)
    (hDq : Integrable (fun x ↦ D x * q x) ν) (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    {E : Set α} (hE : MeasurableSet E) {k : ℝ} (hk : 0 ≤ k)
    (hoff : ∀ x, x ∉ E → ∀ τ : ℝ, 0 < τ → 2 * τ * |c x| ≤ k * (p x + τ ^ 2 * q x))
    (hall : ∀ x, ∀ τ : ℝ, 0 < τ → 2 * τ * |c x| ≤ p x + τ ^ 2 * q x) :
    |(∫ x, D x * c x ∂ν) / ∫ x, D x ∂ν| ≤
      k * (Real.sqrt ((∫ x, D x * p x ∂ν) / ∫ x, D x ∂ν) *
          Real.sqrt ((∫ x, D x * q x ∂ν) / ∫ x, D x ∂ν)) +
        Real.sqrt ((∫ x, D x * (E.indicator (fun _ ↦ (1 : ℝ)) x * p x) ∂ν) / ∫ x, D x ∂ν) *
          Real.sqrt ((∫ x, D x * q x ∂ν) / ∫ x, D x ∂ν) := by
  have hZ0 : 0 ≤ ∫ x, D x ∂ν := integral_nonneg hD0
  obtain ⟨g₁, hg₁⟩ : ∃ g : α → ℝ,
      g = fun x ↦ E.indicator (fun _ ↦ (1 : ℝ)) x * |c x| := ⟨_, rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g : α → ℝ,
      g = fun x ↦ |c x| - E.indicator (fun _ ↦ (1 : ℝ)) x * |c x| := ⟨_, rfl⟩
  have eabs : (fun x ↦ |D x * c x|) = fun x ↦ D x * |c x| := by
    funext x
    rw [abs_mul, abs_of_nonneg (hD0 x)]
  have hDa : Integrable (fun x ↦ D x * |c x|) ν := by
    rw [← eabs]
    exact hDc.abs
  have hD1 : Integrable (fun x ↦ D x * g₁ x) ν := by
    have e : (fun x ↦ D x * g₁ x) = E.indicator (fun x ↦ D x * |c x|) := by
      funext x
      by_cases hx : x ∈ E
      · simp only [hg₁, Set.indicator_of_mem hx, one_mul]
      · simp only [hg₁, Set.indicator_of_notMem hx, zero_mul, mul_zero]
    rw [e]
    exact hDa.indicator hE
  have hD0' : Integrable (fun x ↦ D x * g₀ x) ν := by
    have e : (fun x ↦ D x * g₀ x) = fun x ↦ D x * |c x| - D x * g₁ x := by
      funext x
      simp only [hg₀, hg₁]
      ring
    rw [e]
    exact hDa.sub hD1
  have hDu : Integrable (fun x ↦ D x * (E.indicator (fun _ ↦ (1 : ℝ)) x * p x)) ν := by
    have e : (fun x ↦ D x * (E.indicator (fun _ ↦ (1 : ℝ)) x * p x)) =
        E.indicator (fun x ↦ D x * p x) := by
      funext x
      by_cases hx : x ∈ E
      · simp only [Set.indicator_of_mem hx, one_mul]
      · simp only [Set.indicator_of_notMem hx, zero_mul, mul_zero]
    rw [e]
    exact hDp.indicator hE
  have h1 : |∫ x, D x * c x ∂ν| ≤ (∫ x, D x * g₀ x ∂ν) + ∫ x, D x * g₁ x ∂ν := by
    have h : |∫ x, D x * c x ∂ν| ≤ ∫ x, |D x * c x| ∂ν := abs_integral_le_integral_abs
    rw [eabs] at h
    have e : (fun x ↦ D x * |c x|) = fun x ↦ D x * g₀ x + D x * g₁ x := by
      funext x
      simp only [hg₀, hg₁]
      ring
    rw [e, integral_add hD0' hD1] at h
    exact h
  have b0 : (∫ x, D x * g₀ x ∂ν) / (∫ x, D x ∂ν) ≤
      k * (Real.sqrt ((∫ x, D x * p x ∂ν) / ∫ x, D x ∂ν) *
        Real.sqrt ((∫ x, D x * q x ∂ν) / ∫ x, D x ∂ν)) :=
    density_mean_le_sqrt ν hD0 hD0' hDp hDq hp0 hq0 hk (fun x τ hτ ↦ by
      by_cases hx : x ∈ E
      · simp only [hg₀, Set.indicator_of_mem hx, one_mul, sub_self, mul_zero]
        exact mul_nonneg hk (add_nonneg (hp0 x) (mul_nonneg (sq_nonneg τ) (hq0 x)))
      · simp only [hg₀, Set.indicator_of_notMem hx, zero_mul, sub_zero]
        exact hoff x hx τ hτ)
  have hup0 : ∀ x, 0 ≤ E.indicator (fun _ ↦ (1 : ℝ)) x * p x := fun x ↦ by
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_mem hx, one_mul]
      exact hp0 x
    · simp only [Set.indicator_of_notMem hx, zero_mul]
      exact le_rfl
  have b1 : (∫ x, D x * g₁ x ∂ν) / (∫ x, D x ∂ν) ≤
      Real.sqrt ((∫ x, D x * (E.indicator (fun _ ↦ (1 : ℝ)) x * p x) ∂ν) / ∫ x, D x ∂ν) *
        Real.sqrt ((∫ x, D x * q x ∂ν) / ∫ x, D x ∂ν) := by
    have h := density_mean_le_sqrt ν hD0 hD1 hDu hDq hup0 hq0 zero_le_one (fun x τ hτ ↦ by
      by_cases hx : x ∈ E
      · simp only [hg₁, Set.indicator_of_mem hx, one_mul]
        exact hall x τ hτ
      · simp only [hg₁, Set.indicator_of_notMem hx, zero_mul, mul_zero, zero_add, one_mul]
        exact mul_nonneg (sq_nonneg τ) (hq0 x))
    rw [one_mul] at h
    exact h
  rw [abs_div, abs_of_nonneg hZ0]
  have h2 := div_le_div_of_nonneg_right h1 hZ0
  rw [add_div] at h2
  linarith

/-! ## Section 4. The mean of one block step -/

/-- **(4) `two_mul_abs_weightCondFluctExpect_cov_le`.** For the mean `m_V` of one block step at
    a continuous positive fine weight, bounded measurable `X`, `Y` and `τ ≥ 0`:
    `2 τ |m_V (X Y) - m_V X m_V Y| ≤ m_V X² + τ² m_V Y²`. -/
theorem two_mul_abs_weightCondFluctExpect_cov_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {X Y : (Link4D Nf → G) → ℝ} (hX : Measurable X) (hY : Measurable Y) {CX CY : ℝ}
    (hXb : ∀ U, |X U| ≤ CX) (hYb : ∀ U, |Y U| ≤ CY) {τ : ℝ} (hτ : 0 ≤ τ)
    (V : Link4D Nc → G) :
    2 * τ * |weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ X U * Y U) V -
          weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W X V *
            weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W Y V| ≤
      weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ X U ^ 2) V +
        τ ^ 2 * weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ Y U ^ 2) V := by
  have := stepLaw_isProbabilityMeasure G (Nf := Nf) (Nc := Nc) hs a hW hWpos V
  have key := prob_two_mul_abs_cov_le (stepLaw G (Nf := Nf) (Nc := Nc) s a W V) hX hY hXb hYb
    hτ
  rw [integral_stepLaw G hs a hW hWpos V (fun U ↦ X U * Y U),
    integral_stepLaw G hs a hW hWpos V X, integral_stepLaw G hs a hW hWpos V Y,
    integral_stepLaw G hs a hW hWpos V (fun U ↦ X U ^ 2),
    integral_stepLaw G hs a hW hWpos V (fun U ↦ Y U ^ 2)] at key
  exact key

/-- **(4) `two_mul_weightCondFluctExpect_abs_mul_abs_le`.** For the mean `m_V` of one block step
    at a continuous positive fine weight, bounded measurable `X`, `Y` and every real `τ`:
    `2 τ m_V |X| m_V |Y| ≤ m_V X² + τ² m_V Y²`. -/
theorem two_mul_weightCondFluctExpect_abs_mul_abs_le (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {X Y : (Link4D Nf → G) → ℝ} (hX : Measurable X) (hY : Measurable Y) {CX CY : ℝ}
    (hXb : ∀ U, |X U| ≤ CX) (hYb : ∀ U, |Y U| ≤ CY) (τ : ℝ) (V : Link4D Nc → G) :
    2 * τ * (weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ |X U|) V *
          weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ |Y U|) V) ≤
      weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ X U ^ 2) V +
        τ ^ 2 * weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ Y U ^ 2) V := by
  have := stepLaw_isProbabilityMeasure G (Nf := Nf) (Nc := Nc) hs a hW hWpos V
  have key := prob_two_mul_mean_abs_mul_mean_abs_le (stepLaw G (Nf := Nf) (Nc := Nc) s a W V)
    hX hY hXb hYb τ
  rw [integral_stepLaw G hs a hW hWpos V (fun U ↦ |X U|),
    integral_stepLaw G hs a hW hWpos V (fun U ↦ |Y U|),
    integral_stepLaw G hs a hW hWpos V (fun U ↦ X U ^ 2),
    integral_stepLaw G hs a hW hWpos V (fun U ↦ Y U ^ 2)] at key
  exact key

/-- **(4) `weightCondFluctExpect_cov_split`.** The split of the covariance of one block step:
    the covariance of `A`, `B` is the covariance of `P`, `Q` plus that of `A - P`, `B` plus
    that of `P`, `B - Q`. -/
theorem weightCondFluctExpect_cov_split (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {A B P Q : (Link4D Nf → G) → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hP : Measurable P) (hQ : Measurable Q) {CA CB CP CQ : ℝ}
    (hAb : ∀ U, |A U| ≤ CA) (hBb : ∀ U, |B U| ≤ CB) (hPb : ∀ U, |P U| ≤ CP)
    (hQb : ∀ U, |Q U| ≤ CQ) (V : Link4D Nc → G) :
    weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ A U * B U) V -
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W A V *
          weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W B V =
      (weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ P U * Q U) V -
            weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V *
              weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W Q V) +
          (weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ (A U - P U) * B U) V -
            weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ A U - P U) V *
              weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W B V) +
        (weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ P U * (B U - Q U)) V -
          weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V *
            weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ B U - Q U) V) := by
  have := stepLaw_isProbabilityMeasure G (Nf := Nf) (Nc := Nc) hs a hW hWpos V
  have key := prob_cov_split (stepLaw G (Nf := Nf) (Nc := Nc) s a W V) hA hB hP hQ hAb hBb
    hPb hQb
  rw [integral_stepLaw G hs a hW hWpos V (fun U ↦ A U * B U),
    integral_stepLaw G hs a hW hWpos V A, integral_stepLaw G hs a hW hWpos V B,
    integral_stepLaw G hs a hW hWpos V (fun U ↦ P U * Q U),
    integral_stepLaw G hs a hW hWpos V P, integral_stepLaw G hs a hW hWpos V Q,
    integral_stepLaw G hs a hW hWpos V (fun U ↦ (A U - P U) * B U),
    integral_stepLaw G hs a hW hWpos V (fun U ↦ A U - P U),
    integral_stepLaw G hs a hW hWpos V (fun U ↦ P U * (B U - Q U)),
    integral_stepLaw G hs a hW hWpos V (fun U ↦ B U - Q U)] at key
  exact key

/-- **(4) `sq_weightCondFluctExpect_sq_le`.** For the mean `m_V` of one block step at a
    continuous positive fine weight and a bounded measurable `X`: `(m_V X²)² ≤ m_V X⁴`. -/
theorem sq_weightCondFluctExpect_sq_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {X : (Link4D Nf → G) → ℝ} (hX : Measurable X) {CX : ℝ} (hXb : ∀ U, |X U| ≤ CX)
    (V : Link4D Nc → G) :
    weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ X U ^ 2) V ^ 2 ≤
      weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ X U ^ 4) V := by
  have := stepLaw_isProbabilityMeasure G (Nf := Nf) (Nc := Nc) hs a hW hWpos V
  have hX2b : ∀ U, |X U ^ 2| ≤ CX ^ 2 := fun U ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hXb U) 2
  have key := prob_sq_integral_le (stepLaw G (Nf := Nf) (Nc := Nc) s a W V) (hX.pow_const 2)
    hX2b
  have e : (fun U : Link4D Nf → G ↦ (X U ^ 2) ^ 2) = fun U ↦ X U ^ 4 := by
    funext U
    ring
  rw [e, integral_stepLaw G hs a hW hWpos V (fun U ↦ X U ^ 2),
    integral_stepLaw G hs a hW hWpos V (fun U ↦ X U ^ 4)] at key
  exact key

/-! ## Section 5. The covariance of a level in second moments -/

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **(5) `abs_levelMean_step_cov_le_second_moments`.** THE COVARIANCE OF ONE STEP UNDER THE
    MEAN OF THE LEVEL, IN SECOND MOMENTS: for `j < r`, continuous `A`, `B` of the field of the
    level `j + 1`, a continuous `P` that reads the tree gauge on a region, a continuous `Q`
    constant along the links of a set `T`, and a measurable set `E` of fields of the level `j`
    off which the step has the relative mixing `RelativeW` with the number `δ`: the difference
    of the mean of `A B` at the level `j + 1` and the mean at the level `j` of the product of
    the two one-step means is at most
    `(exp (2 δ) - 1) ‖P‖ ‖Q‖ + √(E_j (1_E · m (P²))) ‖Q‖ + ‖A - P‖ ‖B‖ + ‖P‖ ‖B - Q‖`. -/
theorem abs_levelMean_step_cov_le_second_moments
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {A B P Q : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hP : Continuous P) (hQ : Continuous Q)
    (Λ_F : Finset (Site4D (scaleBox4D j Nc)))
    (T : Link4D (scaleBox4D (j + 1) Nc) → Prop) [DecidablePred T]
    {δ : ℝ} (hδ : 0 ≤ δ)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E)
    (hrel : ∀ Xf : Link4D (scaleBox4D j Nc) → G, Xf ∉ E →
      RelativeW G hNf s (aSeq j) (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) Λ_F T δ Xf)
    (hP_reads : ReadsTreeGaugeOn hNf Λ_F P)
    (hQ_off : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (u : Subtype T → G),
      Q (patchLinks T u U) = Q U) :
    |levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ A U * B U) -
        levelMean s aSeq β₀ Nc r j (fun Xf ↦ levelStep s aSeq β₀ Nc r j A Xf *
          levelStep s aSeq β₀ Nc r j B Xf)| ≤
      (Real.exp (2 * δ) - 1) *
            (Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ P U ^ 2)) *
              Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ Q U ^ 2))) +
          Real.sqrt (levelMean s aSeq β₀ Nc r j
              (fun Xf ↦ E.indicator (fun _ ↦ (1 : ℝ)) Xf *
                levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf)) *
            Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ Q U ^ 2)) +
        Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ (A U - P U) ^ 2)) *
          Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ B U ^ 2)) +
      Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ P U ^ 2)) *
        Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ (B U - Q U) ^ 2)) := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  obtain ⟨hWc, hWpos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r j
  -- the bounds of the four continuous functions
  obtain ⟨CA, hCA⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨CB, hCB⟩ := isCompact_univ.exists_bound_of_continuousOn hB.continuousOn
  obtain ⟨CP, hCP⟩ := isCompact_univ.exists_bound_of_continuousOn hP.continuousOn
  obtain ⟨CQ, hCQ⟩ := isCompact_univ.exists_bound_of_continuousOn hQ.continuousOn
  have hAb : ∀ U, |A U| ≤ CA := fun U ↦ by
    simpa only [Real.norm_eq_abs] using hCA U (Set.mem_univ U)
  have hBb : ∀ U, |B U| ≤ CB := fun U ↦ by
    simpa only [Real.norm_eq_abs] using hCB U (Set.mem_univ U)
  have hPb : ∀ U, |P U| ≤ CP := fun U ↦ by
    simpa only [Real.norm_eq_abs] using hCP U (Set.mem_univ U)
  have hQb : ∀ U, |Q U| ≤ CQ := fun U ↦ by
    simpa only [Real.norm_eq_abs] using hCQ U (Set.mem_univ U)
  have hDAb : ∀ U, |A U - P U| ≤ |CA| + |CP| := fun U ↦
    (abs_sub _ _).trans
      (add_le_add ((hAb U).trans (le_abs_self _)) ((hPb U).trans (le_abs_self _)))
  have hDBb : ∀ U, |B U - Q U| ≤ |CB| + |CQ| := fun U ↦
    (abs_sub _ _).trans
      (add_le_add ((hBb U).trans (le_abs_self _)) ((hQb U).trans (le_abs_self _)))
  have hDAc : Continuous (fun U ↦ A U - P U) := hA.sub hP
  have hDBc : Continuous (fun U ↦ B U - Q U) := hB.sub hQ
  have hk : 0 ≤ Real.exp (2 * δ) - 1 := by
    have ht : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by linarith)
    linarith
  -- the mean of one step in the letters of the level
  have hcs : ∀ {X Y : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} {CX CY : ℝ},
      Measurable X → Measurable Y → (∀ U, |X U| ≤ CX) → (∀ U, |Y U| ≤ CY) →
      ∀ (Xf : Link4D (scaleBox4D j Nc) → G) (τ : ℝ), 0 < τ →
        2 * τ * |levelStep s aSeq β₀ Nc r j (fun U ↦ X U * Y U) Xf -
            levelStep s aSeq β₀ Nc r j X Xf * levelStep s aSeq β₀ Nc r j Y Xf| ≤
          levelStep s aSeq β₀ Nc r j (fun U ↦ X U ^ 2) Xf +
            τ ^ 2 * levelStep s aSeq β₀ Nc r j (fun U ↦ Y U ^ 2) Xf :=
    fun hX hY hXb hYb Xf τ hτ ↦
      two_mul_abs_weightCondFluctExpect_cov_le G hs (aSeq j) hW1c hW1pos hX hY hXb hYb hτ.le Xf
  have hLnn : ∀ {R : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}, (∀ U, 0 ≤ R U) →
      ∀ Xf : Link4D (scaleBox4D j Nc) → G, 0 ≤ levelStep s aSeq β₀ Nc r j R Xf :=
    fun hR Xf ↦ weightCondFluctExpect_nonneg_of_nonneg G hs (aSeq j) hW1c hW1pos hR Xf
  -- the functions of the field of the level `j`
  obtain ⟨g₁, hg₁⟩ : ∃ g : (Link4D (scaleBox4D j Nc) → G) → ℝ,
      g = fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ A U * B U) Xf := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g : (Link4D (scaleBox4D j Nc) → G) → ℝ,
      g = fun Xf ↦ levelStep s aSeq β₀ Nc r j A Xf * levelStep s aSeq β₀ Nc r j B Xf :=
    ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ g : (Link4D (scaleBox4D j Nc) → G) → ℝ,
      g = fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ P U * Q U) Xf -
        levelStep s aSeq β₀ Nc r j P Xf * levelStep s aSeq β₀ Nc r j Q Xf := ⟨_, rfl⟩
  obtain ⟨d₁, hd₁⟩ : ∃ g : (Link4D (scaleBox4D j Nc) → G) → ℝ,
      g = fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ (A U - P U) * B U) Xf -
        levelStep s aSeq β₀ Nc r j (fun U ↦ A U - P U) Xf *
          levelStep s aSeq β₀ Nc r j B Xf := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ g : (Link4D (scaleBox4D j Nc) → G) → ℝ,
      g = fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ P U * (B U - Q U)) Xf -
        levelStep s aSeq β₀ Nc r j P Xf *
          levelStep s aSeq β₀ Nc r j (fun U ↦ B U - Q U) Xf := ⟨_, rfl⟩
  have hg₁X : ∀ Xf, g₁ Xf = levelStep s aSeq β₀ Nc r j (fun U ↦ A U * B U) Xf := fun Xf ↦ by
    rw [hg₁]
  have hg₂X : ∀ Xf, g₂ Xf =
      levelStep s aSeq β₀ Nc r j A Xf * levelStep s aSeq β₀ Nc r j B Xf := fun Xf ↦ by
    rw [hg₂]
  have hc₁X : ∀ Xf, c₁ Xf = levelStep s aSeq β₀ Nc r j (fun U ↦ P U * Q U) Xf -
      levelStep s aSeq β₀ Nc r j P Xf * levelStep s aSeq β₀ Nc r j Q Xf := fun Xf ↦ by
    rw [hc₁]
  have hd₁X : ∀ Xf, d₁ Xf = levelStep s aSeq β₀ Nc r j (fun U ↦ (A U - P U) * B U) Xf -
      levelStep s aSeq β₀ Nc r j (fun U ↦ A U - P U) Xf *
        levelStep s aSeq β₀ Nc r j B Xf := fun Xf ↦ by
    rw [hd₁]
  have hd₂X : ∀ Xf, d₂ Xf = levelStep s aSeq β₀ Nc r j (fun U ↦ P U * (B U - Q U)) Xf -
      levelStep s aSeq β₀ Nc r j P Xf *
        levelStep s aSeq β₀ Nc r j (fun U ↦ B U - Q U) Xf := fun Xf ↦ by
    rw [hd₂]
  have hg₁c : Continuous g₁ := by
    rw [hg₁]
    exact continuous_levelStep hs hs_conj aSeq β₀ Nc r j (hA.mul hB)
  have hg₂c : Continuous g₂ := by
    rw [hg₂]
    exact (continuous_levelStep hs hs_conj aSeq β₀ Nc r j hA).mul
      (continuous_levelStep hs hs_conj aSeq β₀ Nc r j hB)
  have hc₁c : Continuous c₁ := by
    rw [hc₁]
    exact (continuous_levelStep hs hs_conj aSeq β₀ Nc r j (hP.mul hQ)).sub
      ((continuous_levelStep hs hs_conj aSeq β₀ Nc r j hP).mul
        (continuous_levelStep hs hs_conj aSeq β₀ Nc r j hQ))
  have hd₁c : Continuous d₁ := by
    rw [hd₁]
    exact (continuous_levelStep hs hs_conj aSeq β₀ Nc r j (hDAc.mul hB)).sub
      ((continuous_levelStep hs hs_conj aSeq β₀ Nc r j hDAc).mul
        (continuous_levelStep hs hs_conj aSeq β₀ Nc r j hB))
  have hd₂c : Continuous d₂ := by
    rw [hd₂]
    exact (continuous_levelStep hs hs_conj aSeq β₀ Nc r j (hP.mul hDBc)).sub
      ((continuous_levelStep hs hs_conj aSeq β₀ Nc r j hP).mul
        (continuous_levelStep hs hs_conj aSeq β₀ Nc r j hDBc))
  -- the split of the covariance of the step
  have hid : ∀ Xf, g₁ Xf - g₂ Xf = c₁ Xf + d₁ Xf + d₂ Xf := fun Xf ↦ by
    rw [hg₁X Xf, hg₂X Xf, hc₁X Xf, hd₁X Xf, hd₂X Xf]
    exact weightCondFluctExpect_cov_split G hs (aSeq j) hW1c hW1pos hA.measurable
      hB.measurable hP.measurable hQ.measurable hAb hBb hPb hQb Xf
  have hsum : levelMean s aSeq β₀ Nc r j (fun Xf ↦ c₁ Xf + d₁ Xf + d₂ Xf) =
      levelMean s aSeq β₀ Nc r j c₁ + levelMean s aSeq β₀ Nc r j d₁ +
        levelMean s aSeq β₀ Nc r j d₂ := by
    have h1 := levelMean_add hs hs_conj aSeq β₀ Nc r j (g₁ := fun Xf ↦ c₁ Xf + d₁ Xf)
      (g₂ := d₂) (hc₁c.add hd₁c) hd₂c
    have h2 := levelMean_add hs hs_conj aSeq β₀ Nc r j hc₁c hd₁c
    rw [h2] at h1
    exact h1
  have hL1 : levelMean s aSeq β₀ Nc r j g₁ - levelMean s aSeq β₀ Nc r j g₂ =
      levelMean s aSeq β₀ Nc r j c₁ + levelMean s aSeq β₀ Nc r j d₁ +
        levelMean s aSeq β₀ Nc r j d₂ := by
    have es : (fun Xf ↦ c₁ Xf + d₁ Xf + d₂ Xf) = fun Xf ↦ g₁ Xf - g₂ Xf := by
      funext Xf
      exact (hid Xf).symm
    have h := hsum
    rw [es, levelMean_sub hs hs_conj aSeq β₀ Nc r j hg₁c hg₂c] at h
    exact h
  -- the covariance of the two local functions: off the exceptional set and everywhere
  have hoff : ∀ Xf, Xf ∉ E → ∀ τ : ℝ, 0 < τ → 2 * τ * |c₁ Xf| ≤
      (Real.exp (2 * δ) - 1) * (levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf +
        τ ^ 2 * levelStep s aSeq β₀ Nc r j (fun U ↦ Q U ^ 2) Xf) := fun Xf hXf τ hτ ↦ by
    have h : |levelStep s aSeq β₀ Nc r j (fun U ↦ P U * Q U) Xf -
          levelStep s aSeq β₀ Nc r j P Xf * levelStep s aSeq β₀ Nc r j Q Xf| ≤
        (Real.exp (2 * δ) - 1) *
          (levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) Xf *
            levelStep s aSeq β₀ Nc r j (fun U ↦ |Q U|) Xf) :=
      (hrel Xf hXf).abs_cov_step_le hs hW1c hW1pos hδ hP.measurable hPb hP_reads
        hQ.measurable hQb hQ_off
    have h2 : 2 * τ * (levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) Xf *
          levelStep s aSeq β₀ Nc r j (fun U ↦ |Q U|) Xf) ≤
        levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf +
          τ ^ 2 * levelStep s aSeq β₀ Nc r j (fun U ↦ Q U ^ 2) Xf :=
      two_mul_weightCondFluctExpect_abs_mul_abs_le G hs (aSeq j) hW1c hW1pos hP.measurable
        hQ.measurable hPb hQb τ Xf
    have h3 := mul_le_mul_of_nonneg_left h2 hk
    have h4 := mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two hτ.le)
    rw [hc₁X Xf]
    nlinarith [h3, h4]
  have hall : ∀ Xf, ∀ τ : ℝ, 0 < τ → 2 * τ * |c₁ Xf| ≤
      levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf +
        τ ^ 2 * levelStep s aSeq β₀ Nc r j (fun U ↦ Q U ^ 2) Xf := fun Xf τ hτ ↦ by
    rw [hc₁X Xf]
    exact hcs hP.measurable hQ.measurable hPb hQb Xf τ hτ
  have hd₁all : ∀ Xf, ∀ τ : ℝ, 0 < τ → 2 * τ * |d₁ Xf| ≤
      levelStep s aSeq β₀ Nc r j (fun U ↦ (A U - P U) ^ 2) Xf +
        τ ^ 2 * levelStep s aSeq β₀ Nc r j (fun U ↦ B U ^ 2) Xf := fun Xf τ hτ ↦ by
    rw [hd₁X Xf]
    exact hcs hDAc.measurable hB.measurable hDAb hBb Xf τ hτ
  have hd₂all : ∀ Xf, ∀ τ : ℝ, 0 < τ → 2 * τ * |d₂ Xf| ≤
      levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf +
        τ ^ 2 * levelStep s aSeq β₀ Nc r j (fun U ↦ (B U - Q U) ^ 2) Xf := fun Xf τ hτ ↦ by
    rw [hd₂X Xf]
    exact hcs hP.measurable hDBc.measurable hPb hDBb Xf τ hτ
  -- the continuity of the one-step means of the squares
  have hpPc : Continuous (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf) :=
    continuous_levelStep hs hs_conj aSeq β₀ Nc r j (hP.pow 2)
  have hpQc : Continuous (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ Q U ^ 2) Xf) :=
    continuous_levelStep hs hs_conj aSeq β₀ Nc r j (hQ.pow 2)
  have hpAc : Continuous
      (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ (A U - P U) ^ 2) Xf) :=
    continuous_levelStep hs hs_conj aSeq β₀ Nc r j (hDAc.pow 2)
  have hpBc : Continuous (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ B U ^ 2) Xf) :=
    continuous_levelStep hs hs_conj aSeq β₀ Nc r j (hB.pow 2)
  have hpDc : Continuous
      (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ (B U - Q U) ^ 2) Xf) :=
    continuous_levelStep hs hs_conj aSeq β₀ Nc r j (hDBc.pow 2)
  have hpP0 : ∀ Xf, 0 ≤ levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf :=
    hLnn fun U ↦ sq_nonneg (P U)
  have hpQ0 : ∀ Xf, 0 ≤ levelStep s aSeq β₀ Nc r j (fun U ↦ Q U ^ 2) Xf :=
    hLnn fun U ↦ sq_nonneg (Q U)
  have hpA0 : ∀ Xf, 0 ≤ levelStep s aSeq β₀ Nc r j (fun U ↦ (A U - P U) ^ 2) Xf :=
    hLnn fun U ↦ sq_nonneg (A U - P U)
  have hpB0 : ∀ Xf, 0 ≤ levelStep s aSeq β₀ Nc r j (fun U ↦ B U ^ 2) Xf :=
    hLnn fun U ↦ sq_nonneg (B U)
  have hpD0 : ∀ Xf, 0 ≤ levelStep s aSeq β₀ Nc r j (fun U ↦ (B U - Q U) ^ 2) Xf :=
    hLnn fun U ↦ sq_nonneg (B U - Q U)
  -- the three means of the level
  have hb1 : |levelMean s aSeq β₀ Nc r j c₁| ≤
      (Real.exp (2 * δ) - 1) *
          (Real.sqrt (levelMean s aSeq β₀ Nc r j
              (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf)) *
            Real.sqrt (levelMean s aSeq β₀ Nc r j
              (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ Q U ^ 2) Xf))) +
        Real.sqrt (levelMean s aSeq β₀ Nc r j
            (fun Xf ↦ E.indicator (fun _ ↦ (1 : ℝ)) Xf *
              levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf)) *
          Real.sqrt (levelMean s aSeq β₀ Nc r j
            (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ Q U ^ 2) Xf)) := by
    unfold levelMean
    exact density_mean_abs_le_sqrt_of_exception (linkHaar4D G (scaleBox4D j Nc))
      (fun Xf ↦ (hWpos Xf).le) (integrable_continuous_linkHaar4D G (hWc.mul hc₁c))
      (integrable_continuous_linkHaar4D G (hWc.mul hpPc))
      (integrable_continuous_linkHaar4D G (hWc.mul hpQc)) hpP0 hpQ0 hE hk hoff hall
  have hb2 : |levelMean s aSeq β₀ Nc r j d₁| ≤
      Real.sqrt (levelMean s aSeq β₀ Nc r j
          (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ (A U - P U) ^ 2) Xf)) *
        Real.sqrt (levelMean s aSeq β₀ Nc r j
          (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ B U ^ 2) Xf)) := by
    unfold levelMean
    exact density_mean_abs_le_sqrt (linkHaar4D G (scaleBox4D j Nc))
      (fun Xf ↦ (hWpos Xf).le) (integrable_continuous_linkHaar4D G (hWc.mul hd₁c))
      (integrable_continuous_linkHaar4D G (hWc.mul hpAc))
      (integrable_continuous_linkHaar4D G (hWc.mul hpBc)) hpA0 hpB0 hd₁all
  have hb3 : |levelMean s aSeq β₀ Nc r j d₂| ≤
      Real.sqrt (levelMean s aSeq β₀ Nc r j
          (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf)) *
        Real.sqrt (levelMean s aSeq β₀ Nc r j
          (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ (B U - Q U) ^ 2) Xf)) := by
    unfold levelMean
    exact density_mean_abs_le_sqrt (linkHaar4D G (scaleBox4D j Nc))
      (fun Xf ↦ (hWpos Xf).le) (integrable_continuous_linkHaar4D G (hWc.mul hd₂c))
      (integrable_continuous_linkHaar4D G (hWc.mul hpPc))
      (integrable_continuous_linkHaar4D G (hWc.mul hpDc)) hpP0 hpD0 hd₂all
  -- the means of the level `j` of the one-step means are the means of the level `j + 1`
  have ePP : levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ P U ^ 2) =
      levelMean s aSeq β₀ Nc r j
        (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf) :=
    levelMean_succ hs hs_conj aSeq β₀ Nc hj (hP.pow 2)
  have eQQ : levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ Q U ^ 2) =
      levelMean s aSeq β₀ Nc r j
        (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ Q U ^ 2) Xf) :=
    levelMean_succ hs hs_conj aSeq β₀ Nc hj (hQ.pow 2)
  have eAA : levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ (A U - P U) ^ 2) =
      levelMean s aSeq β₀ Nc r j
        (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ (A U - P U) ^ 2) Xf) :=
    levelMean_succ hs hs_conj aSeq β₀ Nc hj (hDAc.pow 2)
  have eBB : levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ B U ^ 2) =
      levelMean s aSeq β₀ Nc r j
        (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ B U ^ 2) Xf) :=
    levelMean_succ hs hs_conj aSeq β₀ Nc hj (hB.pow 2)
  have eDD : levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ (B U - Q U) ^ 2) =
      levelMean s aSeq β₀ Nc r j
        (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ (B U - Q U) ^ 2) Xf) :=
    levelMean_succ hs hs_conj aSeq β₀ Nc hj (hDBc.pow 2)
  rw [← ePP, ← eQQ] at hb1
  rw [← eAA, ← eBB] at hb2
  rw [← ePP, ← eDD] at hb3
  -- the four means of the statement in the letters above
  have e₁ : levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ A U * B U) =
      levelMean s aSeq β₀ Nc r j g₁ := by
    rw [hg₁]
    exact levelMean_succ hs hs_conj aSeq β₀ Nc hj (hA.mul hB)
  have e₂ : levelMean s aSeq β₀ Nc r j (fun Xf ↦ levelStep s aSeq β₀ Nc r j A Xf *
      levelStep s aSeq β₀ Nc r j B Xf) = levelMean s aSeq β₀ Nc r j g₂ := by
    rw [hg₂]
  rw [e₁, e₂, hL1]
  have t1 := abs_add_le (levelMean s aSeq β₀ Nc r j c₁ + levelMean s aSeq β₀ Nc r j d₁)
    (levelMean s aSeq β₀ Nc r j d₂)
  have t2 := abs_add_le (levelMean s aSeq β₀ Nc r j c₁) (levelMean s aSeq β₀ Nc r j d₁)
  linarith [hb1, hb2, hb3]

/-- **(5) `abs_levelCov_le_second_moments`.** THE COVARIANCE OF A LEVEL IN SECOND MOMENTS: for
    `j < r` and continuous `H`, `F` of the finest field with the blocks `A`, `B` at the level
    `j + 1`, a continuous `P` that reads the tree gauge on a region, a continuous `Q` constant
    along the links of a set `T`, and a measurable set `E` of fields of the level `j` off which
    the step from the level `j + 1` has the relative mixing `RelativeW` with the number `δ`:
    `|levelCov H F j| ≤ (exp (2 δ) - 1) ‖P‖ ‖Q‖ + √(E_j (1_E · m (P²))) ‖Q‖ +
      ‖A - P‖ ‖B‖ + ‖P‖ ‖B - Q‖`, the norms the roots of the second moments at the level
    `j + 1`. -/
theorem abs_levelCov_le_second_moments
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {H F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) (hF : Continuous F)
    {P Q : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    (Λ_F : Finset (Site4D (scaleBox4D j Nc)))
    (T : Link4D (scaleBox4D (j + 1) Nc) → Prop) [DecidablePred T]
    {δ : ℝ} (hδ : 0 ≤ δ)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E)
    (hrel : ∀ Xf : Link4D (scaleBox4D j Nc) → G, Xf ∉ E →
      RelativeW G hNf s (aSeq j) (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) Λ_F T δ Xf)
    (hP_reads : ReadsTreeGaugeOn hNf Λ_F P)
    (hQ_off : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (u : Subtype T → G),
      Q (patchLinks T u U) = Q U) :
    |levelCov s aSeq β₀ Nc r H F j| ≤
      (Real.exp (2 * δ) - 1) *
            (Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ P U ^ 2)) *
              Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ Q U ^ 2))) +
          Real.sqrt (levelMean s aSeq β₀ Nc r j
              (fun Xf ↦ E.indicator (fun _ ↦ (1 : ℝ)) Xf *
                levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf)) *
            Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ Q U ^ 2)) +
        Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1)
            (fun U ↦ (towerBlock s aSeq β₀ Nc r H (j + 1) U - P U) ^ 2)) *
          Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1)
            (fun U ↦ towerBlock s aSeq β₀ Nc r F (j + 1) U ^ 2)) +
      Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ P U ^ 2)) *
        Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1)
          (fun U ↦ (towerBlock s aSeq β₀ Nc r F (j + 1) U - Q U) ^ 2)) := by
  have hA := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH (j + 1) hj
  have hB := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hF (j + 1) hj
  have h := abs_levelMean_step_cov_le_second_moments hs hs_conj aSeq β₀ Nc hj hNf hA hB hP hQ
    Λ_F T hδ hE hrel hP_reads hQ_off
  rw [levelCov_eq_sub hs hs_conj aSeq β₀ Nc hj hH hF, towerBlock_step s aSeq β₀ Nc hj H,
    towerBlock_step s aSeq β₀ Nc hj F]
  exact h

/-! ## Section 6. The term of the exceptional set -/

/-- **(6) `levelMean_indicator_mul_step_sq_le`.** THE TERM OF THE EXCEPTIONAL SET: for `j < r`,
    a measurable set `E` of fields of the level `j` and a continuous `P` of the field of the
    level `j + 1`: the mean at the level `j` of the indicator of `E` times the one-step mean of
    `P²` is at most the root of the weight of `E` times the root of the mean of `P⁴` at the
    level `j + 1`. -/
theorem levelMean_indicator_mul_step_sq_le
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    {P : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E) :
    levelMean s aSeq β₀ Nc r j (fun Xf ↦ E.indicator (fun _ ↦ (1 : ℝ)) Xf *
        levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf) ≤
      Real.sqrt (levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ))) *
        Real.sqrt (levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ P U ^ 4)) := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  obtain ⟨hWc, hWpos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r j
  obtain ⟨CP, hCP⟩ := isCompact_univ.exists_bound_of_continuousOn hP.continuousOn
  have hPb : ∀ U, |P U| ≤ CP := fun U ↦ by
    simpa only [Real.norm_eq_abs] using hCP U (Set.mem_univ U)
  have hp2c : Continuous (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf) :=
    continuous_levelStep hs hs_conj aSeq β₀ Nc r j (hP.pow 2)
  have hp4c : Continuous (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 4) Xf) :=
    continuous_levelStep hs hs_conj aSeq β₀ Nc r j (hP.pow 4)
  have hp4 : ∀ Xf : Link4D (scaleBox4D j Nc) → G,
      0 ≤ levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 4) Xf := fun Xf ↦
    weightCondFluctExpect_nonneg_of_nonneg G hs (aSeq j) hW1c hW1pos
      (fun U ↦ by positivity) Xf
  have hjen : ∀ Xf : Link4D (scaleBox4D j Nc) → G,
      levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf ^ 2 ≤
        levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 4) Xf := fun Xf ↦
    sq_weightCondFluctExpect_sq_le G hs (aSeq j) hW1c hW1pos hP.measurable hPb Xf
  have hu0 : ∀ Xf : Link4D (scaleBox4D j Nc) → G,
      0 ≤ E.indicator (fun _ ↦ (1 : ℝ)) Xf := fun Xf ↦ by
    by_cases hx : Xf ∈ E
    · simp only [Set.indicator_of_mem hx]
      exact zero_le_one
    · simp only [Set.indicator_of_notMem hx]
      exact le_rfl
  have hWint := integrable_continuous_linkHaar4D G hWc
  have hDu : Integrable (fun Xf ↦ towerLevelWeight G s aSeq β₀ Nc r j Xf *
      E.indicator (fun _ ↦ (1 : ℝ)) Xf) (linkHaar4D G (scaleBox4D j Nc)) := by
    have e : (fun Xf ↦ towerLevelWeight G s aSeq β₀ Nc r j Xf *
        E.indicator (fun _ ↦ (1 : ℝ)) Xf) =
        E.indicator (towerLevelWeight G s aSeq β₀ Nc r j) := by
      funext Xf
      by_cases hx : Xf ∈ E
      · simp only [Set.indicator_of_mem hx, mul_one]
      · simp only [Set.indicator_of_notMem hx, mul_zero]
    rw [e]
    exact hWint.indicator hE
  have hDg : Integrable (fun Xf ↦ towerLevelWeight G s aSeq β₀ Nc r j Xf *
      (E.indicator (fun _ ↦ (1 : ℝ)) Xf *
        levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf))
      (linkHaar4D G (scaleBox4D j Nc)) := by
    have e : (fun Xf ↦ towerLevelWeight G s aSeq β₀ Nc r j Xf *
        (E.indicator (fun _ ↦ (1 : ℝ)) Xf *
          levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf)) =
        E.indicator (fun Xf ↦ towerLevelWeight G s aSeq β₀ Nc r j Xf *
          levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf) := by
      funext Xf
      by_cases hx : Xf ∈ E
      · simp only [Set.indicator_of_mem hx, one_mul]
      · simp only [Set.indicator_of_notMem hx, zero_mul, mul_zero]
    rw [e]
    exact (integrable_continuous_linkHaar4D G (hWc.mul hp2c)).indicator hE
  have key : levelMean s aSeq β₀ Nc r j (fun Xf ↦ E.indicator (fun _ ↦ (1 : ℝ)) Xf *
        levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf) ≤
      Real.sqrt (levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ))) *
        Real.sqrt (levelMean s aSeq β₀ Nc r j
          (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 4) Xf)) := by
    unfold levelMean
    have h := density_mean_le_sqrt (linkHaar4D G (scaleBox4D j Nc))
      (fun Xf ↦ (hWpos Xf).le) hDg hDu (integrable_continuous_linkHaar4D G (hWc.mul hp4c))
      hu0 hp4 zero_le_one (fun Xf τ hτ ↦ by
        have hq := hjen Xf
        rw [one_mul]
        by_cases hx : Xf ∈ E
        · simp only [Set.indicator_of_mem hx, one_mul]
          nlinarith [sq_nonneg (1 - τ * levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 2) Xf),
            mul_le_mul_of_nonneg_left hq (sq_nonneg τ)]
        · simp only [Set.indicator_of_notMem hx, zero_mul, mul_zero, zero_add]
          exact mul_nonneg (sq_nonneg τ) (hp4 Xf))
    rw [one_mul] at h
    exact h
  have e4 : levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ P U ^ 4) =
      levelMean s aSeq β₀ Nc r j
        (fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ P U ^ 4) Xf) :=
    levelMean_succ hs hs_conj aSeq β₀ Nc hj (hP.pow 4)
  rw [← e4] at key
  exact key

end

end Aperanton.CovarianceOfALevelInSecondMomentsFromTheRelativeMixingOfItsStep4D
