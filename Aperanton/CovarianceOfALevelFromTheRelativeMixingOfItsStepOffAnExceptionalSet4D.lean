/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D
import Aperanton.CovarianceOfALevelOfAPairingIsBilinearAndPositiveAndItsSumOverTheLevels4D

/-!
# The covariance of a level from the relative mixing of its step off an exceptional set

Namespace
`Aperanton.CovarianceOfALevelFromTheRelativeMixingOfItsStepOffAnExceptionalSet4D`.

## What it proves

`levelMean`, `levelStep`, `towerBlock`, `levelCov` are the letters of root 2589: the mean of a
level of a ladder of block steps, the mean of one block step at the weight of the level above,
the blocks of a function of the finest field, the covariance of a level. `RelativeW` is the
relative mixing of a step at a fine weight (root 2624).

1. `prob_cov_sub_cov_abs_le`: THE COVARIANCES OF TWO PAIRS OF FUNCTIONS. Under a probability
   measure, for bounded measurable `A`, `B`, `P`, `Q` with `|B| ≤ CB`, `|P| ≤ CP`: the
   covariance of `A`, `B` and the covariance of `P`, `Q` differ by at most
   `2 CB E |A - P| + 2 CP E |B - Q|`.
2. `density_mean_abs_le_of_exception`: THE MEAN WITH AN EXCEPTION. For a density `D ≥ 0`, a
   measurable set `E` and a function `f` with `|f| ≤ A₀` off `E` and `|f| ≤ B₀` everywhere:
   the mean of `f` under `D` is at most `A₀ + B₀` times the weight of `E` under `D`.
3. `abs_weightCondFluctExpect_cov_sub_le`: statement 1 for the mean of one block step at any
   continuous positive fine weight; `abs_weightCondFluctExpect_le_of_abs_le`,
   `weightCondFluctExpect_nonneg_of_nonneg`: the mean of one step of a function bounded by `C`
   is bounded by `C`, and of a nonnegative function is nonnegative.
4. `abs_levelMean_step_cov_le_of_relativeW_off_exception`: THE COVARIANCE OF ONE STEP UNDER THE
   MEAN OF THE LEVEL. For `j < r`, continuous `A`, `B` of the field of the level `j + 1` with
   `|A| ≤ CA`, `|B| ≤ CB`, a continuous `P` with `|P| ≤ CP` that reads the tree gauge on a
   region `Λ_F`, a continuous `Q` with `|Q| ≤ CQ` constant along the links of a set `T`, and a
   measurable set `E` of fields of the level `j` off which the step from the level `j + 1` has
   the relative mixing `RelativeW` for `Λ_F`, `T` with the number `δ`:
   `|levelMean (j + 1) (A B) - levelMean j (levelStep A · levelStep B)| ≤
     (exp (2 δ) - 1) CP CQ + 2 CP CQ levelMean j (1_E) + 2 CB levelMean (j + 1) |A - P| +
       2 CP levelMean (j + 1) |B - Q|`.
5. `abs_levelCov_le_of_relativeW_off_exception`: THE COVARIANCE OF A LEVEL. Statement 4 at the
   blocks `A = towerBlock H (j + 1)`, `B = towerBlock F (j + 1)`: the same bound for
   `|levelCov H F j|`.

## The row in the library

For Wilson's weight and SU(2) root 1696 holds the integrated covariance of one block step off
an exceptional set of coarse fields (`integrated_covariance`, `average_error`: the oscillation
`Pin` off the set, the weight of the set under a `Controlled` weight of the coarse field), and
root 2596 holds the covariance of the top level in the letters of root 2589. Statement 5 holds
the covariance of every level `j < r` of a ladder of any compact group, at the weight of the
level, from the relative mixing of root 2624 off a measurable set and from the distances in
mean of the two blocks to a function of a region and a function off the set.

## The constants at the values the hypotheses force

With `δ = 4 blockRatioOsc + 4 ε + η` of root 2616 and `δ ≤ 1/2`: `exp (2 δ) - 1 ≤ 4 δ`, and
the bound of statement 5 is at most `(16 blockRatioOsc + 16 ε + 4 η) CP CQ + 2 CP CQ w +
2 CB d_H + 2 CP d_F`, `w` the weight of the exceptional set under the law of the level `j`,
`d_H`, `d_F` the two distances in mean at the level `j + 1`.

## The controls

`E` empty, `P = A`, `Q = B`: the bound is `(exp (2 δ) - 1) CA CB`. `E` the whole space,
`P = A`, `Q = B`: the bound is `(exp (2 δ) + 1) CA CB`, above the size `2 CA CB` of a
covariance of two functions bounded by `CA` and `CB`. `P = 0`, `Q = 0`: the bound is
`2 CB levelMean |A|`, above `|levelMean (A B)| + |levelMean (levelStep A · levelStep B)|`.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371): by roots 2511 and 2589 the
moments of the annulus mean are sums over the levels of the covariances `levelCov` of the cell
field and a function of the outside. Statement 5 bounds the covariance of a level by the
relative mixing of the step of that level across an annulus (root 2624, from the three flat
properties of the chart potential of the weight of the level and the cost of the cutoff), the
weight of the fields of the level where that mixing is not available, and the distances of the
two blocks to functions of the two sides of the annulus.

## Domain of the theorems

Statements 1, 2: any measurable space. Statement 3: every compact group, every doubled
lattice, every continuous positive fine weight, every sharpness. Statements 4, 5: every
compact group with a continuous class function, every ladder of block steps, every level
below the top.

Entered on the fast path of 2026-12-22; its probe and its forged claim follow in a records
commit.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceOfALevelFromTheRelativeMixingOfItsStepOffAnExceptionalSet4D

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

/-! ## Section 1. Two statements on means -/

/-- A measurable function bounded by a constant is integrable under a finite measure. -/
private lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact hb ω)

/-- The product of two bounded measurable functions is integrable under a finite measure. -/
private lemma integrable_mul_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) {Cf Cg : ℝ}
    (hfb : ∀ ω, |f ω| ≤ Cf) (hgb : ∀ ω, |g ω| ≤ Cg) :
    Integrable (fun ω ↦ f ω * g ω) μ := by
  have hb : ∀ ω, |f ω * g ω| ≤ |Cf| * |Cg| := fun ω ↦ by
    rw [abs_mul]
    exact mul_le_mul ((hfb ω).trans (le_abs_self _)) ((hgb ω).trans (le_abs_self _))
      (abs_nonneg _) (abs_nonneg _)
  exact integrable_of_abs_le μ (hf.mul hg) hb

/-- Under a probability measure the mean of a function bounded by `C` is bounded by `C`. -/
private lemma abs_integral_le_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ ω, |f ω| ≤ C) :
    |∫ ω, f ω ∂μ| ≤ C := by
  have h1 : |∫ ω, f ω ∂μ| ≤ ∫ ω, |f ω| ∂μ := abs_integral_le_integral_abs
  have h2 : ∫ ω, |f ω| ∂μ ≤ ∫ _ω, C ∂μ :=
    integral_mono (integrable_of_abs_le μ hf hb).abs (integrable_const C) hb
  rw [integral_const, probReal_univ, one_smul] at h2
  exact h1.trans h2

/-- The mean of a product is at most the bound of one factor times the mean of the absolute
    value of the other. -/
private lemma abs_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) {Cf Cg : ℝ}
    (hfb : ∀ ω, |f ω| ≤ Cf) (hgb : ∀ ω, |g ω| ≤ Cg) :
    |∫ ω, f ω * g ω ∂μ| ≤ Cg * ∫ ω, |f ω| ∂μ := by
  have h1 : |∫ ω, f ω * g ω ∂μ| ≤ ∫ ω, |f ω * g ω| ∂μ := abs_integral_le_integral_abs
  have hpt : ∀ ω, |f ω * g ω| ≤ Cg * |f ω| := fun ω ↦ by
    rw [abs_mul, mul_comm (|f ω|) (|g ω|)]
    exact mul_le_mul_of_nonneg_right (hgb ω) (abs_nonneg _)
  have h2 : ∫ ω, |f ω * g ω| ∂μ ≤ ∫ ω, Cg * |f ω| ∂μ :=
    integral_mono (integrable_mul_of_abs_le μ hf hg hfb hgb).abs
      ((integrable_of_abs_le μ hf hfb).abs.const_mul Cg) hpt
  rw [integral_const_mul] at h2
  exact h1.trans h2

/-- **(1) `prob_cov_sub_cov_abs_le`.** THE COVARIANCES OF TWO PAIRS OF FUNCTIONS: under a
    probability measure, for bounded measurable `A`, `B`, `P`, `Q` with `|B| ≤ CB` and
    `|P| ≤ CP`, the covariance of `A`, `B` and the covariance of `P`, `Q` differ by at most
    `2 CB E |A - P| + 2 CP E |B - Q|`. -/
theorem prob_cov_sub_cov_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B P Q : Ω → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hP : Measurable P) (hQ : Measurable Q) {CA CB CP CQ : ℝ} (hAb : ∀ ω, |A ω| ≤ CA)
    (hBb : ∀ ω, |B ω| ≤ CB) (hPb : ∀ ω, |P ω| ≤ CP) (hQb : ∀ ω, |Q ω| ≤ CQ) :
    |((∫ ω, A ω * B ω ∂μ) - (∫ ω, A ω ∂μ) * ∫ ω, B ω ∂μ) -
        ((∫ ω, P ω * Q ω ∂μ) - (∫ ω, P ω ∂μ) * ∫ ω, Q ω ∂μ)| ≤
      2 * CB * (∫ ω, |A ω - P ω| ∂μ) + 2 * CP * ∫ ω, |B ω - Q ω| ∂μ := by
  have iA := integrable_of_abs_le μ hA hAb
  have iB := integrable_of_abs_le μ hB hBb
  have iP := integrable_of_abs_le μ hP hPb
  have iQ := integrable_of_abs_le μ hQ hQb
  have hDb : ∀ ω, |A ω - P ω| ≤ |CA| + |CP| := fun ω ↦
    (abs_sub _ _).trans
      (add_le_add ((hAb ω).trans (le_abs_self _)) ((hPb ω).trans (le_abs_self _)))
  have hEb : ∀ ω, |B ω - Q ω| ≤ |CB| + |CQ| := fun ω ↦
    (abs_sub _ _).trans
      (add_le_add ((hBb ω).trans (le_abs_self _)) ((hQb ω).trans (le_abs_self _)))
  have hDm : Measurable fun ω ↦ A ω - P ω := hA.sub hP
  have hEm : Measurable fun ω ↦ B ω - Q ω := hB.sub hQ
  have iAB := integrable_mul_of_abs_le μ hA hB hAb hBb
  have iPQ := integrable_mul_of_abs_le μ hP hQ hPb hQb
  have iDB := integrable_mul_of_abs_le μ hDm hB hDb hBb
  have iPE := integrable_mul_of_abs_le μ hP hEm hPb hEb
  -- the two splits
  have e1 : (∫ ω, A ω * B ω ∂μ) - ∫ ω, P ω * Q ω ∂μ =
      (∫ ω, (A ω - P ω) * B ω ∂μ) + ∫ ω, P ω * (B ω - Q ω) ∂μ := by
    rw [← integral_sub iAB iPQ, ← integral_add iDB iPE]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    change A ω * B ω - P ω * Q ω = (A ω - P ω) * B ω + P ω * (B ω - Q ω)
    ring
  have e2 : (∫ ω, A ω ∂μ) - ∫ ω, P ω ∂μ = ∫ ω, (A ω - P ω) ∂μ := (integral_sub iA iP).symm
  have e3 : (∫ ω, B ω ∂μ) - ∫ ω, Q ω ∂μ = ∫ ω, (B ω - Q ω) ∂μ := (integral_sub iB iQ).symm
  -- the bounds of the four terms
  have n1 : 0 ≤ ∫ ω, |A ω - P ω| ∂μ := integral_nonneg fun ω ↦ abs_nonneg _
  have b1 : |∫ ω, (A ω - P ω) * B ω ∂μ| ≤ CB * ∫ ω, |A ω - P ω| ∂μ :=
    abs_integral_mul_le μ hDm hB hDb hBb
  have b2 : |∫ ω, P ω * (B ω - Q ω) ∂μ| ≤ CP * ∫ ω, |B ω - Q ω| ∂μ := by
    have h := abs_integral_mul_le μ hEm hP hEb hPb
    have e : (fun ω ↦ P ω * (B ω - Q ω)) = fun ω ↦ (B ω - Q ω) * P ω :=
      funext fun ω ↦ mul_comm _ _
    rw [e]
    exact h
  have b3 : |∫ ω, (A ω - P ω) ∂μ| ≤ ∫ ω, |A ω - P ω| ∂μ := abs_integral_le_integral_abs
  have b4 : |∫ ω, (B ω - Q ω) ∂μ| ≤ ∫ ω, |B ω - Q ω| ∂μ := abs_integral_le_integral_abs
  have b5 : |∫ ω, B ω ∂μ| ≤ CB := abs_integral_le_of_abs_le μ hB hBb
  have b6 : |∫ ω, P ω ∂μ| ≤ CP := abs_integral_le_of_abs_le μ hP hPb
  have t1 : |(∫ ω, (A ω - P ω) ∂μ) * ∫ ω, B ω ∂μ| ≤ CB * ∫ ω, |A ω - P ω| ∂μ := by
    rw [abs_mul, mul_comm CB]
    exact mul_le_mul b3 b5 (abs_nonneg _) n1
  have t2 : |(∫ ω, P ω ∂μ) * ∫ ω, (B ω - Q ω) ∂μ| ≤ CP * ∫ ω, |B ω - Q ω| ∂μ := by
    rw [abs_mul]
    exact mul_le_mul b6 b4 (abs_nonneg _) ((abs_nonneg _).trans b6)
  -- the algebra
  have key : ((∫ ω, A ω * B ω ∂μ) - (∫ ω, A ω ∂μ) * ∫ ω, B ω ∂μ) -
        ((∫ ω, P ω * Q ω ∂μ) - (∫ ω, P ω ∂μ) * ∫ ω, Q ω ∂μ) =
      (∫ ω, (A ω - P ω) * B ω ∂μ) + (∫ ω, P ω * (B ω - Q ω) ∂μ) -
          (∫ ω, (A ω - P ω) ∂μ) * (∫ ω, B ω ∂μ) -
        (∫ ω, P ω ∂μ) * ∫ ω, (B ω - Q ω) ∂μ := by
    rw [← e1, ← e2, ← e3]
    ring
  rw [key]
  obtain ⟨l1, u1⟩ := abs_le.mp b1
  obtain ⟨l2, u2⟩ := abs_le.mp b2
  obtain ⟨l3, u3⟩ := abs_le.mp t1
  obtain ⟨l4, u4⟩ := abs_le.mp t2
  have fin : |(∫ ω, (A ω - P ω) * B ω ∂μ) + (∫ ω, P ω * (B ω - Q ω) ∂μ) -
          (∫ ω, (A ω - P ω) ∂μ) * (∫ ω, B ω ∂μ) -
        (∫ ω, P ω ∂μ) * ∫ ω, (B ω - Q ω) ∂μ| ≤
      CB * (∫ ω, |A ω - P ω| ∂μ) + CP * (∫ ω, |B ω - Q ω| ∂μ) +
        (CB * (∫ ω, |A ω - P ω| ∂μ) + CP * ∫ ω, |B ω - Q ω| ∂μ) := by
    rw [abs_le]
    constructor
    · linarith
    · linarith
  refine fin.trans (le_of_eq ?_)
  ring

/-- **(2) `density_mean_abs_le_of_exception`.** THE MEAN WITH AN EXCEPTION: for a density
    `D ≥ 0`, a measurable set `E` and a function `f` with `|f| ≤ A₀` off `E` and `|f| ≤ B₀`
    everywhere, the mean of `f` under `D` is at most `A₀` plus `B₀` times the weight of `E`
    under `D`. -/
theorem density_mean_abs_le_of_exception {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {D f : α → ℝ} (hD0 : ∀ x, 0 ≤ D x) (hD : Integrable D ν)
    (hDf : Integrable (fun x ↦ D x * f x) ν) {E : Set α} (hE : MeasurableSet E)
    {A₀ B₀ : ℝ} (hA : 0 ≤ A₀) (hoff : ∀ x, x ∉ E → |f x| ≤ A₀) (hall : ∀ x, |f x| ≤ B₀) :
    |(∫ x, D x * f x ∂ν) / ∫ x, D x ∂ν| ≤
      A₀ + B₀ * ((∫ x, D x * E.indicator (fun _ ↦ (1 : ℝ)) x ∂ν) / ∫ x, D x ∂ν) := by
  have hZ0 : 0 ≤ ∫ x, D x ∂ν := integral_nonneg hD0
  have hI : Integrable (fun x ↦ D x * E.indicator (fun _ ↦ (1 : ℝ)) x) ν := by
    have e : (fun x ↦ D x * E.indicator (fun _ ↦ (1 : ℝ)) x) = E.indicator D := by
      funext x
      by_cases hx : x ∈ E
      · simp only [Set.indicator_of_mem hx, mul_one]
      · simp only [Set.indicator_of_notMem hx, mul_zero]
    rw [e]
    exact hD.indicator hE
  have hpt : ∀ x, |D x * f x| ≤
      A₀ * D x + B₀ * (D x * E.indicator (fun _ ↦ (1 : ℝ)) x) := by
    intro x
    rw [abs_mul, abs_of_nonneg (hD0 x)]
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_mem hx, mul_one]
      have h1 : D x * |f x| ≤ D x * B₀ := mul_le_mul_of_nonneg_left (hall x) (hD0 x)
      have h2 : 0 ≤ A₀ * D x := mul_nonneg hA (hD0 x)
      have e : D x * B₀ = B₀ * D x := mul_comm _ _
      linarith
    · simp only [Set.indicator_of_notMem hx, mul_zero, add_zero]
      have h1 : D x * |f x| ≤ D x * A₀ := mul_le_mul_of_nonneg_left (hoff x hx) (hD0 x)
      have e : D x * A₀ = A₀ * D x := mul_comm _ _
      linarith
  have h1 : |∫ x, D x * f x ∂ν| ≤
      A₀ * (∫ x, D x ∂ν) + B₀ * ∫ x, D x * E.indicator (fun _ ↦ (1 : ℝ)) x ∂ν := by
    have ha : |∫ x, D x * f x ∂ν| ≤ ∫ x, |D x * f x| ∂ν := abs_integral_le_integral_abs
    have hb : ∫ x, |D x * f x| ∂ν ≤
        ∫ x, (A₀ * D x + B₀ * (D x * E.indicator (fun _ ↦ (1 : ℝ)) x)) ∂ν :=
      integral_mono hDf.abs ((hD.const_mul A₀).add (hI.const_mul B₀)) hpt
    rw [integral_add (hD.const_mul A₀) (hI.const_mul B₀), integral_const_mul,
      integral_const_mul] at hb
    exact ha.trans hb
  have h2 := div_le_div_of_nonneg_right h1 hZ0
  have h3 : (A₀ * (∫ x, D x ∂ν) +
        B₀ * ∫ x, D x * E.indicator (fun _ ↦ (1 : ℝ)) x ∂ν) / (∫ x, D x ∂ν) =
      A₀ * ((∫ x, D x ∂ν) / ∫ x, D x ∂ν) +
        B₀ * ((∫ x, D x * E.indicator (fun _ ↦ (1 : ℝ)) x ∂ν) / ∫ x, D x ∂ν) := by
    rw [add_div, mul_div_assoc, mul_div_assoc]
  have h4 : A₀ * ((∫ x, D x ∂ν) / ∫ x, D x ∂ν) ≤ A₀ := by
    have hone : (∫ x, D x ∂ν) / (∫ x, D x ∂ν) ≤ 1 := by
      by_cases hz : (∫ x, D x ∂ν) = 0
      · rw [hz, div_zero]
        exact zero_le_one
      · exact (div_self hz).le
    have h := mul_le_mul_of_nonneg_left hone hA
    rw [mul_one] at h
    exact h
  rw [abs_div, abs_of_nonneg hZ0]
  rw [h3] at h2
  linarith

/-! ## Section 2. The mean of one block step at a fine weight -/

/-- **(3) `abs_weightCondFluctExpect_le_of_abs_le`.** The mean of one block step of a measurable
    function bounded by `C` is bounded by `C`. -/
theorem abs_weightCondFluctExpect_le_of_abs_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {f : (Link4D Nf → G) → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ U, |f U| ≤ C)
    (V : Link4D Nc → G) :
    |weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W f V| ≤ C := by
  have := stepLaw_isProbabilityMeasure G (Nf := Nf) (Nc := Nc) hs a hW hWpos V
  have h := abs_integral_le_of_abs_le (stepLaw G (Nf := Nf) (Nc := Nc) s a W V) hf hb
  rw [integral_stepLaw G hs a hW hWpos V f] at h
  exact h

/-- **(3) `weightCondFluctExpect_nonneg_of_nonneg`.** The mean of one block step of a
    nonnegative function is nonnegative. -/
theorem weightCondFluctExpect_nonneg_of_nonneg (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {f : (Link4D Nf → G) → ℝ} (hf0 : ∀ U, 0 ≤ f U) (V : Link4D Nc → G) :
    0 ≤ weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W f V := by
  rw [← integral_stepLaw G hs a hW hWpos V f]
  exact integral_nonneg hf0

/-- **(3) `abs_weightCondFluctExpect_cov_sub_le`.** Statement (1) for the mean of one block step
    at a continuous positive fine weight. -/
theorem abs_weightCondFluctExpect_cov_sub_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {A B P Q : (Link4D Nf → G) → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hP : Measurable P) (hQ : Measurable Q) {CA CB CP CQ : ℝ}
    (hAb : ∀ U, |A U| ≤ CA) (hBb : ∀ U, |B U| ≤ CB) (hPb : ∀ U, |P U| ≤ CP)
    (hQb : ∀ U, |Q U| ≤ CQ) (V : Link4D Nc → G) :
    |(weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ A U * B U) V -
          weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W A V *
            weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W B V) -
        (weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ P U * Q U) V -
          weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W P V *
            weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W Q V)| ≤
      2 * CB * weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ |A U - P U|) V +
        2 * CP *
          weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ |B U - Q U|) V := by
  have := stepLaw_isProbabilityMeasure G (Nf := Nf) (Nc := Nc) hs a hW hWpos V
  have key := prob_cov_sub_cov_abs_le (stepLaw G (Nf := Nf) (Nc := Nc) s a W V) hA hB hP hQ
    hAb hBb hPb hQb
  rw [integral_stepLaw G hs a hW hWpos V (fun U ↦ A U * B U),
    integral_stepLaw G hs a hW hWpos V A, integral_stepLaw G hs a hW hWpos V B,
    integral_stepLaw G hs a hW hWpos V (fun U ↦ P U * Q U),
    integral_stepLaw G hs a hW hWpos V P, integral_stepLaw G hs a hW hWpos V Q,
    integral_stepLaw G hs a hW hWpos V (fun U ↦ |A U - P U|),
    integral_stepLaw G hs a hW hWpos V (fun U ↦ |B U - Q U|)] at key
  exact key

/-! ## Section 3. The covariance of one step under the mean of the level -/

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **(4) `abs_levelMean_step_cov_le_of_relativeW_off_exception`.** THE COVARIANCE OF ONE STEP
    UNDER THE MEAN OF THE LEVEL: for `j < r`, continuous bounded `A`, `B`, a continuous `P`
    that reads the tree gauge on a region, a continuous `Q` constant along the links of a set
    `T`, and a measurable set `E` of fields of the level `j` off which the step has the
    relative mixing `RelativeW` with the number `δ`:
    `|levelMean (j + 1) (A B) - levelMean j (levelStep A · levelStep B)| ≤
      (exp (2 δ) - 1) CP CQ + 2 CP CQ levelMean j (1_E) + 2 CB levelMean (j + 1) |A - P| +
        2 CP levelMean (j + 1) |B - Q|`. -/
theorem abs_levelMean_step_cov_le_of_relativeW_off_exception
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {A B P Q : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hP : Continuous P) (hQ : Continuous Q)
    {CA CB CP CQ : ℝ} (hAb : ∀ U, |A U| ≤ CA) (hBb : ∀ U, |B U| ≤ CB)
    (hPb : ∀ U, |P U| ≤ CP) (hQb : ∀ U, |Q U| ≤ CQ)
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
      (Real.exp (2 * δ) - 1) * (CP * CQ) +
          2 * (CP * CQ) * levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ)) +
        2 * CB * levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ |A U - P U|) +
      2 * CP * levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ |B U - Q U|) := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  obtain ⟨hWc, hWpos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r j
  -- the sizes
  obtain ⟨U₀, -⟩ : ∃ U₀ : Link4D (scaleBox4D (j + 1) Nc) → G, U₀ = fun _ ↦ 1 := ⟨_, rfl⟩
  have hP0 : 0 ≤ CP := (abs_nonneg _).trans (hPb U₀)
  have hQ0 : 0 ≤ CQ := (abs_nonneg _).trans (hQb U₀)
  have hPQ0 : 0 ≤ CP * CQ := mul_nonneg hP0 hQ0
  have ht : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by linarith)
  have hPQb : ∀ U, |P U * Q U| ≤ CP * CQ := fun U ↦ by
    rw [abs_mul]
    exact mul_le_mul (hPb U) (hQb U) (abs_nonneg _) hP0
  have hPabs : ∀ U, |(|P U|)| ≤ CP := fun U ↦ by
    rw [abs_abs]
    exact hPb U
  have hQabs : ∀ U, |(|Q U|)| ≤ CQ := fun U ↦ by
    rw [abs_abs]
    exact hQb U
  -- the mean of one step in the letters of the level
  have hLabs : ∀ {R : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} {C : ℝ}, Measurable R →
      (∀ U, |R U| ≤ C) → ∀ Xf : Link4D (scaleBox4D j Nc) → G,
        |levelStep s aSeq β₀ Nc r j R Xf| ≤ C := fun hR hb Xf ↦
    abs_weightCondFluctExpect_le_of_abs_le G hs (aSeq j) hW1c hW1pos hR hb Xf
  have hLnn : ∀ {R : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}, (∀ U, 0 ≤ R U) →
      ∀ Xf : Link4D (scaleBox4D j Nc) → G, 0 ≤ levelStep s aSeq β₀ Nc r j R Xf :=
    fun hR Xf ↦ weightCondFluctExpect_nonneg_of_nonneg G hs (aSeq j) hW1c hW1pos hR Xf
  -- the five functions of the field of the level `j`
  obtain ⟨g₁, hg₁⟩ : ∃ g : (Link4D (scaleBox4D j Nc) → G) → ℝ,
      g = fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ A U * B U) Xf := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g : (Link4D (scaleBox4D j Nc) → G) → ℝ,
      g = fun Xf ↦ levelStep s aSeq β₀ Nc r j A Xf * levelStep s aSeq β₀ Nc r j B Xf :=
    ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ g : (Link4D (scaleBox4D j Nc) → G) → ℝ,
      g = fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ P U * Q U) Xf -
        levelStep s aSeq β₀ Nc r j P Xf * levelStep s aSeq β₀ Nc r j Q Xf := ⟨_, rfl⟩
  obtain ⟨v₁, hv₁⟩ : ∃ g : (Link4D (scaleBox4D j Nc) → G) → ℝ,
      g = fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ |A U - P U|) Xf := ⟨_, rfl⟩
  obtain ⟨v₂, hv₂⟩ : ∃ g : (Link4D (scaleBox4D j Nc) → G) → ℝ,
      g = fun Xf ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ |B U - Q U|) Xf := ⟨_, rfl⟩
  have hg₁X : ∀ Xf, g₁ Xf = levelStep s aSeq β₀ Nc r j (fun U ↦ A U * B U) Xf := fun Xf ↦ by
    rw [hg₁]
  have hg₂X : ∀ Xf, g₂ Xf =
      levelStep s aSeq β₀ Nc r j A Xf * levelStep s aSeq β₀ Nc r j B Xf := fun Xf ↦ by
    rw [hg₂]
  have hc₁X : ∀ Xf, c₁ Xf = levelStep s aSeq β₀ Nc r j (fun U ↦ P U * Q U) Xf -
      levelStep s aSeq β₀ Nc r j P Xf * levelStep s aSeq β₀ Nc r j Q Xf := fun Xf ↦ by
    rw [hc₁]
  have hv₁X : ∀ Xf, v₁ Xf = levelStep s aSeq β₀ Nc r j (fun U ↦ |A U - P U|) Xf :=
    fun Xf ↦ by
      rw [hv₁]
  have hv₂X : ∀ Xf, v₂ Xf = levelStep s aSeq β₀ Nc r j (fun U ↦ |B U - Q U|) Xf :=
    fun Xf ↦ by
      rw [hv₂]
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
  have hv₁c : Continuous v₁ := by
    rw [hv₁]
    exact continuous_levelStep hs hs_conj aSeq β₀ Nc r j (hA.sub hP).abs
  have hv₂c : Continuous v₂ := by
    rw [hv₂]
    exact continuous_levelStep hs hs_conj aSeq β₀ Nc r j (hB.sub hQ).abs
  -- the remainder and its bound
  obtain ⟨d, hd⟩ : ∃ g : (Link4D (scaleBox4D j Nc) → G) → ℝ,
      g = fun Xf ↦ g₁ Xf - g₂ Xf - c₁ Xf := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ g : (Link4D (scaleBox4D j Nc) → G) → ℝ,
      g = fun Xf ↦ 2 * CB * v₁ Xf + 2 * CP * v₂ Xf := ⟨_, rfl⟩
  have hdX : ∀ Xf, d Xf = g₁ Xf - g₂ Xf - c₁ Xf := fun Xf ↦ by
    rw [hd]
  have hvX : ∀ Xf, v Xf = 2 * CB * v₁ Xf + 2 * CP * v₂ Xf := fun Xf ↦ by
    rw [hv]
  have hdc : Continuous d := by
    rw [hd]
    exact (hg₁c.sub hg₂c).sub hc₁c
  have hvc : Continuous v := by
    rw [hv]
    exact (continuous_const.mul hv₁c).add (continuous_const.mul hv₂c)
  have hdv : ∀ Xf, |d Xf| ≤ v Xf := fun Xf ↦ by
    rw [hdX Xf, hvX Xf, hg₁X Xf, hg₂X Xf, hc₁X Xf, hv₁X Xf, hv₂X Xf]
    exact abs_weightCondFluctExpect_cov_sub_le G hs (aSeq j) hW1c hW1pos hA.measurable
      hB.measurable hP.measurable hQ.measurable hAb hBb hPb hQb Xf
  -- the covariance of the two local functions off the exceptional set and everywhere
  have hoff : ∀ Xf, Xf ∉ E → |c₁ Xf| ≤ (Real.exp (2 * δ) - 1) * (CP * CQ) := fun Xf hXf ↦ by
    have h : |levelStep s aSeq β₀ Nc r j (fun U ↦ P U * Q U) Xf -
          levelStep s aSeq β₀ Nc r j P Xf * levelStep s aSeq β₀ Nc r j Q Xf| ≤
        (Real.exp (2 * δ) - 1) *
          (levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) Xf *
            levelStep s aSeq β₀ Nc r j (fun U ↦ |Q U|) Xf) :=
      (hrel Xf hXf).abs_cov_step_le hs hW1c hW1pos hδ hP.measurable hPb hP_reads
        hQ.measurable hQb hQ_off
    have hp1 : |levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) Xf| ≤ CP :=
      hLabs hP.abs.measurable hPabs Xf
    have hq1 : |levelStep s aSeq β₀ Nc r j (fun U ↦ |Q U|) Xf| ≤ CQ :=
      hLabs hQ.abs.measurable hQabs Xf
    have hq0 : 0 ≤ levelStep s aSeq β₀ Nc r j (fun U ↦ |Q U|) Xf :=
      hLnn (fun U ↦ abs_nonneg _) Xf
    have hprod : levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) Xf *
        levelStep s aSeq β₀ Nc r j (fun U ↦ |Q U|) Xf ≤ CP * CQ :=
      mul_le_mul ((le_abs_self _).trans hp1) ((le_abs_self _).trans hq1) hq0 hP0
    rw [hc₁X Xf]
    exact h.trans (mul_le_mul_of_nonneg_left hprod (by linarith))
  have hall : ∀ Xf, |c₁ Xf| ≤ 2 * (CP * CQ) := fun Xf ↦ by
    have h1 : |levelStep s aSeq β₀ Nc r j (fun U ↦ P U * Q U) Xf| ≤ CP * CQ :=
      hLabs (hP.mul hQ).measurable hPQb Xf
    have h2 : |levelStep s aSeq β₀ Nc r j P Xf| ≤ CP := hLabs hP.measurable hPb Xf
    have h3 : |levelStep s aSeq β₀ Nc r j Q Xf| ≤ CQ := hLabs hQ.measurable hQb Xf
    have h4 : |levelStep s aSeq β₀ Nc r j P Xf * levelStep s aSeq β₀ Nc r j Q Xf| ≤
        CP * CQ := by
      rw [abs_mul]
      exact mul_le_mul h2 h3 (abs_nonneg _) hP0
    have h5 : |levelStep s aSeq β₀ Nc r j (fun U ↦ P U * Q U) Xf -
        levelStep s aSeq β₀ Nc r j P Xf * levelStep s aSeq β₀ Nc r j Q Xf| ≤
        |levelStep s aSeq β₀ Nc r j (fun U ↦ P U * Q U) Xf| +
          |levelStep s aSeq β₀ Nc r j P Xf * levelStep s aSeq β₀ Nc r j Q Xf| :=
      abs_sub _ _
    rw [hc₁X Xf]
    linarith
  -- the mean of the level of the local covariance
  have hA₀ : 0 ≤ (Real.exp (2 * δ) - 1) * (CP * CQ) := mul_nonneg (by linarith) hPQ0
  have h7 : |levelMean s aSeq β₀ Nc r j c₁| ≤
      (Real.exp (2 * δ) - 1) * (CP * CQ) +
        2 * (CP * CQ) * levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ)) := by
    unfold levelMean
    exact density_mean_abs_le_of_exception (linkHaar4D G (scaleBox4D j Nc))
      (fun Xf ↦ (hWpos Xf).le) (integrable_continuous_linkHaar4D G hWc)
      (integrable_continuous_linkHaar4D G (hWc.mul hc₁c)) hE hA₀ hoff hall
  -- the mean of the level of the remainder
  have hvd1 : ∀ Xf, 0 ≤ v Xf - d Xf := fun Xf ↦ by
    have h := (abs_le.mp (hdv Xf)).2
    linarith
  have hvd2 : ∀ Xf, 0 ≤ v Xf + d Xf := fun Xf ↦ by
    have h := (abs_le.mp (hdv Xf)).1
    linarith
  have h5 : |levelMean s aSeq β₀ Nc r j d| ≤ levelMean s aSeq β₀ Nc r j v := by
    have hp := levelMean_nonneg hs hs_conj aSeq β₀ Nc r j hvd1
    have hm := levelMean_nonneg hs hs_conj aSeq β₀ Nc r j hvd2
    rw [levelMean_sub hs hs_conj aSeq β₀ Nc r j hvc hdc] at hp
    rw [levelMean_add hs hs_conj aSeq β₀ Nc r j hvc hdc] at hm
    rw [abs_le]
    constructor
    · linarith
    · linarith
  have hL2 : levelMean s aSeq β₀ Nc r j v =
      2 * CB * levelMean s aSeq β₀ Nc r j v₁ + 2 * CP * levelMean s aSeq β₀ Nc r j v₂ := by
    have h := levelMean_add hs hs_conj aSeq β₀ Nc r j
      (g₁ := fun Xf ↦ 2 * CB * v₁ Xf) (g₂ := fun Xf ↦ 2 * CP * v₂ Xf)
      (continuous_const.mul hv₁c) (continuous_const.mul hv₂c)
    rw [levelMean_const_mul s aSeq β₀ Nc r j (2 * CB) v₁,
      levelMean_const_mul s aSeq β₀ Nc r j (2 * CP) v₂] at h
    rw [hv]
    exact h
  -- the split of the mean of the level
  have hL1 : levelMean s aSeq β₀ Nc r j g₁ - levelMean s aSeq β₀ Nc r j g₂ =
      levelMean s aSeq β₀ Nc r j c₁ + levelMean s aSeq β₀ Nc r j d := by
    have es : (fun Xf ↦ c₁ Xf + d Xf) = fun Xf ↦ g₁ Xf - g₂ Xf := by
      funext Xf
      rw [hdX Xf]
      ring
    have h := levelMean_add hs hs_conj aSeq β₀ Nc r j hc₁c hdc
    rw [es, levelMean_sub hs hs_conj aSeq β₀ Nc r j hg₁c hg₂c] at h
    exact h
  -- the four means of the statement in the letters above
  have e₁ : levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ A U * B U) =
      levelMean s aSeq β₀ Nc r j g₁ := by
    rw [hg₁]
    exact levelMean_succ hs hs_conj aSeq β₀ Nc hj (hA.mul hB)
  have e₂ : levelMean s aSeq β₀ Nc r j (fun Xf ↦ levelStep s aSeq β₀ Nc r j A Xf *
      levelStep s aSeq β₀ Nc r j B Xf) = levelMean s aSeq β₀ Nc r j g₂ := by
    rw [hg₂]
  have e₃ : levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ |A U - P U|) =
      levelMean s aSeq β₀ Nc r j v₁ := by
    rw [hv₁]
    exact levelMean_succ hs hs_conj aSeq β₀ Nc hj (hA.sub hP).abs
  have e₄ : levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ |B U - Q U|) =
      levelMean s aSeq β₀ Nc r j v₂ := by
    rw [hv₂]
    exact levelMean_succ hs hs_conj aSeq β₀ Nc hj (hB.sub hQ).abs
  rw [e₁, e₂, e₃, e₄, hL1]
  rw [hL2] at h5
  have h8 : |levelMean s aSeq β₀ Nc r j c₁ + levelMean s aSeq β₀ Nc r j d| ≤
      |levelMean s aSeq β₀ Nc r j c₁| + |levelMean s aSeq β₀ Nc r j d| := abs_add_le _ _
  linarith

/-- **(5) `abs_levelCov_le_of_relativeW_off_exception`.** THE COVARIANCE OF A LEVEL: for `j < r`
    and continuous `H`, `F` of the finest field whose blocks at the level `j + 1` are bounded by
    `CA` and `CB`, a continuous `P` with `|P| ≤ CP` that reads the tree gauge on a region, a
    continuous `Q` with `|Q| ≤ CQ` constant along the links of a set `T`, and a measurable set
    `E` of fields of the level `j` off which the step from the level `j + 1` has the relative
    mixing `RelativeW` with the number `δ`:
    `|levelCov H F j| ≤ (exp (2 δ) - 1) CP CQ + 2 CP CQ levelMean j (1_E) +
      2 CB levelMean (j + 1) |towerBlock H (j + 1) - P| +
        2 CP levelMean (j + 1) |towerBlock F (j + 1) - Q|`. -/
theorem abs_levelCov_le_of_relativeW_off_exception
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {H F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) (hF : Continuous F)
    {P Q : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    {CA CB CP CQ : ℝ} (hAb : ∀ U, |towerBlock s aSeq β₀ Nc r H (j + 1) U| ≤ CA)
    (hBb : ∀ U, |towerBlock s aSeq β₀ Nc r F (j + 1) U| ≤ CB)
    (hPb : ∀ U, |P U| ≤ CP) (hQb : ∀ U, |Q U| ≤ CQ)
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
      (Real.exp (2 * δ) - 1) * (CP * CQ) +
          2 * (CP * CQ) * levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ)) +
        2 * CB * levelMean s aSeq β₀ Nc r (j + 1)
          (fun U ↦ |towerBlock s aSeq β₀ Nc r H (j + 1) U - P U|) +
      2 * CP * levelMean s aSeq β₀ Nc r (j + 1)
        (fun U ↦ |towerBlock s aSeq β₀ Nc r F (j + 1) U - Q U|) := by
  have hA := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH (j + 1) hj
  have hB := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hF (j + 1) hj
  have h := abs_levelMean_step_cov_le_of_relativeW_off_exception hs hs_conj aSeq β₀ Nc hj hNf
    hA hB hP hQ hAb hBb hPb hQb Λ_F T hδ hE hrel hP_reads hQ_off
  rw [levelCov_eq_sub hs hs_conj aSeq β₀ Nc hj hH hF, towerBlock_step s aSeq β₀ Nc hj H,
    towerBlock_step s aSeq β₀ Nc hj F]
  exact h

end

end Aperanton.CovarianceOfALevelFromTheRelativeMixingOfItsStepOffAnExceptionalSet4D
