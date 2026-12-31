/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondMomentDistanceOfABlockOneLevelDownToItsHaarMeanOverTheChangedLinks4D
import Aperanton.SmoothingAndConservationOfIntegrableWilsonSources4D

/-!
# The block of a function of the outside at every level, up to a relative error, as a function
# constant along the links of a hole

Namespace
`Aperanton.BlockOfAFunctionOfTheOutsideAtEveryLevelUpToARelativeErrorConstantAlongAHole4D`.

## What it proves

`levelMean`, `levelStep`, `towerBlock` are the letters of root 2589. `RelativeW` (root 2624) is
the relative mixing of a step between the functions that read the tree gauge on a region and
the functions constant along a set of links.

1. THE MEAN OF ONE STEP OF A BOUNDED MEASURABLE FUNCTION. `levelStep_add_of_measurable`,
   `levelStep_sub_of_measurable`, `levelStep_mono_of_measurable`,
   `abs_levelStep_le_levelStep_abs` (`|levelStep f| ≤ levelStep |f|`),
   `continuous_levelStep_of_measurable` (the one-step mean of a bounded measurable function is
   continuous in the field of the lower level), `levelMean_succ_of_measurable` (for `j < r`
   the mean at the level `j + 1` of a bounded measurable `f` is the mean at the level `j` of its
   one-step mean), `levelMean_zero`.
2. THE BLOCKS. `abs_towerBlock_le_towerBlock_abs`: for a continuous `H` of the finest field
   and every level `k ≤ r`, `|towerBlock H k| ≤ towerBlock |H| k` pointwise.
   `abs_towerBlock_le_of_abs_le`: a bound of `|H|` is a bound of every block of `H`.
3. THE CHAIN OF THE HOLES. `exists_function_constant_along_the_hole`: for each level `i ≤ r`
   let `T i` be a set of links of the level `i` (the hole of the level), and for `i < r` let
   `ΛF i` be a region of the level `i` that holds the two sites of every link of `T i`, `E i` a
   measurable set of fields of the level `i` and `δ i ≥ 0` a number, with the relative mixing
   `RelativeW` of the step from the level `i + 1`, between the region `ΛF i` and the set
   `T (i + 1)`, with the number `δ i`, at every field of the level `i` off `E i`. Let `H` be
   continuous of the finest field, `|H| ≤ Hb`, constant along the links of `T r`. Then at every
   level `i ≤ r` there are a continuous `Q` with `|Q| ≤ Hb`, constant along the links of `T i`,
   and a measurable bounded `η ≥ 0` with
   `|towerBlock H i - Q| ≤ (exp (2 Σ_(i ≤ l < r) δ l) - 1) towerBlock |H| i + 2 Hb η` pointwise
   and `levelMean i η ≤ exp (2 Σ_(i ≤ l < r) δ l) Σ_(i ≤ l < r) levelMean l 1_(E l)`.
   THE ERROR IS RELATIVE TO THE BLOCK OF `|H|`: it is carried by the weight of the level and
   not by a bound of `H`.

## From which hypotheses

A continuous class function; statement 3: the relative mixing of every step off a set of
fields of its lower level (the conclusion of `relativeW_of_annulus`, root 2624, at the fields
where the annulus of the level is clean), and the holes nested as stated: `T (i + 1)` is the
set of the mixing of the step `i`, and `T i` lies in its region.

## The row in the library

Root 2637 holds the step: at a coarse field with the relative mixing, the Haar mean over the
links of a region of the mean of one step of a function `K` constant along the set is within
`(exp (2 δ) - 1) m |K|` of that mean. Root 2649 carries it to second moments under the law of
the level, with the term `2 CP sqrt w` of the exceptional set, for one level. Root 2638 takes
the distance of the block of the level to a function constant along the set in second moments.
Here the step is carried along ALL the levels above `i`, pointwise, and the function `Q` at
the level `i` is built from `H` by the Haar means over the holes; the bound keeps the relative
form at every level. Searched on 2026-12-25 with `hand_20261210b/tools/allsearch/sg.mjs` by
the conclusion: no statement of a Lean file bounds `towerBlock H i - Q` pointwise by a
multiple of `towerBlock |H| i`.

## The constants at the values the hypotheses force

With `Σ_(i ≤ l < r) δ l ≤ 1/4` the factor `exp (2 Σ δ) - 1` is at most `4 Σ δ` and the factor
of the exceptional sets is at most `2`: the relative error at the level `i` is at most four
times the sum of the mixing numbers of the levels above it, and the exceptional term is at
most `4 Hb` times a function whose mean is the sum of the weights of the exceptional sets.

## The controls

At `i = r` the sums are empty, `Q = H`, `η = 0` and the bound reads `0 ≤ 0`. With every
`δ l = 0` and every `E l` empty the bound reads `towerBlock H i = Q`: under exact independence
the block of `H` is constant along the hole of the level. For `H = 1` every block is `1`,
`Q = 1`, and the bound reads `0 ≤ (exp (2 Σ δ) - 1) + 2 η`.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374): the pairing of the cell field with
a function `H` of the links outside a ball is the sum over the levels of the covariances of
the blocks (root 2589). At the level `j` the covariance of the block of the cell field with
the function `Q` of statement 3 is bounded by the relative mixing of the step (root 2624), and
the covariance with the difference `towerBlock H (j + 1) - Q` by statement 3: both are means of
a weight times the block of `|H|`, the form in which the moments of the annulus mean take a
weight at each level.

## The names it supplies

`levelMean_zero`; `levelStep_add_of_measurable`; `levelStep_sub_of_measurable`;
`levelStep_mono_of_measurable`; `abs_levelStep_le_levelStep_abs`;
`continuous_levelStep_of_measurable`; `levelMean_succ_of_measurable`;
`abs_towerBlock_le_towerBlock_abs`; `abs_towerBlock_le_of_abs_le`;
`exists_function_constant_along_the_hole`.

## Domain of the theorems

Every compact second countable Hausdorff group with a continuous class function, every
sharpness sequence and coupling, every ladder of block steps and every level.

Entered on the fast path of 2026-12-22; its probe and its forged claim follow in a records
commit.
-/

set_option autoImplicit false

namespace Aperanton.BlockOfAFunctionOfTheOutsideAtEveryLevelUpToARelativeErrorConstantAlongAHole4D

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
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
open Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.CovarianceOfALevelInSecondMomentsFromTheRelativeMixingOfItsStep4D

open Aperanton.CovarianceOfALevelFromTheRelativeMixingOfItsStepOffAnExceptionalSet4D
  (abs_weightCondFluctExpect_le_of_abs_le weightCondFluctExpect_nonneg_of_nonneg)
open Aperanton.SmoothingAndConservationOfIntegrableWilsonSources4D
  (smooth_step step_mass_of_integrable)
open Aperanton.CovarianceOfALevelOfAPairingIsBilinearAndPositiveAndItsSumOverTheLevels4D
  (levelStep_const_mul levelMean_const_mul levelMean_nonneg density_mean_add)
open Aperanton.SecondMomentDistanceOfABlockOneLevelDownToItsHaarMeanOverTheChangedLinks4D
  (continuous_haarMean_levelStep abs_haarMean_levelStep_le)
open Aperanton.MeanOfOneStepUnderAChangeOfTheCoarseFieldOnEitherSideAndItsHaarMean4D
  (abs_insideMean_weightCondFluctExpect_sub_le)
open Aperanton.RegionConditionalExpectation4D (regionCondExpect regionCondExpect_congr_exterior)
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks_of_neg)

/-! ## Section 1. The mean of one step of a bounded measurable function -/

/-- The indicator of a set with the value `1` is bounded by `1` in absolute value. -/
private lemma abs_indicator_one_le {Ω : Type*} (A : Set Ω) (x : Ω) :
    |A.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
  by_cases h : x ∈ A
  · simp only [Set.indicator_of_mem h, abs_one, le_refl]
  · simp only [Set.indicator_of_notMem h, abs_zero, zero_le_one]

/-- **(1) `levelMean_zero`.** The mean of a level of the zero function is zero. -/
theorem levelMean_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r k : ℕ) :
    levelMean s aSeq β₀ Nc r k (fun _ ↦ (0 : ℝ)) = 0 := by
  simp only [levelMean, mul_zero, integral_zero, zero_div]

/-- **(1) `levelStep_add_of_measurable`.** The mean of one step of a sum of two bounded
    measurable functions is the sum of the means. -/
theorem levelStep_add_of_measurable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r j : ℕ) {f g : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}
    (hf : Measurable f) (hg : Measurable g) {Cf Cg : ℝ} (hfb : ∀ U, |f U| ≤ Cf)
    (hgb : ∀ U, |g U| ≤ Cg) (X : Link4D (scaleBox4D j Nc) → G) :
    levelStep s aSeq β₀ Nc r j (fun U ↦ f U + g U) X =
      levelStep s aSeq β₀ Nc r j f X + levelStep s aSeq β₀ Nc r j g X := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  have h := integral_add
    (integrable_stepLaw_of_bounded G hs (aSeq j) hW1c hW1pos X hf hfb)
    (integrable_stepLaw_of_bounded G hs (aSeq j) hW1c hW1pos X hg hgb)
  rw [integral_stepLaw G hs (aSeq j) hW1c hW1pos X f,
    integral_stepLaw G hs (aSeq j) hW1c hW1pos X g,
    integral_stepLaw G hs (aSeq j) hW1c hW1pos X (fun U ↦ f U + g U)] at h
  exact h

/-- **(1) `levelStep_sub_of_measurable`.** The mean of one step of a difference of two bounded
    measurable functions is the difference of the means. -/
theorem levelStep_sub_of_measurable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r j : ℕ) {f g : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}
    (hf : Measurable f) (hg : Measurable g) {Cf Cg : ℝ} (hfb : ∀ U, |f U| ≤ Cf)
    (hgb : ∀ U, |g U| ≤ Cg) (X : Link4D (scaleBox4D j Nc) → G) :
    levelStep s aSeq β₀ Nc r j (fun U ↦ f U - g U) X =
      levelStep s aSeq β₀ Nc r j f X - levelStep s aSeq β₀ Nc r j g X := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  have h := integral_sub
    (integrable_stepLaw_of_bounded G hs (aSeq j) hW1c hW1pos X hf hfb)
    (integrable_stepLaw_of_bounded G hs (aSeq j) hW1c hW1pos X hg hgb)
  rw [integral_stepLaw G hs (aSeq j) hW1c hW1pos X f,
    integral_stepLaw G hs (aSeq j) hW1c hW1pos X g,
    integral_stepLaw G hs (aSeq j) hW1c hW1pos X (fun U ↦ f U - g U)] at h
  exact h

/-- **(1) `levelStep_mono_of_measurable`.** The mean of one step is monotone on bounded
    measurable functions. -/
theorem levelStep_mono_of_measurable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r j : ℕ) {f g : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}
    (hf : Measurable f) (hg : Measurable g) {Cf Cg : ℝ} (hfb : ∀ U, |f U| ≤ Cf)
    (hgb : ∀ U, |g U| ≤ Cg) (hfg : ∀ U, f U ≤ g U) (X : Link4D (scaleBox4D j Nc) → G) :
    levelStep s aSeq β₀ Nc r j f X ≤ levelStep s aSeq β₀ Nc r j g X := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  have h := integral_mono
    (integrable_stepLaw_of_bounded G hs (aSeq j) hW1c hW1pos X hf hfb)
    (integrable_stepLaw_of_bounded G hs (aSeq j) hW1c hW1pos X hg hgb) hfg
  rw [integral_stepLaw G hs (aSeq j) hW1c hW1pos X f,
    integral_stepLaw G hs (aSeq j) hW1c hW1pos X g] at h
  exact h

/-- **(1) `abs_levelStep_le_levelStep_abs`.** The absolute value of the mean of one step is at
    most the mean of one step of the absolute value. -/
theorem abs_levelStep_le_levelStep_abs
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r j : ℕ) (f : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ)
    (X : Link4D (scaleBox4D j Nc) → G) :
    |levelStep s aSeq β₀ Nc r j f X| ≤ levelStep s aSeq β₀ Nc r j (fun U ↦ |f U|) X := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  have h := abs_integral_le_integral_abs
    (μ := stepLaw G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s (aSeq j)
      (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) X) (f := f)
  rw [integral_stepLaw G hs (aSeq j) hW1c hW1pos X f,
    integral_stepLaw G hs (aSeq j) hW1c hW1pos X (fun U ↦ |f U|)] at h
  exact h

/-- The weight of a level times a bounded measurable function is integrable. -/
private lemma integrable_weight_mul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ) {f : (Link4D (scaleBox4D k Nc) → G) → ℝ}
    (hf : Measurable f) {C : ℝ} (hfb : ∀ U, |f U| ≤ C) :
    Integrable (fun U ↦ towerLevelWeight G s aSeq β₀ Nc r k U * f U)
      (linkHaar4D G (scaleBox4D k Nc)) := by
  obtain ⟨hWc, _, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r k
  obtain ⟨C1, hC1⟩ := isCompact_univ.exists_bound_of_continuousOn hWc.continuousOn
  refine integrable_of_measurable_of_abs_le _ (hWc.measurable.mul hf) (C := C1 * C)
    (fun U ↦ ?_)
  have h1 : |towerLevelWeight G s aSeq β₀ Nc r k U| ≤ C1 := by
    simpa only [Real.norm_eq_abs] using hC1 U (Set.mem_univ U)
  calc |towerLevelWeight G s aSeq β₀ Nc r k U * f U|
      = |towerLevelWeight G s aSeq β₀ Nc r k U| * |f U| := abs_mul _ _
    _ ≤ C1 * C := mul_le_mul h1 (hfb U) (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- **(1) `continuous_levelStep_of_measurable`.** The mean of one step of a bounded measurable
    function is continuous in the field of the lower level. -/
theorem continuous_levelStep_of_measurable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r j : ℕ) {f : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}
    (hf : Measurable f) {C : ℝ} (hfb : ∀ U, |f U| ≤ C) :
    Continuous (fun X ↦ levelStep s aSeq β₀ Nc r j f X) := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  have hWf := integrable_weight_mul hs hs_conj aSeq β₀ Nc r (j + 1) hf hfb
  have hnum : Continuous (stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc)
      (Nc := scaleBox4D j Nc) s (aSeq j)
      (fun U ↦ towerLevelWeight G s aSeq β₀ Nc r (j + 1) U * f U)) :=
    smooth_step (M := scaleBox4D j Nc) hs (aSeq j) hWf
  exact hnum.div
    (continuous_stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) hs
      (aSeq j) hW1c)
    (fun X ↦ (stepStapledWeight_pos G hs (aSeq j) hW1c hW1pos X).ne')

/-- **(1) `levelMean_succ_of_measurable`.** ONE STEP FOR A BOUNDED MEASURABLE FUNCTION: for
    `j < r` the mean at the level `j + 1` of `f` is the mean at the level `j` of its one-step
    mean. -/
theorem levelMean_succ_of_measurable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    {f : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hf : Measurable f) {C : ℝ}
    (hfb : ∀ U, |f U| ≤ C) :
    levelMean s aSeq β₀ Nc r (j + 1) f =
      levelMean s aSeq β₀ Nc r j (fun X ↦ levelStep s aSeq β₀ Nc r j f X) := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  have hstep := towerLevelWeight_step G s aSeq β₀ Nc hj
  have hWf := integrable_weight_mul hs hs_conj aSeq β₀ Nc r (j + 1) hf hfb
  have hden : (∫ U : Link4D (scaleBox4D (j + 1) Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r (j + 1) U
        ∂(linkHaar4D G (scaleBox4D (j + 1) Nc))) =
      ∫ X : Link4D (scaleBox4D j Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r j X ∂(linkHaar4D G (scaleBox4D j Nc)) := by
    rw [hstep]
    exact (integral_stepStapledWeight G hs (aSeq j) hW1c).symm
  have hnum : (∫ U : Link4D (scaleBox4D (j + 1) Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r (j + 1) U * f U
        ∂(linkHaar4D G (scaleBox4D (j + 1) Nc))) =
      ∫ X : Link4D (scaleBox4D j Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r j X * levelStep s aSeq β₀ Nc r j f X
        ∂(linkHaar4D G (scaleBox4D j Nc)) := by
    refine (step_mass_of_integrable (M := scaleBox4D j Nc) hs (aSeq j) hWf).symm.trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    have hpos := stepStapledWeight_pos G (Nf := scaleBox4D (j + 1) Nc)
      (Nc := scaleBox4D j Nc) hs (aSeq j) hW1c hW1pos X
    have hWk : towerLevelWeight G s aSeq β₀ Nc r j X =
        stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s (aSeq j)
          (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) X := by
      rw [hstep]
    change stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s
        (aSeq j) (fun U ↦ towerLevelWeight G s aSeq β₀ Nc r (j + 1) U * f U) X =
      towerLevelWeight G s aSeq β₀ Nc r j X *
        (stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s
            (aSeq j) (fun U ↦ towerLevelWeight G s aSeq β₀ Nc r (j + 1) U * f U) X /
          stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s
            (aSeq j) (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) X)
    rw [hWk, mul_div_cancel₀ _ hpos.ne']
  exact congrArg₂ (fun a b : ℝ ↦ a / b) hnum hden

/-! ## Section 2. The blocks of a function and of its absolute value -/

/-- **(2) `abs_towerBlock_le_towerBlock_abs`.** JENSEN FOR THE BLOCKS: for a continuous `H` of
    the finest field and every level `k` with `k + d = r`, the absolute value of the block of
    `H` is at most the block of `|H|`. -/
theorem abs_towerBlock_le_towerBlock_abs
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) {H : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hH : Continuous H) :
    ∀ d k : ℕ, k + d = r → ∀ V : Link4D (scaleBox4D k Nc) → G,
      |towerBlock s aSeq β₀ Nc r H k V| ≤ towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) k V := by
  intro d
  induction d with
  | zero =>
    intro k hk
    obtain rfl : r = k := by omega
    intro V
    exact le_of_eq (by rw [towerBlock_top, towerBlock_top])
  | succ d ih =>
    intro k hk V
    have hkr : k < r := by omega
    have ih' := ih (k + 1) (by omega)
    have hBc := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH (k + 1) hkr
    have hB'c := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH.abs (k + 1) hkr
    obtain ⟨C1, hC1⟩ := isCompact_univ.exists_bound_of_continuousOn hBc.abs.continuousOn
    obtain ⟨C2, hC2⟩ := isCompact_univ.exists_bound_of_continuousOn hB'c.continuousOn
    have h1 := abs_levelStep_le_levelStep_abs hs hs_conj aSeq β₀ Nc r k
      (towerBlock s aSeq β₀ Nc r H (k + 1)) V
    have h2 := levelStep_mono_of_measurable hs hs_conj aSeq β₀ Nc r k hBc.abs.measurable
      hB'c.measurable (Cf := C1) (Cg := C2)
      (fun U ↦ by simpa only [Real.norm_eq_abs] using hC1 U (Set.mem_univ U))
      (fun U ↦ by simpa only [Real.norm_eq_abs] using hC2 U (Set.mem_univ U)) ih' V
    have e1 : towerBlock s aSeq β₀ Nc r H k V =
        levelStep s aSeq β₀ Nc r k (towerBlock s aSeq β₀ Nc r H (k + 1)) V :=
      congrFun (towerBlock_step s aSeq β₀ Nc hkr H) V
    have e2 : towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) k V =
        levelStep s aSeq β₀ Nc r k (towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) (k + 1)) V :=
      congrFun (towerBlock_step s aSeq β₀ Nc hkr (fun U ↦ |H U|)) V
    rw [e1, e2]
    exact h1.trans h2

/-- **(2) `abs_towerBlock_le_of_abs_le`.** A bound of `|H|` is a bound of every block of
    `H`. -/
theorem abs_towerBlock_le_of_abs_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) {H : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hH : Continuous H) {Hb : ℝ} (hHb : ∀ U, |H U| ≤ Hb) :
    ∀ d k : ℕ, k + d = r → ∀ V : Link4D (scaleBox4D k Nc) → G,
      |towerBlock s aSeq β₀ Nc r H k V| ≤ Hb := by
  intro d
  induction d with
  | zero =>
    intro k hk
    obtain rfl : r = k := by omega
    intro V
    rw [towerBlock_top]
    exact hHb V
  | succ d ih =>
    intro k hk V
    have hkr : k < r := by omega
    have ih' := ih (k + 1) (by omega)
    obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (k + 1)
    have hBc := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH (k + 1) hkr
    have e1 : towerBlock s aSeq β₀ Nc r H k V =
        levelStep s aSeq β₀ Nc r k (towerBlock s aSeq β₀ Nc r H (k + 1)) V :=
      congrFun (towerBlock_step s aSeq β₀ Nc hkr H) V
    rw [e1]
    exact abs_weightCondFluctExpect_le_of_abs_le G hs (aSeq k) hW1c hW1pos hBc.measurable
      ih' V

/-! ## Section 3. The chain of the holes -/

/-- **(3) `exists_function_constant_along_the_hole`.** THE BLOCK OF A FUNCTION OF THE OUTSIDE
    AT EVERY LEVEL IS, UP TO A RELATIVE ERROR, CONSTANT ALONG THE HOLE OF THE LEVEL. Under the
    relative mixing of every step `i < r` between the region `ΛF i` and the set `T (i + 1)`,
    with the number `δ i`, at the fields of the level `i` off `E i`, and with the links of
    `T i` inside `ΛF i`: for a continuous `H` of the finest field with `|H| ≤ Hb`, constant
    along the links of `T r`, at every level `i` with `i + d = r` there are a continuous `Q`
    with `|Q| ≤ Hb`, constant along the links of `T i`, and a measurable bounded `η ≥ 0` whose
    mean at the level `i` is at most `exp (2 Σ δ)` times the sum of the weights of the sets
    `E l`, `i ≤ l < r`, with
    `|towerBlock H i - Q| ≤ (exp (2 Σ δ) - 1) towerBlock |H| i + 2 Hb η` pointwise. -/
theorem exists_function_constant_along_the_hole
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {T : (i : ℕ) → Link4D (scaleBox4D i Nc) → Prop} [∀ i, DecidablePred (T i)]
    {ΛF : (i : ℕ) → Finset (Site4D (scaleBox4D i Nc))}
    {E : (i : ℕ) → Set (Link4D (scaleBox4D i Nc) → G)} {δ : ℕ → ℝ}
    (hT : ∀ i, i < r → ∀ ℓ : Link4D (scaleBox4D i Nc), T i ℓ →
      ℓ.1 ∈ ΛF i ∧ shiftSite4D ℓ.1 ℓ.2 ∈ ΛF i)
    (hδ : ∀ i, i < r → 0 ≤ δ i) (hE : ∀ i, i < r → MeasurableSet (E i))
    (hrel : ∀ i, i < r → ∀ V : Link4D (scaleBox4D i Nc) → G, V ∉ E i →
      RelativeW G (Nc := scaleBox4D i Nc) (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) s
        (aSeq i) (towerLevelWeight G s aSeq β₀ Nc r (i + 1)) (ΛF i) (T (i + 1)) (δ i) V)
    {H : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) {Hb : ℝ}
    (hHb : ∀ U, |H U| ≤ Hb)
    (hH_off : ∀ (U : Link4D (scaleBox4D r Nc) → G) (u : Subtype (T r) → G),
      H (patchLinks (T r) u U) = H U) :
    ∀ d i : ℕ, i + d = r →
      ∃ Q : (Link4D (scaleBox4D i Nc) → G) → ℝ, Continuous Q ∧ (∀ V, |Q V| ≤ Hb) ∧
        (∀ (V : Link4D (scaleBox4D i Nc) → G) (u : Subtype (T i) → G),
          Q (patchLinks (T i) u V) = Q V) ∧
        ∃ η : (Link4D (scaleBox4D i Nc) → G) → ℝ, Measurable η ∧ (∀ V, 0 ≤ η V) ∧
          (∃ C : ℝ, ∀ V, η V ≤ C) ∧
          levelMean s aSeq β₀ Nc r i η ≤
            Real.exp (2 * ∑ l ∈ Finset.Ico i r, δ l) *
              ∑ l ∈ Finset.Ico i r,
                levelMean s aSeq β₀ Nc r l ((E l).indicator fun _ ↦ (1 : ℝ)) ∧
          ∀ V, |towerBlock s aSeq β₀ Nc r H i V - Q V| ≤
            (Real.exp (2 * ∑ l ∈ Finset.Ico i r, δ l) - 1) *
                towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V + 2 * Hb * η V := by
  have hHb0 : 0 ≤ Hb := (abs_nonneg _).trans (hHb fun _ ↦ 1)
  intro d
  induction d with
  | zero =>
    intro i hi
    obtain rfl : r = i := by omega
    refine ⟨H, hH, hHb, hH_off, fun _ ↦ 0, measurable_const, fun _ ↦ le_rfl,
      ⟨0, fun _ ↦ le_rfl⟩, ?_, fun V ↦ ?_⟩
    · simp only [levelMean_zero, Finset.Ico_self, Finset.sum_empty, mul_zero, le_refl]
    · rw [towerBlock_top, towerBlock_top]
      simp only [sub_self, abs_zero, Finset.Ico_self, Finset.sum_empty, mul_zero,
        Real.exp_zero, zero_mul, add_zero, le_refl]
  | succ d ih =>
    intro i hi
    have hir : i < r := by omega
    obtain ⟨Q₁, hQ₁c, hQ₁b, hQ₁off, η₁, hη₁m, hη₁0, ⟨C₁, hη₁C⟩, hη₁mean, hQ₁⟩ :=
      ih (i + 1) (by omega)
    obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (i + 1)
    obtain ⟨hW0c, _, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r i
    -- the numbers of the step
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (2 * δ i) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.exp (2 * ∑ l ∈ Finset.Ico (i + 1) r, δ l) := ⟨_, rfl⟩
    have hx1 : 1 ≤ x := by
      rw [hx]
      exact Real.one_le_exp (mul_nonneg zero_le_two (hδ i hir))
    have hy1 : 1 ≤ y := by
      rw [hy]
      exact Real.one_le_exp (mul_nonneg zero_le_two
        (Finset.sum_nonneg fun l hl ↦ hδ l (Finset.mem_Ico.mp hl).2))
    have hxy : Real.exp (2 * ∑ l ∈ Finset.Ico i r, δ l) = x * y := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hir δ, mul_add, Real.exp_add, hx, hy]
    have hxy1 : 1 ≤ x * y := one_le_mul_of_one_le_of_one_le hx1 hy1
    -- the blocks one level up
    have hH'c : Continuous (fun U : Link4D (scaleBox4D r Nc) → G ↦ |H U|) := hH.abs
    have hH'b : ∀ U, |(fun U : Link4D (scaleBox4D r Nc) → G ↦ |H U|) U| ≤ Hb := fun U ↦
      (abs_abs (H U)).le.trans (hHb U)
    have hBc := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH (i + 1) hir
    have hB'c := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH'c (i + 1) hir
    have hBb := abs_towerBlock_le_of_abs_le hs hs_conj aSeq β₀ Nc r hH hHb d (i + 1)
      (by omega)
    have hB'b := abs_towerBlock_le_of_abs_le hs hs_conj aSeq β₀ Nc r hH'c hH'b d (i + 1)
      (by omega)
    have hJ := abs_towerBlock_le_towerBlock_abs hs hs_conj aSeq β₀ Nc r hH d (i + 1)
      (by omega)
    have hB'0 : ∀ U, 0 ≤ towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) (i + 1) U := fun U ↦
      (abs_nonneg _).trans (hJ U)
    have hη₁b : ∀ U, |η₁ U| ≤ C₁ := fun U ↦ abs_le.mpr
      ⟨(neg_nonpos.mpr ((hη₁0 U).trans (hη₁C U))).trans (hη₁0 U), hη₁C U⟩
    -- the error function one level up
    obtain ⟨D₁, hD₁⟩ : ∃ D₁ : (Link4D (scaleBox4D (i + 1) Nc) → G) → ℝ,
        D₁ = fun U ↦ (y - 1) * towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) (i + 1) U +
          2 * Hb * η₁ U := ⟨_, rfl⟩
    have hD₁app : ∀ U, D₁ U = (y - 1) * towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) (i + 1) U +
        2 * Hb * η₁ U := fun U ↦ by rw [hD₁]
    have hD₁m : Measurable D₁ := by
      rw [hD₁]
      exact (hB'c.measurable.const_mul (y - 1)).add (hη₁m.const_mul (2 * Hb))
    have hD₁0 : ∀ U, 0 ≤ D₁ U := fun U ↦ by
      rw [hD₁app U]
      exact add_nonneg (mul_nonneg (by linarith) (hB'0 U))
        (mul_nonneg (mul_nonneg zero_le_two hHb0) (hη₁0 U))
    have hD₁b : ∀ U, |D₁ U| ≤ (y - 1) * Hb + 2 * Hb * C₁ := fun U ↦ by
      rw [abs_of_nonneg (hD₁0 U), hD₁app U]
      have h1 := (le_abs_self _).trans (hB'b U)
      have h2 : (y - 1) * towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) (i + 1) U ≤
          (y - 1) * Hb := mul_le_mul_of_nonneg_left h1 (by linarith)
      have h3 : 2 * Hb * η₁ U ≤ 2 * Hb * C₁ :=
        mul_le_mul_of_nonneg_left (hη₁C U) (mul_nonneg zero_le_two hHb0)
      linarith
    have hQ₁D : ∀ U, |towerBlock s aSeq β₀ Nc r H (i + 1) U - Q₁ U| ≤ D₁ U := fun U ↦ by
      rw [hD₁app U, hy]
      exact hQ₁ U
    -- the new function, the Haar mean over the hole of the one-step mean
    obtain ⟨Q, hQ⟩ : ∃ Q : (Link4D (scaleBox4D i Nc) → G) → ℝ,
        Q = fun V ↦ regionCondExpect G s 0 (T i)
          (fun V' ↦ levelStep s aSeq β₀ Nc r i Q₁ V') V := ⟨_, rfl⟩
    have hQapp : ∀ V, Q V = regionCondExpect G s 0 (T i)
        (fun V' ↦ levelStep s aSeq β₀ Nc r i Q₁ V') V := fun V ↦ by rw [hQ]
    have hQc : Continuous Q := by
      rw [hQ]
      exact continuous_haarMean_levelStep hs hs_conj aSeq β₀ Nc r i hQ₁c (T i)
    have hQb : ∀ V, |Q V| ≤ Hb := fun V ↦ by
      rw [hQapp V]
      exact abs_haarMean_levelStep_le hs hs_conj aSeq β₀ Nc r i hQ₁c hQ₁b (T i) V
    have hQoff : ∀ (V : Link4D (scaleBox4D i Nc) → G) (u : Subtype (T i) → G),
        Q (patchLinks (T i) u V) = Q V := fun V u ↦ by
      rw [hQapp V, hQapp (patchLinks (T i) u V)]
      exact regionCondExpect_congr_exterior G s 0 (T i)
        (fun V' ↦ levelStep s aSeq β₀ Nc r i Q₁ V')
        (fun e he ↦ patchLinks_of_neg (T i) u V he)
    -- the new exceptional function
    have hmη₁c := continuous_levelStep_of_measurable hs hs_conj aSeq β₀ Nc r i hη₁m hη₁b
    obtain ⟨η, hη⟩ : ∃ η : (Link4D (scaleBox4D i Nc) → G) → ℝ,
        η = fun V ↦ (E i).indicator (fun _ ↦ (1 : ℝ)) V +
          x * levelStep s aSeq β₀ Nc r i η₁ V := ⟨_, rfl⟩
    have hηapp : ∀ V, η V = (E i).indicator (fun _ ↦ (1 : ℝ)) V +
        x * levelStep s aSeq β₀ Nc r i η₁ V := fun V ↦ by rw [hη]
    have hmη₁0 : ∀ V, 0 ≤ levelStep s aSeq β₀ Nc r i η₁ V := fun V ↦
      weightCondFluctExpect_nonneg_of_nonneg G hs (aSeq i) hW1c hW1pos hη₁0 V
    have hmη₁C : ∀ V, levelStep s aSeq β₀ Nc r i η₁ V ≤ C₁ := fun V ↦
      (abs_le.mp (abs_weightCondFluctExpect_le_of_abs_le G hs (aSeq i) hW1c hW1pos hη₁m
        hη₁b V)).2
    have hηm : Measurable η := by
      rw [hη]
      exact (measurable_const.indicator (hE i hir)).add (hmη₁c.measurable.const_mul x)
    have hη0 : ∀ V, 0 ≤ η V := fun V ↦ by
      rw [hηapp V]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) V)
        (mul_nonneg (by linarith) (hmη₁0 V))
    have hηC : ∀ V, η V ≤ 1 + x * C₁ := fun V ↦ by
      rw [hηapp V]
      have h1 := (abs_le.mp (abs_indicator_one_le (E i) V)).2
      have h2 := mul_le_mul_of_nonneg_left (hmη₁C V) (by linarith : (0 : ℝ) ≤ x)
      linarith
    -- the mean of the new exceptional function
    have hw0 : 0 ≤ levelMean s aSeq β₀ Nc r i ((E i).indicator fun _ ↦ (1 : ℝ)) :=
      levelMean_nonneg hs hs_conj aSeq β₀ Nc r i
        (fun V ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) V)
    have hW₁0 : 0 ≤ ∑ l ∈ Finset.Ico (i + 1) r,
        levelMean s aSeq β₀ Nc r l ((E l).indicator fun _ ↦ (1 : ℝ)) :=
      Finset.sum_nonneg fun l _ ↦ levelMean_nonneg hs hs_conj aSeq β₀ Nc r l
        (fun V ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) V)
    have hηmean : levelMean s aSeq β₀ Nc r i η ≤
        Real.exp (2 * ∑ l ∈ Finset.Ico i r, δ l) *
          ∑ l ∈ Finset.Ico i r,
            levelMean s aSeq β₀ Nc r l ((E l).indicator fun _ ↦ (1 : ℝ)) := by
      have hDP := integrable_weight_mul hs hs_conj aSeq β₀ Nc r i
        (measurable_const.indicator (hE i hir)) (abs_indicator_one_le (E i))
      have hDQ : Integrable (fun V ↦ towerLevelWeight G s aSeq β₀ Nc r i V *
          (x * levelStep s aSeq β₀ Nc r i η₁ V)) (linkHaar4D G (scaleBox4D i Nc)) :=
        integrable_continuous_linkHaar4D G (hW0c.mul (continuous_const.mul hmη₁c))
      have hadd : levelMean s aSeq β₀ Nc r i
            (fun V ↦ (E i).indicator (fun _ ↦ (1 : ℝ)) V +
              x * levelStep s aSeq β₀ Nc r i η₁ V) =
          levelMean s aSeq β₀ Nc r i ((E i).indicator fun _ ↦ (1 : ℝ)) +
            levelMean s aSeq β₀ Nc r i (fun V ↦ x * levelStep s aSeq β₀ Nc r i η₁ V) :=
        density_mean_add (linkHaar4D G (scaleBox4D i Nc)) hDP hDQ
      have hcm : levelMean s aSeq β₀ Nc r i (fun V ↦ x * levelStep s aSeq β₀ Nc r i η₁ V) =
          x * levelMean s aSeq β₀ Nc r i (fun V ↦ levelStep s aSeq β₀ Nc r i η₁ V) :=
        levelMean_const_mul s aSeq β₀ Nc r i x (fun V ↦ levelStep s aSeq β₀ Nc r i η₁ V)
      have hsucc := levelMean_succ_of_measurable hs hs_conj aSeq β₀ Nc hir hη₁m hη₁b
      have hsum : ∑ l ∈ Finset.Ico i r,
            levelMean s aSeq β₀ Nc r l ((E l).indicator fun _ ↦ (1 : ℝ)) =
          levelMean s aSeq β₀ Nc r i ((E i).indicator fun _ ↦ (1 : ℝ)) +
            ∑ l ∈ Finset.Ico (i + 1) r,
              levelMean s aSeq β₀ Nc r l ((E l).indicator fun _ ↦ (1 : ℝ)) :=
        Finset.sum_eq_sum_Ico_succ_bot hir
          (fun l ↦ levelMean s aSeq β₀ Nc r l ((E l).indicator fun _ ↦ (1 : ℝ)))
      rw [hη, hadd, hcm, ← hsucc, hxy, hsum]
      rw [← hy] at hη₁mean
      have h1 := mul_le_mul_of_nonneg_left hη₁mean (by linarith : (0 : ℝ) ≤ x)
      have h2 : levelMean s aSeq β₀ Nc r i ((E i).indicator fun _ ↦ (1 : ℝ)) ≤
          x * y * levelMean s aSeq β₀ Nc r i ((E i).indicator fun _ ↦ (1 : ℝ)) :=
        le_mul_of_one_le_left hw0 hxy1
      have e : x * y * (levelMean s aSeq β₀ Nc r i ((E i).indicator fun _ ↦ (1 : ℝ)) +
            ∑ l ∈ Finset.Ico (i + 1) r,
              levelMean s aSeq β₀ Nc r l ((E l).indicator fun _ ↦ (1 : ℝ))) =
          x * y * levelMean s aSeq β₀ Nc r i ((E i).indicator fun _ ↦ (1 : ℝ)) +
            x * (y * ∑ l ∈ Finset.Ico (i + 1) r,
              levelMean s aSeq β₀ Nc r l ((E l).indicator fun _ ↦ (1 : ℝ))) := by ring
      rw [e]
      linarith
    refine ⟨Q, hQc, hQb, hQoff, η, hηm, hη0, ⟨1 + x * C₁, hηC⟩, hηmean, fun V ↦ ?_⟩
    -- the pointwise bound at the level `i`
    have e1 : towerBlock s aSeq β₀ Nc r H i V =
        levelStep s aSeq β₀ Nc r i (towerBlock s aSeq β₀ Nc r H (i + 1)) V :=
      congrFun (towerBlock_step s aSeq β₀ Nc hir H) V
    have e2 : towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V =
        levelStep s aSeq β₀ Nc r i (towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) (i + 1)) V :=
      congrFun (towerBlock_step s aSeq β₀ Nc hir (fun U ↦ |H U|)) V
    have hb0 : 0 ≤ towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V := by
      rw [e2]
      exact weightCondFluctExpect_nonneg_of_nonneg G hs (aSeq i) hW1c hW1pos hB'0 V
    rw [hxy]
    by_cases hV : V ∈ E i
    · -- on the exceptional set the two functions are bounded by `Hb`
      have hBi : |towerBlock s aSeq β₀ Nc r H i V| ≤ Hb :=
        abs_towerBlock_le_of_abs_le hs hs_conj aSeq β₀ Nc r hH hHb (d + 1) i hi V
      have h1 : |towerBlock s aSeq β₀ Nc r H i V - Q V| ≤ Hb + Hb :=
        (abs_sub _ _).trans (add_le_add hBi (hQb V))
      have h2 : 0 ≤ (x * y - 1) * towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V :=
        mul_nonneg (by linarith) hb0
      have h3 : 1 ≤ η V := by
        rw [hηapp V]
        simp only [Set.indicator_of_mem hV]
        have := mul_nonneg (by linarith : (0 : ℝ) ≤ x) (hmη₁0 V)
        linarith
      have h4 : 2 * Hb * 1 ≤ 2 * Hb * η V :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg zero_le_two hHb0)
      linarith
    · -- off the exceptional set the step has its relative mixing
      have hmD : levelStep s aSeq β₀ Nc r i D₁ V =
          (y - 1) * towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V +
            2 * Hb * levelStep s aSeq β₀ Nc r i η₁ V := by
        have ha := levelStep_add_of_measurable hs hs_conj aSeq β₀ Nc r i
          (f := fun U ↦ (y - 1) * towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) (i + 1) U)
          (g := fun U ↦ 2 * Hb * η₁ U) (hB'c.measurable.const_mul (y - 1))
          (hη₁m.const_mul (2 * Hb)) (Cf := |y - 1| * Hb) (Cg := |2 * Hb| * C₁)
          (fun U ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hB'b U) (abs_nonneg _))
          (fun U ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hη₁b U) (abs_nonneg _)) V
        have hc1 := levelStep_const_mul s aSeq β₀ Nc r i (y - 1)
          (towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) (i + 1)) V
        have hc2 := levelStep_const_mul s aSeq β₀ Nc r i (2 * Hb) η₁ V
        rw [hD₁, ha, hc1, hc2, ← e2]
      have hS4 : |levelStep s aSeq β₀ Nc r i (towerBlock s aSeq β₀ Nc r H (i + 1)) V -
          levelStep s aSeq β₀ Nc r i Q₁ V| ≤ levelStep s aSeq β₀ Nc r i D₁ V := by
        have hsub := levelStep_sub_of_measurable hs hs_conj aSeq β₀ Nc r i hBc.measurable
          hQ₁c.measurable hBb hQ₁b V
        have habs := abs_levelStep_le_levelStep_abs hs hs_conj aSeq β₀ Nc r i
          (fun U ↦ towerBlock s aSeq β₀ Nc r H (i + 1) U - Q₁ U) V
        have hmono := levelStep_mono_of_measurable hs hs_conj aSeq β₀ Nc r i
          (f := fun U ↦ |towerBlock s aSeq β₀ Nc r H (i + 1) U - Q₁ U|) (g := D₁)
          (hBc.sub hQ₁c).abs.measurable hD₁m (Cf := Hb + Hb)
          (fun U ↦ (abs_abs _).le.trans
            ((abs_sub _ _).trans (add_le_add (hBb U) (hQ₁b U))))
          hD₁b hQ₁D V
        rw [← hsub]
        exact habs.trans hmono
      have hS5 : levelStep s aSeq β₀ Nc r i (fun U ↦ |Q₁ U|) V ≤
          towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V +
            levelStep s aSeq β₀ Nc r i D₁ V := by
        have hpt : ∀ U, |Q₁ U| ≤
            towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) (i + 1) U + D₁ U := fun U ↦ by
          have h1 : |Q₁ U| ≤ |towerBlock s aSeq β₀ Nc r H (i + 1) U| +
              |towerBlock s aSeq β₀ Nc r H (i + 1) U - Q₁ U| := by
            have h := abs_sub (towerBlock s aSeq β₀ Nc r H (i + 1) U)
              (towerBlock s aSeq β₀ Nc r H (i + 1) U - Q₁ U)
            rw [sub_sub_cancel] at h
            exact h
          linarith [hJ U, hQ₁D U]
        have hmono := levelStep_mono_of_measurable hs hs_conj aSeq β₀ Nc r i
          (f := fun U ↦ |Q₁ U|)
          (g := fun U ↦ towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) (i + 1) U + D₁ U)
          hQ₁c.abs.measurable (hB'c.measurable.add hD₁m) (Cf := Hb)
          (Cg := Hb + ((y - 1) * Hb + 2 * Hb * C₁))
          (fun U ↦ (abs_abs _).le.trans (hQ₁b U))
          (fun U ↦ (abs_add_le _ _).trans (add_le_add (hB'b U) (hD₁b U))) hpt V
        have hadd := levelStep_add_of_measurable hs hs_conj aSeq β₀ Nc r i hB'c.measurable
          hD₁m hB'b hD₁b V
        rw [hadd, ← e2] at hmono
        exact hmono
      have hS6 : |Q V - levelStep s aSeq β₀ Nc r i Q₁ V| ≤
          (x - 1) * levelStep s aSeq β₀ Nc r i (fun U ↦ |Q₁ U|) V := by
        rw [hQapp V, hx]
        exact abs_insideMean_weightCondFluctExpect_sub_le (Nc := scaleBox4D i Nc)
          (Nf := scaleBox4D (i + 1) Nc) (fun _ ↦ rfl) hs (aSeq i) hW1c hW1pos (hδ i hir)
          hQ₁c hQ₁b hQ₁off (T i) (hT i hir) V (hrel i hir V hV)
      have hηV : η V = x * levelStep s aSeq β₀ Nc r i η₁ V := by
        rw [hηapp V]
        simp only [Set.indicator_of_notMem hV, zero_add]
      have h1 : |towerBlock s aSeq β₀ Nc r H i V - Q V| ≤
          levelStep s aSeq β₀ Nc r i D₁ V +
            (x - 1) * (towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V +
              levelStep s aSeq β₀ Nc r i D₁ V) := by
        have ht : towerBlock s aSeq β₀ Nc r H i V - Q V =
            (levelStep s aSeq β₀ Nc r i (towerBlock s aSeq β₀ Nc r H (i + 1)) V -
              levelStep s aSeq β₀ Nc r i Q₁ V) -
            (Q V - levelStep s aSeq β₀ Nc r i Q₁ V) := by
          rw [e1]
          ring
        rw [ht]
        have h5 := mul_le_mul_of_nonneg_left hS5 (by linarith : (0 : ℝ) ≤ x - 1)
        exact (abs_sub _ _).trans (add_le_add hS4 (hS6.trans h5))
      have e3 : levelStep s aSeq β₀ Nc r i D₁ V +
            (x - 1) * (towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V +
              levelStep s aSeq β₀ Nc r i D₁ V) =
          (x * y - 1) * towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) i V +
            2 * Hb * (x * levelStep s aSeq β₀ Nc r i η₁ V) := by
        rw [hmD]
        ring
      rw [hηV, ← e3]
      exact h1

end

end Aperanton.BlockOfAFunctionOfTheOutsideAtEveryLevelUpToARelativeErrorConstantAlongAHole4D
