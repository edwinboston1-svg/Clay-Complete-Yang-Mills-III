/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.BlockOfAFunctionOfTheOutsideAtEveryLevelUpToARelativeErrorConstantAlongAHole4D

/-!
# The covariance of a level against a weight at each of its two levels, from the relative
# mixing of its step

Namespace
`Aperanton.CovarianceOfALevelAgainstWeightsAtItsTwoLevelsFromTheRelativeMixingOfItsStep4D`.

## What it proves

`levelMean`, `levelStep`, `towerBlock`, `levelCov` are the letters of root 2589; `RelativeW`
(root 2624) is the relative mixing of a step between the functions that read the tree gauge on
a region and the functions constant along a set of links.

1. THE MEAN OF A LEVEL OF BOUNDED MEASURABLE FUNCTIONS. `levelMean_add_of_measurable` and
   `levelMean_mono_of_measurable`.
2. THE COVARIANCE OF ONE STEP AT A FIELD OF THE LOWER LEVEL. `levelStep_cov_le_weighted`: let
   `A`, `B`, `P`, `Q`, `tB` be continuous of the field of the level `j + 1` with
   `|B| ≤ tB ≤ Hb`, `|P| ≤ CP`, `|Q| ≤ Hb`, `P` reading the tree gauge on a region and `Q`
   constant along the links of a set `T`, and let `η ≥ 0` be bounded measurable and `ε ≥ 0`
   with `|B - Q| ≤ ε tB + 2 Hb η`. At a field `X` of the level `j` that has the relative
   mixing `RelativeW` of the step with the number `δ` unless it lies in a set `E`, with `m` the
   mean of one step at `X`:
   `m (A B) - m A m B ≤ m ((|A - P| + ε |P|) tB) +
      (m |A - P| + (exp (2 δ) (1 + ε) - 1) m |P|) m tB +
      2 Hb CP (1 + exp (2 δ)) m η + 2 CP Hb 1_E (X)`.
3. THE SAME UNDER THE MEAN OF THE LEVEL. `levelMean_step_cov_le_weighted`: for `j < r` and a
   measurable `E`,
   `levelMean (j + 1) (A B) - levelMean j (m A m B) ≤
      levelMean (j + 1) ((|A - P| + ε |P|) tB) +
      levelMean j ((m |A - P| + (exp (2 δ) (1 + ε) - 1) m |P|) m tB) +
      2 Hb CP (1 + exp (2 δ)) levelMean (j + 1) η + 2 CP Hb levelMean j 1_E`.
4. THE COVARIANCE OF A LEVEL. `levelCov_le_of_relativeW_weighted`: for `j < r` and continuous
   `H`, `F` of the finest field with `|H| ≤ Hb`:
   `levelCov H F j ≤ levelMean (j + 1) (g₁ · towerBlock |H| (j + 1)) +
      levelMean j (g₀ · towerBlock |H| j) +
      2 Hb CP (1 + exp (2 δ)) levelMean (j + 1) η + 2 CP Hb levelMean j 1_E`,
   with `g₁ = |towerBlock F (j + 1) - P| + ε |P|`, a continuous weight of the level `j + 1`,
   and `g₀ = m |towerBlock F (j + 1) - P| + (exp (2 δ) (1 + ε) - 1) m |P|`, a continuous weight
   of the level `j`. THE COVARIANCE OF THE LEVEL IS CARRIED BY TWO WEIGHTS AGAINST THE BLOCKS
   OF `|H|`: the mixing number of the step multiplies the weight `m |P|`, and the bound `Hb`
   of `H` multiplies the weights of the exceptional sets alone.

## From which hypotheses

A continuous class function. Statements 2 to 4: the relative mixing of the step at the fields
of the level `j` off `E` (the conclusion of `relativeW_of_annulus`, root 2624, at the fields
where the annulus of the level is clean); a continuous `P` with `|P| ≤ CP` that reads the tree
gauge on the region; a continuous `Q` with `|Q| ≤ Hb`, constant along the set, with
`|towerBlock H (j + 1) - Q| ≤ ε towerBlock |H| (j + 1) + 2 Hb η` (the conclusion of
`exists_function_constant_along_the_hole` at the level `j + 1`, with
`ε = exp (2 Σ δ) - 1` over the levels above).

## The row in the library

Root 2629 holds the covariance of a level with a supremum of `H` in every term:
`(exp (2 δ) - 1) CP CQ + 2 CP CQ levelMean j 1_E + 2 CB levelMean (j + 1) |A - P| +
2 CP levelMean (j + 1) |B - Q|`. Roots 2638 and 2658 hold it in second moments. Root 2656
takes a bound of the pairing by a weight at each level against the block of `|H|` and gives
the moments of the annulus mean. Here the covariance of a level stands in that form. Searched
on 2026-12-25 at 18:43 with `hand_20261210b/tools/allsearch/sg.mjs`, by the conclusion (an upper
bound of `levelCov`) and by the names of this module: the statements on file that bound
`levelCov` are those of roots 2629, 2638 and 2658, and the names of this module are new names
of the library.

## The constants at the values the hypotheses force

For `δ ≤ 1/8` and `ε ≤ 1/2` the factor `exp (2 δ) (1 + ε) - 1` of the weight `m |P|` is at most
`3 δ + 2 ε`, and the factor `2 (1 + exp (2 δ))` of the exceptional mean is at most `5`.

## The controls

With `δ = 0`, `ε = 0`, `η = 0`, `E` empty and `P = A`, the right side of statement 2 is zero:
under exact independence of the region and of the complement of the set, with `B = Q`, the
covariance vanishes. With `P = 0`, `Q = 0`, `ε = 1`, `η = 0`, `δ = 0` and `E` the whole space
(no mixing asked at any field) statement 4 reads
`levelCov H F j ≤ levelMean (j + 1) (|towerBlock F (j + 1)| towerBlock |H| (j + 1)) +
levelMean j (m |towerBlock F (j + 1)| towerBlock |H| j)`: the covariance of a level is at most
the two means of the block of `F` against the blocks of `|H|`, the form of a level with no
annulus between the cell and the outside.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374). By root 2589 the pairing of the
centred cell field with a function `H` of the links outside a ball is the mean of the coarsest
level plus the sum of the covariances of the levels; statement 4 bounds each covariance by a
weight of the level `j + 1` and a weight of the level `j` against the blocks of `|H|`, which is
the hypothesis of the closing statements of root 2656.

## The names it supplies

`levelMean_add_of_measurable`; `levelMean_mono_of_measurable`; `levelStep_cov_le_weighted`;
`levelMean_step_cov_le_weighted`; `levelCov_le_of_relativeW_weighted`.

## Domain of the theorems

Every compact second countable Hausdorff group with a continuous class function, every
sharpness sequence and coupling, every ladder of block steps and every level below the top.

Entered on the fast path of 2026-12-22; its probe and its forged claim follow in a records
commit.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceOfALevelAgainstWeightsAtItsTwoLevelsFromTheRelativeMixingOfItsStep4D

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
open Aperanton.CovarianceOfALevelOfAPairingIsBilinearAndPositiveAndItsSumOverTheLevels4D
  (levelStep_const_mul levelStep_nonneg levelMean_add levelMean_const_mul levelMean_nonneg
    density_mean_add levelCov_eq_sub)
open Aperanton.BlockOfAFunctionOfTheOutsideAtEveryLevelUpToARelativeErrorConstantAlongAHole4D
  (levelStep_add_of_measurable levelStep_mono_of_measurable abs_levelStep_le_levelStep_abs
    continuous_levelStep_of_measurable levelMean_succ_of_measurable
    abs_towerBlock_le_towerBlock_abs abs_towerBlock_le_of_abs_le)

/-! ## Section 1. The mean of a level of bounded measurable functions -/

/-- A continuous real function on a compact space is bounded in absolute value. -/
private lemma exists_abs_le_of_continuous {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {f : Ω → ℝ} (hf : Continuous f) : ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun x ↦ by simpa only [Real.norm_eq_abs] using hC x (Set.mem_univ x)⟩

/-- The indicator of a set with the value `1` is bounded by `1` in absolute value. -/
private lemma abs_indicator_one_le {Ω : Type*} (A : Set Ω) (x : Ω) :
    |A.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
  by_cases h : x ∈ A
  · simp only [Set.indicator_of_mem h, abs_one, le_refl]
  · simp only [Set.indicator_of_notMem h, abs_zero, zero_le_one]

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

/-- **(1) `levelMean_add_of_measurable`.** The mean of a level of a sum of two bounded
    measurable functions is the sum of the means. -/
theorem levelMean_add_of_measurable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ) {f g : (Link4D (scaleBox4D k Nc) → G) → ℝ}
    (hf : Measurable f) (hg : Measurable g) {Cf Cg : ℝ} (hfb : ∀ X, |f X| ≤ Cf)
    (hgb : ∀ X, |g X| ≤ Cg) :
    levelMean s aSeq β₀ Nc r k (fun X ↦ f X + g X) =
      levelMean s aSeq β₀ Nc r k f + levelMean s aSeq β₀ Nc r k g := by
  have h1 := integrable_weight_mul hs hs_conj aSeq β₀ Nc r k hf hfb
  have h2 := integrable_weight_mul hs hs_conj aSeq β₀ Nc r k hg hgb
  unfold levelMean
  exact density_mean_add (linkHaar4D G (scaleBox4D k Nc)) h1 h2

/-- **(1) `levelMean_mono_of_measurable`.** The mean of a level is monotone on bounded
    measurable functions. -/
theorem levelMean_mono_of_measurable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ) {f g : (Link4D (scaleBox4D k Nc) → G) → ℝ}
    (hf : Measurable f) (hg : Measurable g) {Cf Cg : ℝ} (hfb : ∀ X, |f X| ≤ Cf)
    (hgb : ∀ X, |g X| ≤ Cg) (hfg : ∀ X, f X ≤ g X) :
    levelMean s aSeq β₀ Nc r k f ≤ levelMean s aSeq β₀ Nc r k g := by
  obtain ⟨_, hWpos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r k
  have h1 := integrable_weight_mul hs hs_conj aSeq β₀ Nc r k hf hfb
  have h2 := integrable_weight_mul hs hs_conj aSeq β₀ Nc r k hg hgb
  have hZ0 : 0 ≤ ∫ X : Link4D (scaleBox4D k Nc) → G,
      towerLevelWeight G s aSeq β₀ Nc r k X ∂(linkHaar4D G (scaleBox4D k Nc)) :=
    integral_nonneg fun X ↦ (hWpos X).le
  have hint : (∫ X : Link4D (scaleBox4D k Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r k X * f X ∂(linkHaar4D G (scaleBox4D k Nc))) ≤
      ∫ X : Link4D (scaleBox4D k Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r k X * g X ∂(linkHaar4D G (scaleBox4D k Nc)) :=
    integral_mono h1 h2 fun X ↦ mul_le_mul_of_nonneg_left (hfg X) (hWpos X).le
  unfold levelMean
  exact div_le_div_of_nonneg_right hint hZ0

/-- A continuous function bounded by the sum of three continuous functions and one bounded
    measurable function has its mean of the level bounded by the sum of the four means. -/
private lemma levelMean_le_of_four
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ)
    {fL f1 f2 f3 f4 : (Link4D (scaleBox4D k Nc) → G) → ℝ}
    (cL : Continuous fL) (c1 : Continuous f1) (c2 : Continuous f2) (c3 : Continuous f3)
    (m4 : Measurable f4) {C4 : ℝ} (hb4 : ∀ X, |f4 X| ≤ C4)
    (hpt : ∀ X, fL X ≤ f1 X + f2 X + f3 X + f4 X) :
    levelMean s aSeq β₀ Nc r k fL ≤
      levelMean s aSeq β₀ Nc r k f1 + levelMean s aSeq β₀ Nc r k f2 +
        levelMean s aSeq β₀ Nc r k f3 + levelMean s aSeq β₀ Nc r k f4 := by
  obtain ⟨CL, hCL⟩ := exists_abs_le_of_continuous cL
  have c123 : Continuous (fun X ↦ f1 X + f2 X + f3 X) := (c1.add c2).add c3
  obtain ⟨C123, hC123⟩ := exists_abs_le_of_continuous c123
  have hmono := levelMean_mono_of_measurable hs hs_conj aSeq β₀ Nc r k
    (f := fL) (g := fun X ↦ f1 X + f2 X + f3 X + f4 X) cL.measurable
    (c123.measurable.add m4) (Cf := CL) (Cg := C123 + C4) hCL
    (fun X ↦ (abs_add_le _ _).trans (add_le_add (hC123 X) (hb4 X))) hpt
  have e1 : levelMean s aSeq β₀ Nc r k (fun X ↦ f1 X + f2 X + f3 X + f4 X) =
      levelMean s aSeq β₀ Nc r k (fun X ↦ f1 X + f2 X + f3 X) +
        levelMean s aSeq β₀ Nc r k f4 :=
    levelMean_add_of_measurable hs hs_conj aSeq β₀ Nc r k
      (f := fun X ↦ f1 X + f2 X + f3 X) (g := f4) c123.measurable m4 hC123 hb4
  have e2 : levelMean s aSeq β₀ Nc r k (fun X ↦ f1 X + f2 X + f3 X) =
      levelMean s aSeq β₀ Nc r k (fun X ↦ f1 X + f2 X) + levelMean s aSeq β₀ Nc r k f3 :=
    levelMean_add hs hs_conj aSeq β₀ Nc r k (g₁ := fun X ↦ f1 X + f2 X) (g₂ := f3)
      (c1.add c2) c3
  have e3 : levelMean s aSeq β₀ Nc r k (fun X ↦ f1 X + f2 X) =
      levelMean s aSeq β₀ Nc r k f1 + levelMean s aSeq β₀ Nc r k f2 :=
    levelMean_add hs hs_conj aSeq β₀ Nc r k c1 c2
  linarith [hmono, e1, e2, e3]

/-! ## Section 2. The covariance of one step at a field of the lower level -/

/-- The arithmetic of the three parts of the split of a covariance. -/
private lemma weighted_cov_arith {a1 p1 dA mP t0 e0 CP Hb ε x ind T1 T2 T3 : ℝ}
    (he0 : 0 ≤ e0) (hmP : mP ≤ CP) (hHb : 0 ≤ Hb) (hx : 1 ≤ x)
    (h1 : T1 ≤ (x - 1) * (mP * ((1 + ε) * t0 + 2 * Hb * e0)) + 2 * (CP * Hb) * ind)
    (h2 : T2 ≤ a1 + dA * t0)
    (h3 : T3 ≤ ε * p1 + 2 * Hb * CP * e0 + mP * (ε * t0 + 2 * Hb * e0)) :
    T1 + T2 + T3 ≤ a1 + ε * p1 + (dA + (x * (1 + ε) - 1) * mP) * t0 +
      (2 * Hb * CP * (1 + x) * e0 + 2 * (CP * Hb) * ind) := by
  have hpos : 0 ≤ 2 * Hb * e0 * x * (CP - mP) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hHb) he0) (by linarith))
      (sub_nonneg.mpr hmP)
  linarith [hpos, h1, h2, h3]

/-- **(2) `levelStep_cov_le_weighted`.** THE COVARIANCE OF ONE STEP AGAINST WEIGHTS: at a field
    `X` of the level `j` that has the relative mixing `RelativeW` with the number `δ` unless it
    lies in `E`, for continuous `A`, `B`, `P`, `Q`, `tB` with `|B| ≤ tB ≤ Hb`, `|P| ≤ CP`,
    `|Q| ≤ Hb`, `P` reading the tree gauge on the region, `Q` constant along the set, and
    `|B - Q| ≤ ε tB + 2 Hb η` with `η ≥ 0` bounded measurable: the covariance of `A`, `B`
    under the step at `X` is at most
    `m ((|A - P| + ε |P|) tB) + (m |A - P| + (exp (2 δ) (1 + ε) - 1) m |P|) m tB +
      2 Hb CP (1 + exp (2 δ)) m η + 2 CP Hb 1_E (X)`. -/
theorem levelStep_cov_le_weighted
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r j : ℕ)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {A B P Q tB η : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hP : Continuous P) (hQ : Continuous Q)
    (htB : Continuous tB) (hη : Measurable η)
    {CA CP Hb Cη : ℝ} (hAb : ∀ U, |A U| ≤ CA) (hPb : ∀ U, |P U| ≤ CP)
    (hQb : ∀ U, |Q U| ≤ Hb) (hBt : ∀ U, |B U| ≤ tB U) (htBb : ∀ U, tB U ≤ Hb)
    (hη0 : ∀ U, 0 ≤ η U) (hηb : ∀ U, η U ≤ Cη)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hBQ : ∀ U, |B U - Q U| ≤ ε * tB U + 2 * Hb * η U)
    (Λ_F : Finset (Site4D (scaleBox4D j Nc)))
    (T : Link4D (scaleBox4D (j + 1) Nc) → Prop) [DecidablePred T]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hP_reads : ReadsTreeGaugeOn hNf Λ_F P)
    (hQ_off : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (u : Subtype T → G),
      Q (patchLinks T u U) = Q U)
    (E : Set (Link4D (scaleBox4D j Nc) → G)) (X : Link4D (scaleBox4D j Nc) → G)
    (hrel : X ∉ E →
      RelativeW G hNf s (aSeq j) (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) Λ_F T δ X) :
    levelStep s aSeq β₀ Nc r j (fun U ↦ A U * B U) X -
        levelStep s aSeq β₀ Nc r j A X * levelStep s aSeq β₀ Nc r j B X ≤
      levelStep s aSeq β₀ Nc r j (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) X +
          (levelStep s aSeq β₀ Nc r j (fun U ↦ |A U - P U|) X +
              (Real.exp (2 * δ) * (1 + ε) - 1) *
                levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) X) *
            levelStep s aSeq β₀ Nc r j tB X +
        (2 * Hb * CP * (1 + Real.exp (2 * δ)) * levelStep s aSeq β₀ Nc r j η X +
          2 * (CP * Hb) * E.indicator (fun _ ↦ (1 : ℝ)) X) := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  obtain ⟨U₀⟩ : Nonempty (Link4D (scaleBox4D (j + 1) Nc) → G) := ⟨fun _ ↦ 1⟩
  have hCP0 : 0 ≤ CP := (abs_nonneg _).trans (hPb U₀)
  have hHb0 : 0 ≤ Hb := (abs_nonneg _).trans (hQb U₀)
  have h2Hb0 : 0 ≤ 2 * Hb := mul_nonneg zero_le_two hHb0
  have htB0 : ∀ U, 0 ≤ tB U := fun U ↦ (abs_nonneg _).trans (hBt U)
  have hBb : ∀ U, |B U| ≤ Hb := fun U ↦ (hBt U).trans (htBb U)
  have htBabs : ∀ U, |tB U| ≤ Hb := fun U ↦ by
    rw [abs_of_nonneg (htB0 U)]
    exact htBb U
  have hηabs : ∀ U, |η U| ≤ Cη := fun U ↦ by
    rw [abs_of_nonneg (hη0 U)]
    exact hηb U
  have hAPb : ∀ U, |A U - P U| ≤ CA + CP := fun U ↦
    (abs_sub _ _).trans (add_le_add (hAb U) (hPb U))
  have hCAP0 : 0 ≤ CA + CP := (abs_nonneg _).trans (hAPb U₀)
  have hE1 : (1 : ℝ) ≤ Real.exp (2 * δ) := Real.one_le_exp (mul_nonneg zero_le_two hδ)
  have hx0 : 0 ≤ Real.exp (2 * δ) - 1 := sub_nonneg.mpr hE1
  -- the split of the covariance
  have key : levelStep s aSeq β₀ Nc r j (fun U ↦ A U * B U) X -
        levelStep s aSeq β₀ Nc r j A X * levelStep s aSeq β₀ Nc r j B X =
      (levelStep s aSeq β₀ Nc r j (fun U ↦ P U * Q U) X -
            levelStep s aSeq β₀ Nc r j P X * levelStep s aSeq β₀ Nc r j Q X) +
          (levelStep s aSeq β₀ Nc r j (fun U ↦ (A U - P U) * B U) X -
            levelStep s aSeq β₀ Nc r j (fun U ↦ A U - P U) X *
              levelStep s aSeq β₀ Nc r j B X) +
        (levelStep s aSeq β₀ Nc r j (fun U ↦ P U * (B U - Q U)) X -
          levelStep s aSeq β₀ Nc r j P X *
            levelStep s aSeq β₀ Nc r j (fun U ↦ B U - Q U) X) :=
    weightCondFluctExpect_cov_split G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) hs
      (aSeq j) hW1c hW1pos hA.measurable hB.measurable hP.measurable hQ.measurable hAb hBb
      hPb hQb X
  -- the letters of the six means
  set dA : ℝ := levelStep s aSeq β₀ Nc r j (fun U ↦ |A U - P U|) X
  set mP : ℝ := levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) X
  set t0 : ℝ := levelStep s aSeq β₀ Nc r j tB X
  set e0 : ℝ := levelStep s aSeq β₀ Nc r j η X
  set a1 : ℝ := levelStep s aSeq β₀ Nc r j (fun U ↦ |A U - P U| * tB U) X
  set p1 : ℝ := levelStep s aSeq β₀ Nc r j (fun U ↦ |P U| * tB U) X
  have hdA0 : 0 ≤ dA :=
    levelStep_nonneg hs hs_conj aSeq β₀ Nc r j (P := fun U ↦ |A U - P U|)
      (fun U ↦ abs_nonneg _) X
  have hmP0 : 0 ≤ mP :=
    levelStep_nonneg hs hs_conj aSeq β₀ Nc r j (P := fun U ↦ |P U|) (fun U ↦ abs_nonneg _) X
  have ht00 : 0 ≤ t0 := levelStep_nonneg hs hs_conj aSeq β₀ Nc r j htB0 X
  have he00 : 0 ≤ e0 := levelStep_nonneg hs hs_conj aSeq β₀ Nc r j hη0 X
  have hmPle : mP ≤ CP :=
    (le_abs_self _).trans
      (abs_weightCondFluctExpect_le_of_abs_le G (Nf := scaleBox4D (j + 1) Nc)
        (Nc := scaleBox4D j Nc) hs (aSeq j) hW1c hW1pos hP.abs.measurable (C := CP)
        (fun U ↦ (abs_abs _).le.trans (hPb U)) X)
  -- the bounds of the functions that enter
  have hb1 : ∀ c : ℝ, 0 ≤ c → ∀ U, |c * tB U| ≤ c * Hb := fun c hc U ↦ by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (htBabs U) hc
  have hb2 : ∀ c : ℝ, 0 ≤ c → ∀ U, |c * η U| ≤ c * Cη := fun c hc U ↦ by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hηabs U) hc
  have hPtB : ∀ U, |(|P U| * tB U)| ≤ CP * Hb := fun U ↦ by
    rw [abs_mul, abs_abs]
    exact mul_le_mul (hPb U) (htBabs U) (abs_nonneg _) hCP0
  have hb3 : ∀ U, |ε * (|P U| * tB U)| ≤ ε * (CP * Hb) := fun U ↦ by
    rw [abs_mul, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (hPtB U) hε
  have hb5 : ∀ U, |(|A U - P U| * tB U)| ≤ (CA + CP) * Hb := fun U ↦ by
    rw [abs_mul, abs_abs]
    exact mul_le_mul (hAPb U) (htBabs U) (abs_nonneg _) hCAP0
  -- the mean of one step of `c tB + c' η`
  have hlin : ∀ c c' : ℝ, 0 ≤ c → 0 ≤ c' →
      levelStep s aSeq β₀ Nc r j (fun U ↦ c * tB U + c' * η U) X = c * t0 + c' * e0 :=
    fun c c' hc hc' ↦
      (levelStep_add_of_measurable hs hs_conj aSeq β₀ Nc r j
          (f := fun U ↦ c * tB U) (g := fun U ↦ c' * η U)
          (htB.measurable.const_mul c) (hη.const_mul c')
          (Cf := c * Hb) (Cg := c' * Cη) (hb1 c hc) (hb2 c' hc') X).trans
        (congrArg₂ (· + ·) (levelStep_const_mul s aSeq β₀ Nc r j c tB X)
          (levelStep_const_mul s aSeq β₀ Nc r j c' η X))
  -- the part of `A - P` against `B`
  have F1 : |levelStep s aSeq β₀ Nc r j (fun U ↦ (A U - P U) * B U) X| ≤ a1 :=
    (abs_levelStep_le_levelStep_abs hs hs_conj aSeq β₀ Nc r j
      (fun U ↦ (A U - P U) * B U) X).trans
      (levelStep_mono_of_measurable hs hs_conj aSeq β₀ Nc r j
        (f := fun U ↦ |(A U - P U) * B U|) (g := fun U ↦ |A U - P U| * tB U)
        ((hA.sub hP).mul hB).abs.measurable ((hA.sub hP).abs.mul htB).measurable
        (Cf := (CA + CP) * Hb) (Cg := (CA + CP) * Hb)
        (fun U ↦ (abs_abs _).le.trans ((abs_mul _ _).le.trans
          (mul_le_mul (hAPb U) (hBb U) (abs_nonneg _) hCAP0)))
        hb5
        (fun U ↦ (abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left (hBt U) (abs_nonneg _))) X)
  have F2 : |levelStep s aSeq β₀ Nc r j (fun U ↦ A U - P U) X| ≤ dA :=
    abs_levelStep_le_levelStep_abs hs hs_conj aSeq β₀ Nc r j (fun U ↦ A U - P U) X
  have F3 : |levelStep s aSeq β₀ Nc r j B X| ≤ t0 :=
    (abs_levelStep_le_levelStep_abs hs hs_conj aSeq β₀ Nc r j B X).trans
      (levelStep_mono_of_measurable hs hs_conj aSeq β₀ Nc r j (f := fun U ↦ |B U|) (g := tB)
        hB.abs.measurable htB.measurable (Cf := Hb) (Cg := Hb)
        (fun U ↦ (abs_abs _).le.trans (hBb U)) htBabs hBt X)
  have h2 : levelStep s aSeq β₀ Nc r j (fun U ↦ (A U - P U) * B U) X -
      levelStep s aSeq β₀ Nc r j (fun U ↦ A U - P U) X *
        levelStep s aSeq β₀ Nc r j B X ≤ a1 + dA * t0 := by
    have hm : |levelStep s aSeq β₀ Nc r j (fun U ↦ A U - P U) X *
        levelStep s aSeq β₀ Nc r j B X| ≤ dA * t0 := by
      rw [abs_mul]
      exact mul_le_mul F2 F3 (abs_nonneg _) hdA0
    linarith [le_abs_self (levelStep s aSeq β₀ Nc r j (fun U ↦ (A U - P U) * B U) X),
      neg_le_abs (levelStep s aSeq β₀ Nc r j (fun U ↦ A U - P U) X *
        levelStep s aSeq β₀ Nc r j B X), F1, hm]
  -- the part of `P` against `B - Q`
  have hPBQ : ∀ U, |P U * (B U - Q U)| ≤ ε * (|P U| * tB U) + 2 * Hb * CP * η U := fun U ↦ by
    rw [abs_mul]
    have h1 : |P U| * |B U - Q U| ≤ |P U| * (ε * tB U + 2 * Hb * η U) :=
      mul_le_mul_of_nonneg_left (hBQ U) (abs_nonneg _)
    have h2' : 2 * Hb * |P U| * η U ≤ 2 * Hb * CP * η U :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPb U) h2Hb0) (hη0 U)
    calc |P U| * |B U - Q U| ≤ |P U| * (ε * tB U + 2 * Hb * η U) := h1
      _ = ε * (|P U| * tB U) + 2 * Hb * |P U| * η U := by ring
      _ ≤ ε * (|P U| * tB U) + 2 * Hb * CP * η U := by linarith [h2']
  have h2HbCP0 : 0 ≤ 2 * Hb * CP := mul_nonneg h2Hb0 hCP0
  have hlinP : levelStep s aSeq β₀ Nc r j
      (fun U ↦ ε * (|P U| * tB U) + 2 * Hb * CP * η U) X = ε * p1 + 2 * Hb * CP * e0 :=
    (levelStep_add_of_measurable hs hs_conj aSeq β₀ Nc r j
        (f := fun U ↦ ε * (|P U| * tB U)) (g := fun U ↦ 2 * Hb * CP * η U)
        ((hP.abs.mul htB).measurable.const_mul ε) (hη.const_mul (2 * Hb * CP))
        (Cf := ε * (CP * Hb)) (Cg := 2 * Hb * CP * Cη) hb3 (hb2 (2 * Hb * CP) h2HbCP0)
        X).trans
      (congrArg₂ (· + ·)
        (levelStep_const_mul s aSeq β₀ Nc r j ε (fun U ↦ |P U| * tB U) X)
        (levelStep_const_mul s aSeq β₀ Nc r j (2 * Hb * CP) η X))
  have F4 : |levelStep s aSeq β₀ Nc r j (fun U ↦ P U * (B U - Q U)) X| ≤
      ε * p1 + 2 * Hb * CP * e0 :=
    ((abs_levelStep_le_levelStep_abs hs hs_conj aSeq β₀ Nc r j
        (fun U ↦ P U * (B U - Q U)) X).trans
      (levelStep_mono_of_measurable hs hs_conj aSeq β₀ Nc r j
        (f := fun U ↦ |P U * (B U - Q U)|)
        (g := fun U ↦ ε * (|P U| * tB U) + 2 * Hb * CP * η U)
        (hP.mul (hB.sub hQ)).abs.measurable
        (((hP.abs.mul htB).measurable.const_mul ε).add (hη.const_mul (2 * Hb * CP)))
        (Cf := CP * (Hb + Hb)) (Cg := ε * (CP * Hb) + 2 * Hb * CP * Cη)
        (fun U ↦ (abs_abs _).le.trans ((abs_mul _ _).le.trans
          (mul_le_mul (hPb U) ((abs_sub _ _).trans (add_le_add (hBb U) (hQb U)))
            (abs_nonneg _) hCP0)))
        (fun U ↦ (abs_add_le _ _).trans
          (add_le_add (hb3 U) (hb2 (2 * Hb * CP) h2HbCP0 U))) hPBQ X)).trans hlinP.le
  have F5 : |levelStep s aSeq β₀ Nc r j P X| ≤ mP :=
    abs_levelStep_le_levelStep_abs hs hs_conj aSeq β₀ Nc r j P X
  have F6 : |levelStep s aSeq β₀ Nc r j (fun U ↦ B U - Q U) X| ≤ ε * t0 + 2 * Hb * e0 :=
    ((abs_levelStep_le_levelStep_abs hs hs_conj aSeq β₀ Nc r j (fun U ↦ B U - Q U) X).trans
      (levelStep_mono_of_measurable hs hs_conj aSeq β₀ Nc r j
        (f := fun U ↦ |B U - Q U|) (g := fun U ↦ ε * tB U + 2 * Hb * η U)
        (hB.sub hQ).abs.measurable
        ((htB.measurable.const_mul ε).add (hη.const_mul (2 * Hb)))
        (Cf := Hb + Hb) (Cg := ε * Hb + 2 * Hb * Cη)
        (fun U ↦ (abs_abs _).le.trans ((abs_sub _ _).trans (add_le_add (hBb U) (hQb U))))
        (fun U ↦ (abs_add_le _ _).trans (add_le_add (hb1 ε hε U) (hb2 (2 * Hb) h2Hb0 U)))
        hBQ X)).trans (hlin ε (2 * Hb) hε h2Hb0).le
  have h3 : levelStep s aSeq β₀ Nc r j (fun U ↦ P U * (B U - Q U)) X -
      levelStep s aSeq β₀ Nc r j P X *
        levelStep s aSeq β₀ Nc r j (fun U ↦ B U - Q U) X ≤
      ε * p1 + 2 * Hb * CP * e0 + mP * (ε * t0 + 2 * Hb * e0) := by
    have hm : |levelStep s aSeq β₀ Nc r j P X *
        levelStep s aSeq β₀ Nc r j (fun U ↦ B U - Q U) X| ≤
        mP * (ε * t0 + 2 * Hb * e0) := by
      rw [abs_mul]
      exact mul_le_mul F5 F6 (abs_nonneg _) hmP0
    linarith [le_abs_self (levelStep s aSeq β₀ Nc r j (fun U ↦ P U * (B U - Q U)) X),
      neg_le_abs (levelStep s aSeq β₀ Nc r j P X *
        levelStep s aSeq β₀ Nc r j (fun U ↦ B U - Q U) X), F4, hm]
  -- the part of `P` against `Q`
  have hQpt : ∀ U, |Q U| ≤ (1 + ε) * tB U + 2 * Hb * η U := fun U ↦ by
    have h1 : |Q U| ≤ |B U| + |B U - Q U| := by
      have h := abs_sub (B U) (B U - Q U)
      rw [sub_sub_cancel] at h
      exact h
    have h5 : (1 + ε) * tB U = tB U + ε * tB U := by ring
    linarith [hBt U, hBQ U, h1, h5]
  have h1ε0 : 0 ≤ 1 + ε := by linarith
  have F7 : levelStep s aSeq β₀ Nc r j (fun U ↦ |Q U|) X ≤ (1 + ε) * t0 + 2 * Hb * e0 :=
    (levelStep_mono_of_measurable hs hs_conj aSeq β₀ Nc r j
      (f := fun U ↦ |Q U|) (g := fun U ↦ (1 + ε) * tB U + 2 * Hb * η U)
      hQ.abs.measurable ((htB.measurable.const_mul (1 + ε)).add (hη.const_mul (2 * Hb)))
      (Cf := Hb) (Cg := (1 + ε) * Hb + 2 * Hb * Cη)
      (fun U ↦ (abs_abs _).le.trans (hQb U))
      (fun U ↦ (abs_add_le _ _).trans
        (add_le_add (hb1 (1 + ε) h1ε0 U) (hb2 (2 * Hb) h2Hb0 U)))
      hQpt X).trans (hlin (1 + ε) (2 * Hb) h1ε0 h2Hb0).le
  have hsum0 : 0 ≤ (1 + ε) * t0 + 2 * Hb * e0 :=
    add_nonneg (mul_nonneg h1ε0 ht00) (mul_nonneg h2Hb0 he00)
  have hgood0 : 0 ≤ (Real.exp (2 * δ) - 1) * (mP * ((1 + ε) * t0 + 2 * Hb * e0)) :=
    mul_nonneg hx0 (mul_nonneg hmP0 hsum0)
  have h1 : levelStep s aSeq β₀ Nc r j (fun U ↦ P U * Q U) X -
      levelStep s aSeq β₀ Nc r j P X * levelStep s aSeq β₀ Nc r j Q X ≤
      (Real.exp (2 * δ) - 1) * (mP * ((1 + ε) * t0 + 2 * Hb * e0)) +
        2 * (CP * Hb) * E.indicator (fun _ ↦ (1 : ℝ)) X := by
    by_cases hX : X ∈ E
    · simp only [Set.indicator_of_mem hX]
      have hpq : |levelStep s aSeq β₀ Nc r j (fun U ↦ P U * Q U) X| ≤ CP * Hb :=
        abs_weightCondFluctExpect_le_of_abs_le G (Nf := scaleBox4D (j + 1) Nc)
          (Nc := scaleBox4D j Nc) hs (aSeq j) hW1c hW1pos (hP.mul hQ).measurable
          (C := CP * Hb)
          (fun U ↦ (abs_mul _ _).le.trans
            (mul_le_mul (hPb U) (hQb U) (abs_nonneg _) hCP0)) X
      have hp : |levelStep s aSeq β₀ Nc r j P X| ≤ CP :=
        abs_weightCondFluctExpect_le_of_abs_le G (Nf := scaleBox4D (j + 1) Nc)
          (Nc := scaleBox4D j Nc) hs (aSeq j) hW1c hW1pos hP.measurable hPb X
      have hq : |levelStep s aSeq β₀ Nc r j Q X| ≤ Hb :=
        abs_weightCondFluctExpect_le_of_abs_le G (Nf := scaleBox4D (j + 1) Nc)
          (Nc := scaleBox4D j Nc) hs (aSeq j) hW1c hW1pos hQ.measurable hQb X
      have hm : |levelStep s aSeq β₀ Nc r j P X * levelStep s aSeq β₀ Nc r j Q X| ≤
          CP * Hb := by
        rw [abs_mul]
        exact mul_le_mul hp hq (abs_nonneg _) hCP0
      linarith [le_abs_self (levelStep s aSeq β₀ Nc r j (fun U ↦ P U * Q U) X),
        neg_le_abs (levelStep s aSeq β₀ Nc r j P X * levelStep s aSeq β₀ Nc r j Q X),
        hpq, hm, hgood0]
    · simp only [Set.indicator_of_notMem hX]
      have hc : |levelStep s aSeq β₀ Nc r j (fun U ↦ P U * Q U) X -
          levelStep s aSeq β₀ Nc r j P X * levelStep s aSeq β₀ Nc r j Q X| ≤
          (Real.exp (2 * δ) - 1) * (mP * levelStep s aSeq β₀ Nc r j (fun U ↦ |Q U|) X) :=
        (hrel hX).abs_cov_step_le hs hW1c hW1pos hδ hP.measurable hPb hP_reads
          hQ.measurable hQb hQ_off
      have hm : (Real.exp (2 * δ) - 1) *
          (mP * levelStep s aSeq β₀ Nc r j (fun U ↦ |Q U|) X) ≤
          (Real.exp (2 * δ) - 1) * (mP * ((1 + ε) * t0 + 2 * Hb * e0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left F7 hmP0) hx0
      linarith [le_abs_self (levelStep s aSeq β₀ Nc r j (fun U ↦ P U * Q U) X -
        levelStep s aSeq β₀ Nc r j P X * levelStep s aSeq β₀ Nc r j Q X), hc, hm]
  -- the sum of the three parts
  have hfin := weighted_cov_arith he00 hmPle hHb0 hE1 h1 h2 h3
  have ecomb : levelStep s aSeq β₀ Nc r j (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) X =
      a1 + ε * p1 := by
    have e1 : (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) =
        fun U ↦ |A U - P U| * tB U + ε * (|P U| * tB U) := funext fun U ↦ by ring
    rw [e1]
    exact (levelStep_add_of_measurable hs hs_conj aSeq β₀ Nc r j
        (f := fun U ↦ |A U - P U| * tB U) (g := fun U ↦ ε * (|P U| * tB U))
        ((hA.sub hP).abs.mul htB).measurable ((hP.abs.mul htB).measurable.const_mul ε)
        (Cf := (CA + CP) * Hb) (Cg := ε * (CP * Hb)) hb5 hb3 X).trans
      (congrArg (a1 + ·) (levelStep_const_mul s aSeq β₀ Nc r j ε (fun U ↦ |P U| * tB U) X))
  linarith [key, hfin, ecomb]

/-! ## Section 3. The covariance of one step under the mean of the level -/

/-- **(3) `levelMean_step_cov_le_weighted`.** THE COVARIANCE OF ONE STEP UNDER THE MEAN OF THE
    LEVEL, AGAINST WEIGHTS: for `j < r`, under the hypotheses of statement 2 at every field of
    the level `j`, with `E` measurable:
    `levelMean (j + 1) (A B) - levelMean j (m A m B) ≤
      levelMean (j + 1) ((|A - P| + ε |P|) tB) +
      levelMean j ((m |A - P| + (exp (2 δ) (1 + ε) - 1) m |P|) m tB) +
      2 Hb CP (1 + exp (2 δ)) levelMean (j + 1) η + 2 CP Hb levelMean j 1_E`. -/
theorem levelMean_step_cov_le_weighted
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {A B P Q tB η : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hP : Continuous P) (hQ : Continuous Q)
    (htB : Continuous tB) (hη : Measurable η)
    {CA CP Hb Cη : ℝ} (hAb : ∀ U, |A U| ≤ CA) (hPb : ∀ U, |P U| ≤ CP)
    (hQb : ∀ U, |Q U| ≤ Hb) (hBt : ∀ U, |B U| ≤ tB U) (htBb : ∀ U, tB U ≤ Hb)
    (hη0 : ∀ U, 0 ≤ η U) (hηb : ∀ U, η U ≤ Cη)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hBQ : ∀ U, |B U - Q U| ≤ ε * tB U + 2 * Hb * η U)
    (Λ_F : Finset (Site4D (scaleBox4D j Nc)))
    (T : Link4D (scaleBox4D (j + 1) Nc) → Prop) [DecidablePred T]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hP_reads : ReadsTreeGaugeOn hNf Λ_F P)
    (hQ_off : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (u : Subtype T → G),
      Q (patchLinks T u U) = Q U)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E)
    (hrel : ∀ X : Link4D (scaleBox4D j Nc) → G, X ∉ E →
      RelativeW G hNf s (aSeq j) (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) Λ_F T δ X) :
    levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ A U * B U) -
        levelMean s aSeq β₀ Nc r j (fun X ↦ levelStep s aSeq β₀ Nc r j A X *
          levelStep s aSeq β₀ Nc r j B X) ≤
      levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) +
          levelMean s aSeq β₀ Nc r j (fun X ↦
            (levelStep s aSeq β₀ Nc r j (fun U ↦ |A U - P U|) X +
                (Real.exp (2 * δ) * (1 + ε) - 1) *
                  levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) X) *
              levelStep s aSeq β₀ Nc r j tB X) +
        (2 * Hb * CP * (1 + Real.exp (2 * δ)) * levelMean s aSeq β₀ Nc r (j + 1) η +
          2 * (CP * Hb) * levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ))) := by
  have hηabs : ∀ U, |η U| ≤ Cη := fun U ↦ by
    rw [abs_of_nonneg (hη0 U)]
    exact hηb U
  have hcomb : Continuous (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) :=
    ((hA.sub hP).abs.add (continuous_const.mul hP.abs)).mul htB
  -- the continuous functions of the field of the level `j`
  have hAB : Continuous (fun U ↦ A U * B U) := hA.mul hB
  have cAB := continuous_levelStep hs hs_conj aSeq β₀ Nc r j hAB
  have cA := continuous_levelStep hs hs_conj aSeq β₀ Nc r j hA
  have cB := continuous_levelStep hs hs_conj aSeq β₀ Nc r j hB
  have cAmB : Continuous (fun X ↦ levelStep s aSeq β₀ Nc r j A X *
      levelStep s aSeq β₀ Nc r j B X) := cA.mul cB
  have cg1 := continuous_levelStep hs hs_conj aSeq β₀ Nc r j hcomb
  have cdA := continuous_levelStep hs hs_conj aSeq β₀ Nc r j (hA.sub hP).abs
  have cmP := continuous_levelStep hs hs_conj aSeq β₀ Nc r j hP.abs
  have ct0 := continuous_levelStep hs hs_conj aSeq β₀ Nc r j htB
  have ce0 := continuous_levelStep_of_measurable hs hs_conj aSeq β₀ Nc r j hη hηabs
  -- the bound at every field of the level `j`
  have hpt : ∀ X : Link4D (scaleBox4D j Nc) → G,
      levelStep s aSeq β₀ Nc r j (fun U ↦ A U * B U) X -
          levelStep s aSeq β₀ Nc r j A X * levelStep s aSeq β₀ Nc r j B X ≤
        levelStep s aSeq β₀ Nc r j (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) X +
            (levelStep s aSeq β₀ Nc r j (fun U ↦ |A U - P U|) X +
                (Real.exp (2 * δ) * (1 + ε) - 1) *
                  levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) X) *
              levelStep s aSeq β₀ Nc r j tB X +
          2 * Hb * CP * (1 + Real.exp (2 * δ)) * levelStep s aSeq β₀ Nc r j η X +
        2 * (CP * Hb) * E.indicator (fun _ ↦ (1 : ℝ)) X := fun X ↦ by
    have h := levelStep_cov_le_weighted hs hs_conj aSeq β₀ Nc r j hNf hA hB hP hQ htB hη hAb
      hPb hQb hBt htBb hη0 hηb hε hBQ Λ_F T hδ hP_reads hQ_off E X (hrel X)
    linarith [h]
  have hR4b : ∀ X : Link4D (scaleBox4D j Nc) → G,
      |2 * (CP * Hb) * E.indicator (fun _ ↦ (1 : ℝ)) X| ≤ |2 * (CP * Hb)| := fun X ↦ by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_indicator_one_le E X)
  have h4 := levelMean_le_of_four hs hs_conj aSeq β₀ Nc r j
    (fL := fun X ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ A U * B U) X -
      levelStep s aSeq β₀ Nc r j A X * levelStep s aSeq β₀ Nc r j B X)
    (f1 := fun X ↦ levelStep s aSeq β₀ Nc r j (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) X)
    (f2 := fun X ↦
      (levelStep s aSeq β₀ Nc r j (fun U ↦ |A U - P U|) X +
          (Real.exp (2 * δ) * (1 + ε) - 1) *
            levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) X) *
        levelStep s aSeq β₀ Nc r j tB X)
    (f3 := fun X ↦ 2 * Hb * CP * (1 + Real.exp (2 * δ)) * levelStep s aSeq β₀ Nc r j η X)
    (f4 := fun X ↦ 2 * (CP * Hb) * E.indicator (fun _ ↦ (1 : ℝ)) X)
    (cAB.sub cAmB) cg1 ((cdA.add (continuous_const.mul cmP)).mul ct0)
    (continuous_const.mul ce0) ((measurable_const.indicator hE).const_mul (2 * (CP * Hb)))
    hR4b hpt
  have eL : levelMean s aSeq β₀ Nc r j (fun X ↦
        levelStep s aSeq β₀ Nc r j (fun U ↦ A U * B U) X -
          levelStep s aSeq β₀ Nc r j A X * levelStep s aSeq β₀ Nc r j B X) =
      levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ A U * B U) -
        levelMean s aSeq β₀ Nc r j (fun X ↦ levelStep s aSeq β₀ Nc r j A X *
          levelStep s aSeq β₀ Nc r j B X) := by
    rw [levelMean_succ hs hs_conj aSeq β₀ Nc hj hAB]
    exact levelMean_sub hs hs_conj aSeq β₀ Nc r j cAB cAmB
  have e1 : levelMean s aSeq β₀ Nc r j (fun X ↦
        levelStep s aSeq β₀ Nc r j (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) X) =
      levelMean s aSeq β₀ Nc r (j + 1) (fun U ↦ (|A U - P U| + ε * |P U|) * tB U) :=
    (levelMean_succ hs hs_conj aSeq β₀ Nc hj hcomb).symm
  have e3 : levelMean s aSeq β₀ Nc r j (fun X ↦
        2 * Hb * CP * (1 + Real.exp (2 * δ)) * levelStep s aSeq β₀ Nc r j η X) =
      2 * Hb * CP * (1 + Real.exp (2 * δ)) * levelMean s aSeq β₀ Nc r (j + 1) η := by
    rw [levelMean_succ_of_measurable hs hs_conj aSeq β₀ Nc hj hη hηabs]
    exact levelMean_const_mul s aSeq β₀ Nc r j _ (fun X ↦ levelStep s aSeq β₀ Nc r j η X)
  have e4 : levelMean s aSeq β₀ Nc r j (fun X ↦
        2 * (CP * Hb) * E.indicator (fun _ ↦ (1 : ℝ)) X) =
      2 * (CP * Hb) * levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ)) :=
    levelMean_const_mul s aSeq β₀ Nc r j _ _
  linarith [h4, eL, e1, e3, e4]

/-! ## Section 4. The covariance of a level -/

/-- **(4) `levelCov_le_of_relativeW_weighted`.** THE COVARIANCE OF A LEVEL AGAINST A WEIGHT AT
    EACH OF ITS TWO LEVELS: for `j < r` and continuous `H`, `F` of the finest field with
    `|H| ≤ Hb`, a continuous `P` with `|P| ≤ CP` that reads the tree gauge on a region, a
    continuous `Q` with `|Q| ≤ Hb` constant along the links of a set `T` with
    `|towerBlock H (j + 1) - Q| ≤ ε towerBlock |H| (j + 1) + 2 Hb η`, and a measurable set `E`
    of fields of the level `j` off which the step has the relative mixing `RelativeW` with the
    number `δ`:
    `levelCov H F j ≤
      levelMean (j + 1) ((|towerBlock F (j + 1) - P| + ε |P|) towerBlock |H| (j + 1)) +
      levelMean j ((m |towerBlock F (j + 1) - P| + (exp (2 δ) (1 + ε) - 1) m |P|)
        towerBlock |H| j) +
      2 Hb CP (1 + exp (2 δ)) levelMean (j + 1) η + 2 CP Hb levelMean j 1_E`. -/
theorem levelCov_le_of_relativeW_weighted
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    (hNf : ∀ μ : Fin 4, scaleBox4D (j + 1) Nc μ = 2 * scaleBox4D j Nc μ)
    {H F : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hH : Continuous H) (hF : Continuous F)
    {P Q η : (Link4D (scaleBox4D (j + 1) Nc) → G) → ℝ} (hP : Continuous P)
    (hQ : Continuous Q) (hη : Measurable η)
    {CP Hb Cη : ℝ} (hHb : ∀ U, |H U| ≤ Hb) (hPb : ∀ U, |P U| ≤ CP)
    (hQb : ∀ U, |Q U| ≤ Hb) (hη0 : ∀ U, 0 ≤ η U) (hηb : ∀ U, η U ≤ Cη)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hBQ : ∀ U, |towerBlock s aSeq β₀ Nc r H (j + 1) U - Q U| ≤
      ε * towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) (j + 1) U + 2 * Hb * η U)
    (Λ_F : Finset (Site4D (scaleBox4D j Nc)))
    (T : Link4D (scaleBox4D (j + 1) Nc) → Prop) [DecidablePred T]
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hP_reads : ReadsTreeGaugeOn hNf Λ_F P)
    (hQ_off : ∀ (U : Link4D (scaleBox4D (j + 1) Nc) → G) (u : Subtype T → G),
      Q (patchLinks T u U) = Q U)
    {E : Set (Link4D (scaleBox4D j Nc) → G)} (hE : MeasurableSet E)
    (hrel : ∀ X : Link4D (scaleBox4D j Nc) → G, X ∉ E →
      RelativeW G hNf s (aSeq j) (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) Λ_F T δ X) :
    levelCov s aSeq β₀ Nc r H F j ≤
      levelMean s aSeq β₀ Nc r (j + 1)
          (fun U ↦ (|towerBlock s aSeq β₀ Nc r F (j + 1) U - P U| + ε * |P U|) *
            towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) (j + 1) U) +
          levelMean s aSeq β₀ Nc r j (fun X ↦
            (levelStep s aSeq β₀ Nc r j
                (fun U ↦ |towerBlock s aSeq β₀ Nc r F (j + 1) U - P U|) X +
                (Real.exp (2 * δ) * (1 + ε) - 1) *
                  levelStep s aSeq β₀ Nc r j (fun U ↦ |P U|) X) *
              towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) j X) +
        (2 * Hb * CP * (1 + Real.exp (2 * δ)) * levelMean s aSeq β₀ Nc r (j + 1) η +
          2 * (CP * Hb) * levelMean s aSeq β₀ Nc r j (E.indicator fun _ ↦ (1 : ℝ))) := by
  have hAc := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hF (j + 1) hj
  have hBc := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH (j + 1) hj
  have htBc := continuous_towerBlock hs hs_conj aSeq β₀ Nc r hH.abs (j + 1) hj
  obtain ⟨CA, hCA⟩ := exists_abs_le_of_continuous hAc
  have hBt : ∀ U, |towerBlock s aSeq β₀ Nc r H (j + 1) U| ≤
      towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) (j + 1) U :=
    abs_towerBlock_le_towerBlock_abs hs hs_conj aSeq β₀ Nc r hH (r - (j + 1)) (j + 1)
      (by omega)
  have htBb : ∀ U, towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) (j + 1) U ≤ Hb := fun U ↦
    (le_abs_self _).trans
      (abs_towerBlock_le_of_abs_le hs hs_conj aSeq β₀ Nc r hH.abs
        (fun U ↦ (abs_abs _).le.trans (hHb U)) (r - (j + 1)) (j + 1) (by omega) U)
  have h3 := levelMean_step_cov_le_weighted hs hs_conj aSeq β₀ Nc hj hNf hAc hBc hP hQ htBc
    hη hCA hPb hQb hBt htBb hη0 hηb hε hBQ Λ_F T hδ hP_reads hQ_off hE hrel
  have eCov : levelCov s aSeq β₀ Nc r H F j =
      levelMean s aSeq β₀ Nc r (j + 1)
          (fun U ↦ towerBlock s aSeq β₀ Nc r F (j + 1) U *
            towerBlock s aSeq β₀ Nc r H (j + 1) U) -
        levelMean s aSeq β₀ Nc r j (fun X ↦
          levelStep s aSeq β₀ Nc r j (towerBlock s aSeq β₀ Nc r F (j + 1)) X *
            levelStep s aSeq β₀ Nc r j (towerBlock s aSeq β₀ Nc r H (j + 1)) X) := by
    rw [levelCov_eq_sub hs hs_conj aSeq β₀ Nc hj hH hF]
    have e1 : (fun U ↦ towerBlock s aSeq β₀ Nc r H (j + 1) U *
          towerBlock s aSeq β₀ Nc r F (j + 1) U) =
        fun U ↦ towerBlock s aSeq β₀ Nc r F (j + 1) U *
          towerBlock s aSeq β₀ Nc r H (j + 1) U := funext fun U ↦ mul_comm _ _
    have e2 : (fun X ↦ towerBlock s aSeq β₀ Nc r H j X * towerBlock s aSeq β₀ Nc r F j X) =
        fun X ↦ levelStep s aSeq β₀ Nc r j (towerBlock s aSeq β₀ Nc r F (j + 1)) X *
          levelStep s aSeq β₀ Nc r j (towerBlock s aSeq β₀ Nc r H (j + 1)) X :=
      funext fun X ↦ by
        rw [congrFun (towerBlock_step s aSeq β₀ Nc hj H) X,
          congrFun (towerBlock_step s aSeq β₀ Nc hj F) X]
        exact mul_comm _ _
    rw [e1, e2]
  have key : ∀ X : Link4D (scaleBox4D j Nc) → G,
      towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) j X =
        levelStep s aSeq β₀ Nc r j (towerBlock s aSeq β₀ Nc r (fun U ↦ |H U|) (j + 1)) X :=
    fun X ↦ congrFun (towerBlock_step s aSeq β₀ Nc hj (fun U ↦ |H U|)) X
  rw [eCov]
  simp only [key]
  exact h3

end

end Aperanton.CovarianceOfALevelAgainstWeightsAtItsTwoLevelsFromTheRelativeMixingOfItsStep4D
