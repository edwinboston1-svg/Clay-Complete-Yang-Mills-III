/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ClassicalChainOfARingGroupAtCoarseFieldsThatDifferOnEveryShellForcesAndSources4D
/-!
# The frames of two coarse fields that differ on every shell, as moves of one another

Namespace `Aperanton.FramesOfTwoCoarseFieldsThatDifferOnEveryShellAsMovesOfOneAnother4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`shellForce`, `classicalFrames_displacement_of_shellForces` (root 2247);
`midConvexOn_classicalChain_sharp`, `exactFrame_of_classical_minimum_sharp` and the proof of
`stencil_point_at_exactFrame_sharp` (root 2150); `continuous_classicalChain` (root 2115);
`exists_min_with_growth` (root 2085); `growth points`, `movedBg`, `movedBg_chain_eq_of_growth`
and the proof of `frames_of_two_coarse_fields_sharp` (root 2180);
`sqrt_sum_weighted_sources_le` and the proof of `secondDiff_closed_of_first` (root 2177);
`sqrt_sum_sq_add_le_of_finset` (root 2107); `sqrt_sum_sq_le_sum_nonneg` (root 2245).

## What it proves

1. `shellCrossConst L z₀ r_in n H a V V' r`: the root of the sum over the shells `j` of a ring
   group of `n + 2` shells of the squares of `r ^ j shellForce j`; `shellCrossConst_nonneg`,
   `shellCrossConst_le_sum`.
2. `sqrt_sum_weighted_shell_sources_le`, `secondDiff_closed_of_first_shells`: the closed form
   of root 2177 of the sources of the second difference with numbers `γ j ≥ 0` on every
   shell: `(∑ r ^ j γ j + C₃ (Bh / 2) ^ 2 (r ^ 2 + 2) r / (r - 1)) / (κ₂ r ^ m)`.
3. `stencil_point_at_exactFrame_shells`: at an exact frame of `V`, for ANY coarse field `V'`
   aligned with the background, the classical part at `V'` grows from a point `x` of the box
   with `layerDist (n + 1 - m) x 0 ≤ shellCrossConst V V' r / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`
   and coordinates of size at most `shellCrossConst V V' r / (κ₀ / 2 - ℓ₁ (r - r⁻¹))`.
4. `frames_of_two_coarse_fields_shells`: THE FRAMES OF TWO COARSE FIELDS THAT DIFFER ON ANY SHELL
   ARE MOVES OF ONE ANOTHER: the statement of root 2180 with no hypothesis on where the two
   coarse fields differ and `shellCrossConst V₁ V₂ r` in the place of the constant of the
   innermost shell.

## The field it works towards

The hypothesis `FrameCurve` (root 2205) of the laws in the dial (roots 2223 to 2240) for a
curve of coarse fields that moves the links of a region of any radius: statement 4 gives the
frame at one coarse field as the frame at another moved by a point of its chart, of the
first order in the change of the coarse field on every shell; statement 2 is the closed form
that the second difference of three frames takes. Part (d1) of the rung asks the stiffness
of the integrated slice in every direction of the coarse chart of a region.

## The constant at the values its hypotheses force

`shellCrossConst V V' r ≤ ∑ r ^ j shellForce j`: for a change of the coarse matrices of the
total size `Δ` on the shells up to `ρ` it is at most `2 linkForceConst r ^ ρ Δ` (a coarse
link has two ends), about `1.2 * 10 ^ 6 |a| r ^ ρ Δ` at SU(2).

## Domain of the theorems

1 and 2: every group, every ring group. 3 and 4: groups with `SharpChartConvexity` and the
law of the radius (SU(2) has both); punctured ring groups of `n + 2` shells with a clean
collar; `0 < a_ker ≤ 1`.
-/

set_option autoImplicit false

namespace Aperanton.FramesOfTwoCoarseFieldsThatDifferOnEveryShellAsMovesOfOneAnother4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton.SlicesOfAPointOfTheChainAtTheLinksOfAShellAndTheGaugesOfAMoveOfTheFrame4D
open Aperanton.ClassicalChainOfARingGroupAtCoarseFieldsThatDifferOnEveryShellForcesAndSources4D

noncomputable section


open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D hiding flatLayerProj
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D
open Aperanton.PuncturedPotentialsAtTwoCoarseFields4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open scoped Matrix.Norms.Frobenius
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
open Aperanton.WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D
open Aperanton.PlaquetteTermOfTheChartFieldAsTheTraceOfAWordOnTheComplexifiedChart4D
open Aperanton.LinkActionOfTheKernelAsTracesOfWords4D
open Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D
open Aperanton.NormaliserOfSU2InTheDial4D
open Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
open Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D
open Aperanton.DilationDefectOfTheRegionalChartPotentialAsWordsNormalisersAndJacobians4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D

open Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
open Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D

open Aperanton.SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D
open Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
open Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D

open Aperanton.MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D
open Aperanton.MixedSecondAndThirdDifferencesOfATermOnAComplexChartByCauchyEstimates4D
open Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D

open Aperanton.MixedThirdDifferenceOfTheClassicalPartOfTheChartWithAConstantFreeOfTheLattice4D
open Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtSharpnessOne4D
open Aperanton.PointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFieldsAtSharpnessOne4D
open Aperanton.FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFields4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D

open Aperanton.ShellCouplingsOfTheClassicalChainAndItsChangeWithTheInnermostCoarseLinks4D
open Aperanton.SecondDifferenceOfThreePointsOfMinimumOfALayeredEnergyAsASystemOverTheLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D

open Aperanton.LayerForcesOfTheSecondDifferenceOfAChainEnergyAndThreeGrowthPointsOfAChain4D
open Aperanton.SecondDifferenceOfThreeGrowthPointsOfALayeredEnergyFromFunctionValues4D

open Aperanton.HeadSourceOfTheSecondDifferenceOfTheClassicalFramesAtThreeCoarseFields4D

open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
open Aperanton.ExactFrameOfTheClassicalChainAtTheBackgroundMovedToItsPointOfMinimum4D
open Aperanton.StencilOfCoarseFieldsAtAnExactFrameAndTheFramesOfItsClassicalPoints4D
open Aperanton.ExactFramesOfTheClassicalChainAndOfAStencilOfCoarseFieldsAtSharpnessOne4D

open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D

open Aperanton.FramesOfTwoCoarseFieldsAsMovesOfOneAnotherByTheClassicalPointsOfTheirCharts4D
open Aperanton.SecondDifferenceOfTheClassicalFramesOfACleanRingGroupAtThreeCoarseFields4D
open Aperanton.ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D

open Aperanton.MovesBetweenTheFramesOfThreeCoarseFieldsAndTheirSecondDifference4D
open Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D
open Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D
open Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D

open private puncturedOuterShells4D puncturedOuterShells4D_top puncturedOuterPairToFlatEquiv
  puncturedOuterPairEquiv_reads_flatLayerProj flatLayerProj_succ_pos_pasr
  flatLayerProj_succ_neg_pasr from
  Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D

open Aperanton.DisplacementAndSecondDifferenceOfGrowthPointsOfAChainWithForcesOnEveryLayer4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The weighted force of a change of the coarse field on every shell -/

/-- **The weighted force of the change of the coarse field from `V` to `V'` on a ring group of
    `n + 2` shells**: the root of the sum over the shells `j` of the squares of
    `r ^ j shellForce j`, the forces of the active coarse links of the ring group. -/
def shellCrossConst (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (a : ℝ)
    (V V' : Link4D Nc → G) (r : ℝ) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.range (n + 1 + 1),
    (r ^ j * shellForce L z₀ r_in a
      (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) V V' j) ^ 2)

theorem shellCrossConst_nonneg (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (a : ℝ)
    (V V' : Link4D Nc → G) (r : ℝ) : 0 ≤ shellCrossConst L z₀ r_in n H a V V' r :=
  Real.sqrt_nonneg _

/-- The weighted force is at most the sum over the shells of `r ^ j shellForce j`. -/
theorem shellCrossConst_le_sum (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc)) (a : ℝ)
    (V V' : Link4D Nc → G) {r : ℝ} (hr : 0 ≤ r) :
    shellCrossConst L z₀ r_in n H a V V' r ≤
      ∑ j ∈ Finset.range (n + 1 + 1), r ^ j * shellForce L z₀ r_in a
        (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) V V' j :=
  sqrt_sum_sq_le_sum_nonneg _ _ fun j _ ↦
    mul_nonneg (pow_nonneg hr j) (shellForce_nonneg L z₀ r_in a _ V V' j)

/-! ## Section 2. The sources of the second difference in closed form, with a source on every
shell -/

/-- **THE WEIGHTED SOURCES UNDER FIRST DIFFERENCES THAT DECAY WITH THE SHELL, WITH A SOURCE ON
    EVERY SHELL.** For `r > 1`, numbers `γ j ≥ 0` and `q j ≥ 0` with
    `q j ≤ B ^ 2 / r ^ (2 j)`: the root of the sum over `j < N` of the squares of
    `r ^ j (C₃ (q (j - 1) + q j + q (j + 1)) + γ j)` is at most
    `∑ r ^ j γ j + C₃ B ^ 2 (r ^ 2 + 2) r / (r - 1)`. -/
theorem sqrt_sum_weighted_shell_sources_le {N : ℕ} {r C₃ B : ℝ} (hr : 1 < r) (hC₃ : 0 ≤ C₃)
    (γ : ℕ → ℝ) (hγ : ∀ j, 0 ≤ γ j) (q : ℕ → ℝ) (hq0 : ∀ j, 0 ≤ q j)
    (hq : ∀ j, q j ≤ B ^ 2 * (r ^ (2 * j))⁻¹) :
    Real.sqrt (∑ j ∈ Finset.range N,
        (r ^ j * (C₃ * (q (j - 1) + q j + q (j + 1)) + γ j)) ^ 2) ≤
      ∑ j ∈ Finset.range N, r ^ j * γ j + C₃ * B ^ 2 * (r ^ 2 + 2) * (r / (r - 1)) := by
  have hr0 : 0 < r := by linarith
  have h1 := sqrt_sum_weighted_sources_le (N := N) (γ := 0) hr hC₃ (le_refl 0) q hq0 hq
  have h2 : Real.sqrt (∑ j ∈ Finset.range N, (r ^ j * γ j) ^ 2) ≤
      ∑ j ∈ Finset.range N, r ^ j * γ j :=
    sqrt_sum_sq_le_sum_nonneg _ _ fun j _ ↦ mul_nonneg (pow_nonneg hr0.le j) (hγ j)
  have e : ∑ j ∈ Finset.range N, (r ^ j * (C₃ * (q (j - 1) + q j + q (j + 1)) + γ j)) ^ 2 =
      ∑ j ∈ Finset.range N,
        (r ^ j * (C₃ * (q (j - 1) + q j + q (j + 1)) + if j = 0 then (0 : ℝ) else 0) +
          r ^ j * γ j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [ite_self, add_zero]
      ring
  rw [e]
  refine (sqrt_sum_sq_add_le_of_finset _ _ _).trans ?_
  linarith

/-- **THE SECOND DIFFERENCE OF THE FRAMES IN CLOSED FORM, WITH A SOURCE ON EVERY SHELL.** The
    statement `secondDiff_closed_of_first` of root 2177 with numbers `γ j ≥ 0` on the shells in
    the place of one number at the head: the bound is
    `(∑ r ^ j γ j + C₃ (Bh / 2) ^ 2 (r ^ 2 + 2) r / (r - 1)) / (κ₂ r ^ m)`. -/
theorem secondDiff_closed_of_first_shells {D : ℕ → ℕ} (n : ℕ) {r C₃ κ₂ Bh : ℝ}
    (hr : 1 < r)
    (hC₃ : 0 ≤ C₃) (γ : ℕ → ℝ) (hγ : ∀ j, 0 ≤ γ j) (hκ : 0 < κ₂)
    (x0 xp xm : Fin (flatDim D (n + 1)) → ℝ)
    (hB : ∀ j ≤ n + 1, layerDist (flatLay D (n + 1)) (n + 1 - j) xp xm ≤ Bh / r ^ j)
    (hmain : ∀ m ≤ n + 1,
      layerNorm (flatLay D (n + 1)) (n + 1 - m) (fun i ↦ xp i + xm i - 2 * x0 i) ≤
        Real.sqrt (∑ j ∈ Finset.range (n + 1 + 1),
          (r ^ j * (C₃ *
              (layerSq (revLay (flatLay D (n + 1)) (n + 1)) (j - 1)
                  (fun i ↦ (xp i - xm i) / 2) 0 +
                layerSq (revLay (flatLay D (n + 1)) (n + 1)) j
                  (fun i ↦ (xp i - xm i) / 2) 0 +
                layerSq (revLay (flatLay D (n + 1)) (n + 1)) (j + 1)
                  (fun i ↦ (xp i - xm i) / 2) 0) +
            γ j)) ^ 2) / (κ₂ * r ^ m)) :
    ∀ m ≤ n + 1,
      layerNorm (flatLay D (n + 1)) (n + 1 - m) (fun i ↦ xp i + xm i - 2 * x0 i) ≤
        (∑ j ∈ Finset.range (n + 1 + 1), r ^ j * γ j +
          C₃ * (Bh / 2) ^ 2 * (r ^ 2 + 2) * (r / (r - 1))) / (κ₂ * r ^ m) := by
  have hr0 : 0 < r := by linarith
  have hq0 : ∀ j, 0 ≤ layerSq (revLay (flatLay D (n + 1)) (n + 1)) j
      (fun i ↦ (xp i - xm i) / 2) 0 := fun j ↦ layerSq_nonneg _ _ _ _
  have hq : ∀ j, layerSq (revLay (flatLay D (n + 1)) (n + 1)) j
      (fun i ↦ (xp i - xm i) / 2) 0 ≤ (Bh / 2) ^ 2 * (r ^ (2 * j))⁻¹ := by
    intro j
    by_cases hj : j ≤ n + 1
    · rw [layerSq_half_sub]
      have h1 := hB j hj
      rw [← layerDist_revLay (flatLay D (n + 1)) (flatLay_le (n + 1)) hj] at h1
      have h0 := layerDist_nonneg (revLay (flatLay D (n + 1)) (n + 1)) j xp xm
      have h2 := pow_le_pow_left₀ h0 h1 2
      unfold layerDist at h2
      rw [Real.sq_sqrt (layerSq_nonneg _ _ _ _)] at h2
      have e : (Bh / r ^ j) ^ 2 / 4 = (Bh / 2) ^ 2 * (r ^ (2 * j))⁻¹ := by
        rw [pow_mul']
        ring
      rw [← e]
      linarith
    · have hz : layerSq (revLay (flatLay D (n + 1)) (n + 1)) j
          (fun i ↦ (xp i - xm i) / 2) 0 = 0 := by
        unfold layerSq
        refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right ?_
        change ¬(n + 1 - flatLay D (n + 1) i = j)
        omega
      rw [hz]
      positivity
  intro m hm
  exact (hmain m hm).trans (div_le_div_of_nonneg_right
    (sqrt_sum_weighted_shell_sources_le hr hC₃ γ hγ
      (fun j ↦ layerSq (revLay (flatLay D (n + 1)) (n + 1)) j
        (fun i ↦ (xp i - xm i) / 2) 0) hq0 hq)
    (mul_nonneg hκ.le (pow_nonneg hr0.le m)))

/-! ## Section 3. The classical point of a second coarse field at an exact frame -/

/-- **THE CLASSICAL POINT OF A SECOND COARSE FIELD AT AN EXACT FRAME, FOR COARSE FIELDS THAT DIFFER
    ON ANY SHELL.** Under the law of the radius there is `r_0 > 0`, `r_0 ≤ 1 / 4032`, such
    that: for a punctured ring group with a clean collar and ANY two coarse fields `V`, `V'`
    aligned with the background, where zero is a point from which the centred classical part
    of the chain at `V` grows like `κ₀ / 4` times the square of the distance (an exact frame
    of `V`): for every `r ≥ 1` with `ℓ₁ (r - r⁻¹) < κ₀ / 2` the classical part at `V'` has a
    point `x` of the box with that growth, with
    `layerDist (n + 1 - m) x 0 ≤ shellCrossConst V V' r / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)` on the
    `m`-th shell from the inside, and every coordinate of `x` at most
    `shellCrossConst V V' r / (κ₀ / 2 - ℓ₁ (r - r⁻¹))` in size. -/
theorem stencil_point_at_exactFrame_shells (L : IsCompactConnectedSimpleLieGroup G)
    (hS : SharpChartConvexity L) (hlaw : RadiusNormaliserLaw L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker r_sf r_plaq r_align : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (V V' : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 →
        0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          a_ker / 10 ^ 18 →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V' ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V 0 +
              a_ker / (16 * 10 ^ 8) / 4 *
                ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                  (n + 1)) → ℝ) i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) →
        ∀ r : ℝ, 1 ≤ r →
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) <
            a_ker / (16 * 10 ^ 8) / 2 →
          ∃ x : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) ∧
            (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
              (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' x +
                  a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - x i) ^ 2 ≤
                classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' z) ∧
            (∀ m ≤ n + 1,
              layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                  (n + 1 - m) x 0 ≤
                shellCrossConst L z₀ r_in n H a_ker V V' r /
                  ((a_ker / (16 * 10 ^ 8) / 2 -
                    annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
            ∀ i, |x i| ≤ shellCrossConst L z₀ r_in n H a_ker V V' r /
              (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hdisp⟩ :=
    classicalFrames_displacement_of_shellForces L hS hlaw
  obtain ⟨r_b, hrb_pos, -, -, hmc⟩ := midConvexOn_classicalChain_sharp L hS hlaw
  refine ⟨min r_a r_b, lt_min hra_pos hrb_pos, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r_plaq r_align W_bg W_out V V'
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
    halign' hzero r hr hδ
  obtain ⟨x, hx, hgx⟩ := exists_min_with_growth (by linarith : -r_sf ≤ r_sf)
    (continuous_classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V')
    (hmc hNf z₀ r_in n H W_bg W_out V' ha_pos ha_max hrsf_pos hrplaq hralign
      (hrm_le.trans (min_le_right _ _)) hr_cap hcollar_cap hplaq_col halign')
  have h0box : ∀ i, (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
      (n + 1)) → ℝ) i ∈ Set.Icc (-r_sf) r_sf := fun _ ↦
    ⟨by rw [Pi.zero_apply]; linarith, by rw [Pi.zero_apply]; linarith⟩
  have hlay : ∀ m ≤ n + 1,
      layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1 - m)
          x 0 ≤
        shellCrossConst L z₀ r_in n H a_ker V V' r /
          ((a_ker / (16 * 10 ^ 8) / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) :=
    hdisp hNf z₀ r_in n H W_bg W_out V V' ha_pos ha_max hrsf_pos hrplaq hralign
      (hrm_le.trans (min_le_left _ _)) hr_cap hcollar_cap hplaq_col halign x 0 hx h0box hgx
      hzero r hr hδ
  have hgap : 0 < a_ker / (16 * 10 ^ 8) / 2 -
      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) := by linarith
  refine ⟨x, hx, hgx, hlay, fun i ↦ ?_⟩
  have hk := flatLay_le (D := puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) i
  have hm := hlay (n + 1 - flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) i)
    (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hk] at hm
  have h1 := abs_sub_le_layerDist
    (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) x 0 i
  rw [Pi.zero_apply, sub_zero] at h1
  refine (h1.trans hm).trans ?_
  have hC := shellCrossConst_nonneg L z₀ r_in n H a_ker V V' r
  have hrm : (1 : ℝ) ≤ r ^ (n + 1 -
      flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) i) := one_le_pow₀ hr
  exact div_le_div_of_nonneg_left hC hgap (le_mul_of_one_le_right hgap.le hrm)

/-! ## Section 4. The frames of two coarse fields that differ on any shell -/

/-- **THE FRAMES OF TWO COARSE FIELDS THAT DIFFER ON ANY SHELL ARE MOVES OF ONE ANOTHER BY THE
    CLASSICAL POINT OF THE CHART.** The statement `frames_of_two_coarse_fields_sharp` of root
    2180 for ANY two coarse fields `V₁`, `V₂` aligned with the background, with
    `shellCrossConst V₁ V₂ r` in the place of the constant of the innermost shell: in the
    chart of the background moved to `x₁` the classical part at `V₁` grows from zero, the
    classical part at `V₂` grows from a point `d` with
    `layerDist (n + 1 - m) d 0 ≤ shellCrossConst V₁ V₂ r / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)` on the
    `m`-th shell from the inside, and THE BACKGROUND MOVED TO `x₁` AND THEN TO `d` IS THE
    BACKGROUND MOVED TO `x₂`. -/
theorem frames_of_two_coarse_fields_shells (L : IsCompactConnectedSimpleLieGroup G)
    (hS : SharpChartConvexity L) (hlaw : RadiusNormaliserLaw L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker r_sf r' r_s r_plaq r_align : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (V₁ V₂ : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 →
        0 ≤ r' → r' < r_sf → 0 < r_s → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_0 →
        6 * (Real.sqrt (blockFibreLieDim L : ℝ) * r') ≤ r_sf →
        6 * (Real.sqrt (blockFibreLieDim L : ℝ) * r') ≤ r_s →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s +
            (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) ≤
          a_ker / 10 ^ 18 →
        2 * (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V₁ ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V₂ ℓ)).1.1) - 1) ≤ 2 * r_align) →
        ∀ x₁ x₂ : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, |x₁ i| ≤ r') → (∀ i, |x₂ i| ≤ r') →
          (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V₁ x₁ +
                a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - x₁ i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V₁ z) →
          (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V₂ x₂ +
                a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - x₂ i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V₂ z) →
          ∀ r : ℝ, 1 ≤ r →
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2 →
            shellCrossConst L z₀ r_in n H a_ker V₁ V₂ r /
                (a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) ≤ r' →
            ∃ d : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
              (∀ i, d i ∈ Set.Icc (-r_s) r_s) ∧
              (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
                (∀ i, z i ∈ Set.Icc (-r_s) r_s) →
                classicalChain L hNf z₀ r_in (n + 1) H a_ker
                    (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                      (fun i ↦ x₁ (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                    W_out V₁ 0 +
                  a_ker / (16 * 10 ^ 8) / 4 *
                    ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                      (n + 1)) → ℝ) i) ^ 2 ≤
                classicalChain L hNf z₀ r_in (n + 1) H a_ker
                  (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                    (fun i ↦ x₁ (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                  W_out V₁ z) ∧
              (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
                (∀ i, z i ∈ Set.Icc (-r_s) r_s) →
                classicalChain L hNf z₀ r_in (n + 1) H a_ker
                    (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                      (fun i ↦ x₁ (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                    W_out V₂ d +
                  a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - d i) ^ 2 ≤
                classicalChain L hNf z₀ r_in (n + 1) H a_ker
                  (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                    (fun i ↦ x₁ (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                  W_out V₂ z) ∧
              (∀ m ≤ n + 1,
                layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                    (n + 1 - m) d 0 ≤
                  shellCrossConst L z₀ r_in n H a_ker V₁ V₂ r /
                    ((a_ker / (16 * 10 ^ 8) / 2 -
                      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
              (∀ i, |d i| ≤ shellCrossConst L z₀ r_in n H a_ker V₁ V₂ r /
                (a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹))) ∧
              movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
                  (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                    (fun i ↦ x₁ (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out
                  (fun i ↦ d (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) =
                movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                  (fun i ↦ x₂ (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hpoint⟩ := stencil_point_at_exactFrame_shells L hS hlaw
  obtain ⟨r_b, hrb_pos, -, -, hframe⟩ := exactFrame_of_classical_minimum_sharp L hS hlaw
  obtain ⟨ρ, hρ_pos, hρ10, hρ⟩ :=
    exists_composeRadius (carrierRange L) (isClosed_carrierRange L)
  refine ⟨min (min r_a r_b) ρ, lt_min (lt_min hra_pos hrb_pos) hρ_pos,
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hra_lt,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_s r_plaq r_align W_bg W_out V₁ V₂
    ha_pos ha_max hr'0 hr'lt hrs_pos hrplaq hralign hrm_sf hrm_s h6sf h6s hr_cap' hcollar_cap'
    hplaq_col halign₁ halign₂ x₁ x₂ hx₁ hx₂ hg₁ hg₂ r hr hδ hicc
  have hsq0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) := Real.sqrt_nonneg _
  have hκ₀ : 0 < a_ker / (16 * 10 ^ 8) := div_pos ha_pos (by norm_num)
  have hmr0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r' := mul_nonneg hsq0 hr'0
  have hr'sf : Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf := mul_le_mul_of_nonneg_left hr'lt.le hsq0
  have hrm_b : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_b :=
    hrm_sf.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrms_a : Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_a :=
    hrm_s.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrms_b : Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_b :=
    hrm_s.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr'ρ : Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤ ρ :=
    (hr'sf.trans hrm_sf).trans (min_le_right _ _)
  have hr'10 : Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤ 1 / 10 := hr'ρ.trans hρ10
  have hmin₁ : ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
      (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V₁ x₁ ≤
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V₁ z := by
    intro z hz
    have h := hg₁ z hz
    have h0 : 0 ≤ a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - x₁ i) ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith
  obtain ⟨-, -, hzero⟩ := hframe hNf z₀ r_in n H W_bg W_out V₁ x₁ ha_pos ha_max hr'0 hr'lt
    hrs_pos hrplaq hralign hrm_b hrms_b hr_cap' hcollar_cap' hplaq_col halign₁ hx₁ hmin₁
  have hxbox : ∀ i, (fun i ↦ x₁ (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) i ∈
      Set.Icc (-r') r' := fun i ↦ abs_le.mp (hx₁ _)
  obtain ⟨d, hd, hgd, hlay, hds⟩ := hpoint hNf z₀ r_in n H
    (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
      (fun i ↦ x₁ (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out V₁ V₂
    ha_pos ha_max hrs_pos (add_nonneg hrplaq (mul_nonneg (by norm_num) hmr0))
    (add_nonneg hralign (mul_nonneg (by norm_num) hmr0)) hrms_a hr_cap' hcollar_cap'
    (fun p hp ↦ movedBg_plaquette_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
      hr'0 hr'10 _ hxbox p (hplaq_col p hp))
    (fun ℓ hℓ η hη σ ↦ movedBg_aligned_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg
      W_out hr'0 hr'10 _ hxbox ℓ η σ (carrierOnto L (V₁ ℓ)) (halign₁ ℓ hℓ η hη σ))
    (fun ℓ hℓ η hη σ ↦ movedBg_aligned_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg
      W_out hr'0 hr'10 _ hxbox ℓ η σ (carrierOnto L (V₂ ℓ)) (halign₂ ℓ hℓ η hη σ))
    hzero r hr hδ
  have hd' : ∀ i, |d i| ≤ r' := fun i ↦ (hds i).trans hicc
  have htr := movedBg_chain_eq_of_growth L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V₂ hρ10 hρ
    (by linarith : 0 < a_ker / (16 * 10 ^ 8) / 4) hr'0 hr'0 hr'ρ hr'ρ
    (by linarith) h6s x₁ x₂ d hx₁ hx₂ hd' hg₂
    (fun z hz ↦ by
      have h := hgd z hz
      have h0 : 0 ≤ a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - d i) ^ 2 :=
        mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      linarith)
  exact ⟨d, hd, hzero, hgd, hlay, hds, htr⟩

end

end Aperanton.FramesOfTwoCoarseFieldsThatDifferOnEveryShellAsMovesOfOneAnother4D
