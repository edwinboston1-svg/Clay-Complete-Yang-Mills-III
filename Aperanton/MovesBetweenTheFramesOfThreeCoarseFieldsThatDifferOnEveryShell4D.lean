/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FramesOfTwoCoarseFieldsThatDifferOnEveryShellAsMovesOfOneAnother4D
/-!
# The moves between the frames of three coarse fields that differ on every shell

Namespace `Aperanton.MovesBetweenTheFramesOfThreeCoarseFieldsThatDifferOnEveryShell4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`frames_of_two_coarse_fields_shells`, `stencil_point_at_exactFrame_shells`,
`secondDiff_closed_of_first_shells`, `shellCrossConst` (root 2249);
`classicalFrames_secondDifference_of_shellSources`, `shellSource` (root 2247); the proofs of
`frame_moves_of_three_coarse_fields_sharp` and `exists_frame_points_of_family_sharp`
(root 2183); `movedBg`, `movedBg_plaquette_le`, `movedBg_aligned_le` (roots 2118, 2121);
`sum_eq_sum_layers` (root 2091); `sum_inv_pow_le` (root 2177).

## What it proves

1. `shellSource_mono`: the source of a shell grows with the length `Hs`.
2. `frame_moves_of_three_coarse_fields_shells`: THE MOVES BETWEEN THE FRAMES OF THREE COARSE
   FIELDS THAT DIFFER ON ANY SHELL. For a group with `SharpChartConvexity` and the law of the
   radius, a punctured ring group with a clean collar at a background `W`, ANY three coarse
   fields `V`, `Vp`, `Vm` aligned with it and the points `x0`, `xp`, `xm` from which their
   classical chains grow: there are points `dp`, `dm` of the chart of the background moved
   to `x0` with `movedBg (movedBg W x0) dp = movedBg W xp`,
   `movedBg (movedBg W x0) dm = movedBg W xm`; on the `m`-th shell from the inside
   `layerDist dp 0 ≤ c_p / (κ₂ r ^ m)`, `layerDist dm 0 ≤ c_m / (κ₂ r ^ m)` and
   `layerNorm (dp + dm) ≤ (∑ r ^ j shellSource j + C₃ (Bh / 2) ^ 2 (r ^ 2 + 2) r / (r - 1)) /
   (κ₂ r ^ m)`, with `c_p`, `c_m` the constants `shellCrossConst V Vp r`, `… V Vm r`,
   `κ₂ = κ₀ / 2 - ℓ₁ (r - r⁻¹)`, `Bh = (c_p + c_m) / κ₂`, `shellSource j` at the length
   `Bh r / (r - 1)`, `C₃ = classicalThirdConst a_ker`, `r > 1`.
3. `exists_frame_points_of_family_shells`: at an exact frame of a coarse field `V`, every
   family `Vc` of coarse fields aligned with the background has a family `X` of points of
   the chain from which the classical chains at `Vc s` grow, with
   `layerDist (X s) 0 ≤ shellCrossConst V (Vc s) r / (κ₂ r ^ m)` on the `m`-th shell.

## The field it works towards

The hypothesis `FrameCurve` (root 2205) of the laws in the dial (roots 2223 to 2240) for a
curve of coarse fields that moves the links of a region of any radius, with `r_in = 0`
allowed: for a curve `Vc` with the points `X s` of statement 3 and the backgrounds
`Bg s = movedBg W (X s)`, statement 2 at `x0 = X s`, `xp = X (s + τ)`, `xm = X (s - τ)` gives
the frames at `s ± τ` as the frame at `s` moved by `dp`, `dm`, of the first order in the
step on every shell, and their sum of the second order. Part (d1) of the rung asks the
stiffness of the integrated slice in every direction of the coarse chart of a region.

## The constant at the values its hypotheses force

For a curve with the step `τ`, `c_p` and `c_m` are of the order `τ`, so `Bh` is of the order
`τ`; `shellSource j` holds `120` times the second difference of the coarse matrices (order
`τ ^ 2`) plus `7200 sqrt m Bh r / (r - 1)` times their first difference (order `τ ^ 2`), and
`C₃ (Bh / 2) ^ 2` is of the order `τ ^ 2`: the sum `dp + dm` is of the second order on every
shell. For a change on the shells up to `ρ` the sums over the shells hold the factor
`r ^ ρ`; no number of shells, no side of the lattice and no coupling enters.

## Domain of the theorems

Groups with `SharpChartConvexity` and the law of the radius (SU(2) has both); punctured ring
groups of `n + 2` shells with a clean collar; `0 < a_ker ≤ 1`; `r > 1` in statement 2.
-/

set_option autoImplicit false

namespace Aperanton.MovesBetweenTheFramesOfThreeCoarseFieldsThatDifferOnEveryShell4D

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
open Aperanton.FramesOfTwoCoarseFieldsThatDifferOnEveryShellAsMovesOfOneAnother4D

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
open Aperanton.ClassicalChainOfARingGroupAtCoarseFieldsThatDifferOnEveryShellForcesAndSources4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The source of a shell grows with the length -/

/-- The source of a shell grows with the length `Hs`. -/
theorem shellSource_mono (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in : ℕ) (a : ℝ) (S : Finset (Link4D Nc))
    (V Vp Vm : Link4D Nc → G) {Hs Hs' : ℝ} (h : Hs ≤ Hs') (j : ℕ) :
    shellSource L z₀ r_in a S V Vp Vm Hs j ≤ shellSource L z₀ r_in a S V Vp Vm Hs' j := by
  unfold shellSource
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  by_cases hQ : LinkEndAt z₀ r_in ℓ j
  · rw [ite_eq_left hQ, ite_eq_left hQ]
    have h2 := mul_le_mul_of_nonneg_left h (linkSourceTwo_nonneg L a V Vp Vm ℓ)
    linarith
  · rw [ite_eq_right hQ, ite_eq_right hQ]

/-! ## Section 2. The moves between the frames of three coarse fields that differ on any
shell -/

/-- **THE MOVES BETWEEN THE FRAMES OF THREE COARSE FIELDS THAT DIFFER ON ANY SHELL, AND THEIR
    SECOND DIFFERENCE.** The statement `frame_moves_of_three_coarse_fields_sharp` of root 2183
    for ANY three coarse fields `V`, `Vp`, `Vm` aligned with the background: there are two
    points `dp`, `dm` of the chart of the background moved to `x0` such that that background
    moved to `dp` is the background moved to `xp`, moved to `dm` it is the background moved
    to `xm`; on the `m`-th shell from the inside `dp` and `dm` are at most
    `shellCrossConst / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`, and THEIR SUM IS AT MOST
    `(∑ r ^ j shellSource j + C₃ (Bh / 2) ^ 2 (r ^ 2 + 2) r / (r - 1)) /
    ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`, `Bh` the sum of the two constants over
    `κ₀ / 2 - ℓ₁ (r - r⁻¹)`, `shellSource j` at the length `Bh r / (r - 1)`,
    `C₃ = classicalThirdConst`. -/
theorem frame_moves_of_three_coarse_fields_shells (L : IsCompactConnectedSimpleLieGroup G)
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
        (V Vp Vm : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 →
        0 ≤ r' → r' < r_sf → 0 < r_s → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * (2 * r_s) ≤ radBall L.repDim / 24 →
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
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (Vp ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (Vm ℓ)).1.1) - 1) ≤ 2 * r_align) →
        ∀ x0 xp xm : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, |x0 i| ≤ r') → (∀ i, |xp i| ≤ r') → (∀ i, |xm i| ≤ r') →
          (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V x0 +
                a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - x0 i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) →
          (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vp xp +
                a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - xp i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vp z) →
          (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vm xm +
                a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - xm i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vm z) →
          ∀ r : ℝ, 1 < r →
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2 →
            shellCrossConst L z₀ r_in n H a_ker V Vp r /
                (a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) ≤ r' →
            shellCrossConst L z₀ r_in n H a_ker V Vm r /
                (a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) ≤ r' →
            ∃ dp dm : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
              movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
                  (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                    (fun i ↦ x0 (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out
                  (fun i ↦ dp (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) =
                movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                  (fun i ↦ xp (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) ∧
              movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
                  (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                    (fun i ↦ x0 (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out
                  (fun i ↦ dm (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) =
                movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                  (fun i ↦ xm (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) ∧
              (∀ m ≤ n + 1,
                layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                    (n + 1 - m) dp 0 ≤
                  shellCrossConst L z₀ r_in n H a_ker V Vp r /
                    ((a_ker / (16 * 10 ^ 8) / 2 -
                      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
              (∀ m ≤ n + 1,
                layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                    (n + 1 - m) dm 0 ≤
                  shellCrossConst L z₀ r_in n H a_ker V Vm r /
                    ((a_ker / (16 * 10 ^ 8) / 2 -
                      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
              (∀ m ≤ n + 1,
                layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                    (n + 1 - m) (fun i ↦ dp i + dm i) ≤
                  (∑ j ∈ Finset.range (n + 1 + 1), r ^ j * shellSource L z₀ r_in a_ker
                      (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) V Vp Vm
                      ((shellCrossConst L z₀ r_in n H a_ker V Vp r +
                          shellCrossConst L z₀ r_in n H a_ker V Vm r) /
                        (a_ker / (16 * 10 ^ 8) / 2 -
                          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * (r / (r - 1))) j +
                    classicalThirdConst L a_ker *
                      ((shellCrossConst L z₀ r_in n H a_ker V Vp r +
                          shellCrossConst L z₀ r_in n H a_ker V Vm r) /
                        (a_ker / (16 * 10 ^ 8) / 2 -
                          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) / 2) ^ 2 *
                      (r ^ 2 + 2) * (r / (r - 1))) /
                    ((a_ker / (16 * 10 ^ 8) / 2 -
                      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
              (∀ i, |dp i| ≤ shellCrossConst L z₀ r_in n H a_ker V Vp r /
                (a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹))) ∧
              (∀ i, |dm i| ≤ shellCrossConst L z₀ r_in n H a_ker V Vm r /
                (a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹))) := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hA⟩ := frames_of_two_coarse_fields_shells L hS hlaw
  obtain ⟨r_b, hrb_pos, -, -, hB⟩ := classicalFrames_secondDifference_of_shellSources L hS hlaw
  refine ⟨min r_a r_b, lt_min hra_pos hrb_pos, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_s r_plaq r_align W_bg W_out V Vp Vm
    ha_pos ha_max hr'0 hr'lt hrs_pos hrplaq hralign hrm_sf hrm_s hsmall h6sf h6s hr_cap'
    hcollar_cap' hplaq_col halign halignp halignm x0 xp xm hx0 hxp hxm hg0 hgp hgm
    r hr hδ hiccp hiccm
  have hsq0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) := Real.sqrt_nonneg _
  have hsq1 : 1 ≤ Real.sqrt (blockFibreLieDim L : ℝ) := one_le_sqrt_lieDim L
  have hmr0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r' := mul_nonneg hsq0 hr'0
  have hr'm : r' ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r' := le_mul_of_one_le_left hr'0 hsq1
  have hgap : 0 < a_ker / (16 * 10 ^ 8) / 2 -
      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) := by linarith
  have hr'10 : Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤ 1 / 10 := by
    have h1 : Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf := mul_le_mul_of_nonneg_left hr'lt.le hsq0
    have h2 := hrm_sf.trans ((min_le_left _ _).trans hra_le)
    linarith
  obtain ⟨dp, -, hzero, hgdp, hlayp, hdps, hmovp⟩ := hA hNf z₀ r_in n H W_bg W_out V Vp ha_pos
    ha_max hr'0 hr'lt hrs_pos hrplaq hralign (hrm_sf.trans (min_le_left _ _))
    (hrm_s.trans (min_le_left _ _)) h6sf h6s hr_cap' hcollar_cap' hplaq_col halign halignp
    x0 xp hx0 hxp hg0 hgp r hr.le hδ hiccp
  obtain ⟨dm, -, -, hgdm, hlaym, hdms, hmovm⟩ := hA hNf z₀ r_in n H W_bg W_out V Vm ha_pos
    ha_max hr'0 hr'lt hrs_pos hrplaq hralign (hrm_sf.trans (min_le_left _ _))
    (hrm_s.trans (min_le_left _ _)) h6sf h6s hr_cap' hcollar_cap' hplaq_col halign halignm
    x0 xm hx0 hxm hg0 hgm r hr.le hδ hiccm
  have hdp' : ∀ i, |dp i| ≤ r' := fun i ↦ (hdps i).trans hiccp
  have hdm' : ∀ i, |dm i| ≤ r' := fun i ↦ (hdms i).trans hiccm
  have hxbox : ∀ i, (fun i ↦ x0 (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) i ∈
      Set.Icc (-r') r' := fun i ↦ abs_le.mp (hx0 _)
  have hmain := hB hNf z₀ r_in n H
    (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
      (fun i ↦ x0 (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out V Vp Vm
    ha_pos ha_max hrs_pos (add_nonneg hrplaq (mul_nonneg (by norm_num) hmr0))
    (add_nonneg hralign (mul_nonneg (by norm_num) hmr0)) (hrm_s.trans (min_le_right _ _))
    hsmall hr_cap' hcollar_cap'
    (fun p hp ↦ movedBg_plaquette_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
      hr'0 hr'10 _ hxbox p (hplaq_col p hp))
    (fun ℓ hℓ η hη σ ↦ movedBg_aligned_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg
      W_out hr'0 hr'10 _ hxbox ℓ η σ (carrierOnto L (V ℓ)) (halign ℓ hℓ η hη σ))
    hr'0
    (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ) dp dm
    (fun i ↦ by
      rw [Pi.zero_apply]
      exact ⟨by linarith, by linarith⟩)
    (fun i ↦ ⟨by linarith [(abs_le.mp (hdp' i)).1], by linarith [(abs_le.mp (hdp' i)).2]⟩)
    (fun i ↦ ⟨by linarith [(abs_le.mp (hdm' i)).1], by linarith [(abs_le.mp (hdm' i)).2]⟩)
    (fun i ↦ by
      rw [abs_le]
      have h1 := abs_le.mp (hdp' i)
      have h2 := abs_le.mp (hdm' i)
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    hzero hgdp hgdm r hr.le hδ
  have hBh : ∀ j ≤ n + 1,
      layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1 - j)
          dp dm ≤
        (shellCrossConst L z₀ r_in n H a_ker V Vp r +
            shellCrossConst L z₀ r_in n H a_ker V Vm r) /
          (a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) /
          r ^ j := by
    intro j hj
    have h1 := layerDist_triangle
      (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1 - j) dp 0 dm
    have h2 := hlayp j hj
    have h3 := hlaym j hj
    rw [layerDist_comm] at h3
    have hrj : 0 < r ^ j := pow_pos (by linarith) j
    have e : ∀ A B g q : ℝ, A / (g * q) + B / (g * q) = (A + B) / g / q := by
      intro A B g q
      rw [div_div, add_div]
    have e' := e (shellCrossConst L z₀ r_in n H a_ker V Vp r)
      (shellCrossConst L z₀ r_in n H a_ker V Vm r)
      (a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) (r ^ j)
    linarith
  have hBh0 : 0 ≤ (shellCrossConst L z₀ r_in n H a_ker V Vp r +
      shellCrossConst L z₀ r_in n H a_ker V Vm r) /
      (a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) :=
    div_nonneg (add_nonneg (shellCrossConst_nonneg L z₀ r_in n H a_ker V Vp r)
      (shellCrossConst_nonneg L z₀ r_in n H a_ker V Vm r)) hgap.le
  have hlayK : ∀ i, flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) i <
      n + 1 + 1 := fun i ↦
    Nat.lt_succ_of_le (flatLay_le (D := puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) i)
  have hEu : Real.sqrt (∑ i, (dp i - dm i) ^ 2) ≤
      (shellCrossConst L z₀ r_in n H a_ker V Vp r +
          shellCrossConst L z₀ r_in n H a_ker V Vm r) /
        (a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) *
        (r / (r - 1)) := by
    have e1 : ∑ i, (dp i - dm i) ^ 2 = ∑ k ∈ Finset.range (n + 1 + 1),
        layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) k
          dp dm ^ 2 := by
      rw [sum_eq_sum_layers (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
        hlayK]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact (layerDist_sq (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) k
        dp dm).symm
    rw [e1]
    refine (sqrt_sum_sq_le_sum_nonneg _ _ fun k _ ↦ layerDist_nonneg _ k dp dm).trans ?_
    rw [← Finset.sum_range_reflect]
    have hterm : ∀ j ∈ Finset.range (n + 1 + 1),
        layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
            (n + 1 + 1 - 1 - j) dp dm ≤
          (shellCrossConst L z₀ r_in n H a_ker V Vp r +
              shellCrossConst L z₀ r_in n H a_ker V Vm r) /
            (a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) *
            (r ^ j)⁻¹ := by
      intro j hj
      have hj' : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have e : n + 1 + 1 - 1 - j = n + 1 - j := by omega
      rw [e]
      exact (hBh j hj').trans (le_of_eq (div_eq_mul_inv _ _))
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inv_pow_le hr (n + 1 + 1)) hBh0
  have hcl := secondDiff_closed_of_first_shells n hr (classicalThirdConst_nonneg L a_ker)
    (shellSource L z₀ r_in a_ker
      (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) V Vp Vm
      (Real.sqrt (∑ i, (dp i - dm i) ^ 2)))
    (fun j ↦ shellSource_nonneg L z₀ r_in a_ker _ V Vp Vm (Real.sqrt_nonneg _) j)
    hgap (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ) dp dm
    hBh hmain
  have hsum : ∑ j ∈ Finset.range (n + 1 + 1), r ^ j * shellSource L z₀ r_in a_ker
        (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) V Vp Vm
        (Real.sqrt (∑ i, (dp i - dm i) ^ 2)) j ≤
      ∑ j ∈ Finset.range (n + 1 + 1), r ^ j * shellSource L z₀ r_in a_ker
        (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) V Vp Vm
        ((shellCrossConst L z₀ r_in n H a_ker V Vp r +
            shellCrossConst L z₀ r_in n H a_ker V Vm r) /
          (a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) *
          (r / (r - 1))) j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (shellSource_mono L z₀ r_in a_ker _ V Vp Vm hEu j) (pow_nonneg (by linarith) j)
  have efun : (fun i ↦ dp i + dm i -
      2 * (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ) i) =
      fun i ↦ dp i + dm i := by
    funext i
    rw [Pi.zero_apply, mul_zero, sub_zero]
  refine ⟨dp, dm, hmovp, hmovm, hlayp, hlaym, fun m hm ↦ ?_, hdps, hdms⟩
  have h := hcl m hm
  rw [efun] at h
  exact h.trans (div_le_div_of_nonneg_right (by linarith)
    (mul_nonneg hgap.le (pow_nonneg (by linarith) m)))

/-! ## Section 3. The points of the frames of a family of coarse fields that differ on any
shell -/

/-- **THE POINTS OF THE FRAMES OF A FAMILY OF COARSE FIELDS THAT DIFFER ON ANY SHELL.** The
    statement `exists_frame_points_of_family_sharp` of root 2183 for ANY family `Vc` of coarse
    fields aligned with the background, with `shellCrossConst V (Vc s) r` in the place of the
    constant of the innermost shell. -/
theorem exists_frame_points_of_family_shells (L : IsCompactConnectedSimpleLieGroup G)
    (hS : SharpChartConvexity L) (hlaw : RadiusNormaliserLaw L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker r_sf r' r_plaq r_align : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (V : Link4D Nc → G) {ι : Type*} (Vc : ι → Link4D Nc → G),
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
        (∀ s : ι, ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (Vc s ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V 0 +
              a_ker / (16 * 10 ^ 8) / 4 *
                ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                  (n + 1)) → ℝ) i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) →
        ∀ r : ℝ, 1 ≤ r →
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2 →
          (∀ s : ι, shellCrossConst L z₀ r_in n H a_ker V (Vc s) r /
            (a_ker / (16 * 10 ^ 8) / 2 -
              annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) ≤ r') →
          ∃ X : ι → Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            ∀ s : ι,
              (∀ i, |X s i| ≤ r') ∧
              (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
                (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
                classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) (X s) +
                    a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - X s i) ^ 2 ≤
                  classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) z) ∧
              ∀ m ≤ n + 1,
                layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                    (n + 1 - m) (X s) 0 ≤
                  shellCrossConst L z₀ r_in n H a_ker V (Vc s) r /
                    ((a_ker / (16 * 10 ^ 8) / 2 -
                      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hpoint⟩ := stencil_point_at_exactFrame_shells L hS hlaw
  refine ⟨r_a, hra_pos, hra_lt, hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_plaq r_align W_bg W_out V ι Vc
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign halignc
    hzero r hr hδ hicc
  choose X hX using fun s : ι ↦ hpoint hNf z₀ r_in n H W_bg W_out V (Vc s) ha_pos ha_max
    hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign (halignc s)
    hzero r hr hδ
  refine ⟨X, fun s ↦ ?_⟩
  obtain ⟨-, hgrow, hlay, hcoord⟩ := hX s
  exact ⟨fun i ↦ (hcoord i).trans (hicc s), hgrow, hlay⟩

end

end Aperanton.MovesBetweenTheFramesOfThreeCoarseFieldsThatDifferOnEveryShell4D
