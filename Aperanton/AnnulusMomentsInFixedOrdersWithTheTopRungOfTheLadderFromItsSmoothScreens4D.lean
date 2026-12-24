/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TopLevelDifferenceOfALadderInFixedOrdersFromTheSmoothScreensOfTheLevelBelow4D
import Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D

/-!
# The moments of the annulus mean of the plaquette cell field, in fixed orders, with the top
rung of the ladder from its smooth screens

Namespace
`Aperanton.AnnulusMomentsInFixedOrdersWithTheTopRungOfTheLadderFromItsSmoothScreens4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

`annulus_moment_of_rung_contractions_and_level_differences` (root 2455) and
`topLevelDiff_moment_of_screens` (the top rung in fixed orders); the rung with the factor one
(`levelBlock_oscLe_succ`, root 981); the plaquette cell field
`plaqCubeCellField` with `continuous_cellZero`, `abs_cellZero_le`, `readsTreeGaugeOn_cellZero`
(root 2407); the transport of the box of root 892 (`castSite`, `castCfg`, `castSite_zero`,
`continuous_castCfg`); the coarse projection of a site (`coarseProjSite`, `halfSite4D`,
`coarseProjSite_zero`, `halfSite4D_zero`) and the block of a fine site (`fineBlock4D`,
`fineBlock4D_eq_halfSite4D`, `siteInfDist_fineBlock4D_le_half_add_one`); the pyramid
(`pyrLinkPred`, `finestLinkSet`); Wilson's weight through `ymExpect4D`, `annulusCondCentred`
and the ladder `iterTowerExpect4D`.

## What it states

1. `two_pow_mul_siteInfDist_coarseProjSite_add_one_le`: THE COARSE PROJECTION HALVES THE
   DISTANCES AT EVERY LEVEL: for two sites `x`, `y` of the lattice `scaleBox4D r Nc`,
   `2 ^ r dist (proj x) (proj y) + 1 ≤ dist x y + 2 ^ r`.
2. `finestLinkSet_pyrLinkPred_of_regNonTreeLinkSet`: for `ρ_c ≤ 2 ^ r R'`, in a ladder of
   `r + 1` block steps the links off the tree of the blocks of the level `r` within `ρ_c` of
   the origin are links of the finest level of the pyramid of the radius `R'` at the origin.
3. `fineBlock4D_castSite`, `readsTreeGaugeOn_comp_castCfg`, `fineBlock4D_cube_zero_of_cast`,
   `readsTreeGaugeOn_cellZero_castCfg`: the block of a site and the reading of the tree gauge
   under the transport of the box; the cell field at the origin of the lattice `cube4 M'`,
   read on the finest lattice of the ladder, reads the tree gauge of the blocks within three
   steps of the origin.
4. `annulus_moment_of_rung_contractions_lower_level_differences_and_screens`: THE MOMENTS OF
   THE ANNULUS MEAN OF THE CELL FIELD WITH THE TOP RUNG PROVED. With the constants of the top
   rung: for a ladder of `r + 1` block steps whose top step has the sharpness `a_ker β₀`,
   `2 ^ (r + 1) (R' + 1) ≤ R + 1`, screens among `Q₀` inside the radius `ρ_c ≤ 2 ^ r R'`, the
   contractions `Θ j` at the rungs `j < r`, bounds `Mb (k + 1)` of the moments of the level
   differences `k < r`, and
   `Mb (r + 1) ≥ ((4 (1 / 2) ^ J) ^ q + 8 ^ q W) / θ (r + 1) ^ q` (`W` the bound of the weight
   of the coarse fields with fewer than `3 J + 1` smooth screens): Wilson's mean of
   `|annulusCondCentred R (cell field) 0| ^ q`, `q = m + 2`, is at most
   `θ 0 ((2 ∏_{j < r} Θ j) / θ 0) ^ q + Σ_{k < r + 1} θ (k + 1) Mb (k + 1)` (the rung at the top
   enters with the factor one, `levelBlock_oscLe_succ` of root 981).

## The constants at the values the hypotheses force

With `Θ j = 1 / 16` and `R'` fixed the first term is of the order `θ 0 ^ (1 - q) R ^ (-4 q)`.
The top term is `θ (r + 1) ^ (1 - q) ((4 (1 / 2) ^ J) ^ q + 8 ^ q W)`; with `θ (r + 1)` of the
order `1 / R` it asks `J` of the order `5 log₂ R`, which the radius `ρ_c ≤ 2 ^ r R'`, of the
order `R / 8`, admits for `R ^ 4 ≥ c β₀` at large `β₀` (the radii below that are those of
root 2380).

## The controls

At `r = 0` the statement 1 is an equality of the two sides plus one. For `ρ_c = 0` the
statement 2 reads that the links of the block of the origin lie in every pyramid at the
origin. With `Mb (r + 1)` equal to its lower bound the statement 4 is root 2455 with the top
term computed.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the
end theorem in the form of root 2374 (`complete_of_cold_schedule_and_annulus_orders`). After
this module the clause stands, for the plaquette cell field, on the contractions at the rungs
below the top (`hrung` of root 2215 at `j < r`) and on the moments of the level differences
below the top.

## The names it supplies

`two_pow_mul_siteInfDist_coarseProjSite_add_one_le`;
`finestLinkSet_pyrLinkPred_of_regNonTreeLinkSet`; `fineBlock4D_castSite`;
`readsTreeGaugeOn_comp_castCfg`; `fineBlock4D_cube_zero_of_cast`;
`readsTreeGaugeOn_cellZero_castCfg`;
`annulus_moment_of_rung_contractions_lower_level_differences_and_screens`.

## The domain of the statements

1 to 3 (but the last name of 3): every lattice; 4 and the last name of 3: every compact
connected simple Lie group with Wilson's weight of its carrier, the sharpness `a_ker β₀` at
the top step with `0 < a_ker ≤ 1 / (10 ^ 17 d ^ 2)`, the couplings `β₀ ≥ β_c`.
-/

set_option autoImplicit false

namespace Aperanton.AnnulusMomentsInFixedOrdersWithTheTopRungOfTheLadderFromItsSmoothScreens4D

noncomputable section

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.ScreenedContractionOfAConditionalMeanFromRunWeightsOnAClassTower4D
open Aperanton.PointwiseCertificateOfTheScreenedContractionOfAConditionalMeanOnAClassTower4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D
open Aperanton.OneRungMeanReadsTheTreeGaugeOfItsCollarAndStrideCutoffsLeaveInnerMeans4D
open Aperanton.OneRungShieldAtEveryOutsideWithScreensChosenByTheCoarseField4D
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.LadderConditionalMeansAreNestedAndRungTermsHaveExponentialMoments4D
open Aperanton.FinishLineFromRungTermsOfThePyramid4D
open Aperanton.ExponentialMomentsOfNestedMeansFromIncrementBounds4D
open Aperanton.LadderBoundsFromRungMomentsWithExteriorProxies4D
open Aperanton.RungProxiesFromFibreRangesOfCentredRungTerms4D
open Aperanton.FourClausesOfTheMatchingFormAndItsReducedForms4D
open Aperanton.TwoLoopLawOfTheLastColdScheduleFromTheFourClauses4D
open Aperanton.RungProxiesFromTheProductOfConditionalMomentsOfTheRungTerms4D
open Aperanton.MatchingFinishLineFromTheNamedStatementsAlongReadSchedules4D
open Aperanton.MatchingFinishLineOnTheTwoLadderBoundsAndTheRungForms4D
open Aperanton.FourClausesFromTheSummableTwoLoopStepsByTheSharpnessZero4D
open Aperanton.FinishLineOnTheStepLawOfTheLastColdCouplingAndTheNamedStatements4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
open Aperanton.TelescopeOfThePyramidMeanDownTheLevelsAndTheTwoLadderBoundsFromRungIdentities4D
open Aperanton.JensenSplitOfTheLadderMeanAlongADecompositionOfTheFinestFunction4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.AnnulusMomentBoundFromTheLadderMeansOfAFunctionOfTheTrajectory4D
open Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
open Aperanton.LadderLawOfTheTopPairAndTheAnnulusBoundForAFieldCorrectedAtTheTopStep4D
open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CarrierSmallBallRate4D Aperanton.DressedBlockedTheory4D
open Aperanton.LieExpHaarJacobian4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.BlockedWeightSchurExtraction4D Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D
open Aperanton.SymanzikRectDominationAndDressedCutoffRemoval4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D
open Aperanton.CoarseBlockBackgroundActionAndChartCutoff4D
open Aperanton.LocalCellPolymerPartitionAndVolumeFreeNonChart4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaimZ Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.DerivativeInTheSharpnessOfTheNormaliserAndTheKernelOfACoarseLink4D
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
open Aperanton.ZeroMeanUnderTheBlockKernelOfTheDialObservablesOfTheCoarseLinks4D
open Aperanton.AnnulusMomentBoundFromTheTermsOfADecompositionOfTheDialCorrectedCellField4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.TwoLadderBoundsFromTheOscillationOfThePinnedBlockAndTheLevelDifferences4D
open Aperanton.LevelDifferencesOfTheDialCorrectedCellFieldAndTheAnnulusMomentBound4D
open Aperanton.TopPairOfALadderPointInTrajectoryCoordinatesAndTheCorrectedCellField4D
open Aperanton.ConditionalMeansOfTheCorrectedCellFieldOverTheFinestLevelAreOneRungMeans4D
open Filter Topology MeasureTheory
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.ConcentricBallChartEventFourPointRatio4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open MeasureTheory Filter
open Aperanton.BallMeanOfAFieldAgainstTheBlockKernelMeanOfItsOneRungMeans4D
open Aperanton.OneRungMeansOfACentreFieldAtEveryOutsideByTheSmoothScreensOfTheCoarseField4D
open Aperanton.MomentsOfTheAnnulusMeanOfAFieldLessTheKernelMeanOfAFunctionOfTheBlockField4D
open Aperanton.WeightOfTheCoarseFieldsWithFewSmoothScreensUnderTheLawOfOneBlockStep4D
open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D (decay_by_selection Pin)
open Aperanton.Peristrophe (abs_wilsonPlaq_le wilsonPlaq_one_pos)
open Aperanton.ContinuumO4Restoration4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.TopStepOfThePlaquetteCellFieldInMomentsOfItsAnnulusMeanForEveryGroup4D
open Aperanton.LadderBoundsFromRungContractionsOfTheLevelBlocksAndTheLevelDifferences4D
open Aperanton.AnnulusMomentsInFixedOrdersFromThePinnedBlockAndTheLevelDifferencesOfALadder4D
open Aperanton.TopLevelDifferenceOfALadderInFixedOrdersFromTheSmoothScreensOfTheLevelBelow4D

/-! ## Section 1. The coarse projection of a site halves the distances -/

/-- **(1) `two_pow_mul_siteInfDist_coarseProjSite_add_one_le`.** The coarse projection of the
    sites of the lattice `scaleBox4D r Nc` halves the distances at every level: for two sites
    `x`, `y`, `2 ^ r dist (proj x) (proj y) + 1 ≤ dist x y + 2 ^ r`. -/
theorem two_pow_mul_siteInfDist_coarseProjSite_add_one_le :
    ∀ (r : ℕ) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (x y : Site4D (scaleBox4D r Nc)),
      2 ^ r * siteInfDist (coarseProjSite r x) (coarseProjSite r y) + 1 ≤
        siteInfDist x y + 2 ^ r
  | 0, _, _, x, y => by
      change 2 ^ 0 * siteInfDist x y + 1 ≤ siteInfDist x y + 2 ^ 0
      omega
  | r + 1, Nc, _, x, y => by
      have ih := two_pow_mul_siteInfDist_coarseProjSite_add_one_le r
        (halfSite4D x) (halfSite4D y)
      have h1 : 2 * siteInfDist (halfSite4D x) (halfSite4D y) ≤ siteInfDist x y + 1 := by
        have h := siteInfDist_fineBlock4D_le_half_add_one (N_sc := scaleBox4D r Nc)
          (Nc := fun μ ↦ 2 * scaleBox4D r Nc μ) (fun _ ↦ rfl) x y
        rw [fineBlock4D_eq_halfSite4D x, fineBlock4D_eq_halfSite4D y] at h
        exact h
      change 2 ^ (r + 1) * siteInfDist (coarseProjSite r (halfSite4D x))
        (coarseProjSite r (halfSite4D y)) + 1 ≤ siteInfDist x y + 2 ^ (r + 1)
      have e1 : (2 : ℕ) ^ (r + 1) = 2 * 2 ^ r := by
        rw [pow_succ]
        ring
      rw [e1, Nat.mul_assoc]
      omega

/-- **(2) `finestLinkSet_pyrLinkPred_of_regNonTreeLinkSet`.** For `ρ_c ≤ 2 ^ r R'`, in a ladder
    of `r + 1` block steps over the box `cube4 M`, the links off the tree of the blocks of the
    level `r` within `ρ_c` of the origin are links of the finest level of the pyramid of the
    radius `R'` at the origin. -/
theorem finestLinkSet_pyrLinkPred_of_regNonTreeLinkSet (M r R' ρ_c : ℕ) [NeZero M]
    (hρR : ρ_c ≤ 2 ^ r * R') (e : Link4D (scaleBox4D (r + 1) (cube4 M)))
    (he : regNonTreeLinkSet (ladderDouble r (cube4 M))
      (concentricBlockBall4D (0 : Site4D (scaleBox4D r (cube4 M))) ρ_c) e) :
    finestLinkSet (pyrLinkPred M (r + 1) R' 0) e := by
  have hmem := he.2
  unfold concentricBlockBall4D at hmem
  rw [Finset.mem_filter] at hmem
  have hd : siteInfDist (0 : Site4D (scaleBox4D r (cube4 M)))
      (fineBlock4D (ladderDouble r (cube4 M)) e.1) ≤ ρ_c := hmem.2
  have hb : fineBlock4D (ladderDouble r (cube4 M)) e.1 = halfSite4D e.1 :=
    fineBlock4D_eq_halfSite4D (Nc := scaleBox4D r (cube4 M)) e.1
  rw [hb] at hd
  have hG := two_pow_mul_siteInfDist_coarseProjSite_add_one_le r
    (0 : Site4D (scaleBox4D r (cube4 M))) (halfSite4D e.1)
  rw [coarseProjSite_zero r] at hG
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ,
      D = siteInfDist (0 : Site4D (cube4 M)) (coarseProjSite r (halfSite4D e.1)) := ⟨_, rfl⟩
  obtain ⟨d, hddef⟩ : ∃ d : ℕ,
      d = siteInfDist (0 : Site4D (scaleBox4D r (cube4 M))) (halfSite4D e.1) := ⟨_, rfl⟩
  have hd2 : d ≤ ρ_c := (le_of_eq hddef).trans hd
  have hG2 : 2 ^ r * D + 1 ≤ d + 2 ^ r := by
    rw [hDdef, hddef]
    exact hG
  have hD : D ≤ R' := by
    by_contra hcon
    have h1 : R' + 1 ≤ D := by omega
    have h2 := Nat.mul_le_mul_left (2 ^ r) h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  change torusInfDist M 0 (coarseProjSite (r + 1) e.1) ≤ R'
  exact (le_of_eq hDdef.symm).trans hD

/-! ## Section 2. The transport of the box -/

/-- **(3) `fineBlock4D_castSite`.** The block of a site transported along an equality of fine
    boxes is the block of the site. -/
theorem fineBlock4D_castSite {Nc N₁ N₂ : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)] (h : N₁ = N₂)
    (hNf₁ : ∀ μ : Fin 4, N₁ μ = 2 * Nc μ) (hNf₂ : ∀ μ : Fin 4, N₂ μ = 2 * Nc μ)
    (x : Site4D N₁) : fineBlock4D hNf₂ (castSite h x) = fineBlock4D hNf₁ x := by
  subst h
  rfl

/-- **(3) `readsTreeGaugeOn_comp_castCfg`.** A function of the configurations of a fine box that
    reads the tree gauge of a region of blocks, read on an equal fine box through the transport
    of the configurations, reads the tree gauge of the region. -/
theorem readsTreeGaugeOn_comp_castCfg {G : Type*} [Group G] {Nc N₁ N₂ : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (N₁ μ)] [∀ μ, NeZero (N₂ μ)] (h : N₁ = N₂)
    (hNf₁ : ∀ μ : Fin 4, N₁ μ = 2 * Nc μ) (hNf₂ : ∀ μ : Fin 4, N₂ μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) {f : (Link4D N₂ → G) → ℝ} (hf : ReadsTreeGaugeOn hNf₂ Λ f) :
    ReadsTreeGaugeOn hNf₁ Λ (fun U ↦ f (castCfg h U)) := by
  subst h
  exact hf

/-- **(3) `fineBlock4D_cube_zero_of_cast`.** For a box `cube4 M'` equal to the finest box of a
    ladder of `r + 1` block steps, the block of the origin is the origin of the level `r`. -/
theorem fineBlock4D_cube_zero_of_cast {M r M' : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M')
    (hNf₂ : ∀ μ : Fin 4, cube4 M' μ = 2 * scaleBox4D r (cube4 M) μ) :
    fineBlock4D hNf₂ (0 : Site4D (cube4 M')) = 0 := by
  have h0 : castSite h (0 : Site4D (scaleBox4D (r + 1) (cube4 M))) = 0 := castSite_zero h
  have h1 := fineBlock4D_castSite h (ladderDouble r (cube4 M)) hNf₂
    (0 : Site4D (scaleBox4D (r + 1) (cube4 M)))
  exact ((congrArg (fineBlock4D hNf₂) h0).symm.trans h1).trans
    ((fineBlock4D_eq_halfSite4D (Nc := scaleBox4D r (cube4 M)) 0).trans halfSite4D_zero)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **(3) `readsTreeGaugeOn_cellZero_castCfg`.** The cell field at the origin of the lattice
    `cube4 M'`, read on the finest lattice of a ladder of `r + 1` block steps, reads the tree
    gauge of the blocks of the level `r` within three steps of the origin. -/
theorem readsTreeGaugeOn_cellZero_castCfg (L : IsCompactConnectedSimpleLieGroup G)
    {M r M' : ℕ} [NeZero M] [NeZero M'] (h : scaleBox4D (r + 1) (cube4 M) = cube4 M') :
    ReadsTreeGaugeOn (ladderDouble r (cube4 M))
      (concentricBlockBall4D (0 : Site4D (scaleBox4D r (cube4 M))) 3)
      (fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M'))
        (castCfg h U)) := by
  have hNf₂ : ∀ μ : Fin 4, cube4 M' μ = 2 * scaleBox4D r (cube4 M) μ :=
    fun μ ↦ (congrFun h μ).symm.trans (ladderDouble r (cube4 M) μ)
  have hz := fineBlock4D_cube_zero_of_cast h hNf₂
  have hcell := readsTreeGaugeOn_cellZero L hNf₂
    (concentricBlockBall4D (0 : Site4D (scaleBox4D r (cube4 M))) 3) (fun z hz' ↦ by
      have h3 : siteInfDist (0 : Site4D (scaleBox4D r (cube4 M))) z ≤ 1 :=
        (le_of_eq (congrArg (fun w ↦ siteInfDist w z) hz.symm)).trans hz'
      unfold concentricBlockBall4D
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ z, h3.trans (by norm_num)⟩)
  exact readsTreeGaugeOn_comp_castCfg h (ladderDouble r (cube4 M)) hNf₂ _ hcell

/-! ## Section 3. The annulus mean of the cell field with the top rung proved -/

/-- **(4) `annulus_moment_of_rung_contractions_lower_level_differences_and_screens`.** THE
    MOMENTS OF THE ANNULUS MEAN OF THE PLAQUETTE CELL FIELD, IN FIXED ORDERS, WITH THE TOP RUNG
    OF THE LADDER PROVED. With the constants of `topLevelDiff_moment_of_screens`: let
    `h : scaleBox4D (r + 1) (cube4 M) = cube4 M'`, `R ≥ 1`, `2 ^ (r + 1) (R' + 1) ≤ R + 1`, the
    top step of the sharpness `a_ker β₀`, screens among `Q₀` inside the radius
    `ρ_c ≤ 2 ^ r R'`. If at every rung `j < r` a bound `K` of the oscillation of the level
    block of the cell field at the level `j + 1` gives the bound `Θ j K` at the level `j`, for
    every `k < r` the ladder's mean of
    `(|pyramid mean of the level difference k - its ladder's mean| / θ (k + 1)) ^ (m + 2)` is
    at most `Mb (k + 1)`, and `Mb (r + 1)` is at least the bound of the top rung divided by
    `θ (r + 1) ^ (m + 2)`, then Wilson's mean of `|annulusCondCentred R (cell field) 0| ^ (m + 2)`
    is at most `θ 0 ((2 ∏_{j < r} Θ j) / θ 0) ^ (m + 2) + Σ_{k < r + 1} θ (k + 1) Mb (k + 1)`;
    the rung at the top enters with the factor one (root 981). -/
theorem annulus_moment_of_rung_contractions_lower_level_differences_and_screens
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (A r₀ c_gain β_c C_bad c_bad : ℝ),
      0 < D₀ ∧ 0 < A ∧ 0 < r₀ ∧ r₀ < 1 ∧ 0 < c_gain ∧ 1 ≤ β_c ∧ 0 < C_bad ∧ 0 < c_bad ∧
      ∀ (aSeq : ℕ → ℝ) {β₀ : ℝ} (_hβ : β_c ≤ β₀) {M r R' M' R : ℕ} [NeZero M] [NeZero M']
        (h : scaleBox4D (r + 1) (cube4 M) = cube4 M') (_hR : 1 ≤ R)
        (_hRR : 2 ^ (r + 1) * (R' + 1) ≤ R + 1) (_ha : aSeq r = a_ker * β₀)
        (n' : Fin 4 → ℕ) (_hn' : ∀ μ, scaleBox4D r (cube4 M) μ = 2 * n' μ)
        (n J ρ_c : ℕ) (Q₀ : Finset ℕ)
        (_hQ0 : ∀ q ∈ Q₀, 3 * (D₀ + 2) ≤ q)
        (_hQsep : ∀ q ∈ Q₀, ∀ q' ∈ Q₀, q < q' → q + 2 * (D₀ + 2) ≤ q')
        (_hρ : ∀ q ∈ Q₀, q * (n + 9) + n + 4 ≤ ρ_c)
        (_hcap : ((2 * ρ_c + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β₀ / 4)) ≤ 1 / 16)
        (_hmaster : A * β₀ * ((2 * ρ_c + 1 : ℕ) : ℝ) ^ 4 * r₀ ^ n ≤ 1 / 16)
        {g' : ℕ} (_hg' : ∀ q ∈ Q₀,
          (screenCells (0 : Site4D (scaleBox4D r (cube4 M))) n D₀ q).card ≤ g')
        (_hρR : ρ_c ≤ 2 ^ r * R') (Θ : ℕ → ℝ) (_hΘ : ∀ j, 0 ≤ Θ j)
        (_hrung : ∀ j, j < r → ∀ K : ℝ, 0 ≤ K →
          OscLe (levelBlock L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1) (j + 1)
            (fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M'))
              (castCfg h U))) K →
          OscLe (levelBlock L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1) j
            (fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M'))
              (castCfg h U))) (Θ j * K))
        (θ Mb : ℕ → ℝ) (_hθ : ∀ i < r + 1 + 1, 0 < θ i)
        (_hsum : ∑ i ∈ Finset.range (r + 1 + 1), θ i = 1) (m : ℕ)
        (_hmom : ∀ k < r,
          iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1)
            (fun tr ↦ (|pyrMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) R' 0
                (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
                  (fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M'))
                    (castCfg h U)) k) tr -
              towerMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
                (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
                  (fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M'))
                    (castCfg h U)) k)| / θ (k + 1)) ^ (m + 2)) ≤ Mb (k + 1))
        (_hMb : (θ (r + 1) ^ (m + 2))⁻¹ *
            ((4 * (1 / 2 : ℝ) ^ J) ^ (m + 2) + 8 ^ (m + 2) *
              (((Q₀.card * g' : ℕ) : ℝ) ^ (Q₀.card + 1 - (3 * J + 1)) *
                (C_bad * Real.exp (-c_bad * β₀)) ^ (Q₀.card + 1 - (3 * J + 1)))) ≤
          Mb (r + 1)),
        ymExpect4D G L.carrier.wilsonPlaq β₀ (cube4 M')
            (fun U ↦ |annulusCondCentred G L.carrier.wilsonPlaq β₀ M' R
              (plaqCubeCellField L.carrier.wilsonPlaq) 0 U| ^ (m + 2)) ≤
          θ 0 * ((2 * ∏ j ∈ Finset.range r, Θ j) / θ 0) ^ (m + 2) +
            ∑ k ∈ Finset.range (r + 1), θ (k + 1) * Mb (k + 1) := by
  obtain ⟨D₀, A, r₀, c_gain, β_c, C_bad, c_bad, hD₀, hA, hr₀, hr₀1, hc_gain, hβ_c, hC_bad,
    hc_bad, htop⟩ := topLevelDiff_moment_of_screens L ha_pos ha_max
  refine ⟨D₀, A, r₀, c_gain, β_c, C_bad, c_bad, hD₀, hA, hr₀, hr₀1, hc_gain, hβ_c, hC_bad,
    hc_bad, ?_⟩
  intro aSeq β₀ hβ M r R' M' R _ _ h hR hRR ha n' hn' n J ρ_c Q₀ hQ0 hQsep hρ hcap hmaster g'
    hg' hρR Θ hΘ hrung θ Mb hθ hsum m hmom hMb
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  -- the cell field read on the finest lattice of the ladder
  have hFc : Continuous (fun U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G ↦
      plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M')) (castCfg h U)) :=
    (continuous_cellZero L M').comp (continuous_castCfg (G := G) h)
  have hFb : ∀ U : Link4D (scaleBox4D (r + 1) (cube4 M)) → G,
      |plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M')) (castCfg h U)| ≤ 1 :=
    fun U ↦ abs_cellZero_le L M' (castCfg h U)
  have hread := readsTreeGaugeOn_cellZero_castCfg L h
  -- the top rung
  have ht := htop aSeq hβ M r R' (0 : Site4D (cube4 M)) ha n' hn'
    (0 : Site4D (scaleBox4D r (cube4 M))) n J ρ_c Q₀ hQ0 hQsep hρ hcap hmaster hg'
    (fun e he ↦ finestLinkSet_pyrLinkPred_of_regNonTreeLinkSet M r R' ρ_c hρR e he)
    hFc hFb hread m
  have e4 : (4 : ℝ) * 1 = 4 := mul_one 4
  have e8 : (8 : ℝ) * 1 = 8 := mul_one 8
  rw [e4, e8] at ht
  -- the top term of the hypothesis of root 2455
  have hXc : Continuous (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
      |pyrMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) R' 0
          (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
            (fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M'))
              (castCfg h U)) r) tr -
        towerMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
          (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
            (fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M'))
              (castCfg h U)) r)| ^ (m + 2)) :=
    (((continuous_pyrMeanOfPair hs aSeq β₀ M (r + 1) R' 0
      (continuous_levelDiffOfPair hs aSeq β₀ M (r + 1) hFc r)).sub continuous_const).abs).pow _
  have hscale := iterTowerExpect4D_add_const_mul G hs aSeq β₀ (cube4 M) (r + 1)
    (continuous_const : Continuous fun _ : ScaleTower4D G (cube4 M) (r + 1) ↦ (0 : ℝ)) hXc
    ((θ (r + 1) ^ (m + 2))⁻¹)
  rw [iterTowerExpect4D_const G hs aSeq β₀ (cube4 M) (r + 1) 0, zero_add] at hscale
  have hc0 : (0 : ℝ) ≤ (θ (r + 1) ^ (m + 2))⁻¹ :=
    inv_nonneg.mpr (pow_nonneg (hθ (r + 1) (by omega)).le _)
  have htopScaled :
      iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ (|pyrMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) R' 0
            (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
              (fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M'))
                (castCfg h U)) r) tr -
          towerMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
            (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
              (fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M'))
                (castCfg h U)) r)| / θ (r + 1)) ^ (m + 2)) ≤ Mb (r + 1) := by
    have hfun : (fun tr : ScaleTower4D G (cube4 M) (r + 1) ↦
          (|pyrMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) R' 0
              (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
                (fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M'))
                  (castCfg h U)) r) tr -
            towerMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
              (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
                (fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M'))
                  (castCfg h U)) r)| / θ (r + 1)) ^ (m + 2)) =
        fun tr ↦ (0 : ℝ) + (θ (r + 1) ^ (m + 2))⁻¹ *
          |pyrMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) R' 0
              (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
                (fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M'))
                  (castCfg h U)) r) tr -
            towerMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
              (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
                (fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M'))
                  (castCfg h U)) r)| ^ (m + 2) := by
      funext tr
      rw [div_pow]
      ring
    rw [hfun, hscale]
    exact (mul_le_mul_of_nonneg_left ht hc0).trans hMb
  have hmomAll : ∀ k < r + 1,
      iterTowerExpect4D G L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ (|pyrMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1) R' 0
            (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
              (fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M'))
                (castCfg h U)) k) tr -
          towerMeanOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
            (levelDiffOfPair L.carrier.wilsonPlaq aSeq β₀ M (r + 1)
              (fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M'))
                (castCfg h U)) k)| / θ (k + 1)) ^ (m + 2)) ≤ Mb (k + 1) := by
    intro k hk
    by_cases hkr : k < r
    · exact hmom k hkr
    · have heq : k = r := by omega
      rw [heq]
      exact htopScaled
  -- the rung at the top with the factor one (root 981)
  obtain ⟨Θ', hΘ'def⟩ : ∃ Θ' : ℕ → ℝ, Θ' = fun j ↦ if j < r then Θ j else 1 := ⟨_, rfl⟩
  have hlow : ∀ j, j < r → Θ' j = Θ j := fun j hj ↦ by
    rw [hΘ'def]
    exact ite_eq_left hj
  have hhigh : ∀ j, ¬ j < r → Θ' j = 1 := fun j hj ↦ by
    rw [hΘ'def]
    exact ite_eq_right hj
  have htop1 : Θ' r = 1 := hhigh r (lt_irrefl r)
  have hΘ' : ∀ j, 0 ≤ Θ' j := fun j ↦ by
    by_cases hj : j < r
    · rw [hlow j hj]
      exact hΘ j
    · rw [hhigh j hj]
      exact zero_le_one
  have hrung' : ∀ j, j < r + 1 → ∀ K : ℝ, 0 ≤ K →
      OscLe (levelBlock L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1) (j + 1)
        (fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M'))
          (castCfg h U))) K →
      OscLe (levelBlock L.carrier.wilsonPlaq aSeq β₀ (cube4 M) (r + 1) j
        (fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq (0 : Site4D (cube4 M'))
          (castCfg h U))) (Θ' j * K) := by
    intro j hj K hK hosc
    by_cases hjr : j < r
    · rw [hlow j hjr]
      exact hrung j hjr K hK hosc
    · have heq : j = r := by omega
      rw [heq] at hosc
      rw [heq, htop1, one_mul]
      exact DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D.levelBlock_oscLe_succ hs aSeq β₀
        (cube4 M) (r + 1) r hFc hosc
  have hprod : ∏ j ∈ Finset.range (r + 1), Θ' j = ∏ j ∈ Finset.range r, Θ j := by
    rw [Finset.prod_range_succ, htop1, mul_one]
    exact Finset.prod_congr rfl (fun j hj ↦ hlow j (Finset.mem_range.mp hj))
  have hres := annulus_moment_of_rung_contractions_and_level_differences hs aSeq β₀ h hR hRR
    (ψ := plaqCubeCellField L.carrier.wilsonPlaq) (continuous_cellZero L M')
    (fun U ↦ abs_le.mp (abs_cellZero_le L M' U)) Θ' hΘ' hrung' θ Mb hθ hsum m hmomAll
  have e2 : (1 : ℝ) - -1 = 2 := by norm_num
  rw [e2, hprod] at hres
  exact hres

end

end Aperanton.AnnulusMomentsInFixedOrdersWithTheTopRungOfTheLadderFromItsSmoothScreens4D
