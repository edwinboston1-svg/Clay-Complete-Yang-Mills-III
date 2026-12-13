/-
  Aperanton.HessianKernelEntriesAndMomentsDownToThePocketFloor4D
  The decay of the entries of the Hessian kernel of the integrated slice at the order of the
  sharpness, for every radius that the weight of the pockets allows: at the last radius of the
  window the bound is exponentially small in the coupling. The entries beyond the window and
  the moments of the kernel with that floor.
-/
import Aperanton.MomentsOfTheHessianKernelAtTheOrderOfTheSharpness4D

set_option linter.style.header false

/-!
# The entries and the moments of the Hessian kernel down to the pocket floor

## What it binds

The Hessian kernel of the integrated slice at the unit coarse field (`hessKernel`), the
covariance of a kernel force with an observable off one ball (`kernelForce_cov_decay_all_outsides`),
the entry at two links of one ball of
`CovarianceOfTheKernelForcesOfTwoCoarseLinksInOneCleanBall4D`, the contraction ratio of the
shells (`annulusCleanContractionRatio`), and the moments of a kernel from a prior and a decay
(`sum_abs_mul_centredNorm_pow_le`).

## What it proves

Write `r = max (√q) (e⁻²)` for the rate of one shell, `q` the contraction ratio.

* `hessKernel_abs_le_of_far_oneBall_window`: THE BOUND BEYOND ONE BALL, FOR EVERY RADIUS THE
  POCKET WEIGHT ALLOWS. Root 1057's bound `(a_ker β)² E (F + E) C ((1 + r) / 2) ^ ρ`, for every
  radius with `ρ log (1 / r) ≤ c_g β / 4`.
* `hessKernel_abs_le_decay_downTo_pocketFloor`: THE DECAY AT THE ORDER OF THE SHARPNESS DOWN TO
  THE POCKET FLOOR. There are `D_v`, `c_v`, `β_v`, `C_v`, `θ_v < 1`, `c_f > 0` with
  `θ_v ^ ⌊c_v β⌋ ≤ exp(-c_f β) / θ_v` for every `β > 0`, such that for `β ≥ β_v`, every radius
  `1 ≤ ρ ≤ c_v β` and every coarse link farther than `ρ + D_v` from `z₀`:
  `|hessKernel (z₀, μ) e'| ≤ (a_ker β) (‖X‖ + entrySum X)² C_v θ_v ^ ρ`.
* `hessKernel_abs_le_pocketFloor`: BEYOND THE WINDOW. For `c_v β ≥ 1` and every coarse link
  farther than `⌊c_v β⌋ + D_v`: `|hessKernel (z₀, μ) e'| ≤ (a_ker β) (‖X‖ + E)² C_f exp(-c_f β)`.
* `hessMomentBoundFloor`, `hessKernel_moment_le_pocketFloor`,
  `abs_stiffTensor_hessKernel_le_pocketFloor`: THE MOMENTS WITH THE FLOOR. The `p`-th moment of
  the kernel of one direction is at most
  `a ((2 C (F + E)² + E₂) / θ ^ (D + 1) · 81 · 4 ^ p · Σ_d d ^ (p + 4) θ ^ d +
  C (F + E)² (exp(-c_f β) / θ) S)`, `S` the `p`-th moment of the torus; every entry of the
  stiffness tensor at the first rung is at most half of it at `p = 2`.

## How it meets the other roots

Roots 1057 and 1199 take their windows from `exp(-c_gain β / 4) ≤ (e⁻²) ^ ρ`, which holds for
`ρ ≤ c_gain β / 8`; with `r` close to one the bound `θ ^ ρ` has then hardly moved at the last
radius of the window. The weight of the pockets allows every radius with
`exp(-c_gain β / 4) ≤ r ^ ρ`, that is `ρ log (1 / r) ≤ c_gain β / 4`. With that window the proofs
of roots 1057 and 1199 are unchanged (their lines are carried over), and at the last radius
`⌊c_v β⌋` of the window the bound is `exp(-c_f β) / θ_v` with `c_f = c_v log (1 / θ_v)`. In the
moments of root 1200 the factor `θ ^ ⌊c β⌋` of the term that carries the torus becomes
`exp(-c_f β) / θ`.

## Its strength

The statements are at the unit coarse field of the first rung. Beyond the window an entry has
the floor `(a_ker β) (‖X‖ + E)² C_f exp(-c_f β)` at every distance; the term of the moments that
carries the `p`-th moment of the torus has that floor as its coefficient.

## The domain of the theorems

`L` a compact connected simple Lie group with its carrier, `Nf = 2 Nc`, `β ≥ β_v`,
`0 < a_ker ≤ 1 / (10¹⁷ d²)`.
-/

set_option autoImplicit false

namespace Aperanton.HessianKernelEntriesAndMomentsDownToThePocketFloor4D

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
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton.ContinuumO4Restoration4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.FineFibreGaussianShift4D Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.OneRungStrideGroupShieldForATwoBlockPickup4D
open Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D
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
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton.ContinuumO4Restoration4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.FineFibreGaussianShift4D Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.OneRungStrideGroupShieldForATwoBlockPickup4D
open Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D
open Aperanton.HessianKernelBoundAtEveryDistanceFromOneFixedBall4D
open Aperanton.SecondMomentOfATwoBlockPickupAtEveryOutsideWithPockets4D
open Aperanton.IntegratedSliceSofteningByOneLinkFlowCramerRao4D (softFibreMean_cauchy_schwarz)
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
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton.ContinuumO4Restoration4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.FineFibreGaussianShift4D Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.OneRungStrideGroupShieldForATwoBlockPickup4D
open Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D
open Aperanton.HessianKernelBoundAtEveryDistanceFromOneFixedBall4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.MassCoefficientOfTheHessianFormIsAtMostTheFarLayerSum4D
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
open Aperanton.HessianKernelBoundAtEveryDistanceFromOneFixedBall4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.CovarianceOfTheKernelForcesOfTwoCoarseLinksInOneCleanBall4D
open Aperanton.KernelForceVarianceAndHessianKernelEntriesOfTheOrderOfTheSharpness4D
open Aperanton.HessianKernelEntriesDecayAtTheOrderOfTheSharpness4D
open Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D
open Aperanton.MomentsOfTheHessianKernelAtTheOrderOfTheSharpness4D

open private annulusShellDim4D_zero_le_oswp3 poly_pow_le_const_mul_mid_pow_oswp3 from
  Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

open private decay_arith_hkb from
  Aperanton.HessianKernelBoundAtEveryDistanceFromOneFixedBall4D

open private main_arith_hkd near_arith_hkd far_arith_hkd from
  Aperanton.HessianKernelEntriesDecayAtTheOrderOfTheSharpness4D

noncomputable section

/-! ## Section 0 (`HKF0`). The bound beyond one ball, for every radius the pockets allow -/

/-- **`HKF0` (`hessKernel_abs_le_of_far_oneBall_window`).** THE HESSIAN KERNEL BEYOND ONE BALL,
    FOR EVERY RADIUS THE POCKET WEIGHT ALLOWS: with `r = max (√q) (e⁻²)`, for every radius `ρ`
    with `ρ log (1 / r) ≤ c_g β / 4` and every coarse link whose two blocks lie farther than
    `ρ + D_sh` from `z₀`, the entry is at most
    `(a_ker β)² E (F + E) C_sh ((1 + r) / 2) ^ ρ`. -/
theorem hessKernel_abs_le_of_far_oneBall_window
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_sh : ℕ) (c_g β_sh C_sh : ℝ),
      0 < D_sh ∧ 0 < c_g ∧ 1 ≤ β_sh ∧ 0 < C_sh ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) {ρ : ℕ} (_hρ : 1 ≤ ρ)
        {β : ℝ} (_hβ : β_sh ≤ β)
        (_hρ_w : (ρ : ℝ) * Real.log (1 / max (Real.sqrt (annulusCleanContractionRatio L a_ker))
          (Real.exp (-2))) ≤ c_g * β / 4)
        (X : rangeTangent L) (e' : Link4D Nc)
        (_hfar₁ : ρ + D_sh < siteInfDist z₀ e'.1)
        (_hfar₂ : ρ + D_sh < siteInfDist z₀ (shiftSite4D e'.1 e'.2)),
        |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
            ((z₀, μ) : Link4D Nc) e'| ≤
          (a_ker * β) ^ 2 *
            (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
            (C_sh * ((1 + max (Real.sqrt (annulusCleanContractionRatio L a_ker))
              (Real.exp (-2))) / 2) ^ ρ) := by
  obtain ⟨r_sf, D₀, c_gain, T_c_max, β_c, hrsf_pos, hrm100, hD₀_pos, hcg_pos, hTc_pos, hβc_1,
      hkf⟩ := kernelForce_cov_decay_all_outsides L ha_pos ha_max
  obtain ⟨hq_nn, hq_lt1, _⟩ := annulusCleanContractionRatio_beta_independent L ha_pos
  let q_clean : ℝ := annulusCleanContractionRatio L a_ker
  have hsq_lt1 : Real.sqrt q_clean < 1 :=
    (Real.sqrt_lt_sqrt hq_nn hq_lt1).trans_eq Real.sqrt_one
  let r_clean : ℝ := max (Real.sqrt q_clean) (Real.exp (-2))
  have hr_pos : 0 < r_clean := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hr_lt1 : r_clean < 1 :=
    max_lt hsq_lt1 (Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0))
  obtain ⟨C_poly, hCpoly_pos, hCpoly_le⟩ := poly_pow_le_const_mul_mid_pow_oswp3 hr_pos hr_lt1
  let θ_sh : ℝ := (1 + r_clean) / 2
  have hθ_pos : 0 < θ_sh := by dsimp [θ_sh]; linarith only [hr_pos]
  have hθ_lt1 : θ_sh < 1 := by dsimp [θ_sh]; linarith only [hr_lt1]
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  have hd_pos : 0 < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  let C_slope : ℝ :=
    (54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker) *
      (72 * Real.sqrt (L.repDim : ℝ) + 480 * Real.sqrt (L.repDim : ℝ) * a_ker) /
      ((1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker) ^ 2
  have hCslope_pos : 0 < C_slope := by
    have hck := cleanStapledKerCrossConst_pos L
    dsimp [C_slope]; positivity
  let C_dim : ℝ := Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ)
  have hCdim_nn : 0 ≤ C_dim := Real.sqrt_nonneg _
  let C_sh : ℝ := (60 * C_slope * C_dim + 8) * C_poly / r_clean
  have hCsh_pos : 0 < C_sh := by
    have h1 : 0 ≤ 60 * C_slope * C_dim :=
      mul_nonneg (mul_nonneg (by norm_num) hCslope_pos.le) hCdim_nn
    exact div_pos (mul_pos (by linarith only [h1]) hCpoly_pos) hr_pos
  refine ⟨D₀ + 4, c_gain, β_c, C_sh, Nat.succ_pos _, hcg_pos, hβc_1, hCsh_pos, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ ρ hρ β hβ hρ_w X e' hfar₁ hfar₂
  obtain ⟨m, rfl⟩ : ∃ m, ρ = m + 1 := ⟨ρ - 1, by omega⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβc_1.trans hβ)
  have hoff : ∀ ℓ' : Link4D Nf,
      (fineBlock4D hNf ℓ'.1 = e'.1 ∨ fineBlock4D hNf ℓ'.1 = shiftSite4D e'.1 e'.2) →
      ¬ regNonTreeLinkSet hNf (concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4))) ℓ' := by
    intro ℓ' hℓ' hS
    obtain ⟨_, hmem⟩ := hS
    have hd := (Finset.mem_filter.mp hmem).2
    rcases hℓ' with h | h
    · rw [h] at hd; omega
    · rw [h] at hd; omega
  have hne : e' ≠ ((z₀, μ) : Link4D Nc) := by
    intro h
    have h0 : siteInfDist z₀ e'.1 = 0 := by rw [h]; exact siteInfDist_self z₀
    omega
  have hplaq : ∀ P_c : Plaquette4D Nc,
      pairDeficit L.carrier.rep 1
        (plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) P_c) ≤ 0 := fun P_c ↦ by
    have h1' : plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) P_c = 1 := by
      simp [plaquetteHolonomy4D]
    rw [h1', pairDeficit_self]
  have hΦc : Continuous (fun U' : Link4D Nf → G ↦
      stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) (fun ℓ ↦ carrierOnto L (U' ℓ)) e' 1) :=
    (continuous_stapledLinkAct_fineField (continuous_trPair L (X.1 * 1)) (a_ker * β) e' 1).comp
      (continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp (continuous_apply ℓ))
  have hdec := hkf hNf z₀ μ m
    (regNonTreeLinkSet hNf (concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4))))
    (fun e he hb ↦ And.intro he hb) (fun _ ↦ 1)
    (T_c := 0) le_rfl hTc_pos.le (fun P_c _ ↦ hplaq P_c) hβ
    (X.1 * 1) (a_ker * β) (fun _ ↦ True) (fun _ _ ↦ trivial)
    (fun U' ↦
      stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) (fun ℓ ↦ carrierOnto L (U' ℓ)) e' 1)
    (B' := |a_ker * β| * entrySum (X.1 * 1)) hΦc.measurable
    (fun U' ↦ abs_stapledLinkAct_le (fun g' ↦ abs_trPair_le L (X.1 * 1) g') (a_ker * β) _ e' 1)
    (fun U' u ↦ stapledLinkAct_congr_of_twoBlocks hNf (trPair L (X.1 * 1)) (a_ker * β) e'
      (fun ℓ' hℓ' ↦ by
        rw [patchLinks_of_neg _ u U' (hoff ℓ' hℓ')]) 1)
    (fun _ ↦ 1)
  -- the constants of the one ball
  let κ : ℝ := kappaStapledChart L a_ker β
  let T : ℝ := chainSlopeConst κ (annulusCleanCrossConst L (a_ker * β) β)
    ((72 * Real.sqrt (L.repDim : ℝ) * β + 480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) *
      Real.sqrt ((annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1) 0 : ℕ) : ℝ)) m
  let P : ℝ := ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4
  let ex : ℝ := Real.exp (-(c_gain * β / 4))
  have hE_nn : 0 ≤ entrySum (X.1 * 1) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hP_nn : 0 ≤ P := pow_nonneg (Nat.cast_nonneg _) 4
  have hslope := chainSlopeConst_div_kappa_le_betaFree L ha_pos hβ_pos
    (D₀ := ((annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1) 0 : ℕ) : ℝ)) m
  have hD0_sqrt : Real.sqrt ((annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1) 0 : ℕ) : ℝ) ≤
      C_dim * P := by
    have hD := annulusShellDim4D_zero_le_oswp3 L hNf z₀ (m + 1)
    have hsq := Real.sqrt_le_sqrt hD
    rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hsq
    have hpow2 : Real.sqrt (((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4) =
        ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 2 := by
      have h4 : (((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4) =
          (((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      rw [h4, Real.sqrt_sq (sq_nonneg _)]
    rw [hpow2] at hsq
    have h1 : (1 : ℝ) ≤ ((2 * (m + 1) + 9 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * (m + 1) + 9 by omega)
    have h2_le_4 : ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 2 ≤ ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 := by
      have hsq1 : (1 : ℝ) ≤ ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 2 := by nlinarith only [h1]
      nlinarith only [hsq1]
    exact hsq.trans (mul_le_mul_of_nonneg_left h2_le_4 (Real.sqrt_nonneg _))
  have hq_pow : Real.sqrt (q_clean ^ m) ≤ r_clean ^ m := by
    have hsp : ∀ k : ℕ, Real.sqrt (q_clean ^ k) = (Real.sqrt q_clean) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hq_nn k), ih, pow_succ]
    rw [hsp m]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) m
  have hT_le : T / κ ≤ C_slope * (C_dim * P) * r_clean ^ m :=
    hslope.trans (mul_le_mul (mul_le_mul_of_nonneg_left hD0_sqrt hCslope_pos.le) hq_pow
      (Real.sqrt_nonneg _) (mul_nonneg hCslope_pos.le (mul_nonneg hCdim_nn hP_nn)))
  have hexp_pow : ex ≤ r_clean ^ (m + 1) := by
    have hlog : Real.log (1 / r_clean) = -Real.log r_clean := by
      rw [one_div, Real.log_inv]
    have hw : ((m + 1 : ℕ) : ℝ) * Real.log (1 / r_clean) ≤ c_gain * β / 4 := hρ_w
    rw [hlog] at hw
    have h1 : -(c_gain * β / 4) ≤ ((m + 1 : ℕ) : ℝ) * Real.log r_clean := by
      linarith only [hw]
    calc Real.exp (-(c_gain * β / 4))
        ≤ Real.exp (((m + 1 : ℕ) : ℝ) * Real.log r_clean) := Real.exp_le_exp.mpr h1
      _ = (Real.exp (Real.log r_clean)) ^ (m + 1) := Real.exp_nat_mul _ (m + 1)
      _ = r_clean ^ (m + 1) := by rw [Real.exp_log hr_pos]
  have hex_le : ex ≤ r_clean ^ m :=
    hexp_pow.trans (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (Nat.le_succ m))
  have hPr : P * (r_clean ^ m * r_clean) ≤ C_poly * θ_sh ^ (m + 1) := by
    have h := hCpoly_le (m + 1)
    rw [pow_succ r_clean m] at h
    exact h
  have harith := decay_arith_hkb (A := |a_ker * β|) (E := entrySum (X.1 * 1))
    (F := frobNorm (X.1 * 1)) (T := T / κ) (P := P) (ex := ex) (Cs := C_slope) (Cd := C_dim)
    (r := r_clean) (Cp := C_poly) (θp := θ_sh ^ (m + 1)) (rm := r_clean ^ m)
    (abs_nonneg _) hE_nn (frobNorm_nonneg _) hP_nn hCslope_pos.le hCdim_nn
    hr_pos hT_le hex_le (pow_nonneg hr_pos.le m) hPr
  have hbound : 2 * (2 * ((15 * |a_ker * β| * frobNorm (X.1 * 1)) * T / κ) +
        4 * (|a_ker * β| * entrySum (X.1 * 1)) * P * ex) *
        (|a_ker * β| * entrySum (X.1 * 1)) ≤
      (a_ker * β) ^ 2 *
        (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
        (C_sh * θ_sh ^ (m + 1)) := by
    have hA_sq : |a_ker * β| ^ 2 = (a_ker * β) ^ 2 := sq_abs _
    have hrew : (15 * |a_ker * β| * frobNorm (X.1 * 1)) * T / κ =
        15 * |a_ker * β| * frobNorm (X.1 * 1) * (T / κ) := mul_div_assoc _ _ _
    rw [hrew, ← hA_sq]
    exact harith
  rw [hessKernel_offDiag_eq_oneRung L (a_ker * β) β X ((z₀, μ) : Link4D Nc) e' hne
    (fun _ ↦ 1), abs_neg]
  exact le_trans hdec hbound

/-! ## Section 1 (`HKF1`). The decay at the order of the sharpness down to the pocket floor -/

set_option maxHeartbeats 1600000 in
-- One proof holds the case of two links in one ball and the case of a link beyond it, with
-- the constants of both and the window in its logarithmic form; root 1199's proof of the
-- same shape needed more than the default limit of 200,000 heartbeats.
/-- **`HKF1` (`hessKernel_abs_le_decay_downTo_pocketFloor`).** THE ENTRIES OF THE HESSIAN KERNEL
    OF THE INTEGRATED SLICE DECAY AT THE ORDER OF THE SHARPNESS DOWN TO THE POCKET FLOOR. There
    are `D_v`, `c_v`, `β_v`, `C_v`, `θ_v < 1` and `c_f > 0`, free of the coupling and of the
    torus, with `θ_v ^ ⌊c_v β⌋ ≤ exp(-c_f β) / θ_v` for every `β > 0`, such that on every
    doubled torus, for every direction, `β ≥ β_v`, every radius `1 ≤ ρ ≤ c_v β`, every tangent
    vector `X` and every coarse link whose site is farther than `ρ + D_v` from `z₀`, the entry
    of the kernel at `(z₀, μ)` and that link is at most
    `(a_ker β) (‖X‖ + entrySum X)² C_v θ_v ^ ρ`. -/
theorem hessKernel_abs_le_decay_downTo_pocketFloor
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_v : ℕ) (c_v β_v C_v θ_v c_f : ℝ),
      0 < D_v ∧ 0 < c_v ∧ 1 ≤ β_v ∧ 0 < C_v ∧ 0 < θ_v ∧ θ_v < 1 ∧ 0 < c_f ∧
      (∀ {β : ℝ}, 0 < β → θ_v ^ ⌊c_v * β⌋₊ ≤ Real.exp (-(c_f * β)) / θ_v) ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) {ρ : ℕ} (_hρ : 1 ≤ ρ)
        {β : ℝ} (_hβ : β_v ≤ β) (_hρ_sw : (ρ : ℝ) ≤ c_v * β)
        (X : rangeTangent L) (e' : Link4D Nc)
        (_hfar : ρ + D_v < siteInfDist z₀ e'.1),
        |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
            ((z₀, μ) : Link4D Nc) e'| ≤
          (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
            (C_v * θ_v ^ ρ) := by
  obtain ⟨c_gain, β_c, hcg, hβc, hnear⟩ := hessKernel_abs_le_twoLinks_inOneBall L ha_pos ha_max
  obtain ⟨D_sh, c_g, β_sh, C_sh, _, hcg_A, _, hC_sh, hfarthm⟩ :=
    hessKernel_abs_le_of_far_oneBall_window L ha_pos ha_max
  obtain ⟨hq_nn, hq_lt1, hq_le⟩ := annulusCleanContractionRatio_beta_independent L ha_pos
  let q_clean : ℝ := annulusCleanContractionRatio L a_ker
  have hsq_lt1 : Real.sqrt q_clean < 1 :=
    (Real.sqrt_lt_sqrt hq_nn hq_lt1).trans_eq Real.sqrt_one
  let r : ℝ := max (Real.sqrt q_clean) (Real.exp (-2))
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hr_lt1 : r < 1 :=
    max_lt hsq_lt1 (Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0))
  obtain ⟨C_poly, hCpoly_pos, hCpoly_le⟩ := poly_pow_le_const_mul_mid_pow_oswp3 hr_pos hr_lt1
  let θ_sh : ℝ := (1 + r) / 2
  have hθsh0 : 0 < θ_sh := by dsimp only [θ_sh]; linarith only [hr_pos]
  have hθsh1 : θ_sh < 1 := by dsimp only [θ_sh]; linarith only [hr_lt1]
  obtain ⟨C_poly2, hCpoly2_pos, hCpoly2_le⟩ :=
    poly_pow_le_const_mul_mid_pow_oswp3 hθsh0 hθsh1
  have hΛ_pos : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr_pos).mpr hr_lt1)
  have hΛ_ne : Real.log (1 / r) ≠ 0 := hΛ_pos.ne'
  let c_gm : ℝ := min c_g c_gain
  have hcgm_pos : 0 < c_gm := lt_min hcg_A hcg
  let c_v : ℝ := c_gm / (12 * Real.log (1 / r))
  have hcv_pos : 0 < c_v := div_pos hcgm_pos (mul_pos (by norm_num) hΛ_pos)
  let θ_v : ℝ := max r θ_sh
  have hθv_pos : 0 < θ_v := lt_of_lt_of_le hr_pos (le_max_left _ _)
  have hθv_lt1 : θ_v < 1 := max_lt hr_lt1 hθsh1
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  have hd_pos : 0 < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hck_pos := cleanStapledKerCrossConst_pos L
  let Cℓ : ℝ := 54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker
  have hCℓ_nn : 0 ≤ Cℓ := by dsimp [Cℓ]; positivity
  let C_slope : ℝ :=
    (54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker) *
      (72 * Real.sqrt (L.repDim : ℝ) + 480 * Real.sqrt (L.repDim : ℝ) * a_ker) /
      ((1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker) ^ 2
  have hCslope_pos : 0 < C_slope := by dsimp [C_slope]; positivity
  let C_dim : ℝ := Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ)
  have hCdim_nn : 0 ≤ C_dim := Real.sqrt_nonneg _
  let CD : ℝ := ((2 * D_sh + 11 : ℕ) : ℝ) ^ 4
  have hCD_nn : 0 ≤ CD := pow_nonneg (Nat.cast_nonneg _) 4
  let Ca : ℝ := a_ker / c_v * C_poly
  have hCa_nn : 0 ≤ Ca := by dsimp [Ca]; positivity
  let Ca2 : ℝ := a_ker / c_v * C_poly2
  have hCa2_nn : 0 ≤ Ca2 := by dsimp [Ca2]; positivity
  let M₀ : ℝ := 1800 * a_ker / sharpNonTreeCoercivityConst a_ker
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  let ϱ : ℝ := 8 * Cℓ / sharpNonTreeCoercivityConst a_ker
  have hϱ_nn : 0 ≤ ϱ := by dsimp [ϱ]; positivity
  let C_near : ℝ := M₀ * ϱ ^ 2 + (30 * C_slope * C_dim + 4) * CD * Ca * C_poly
  have hCnear_nn : 0 ≤ C_near := by dsimp [C_near]; positivity
  let C_far : ℝ := C_sh * Ca2
  have hCfar_nn : 0 ≤ C_far := by dsimp [C_far]; positivity
  have hCfar_eq : C_far = C_sh * Ca2 := rfl
  have hCv_pos : 0 < C_near + C_far + 1 := by linarith
  have hΛθ_pos : 0 < Real.log (1 / θ_v) := Real.log_pos ((one_lt_div hθv_pos).mpr hθv_lt1)
  let c_f : ℝ := c_v * Real.log (1 / θ_v)
  have hcf_pos : 0 < c_f := mul_pos hcv_pos hΛθ_pos
  have hfloor : ∀ {β : ℝ}, 0 < β →
      θ_v ^ ⌊c_v * β⌋₊ ≤ Real.exp (-(c_f * β)) / θ_v := by
    intro β hβ
    have hlt : c_v * β < (⌊c_v * β⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlogθ : Real.log θ_v = -Real.log (1 / θ_v) := by
      rw [one_div, Real.log_inv, neg_neg]
    have h1 : ((⌊c_v * β⌋₊ : ℕ) : ℝ) * Real.log θ_v ≤
        -(c_f * β) + Real.log (1 / θ_v) := by
      rw [hlogθ]
      have h2 := mul_lt_mul_of_pos_right hlt hΛθ_pos
      have h3 : c_f * β = c_v * β * Real.log (1 / θ_v) := by
        dsimp only [c_f]
        ring
      linarith only [h2, h3]
    have hexpΛ : Real.exp (Real.log (1 / θ_v)) = 1 / θ_v :=
      Real.exp_log (one_div_pos.mpr hθv_pos)
    calc θ_v ^ ⌊c_v * β⌋₊ = (Real.exp (Real.log θ_v)) ^ ⌊c_v * β⌋₊ := by
          rw [Real.exp_log hθv_pos]
      _ = Real.exp ((⌊c_v * β⌋₊ : ℝ) * Real.log θ_v) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(c_f * β) + Real.log (1 / θ_v)) := Real.exp_le_exp.mpr h1
      _ = Real.exp (-(c_f * β)) * Real.exp (Real.log (1 / θ_v)) := Real.exp_add _ _
      _ = Real.exp (-(c_f * β)) / θ_v := by rw [hexpΛ, mul_one_div]
  refine ⟨D_sh + 4, c_v, max β_c β_sh, C_near + C_far + 1, θ_v, c_f, by omega, hcv_pos,
    le_max_of_le_left hβc, hCv_pos, hθv_pos, hθv_lt1, hcf_pos, hfloor, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ ρ hρ β hβ hρ_sw X e' hfar
  have hβ_c : β_c ≤ β := (le_max_left _ _).trans hβ
  have hβ_s : β_sh ≤ β := (le_max_right _ _).trans hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβc.trans hβ_c)
  have hA_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ_pos.le
  have hab : |a_ker * β| = a_ker * β := abs_of_nonneg hA_nn
  have hE_nn : 0 ≤ entrySum (X.1 * 1) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hF_nn : 0 ≤ frobNorm (X.1 * 1) := frobNorm_nonneg _
  -- the integer part of `c_v β`
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊c_v * β⌋₊ := ⟨_, rfl⟩
  have hcvβ_nn : 0 ≤ c_v * β := mul_nonneg hcv_pos.le hβ_pos.le
  have hK_le : (K : ℝ) ≤ c_v * β := by rw [hK]; exact Nat.floor_le hcvβ_nn
  have hK_lt : c_v * β < (K : ℝ) + 1 := by rw [hK]; exact Nat.lt_floor_add_one _
  have hρK : ρ ≤ K := by rw [hK]; exact Nat.le_floor hρ_sw
  have hPK_ge : (K : ℝ) + 1 ≤ ((2 * K + 9 : ℕ) : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ ((2 * K + 9 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * K + 9 by omega)
    have h2 : (K : ℝ) + 1 ≤ ((2 * K + 9 : ℕ) : ℝ) := by
      exact_mod_cast (show K + 1 ≤ 2 * K + 9 by omega)
    have h3 : ((2 * K + 9 : ℕ) : ℝ) ≤ ((2 * K + 9 : ℕ) : ℝ) ^ 4 := by
      have hx3 : (1 : ℝ) ≤ ((2 * K + 9 : ℕ) : ℝ) ^ 3 := one_le_pow₀ h1
      calc ((2 * K + 9 : ℕ) : ℝ) = ((2 * K + 9 : ℕ) : ℝ) * 1 := (mul_one _).symm
        _ ≤ ((2 * K + 9 : ℕ) : ℝ) * ((2 * K + 9 : ℕ) : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left hx3 (by linarith)
        _ = ((2 * K + 9 : ℕ) : ℝ) ^ 4 := by ring
    exact h2.trans h3
  have hPK_nn : 0 ≤ ((2 * K + 9 : ℕ) : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg _) 4
  have ha_le : a_ker * β ≤ a_ker / c_v * ((K : ℝ) + 1) := by
    have h1 : β ≤ ((K : ℝ) + 1) / c_v := by
      rw [le_div_iff₀ hcv_pos]
      linarith only [hK_lt]
    calc a_ker * β ≤ a_ker * (((K : ℝ) + 1) / c_v) := mul_le_mul_of_nonneg_left h1 ha_pos.le
      _ = a_ker / c_v * ((K : ℝ) + 1) := by ring
  have hakc_nn : 0 ≤ a_ker / c_v := div_nonneg ha_pos.le hcv_pos.le
  -- the sharpness times a power of a rate
  have habs_pow : ∀ {s Cs : ℝ}, 0 ≤ s → s ≤ 1 →
      ((2 * K + 9 : ℕ) : ℝ) ^ 4 * s ^ K ≤ Cs * ((1 + s) / 2) ^ K → 0 ≤ Cs →
      ((2 * K + 9 : ℕ) : ℝ) ^ 4 * s ^ K ≤ Cs ∧ a_ker * β * s ^ K ≤ a_ker / c_v * Cs := by
    intro s Cs hs0 hs1 hpoly hCs
    have hmid : ((1 + s) / 2) ^ K ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hP1 : ((2 * K + 9 : ℕ) : ℝ) ^ 4 * s ^ K ≤ Cs :=
      hpoly.trans ((mul_le_mul_of_nonneg_left hmid hCs).trans_eq (mul_one Cs))
    have hsK : 0 ≤ s ^ K := pow_nonneg hs0 K
    refine ⟨hP1, ?_⟩
    calc a_ker * β * s ^ K ≤ a_ker / c_v * ((K : ℝ) + 1) * s ^ K :=
          mul_le_mul_of_nonneg_right ha_le hsK
      _ ≤ a_ker / c_v * (((2 * K + 9 : ℕ) : ℝ) ^ 4) * s ^ K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPK_ge hakc_nn) hsK
      _ = a_ker / c_v * (((2 * K + 9 : ℕ) : ℝ) ^ 4 * s ^ K) := by ring
      _ ≤ a_ker / c_v * Cs := mul_le_mul_of_nonneg_left hP1 hakc_nn
  -- the distance of the shifted site
  have hd'_up : siteInfDist z₀ (shiftSite4D e'.1 e'.2) ≤ siteInfDist z₀ e'.1 + 1 := by
    have h1 := siteInfDist_triangle z₀ e'.1 (shiftSite4D e'.1 e'.2)
    have h2 := siteInfDist_shiftSite4D_le_one e'.1 e'.2
    omega
  have hd'_lo : siteInfDist z₀ e'.1 ≤ siteInfDist z₀ (shiftSite4D e'.1 e'.2) + 1 := by
    have h1 := siteInfDist_triangle z₀ (shiftSite4D e'.1 e'.2) e'.1
    have h2 : siteInfDist (shiftSite4D e'.1 e'.2) e'.1 ≤ 1 := by
      rw [siteInfDist_symm]
      exact siteInfDist_shiftSite4D_le_one e'.1 e'.2
    omega
  have hθρ_r : r ^ ρ ≤ θ_v ^ ρ := pow_le_pow_left₀ hr_pos.le (le_max_left _ _) ρ
  have hθρ_s : θ_sh ^ ρ ≤ θ_v ^ ρ := pow_le_pow_left₀ hθsh0.le (le_max_right _ _) ρ
  have hFE2_nn : 0 ≤ (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 :=
    mul_nonneg hA_nn (sq_nonneg _)
  have hKΛ : (K : ℝ) * Real.log (1 / r) ≤ c_gm * β / 12 := by
    have h1 : (K : ℝ) * Real.log (1 / r) ≤ c_v * β * Real.log (1 / r) :=
      mul_le_mul_of_nonneg_right hK_le hΛ_pos.le
    have h2 : c_v * β * Real.log (1 / r) = c_gm * β / 12 := by
      dsimp only [c_v]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff (mul_ne_zero (by norm_num) hΛ_ne) (by norm_num)]
      ring
    linarith only [h1, h2]
  by_cases hcase : siteInfDist z₀ e'.1 ≤ 2 * K + D_sh + 1
  · -- the two links in one ball
    obtain ⟨n, hn⟩ : ∃ n : ℕ, siteInfDist z₀ e'.1 = n + 4 :=
      ⟨siteInfDist z₀ e'.1 - 4, by omega⟩
    have hn_ge : ρ ≤ n := by omega
    have hn_le : n + 3 ≤ 2 * K + D_sh := by omega
    let κ : ℝ := kappaStapledChart L a_ker β
    let ℓc : ℝ := annulusCleanCrossConst L (a_ker * β) β
    let T₁ : ℝ := chainSlopeConst κ ℓc 1 n
    let T₂ : ℝ := chainSlopeConst κ ℓc
      ((72 * Real.sqrt (L.repDim : ℝ) * β + 480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) *
        Real.sqrt ((annulusShellDim4D L hNf z₀ 0 (2 * K + 2 + (n + 1) + 1 + 1) 0 : ℕ) : ℝ))
      (2 * K + 2 + (n + 1))
    let P : ℝ := ((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 4
    let ex : ℝ := Real.exp (-(c_gain * β / 4))
    have hP_nn : 0 ≤ P := pow_nonneg (Nat.cast_nonneg _) 4
    have hv : |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
          ((z₀, μ) : Link4D Nc) e'| ≤
        ((15 * |a_ker * β| * frobNorm (X.1 * 1)) * ℓc * T₁ / κ) *
            (15 * |a_ker * β| * frobNorm (X.1 * 1)) / κ +
          2 * ((15 * |a_ker * β| * frobNorm (X.1 * 1)) * T₂ / κ) *
            (|a_ker * β| * entrySum (X.1 * 1)) +
          4 * (|a_ker * β| * entrySum (X.1 * 1)) * (|a_ker * β| * entrySum (X.1 * 1)) *
            (P * ex) :=
      hnear hNf z₀ μ (2 * K + 2) n e' (by omega) (by omega) (by omega) (by omega) hβ_c X
    have hκ_ge : (β / 8) * sharpNonTreeCoercivityConst a_ker ≤ κ := by
      have hkr : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
      change (β / 8) * sharpNonTreeCoercivityConst a_ker ≤
        (β / 8) * sharpNonTreeCoercivityConst a_ker + killingRatio L / 48
      linarith
    have hκ_pos : 0 < κ := lt_of_lt_of_le (mul_pos (by linarith) hc_a_pos) hκ_ge
    have hℓ_eq : ℓc = Cℓ * β := by
      dsimp only [ℓc, Cℓ]
      unfold annulusCleanCrossConst
      ring
    have hℓ_nn : 0 ≤ ℓc := by rw [hℓ_eq]; exact mul_nonneg hCℓ_nn hβ_pos.le
    have hq_pow : ∀ k : ℕ, Real.sqrt (q_clean ^ k) ≤ r ^ k := by
      intro k
      have hsp : ∀ i : ℕ, Real.sqrt (q_clean ^ i) = (Real.sqrt q_clean) ^ i := by
        intro i
        induction i with
        | zero => simp
        | succ i ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hq_nn i), ih, pow_succ]
      rw [hsp k]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) k
    -- the leading term
    have hT₁_nn : 0 ≤ T₁ := chainSlopeConst_nonneg hκ_pos hℓ_nn zero_le_one n
    have hT₁_le : T₁ ≤ ℓc / κ * r ^ n := by
      have hqβ_nn : 0 ≤ ℓc ^ 2 / (ℓc ^ 2 + κ ^ 2) :=
        div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hqβ_le : ℓc ^ 2 / (ℓc ^ 2 + κ ^ 2) ≤ q_clean := hq_le hβ_pos.le
      have h1 : Real.sqrt ((ℓc ^ 2 / (ℓc ^ 2 + κ ^ 2)) ^ n) ≤ Real.sqrt (q_clean ^ n) :=
        Real.sqrt_le_sqrt (pow_le_pow_left₀ hqβ_nn hqβ_le n)
      have hℓκ_nn : 0 ≤ ℓc / κ := div_nonneg hℓ_nn hκ_pos.le
      calc T₁ = ℓc * 1 / κ * Real.sqrt ((ℓc ^ 2 / (ℓc ^ 2 + κ ^ 2)) ^ n) := rfl
        _ = ℓc / κ * Real.sqrt ((ℓc ^ 2 / (ℓc ^ 2 + κ ^ 2)) ^ n) := by rw [mul_one]
        _ ≤ ℓc / κ * r ^ n := mul_le_mul_of_nonneg_left (h1.trans (hq_pow n)) hℓκ_nn
    have hmain := main_arith_hkd (F := frobNorm (X.1 * 1)) (M₀ := M₀) (ϱ := ϱ) ha_pos hβ_pos
      hc_a_pos hκ_ge hCℓ_nn hℓ_eq (div_mul_cancel₀ _ hc_a_pos.ne')
      (div_mul_cancel₀ _ hc_a_pos.ne') hT₁_nn hT₁_le (pow_nonneg hr_pos.le n)
    -- the slope through the cushion
    have hslope := chainSlopeConst_div_kappa_le_betaFree L ha_pos hβ_pos
      (D₀ := ((annulusShellDim4D L hNf z₀ 0 (2 * K + 2 + (n + 1) + 1 + 1) 0 : ℕ) : ℝ))
      (2 * K + 2 + (n + 1))
    have hD0_sqrt :
        Real.sqrt ((annulusShellDim4D L hNf z₀ 0 (2 * K + 2 + (n + 1) + 1 + 1) 0 : ℕ) : ℝ) ≤
          C_dim * P := by
      have hD := annulusShellDim4D_zero_le_oswp3 L hNf z₀ (2 * K + 2 + (n + 1) + 1)
      have hsq := Real.sqrt_le_sqrt hD
      rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hsq
      have hpow2 : Real.sqrt (((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 4) =
          ((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 2 := by
        have h4 : (((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 4) =
            (((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 2) ^ 2 := by ring
        rw [h4, Real.sqrt_sq (sq_nonneg _)]
      rw [hpow2] at hsq
      have h1 : (1 : ℝ) ≤ ((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ 2 * (2 * K + 2 + (n + 1) + 1) + 9 by omega)
      have h2_le_4 : ((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 2 ≤
          ((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 4 := by
        have hsq1 : (1 : ℝ) ≤ ((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 2 := by
          nlinarith only [h1]
        nlinarith only [hsq1]
      exact hsq.trans (mul_le_mul_of_nonneg_left h2_le_4 (Real.sqrt_nonneg _))
    have hT₂_le : T₂ / κ ≤ C_slope * (C_dim * P) * r ^ (2 * K + 2 + (n + 1)) :=
      hslope.trans (mul_le_mul (mul_le_mul_of_nonneg_left hD0_sqrt hCslope_pos.le)
        (hq_pow _) (Real.sqrt_nonneg _)
        (mul_nonneg hCslope_pos.le (mul_nonneg hCdim_nn hP_nn)))
    -- the polynomial of the ball against the polynomial of `K`
    have hP_le : P ≤ CD * ((2 * K + 9 : ℕ) : ℝ) ^ 4 := by
      have hexp : (2 * D_sh + 11) * (2 * K + 9) =
          4 * (D_sh * K) + 18 * D_sh + 22 * K + 99 := by ring
      have hnat : 2 * (2 * K + 2 + (n + 1) + 1) + 9 ≤ (2 * D_sh + 11) * (2 * K + 9) := by
        rw [hexp]
        omega
      have hcast : ((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ≤
          (((2 * D_sh + 11) * (2 * K + 9) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      calc P ≤ (((2 * D_sh + 11) * (2 * K + 9) : ℕ) : ℝ) ^ 4 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 4
        _ = CD * ((2 * K + 9 : ℕ) : ℝ) ^ 4 := by
            dsimp only [CD]
            rw [Nat.cast_mul, mul_pow]
    -- the powers of the rate
    have hrK_nn : 0 ≤ r ^ K := pow_nonneg hr_pos.le K
    have hrρ_nn : 0 ≤ r ^ ρ := pow_nonneg hr_pos.le ρ
    have hrm_le : r ^ (2 * K + 2 + (n + 1)) ≤ r ^ K * r ^ K * r ^ ρ := by
      have h1 : r ^ (2 * K + 2 + (n + 1)) ≤ r ^ (K + K + ρ) :=
        pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)
      have e3 : r ^ (K + K + ρ) = r ^ K * r ^ K * r ^ ρ := by rw [pow_add, pow_add]
      exact h1.trans_eq e3
    have hex_le : ex ≤ r ^ K * r ^ K * r ^ ρ := by
      have hlogr : Real.log r = -Real.log (1 / r) := by
        rw [one_div, Real.log_inv, neg_neg]
      have hmin : c_gm * β ≤ c_gain * β :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hβ_pos.le
      have hc3 : ((3 * K : ℕ) : ℝ) = 3 * (K : ℝ) := by norm_num
      have h1 : -(c_gain * β / 4) ≤ ((3 * K : ℕ) : ℝ) * Real.log r := by
        rw [hlogr, hc3]
        linarith only [hKΛ, hmin]
      calc ex ≤ Real.exp (((3 * K : ℕ) : ℝ) * Real.log r) := Real.exp_le_exp.mpr h1
        _ = (Real.exp (Real.log r)) ^ (3 * K) := Real.exp_nat_mul _ (3 * K)
        _ = r ^ (3 * K) := by rw [Real.exp_log hr_pos]
        _ = r ^ K * r ^ K * r ^ K := by ring
        _ ≤ r ^ K * r ^ K * r ^ ρ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr_pos.le hr_lt1.le hρK)
              (mul_nonneg hrK_nn hrK_nn)
    obtain ⟨hPrK, haK⟩ := habs_pow hr_pos.le hr_lt1.le (hCpoly_le K) hCpoly_pos.le
    have hT₂_nn : 0 ≤ T₂ / κ := by
      refine div_nonneg (chainSlopeConst_nonneg hκ_pos hℓ_nn ?_ _) hκ_pos.le
      positivity
    have hsmall0 := near_arith_hkd (a := |a_ker * β|) (F := frobNorm (X.1 * 1))
      (E := entrySum (X.1 * 1)) (Tκ := T₂ / κ) (P := P) (ex := ex) (Cs := C_slope)
      (Cd := C_dim) (CD := CD) (PK := ((2 * K + 9 : ℕ) : ℝ) ^ 4) (rK := r ^ K)
      (rρ := r ^ ρ) (rm := r ^ (2 * K + 2 + (n + 1))) (Ca := Ca) (Cp := C_poly)
      (abs_nonneg _) hF_nn hE_nn hCslope_pos.le hCdim_nn hCD_nn hPK_nn hrK_nn hrρ_nn hCa_nn
      hCpoly_pos.le (pow_nonneg hr_pos.le _) (Real.exp_pos _).le hT₂_le hP_le hrm_le hex_le
      (by rw [hab]; exact haK) hPrK
    rw [hab] at hsmall0
    have hrew : (15 * |a_ker * β| * frobNorm (X.1 * 1)) * T₂ / κ =
        15 * |a_ker * β| * frobNorm (X.1 * 1) * (T₂ / κ) := mul_div_assoc _ _ _
    rw [hrew, hab] at hv
    rw [hab] at hmain
    have hrn_le : r ^ n ≤ r ^ ρ := pow_le_pow_of_le_one hr_pos.le hr_lt1.le hn_ge
    have hFle : frobNorm (X.1 * 1) ^ 2 ≤ (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 :=
      pow_le_pow_left₀ hF_nn (by linarith) 2
    have hmain2 : M₀ * ϱ ^ 2 * ((a_ker * β) * frobNorm (X.1 * 1) ^ 2 * r ^ n) ≤
        (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
          (M₀ * ϱ ^ 2 * r ^ ρ) := by
      have h1 : (a_ker * β) * frobNorm (X.1 * 1) ^ 2 * r ^ n ≤
          (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 * r ^ ρ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hFle hA_nn) hrn_le (pow_nonneg hr_pos.le n)
          hFE2_nn
      calc M₀ * ϱ ^ 2 * ((a_ker * β) * frobNorm (X.1 * 1) ^ 2 * r ^ n)
          ≤ M₀ * ϱ ^ 2 *
              ((a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 * r ^ ρ) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hM₀_pos.le (sq_nonneg _))
        _ = (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
              (M₀ * ϱ ^ 2 * r ^ ρ) := by ring
    have hsum : |hessKernel (carrierRange L) (a_ker * β) β Nf
          (simpleGroupOneParamRegular L X) ((z₀, μ) : Link4D Nc) e'| ≤
        (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 * (C_near * r ^ ρ) := by
      have e1 : (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
            (C_near * r ^ ρ) =
          (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
              (M₀ * ϱ ^ 2 * r ^ ρ) +
            (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
              ((30 * C_slope * C_dim + 4) * CD * Ca * C_poly * r ^ ρ) := by
        dsimp only [C_near]
        ring
      rw [e1]
      linarith only [hv, hmain, hmain2, hsmall0]
    refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hFE2_nn)
    exact mul_le_mul (by linarith) hθρ_r hrρ_nn (by linarith)
  · -- the second link beyond the ball
    have hK1 : 1 ≤ K := hρ.trans hρK
    have h2K_w : ((2 * K : ℕ) : ℝ) * Real.log (1 / r) ≤ c_g * β / 4 := by
      have hmin : c_gm * β ≤ c_g * β :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hβ_pos.le
      have hcgβ : 0 ≤ c_g * β := mul_nonneg hcg_A.le hβ_pos.le
      have hc2 : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by norm_num
      rw [hc2]
      linarith only [hKΛ, hmin, hcgβ]
    have h : |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
          ((z₀, μ) : Link4D Nc) e'| ≤
        (a_ker * β) ^ 2 *
          (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
          (C_sh * θ_sh ^ (2 * K)) :=
      hfarthm hNf z₀ μ (ρ := 2 * K) (by omega) hβ_s h2K_w X e' (by omega) (by omega)
    obtain ⟨_, haK2⟩ := habs_pow hθsh0.le hθsh1.le (hCpoly2_le K) hCpoly2_pos.le
    have hθK_nn : 0 ≤ θ_sh ^ K := pow_nonneg hθsh0.le K
    have hθKρ : θ_sh ^ K ≤ θ_sh ^ ρ := pow_le_pow_of_le_one hθsh0.le hθsh1.le hρK
    have hfar_ar := far_arith_hkd (a := a_ker * β) (F := frobNorm (X.1 * 1))
      (E := entrySum (X.1 * 1)) (Csh := C_sh) (θK := θ_sh ^ K) (θρ := θ_sh ^ ρ) (Ca2 := Ca2)
      hA_nn hF_nn hE_nn hC_sh.le hθK_nn hθKρ haK2 hCa2_nn
    have e2 : θ_sh ^ (2 * K) = θ_sh ^ K * θ_sh ^ K := by ring
    rw [e2] at h
    refine (h.trans hfar_ar).trans (mul_le_mul_of_nonneg_left ?_ hFE2_nn)
    have hθρs_nn : 0 ≤ θ_sh ^ ρ := pow_nonneg hθsh0.le ρ
    exact mul_le_mul (by linarith) hθρ_s hθρs_nn (by linarith)

/-! ## Section 2 (`HKF2`). Beyond the window -/

/-- **`HKF2` (`hessKernel_abs_le_pocketFloor`).** BEYOND THE WINDOW EVERY ENTRY HAS THE POCKET
    FLOOR AT THE ORDER OF THE SHARPNESS: for `β ≥ β_v` with `c_v β ≥ 1` and every coarse link
    whose site is farther than `⌊c_v β⌋ + D_v` from `z₀`, the entry is at most
    `(a_ker β) (‖X‖ + entrySum X)² C_f exp(-c_f β)`. -/
theorem hessKernel_abs_le_pocketFloor
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_v : ℕ) (c_v β_v C_f c_f : ℝ),
      0 < D_v ∧ 0 < c_v ∧ 1 ≤ β_v ∧ 0 < C_f ∧ 0 < c_f ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) {β : ℝ} (_hβ : β_v ≤ β) (_hβc : 1 ≤ c_v * β)
        (X : rangeTangent L) (e' : Link4D Nc)
        (_hfar : ⌊c_v * β⌋₊ + D_v < siteInfDist z₀ e'.1),
        |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
            ((z₀, μ) : Link4D Nc) e'| ≤
          (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
            (C_f * Real.exp (-(c_f * β))) := by
  obtain ⟨D_v, c_v, β_v, C_v, θ_v, c_f, hD, hcv, hβv, hCv, hθ0, hθ1, hcf, hfloor, hdec⟩ :=
    hessKernel_abs_le_decay_downTo_pocketFloor L ha_pos ha_max
  refine ⟨D_v, c_v, β_v, C_v / θ_v, c_f, hD, hcv, hβv, div_pos hCv hθ0, hcf, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ β hβ hβc X e' hfar
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβv.trans hβ)
  have hR : 1 ≤ ⌊c_v * β⌋₊ := Nat.le_floor (by exact_mod_cast hβc)
  have hR_le : ((⌊c_v * β⌋₊ : ℕ) : ℝ) ≤ c_v * β := Nat.floor_le (mul_nonneg hcv.le hβ_pos.le)
  have h := hdec hNf z₀ μ hR hβ hR_le X e' hfar
  have hA_nn : 0 ≤ (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 :=
    mul_nonneg (mul_nonneg ha_pos.le hβ_pos.le) (sq_nonneg _)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hA_nn)
  calc C_v * θ_v ^ ⌊c_v * β⌋₊ ≤ C_v * (Real.exp (-(c_f * β)) / θ_v) :=
        mul_le_mul_of_nonneg_left (hfloor hβ_pos) hCv.le
    _ = C_v / θ_v * Real.exp (-(c_f * β)) := by ring

/-! ## Section 3 (`HKF3`). The moments with the floor -/

/-- **`HKF3` (`hessMomentBoundFloor`).** The bound of the `p`-th moment of the Hessian kernel
    with the pocket floor: `F₁`, `E₁`, `E₂` are the Frobenius norm of `X`, the entry sum of `X`
    and the entry sum of `X X`, `a` the sharpness, `C` and `θ` the constant and the rate, `c_f`
    the rate of the floor, `D` the offset of the decay and `S` the `p`-th moment of the torus
    itself. -/
def hessMomentBoundFloor (F₁ E₁ E₂ a C θ c_f β : ℝ) (D p : ℕ) (S : ℝ) : ℝ :=
  a * ((2 * C * (F₁ + E₁) ^ 2 + E₂) / θ ^ (D + 1) * (81 * 4 ^ p * powGeomSum (p + 4) θ) +
    C * (F₁ + E₁) ^ 2 * (Real.exp (-(c_f * β)) / θ) * S)

/-- **`HKF3` (`hessKernel_moment_le_pocketFloor`).** THE MOMENTS OF THE HESSIAN KERNEL OF THE
    INTEGRATED SLICE WITH THE POCKET FLOOR. There are `D_m`, `c_m`, `β_m`, `C_m`, `θ_m < 1` and
    `c_f > 0`, free of the coupling and of the torus, such that on every doubled torus, for
    every direction, every `β ≥ β_m` with `c_m β ≥ 1`, every tangent vector `X` and every
    `p ≥ 1`, the `p`-th moment of the kernel of that direction is at most
    `hessMomentBoundFloor`: the term that carries the `p`-th moment of the torus has the
    coefficient `(a_ker β) C (F + E)² exp(-c_f β) / θ`. -/
theorem hessKernel_moment_le_pocketFloor
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_m : ℕ) (c_m β_m C_m θ_m c_f : ℝ),
      0 < D_m ∧ 0 < c_m ∧ 1 ≤ β_m ∧ 0 < C_m ∧ 0 < θ_m ∧ θ_m < 1 ∧ 0 < c_f ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ : Fin 4) {β : ℝ} (_hβ : β_m ≤ β)
        (_hβc : 1 ≤ c_m * β) (X : rangeTangent L) (p : ℕ) (_hp : 1 ≤ p),
        ∑ z : Site4D Nc, |dirKernel
            (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X))
            μ z| * centredNorm z ^ p ≤
          hessMomentBoundFloor (frobNorm (X.1 * 1)) (entrySum (X.1 * 1))
            (entrySum (X.1 * (X.1 * 1))) (a_ker * β) C_m θ_m c_f β D_m p
            (∑ z : Site4D Nc, centredNorm z ^ p) := by
  obtain ⟨c_p, β_p, C_p, hcp, hβp, hCp, hprior⟩ :=
    hessKernel_abs_le_orderOfSharpness_uniform L ha_pos ha_max
  obtain ⟨D_v, c_v, β_v, C_v, θ_v, c_f, hD, hcv, _, hCv, hθ0, hθ1, hcf, hfloor, hdec⟩ :=
    hessKernel_abs_le_decay_downTo_pocketFloor L ha_pos ha_max
  refine ⟨D_v, min c_p c_v, max β_p β_v, C_p + C_v, θ_v, c_f, hD, lt_min hcp hcv,
    le_max_of_le_left hβp, by linarith, hθ0, hθ1, hcf, ?_⟩
  intro Nc Nf _ _ hNf μ β hβ hβc X p hp
  have hβ_p : β_p ≤ β := (le_max_left _ _).trans hβ
  have hβ_v : β_v ≤ β := (le_max_right _ _).trans hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβp.trans hβ_p)
  have hA_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ_pos.le
  have hFE_nn : 0 ≤ (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 := sq_nonneg _
  have hE2_nn : 0 ≤ entrySum (X.1 * (X.1 * 1)) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * (X.1 * 1)) 1)
  have hβc_p : 1 ≤ c_p * β :=
    hβc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hβ_pos.le)
  have hβc_v : 1 ≤ c_v * β :=
    hβc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hβ_pos.le)
  have hR : 1 ≤ ⌊c_v * β⌋₊ := Nat.le_floor (by exact_mod_cast hβc_v)
  have hCC_nn : 0 ≤ (C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 :=
    mul_nonneg (by linarith) hFE_nn
  have hK₀ : 0 ≤ (a_ker * β) *
      ((C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 +
        entrySum (X.1 * (X.1 * 1))) := mul_nonneg hA_nn (by linarith)
  have hA : 0 ≤ (a_ker * β) *
      ((C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) :=
    mul_nonneg hA_nn hCC_nn
  have hprior' : ∀ z : Site4D Nc,
      |dirKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
          (simpleGroupOneParamRegular L X)) μ z| ≤
        (a_ker * β) * ((C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 +
          entrySum (X.1 * (X.1 * 1))) := fun z ↦ by
    have h := hprior hNf hβ_p hβc_p X ((0, μ) : Link4D Nc) ((z, μ) : Link4D Nc)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hA_nn)
    have h1 : C_p * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 ≤
        (C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hFE_nn
    linarith
  have hdecay' : ∀ (z : Site4D Nc) (ρ : ℕ), 1 ≤ ρ → ρ ≤ ⌊c_v * β⌋₊ →
      ρ + D_v < siteInfDist (0 : Site4D Nc) z →
      |dirKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
          (simpleGroupOneParamRegular L X)) μ z| ≤
        (a_ker * β) * ((C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) *
          θ_v ^ ρ := by
    intro z ρ hρ1 hρR hfar
    have hρ_sw : (ρ : ℝ) ≤ c_v * β :=
      (Nat.cast_le.mpr hρR).trans (Nat.floor_le (mul_nonneg hcv.le hβ_pos.le))
    have h := hdec hNf (0 : Site4D Nc) μ hρ1 hβ_v hρ_sw X ((z, μ) : Link4D Nc) hfar
    calc |dirKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
            (simpleGroupOneParamRegular L X)) μ z|
        ≤ (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
            (C_v * θ_v ^ ρ) := h
      _ = (a_ker * β) * (C_v * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) *
            θ_v ^ ρ := by ring
      _ ≤ (a_ker * β) * ((C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) *
            θ_v ^ ρ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) hFE_nn) hA_nn)
            (pow_nonneg hθ0.le ρ)
  have hmain := sum_abs_mul_centredNorm_pow_le _ hK₀ hA hθ0 hθ1 D_v ⌊c_v * β⌋₊ hR
    hprior' hdecay' p hp
  have hS_nn : 0 ≤ ∑ z : Site4D Nc, centredNorm z ^ p :=
    Finset.sum_nonneg fun z _ ↦ pow_nonneg (centredNorm_nonneg z) p
  have htail : (a_ker * β) *
        ((C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) *
        θ_v ^ ⌊c_v * β⌋₊ * ∑ z : Site4D Nc, centredNorm z ^ p ≤
      (a_ker * β) * ((C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) *
        (Real.exp (-(c_f * β)) / θ_v) * ∑ z : Site4D Nc, centredNorm z ^ p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfloor hβ_pos) hA) hS_nn
  unfold hessMomentBoundFloor
  refine (hmain.trans (add_le_add le_rfl htail)).trans (le_of_eq ?_)
  ring

/-- **`HKF3` (`abs_stiffTensor_hessKernel_le_pocketFloor`).** EVERY ENTRY OF THE STIFFNESS
    TENSOR of the integrated slice at the first rung is at most half of `hessMomentBoundFloor`
    at `p = 2`. -/
theorem abs_stiffTensor_hessKernel_le_pocketFloor
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_m : ℕ) (c_m β_m C_m θ_m c_f : ℝ),
      0 < D_m ∧ 0 < c_m ∧ 1 ≤ β_m ∧ 0 < C_m ∧ 0 < θ_m ∧ θ_m < 1 ∧ 0 < c_f ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ ν ρ : Fin 4) {β : ℝ} (_hβ : β_m ≤ β)
        (_hβc : 1 ≤ c_m * β) (X : rangeTangent L),
        |stiffTensor (N := Nc) (dirKernel
            (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X))
            μ) ν ρ| ≤
          1 / 2 * hessMomentBoundFloor (frobNorm (X.1 * 1)) (entrySum (X.1 * 1))
            (entrySum (X.1 * (X.1 * 1))) (a_ker * β) C_m θ_m c_f β D_m 2
            (∑ z : Site4D Nc, centredNorm z ^ 2) := by
  obtain ⟨D_m, c_m, β_m, C_m, θ_m, c_f, hD, hc, hβ1, hC, hθ0, hθ1, hcf, hmom⟩ :=
    hessKernel_moment_le_pocketFloor L ha_pos ha_max
  refine ⟨D_m, c_m, β_m, C_m, θ_m, c_f, hD, hc, hβ1, hC, hθ0, hθ1, hcf, ?_⟩
  intro Nc Nf _ _ hNf μ ν ρ β hβ hβc X
  have h1 := abs_stiffTensor_le (N := Nc) (dirKernel
    (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)) μ) ν ρ
  have h3 := hmom hNf μ hβ hβc X 2 (by norm_num)
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))

end

end Aperanton.HessianKernelEntriesAndMomentsDownToThePocketFloor4D
