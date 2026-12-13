/-
  Aperanton.MomentsOfTheHessianKernelUniformlyInTheTorusBelowThePocketFloor4D
  The moments of the Hessian kernel of the integrated slice with the decay below the pocket
  floor: the term that carries the moment of the torus has a coefficient that halves with every
  stride, for every number of strides that the weight of the pockets allows.
-/
import Aperanton.HessianKernelEntriesHalvePerStrideUpToAnExponentialRadius4D
import Aperanton.HessianKernelEntriesAndMomentsDownToThePocketFloor4D

set_option linter.style.header false

/-!
# The moments of the Hessian kernel, uniformly in the torus below the pocket floor

## What it binds

The Hessian kernel of the integrated slice at the unit coarse field (`hessKernel`), its entries
at the order of the sharpness with no radius (`hessKernel_abs_le_orderOfSharpness_uniform`),
their decay down to the pocket floor (`hessKernel_abs_le_decay_downTo_pocketFloor`), their
halving per stride (`hessKernel_abs_le_half_pow_of_strides`), the count of a block ball
(`card_concentricBlockBall4D_le_orp2b`) and the series of a power times a geometric sequence
(`powGeomSum`).

## What it proves

* `abs_le_decayProfile_add_floor`: FROM a bound `K₀` of a kernel and a decay `A θ ^ ρ` beyond
  `ρ + D` for `1 ≤ ρ ≤ R`: at every site `|k z| ≤ (K₀ + A) / θ ^ (D + 1) θ ^ dist + A θ ^ R`.
* `sum_pow_siteInfDist_mul_centredNorm_pow_le`: the sum over the torus of `θ ^ dist ‖z‖ ^ p` is
  at most `81 · 4 ^ p Σ_d d ^ (p + 4) θ ^ d`.
* `sum_ball_centredNorm_pow_le`: the `p`-th moment of the ball of radius `R` is at most
  `ballMomentWeight p R = (2 R + 1)⁴ (4 R) ^ p`.
* `sum_far_abs_mul_centredNorm_pow_le`: THE FAR PART BY SHELLS. For radii `Rs 0, Rs 1, …` and
  bounds `bs i` of the kernel beyond `Rs i`, `i ≤ m`: the moment of the kernel beyond `Rs 0` is
  at most `Σ_{i < m} bs i · ballMomentWeight p (Rs (i + 1)) + bs m · Σ_z ‖z‖ ^ p`.
* `hessMomentBoundUniform`, `hessKernel_moment_le_uniform`: THE MOMENTS. For `β ≥ β_m`,
  `c_m β ≥ 1`, every `J₁`, `m` with the cap of the pockets at `J₁ + m` strides: the `p`-th
  moment of the kernel of one direction is at most
  `a ((2 C (F + E)² + E₂) / θ ^ (D + 1) · 81 · 4 ^ p · Σ_d d ^ (p + 4) θ ^ d)
  + a C (F + E)² (exp(−c_f β) / θ) · ballMomentWeight p R_{J₁}
  + 4 a² E² Σ_{i < m} (1/2)^(J₁ + i) ballMomentWeight p R_{J₁ + i + 1}
  + 4 a² E² (1/2)^(J₁ + m) Σ_z ‖z‖ ^ p`.

## How it meets the other roots

Root 1201's bound of the moments carries the `p`-th moment of the torus with the coefficient
`a C (F + E)² exp(−c_f β) / θ`, the pocket floor. Here the sites beyond the radius `R_{J₁}`
are counted shell by shell with root 1203's halving, so the floor multiplies the moment of ONE
ball of the radius `R_{J₁}`, and the moment of the torus is multiplied by `(1/2)^(J₁ + m)`.
Under the cap the number of strides `J₁ + m` may be exponentially large in `β`.

## Its strength

The unit coarse field of the first rung. The first two terms and the sum of the third do not
read the torus; the last term is the only one that does. `J₁` and `m` are free: `J₁` of the
order of `β` makes the second and third terms small, and the last coefficient is at most
`(1/2)^(J₁ + m)` for every `m` that the cap admits.

## The domain of the theorems

`L` a compact connected simple Lie group with its carrier, `Nf = 2 Nc`, `β ≥ β_m`,
`0 < a_ker ≤ 1 / (10¹⁷ d²)`.
-/

set_option autoImplicit false

namespace Aperanton.MomentsOfTheHessianKernelUniformlyInTheTorusBelowThePocketFloor4D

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
open Aperanton.KernelForceVarianceAndHessianKernelEntriesOfTheOrderOfTheSharpness4D
open Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D
open Aperanton.MomentsOfTheHessianKernelAtTheOrderOfTheSharpness4D
open Aperanton.HessianKernelEntriesAndMomentsDownToThePocketFloor4D
open Aperanton.OneRungShieldInProductFormAcrossCleanStrideGroups4D
open Aperanton.HessianKernelEntriesHalvePerStrideUpToAnExponentialRadius4D

noncomputable section

/-! ## Section 0 (`HKU0`). Sums over the torus by the distance from the origin -/

/-- **`HKU0` (`abs_le_decayProfile_add_floor`).** FROM `|k z| ≤ K₀` at every site and
    `|k z| ≤ A θ ^ ρ` at every site farther than `ρ + D` from the origin, for `1 ≤ ρ ≤ R`: at
    every site `|k z| ≤ (K₀ + A) / θ ^ (D + 1) · θ ^ dist + A θ ^ R`. -/
theorem abs_le_decayProfile_add_floor {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (k : Site4D N → ℝ) {K₀ A θ : ℝ} (hK₀ : 0 ≤ K₀) (hA : 0 ≤ A) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (D R : ℕ) (hR : 1 ≤ R) (hprior : ∀ z : Site4D N, |k z| ≤ K₀)
    (hdecay : ∀ (z : Site4D N) (ρ : ℕ), 1 ≤ ρ → ρ ≤ R →
      ρ + D < siteInfDist (0 : Site4D N) z → |k z| ≤ A * θ ^ ρ) :
    ∀ z : Site4D N, |k z| ≤
      (K₀ + A) / θ ^ (D + 1) * θ ^ siteInfDist (0 : Site4D N) z + A * θ ^ R := by
  have hθd : 0 < θ ^ (D + 1) := pow_pos hθ0 _
  have hKA : 0 ≤ (K₀ + A) / θ ^ (D + 1) := div_nonneg (add_nonneg hK₀ hA) hθd.le
  have hpt : ∀ z : Site4D N, |k z| ≤
      (K₀ + A) / θ ^ (D + 1) * θ ^ siteInfDist (0 : Site4D N) z + A * θ ^ R := by
    intro z
    have hAR : 0 ≤ A * θ ^ R := mul_nonneg hA (pow_nonneg hθ0.le R)
    by_cases hd : siteInfDist (0 : Site4D N) z ≤ D + 1
    · have h1 : θ ^ (D + 1) ≤ θ ^ siteInfDist (0 : Site4D N) z :=
        pow_le_pow_of_le_one hθ0.le hθ1.le hd
      have h2 : K₀ ≤ (K₀ + A) / θ ^ (D + 1) * θ ^ siteInfDist (0 : Site4D N) z := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hθd]
        calc K₀ * θ ^ (D + 1) ≤ K₀ * θ ^ siteInfDist (0 : Site4D N) z :=
              mul_le_mul_of_nonneg_left h1 hK₀
          _ ≤ (K₀ + A) * θ ^ siteInfDist (0 : Site4D N) z :=
              mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hθ0.le _)
      linarith [hprior z]
    · rw [not_le] at hd
      have hρ1 : 1 ≤ min (siteInfDist (0 : Site4D N) z - D - 1) R := le_min (by omega) hR
      have hρR : min (siteInfDist (0 : Site4D N) z - D - 1) R ≤ R := min_le_right _ _
      have hρd : min (siteInfDist (0 : Site4D N) z - D - 1) R + D <
          siteInfDist (0 : Site4D N) z := by
        have := min_le_left (siteInfDist (0 : Site4D N) z - D - 1) R
        omega
      have hk := hdecay z _ hρ1 hρR hρd
      have hsplit : θ ^ (siteInfDist (0 : Site4D N) z - D - 1) =
          θ ^ siteInfDist (0 : Site4D N) z / θ ^ (D + 1) := by
        rw [eq_div_iff hθd.ne', ← pow_add]
        congr 1
        omega
      have hmin : θ ^ min (siteInfDist (0 : Site4D N) z - D - 1) R ≤
          θ ^ siteInfDist (0 : Site4D N) z / θ ^ (D + 1) + θ ^ R := by
        rcases min_choice (siteInfDist (0 : Site4D N) z - D - 1) R with h | h
        · rw [h, hsplit]
          exact le_add_of_nonneg_right (pow_nonneg hθ0.le R)
        · rw [h]
          exact le_add_of_nonneg_left (div_nonneg (pow_nonneg hθ0.le _) hθd.le)
      have hmono : A / θ ^ (D + 1) * θ ^ siteInfDist (0 : Site4D N) z ≤
          (K₀ + A) / θ ^ (D + 1) * θ ^ siteInfDist (0 : Site4D N) z :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) hθd.le) (pow_nonneg hθ0.le _)
      calc |k z| ≤ A * θ ^ min (siteInfDist (0 : Site4D N) z - D - 1) R := hk
        _ ≤ A * (θ ^ siteInfDist (0 : Site4D N) z / θ ^ (D + 1) + θ ^ R) :=
            mul_le_mul_of_nonneg_left hmin hA
        _ = A / θ ^ (D + 1) * θ ^ siteInfDist (0 : Site4D N) z + A * θ ^ R := by ring
        _ ≤ (K₀ + A) / θ ^ (D + 1) * θ ^ siteInfDist (0 : Site4D N) z + A * θ ^ R := by
            linarith
  exact hpt

/-- **`HKU0` (`sum_pow_siteInfDist_mul_centredNorm_pow_le`).** The sum over the torus of
    `θ ^ dist ‖z‖ ^ p` is at most `81 · 4 ^ p` times the series of the power `p + 4`. -/
theorem sum_pow_siteInfDist_mul_centredNorm_pow_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (p : ℕ) (hp : 1 ≤ p) :
    ∑ z : Site4D N, θ ^ siteInfDist (0 : Site4D N) z * centredNorm z ^ p ≤
      81 * 4 ^ p * powGeomSum (p + 4) θ := by
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ z : Site4D N, siteInfDist (0 : Site4D N) z ≤ J :=
    ⟨Finset.univ.sup fun z : Site4D N ↦ siteInfDist (0 : Site4D N) z, fun z ↦
      Finset.le_sup (f := fun z : Site4D N ↦ siteInfDist (0 : Site4D N) z)
        (Finset.mem_univ z)⟩
  have hnorm : ∀ z : Site4D N,
      centredNorm z ^ p ≤ (4 * (siteInfDist (0 : Site4D N) z : ℝ)) ^ p := fun z ↦
    pow_le_pow_left₀ (centredNorm_nonneg z) (centredNorm_le_four_mul_siteInfDist z) p
  have hfirst : ∑ z : Site4D N, θ ^ siteInfDist (0 : Site4D N) z * centredNorm z ^ p ≤
      81 * 4 ^ p * powGeomSum (p + 4) θ := by
    calc ∑ z : Site4D N, θ ^ siteInfDist (0 : Site4D N) z * centredNorm z ^ p
        ≤ ∑ z : Site4D N, (4 * (siteInfDist (0 : Site4D N) z : ℝ)) ^ p *
            θ ^ siteInfDist (0 : Site4D N) z :=
          Finset.sum_le_sum fun z _ ↦ by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hnorm z) (pow_nonneg hθ0.le _)
      _ ≤ ∑ d ∈ Finset.range (J + 1),
            ((2 * d + 1 : ℕ) : ℝ) ^ 4 * ((4 * (d : ℝ)) ^ p * θ ^ d) :=
          sum_comp_siteInfDist_le (fun d ↦ (4 * (d : ℝ)) ^ p * θ ^ d)
            (fun d ↦ mul_nonneg
              (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) p)
              (pow_nonneg hθ0.le d)) J hJ
      _ ≤ 81 * 4 ^ p * powGeomSum (p + 4) θ := sum_range_shell_le p hp hθ0.le hθ1 J
  exact hfirst

/-- **`HKU0` (`ballMomentWeight`).** The bound of the `p`-th moment of the ball of radius `R`:
    its count `(2 R + 1)⁴` times `(4 R) ^ p`. -/
def ballMomentWeight (p R : ℕ) : ℝ := ((2 * R + 1 : ℕ) : ℝ) ^ 4 * (4 * (R : ℝ)) ^ p

/-- The weight of a ball is not negative. -/
theorem ballMomentWeight_nonneg (p R : ℕ) : 0 ≤ ballMomentWeight p R := by
  unfold ballMomentWeight
  positivity

/-- **`HKU0` (`sum_ball_centredNorm_pow_le`).** The `p`-th moment of the sites within the
    distance `R` of the origin is at most `ballMomentWeight p R`. -/
theorem sum_ball_centredNorm_pow_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (p R : ℕ) :
    ∑ z : Site4D N, (if siteInfDist (0 : Site4D N) z ≤ R then centredNorm z ^ p else 0) ≤
      ballMomentWeight p R := by
  have h4R : (0 : ℝ) ≤ 4 * (R : ℝ) := by positivity
  have hterm : ∀ z : Site4D N,
      (if siteInfDist (0 : Site4D N) z ≤ R then centredNorm z ^ p else 0) ≤
        (if siteInfDist (0 : Site4D N) z ≤ R then (4 * (R : ℝ)) ^ p else 0) := fun z ↦ by
    by_cases h : siteInfDist (0 : Site4D N) z ≤ R
    · rw [ite_eq_left h, ite_eq_left h]
      exact pow_le_pow_left₀ (centredNorm_nonneg z)
        ((centredNorm_le_four_mul_siteInfDist z).trans
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num))) p
    · rw [ite_eq_right h, ite_eq_right h]
  have hcard : ((Finset.univ.filter fun z : Site4D N ↦
      siteInfDist (0 : Site4D N) z ≤ R).card : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 4 := by
    have h := card_concentricBlockBall4D_le_orp2b (0 : Site4D N) R
    exact_mod_cast h
  calc ∑ z : Site4D N, (if siteInfDist (0 : Site4D N) z ≤ R then centredNorm z ^ p else 0)
      ≤ ∑ z : Site4D N,
          (if siteInfDist (0 : Site4D N) z ≤ R then (4 * (R : ℝ)) ^ p else 0) :=
        Finset.sum_le_sum fun z _ ↦ hterm z
    _ = ((Finset.univ.filter fun z : Site4D N ↦
          siteInfDist (0 : Site4D N) z ≤ R).card : ℝ) * (4 * (R : ℝ)) ^ p := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 4 * (4 * (R : ℝ)) ^ p :=
        mul_le_mul_of_nonneg_right hcard (pow_nonneg h4R p)

/-- **`HKU0` (`sum_far_abs_mul_centredNorm_pow_le`).** THE FAR PART OF A MOMENT, SHELL BY
    SHELL. For radii `Rs 0, Rs 1, …` and numbers `bs i ≥ 0` with `|k z| ≤ bs i` at every site
    farther than `Rs i` from the origin, `i ≤ m`: the `p`-th moment of the kernel over the
    sites farther than `Rs 0` is at most
    `Σ_{i < m} bs i · ballMomentWeight p (Rs (i + 1)) + bs m · Σ_z ‖z‖ ^ p`. -/
theorem sum_far_abs_mul_centredNorm_pow_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (k : Site4D N → ℝ) (p : ℕ) (m : ℕ) :
    ∀ (Rs : ℕ → ℕ) (bs : ℕ → ℝ), (∀ i ≤ m, 0 ≤ bs i) →
      (∀ i ≤ m, ∀ z : Site4D N, Rs i < siteInfDist (0 : Site4D N) z → |k z| ≤ bs i) →
      ∑ z : Site4D N,
          (if Rs 0 < siteInfDist (0 : Site4D N) z then |k z| * centredNorm z ^ p else 0) ≤
        ∑ i ∈ Finset.range m, bs i * ballMomentWeight p (Rs (i + 1)) +
          bs m * ∑ z : Site4D N, centredNorm z ^ p := by
  induction m with
  | zero =>
      intro Rs bs hbs hfar
      rw [Finset.range_zero, Finset.sum_empty, zero_add, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      have hn : 0 ≤ centredNorm z ^ p := pow_nonneg (centredNorm_nonneg z) p
      by_cases h : Rs 0 < siteInfDist (0 : Site4D N) z
      · rw [ite_eq_left h]
        exact mul_le_mul_of_nonneg_right (hfar 0 le_rfl z h) hn
      · rw [ite_eq_right h]
        exact mul_nonneg (hbs 0 le_rfl) hn
  | succ m ih =>
      intro Rs bs hbs hfar
      have hstep : ∀ z : Site4D N,
          (if Rs 0 < siteInfDist (0 : Site4D N) z then |k z| * centredNorm z ^ p else 0) ≤
            bs 0 * (if siteInfDist (0 : Site4D N) z ≤ Rs 1 then centredNorm z ^ p else 0) +
              (if Rs 1 < siteInfDist (0 : Site4D N) z then |k z| * centredNorm z ^ p
                else 0) := fun z ↦ by
        have hn : 0 ≤ centredNorm z ^ p := pow_nonneg (centredNorm_nonneg z) p
        have hx : 0 ≤ |k z| * centredNorm z ^ p := mul_nonneg (abs_nonneg _) hn
        by_cases h1 : siteInfDist (0 : Site4D N) z ≤ Rs 1
        · have h1' : ¬ Rs 1 < siteInfDist (0 : Site4D N) z := not_lt.mpr h1
          rw [ite_eq_left h1, ite_eq_right h1', add_zero]
          by_cases h0 : Rs 0 < siteInfDist (0 : Site4D N) z
          · rw [ite_eq_left h0]
            exact mul_le_mul_of_nonneg_right (hfar 0 (Nat.zero_le _) z h0) hn
          · rw [ite_eq_right h0]
            exact mul_nonneg (hbs 0 (Nat.zero_le _)) hn
        · have h1' : Rs 1 < siteInfDist (0 : Site4D N) z := not_le.mp h1
          rw [ite_eq_right h1, ite_eq_left h1', mul_zero, zero_add]
          by_cases h0 : Rs 0 < siteInfDist (0 : Site4D N) z
          · rw [ite_eq_left h0]
          · rw [ite_eq_right h0]
            exact hx
      have hih := ih (fun i ↦ Rs (i + 1)) (fun i ↦ bs (i + 1))
        (fun i hi ↦ hbs (i + 1) (Nat.succ_le_succ hi))
        (fun i hi z hz ↦ hfar (i + 1) (Nat.succ_le_succ hi) z hz)
      have hball := sum_ball_centredNorm_pow_le (N := N) p (Rs 1)
      have hb0 : 0 ≤ bs 0 := hbs 0 (Nat.zero_le _)
      calc ∑ z : Site4D N,
            (if Rs 0 < siteInfDist (0 : Site4D N) z then |k z| * centredNorm z ^ p else 0)
          ≤ ∑ z : Site4D N,
              (bs 0 * (if siteInfDist (0 : Site4D N) z ≤ Rs 1 then centredNorm z ^ p else 0) +
                (if Rs 1 < siteInfDist (0 : Site4D N) z then |k z| * centredNorm z ^ p
                  else 0)) := Finset.sum_le_sum fun z _ ↦ hstep z
        _ = bs 0 * ∑ z : Site4D N,
              (if siteInfDist (0 : Site4D N) z ≤ Rs 1 then centredNorm z ^ p else 0) +
            ∑ z : Site4D N,
              (if Rs 1 < siteInfDist (0 : Site4D N) z then |k z| * centredNorm z ^ p
                else 0) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ bs 0 * ballMomentWeight p (Rs 1) +
            (∑ i ∈ Finset.range m, bs (i + 1) * ballMomentWeight p (Rs (i + 1 + 1)) +
              bs (m + 1) * ∑ z : Site4D N, centredNorm z ^ p) :=
            add_le_add (mul_le_mul_of_nonneg_left hball hb0) hih
        _ = ∑ i ∈ Finset.range (m + 1), bs i * ballMomentWeight p (Rs (i + 1)) +
            bs (m + 1) * ∑ z : Site4D N, centredNorm z ^ p := by
            rw [Finset.sum_range_succ' (fun i ↦ bs i * ballMomentWeight p (Rs (i + 1))) m]
            ring

/-! ## Section 1 (`HKU1`). The moments of the Hessian kernel, uniformly in the torus -/

/-- **`HKU1` (`strideRadius`).** The radius of `J` strides: `(D₀ + 2)(3 J + 1)(n + 9)`. -/
def strideRadius (D₀ n J : ℕ) : ℕ := (D₀ + 2) * (3 * J + 1) * (n + 9)

/-- The radius of the strides does not decrease with their number. -/
theorem strideRadius_mono (D₀ n : ℕ) {J J' : ℕ} (h : J ≤ J') :
    strideRadius D₀ n J ≤ strideRadius D₀ n J' := by
  unfold strideRadius
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

/-- **`HKU1` (`hessMomentBoundUniform`).** The bound of the `p`-th moment of the Hessian kernel
    with the decay below the pocket floor: `F₁`, `E₁`, `E₂` are the Frobenius norm of `X`, the
    entry sum of `X` and the entry sum of `X X`, `a` the sharpness, `C`, `θ` the constant and
    the rate of the decay at the order of the sharpness, `c_f` the rate of the pocket floor,
    `D` the offset, `Rr J` the radius of `J` strides, `J₁` the number of strides up to which
    the floor is used, `m` the number of further strides and `S` the `p`-th moment of the
    torus. -/
def hessMomentBoundUniform (F₁ E₁ E₂ a C θ c_f β : ℝ) (D p : ℕ) (Rr : ℕ → ℕ) (J₁ m : ℕ)
    (S : ℝ) : ℝ :=
  a * ((2 * C * (F₁ + E₁) ^ 2 + E₂) / θ ^ (D + 1) * (81 * 4 ^ p * powGeomSum (p + 4) θ)) +
    a * (C * (F₁ + E₁) ^ 2) * (Real.exp (-(c_f * β)) / θ) * ballMomentWeight p (Rr J₁) +
    4 * a ^ 2 * E₁ ^ 2 *
      ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (J₁ + i) * ballMomentWeight p (Rr (J₁ + i + 1)) +
    4 * a ^ 2 * E₁ ^ 2 * (1 / 2 : ℝ) ^ (J₁ + m) * S

set_option maxHeartbeats 800000 in
-- One proof holds the three regimes of the entries (the decay at the order of the sharpness,
-- the pocket floor within the radius of `J₁` strides, the halving beyond it) and their sums
-- over the torus; the default limit of 200,000 heartbeats is raised fourfold for it.
/-- **`HKU1` (`hessKernel_moment_le_uniform`).** THE MOMENTS OF THE HESSIAN KERNEL OF THE
    INTEGRATED SLICE WITH THE DECAY BELOW THE POCKET FLOOR. There are `D_m`, `c_m`, `β_m`,
    `C_m`, `θ_m < 1`, `c_f > 0`, `D₀`, `C_n`, `c_gain`, free of the coupling and of the torus,
    such that on every doubled torus, for every direction, every `β ≥ β_m` with `c_m β ≥ 1`,
    every `J₁`, `m` with `(2 R + 1)⁴ exp(−c_gain β / 4) ≤ 1 / 16` at the radius `R` of
    `J₁ + m` strides, every tangent vector `X` and every `p ≥ 1`, the `p`-th moment of the
    kernel of that direction is at most `hessMomentBoundUniform`: the `p`-th moment of the
    torus enters with the coefficient `4 (a_ker β)² E² (1/2)^(J₁ + m)`. -/
theorem hessKernel_moment_le_uniform
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_m : ℕ) (c_m β_m C_m θ_m c_f : ℝ) (D₀ : ℕ) (C_n c_gain : ℝ),
      0 < D_m ∧ 0 < c_m ∧ 1 ≤ β_m ∧ 0 < C_m ∧ 0 < θ_m ∧ θ_m < 1 ∧ 0 < c_f ∧
      0 < D₀ ∧ 0 < C_n ∧ 0 < c_gain ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ : Fin 4) {β : ℝ} (_hβ : β_m ≤ β)
        (_hβc : 1 ≤ c_m * β) (J₁ m : ℕ)
        (_hcap : ((2 * strideRadius D₀ ⌈C_n * β⌉₊ (J₁ + m) + 1 : ℕ) : ℝ) ^ 4 *
            Real.exp (-(c_gain * β / 4)) ≤ 1 / 16)
        (X : rangeTangent L) (p : ℕ) (_hp : 1 ≤ p),
        ∑ z : Site4D Nc, |dirKernel
            (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X))
            μ z| * centredNorm z ^ p ≤
          hessMomentBoundUniform (frobNorm (X.1 * 1)) (entrySum (X.1 * 1))
            (entrySum (X.1 * (X.1 * 1))) (a_ker * β) C_m θ_m c_f β D_m p
            (strideRadius D₀ ⌈C_n * β⌉₊) J₁ m (∑ z : Site4D Nc, centredNorm z ^ p) := by
  obtain ⟨c_p, β_p, C_p, hcp, hβp, hCp, hprior⟩ :=
    hessKernel_abs_le_orderOfSharpness_uniform L ha_pos ha_max
  obtain ⟨D_v, c_v, β_v, C_v, θ_v, c_f, hD, hcv, _, hCv, hθ0, hθ1, hcf, hfloor, hdec⟩ :=
    hessKernel_abs_le_decay_downTo_pocketFloor L ha_pos ha_max
  obtain ⟨D₀, C_n, c_gain, β_h, hD₀, hCn, hcg, _, hhalf⟩ :=
    hessKernel_abs_le_half_pow_of_strides L ha_pos ha_max
  refine ⟨D_v, min c_p c_v, max β_p (max β_v β_h), C_p + C_v, θ_v, c_f, D₀, C_n, c_gain, hD,
    lt_min hcp hcv, le_max_of_le_left hβp, by linarith, hθ0, hθ1, hcf, hD₀, hCn, hcg, ?_⟩
  intro Nc Nf _ _ hNf μ β hβ hβc J₁ m hcap X p hp
  have hβ_p : β_p ≤ β := (le_max_left _ _).trans hβ
  have hβ_v : β_v ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have hβ_h : β_h ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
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
  -- the three regimes at a site
  obtain ⟨k, hk_def⟩ : ∃ k : Site4D Nc → ℝ, k = dirKernel
      (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)) μ :=
    ⟨_, rfl⟩
  rw [← hk_def] at hprior' hdecay' ⊢
  obtain ⟨K₀, hK₀_def⟩ : ∃ x : ℝ, x = (a_ker * β) *
      ((C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 +
        entrySum (X.1 * (X.1 * 1))) := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ x : ℝ, x = (a_ker * β) *
      ((C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) := ⟨_, rfl⟩
  rw [← hK₀_def] at hprior' hK₀
  rw [← hA_def] at hdecay' hA
  have hpt := abs_le_decayProfile_add_floor k hK₀ hA hθ0 hθ1 D_v ⌊c_v * β⌋₊ hR hprior' hdecay'
  obtain ⟨c₁, hc₁_def⟩ : ∃ x : ℝ, x = (K₀ + A) / θ_v ^ (D_v + 1) := ⟨_, rfl⟩
  have hc₁_nn : 0 ≤ c₁ := by
    rw [hc₁_def]
    exact div_nonneg (add_nonneg hK₀ hA) (pow_pos hθ0 _).le
  obtain ⟨Fl, hFl_def⟩ : ∃ x : ℝ, x = A * (Real.exp (-(c_f * β)) / θ_v) := ⟨_, rfl⟩
  have hFl_nn : 0 ≤ Fl := by
    rw [hFl_def]
    exact mul_nonneg hA (div_nonneg (Real.exp_pos _).le hθ0.le)
  have hpt' : ∀ z : Site4D Nc,
      |k z| ≤ c₁ * θ_v ^ siteInfDist (0 : Site4D Nc) z + Fl := fun z ↦ by
    have h1 := hpt z
    have h2 : A * θ_v ^ ⌊c_v * β⌋₊ ≤ Fl := by
      rw [hFl_def]
      exact mul_le_mul_of_nonneg_left (hfloor hβ_pos) hA
    rw [← hc₁_def] at h1
    linarith
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = ⌈C_n * β⌉₊ := ⟨_, rfl⟩
  rw [← hn_def] at hcap ⊢
  have hE_nn : 0 ≤ entrySum (X.1 * 1) := (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hfar : ∀ i ≤ m, ∀ z : Site4D Nc,
      strideRadius D₀ n (J₁ + i) < siteInfDist (0 : Site4D Nc) z →
      |k z| ≤ 4 * (a_ker * β) ^ 2 * entrySum (X.1 * 1) ^ 2 * (1 / 2 : ℝ) ^ (J₁ + i) := by
    intro i hi z hz
    have hmono := strideRadius_mono D₀ n (J := J₁ + i) (J' := J₁ + m) (by omega)
    have hcap_i : ((2 * ((D₀ + 2) * (3 * (J₁ + i) + 1) * (⌈C_n * β⌉₊ + 9)) + 1 : ℕ) : ℝ) ^ 4 *
        Real.exp (-(c_gain * β / 4)) ≤ 1 / 16 := by
      rw [← hn_def]
      have h1 : ((2 * strideRadius D₀ n (J₁ + i) + 1 : ℕ) : ℝ) ≤
          ((2 * strideRadius D₀ n (J₁ + m) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hcap
    have hfar_i : (D₀ + 2) * (3 * (J₁ + i) + 1) * (⌈C_n * β⌉₊ + 9) <
        siteInfDist (0 : Site4D Nc) ((z, μ) : Link4D Nc).1 := by
      rw [← hn_def]
      exact hz
    have h := hhalf hNf (0 : Site4D Nc) μ hβ_h (J₁ + i) hcap_i X ((z, μ) : Link4D Nc) hfar_i
    rw [hk_def]
    exact h
  have hbs_nn : ∀ i ≤ m,
      0 ≤ 4 * (a_ker * β) ^ 2 * entrySum (X.1 * 1) ^ 2 * (1 / 2 : ℝ) ^ (J₁ + i) :=
    fun i _ ↦ by positivity
  have hG := sum_far_abs_mul_centredNorm_pow_le k p m
    (fun i ↦ strideRadius D₀ n (J₁ + i))
    (fun i ↦ 4 * (a_ker * β) ^ 2 * entrySum (X.1 * 1) ^ 2 * (1 / 2 : ℝ) ^ (J₁ + i))
    hbs_nn hfar
  -- the near part
  have hnear : ∑ z : Site4D Nc,
      (if siteInfDist (0 : Site4D Nc) z ≤ strideRadius D₀ n J₁ then
        |k z| * centredNorm z ^ p else 0) ≤
      c₁ * (81 * 4 ^ p * powGeomSum (p + 4) θ_v) +
        Fl * ballMomentWeight p (strideRadius D₀ n J₁) := by
    have hterm : ∀ z : Site4D Nc,
        (if siteInfDist (0 : Site4D Nc) z ≤ strideRadius D₀ n J₁ then
          |k z| * centredNorm z ^ p else 0) ≤
        c₁ * (θ_v ^ siteInfDist (0 : Site4D Nc) z * centredNorm z ^ p) +
          Fl * (if siteInfDist (0 : Site4D Nc) z ≤ strideRadius D₀ n J₁ then
            centredNorm z ^ p else 0) := fun z ↦ by
      have hn : 0 ≤ centredNorm z ^ p := pow_nonneg (centredNorm_nonneg z) p
      have hθn : 0 ≤ c₁ * (θ_v ^ siteInfDist (0 : Site4D Nc) z * centredNorm z ^ p) :=
        mul_nonneg hc₁_nn (mul_nonneg (pow_nonneg hθ0.le _) hn)
      by_cases h : siteInfDist (0 : Site4D Nc) z ≤ strideRadius D₀ n J₁
      · rw [ite_eq_left h, ite_eq_left h]
        have h1 := mul_le_mul_of_nonneg_right (hpt' z) hn
        linarith [h1, show (c₁ * θ_v ^ siteInfDist (0 : Site4D Nc) z + Fl) *
            centredNorm z ^ p =
          c₁ * (θ_v ^ siteInfDist (0 : Site4D Nc) z * centredNorm z ^ p) +
            Fl * centredNorm z ^ p by ring]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero, add_zero]
        exact hθn
    have h1 := sum_pow_siteInfDist_mul_centredNorm_pow_le (N := Nc) hθ0 hθ1 p hp
    have h2 := sum_ball_centredNorm_pow_le (N := Nc) p (strideRadius D₀ n J₁)
    calc ∑ z : Site4D Nc,
          (if siteInfDist (0 : Site4D Nc) z ≤ strideRadius D₀ n J₁ then
            |k z| * centredNorm z ^ p else 0)
        ≤ ∑ z : Site4D Nc,
            (c₁ * (θ_v ^ siteInfDist (0 : Site4D Nc) z * centredNorm z ^ p) +
              Fl * (if siteInfDist (0 : Site4D Nc) z ≤ strideRadius D₀ n J₁ then
                centredNorm z ^ p else 0)) := Finset.sum_le_sum fun z _ ↦ hterm z
      _ = c₁ * ∑ z : Site4D Nc, θ_v ^ siteInfDist (0 : Site4D Nc) z * centredNorm z ^ p +
            Fl * ∑ z : Site4D Nc,
              (if siteInfDist (0 : Site4D Nc) z ≤ strideRadius D₀ n J₁ then
                centredNorm z ^ p else 0) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ c₁ * (81 * 4 ^ p * powGeomSum (p + 4) θ_v) +
            Fl * ballMomentWeight p (strideRadius D₀ n J₁) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hc₁_nn)
            (mul_le_mul_of_nonneg_left h2 hFl_nn)
  -- the split of the torus at the radius of `J₁` strides
  have hsplit : ∀ z : Site4D Nc, |k z| * centredNorm z ^ p =
      (if siteInfDist (0 : Site4D Nc) z ≤ strideRadius D₀ n J₁ then
        |k z| * centredNorm z ^ p else 0) +
      (if strideRadius D₀ n (J₁ + 0) < siteInfDist (0 : Site4D Nc) z then
        |k z| * centredNorm z ^ p else 0) := fun z ↦ by
    rw [Nat.add_zero]
    by_cases h : siteInfDist (0 : Site4D Nc) z ≤ strideRadius D₀ n J₁
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (not_le.mp h), zero_add]
  have htotal : ∑ z : Site4D Nc, |k z| * centredNorm z ^ p =
      ∑ z : Site4D Nc,
        (if siteInfDist (0 : Site4D Nc) z ≤ strideRadius D₀ n J₁ then
          |k z| * centredNorm z ^ p else 0) +
      ∑ z : Site4D Nc,
        (if strideRadius D₀ n (J₁ + 0) < siteInfDist (0 : Site4D Nc) z then
          |k z| * centredNorm z ^ p else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ hsplit z
  rw [htotal]
  have hsum_eq : ∑ i ∈ Finset.range m,
        4 * (a_ker * β) ^ 2 * entrySum (X.1 * 1) ^ 2 * (1 / 2 : ℝ) ^ (J₁ + i) *
          ballMomentWeight p (strideRadius D₀ n (J₁ + (i + 1))) =
      4 * (a_ker * β) ^ 2 * entrySum (X.1 * 1) ^ 2 *
        ∑ i ∈ Finset.range m,
          (1 / 2 : ℝ) ^ (J₁ + i) * ballMomentWeight p (strideRadius D₀ n (J₁ + i + 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_assoc]; ring
  have hG' : ∑ z : Site4D Nc,
      (if strideRadius D₀ n (J₁ + 0) < siteInfDist (0 : Site4D Nc) z then
        |k z| * centredNorm z ^ p else 0) ≤
      4 * (a_ker * β) ^ 2 * entrySum (X.1 * 1) ^ 2 *
          ∑ i ∈ Finset.range m,
            (1 / 2 : ℝ) ^ (J₁ + i) * ballMomentWeight p (strideRadius D₀ n (J₁ + i + 1)) +
        4 * (a_ker * β) ^ 2 * entrySum (X.1 * 1) ^ 2 * (1 / 2 : ℝ) ^ (J₁ + m) *
          ∑ z : Site4D Nc, centredNorm z ^ p := by
    rw [← hsum_eq]
    exact hG
  have hc₁_eq : c₁ * (81 * 4 ^ p * powGeomSum (p + 4) θ_v) =
      (a_ker * β) * ((2 * (C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 +
        entrySum (X.1 * (X.1 * 1))) / θ_v ^ (D_v + 1) *
        (81 * 4 ^ p * powGeomSum (p + 4) θ_v)) := by
    rw [hc₁_def, hK₀_def, hA_def]
    ring
  have hFl_eq : Fl * ballMomentWeight p (strideRadius D₀ n J₁) =
      (a_ker * β) * ((C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) *
        (Real.exp (-(c_f * β)) / θ_v) * ballMomentWeight p (strideRadius D₀ n J₁) := by
    rw [hFl_def, hA_def]
  unfold hessMomentBoundUniform
  rw [← hc₁_eq, ← hFl_eq]
  linarith [hnear, hG']

end

end Aperanton.MomentsOfTheHessianKernelUniformlyInTheTorusBelowThePocketFloor4D
