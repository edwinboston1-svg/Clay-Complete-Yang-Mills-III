/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FiveStatementsInThePlaceOfTheRemainingConjunctsOfTheTowerStatement4D
import Aperanton.PairOfACentredFieldFromTheBoundOfItsAnnulusConditionalOnAnEvent4D

/-!
# The pair of a raw channel of a tower from the bound of its annulus conditionals

Namespace `Aperanton.PairOfARawChannelOfATower4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The bound of the annulus conditionals of a tower (`AnnulusBoundOfTheTowerAtScheduleHyp` of
root 2571), the pair of a centred field from the bound of its annulus conditional (root 2573),
the laws of the raw fields of a tower (`idcRawField_laws`), their sub-exponential sup norm
under polynomially bounded multipliers (`idcRawField_subExp_of_polyBoundedMultipliers`) and
the bounds of the annulus radius (`uvAnnulusRadius_bounds`).

## What it proves

* `tendsto_level_mul_twoLoopSpacing`: `16 (m + 3) a_m → 0` along the dyadic spacing.
* `tower_rawChannel_pair_le_of_annulusBound`: for a tower `b` with polynomially bounded
  multipliers and a limit of its trace mixing, and exponents `p_uv`: IF the tower has the
  bound of the annulus conditionals, THEN there are its constants `γ_lf`, `M_mgf`, `r_UV`,
  `L_weib`, `c_weib` such that for every channel `α`, every `0 < δ ≤ r_UV` and every `c > 0`
  there is `C ≥ 0` with: at all large rungs `m`, at every two sites whose physical distance is
  at least `δ / 3`, the size of the mean of the product of the centred raw field of the
  channel at the two sites is at most
  `(c_weib α · R⁻ᵖ)² (2 L_weib α)! M_mgf + (2 e^(c / a_m))² · C e^(-γ_lf R)`,
  with `R = uvAnnulusRadius δ a_m` and `p = p_uv α`.

## Why

The tower statement asks floors of pairs in some conjuncts and the bound of the annulus
conditionals in another. The second gives a bound FROM ABOVE of every pair of a raw channel
at separated sites, of the order `R⁻²ᵖ`, that is `(a_m / δ)^(2p)`: for the scaled fields, a
bound by a multiple of `δ^(-2p)` that does not depend on the rung. A floor of a pair that
grows faster in `1 / δ` contradicts it; this is the statement behind the reading of section
17 of `proofplan_1219/hb/tower_1224/CLAUSES.md`.

## The controls

The second term is the weight of the complement of the event times the square of twice the
sup norm of the raw field; with `c` small against `γ_lf δ / 16` it is smaller than every power
of the spacing. With the two sites closer than `δ / 3` the hypothesis of the bound of root
2573 (the separation `4 R + 3`) is not met and no bound is stated.

## The field it works towards

The tower statement with growth at a base exponent (root 2561; the argument `hfb` of the end
theorems, retyped): a consequence of its first dynamical conjunct for every channel of every
tower with the laws. It proves no conjunct of the tower statement.
-/

set_option autoImplicit false

namespace Aperanton.PairOfARawChannelOfATower4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D
open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.PrimitiveLayer3BCorrelatorRoutes4D
open Aperanton.UnboundedCold Aperanton.CentreFluxSwapSplit4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.UVBrillingerCumulantAndGoodEventAF4D
open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D
open Aperanton.FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheFourLayerWeld4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.GroundedTheoryWithTheGapOfTheColdBoxFromTheCoverSchedule4D
open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SpanningCutSetLayer2ARotAFUrsellReduction4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D
open Aperanton.CorrelatorFinishLineScoreboardFromNamedStatements4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.LieExpHaarJacobian4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.IteratedMandatoryCoverAndTwoLoopShooting4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.CentreFluxEater4D Aperanton.CentreFluxSwapSplit4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.OnePhysicalTorusSequence4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D
open Aperanton.TowerStatementWithGrowingCurvature4D
open Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D
open Aperanton.TowerStatementWithGrowthAtABaseExponent4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D (withFourKindRows fourKindGrowth)
open Aperanton.FourKindTowerAtABaseExponent4D
  (withCurvExponent tunedTower_withFourKindRows_classLaws_atBase)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (PairCarry pseudoPair stressPair)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2
  (DiffPairCarry su2_fourKindTower_weyl_excited_of_carry)
open Aperanton.FourKindTowerPseudoscalarAndStressFloors4D
  (su2_fourKindTower_floors_of_carries)
open Aperanton.TowerStatementOfSU2FromThreeCarries4D
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (JointExcessVarianceHyp idc_jointMomentClause_of_jointExcessVariance one_le_jointConstant)
open Aperanton.FiveStatementsOfTheTowerStatement4D (AnnulusBoundOfTheTowerAtScheduleHyp)
open Aperanton.PairFromTheAnnulusBound4D
  (abs_ymExpect4D_centred_pair_le_of_annulus_bound_supNorm)
open Aperanton.ClaySpecLatticeVariance4D (centred)
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D (siteZeroSupNorm siteZeroSupNorm_laws)
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
  (HasPolyBoundedRenormMultipliers4D idcRawField_subExp_of_polyBoundedMultipliers)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
  (idcRawField idcRawField_laws tendsto_natCast_mul_twoLoopSpacing)
open Aperanton.UVCompositeOperatorLocalization4D (uvAnnulusRadius uvAnnulusRadius_bounds)

noncomputable section

/-- `16 (m + 3) a_m → 0` along the dyadic spacing of a schedule. -/
theorem tendsto_level_mul_twoLoopSpacing {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] :
    Tendsto (fun m : ℕ ↦ 16 * ((m : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0) := by
  have hsp := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have h1 := ((tendsto_natCast_mul_twoLoopSpacing hℓ M₁).const_mul 16).add
    (hsp.2.2.2.const_mul 48)
  rw [mul_zero, mul_zero, add_zero] at h1
  refine h1.congr fun m ↦ ?_
  ring

/-- **THE PAIR OF A RAW CHANNEL OF A TOWER FROM THE BOUND OF ITS ANNULUS CONDITIONALS.** For a
tower `b` with polynomially bounded multipliers and a limit of its trace mixing, and exponents
`p_uv`, along a two-loop schedule: if the tower has the bound of the annulus conditionals of
root 2571, then there are its constants `γ_lf > 0`, `M_mgf ≥ 1`, `r_UV > 0`, `L_weib` and
`c_weib ≥ 0` such that for every channel `α`, every `0 < δ ≤ r_UV` and every `c > 0` there is
`C ≥ 0` with: at all large rungs `m`, at every two sites whose physical distance is at least
`δ / 3`, the size of the mean of the product of the centred raw field of the channel at the
two sites is at most `(c_weib α · R⁻ᵖ)² (2 L_weib α)! M_mgf + (2 e^(c / a_m))² · C e^(-γ_lf R)`
with `R` the annulus radius at `δ` and `p = p_uv α`. -/
theorem tower_rawChannel_pair_le_of_annulusBound
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf z_tr : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ)
    (K : ℕ → ℕ) (b : CurvatureRenormTower4D)
    (hZ_tr : Tendsto b.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D (L.carrier.wilsonPlaq 1) L.repDim d_F
      (twoLoopSpacing ℓ_conf M₁) b)
    (p_uv : FullChannelIdx4D → ℕ)
    (hb : AnnulusBoundOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv) :
    ∃ (γ_lf M_mgf r_UV : ℝ) (L_weib : FullChannelIdx4D → ℕ) (c_weib : FullChannelIdx4D → ℝ),
      0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧ (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
      ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV → ∀ {c : ℝ}, 0 < c →
        ∃ C_lf : ℝ, 0 ≤ C_lf ∧ ∀ᶠ m : ℕ in atTop,
          ∀ σ : Fin 2 → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
            (∀ i j : Fin 2, i ≠ j → δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
              (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
            |ymExpect4D G F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (fun U ↦ ∏ i : Fin 2,
                  centred F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv α m) (σ i) U)| ≤
              (c_weib α *
                  ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv α)) ^ 2 *
                  ((2 * L_weib α).factorial : ℝ) * M_mgf +
                (2 * Real.exp (c / twoLoopSpacing ℓ_conf M₁ m)) ^ 2 *
                  (C_lf * Real.exp
                    (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) := by
  obtain ⟨γ_lf, M_mgf, r_UV, L_weib, c_weib, h6, h7, h8, h9, h13⟩ := hb
  refine ⟨γ_lf, M_mgf, r_UV, L_weib, c_weib, h6, h7, h8, h9, fun α {δ} hδ hδr {c} hc ↦ ?_⟩
  obtain ⟨C_lf, hC, hev⟩ := h13 1 le_rfl (fun _ ↦ α) hδ hδr
  refine ⟨C_lf, hC, ?_⟩
  have hsp := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have hsub : ∀ᶠ m : ℕ in atTop,
      siteZeroSupNorm (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv α m) ≤
        Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) :=
    idcRawField_subExp_of_polyBoundedMultipliers L F_faith hℓ M₁ β_cross δβ K b hZ_tr hpoly
      p_uv α hc
  have hlim : ∀ᶠ m : ℕ in atTop, 16 * ((m : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m ≤ δ :=
    (tendsto_level_mul_twoLoopSpacing hℓ M₁).eventually (Iic_mem_nhds hδ)
  filter_upwards [hev, hsub, hlim] with m hm hs hl σ hsep
  obtain ⟨hR1, hrR, -, -, -, hsep'⟩ := uvAnnulusRadius_bounds (r_loc := m) (hsp.1 m) hδ hl
  obtain ⟨E, Y, hE, hY, hbd, hint, hmgf, htail⟩ :=
    hm (fun _ ↦ 0) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
  have e1 : ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
      ∑ i : Fin 1, Y i W = Y 0 W := fun W ↦ by simp
  simp only [e1, pow_one] at hint hmgf
  have hlaws := idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K
    (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv α m
  have hpair := abs_ymExpect4D_centred_pair_le_of_annulus_bound_supNorm (s := F_sc.wilsonPlaq)
    (continuous_charPlaq G F_sc.rep) (twoLoopBetaSchedule G L β_cross δβ m) hR1 hrR σ
    (fun i j hij ↦ hsep' (hsep i j hij)) _ hlaws.1 hlaws.2.1 hlaws.2.2 hE (hY 0) (hbd 0) hint
    hmgf htail
  have hnn := (siteZeroSupNorm_laws _ (hlaws.1 0)).1
  have hsq : (2 * siteZeroSupNorm (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv α m)) ^ 2 ≤
      (2 * Real.exp (c / twoLoopSpacing ℓ_conf M₁ m)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg zero_le_two hnn) (mul_le_mul_of_nonneg_left hs zero_le_two) 2
  exact hpair.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hsq (mul_nonneg hC (Real.exp_pos _).le)))

end

end Aperanton.PairOfARawChannelOfATower4D
