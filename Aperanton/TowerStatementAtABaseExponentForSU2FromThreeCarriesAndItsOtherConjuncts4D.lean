/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TowerStatementWithGrowingCurvatureMultipliersAtABaseExponent4D
import Aperanton.ConjunctsFortyOneAndFortyTwoForTheFourKindTowerOfSU2FromTheTwoCarries4D
import Aperanton.FirstMemberOfConjunct43ForTheFourKindTowerOfSU2FromTheCarryOfTheDifferencePair4D

/-!
# The tower statement at a base exponent for SU(2) from three carries and its other conjuncts

Namespace `Aperanton.TowerStatementOfSU2FromThreeCarries4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The tower statement with growth at a base exponent
(`FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp`, root 2561), the tower with four kinds
on the tuned tower (roots 846 and 2553), its laws at a base exponent (the set 1224wv), and the
three carries: of the pseudoscalar pair and of the stress pair (root 2530), of the pair of the
difference field with the factor of the fourth kind (root 2557).

## What it proves

* `fourKindTunedTower`: the tower with four-kind curvature rows on the tuned tower with the
  stress multiplier `β_m a_m⁻⁴`, along a two-loop schedule.
* `RemainingConjunctsOfTheTowerStatementAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross
  δβ K b p_uv`: for a GIVEN tower `b` and GIVEN exponents `p_uv`, the conjuncts of the tower
  statement that are left when the three laws, the two growth conditions, the package,
  conjuncts 41 and 42 and the first member of conjunct 43 are taken out: the bound of the
  annulus conditionals, the rotation conjunct, the Ward conjunct (conjunct 40), members 2 to 6
  of conjunct 43, and conjuncts 44 to 46, under the premises of the tower statement, word for
  word.
* `su2_towerStatementAtBase_of_three_carries`: for a group datum of SU(2) with the
  fundamental plaquette function, along a two-loop schedule with positive couplings: IF the
  three carries hold with positive factors, the parameters of the tower have their bounds
  (the limit of the trace mixing is not zero, polynomial bounds, the rate of the growth), and
  the remaining conjuncts hold for the tower with four kinds at the exponents
  `withCurvExponent canonicalReflWiredPUV q`, THEN the tower statement with growth at a base
  exponent holds along the schedule.

## Why

The tower statement asks for the existence of a tower with sixteen properties. Here the tower
is named, and of its properties the three laws, the two growth conditions and the package are
theorems (roots 2553 and the set 1224wv), conjuncts 41 and 42 and the first member of conjunct
43 follow from three carries (root 2530, the set 1224wx, root 2557); what is left is ONE
statement about ONE tower.

## The controls

The remaining statement is cut from the text of root 2561 by
`proofplan_1219/hb/rg/gen_o.cjs` at lines checked by their first words; nothing in it is
reworded. With the carries false the theorem says nothing; the carries and the remaining
statement are held by no statement of the library.

## The field it works towards

The argument `hfb` of the end theorems, retyped (root 2561), for SU(2): the statement itself,
from three carries and one remaining statement on the tower with four kinds. With the twins
`X_base` of root 2562 every end theorem of SU(2) takes these in the place of `hfb`.
-/

set_option autoImplicit false

namespace Aperanton.TowerStatementOfSU2FromThreeCarries4D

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

noncomputable section

/-! ## Section 1: the tower -/

/-- **The tower with four kinds on the tuned tower**: the tuned tower of root 846 on the
spacing and the couplings of a two-loop schedule, with the diagonal stress factor `z_diag`,
the off-diagonal stress factor `1`, the trace mixing `z_tr` and the word subtractions
`polySub`, and with the four-kind curvature rows of root 2553 at the factors `ζs`, `ζp`, `ζT`,
`ζW`. -/
abbrev fourKindTunedTower
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ z_diag z_tr ζs ζp ζT ζW : ℕ → ℝ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule G L β_cross δβ m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hW : ∀ m : ℕ, 0 < ζW m) : CurvatureRenormTower4D :=
  withFourKindRows
    (tunedHypercubicReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
      (twoLoopBetaSchedule G L β_cross δβ) z_diag (fun _ ↦ 1) z_tr polySub
      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos (fun _ ↦ one_pos))
    (twoLoopSpacing ℓ_conf M₁) ζs ζp ζT ζW
    (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hW

/-! ## Section 2: the conjuncts of the tower statement that remain -/

/-- **THE REMAINING CONJUNCTS OF THE TOWER STATEMENT, FOR A GIVEN TOWER AND GIVEN EXPONENTS.**
The tower statement with growth at a base exponent of root 2561 with the tower `b` and the
exponents `p_uv` as arguments, and with the three laws, the two growth conditions, the package,
conjuncts 41 and 42 and the first member of conjunct 43 taken out. What stands: under the
premises of the tower statement, the bound of the annulus conditionals, the rotation conjunct,
the Ward conjunct, members 2 to 6 of conjunct 43, and conjuncts 44 to 46, word for word. -/
def RemainingConjunctsOfTheTowerStatementAtScheduleLimitHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) : Prop :=
  ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {c_AF : ℝ}, 0 < c_AF →
    ∀ (ν : ℕ → ℕ), StrictMono ν →
    ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S)
      (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
        (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
      (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0),
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) →
    (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    ∃ (γ_lf M_mgf r_UV : ℝ)
      (L_weib : FullChannelIdx4D → ℕ) (c_weib : FullChannelIdx4D → ℝ)
      (q_norm : ℕ) (r_base : ℝ) (E_ope : OPERemainderExponent4D)
      (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
        Fin K_ord → FullChannelIdx4D)
      (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
      (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
        Fin K_ord → Spacetime4 → ℂ)
      (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
      (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
      (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
        (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ),
      0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
      (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          ∀ σ : Fin n → Site4D (cube4 (twoLoopTorusSide M₁ K m)),
            (∀ i j : Fin n, i ≠ j →
              δ / 3 ≤ twoLoopSpacing ℓ_conf M₁ m *
                (torusInfDist (twoLoopTorusSide M₁ K m) (σ i) (σ j) : ℝ)) →
            ∃ (G_joint : Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
              (Y : Fin n → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
              MeasurableSet G_joint ∧
              (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
              (∀ i : Fin n, ∀ U ∈ G_joint,
                |annulusCondCentred G F_sc.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (twoLoopTorusSide M₁ K m)
                    (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (αs i) m)
                    (σ i) U| ≤
                  c_weib (αs i) *
                    ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)⁻¹) ^ (p_uv (αs i)) *
                    (Y i U) ^ (L_weib (αs i))) ∧
              Integrable
                (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m) U *
                  G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
                (linkHaar4D G (cube4 (twoLoopTorusSide M₁ K m))) ∧
              ymExpect4D G F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
              ymExpect4D G F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint *
                  Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) ∧
      (∀ (n : ℕ) (us : Fin n → Σ s : FullSectorIdx4D, Fin (fullSecDim4D s))
        (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (fullBasisChan4D (us i))))
                (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                  (fullBasisChan4D (us i)) m))
              (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
            ∑ js : (∀ i : Fin n, Fin (fullSecDim4D (us i).1)),
              ((∏ i : Fin n, fullDso4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
                latticeMixedSchwinger F_sc.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) n
                  (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^
                      (p_uv (fullBasisChan4D ⟨(us i).1, js i⟩)))
                    (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₁ K m))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                      (fullBasisChan4D ⟨(us i).1, js i⟩) m)) F.1)
          atTop (𝓝 0)) ∧
      (∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
        (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
        Tendsto (fun m : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (m_ord + 1)
            (Function.update
              (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r)))
                (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
                  (twoLoopBetaSchedule G L β_cross δβ)
                  (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b)) (ξ₀ j) m) i₀
              (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun r ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                  (twoLoopBetaSchedule G L β_cross δβ r)
                  (cube4 (twoLoopTorusSide M₁ K r)))
                (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
                  (twoLoopBetaSchedule G L β_cross δβ)
                  (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b))
                (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
          atTop (𝓝 0)) ∧
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ,
          (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
            (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule G L β_cross δβ)
              (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b))
            (fun k : ℕ ↦ ν (μ k)) S_mix →
        ∀ (sys : MCTensorSO4System S S_mix (kroneckerThetaSign nonTagBijectiveEmbed))
          (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
            (F_s : OffDiagSchwartzSubmodule n),
            S_mix n αs (offDiagO4N n thetaMat4D F_s) =
              ((∏ i : Fin n,
                kroneckerThetaSign nonTagBijectiveEmbed (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
          (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              ⟪mcGNSVacuum
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl),
                mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedPoly4D w) f⟫_ℂ = 0 ∧
              mcGNSChannelState
                (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                  (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                  (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                (embedPoly4D w) f ≠ 0) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∀ f : SchwartzMap Spacetime4 ℂ,
              (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
                q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                  (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
              ‖mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedLoopPoly4D p) f -
                ⟪mcGNSVacuum
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl),
                  mcGNSChannelState
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                    (embedLoopPoly4D p) f⟫_ℂ •
                  mcGNSVacuum
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)‖ ≤ 1) ∧
          (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
            ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
              (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
              (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
                q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
                  (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
              ⟪mcGNSVacuum
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl),
                mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
              (1 / 2 : ℝ) ≤
                ‖mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedLoopPoly4D p) f‖) ∧
          (∀ D : ℕ,
            ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
              (f : Fin D → SchwartzMap Spacetime4 ℂ),
              (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
              (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
              (∀ i : Fin D,
                D ≤ fullChanDim4D (embedPoly4D (w i)) ∧
                  D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
              (∀ i : Fin D,
                ⟪mcGNSVacuum
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl),
                  mcGNSChannelState
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                    (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
              LinearIndependent ℂ (fun i : Fin D ↦
                mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedPoly4D (w i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦
                mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedLoopPoly4D (p i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦
                mcGNSChannelState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (embedPoly4D (w i)) (f i))) ∧
          (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D)
            (βs : Fin s → FullChannelIdx4D) {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ)
            (g : Fin s → SchwartzMap Spacetime4 ℂ)
            (hf : ∀ k : Fin r, ∀ v : Spacetime4,
              f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (hg : ∀ k : Fin s, ∀ v : Spacetime4,
              g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (ν_dir : Fin 4),
            Tendsto (fun R_idx : ℕ ↦
              ⟪mcGNSState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
                mcGNSState
                  (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                  (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                  (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                  (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                    (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ)
              atTop
              (𝓝 ⟪mcGNSState
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                    r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
                  Complex.I • mcGNSState
                    (boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
                      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
                      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl))
                    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
                    s βs
                    (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                      (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ))) ∧
      0 < r_base ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a' b' K_ord k z‖ ≤
          ampBound a' b' K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a' b' K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a') : ℝ) -
                (fullChanDim4D (embedTag4D b') : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a' b' K_ord k)) ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord n : ℕ)
        (γs : Fin n → FullChannelIdx4D) (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2)
              ((twoLoopTorusSide M₁ K m_idx : ℝ) * twoLoopSpacing ℓ_conf M₁ m_idx / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq
                  (twoLoopBetaSchedule G L β_cross δβ m_idx)
                  (cube4 (twoLoopTorusSide M₁ K m_idx)) (twoLoopSpacing ℓ_conf M₁ m_idx) (n + 2)
                  (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                    (1 * (twoLoopSpacing ℓ_conf M₁ m_idx)⁻¹ ^
                      (p_uv ((Fin.cons (embedTag4D a')
                        (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i)))
                    (twoLoopBetaSchedule G L β_cross δβ m_idx)
                    (cube4 (twoLoopTorusSide M₁ K m_idx))
                    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                      ((Fin.cons (embedTag4D a')
                        (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i) m_idx))
                  x : ℝ) : ℂ) -
              ((if a' = .scalar0pp ∧ b' = .scalar0pp then
                  (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 z) : ℂ)
                else offScalarIdentityC a' b' z) *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ m_idx)
                    (cube4 (twoLoopTorusSide M₁ K m_idx)) (twoLoopSpacing ℓ_conf M₁ m_idx) n
                    (fun j ↦ centredShiftScale F_sc.wilsonPlaq
                      (1 * (twoLoopSpacing ℓ_conf M₁ m_idx)⁻¹ ^ (p_uv (γs j)))
                      (twoLoopBetaSchedule G L β_cross δβ m_idx)
                      (cube4 (twoLoopTorusSide M₁ K m_idx))
                      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv (γs j) m_idx))
                    (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a' b' K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ m_idx)
                    (cube4 (twoLoopTorusSide M₁ K m_idx)) (twoLoopSpacing ℓ_conf M₁ m_idx)
                    (n + 1)
                    (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                      (1 * (twoLoopSpacing ℓ_conf M₁ m_idx)⁻¹ ^
                        (p_uv ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                          Fin (n + 1) → FullChannelIdx4D) i)))
                      (twoLoopBetaSchedule G L β_cross δβ m_idx)
                      (cube4 (twoLoopTorusSide M₁ K m_idx))
                      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
                        ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                          Fin (n + 1) → FullChannelIdx4D) i) m_idx))
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a' b' K_ord n γs x₀ δ_spec) *
                (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ope m_idx|)

/-! ## Section 3: the tower statement for SU(2) -/

/-- **THE TOWER STATEMENT WITH GROWTH AT A BASE EXPONENT FOR SU(2), FROM THREE CARRIES AND THE
REMAINING CONJUNCTS OF THE TOWER WITH FOUR KINDS.** For a group datum of SU(2) with the
fundamental plaquette function, along a two-loop schedule with positive couplings: if the pair
of the pseudoscalar field, the pair of the component `(0, 1)` of the stress field and the pair
of the difference field with the factor of the fourth kind have their carries with positive
factors, the parameters of the tower have their bounds, and the remaining conjuncts hold for
the tower with four kinds at the exponents `canonicalReflWiredPUV` with the curvature tags set
to `q`, then the tower statement with growth at a base exponent holds along the schedule. -/
theorem su2_towerStatementAtBase_of_three_carries
    (L : IsCompactConnectedSimpleLieGroup SU2Group)
    (F_sc : FaithfulGaugeCarrier SU2Group L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier SU2Group d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hchi : L.carrier.wilsonPlaq = charPlaq SU2Group su2FundRep)
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ z_diag z_tr ζs ζp ζT ζW : ℕ → ℝ) (K : ℕ → ℕ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (hβ_pos : ∀ m : ℕ, 0 < twoLoopBetaSchedule SU2Group L β_cross δβ m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hW : ∀ m : ℕ, 0 < ζW m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hβ_poly : ∃ (C_β : ℝ) (q_β : ℕ), 0 ≤ C_β ∧ ∀ m : ℕ,
      |twoLoopBetaSchedule SU2Group L β_cross δβ m| ≤
        C_β * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_β)
    (hzd_poly : ∃ (C_d : ℝ) (q_d : ℕ), 0 ≤ C_d ∧ ∀ m : ℕ,
      |z_diag m| ≤ C_d * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_d)
    (hsub_poly : ∀ w : DisplacedPlaqMonomial4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((polySub w m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_s)
    (hrate : ∀ k : ℕ, Tendsto
      (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * twoLoopSpacing ℓ_conf M₁ m)
      atTop (𝓝 0))
    (q : ℕ) {θ₀ θ₁ θ₂ : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h0 : PairCarry θ₀ (pseudoPair ℓ_conf M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ))
      (twoLoopSpacing ℓ_conf M₁) (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule SU2Group L β_cross δβ) (fun _ ↦ True))
    (h1 : PairCarry θ₁ (stressPair ℓ_conf M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ))
      (twoLoopSpacing ℓ_conf M₁) (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule SU2Group L β_cross δβ)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : DiffPairCarry θ₂ ζW ℓ_conf M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ))
    (hrem : RemainingConjunctsOfTheTowerStatementAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁
      β_cross δβ K
      (fourKindTunedTower L hℓ M₁ β_cross δβ z_diag z_tr ζs ζp ζT ζW polySub hβ_pos hzd_pos hW)
      (withCurvExponent canonicalReflWiredPUV q)) :
    FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ
      K := by
  intro C₀ hC₀ c_AF hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨γ_lf, M_mgf, r_UV, L_weib, c_weib, q_norm, r_base, E_ope, opeBasis,
    offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    h6, h7, h8, h9, h13, h39, h40, h43r, h44, h45, h46⟩ :=
    hrem hC₀ hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨B0, B1, c0, c1, hfl⟩ := su2_fourKindTower_floors_of_carries L F_sc F_faith hplaq
    hchi hℓ M₁ β_cross δβ z_diag z_tr ζs ζp ζT ζW K polySub hβ_pos hzd_pos hW q hθ₀ hθ₁ h0 h1
  obtain ⟨hp0, hp1, hf0, hf1⟩ := hfl
  obtain ⟨hpoly, hwired, hZtr, hone⟩ := tunedTower_withFourKindRows_classLaws_atBase L
    F_faith hℓ M₁ K (twoLoopBetaSchedule SU2Group L β_cross δβ) z_diag (fun _ ↦ 1) z_tr
    ζs ζp ζT ζW polySub hβ_pos hzd_pos (fun _ ↦ one_pos) hW hZ_tr hβ_poly hzd_poly
    ⟨1, 0, zero_le_one, fun _ ↦ by simp⟩ hsub_poly hrate q
  refine ⟨fourKindTunedTower L hℓ M₁ β_cross δβ z_diag z_tr ζs ζp ζT ζW polySub hβ_pos
      hzd_pos hW,
    z_tr₀, withCurvExponent canonicalReflWiredPUV q, fourKindGrowth ζs ζp ζT ζW, 4,
    γ_lf, M_mgf, r_UV, L_weib, c_weib,
    B0.R, B0.t₀, c0 * ((∫ v : Spacetime4, B0.f v).re) ^ 2, B0.f,
    B1.R, B1.t₀, c1 * ((∫ v : Spacetime4, B1.f v).re) ^ 2, B1.f,
    q_norm, r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_ne, hZtr, hpoly, hone, hrate, hwired, h6, h7, h8, h9, h13, h39, h40,
    ?_, ?_, ?_, h44, h45, h46⟩
  · exact ⟨B0.hR, B0.ht₀, hp0, B0.hf_bdd, B0.hf_pos, hf0⟩
  · exact ⟨B1.hR, B1.ht₀, hp1, B1.hf_bdd, B1.hf_pos, hf1⟩
  · intro μ hμ S_mix hLat sys hTimeRefl
    exact ⟨su2_fourKindTower_weyl_excited_of_carry L F_sc F_faith hplaq hchi hℓ M₁ β_cross δβ
      K ν hν
      (tunedHypercubicReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
        (twoLoopBetaSchedule SU2Group L β_cross δβ) z_diag (fun _ ↦ 1) z_tr polySub
        (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 hβ_pos hzd_pos (fun _ ↦ one_pos))
      ζs ζp ζT ζW hW hθ₂ h2 S μ hμ S_mix hLat sys hTimeRefl,
      h43r μ hμ S_mix hLat sys hTimeRefl⟩

end

end Aperanton.TowerStatementOfSU2FromThreeCarries4D
