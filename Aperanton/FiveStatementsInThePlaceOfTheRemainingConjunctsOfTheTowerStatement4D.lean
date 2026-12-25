/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TowerStatementAtABaseExponentForSU2FromThreeCarriesAndItsOtherConjuncts4D
import Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D

/-!
# Five statements in the place of the remaining conjuncts of the tower statement

Namespace `Aperanton.FiveStatementsOfTheTowerStatement4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The remaining conjuncts of the tower statement for a given tower and given exponents
(`RemainingConjunctsOfTheTowerStatementAtScheduleLimitHyp` of root 2567) and the joint moment
clause from the joint excess variance of root 2314.

## What it proves

Five statements about a tower `b` and exponents `p_uv` along a two-loop schedule, each cut
word for word from the remaining conjuncts:

* `AnnulusBoundOfTheTowerAtScheduleHyp`: the constants `γ_lf`, `M_mgf`, `r_UV`, `L_weib`,
  `c_weib` and the bound of the annulus conditionals at `n` sites. It reads no limit.
* `RotationConjunctOfTheTowerAtScheduleHyp`: the rotation conjunct. It reads no limit.
* `WardConjunctOfTheTowerAtScheduleHyp`: the Ward conjunct. It reads no limit, no scale
  carrier and no exponents.
* `EveryLimitConjunctsOfTheTowerAtScheduleLimitHyp`: under the premises of the tower
  statement, the order `q_norm` and members 2 to 6 of conjunct 43. It reads no scale carrier
  and no exponents.
* `ExpansionConjunctsOfTheTowerAtScheduleLimitHyp`: under the premises of the tower
  statement, the data of the expansion and conjuncts 44 to 46.

and

* `remainingConjuncts_of_five_statements`: the five give the remaining conjuncts.
* `annulusBound_of_jointExcessVariance`: `JointExcessVarianceHyp` of root 2314 for the raw
  fields of the tower, with `0 < c_weib α`, `0 < r_UV`, `0 < γ_lf`, `0 ≤ C_v`, `0 ≤ D` and
  `K → ∞`, gives the first of the five, with `L_weib = 1` and
  `M_mgf = max (2 exp (C_v / 2)) D`.

## Why

The remaining conjuncts are one statement with one list of constants. Three of its members
read no limit of the lattice functions, and two read no scale carrier and no exponents; as
one statement they stood under premises they do not read. Named apart, each can be taken by
the statement that proves it.

## The controls

The cuts are made by `proofplan_1219/hb/rg/gen_r.cjs` at lines checked by their first and last
words; nothing inside a member is reworded. Each constant of the list is read by one member
only (checked on the text: `γ_lf`, `M_mgf`, `r_UV`, `L_weib`, `c_weib` by the annulus bound,
`q_norm` by the block of every limit, the data of the expansion by conjuncts 44 to 46), which
is what lets the list be split.

## The field it works towards

The tower statement with growth at a base exponent (root 2561; the argument `hfb` of the end
theorems, retyped): the remaining conjuncts of root 2567 as five statements, the first from
the joint excess variance. The five statements and the joint excess variance are held by no
statement of the library for the tower with four kinds.
-/

set_option autoImplicit false

namespace Aperanton.FiveStatementsOfTheTowerStatement4D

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

noncomputable section

/-! ## Section 1: the five statements -/

/-- **THE BOUND OF THE ANNULUS CONDITIONALS OF A TOWER.** For a tower `b` and exponents `p_uv`
along a two-loop schedule: there are `γ_lf > 0`, `M_mgf ≥ 1`, `r_UV > 0`, powers `L_weib` and
factors `c_weib ≥ 0` such that for every `n ≥ 1`, every channels and every `δ ≤ r_UV`, at all
large rungs and every `n` sites at least `δ / 3` apart there are a measurable event and
functions `Y i ≥ 0` on it with the annulus conditional of the raw field of the channel `i` at
most `c_weib · R⁻ᵖ · (Y i) ^ L_weib` in size, the mean of `exp (Σ Y i)` on the event at most
`M_mgf ^ n` and the weight of the complement at most `C exp (-γ_lf R)`: the first member of
the remaining conjuncts of root 2567 with its constants, word for word. -/
def AnnulusBoundOfTheTowerAtScheduleHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) : Prop :=
    ∃ (γ_lf M_mgf r_UV : ℝ)
      (L_weib : FullChannelIdx4D → ℕ) (c_weib : FullChannelIdx4D → ℝ),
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
                  Real.exp (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))))

/-- **THE ROTATION CONJUNCT OF A TOWER.** For a tower `b` and exponents `p_uv` along a two-loop
schedule: the mixed Schwinger functions of the centred, scaled raw fields of the basis
channels of the sectors at a test function turned by a rotation, less the sum over the basis
with the matrix of the sector, tend to zero: the second member of the remaining conjuncts of
root 2567, word for word. -/
def RotationConjunctOfTheTowerAtScheduleHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) : Prop :=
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
          atTop (𝓝 0))

/-- **THE WARD CONJUNCT OF A TOWER.** For a tower `b` along a two-loop schedule: the mixed
Schwinger functions of the channel observables of the centred tower with the symmetric
lattice divergence of the renormalised stress field in one slot tend to zero at every
off-diagonal test function: the third member of the remaining conjuncts of root 2567, word
for word. -/
def WardConjunctOfTheTowerAtScheduleHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) : Prop :=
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
          atTop (𝓝 0))

/-- **THE CONJUNCTS OF EVERY LIMIT OF A TOWER.** For a tower `b` along a two-loop schedule,
under the premises of the tower statement: there is an order `q_norm` such that for every
subsequence, every limit of the mixed correlators along it, every tensor system and the law
of the time reflection, members 2 to 6 of conjunct 43 hold: the fourth member of the
remaining conjuncts of root 2567 with its constant, word for word; the two premises it does
not read, the invariance under O(4) and the reality of the limit, carry an underscore in
their names. -/
def EveryLimitConjunctsOfTheTowerAtScheduleLimitHyp
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) : Prop :=
  ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {c_AF : ℝ}, 0 < c_AF →
    ∀ (ν : ℕ → ℕ), StrictMono ν →
    ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S)
      (_ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
        (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
      (_hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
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
    ∃ (q_norm : ℕ),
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
                      (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ)))

/-- **THE CONJUNCTS OF THE EXPANSION OF A TOWER.** For a tower `b` and exponents `p_uv` along
a two-loop schedule, under the premises of the tower statement: there are a radius
`r_base > 0` and the data of the expansion with the bound of the coefficients and the bound
of the remainder: conjuncts 44 to 46 of the remaining conjuncts of root 2567 with their
constants, word for word. -/
def ExpansionConjunctsOfTheTowerAtScheduleLimitHyp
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
    ∃ (r_base : ℝ) (E_ope : OPERemainderExponent4D)
      (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
        Fin K_ord → FullChannelIdx4D)
      (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
      (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
        Fin K_ord → Spacetime4 → ℂ)
      (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
      (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
      (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
        (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ),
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

/-! ## Section 2: the five statements give the remaining conjuncts -/

/-- **THE REMAINING CONJUNCTS FROM THE FIVE STATEMENTS.** For every tower `b` and all exponents
`p_uv` along a two-loop schedule: the bound of the annulus conditionals, the rotation
conjunct, the Ward conjunct, the conjuncts of every limit and the conjuncts of the expansion
give `RemainingConjunctsOfTheTowerStatementAtScheduleLimitHyp` of root 2567. -/
theorem remainingConjuncts_of_five_statements
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (hb : AnnulusBoundOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv)
    (hc : RotationConjunctOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b
      p_uv)
    (hd : WardConjunctOfTheTowerAtScheduleHyp L F_faith ℓ_conf M₁ β_cross δβ K b)
    (hf : EveryLimitConjunctsOfTheTowerAtScheduleLimitHyp L F_faith ℓ_conf M₁ β_cross δβ K b)
    (hg : ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K
      b p_uv) :
    RemainingConjunctsOfTheTowerStatementAtScheduleLimitHyp L F_sc F_faith ℓ_conf M₁ β_cross
      δβ K b p_uv := by
  intro C₀ hC₀ c_AF hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨γ_lf, M_mgf, r_UV, L_weib, c_weib, h6, h7, h8, h9, h13⟩ := hb
  obtain ⟨q_norm, h43r⟩ :=
    hf hC₀ hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨r_base, E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    h44, h45, h46⟩ := hg hC₀ hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap h1pt hUrs hAF
  exact ⟨γ_lf, M_mgf, r_UV, L_weib, c_weib, q_norm, r_base, E_ope, opeBasis,
    offScalarIdentityC, wilsonC, logPower, ampBound, C_ope, h6, h7, h8, h9, h13, hc, hd, h43r,
    h44, h45, h46⟩

/-! ## Section 3: the bound of the annulus conditionals from the joint excess variance -/

/-- **THE BOUND OF THE ANNULUS CONDITIONALS FROM THE JOINT EXCESS VARIANCE.** For every tower
`b` and all exponents `p_uv` along a two-loop schedule on tori with `K → ∞`: the hypothesis
`JointExcessVarianceHyp` of root 2314 for the raw fields of the tower, with positive factors
`c_weib`, `r_UV > 0`, `γ_lf > 0`, `C_v ≥ 0` and `D ≥ 0`, gives the bound of the annulus
conditionals of the tower, with the powers `L_weib = 1` and the constant
`M_mgf = max (2 exp (C_v / 2)) D`. -/
theorem annulusBound_of_jointExcessVariance
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ)
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    (b : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {c_weib : FullChannelIdx4D → ℝ} (hc : ∀ α, 0 < c_weib α)
    {r_UV γ_lf C_v D : ℝ} (hr : 0 < r_UV) (hγ : 0 < γ_lf) (hCv : 0 ≤ C_v) (hD : 0 ≤ D)
    (hjoint : JointExcessVarianceHyp F_sc.wilsonPlaq ℓ_conf M₁ K
      (twoLoopBetaSchedule G L β_cross δβ) p_uv c_weib
      (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv) r_UV γ_lf C_v D) :
    AnnulusBoundOfTheTowerAtScheduleHyp L F_sc F_faith ℓ_conf M₁ β_cross δβ K b p_uv :=
  ⟨γ_lf, max (2 * Real.exp (C_v / 2)) D, r_UV, fun _ ↦ 1, c_weib, hγ,
    one_le_jointConstant hCv D, hr, fun α ↦ (hc α).le,
    idc_jointMomentClause_of_jointExcessVariance F_sc L F_faith hℓ hD β_cross δβ
      (twoLoopBetaSchedule G L β_cross δβ) hK
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv hc hjoint⟩

end

end Aperanton.FiveStatementsOfTheTowerStatement4D
