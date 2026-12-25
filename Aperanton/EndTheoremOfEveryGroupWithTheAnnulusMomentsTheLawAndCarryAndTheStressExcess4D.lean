/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
import Aperanton.EndTheoremsOfEveryGroupWithTheLawOfThePairAndTheCarryForTheTwoPointClause4D

/-!
# The end theorem of every group with the annulus moments, the law and carry, and the stress
excess

Namespace
`Aperanton.EndTheoremOfEveryGroupWithTheAnnulusMomentsTheLawAndCarryAndTheStressExcess4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The bundle `CoverAnnulusOrdersWithLayer2AHyp` (the moment bounds of the annulus mean and the
midpoint clause with two further members), `StressExcessAtLargeRungs` and
`fourPointConjunct_of_stressExcessAtLargeRungs` of root 2489; the law and the carry
`TwoPointLawAndCarry` of root 2408; the bundle `CoverAnnulusOrdersLawAndCarryLayer2AHyp` and
the end statement `complete_of_cold_schedule_annulus_orders_law_and_carry` of root 2418; the
six limits `StressThreePointLimits` with `fourPointConjunct_of_stressThreePointLimits` of root
2452; the cold schedule and the tower statement.

## What it holds

1. `coverAnnulusOrdersLawAndCarryLayer2AHyp_of_floor`: for every compact group with a datum
   and a faithful carrier, the bundle `CoverAnnulusOrdersWithLayer2AHyp` at the law and the
   carry (with the constant of the group) and at the four-point lower bound at one separated
   test quadruple is the bundle of root 2418.
2. `CoverAnnulusOrdersLawCarryAndStressExcessLayer2AHyp`,
   `CoverAnnulusOrdersLawCarryAndStressLimitsLayer2AHyp`: THE SECOND PREMISE OF EVERY GROUP IN
   THE FORMS THAT ARE PURSUED: the moment bounds of the annulus mean, the midpoint clause, the
   law and the carry of the two-point function at the constant of the group, and the excess of
   the third cumulant with the stress field at the large rungs (or the six limits).
   `coverAnnulusOrdersLawAndCarryLayer2AHyp_of_stress_excess`,
   `coverAnnulusOrdersLawAndCarryLayer2AHyp_of_stress_limits`: each gives the bundle of root
   2418, with no hypothesis on the couplings.
3. `complete_of_cold_schedule_annulus_orders_law_carry_and_stress_excess`,
   `complete_of_cold_schedule_annulus_orders_law_carry_and_stress_limits`: THE END STATEMENT
   FOR EVERY SIMPLY CONNECTED GROUP. For a simply connected compact simple group with a
   faithful carrier: from one cold schedule, one of the two bundles, and the tower statement,
   on the tori of any `K` with `m ≤ K m`, the three structures of the finish line are
   inhabited.

## The row

Root 2489 holds the end statements of SU(2) with the moment bounds, the steps of the two-point
function and each four-point form; the steps and the four-point carry of that root are typed
for SU(2). Root 2418 holds the end statement of every group with the moment bounds and the law
and the carry, and keeps the four-point conjunct as a floor. Here the excess at the large rungs
(a statement for every carrier) stands in the place of that floor, so the end statement of
every simply connected group reads its second premise in the forms in which it is pursued.

## The constant at the values its hypotheses force

No new constant. The constant of the law is the one of root 2418,
`cAFCube d c_R N_g · (c_R² c_1²) = N_g / (12 π⁴ d²)`: `1 / (16 π⁴)` for SU(2) and
`2 / (27 π⁴)` for SU(3) in the fundamental representation.

## The controls

For SU(2) the law of the pair is proved (root 2354) and the carry follows from the steps of
the two-point function (root 2460), so the bundle of root 2489 with the excess gives the bundle
here. With the four-point lower bound itself in the place of the excess, statement 1 is the
bundle of root 2418 read through `CoverAnnulusOrdersWithLayer2AHyp`.

## The field it works towards

The premise `h2A` of the end statement for every simply connected compact simple group: the
moment bounds of the annulus mean; the midpoint clause; the law of the pair at the scale of the
lattice with its carry; the excess at the large rungs. The members of the bundles are
hypotheses.
-/

set_option autoImplicit false

open Filter Topology Function MeasureTheory ProbabilityTheory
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
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (TwoPointCarry)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (CoverTwoAndFourPointCarryLayer2AHyp FourPointCarry
    su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop)
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
  (FreeBaseTowerClassLayer3BAtScheduleLimitHyp)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D
  (complete_of_cold_schedule_and_spanning_cut_set)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq su2_carrier_cR simpleLieDim_su2)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (CoverTwoPointCarryLayer2AHyp su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop)
open Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D
  (momentClause_of_split)
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
  (rungPairing)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStressPairing rungStressThird exists_fourPointClause_of_stress_limits)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (StressThreePointLimits CoverSplitVarianceCarryAndStressLimitsLayer2AHyp)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)
open Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D
  (CoverSplitVarianceStepsAndStressLimitsLayer2AHyp
    su2_complete_of_cold_schedule_split_steps_and_stress_limits)
open Aperanton.LimitsOfTheReflectedPairingsOfTheSmearedCubeFieldsOfSU2FromItsTwoPointSteps4D
  (StressTwoLimitsAtSmallSupports
    su2_stressThreePointLimits_of_steps_and_small_supports_twoLoop)
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
  (CoverAnnulusOrdersWithLayer2AHyp coverAnnulusOrdersWith_mono StressExcessAtLargeRungs
    fourPointConjunct_of_stressExcessAtLargeRungs)
open Aperanton.EndTheoremsOfEveryGroupWithTheLawOfThePairAndTheCarryForTheTwoPointClause4D
  (CoverAnnulusOrdersLawAndCarryLayer2AHyp complete_of_cold_schedule_annulus_orders_law_and_carry)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (fourPointConjunct_of_stressThreePointLimits)
open Aperanton.ShortDistanceLawOfATwoPointFunctionFromItsLatticeScaleLawAndItsCarry4D
  (TwoPointLawAndCarry)

namespace Aperanton.EndTheoremOfEveryGroupWithTheAnnulusMomentsTheLawAndCarryAndTheStressExcess4D

noncomputable section

/-! ## Section 1. The bundles of every group -/

/-- THE BUNDLE OF ROOT 2418 FROM THE BUNDLE WITH TWO MEMBERS. For every group: the moment bounds
and the midpoint clause with the law and the carry at the constant of the group and the
four-point lower bound at one separated test quadruple are the bundle
`CoverAnnulusOrdersLawAndCarryLayer2AHyp`. -/
theorem coverAnnulusOrdersLawAndCarryLayer2AHyp_of_floor
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (h : CoverAnnulusOrdersWithLayer2AHyp F_sc ℓ_conf M₁ K β_sc
      (TwoPointLawAndCarry F_sc ℓ_conf M₁ K β_sc
        (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) *
          (F_sc.c_R ^ 2 * faithfulOneLoopSlope F_sc ^ 2)))
      (∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ), 0 < δ4 ∧
        ∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
              β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖)) :
    CoverAnnulusOrdersLawAndCarryLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨C_ann, δ_uv, hC, huv, huv1, hann, hmid, hlc, T₀, δ4, hδ4, hUrs⟩ := h
  exact ⟨C_ann, δ_uv, T₀, δ4, hC, huv, huv1, hδ4, hann, hmid, hlc, hUrs⟩

/-- THE SECOND PREMISE OF EVERY GROUP WITH THE MOMENT BOUNDS, THE LAW AND THE CARRY AND THE
EXCESS AT THE LARGE RUNGS: the moment bounds of the annulus mean, the midpoint clause, the law
and the carry of the two-point function at the constant of the group, and
`StressExcessAtLargeRungs`. -/
def CoverAnnulusOrdersLawCarryAndStressExcessLayer2AHyp
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  CoverAnnulusOrdersWithLayer2AHyp F_sc ℓ_conf M₁ K β_sc
    (TwoPointLawAndCarry F_sc ℓ_conf M₁ K β_sc
      (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) *
        (F_sc.c_R ^ 2 * faithfulOneLoopSlope F_sc ^ 2)))
    (StressExcessAtLargeRungs F_sc ℓ_conf M₁ K β_sc)

/-- The same bundle with the six limits `StressThreePointLimits` in the place of the excess. -/
def CoverAnnulusOrdersLawCarryAndStressLimitsLayer2AHyp
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  CoverAnnulusOrdersWithLayer2AHyp F_sc ℓ_conf M₁ K β_sc
    (TwoPointLawAndCarry F_sc ℓ_conf M₁ K β_sc
      (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc) *
        (F_sc.c_R ^ 2 * faithfulOneLoopSlope F_sc ^ 2)))
    (StressThreePointLimits F_sc ℓ_conf M₁ K β_sc)

/-- THE BUNDLE OF ROOT 2418 FROM THE EXCESS AT THE LARGE RUNGS, FOR EVERY GROUP. -/
theorem coverAnnulusOrdersLawAndCarryLayer2AHyp_of_stress_excess
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (h : CoverAnnulusOrdersLawCarryAndStressExcessLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc) :
    CoverAnnulusOrdersLawAndCarryLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc :=
  coverAnnulusOrdersLawAndCarryLayer2AHyp_of_floor L_sc F_sc
    (coverAnnulusOrdersWith_mono h id
      (fourPointConjunct_of_stressExcessAtLargeRungs F_sc hℓ M₁ K β_sc))

/-- THE BUNDLE OF ROOT 2418 FROM THE SIX LIMITS, FOR EVERY GROUP. -/
theorem coverAnnulusOrdersLawAndCarryLayer2AHyp_of_stress_limits
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (h : CoverAnnulusOrdersLawCarryAndStressLimitsLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc) :
    CoverAnnulusOrdersLawAndCarryLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc :=
  coverAnnulusOrdersLawAndCarryLayer2AHyp_of_floor L_sc F_sc
    (coverAnnulusOrdersWith_mono h id
      (fourPointConjunct_of_stressThreePointLimits F_sc hℓ M₁ K β_sc))

/-! ## Section 2. The end statements for every simply connected group -/

/-- THE END STATEMENT FOR EVERY SIMPLY CONNECTED GROUP ON THE MOMENT BOUNDS, THE LAW AND THE
CARRY AND THE EXCESS AT THE LARGE RUNGS. From one cold schedule of the carrier, the bundle with
the moment bounds of the annulus mean, the midpoint clause, the law and the carry of the
two-point function and the excess of the third cumulant with the stress field, and the tower
statement, on the tori of any `K` with `m ≤ K m`: the three structures of the finish line are
inhabited. -/
theorem complete_of_cold_schedule_annulus_orders_law_carry_and_stress_excess
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersLawCarryAndStressExcessLayer2AHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e))
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)) :=
  complete_of_cold_schedule_annulus_orders_law_and_carry L hfaith hℓ hcs K hK
    (coverAnnulusOrdersLawAndCarryLayer2AHyp_of_stress_excess L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e) h2A)
    hfb

/-- THE SAME END STATEMENT WITH THE SIX LIMITS in the place of the excess. -/
theorem complete_of_cold_schedule_annulus_orders_law_carry_and_stress_limits
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersLawCarryAndStressLimitsLayer2AHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e))
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)) :=
  complete_of_cold_schedule_annulus_orders_law_and_carry L hfaith hℓ hcs K hK
    (coverAnnulusOrdersLawAndCarryLayer2AHyp_of_stress_limits L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e) h2A)
    hfb

end

end Aperanton.EndTheoremOfEveryGroupWithTheAnnulusMomentsTheLawAndCarryAndTheStressExcess4D
