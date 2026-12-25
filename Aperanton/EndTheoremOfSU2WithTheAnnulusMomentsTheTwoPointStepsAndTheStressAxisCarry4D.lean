/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfItsThreeCellNumbersOnTheAxis4D

/-!
# The end theorem of SU(2) with the annulus moments, the two-point steps and the carries of the
stress excess on the axis

Namespace `Aperanton.EndTheoremOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndTheStressAxisCarry4D`.

## What it binds

The bundle of the second premise with two free members and its monotonicity
(`CoverAnnulusOrdersWithLayer2AHyp`, `coverAnnulusOrdersWith_mono`), the bundle with the excess
at the large rungs, the second premise from it and the end theorem on it
(`CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp`,
`su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_excess_twoLoop`,
`su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess`), and the one-loop
relation along a faithful schedule of two loops (`su2_one_loop_relation_twoLoop`), all of root
2489; the excess at the large rungs of SU(2) from the carries on the axis
(`StressExcessAxisCarry`, `su2_stressExcessAtLargeRungs_of_axisCarry`, root 2551).

## What it holds

1. THE BUNDLE WITH THE CARRIES (`CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp`). The
   moment bounds of the centred annulus mean and the midpoint clause of the second premise,
   letter for letter, with the steps of the two-point function beyond the reach of its law
   (`TwoPointStepsBeyondReach`) and `StressExcessAxisCarry` in the places of the two-point
   clause and of the four-point conjunct.
2. THE BUNDLE WITH THE EXCESS FROM IT (`su2_stressExcessBundle_of_axisCarryBundle_twoLoop`).
   For SU(2) with the fundamental plaquette function and `c_R = 4`, along a faithful schedule
   of two loops: the bundle with the carries gives the bundle with the excess at the large
   rungs.
3. THE SECOND PREMISE AND THE END THEOREM
   (`su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_axis_carry_twoLoop`,
   `su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_axis_carry`). The bundle with
   the carries gives the second premise with moment bounds; and from one cold schedule of the
   defining carrier of SU(2), the bundle with the carries and the tower statement, on the tori
   of any `K` with `m ≤ K m`, the three structures of the finish line are inhabited.

## The constants at the values their hypotheses force

The one-loop relation along the schedule holds with `c = 11 / (24 π²) · 4`, which is positive;
no other constant is chosen here. The four-point member of the bundle is a statement on the
carry within one half of two pairs and one triple of cell numbers; the moment bounds, the
midpoint clause, the steps of the two-point function, the cold schedule and the tower
statement are the other hypotheses of the end theorem, as in root 2489.

## The controls

With `StressExcessAtLargeRungs` in the place of `StressExcessAxisCarry` the statements are
those of root 2489. The forged claim offers the bundle with the excess along the schedule
whose crossing coupling is raised by one.

## The tower statement

Statements 1 and 2 name no tower statement. Statement 3 takes it as it is typed in root 937
(`FreeBaseTowerClassLayer3BAtScheduleLimitHyp`), through the end theorem of root 2489. Root 2550
holds a wider statement, `FreeBaseTowerClassWithGrowthAtScheduleLimitHyp` (the class law with a
growth of the curvature rows), which the statement of root 937 gives (`withGrowth_of_typed`);
an end theorem at the wider statement reads the second premise of statement 2 unchanged.

## The field it works towards

The four-point conjunct of the second premise for SU(2): in the end theorem its place is taken
by `StressExcessAxisCarry`, a statement on numbers of two and three points.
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
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D
  (complete_of_cold_schedule_and_annulus_orders)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (su2_two_point_clause_of_carry one_loop_relation_twoLoop)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (su2_hUrs_of_carry)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (fourPointConjunct_of_stressThreePointLimits)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (su2_twoPointCarry_of_steps_beyond_reach_twoLoop)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (exists_fourPointClause_of_stress_excess)
open scoped Real

open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfItsThreeCellNumbersOnTheAxis4D
  (StressExcessAxisCarry su2_stressExcessAtLargeRungs_of_axisCarry)

namespace Aperanton.EndTheoremOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndTheStressAxisCarry4D

noncomputable section

/-! ## Section 1. The bundle with the carries, and the bundle with the excess from it -/

/-- The bundle with the moment bounds of the annulus mean, the midpoint clause, the steps of the
two-point function and the carries of the stress excess on the axis,
`StressExcessAxisCarry`. -/
def CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  CoverAnnulusOrdersWithLayer2AHyp F_sc ℓ_conf M₁ K β_sc
    (TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K β_sc)
    (StressExcessAxisCarry F_sc ℓ_conf M₁ K β_sc)

/-- THE BUNDLE WITH THE EXCESS FROM THE BUNDLE WITH THE CARRIES, SU(2), along a faithful
schedule of two loops. -/
theorem su2_stressExcessBundle_of_axisCarryBundle_twoLoop
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) (hcR : F_sc.c_R = 4)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) := by
  have hAF := su2_one_loop_relation_twoLoop F_sc hcR hℓ (M₁ := M₁) hβc hδ_lo hδ_zero
  have hc : (0 : ℝ) < 11 / (24 * π ^ 2) * 4 := by positivity
  unfold CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp at h
  unfold CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp
  exact coverAnnulusOrdersWith_mono h id
    (su2_stressExcessAtLargeRungs_of_axisCarry F_sc hplaq hℓ K hc hAF)

/-! ## Section 2. The second premise and the end theorem -/

/-- THE SECOND PREMISE WITH MOMENT BOUNDS FROM THE STEPS AND THE CARRIES OF THE STRESS EXCESS,
SU(2), along a faithful schedule of two loops. -/
theorem su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_axis_carry_twoLoop
    (L_sc : IsCompactConnectedSimpleLieGroup SU2Group) (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (hplaq : F_sc.wilsonPlaq = charPlaq SU2Group su2FundRep) (hcR : F_sc.c_R = 4)
    (hdim : simpleLieDim L_sc = 3) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (h : CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ)) :
    CoverAnnulusOrdersLayer2AHyp L_sc F_sc ℓ_conf M₁ K
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) :=
  su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_excess_twoLoop L_sc F_sc hplaq hcR hdim
    hℓ K hβc hδ_lo hδ_zero
    (su2_stressExcessBundle_of_axisCarryBundle_twoLoop F_sc hplaq hcR hℓ K hβc hδ_lo hδ_zero h)

/-- THE END THEOREM AT SU(2) ON THE MOMENT BOUNDS, THE STEPS OF THE TWO-POINT FUNCTION AND
THE CARRIES OF THE STRESS EXCESS ON THE AXIS.
From one cold schedule of the defining carrier of SU(2), the bundle with the moment bounds of
the annulus mean, the midpoint clause, the steps of the two-point function beyond the reach
of its law and the carries `StressExcessAxisCarry`,
and the tower statement, on the tori of any `K` with `m ≤ K m`: the three structures of the
finish line are inhabited. -/
theorem su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_axis_carry {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) b e))
    (hfb : FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful)
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group
      (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful)) := by
  have hcs' := hcs
  obtain ⟨hb, hlo, h0, _⟩ := hcs'
  exact su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess hℓ hcs K hK
    (su2_stressExcessBundle_of_axisCarryBundle_twoLoop
      (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
        su2_carrier_faithful)
      (su2_carrier_wilsonPlaq su2_carrier_faithful) (su2_carrier_cR su2_carrier_faithful)
      hℓ K hb hlo h0 h2A) hfb

end

end Aperanton.EndTheoremOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndTheStressAxisCarry4D
