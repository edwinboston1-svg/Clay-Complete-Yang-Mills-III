/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EndTheoremOfSU2WithThreeTowerCarriesAndTheRemainingConjunctsOfTheNamedTower4D
import Aperanton.CarriesOfTheThreeTowerPairsOfSU2FromTheirStepsOverSingleRungs4D
import Aperanton.FiveStatementsInThePlaceOfTheRemainingConjunctsOfTheTowerStatement4D
import Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D

/-!
# The end theorem of SU(2) with steps over single rungs and the five statements of the tower

Namespace `Aperanton.EndTheoremOfSU2WithStepsAndFiveStatements4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The end theorem of SU(2) with three tower carries (root 2569), the bundle of the second
premise with steps over single rungs (root 2565), the three tower carries from their steps
(root 2570), and the five statements in the place of the remaining conjuncts with the bound
of the annulus conditionals from the joint excess variance (root 2571).

## What it proves

* `su2ColdFourKindTower`: the tower with four kinds along a cold schedule of the defining
  carrier of SU(2).
* `su2_complete_of_cold_schedule_steps_and_five_statements`: IF a cold schedule of the
  defining carrier of SU(2); the bundle with the moment bounds of the annulus mean, the
  midpoint clause, the steps of the two-point function and the steps of the smeared numbers of
  the four-point member; the steps of the three tower pairs; the bounds of the parameters of
  the tower; the joint excess variance of the raw fields of the tower; and the rotation
  conjunct, the Ward conjunct, the conjuncts of every limit and the conjuncts of the expansion
  of the tower, THEN `GroundedYangMills4D`, `ClayCompleteYangMills4D` and
  `ClayCompleteFaithfulYangMills4D` of SU(2) are inhabited.

## Why

In this end theorem every hypothesis that compares rungs is a statement on two consecutive
rungs, and the fifth hypothesis of the earlier end theorems, an existential over towers, is
replaced by statements about one tower that is written down, each with its own constants.

## The controls

The end theorem is root 2569 after four implications: the bundle with steps gives the bundle
with carries (root 2565), the steps of the three pairs give their carries (root 2570), the
joint excess variance gives the bound of the annulus conditionals and the five statements
give the remaining conjuncts (root 2571). With the carries and the remaining conjuncts
given in the place of the steps and the five statements it is root 2569.

## The field it works towards

The end theorem of SU(2) with every hypothesis on the rungs as a step and the tower statement
as statements about one tower. All the listed hypotheses are hypotheses; none is held by a
statement of the library.
-/

set_option autoImplicit false

namespace Aperanton.EndTheoremOfSU2WithStepsAndFiveStatements4D

section
set_option autoImplicit false
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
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
open Aperanton.EndTheoremOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndTheStressAxisCarry4D
  (CoverAnnulusOrdersStepsAndStressAxisCarryLayer2AHyp)
open Aperanton.TowerStatementWithGrowingCurvature4D
  (FreeBaseTowerClassWithGrowthAtScheduleLimitHyp)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowth4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_excess_grow)
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowthAtABaseExponent4D
  (su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_smeared_axis_carry_base)
open Aperanton.TowerStatementOfSU2FromThreeCarries4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D
  (fourKindGrowth twoLoopBetaSchedule_le_level_linear twoLoopSpacing_eq_div_two_pow)
open Aperanton.FourKindTowerAtABaseExponent4D (withCurvExponent)
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (PairCarry pseudoPair stressPair)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (DiffPairCarry)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (canonicalReflWiredPUV)
open Aperanton.ClayCompleteJaffeWittenTarget4D (DisplacedPlaqMonomial4D oneLoopBetaSlope4D)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D (faithfulOneLoopSlope)
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
  (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule)
open Aperanton.UVOctaveScales4D (killingCouplingRatio)
open Aperanton.SimpleLieKillingCasimir4D (killingRatio killingRatio_pos)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
open Aperanton.TowerPairRungStepsOfSU2 (PairRungSteps su2_threeTowerCarries_of_rungSteps)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (diffPair)
open Aperanton.FiveStatementsOfTheTowerStatement4D
open Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
  (CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp
    smearedAxisCarryBundle_of_smearedAxisStepsBundle)
open Aperanton.SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D
  (JointExcessVarianceHyp)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D (idcRawField)
open Aperanton.FreeBaseTowerClassLayer3BReduction4D (freeBaseRenorm4D)

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful

/-! ## Section 1: the tower along a cold schedule -/

/-- **The tower with four kinds along a cold schedule of the defining carrier of SU(2)**: the
tower `fourKindTunedTower` of root 2567 on the spacing and the couplings of the schedule, the
positivity of the couplings taken from the cold schedule. -/
noncomputable abbrev su2ColdFourKindTower {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (z_diag z_tr ζs ζp ζT ζW : ℕ → ℝ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hW : ∀ m : ℕ, 0 < ζW m) : CurvatureRenormTower4D :=
  fourKindTunedTower L₂ hℓ M b e z_diag z_tr ζs ζp ζT ζW polySub
    (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hzd_pos hW

/-! ## Section 2: the end theorem -/

/-- **THE END THEOREM OF SU(2) WITH STEPS OVER SINGLE RUNGS AND THE FIVE STATEMENTS OF THE
TOWER.** IF a cold schedule of the defining carrier of SU(2); the bundle with the moment
bounds of the annulus mean, the midpoint clause, the steps of the two-point function and the
steps of the smeared numbers of the four-point member, along its schedule of two loops on the
tori of a `K` with `m ≤ K m`; the steps `PairRungSteps` of the pseudoscalar pair, of the stress
pair and of the pair of the difference field with the factor of the fourth kind; the bounds
of the parameters of the tower with four kinds; the joint excess variance of root 2314 for
the raw fields of that tower at the exponents `canonicalReflWiredPUV` with the curvature tags
set to `q`; and the rotation conjunct, the Ward conjunct, the conjuncts of every limit and the
conjuncts of the expansion of that tower, THEN `GroundedYangMills4D`,
`ClayCompleteYangMills4D` and `ClayCompleteFaithfulYangMills4D` of SU(2) are inhabited. -/
theorem su2_complete_of_cold_schedule_steps_and_five_statements
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e))
    (z_diag z_tr ζs ζp ζT ζW : ℕ → ℝ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m) (hW : ∀ m : ℕ, 0 < ζW m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hzd_poly : ∃ (C_d : ℝ) (q_d : ℕ), 0 ≤ C_d ∧ ∀ m : ℕ,
      |z_diag m| ≤ C_d * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_d)
    (hsub_poly : ∀ w : DisplacedPlaqMonomial4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((polySub w m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s)
    (hrate : ∀ k : ℕ, Tendsto
      (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * twoLoopSpacing ℓ_conf M m)
      atTop (𝓝 0))
    (q : ℕ)
    (h0 : PairRungSteps (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e) (fun _ ↦ True))
    (h1 : PairRungSteps (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : PairRungSteps (diffPair ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    {c_weib : FullChannelIdx4D → ℝ} (hcw : ∀ α, 0 < c_weib α)
    {r_UV γ_lf C_v D : ℝ} (hr : 0 < r_UV) (hγ : 0 < γ_lf) (hCv : 0 ≤ C_v) (hD : 0 ≤ D)
    (hjoint : JointExcessVarianceHyp (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
      (twoLoopBetaSchedule SU2Group L₂ b e) (withCurvExponent canonicalReflWiredPUV q) c_weib
      (idcRawField L₂ F₂ ℓ_conf M b e K
        (freeBaseRenorm4D L₂ F₂ M b e K
          (su2ColdFourKindTower hℓ hcs z_diag z_tr ζs ζp ζT ζW polySub hzd_pos hW))
        (withCurvExponent canonicalReflWiredPUV q)) r_UV γ_lf C_v D)
    (hrot : RotationConjunctOfTheTowerAtScheduleHyp L₂ F₂ F₂ ℓ_conf M b e K
      (su2ColdFourKindTower hℓ hcs z_diag z_tr ζs ζp ζT ζW polySub hzd_pos hW)
      (withCurvExponent canonicalReflWiredPUV q))
    (hward : WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K
      (su2ColdFourKindTower hℓ hcs z_diag z_tr ζs ζp ζT ζW polySub hzd_pos hW))
    (hlim : EveryLimitConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ ℓ_conf M b e K
      (su2ColdFourKindTower hℓ hcs z_diag z_tr ζs ζp ζT ζW polySub hzd_pos hW))
    (hexp : ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K
      (su2ColdFourKindTower hℓ hcs z_diag z_tr ζs ζp ζT ζW polySub hzd_pos hW)
      (withCurvExponent canonicalReflWiredPUV q)) :
    Nonempty (GroundedYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂) := by
  have hKtop : Tendsto K atTop atTop := tendsto_atTop_mono hK tendsto_id
  obtain ⟨c0, c1, c2⟩ := su2_threeTowerCarries_of_rungSteps L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M K
    (twoLoopBetaSchedule SU2Group L₂ b e) ζW h0 h1 h2
  exact su2_complete_of_cold_schedule_and_three_tower_carries hℓ hz_ne hcs K hK
    (smearedAxisCarryBundle_of_smearedAxisStepsBundle F₂ hℓ M K
      (faithfulTwoLoopBetaSchedule F₂ b e) h2A)
    z_diag z_tr ζs ζp ζT ζW polySub hzd_pos hW hZ_tr hzd_poly hsub_poly hrate q
    (by norm_num) (by norm_num) (by norm_num) c0 c1 c2
    (remainingConjuncts_of_five_statements L₂ F₂ F₂ ℓ_conf M b e K _ _
      (annulusBound_of_jointExcessVariance L₂ F₂ F₂ hℓ M b e hKtop _ _ hcw hr hγ hCv hD
        hjoint)
      hrot hward hlim hexp)

end

end Aperanton.EndTheoremOfSU2WithStepsAndFiveStatements4D
