/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EndTheoremsOfTheLibraryAtTheTowerStatementWithGrowthAtABaseExponent4D
import Aperanton.TowerStatementAtABaseExponentForSU2FromThreeCarriesAndItsOtherConjuncts4D

/-!
# The end theorem of SU(2) with three tower carries and the remaining conjuncts of the named tower

Namespace `Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The end theorem of SU(2) on the smeared numbers of the four-point member at the tower
statement with growth at a base exponent (the twin of root 2559 in root 2562), the tower
statement for SU(2) from three carries and the remaining conjuncts of the tower with four
kinds (root 2567), and the cold schedule of the defining carrier of SU(2).

## What it proves

* `su2_killingCouplingRatio_eq_one`, `su2_faithfulOneLoopSlope_eq`,
  `su2_faithfulTwoLoopBetaSchedule_eq`: for the defining carrier of SU(2) the ratio of the
  couplings to its group datum is `1`, its one-loop slope is the slope of the datum, and its
  schedule of two loops is the schedule of the datum.
* `su2_twoLoopBetaSchedule_pos`, `su2_twoLoopBetaSchedule_poly`: along a cold schedule of
  that carrier the couplings of the two-loop schedule of the group datum are positive and at
  most a constant times the inverse spacing.
* `su2_complete_of_cold_schedule_and_three_tower_carries`: IF a cold schedule of the defining
  carrier of SU(2); the bundle `CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp`
  along its schedule of two loops on the tori of a `K` with `m ≤ K m`; the three carries of
  the pseudoscalar pair, of the stress pair and of the pair of the difference field with the
  factor of the fourth kind, with positive factors; the bounds of the parameters of the tower
  with four kinds; and the remaining conjuncts of the tower statement for that tower, THEN
  `GroundedYangMills4D`, `ClayCompleteYangMills4D` and `ClayCompleteFaithfulYangMills4D` of
  SU(2) are inhabited.

## Why

In every end theorem of the library the fifth hypothesis is the tower statement, an
existential over towers. Here it does not appear: its place is taken by three carries and one
statement about the tower with four kinds, and the positivity and the polynomial bound of the
couplings come from the cold schedule.

## The controls

The end theorem is one call of the twin of root 2559 after the theorem of root 2567; with
the tower statement of root 2561 in the place of the three carries and the remaining
conjuncts it is that twin.

## The field it works towards

The end theorem of SU(2) with its fifth hypothesis in the terms of one named tower. The
cold schedule, the bundle of the second premise, the three carries and the remaining conjuncts
are hypotheses; none is held by a statement of the library.
-/

set_option autoImplicit false

namespace Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D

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

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful

/-! ## Section 1: the couplings of a cold schedule of SU(2) -/

/-- The ratio of the couplings of the defining carrier of SU(2) to its group datum is `1`. -/
theorem su2_killingCouplingRatio_eq_one : killingCouplingRatio F₂ L₂ = 1 := by
  have hk : 0 < killingRatio L₂ := killingRatio_pos L₂
  unfold killingCouplingRatio
  exact div_self hk.ne'

/-- The one-loop slope of the defining carrier of SU(2) is the one-loop slope of its group
datum. -/
theorem su2_faithfulOneLoopSlope_eq :
    faithfulOneLoopSlope F₂ = oneLoopBetaSlope4D SU2Group L₂ := by
  have h := (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule F₂ L₂ 1 1 0
    (fun _ ↦ 0) 0).2.1
  rw [su2_killingCouplingRatio_eq_one, one_mul] at h
  exact h

/-- The schedule of two loops of the defining carrier of SU(2) is the schedule of two loops of
its group datum. -/
theorem su2_faithfulTwoLoopBetaSchedule_eq (b : ℝ) (e : ℕ → ℝ) :
    faithfulTwoLoopBetaSchedule F₂ b e = twoLoopBetaSchedule SU2Group L₂ b e := by
  funext m
  have h := (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule F₂ L₂ 1 1 b e m).2.2.2
  rw [su2_killingCouplingRatio_eq_one] at h
  simpa only [one_mul] using h

/-- Along a cold schedule of the defining carrier of SU(2), the couplings of the two-loop
schedule of its group datum are positive. -/
theorem su2_twoLoopBetaSchedule_pos {M : ℕ} {b : ℝ} {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e)
    (m : ℕ) : 0 < twoLoopBetaSchedule SU2Group L₂ b e m := by
  obtain ⟨hb, hlo, -, -⟩ := hcs
  rw [su2_faithfulOneLoopSlope_eq] at hb hlo
  exact (twoLoopBetaSchedule_pos_and_tendsto_atTop (G := SU2Group) (L := L₂) hb hlo).2.1 m

/-- Along a cold schedule of the defining carrier of SU(2), the couplings of the two-loop
schedule of its group datum are at most a constant times the inverse spacing. -/
theorem su2_twoLoopBetaSchedule_poly {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M : ℕ} [NeZero M]
    {b : ℝ} {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) :
    ∃ (C_β : ℝ) (q_β : ℕ), 0 ≤ C_β ∧ ∀ m : ℕ,
      |twoLoopBetaSchedule SU2Group L₂ b e m| ≤ C_β * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_β := by
  have hpos := fun m : ℕ ↦ su2_twoLoopBetaSchedule_pos hcs m
  obtain ⟨hb, hlo, h0, -⟩ := hcs
  rw [su2_faithfulOneLoopSlope_eq] at hb hlo
  obtain ⟨B, hB⟩ := h0.bddAbove_range
  have hhi : ∀ m : ℕ, e m ≤ B := fun m ↦ mem_upperBounds.mp hB _ (Set.mem_range_self m)
  have hM : 0 < M := NeZero.pos M
  have ha0 : 0 < twoLoopSpacing ℓ_conf M 0 := (twoLoopSpacing_properties hℓ hM).1 0
  have hlin := fun m : ℕ ↦ twoLoopBetaSchedule_le_level_linear L₂ hb hlo hhi m
  have hC0 : 0 ≤ 2 * b + 2 * (oneLoopBetaSlope4D SU2Group L₂ * Real.log 2) + |B| := by
    have h1 := hlin 0
    rw [Nat.cast_zero, zero_add, mul_one] at h1
    exact (hpos 0).le.trans h1
  have h2pow : ∀ k : ℕ, ((k : ℝ) + 1) ≤ 2 ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ n ih =>
      have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      push_cast
      linarith only [ih, h1]
  refine ⟨(2 * b + 2 * (oneLoopBetaSlope4D SU2Group L₂ * Real.log 2) + |B|) *
    twoLoopSpacing ℓ_conf M 0, 1, mul_nonneg hC0 ha0.le, fun m ↦ ?_⟩
  have h3 : (2 * b + 2 * (oneLoopBetaSlope4D SU2Group L₂ * Real.log 2) + |B|) *
        twoLoopSpacing ℓ_conf M 0 * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ 1 =
      (2 * b + 2 * (oneLoopBetaSlope4D SU2Group L₂ * Real.log 2) + |B|) * 2 ^ m := by
    rw [pow_one, twoLoopSpacing_eq_div_two_pow hℓ hM m, inv_div, mul_assoc, mul_div_assoc',
      mul_comm (twoLoopSpacing ℓ_conf M 0) (2 ^ m), mul_div_assoc, div_self ha0.ne', mul_one]
  rw [abs_of_pos (hpos m), h3]
  exact (hlin m).trans (mul_le_mul_of_nonneg_left (h2pow m) hC0)

/-! ## Section 2: the end theorem -/

/-- **THE END THEOREM OF SU(2) WITH THREE TOWER CARRIES AND THE REMAINING CONJUNCTS OF THE NAMED
TOWER.** IF a cold schedule of the defining carrier of SU(2); the bundle with the moment bounds
of the annulus mean, the midpoint clause, the steps of the two-point function and the carries
of the smeared numbers of the four-point member, along its schedule of two loops on the tori
of a `K` with `m ≤ K m`; the carries of the pseudoscalar pair, of the stress pair and of the
pair of the difference field with the factor of the fourth kind, with positive factors; the
bounds of the parameters of the tower with four kinds; and the remaining conjuncts of the
tower statement for that tower at the exponents `canonicalReflWiredPUV` with the curvature
tags set to `q`, THEN `GroundedYangMills4D`, `ClayCompleteYangMills4D` and
`ClayCompleteFaithfulYangMills4D` of SU(2) are inhabited. -/
theorem su2_complete_of_cold_schedule_and_three_tower_carries
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr₀ ≠ 0) {M : ℕ} [NeZero M] {b : ℝ}
    {e : ℕ → ℝ} (hcs : ColdSchedule F₂ M b e) (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp F₂ hℓ M K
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
    (q : ℕ) {θ₀ θ₁ θ₂ : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h0 : PairCarry θ₀ (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e) (fun _ ↦ True))
    (h1 : PairCarry θ₁ (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : DiffPairCarry θ₂ ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
    (hrem : RemainingConjunctsOfTheTowerStatementAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K
      (fourKindTunedTower L₂ hℓ M b e z_diag z_tr ζs ζp ζT ζW polySub
        (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hzd_pos hW)
      (withCurvExponent canonicalReflWiredPUV q)) :
    Nonempty (GroundedYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂) :=
  su2_complete_of_cold_schedule_annulus_orders_steps_and_stress_smeared_axis_carry_base hℓ hcs
    K hK h2A
    (su2_towerStatementAtBase_of_three_carries L₂ F₂ F₂ rfl
      (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ hz_ne M b e z_diag z_tr
      ζs ζp ζT ζW K polySub (fun m ↦ su2_twoLoopBetaSchedule_pos hcs m) hzd_pos hW hZ_tr
      (su2_twoLoopBetaSchedule_poly hℓ hcs) hzd_poly hsub_poly hrate q hθ₀ hθ₁ hθ₂ h0 h1 h2
      hrem)

end

end Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
