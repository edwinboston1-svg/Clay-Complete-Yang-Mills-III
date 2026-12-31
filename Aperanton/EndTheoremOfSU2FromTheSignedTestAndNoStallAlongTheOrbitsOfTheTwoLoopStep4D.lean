/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OrbitsOfTheTwoLoopStepStayColdAndTheFloorThatExcludesAStallOfTheFirstCrossings4D
import Aperanton.ConcentrationOfThePositiveNonlinearWilsonHeatResponseAtEveryFiniteStall4D
import Aperanton.TunedTowerWithSubtractionsInItsLoopRowsAndTheEndTheoremOfSU2OnIt4D

/-!
# The end theorem of SU(2) along the orbits of the two-loop step

Namespace `Aperanton.EndTheoremOfSU2FromTheSignedTestAndNoStallAlongTheOrbitsOfTheTwoLoopStep4D`.

Root 2650 concludes the three structures of the finish line for SU(2) on the tuned tower with
subtractions in its loop rows, from a cold schedule and the hypotheses on the Wilson measure
along it. Root 2716 gives cold schedules whose couplings are `y, target y, target (target y), …`
from the two-loop step at the order `1/u²`, with any constant, and first crossings that pass
every bound, or from one first crossing and the step on the bands of one orbit. A floor of the
smaller box (root 2716), or a bound of the concentration of the nonlinear heat response along late
blocks of doublings (root 2713), makes the first crossings pass every bound. This module joins
them.

## What it holds

1. `PremisesAlongSchedule hcs`: what the end theorem of root 2650 asks beside its cold schedule
   `hcs`, as ONE datum: the unit of length, the tori, the bundle of the annulus means, the
   midpoint clause, the two-point steps and the stress steps, the factors and the subtractions of
   the tower with their bounds, the steps of the three pairs, the joint excess variance, the
   rotation and Ward conjuncts, the floors of the word and loop channels, the independent
   families with the charge relation, and the conjuncts of the expansion.
   `PremisesAlongSchedule.complete`: such a datum gives the three structures.
2. `PremisesAlongOrbits N Y J`: every cold schedule on a side `2 ^ j N`, `j ≥ J`, whose couplings
   are the orbit `target^[n] y` of a coupling `y ≥ Y`, has the datum of item 1.
3. `su2_complete_of_step_and_escape`: THE END THEOREM OF SU(2) ALONG THE ORBITS. IF on a starting
   side `N` with a cold box at `187/1000` the first crossings pass every bound, the two-loop step
   `stepBound N B k` holds at all large `k` with some constant `B`, and `PremisesAlongOrbits N Y J`
   holds for some `Y` and `J`, THEN `GroundedYangMills4D`, `ClayCompleteYangMills4D` and
   `ClayCompleteFaithfulYangMills4D` of SU(2) are inhabited.
4. `su2_complete_of_crossing_and_bands`: THE SAME FROM ONE FIRST CROSSING at or past `target z`
   and the step at the order `B/u²`, `2 B ≤ z (1/80 - cap) speed`, at the `n`-th doubling after it
   for the couplings of the band `[target^[n] z, target^[n + 1] z]`, with the premises along the
   later parts of the orbit of `z`: no statement about later first crossings is asked.
5. `su2_complete_of_advances_and_floor`: the same from the test of the signed magnetic excess on
   the full two-loop advances (`advanceTest N B k`, root 2701) at all large `k` with any constant,
   and a floor: for one `δ > 0` and one `ε > 0`, at infinitely many `k`, some coupling at least
   `δ` below the next first crossing reads at least `ε` on the smaller box.
   `su2_complete_of_advances_and_blocks`: the same from the test and one bound, at infinitely many
   `K`, of the normalized cost `block N K` of the concentration of the nonlinear heat response
   over the final ascents `k ∈ [K, 2 K)`.
   `su2_complete_of_advances_and_dyadic_blocks`: the same with a bound `C (j + 1)` on the dyadic
   blocks `K = 2 ^ j` below every ceiling of the first crossings, `C` depending on the ceiling.

## The row

Root 2650 takes a cold schedule and its other hypotheses along that schedule; the end theorems
from the forms of the first premise ask the second premise at EVERY cold schedule. Here the first
premise is an upper bound on the Wilson measure for each doubling, with a free constant, and a
statement that excludes a stall; the other hypotheses are asked along the orbits of the explicit
two-loop step alone, from a coupling and a side as large as one likes. The start `N` is free:
`starting_sides` gives a cold box at `187/1000` for all large `N`.

## The constants at the values the hypotheses force

The constants `B` and `C` are free, `C` may depend on the ceiling, and `δ`, `ε`, `Y`, `J` are of
one's choice: no hypothesis ties them to one another.

## The controls

Root 2716 exhibits the cold schedule at which the premises are read, so under the first premise
`PremisesAlongOrbits` is asked of at least one schedule. The forged claim is item 4 with
`B ≤ z (1/80 - cap) speed` in the place of `2 B ≤ z (1/80 - cap) speed` and the theorem offered
as its proof.

## The field it works towards

The complete statement for SU(2): the first premise in the form of the signed test, the exclusion
of a stall, and the second premise and the tower premise along one kind of schedule.
-/

set_option autoImplicit false

namespace Aperanton.EndTheoremOfSU2FromTheSignedTestAndNoStallAlongTheOrbitsOfTheTwoLoopStep4D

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
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D (HasPolyBoundedRenormMultipliers4D)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
  (IsReflWiredRenormPackage4D)
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D (nonTagBijectiveEmbed)
open Aperanton.TowerPairRungStepsAtInfinitelyManyLevels
  (PairRungStepsFrequently su2_threeTowerCarries_of_frequentRungSteps)

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful

open Aperanton.TowerStatementAtTheReducedSurface4D
  (complete_of_cold_schedule_annulus_orders_and_reduced_tower_statement)
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
  (su2_coverAnnulusOrdersLayer2AHyp_of_steps_and_stress_smeared_axis_carry_twoLoop)
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D (fourKindRowsOn)

open Aperanton.EndTheoremOfSU2AtTheReducedSurface4D

open Aperanton.ChannelStatesFromLatticeFloors4D
open Aperanton.EndTheoremOfSU2OnEveryBaseTowerOfTheClass4D
  (withLoopFactors polyBounded_withLoopFactors package_withLoopFactors)
open Aperanton.EndTheoremOfSU2WithThreeTowerCarries4D
  (su2_twoLoopBetaSchedule_pos su2_twoLoopBetaSchedule_poly)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
  (figEightHead emCovDerivHead canonicalReflWiredPUV)

open Aperanton.OrbitsOfTheTwoLoopStepStayColdAndTheFloorThatExcludesAStallOfTheFirstCrossings4D
  (coldSchedule_of_stepBound exists_stepBound_of_advances escape_of_floor
   coldSchedule_of_crossing_and_stepBound_on_bands le_orbit)
open Aperanton.ConcentrationOfThePositiveNonlinearWilsonHeatResponseAtEveryFiniteStall4D
  (block cold_of_bounded_blocks cold_of_dyadic_blocks)
open Aperanton.SignedMagneticTestsAsTheTwoLoopStepAndTheColdnessOfEveryCoupling4D (escape_iff_cold)
open Aperanton.TunedTowerWithLoopSubtractions4D (su2LoopSubTower
  su2_complete_of_cold_schedule_frequent_steps_and_channel_floors_on_loop_subtracted_tower)

noncomputable section

local notation "A₂" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "step₂" => Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D.target
local notation "first₂" =>
  Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D.start
local notation "stepBound₂" =>
  Aperanton.SignedMagneticTestsAsTheTwoLoopStepAndTheColdnessOfEveryCoupling4D.stepBound
local notation "advance₂" =>
  Aperanton.SignedMagneticTestsAsTheTwoLoopStepAndTheColdnessOfEveryCoupling4D.advance
local notation "cap₂" => Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D.cap
local notation "speed₂" => Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D.speed
local notation "advanceTest₂" =>
  Aperanton.SignedMagneticTestsAsTheTwoLoopStepAndTheColdnessOfEveryCoupling4D.advanceTest

attribute [local instance]
  Aperanton.OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side

/-! ## Section 1. The hypotheses along one cold schedule as one datum -/

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **WHAT THE END THEOREM ON THE LOOP SUBTRACTED TOWER ASKS BESIDE ITS COLD SCHEDULE**, as one
datum along the schedule `hcs`. -/
structure PremisesAlongSchedule {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule F₂ M b e) where
  /-- The unit of length. -/
  ℓ_conf : ℝ
  /-- It is positive. -/
  hℓ : 0 < ℓ_conf
  /-- The limit of the trace mixing. -/
  z_tr₀ : ℝ
  /-- It is not zero. -/
  hz_ne : z_tr₀ ≠ 0
  /-- The tori. -/
  K : ℕ → ℕ
  /-- They exhaust the space. -/
  hK : ∀ m : ℕ, m ≤ K m
  /-- The moment bounds of the annulus means, the midpoint clause, the steps of the two-point
  function and the steps of the smeared numbers of the four-point member. -/
  h2A : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F₂ hℓ M K
    (faithfulTwoLoopBetaSchedule F₂ b e)
  /-- The diagonal stress factor. -/
  z_diag : ℕ → ℝ
  /-- The trace mixing. -/
  z_tr : ℕ → ℝ
  /-- The word subtractions. -/
  polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D)
  /-- The loop subtractions. -/
  loopSub : ClosedLoopPoly4D → ℕ → List (ℝ × ClosedLoopPoly4D)
  /-- The factors on the loop multipliers. -/
  ζL : ClosedLoopPoly4D → ℕ → ℝ
  /-- The factors on the multipliers of the auxiliary loops. -/
  ζA : ClosedLoopPoly4D → ℕ → ℝ
  /-- The diagonal stress factor is positive. -/
  hzd_pos : ∀ m : ℕ, 0 < z_diag m
  /-- The loop factors are positive. -/
  hζL : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζL p m
  /-- The factors of the auxiliary loops are positive. -/
  hζA : ∀ (p : ClosedLoopPoly4D) (m : ℕ), 0 < ζA p m
  /-- The trace mixing converges. -/
  hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀)
  /-- The diagonal stress factor is at most a power of the inverse spacing. -/
  hzd_poly : ∃ (C_d : ℝ) (q_d : ℕ), 0 ≤ C_d ∧ ∀ m : ℕ,
    |z_diag m| ≤ C_d * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_d
  /-- The word subtractions are at most a power of the inverse spacing. -/
  hsub_poly : ∀ w : DisplacedPlaqMonomial4D,
    ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
      (((polySub w m).map fun r ↦ |r.1|).sum) ≤
        C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s
  /-- The loop subtractions are at most a power of the inverse spacing. -/
  hloopsub_poly : ∀ p : ClosedLoopPoly4D,
    ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
      (((loopSub p m).map fun r ↦ |r.1|).sum) ≤
        C_s * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q_s
  /-- The floor of the loop factors of the heads. -/
  ζ_lo : ℝ
  /-- It is positive. -/
  hlo : 0 < ζ_lo
  /-- The floor at the figure-eight heads. -/
  hfig8 : ∀ (a b c d' : Fin 4) (m : ℕ), ζ_lo ≤ ζL (figEightHead a b c d') m
  /-- The floor at the electric-magnetic heads. -/
  hem : ∀ (j k l : Fin 4) (m : ℕ), ζ_lo ≤ ζL (emCovDerivHead j k l) m
  /-- The loop factors are at most a power of the inverse spacing. -/
  hζL_poly : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
    ζL p m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q
  /-- The factors of the auxiliary loops are at most a power of the inverse spacing. -/
  hζA_poly : ∀ p : ClosedLoopPoly4D, ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ m : ℕ,
    ζA p m ≤ C * (twoLoopSpacing ℓ_conf M m)⁻¹ ^ q
  /-- The tower. -/
  T : CurvatureRenormTower4D
  /-- It is the tower of SU(2) with subtractions in its loop rows. -/
  hT : T = su2LoopSubTower hℓ hcs z_diag z_tr polySub loopSub ζL ζA hzd_pos hζL hζA
  /-- The factor of the first kind. -/
  ζs : ℕ → ℝ
  /-- The factor of the second kind. -/
  ζp : ℕ → ℝ
  /-- The factor of the third kind. -/
  ζT : ℕ → ℝ
  /-- The factor of the fourth kind. -/
  ζW : ℕ → ℝ
  /-- The factor of the fourth kind is positive. -/
  hW : ∀ m : ℕ, 0 < ζW m
  /-- The growth of the four factors is below every power of the inverse spacing. -/
  hrate : ∀ k : ℕ, Tendsto
    (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * twoLoopSpacing ℓ_conf M m) atTop (𝓝 0)
  /-- The exponent of the curvature rows. -/
  q : ℕ
  /-- The steps of the pseudoscalar pair. -/
  h0 : PairRungStepsFrequently (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
    (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
    (twoLoopBetaSchedule SU2Group L₂ b e) (fun _ ↦ True)
  /-- The steps of the stress pair. -/
  h1 : PairRungStepsFrequently (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
    (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
    (twoLoopBetaSchedule SU2Group L₂ b e)
    (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)
  /-- The steps of the pair of the difference field. -/
  h2 : PairRungStepsFrequently (diffPair ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
    (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
    (twoLoopBetaSchedule SU2Group L₂ b e)
    (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)
  /-- The weights of the channels. -/
  c_weib : FullChannelIdx4D → ℝ
  /-- They are positive. -/
  hcw : ∀ α, 0 < c_weib α
  /-- The radius of the joint excess variance. -/
  r_UV : ℝ
  /-- Its rate. -/
  γ_lf : ℝ
  /-- Its first constant. -/
  C_v : ℝ
  /-- Its second constant. -/
  D : ℝ
  /-- The radius is positive. -/
  hr : 0 < r_UV
  /-- The rate is positive. -/
  hγ : 0 < γ_lf
  /-- The first constant is not negative. -/
  hCv : 0 ≤ C_v
  /-- The second constant is not negative. -/
  hD : 0 ≤ D
  /-- The joint excess variance of the raw fields of the tower with the four-kind rows. -/
  hjoint : JointExcessVarianceHyp (FaithfulGaugeCarrier.wilsonPlaq F₂) ℓ_conf M K
    (twoLoopBetaSchedule SU2Group L₂ b e) (withCurvExponent canonicalReflWiredPUV q) c_weib
    (idcRawField L₂ F₂ ℓ_conf M b e K
      (freeBaseRenorm4D L₂ F₂ M b e K (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW))
      (withCurvExponent canonicalReflWiredPUV q)) r_UV γ_lf C_v D
  /-- The rotation conjunct. -/
  hrot : RotationConjunctOfTheTowerAtScheduleHyp L₂ F₂ F₂ ℓ_conf M b e K
    (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent canonicalReflWiredPUV q)
  /-- The Ward conjunct. -/
  hward : WardConjunctOfTheTowerAtScheduleHyp L₂ F₂ ℓ_conf M b e K
    (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW)
  /-- The floors of the channels of the proper words. -/
  hwfl : ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
    ChannelPairFloorOfTheTowerAtScheduleHyp L₂ F₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent canonicalReflWiredPUV q)
      (embedPoly4D w)
  /-- The floors of the channels of the non-trivial loop monomials. -/
  hpfl : ∀ p : ClosedLoopPoly4D,
    IsNontrivialClosedLoopPoly4D su2IsCompactConnectedSimpleLieGroup.carrier.rep p →
    ChannelPairFloorOfTheTowerAtScheduleHyp L₂ F₂ F₂ ℓ_conf M b e K
      (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent canonicalReflWiredPUV q)
      (embedLoopPoly4D p)
  /-- The independent families and the charge relation at every limit. -/
  hind : IndependentFamiliesAndChargeOfTheTowerAtScheduleLimitHyp L₂ F₂ ℓ_conf M b e K
    (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW)
  /-- The conjuncts of the expansion. -/
  hexp : ExpansionConjunctsOfTheTowerAtScheduleLimitHyp L₂ F₂ F₂ ℓ_conf M b e K
    (fourKindRowsOn T hℓ M ζs ζp ζT ζW hW) (withCurvExponent canonicalReflWiredPUV q)

/-- **THE THREE STRUCTURES FROM THE DATUM ALONG ONE COLD SCHEDULE** (root 2650). -/
theorem PremisesAlongSchedule.complete {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    {hcs : ColdSchedule F₂ M b e} (P : PremisesAlongSchedule hcs) :
    Nonempty (GroundedYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂) :=
  su2_complete_of_cold_schedule_frequent_steps_and_channel_floors_on_loop_subtracted_tower
    P.hℓ P.hz_ne hcs P.K P.hK P.h2A P.z_diag P.z_tr P.polySub P.loopSub P.ζL P.ζA P.hzd_pos
    P.hζL P.hζA P.hZ_tr P.hzd_poly P.hsub_poly P.hloopsub_poly P.hlo P.hfig8 P.hem P.hζL_poly
    P.hζA_poly P.T P.hT P.ζs P.ζp P.ζT P.ζW P.hW P.hrate P.q P.h0 P.h1 P.h2 P.hcw P.hr P.hγ
    P.hCv P.hD P.hjoint P.hrot P.hward P.hwfl P.hpfl P.hind P.hexp

/-- Every cold schedule on a side `2 ^ j N`, `j ≥ J`, whose couplings are the orbit of the
two-loop step from a coupling `y ≥ Y`, has the datum of the end theorem. -/
def PremisesAlongOrbits (N : ℕ) [NeZero N] (Y : ℝ) (J : ℕ) : Prop :=
  ∀ j ≥ J, ∀ y ≥ Y, ∀ (b : ℝ) (e : ℕ → ℝ) (hcs : ColdSchedule F₂ (dyadicConfBase N j) b e),
    (∀ n : ℕ, faithfulTwoLoopBetaSchedule F₂ b e n = step₂^[n] y) →
      Nonempty (PremisesAlongSchedule hcs)

/-! ## Section 2. The end theorem along the orbits of the two-loop step -/

/-- **THE END THEOREM OF SU(2) ALONG THE ORBITS OF THE TWO-LOOP STEP.** IF the comparison of the
side `N` is cold at `187/1000`, the first crossings of the sides `2 ^ k N` pass every bound, the
two-loop step at the order `1/u²` holds at all large doublings with some constant, and the
premises hold along the orbits from couplings `y ≥ Y` on the sides `2 ^ j N`, `j ≥ J`, THEN
`GroundedYangMills4D`, `ClayCompleteYangMills4D` and `ClayCompleteFaithfulYangMills4D` of SU(2)
are inhabited. -/
theorem su2_complete_of_step_and_escape (N : ℕ) [NeZero N] (hs : A₂ (187 / 1000) N ≤ 1 / 80)
    (hesc : ∀ R : ℝ, ∃ k, R ≤ first₂ N k) {B : ℝ}
    (hb : ∀ᶠ k : ℕ in atTop, stepBound₂ N B k) {Y : ℝ} {J : ℕ}
    (hP : PremisesAlongOrbits N Y J) :
    Nonempty (GroundedYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂) := by
  obtain ⟨j, hj, y, hy, b, e, hcs, hc⟩ := coldSchedule_of_stepBound N hs hesc hb Y J
  obtain ⟨P⟩ := hP j hj y hy b e hcs hc
  exact P.complete

/-- **THE END THEOREM OF SU(2) FROM ONE FIRST CROSSING AND THE STEP ON THE BANDS OF ONE ORBIT.** The
first premise is one first crossing at or past the two-loop step of a coupling `z`, and the step at
the order `B/u²` with `2 B ≤ z (1/80 - cap) speed` at the `n`-th doubling after it for the
couplings between the `n`-th and the next point of the orbit of `z`; the other premises stand along
the later parts of that orbit. -/
theorem su2_complete_of_crossing_and_bands (N : ℕ) [NeZero N] (hs : A₂ (187 / 1000) N ≤ 1 / 80)
    {B z : ℝ} (hB : 0 ≤ B) (hz : 187 / 1000 ≤ z) (hzB : 2 * B ≤ z * (1 / 80 - cap₂) * speed₂)
    {i : ℕ} (hi : step₂ z ≤ first₂ N i)
    (hb : ∀ n : ℕ, ∀ u : ℝ, step₂^[n] z ≤ u → u ≤ step₂^[n + 1] z → advance₂ N (i + 1 + n) u →
      u ^ 2 * (A₂ (step₂ u) (dyadicConfBase N (i + 1 + n + 1)) -
        A₂ u (dyadicConfBase N (i + 1 + n))) ≤ B)
    (hP : PremisesAlongOrbits N z (i + 1)) :
    Nonempty (GroundedYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂) := by
  obtain ⟨m, b, e, hcs, hc⟩ :=
    coldSchedule_of_crossing_and_stepBound_on_bands N hs hB hz hzB hi hb
  obtain ⟨P⟩ := hP (m + (i + 1)) (Nat.le_add_left _ m) (step₂^[m + 1] z)
    (le_orbit (lt_of_lt_of_le (by norm_num) hz) _) b e hcs hc
  exact P.complete

/-- **THE END THEOREM OF SU(2) FROM THE SIGNED TEST AND A FLOOR.** The first premise is the test of
the signed magnetic excess on the full two-loop advances at all large doublings, with any
constant, and a floor of the smaller box at a fixed distance below the next first crossing at
infinitely many doublings; the other premises stand along the orbits of the two-loop step. -/
theorem su2_complete_of_advances_and_floor (N : ℕ) [NeZero N] (hs : A₂ (187 / 1000) N ≤ 1 / 80)
    {B δ ε : ℝ} (hb : ∀ᶠ k : ℕ in atTop, advanceTest₂ N B k) (hδ : 0 < δ) (hε : 0 < ε)
    (hf : ∃ᶠ k : ℕ in atTop, ∃ u : ℝ, 187 / 1000 ≤ u ∧ u + δ ≤ first₂ N (k + 1) ∧
      ε ≤ A₂ u (dyadicConfBase N k)) {Y : ℝ} {J : ℕ} (hP : PremisesAlongOrbits N Y J) :
    Nonempty (GroundedYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂) := by
  obtain ⟨_, hC⟩ := exists_stepBound_of_advances N hs hb
  exact su2_complete_of_step_and_escape N hs (escape_of_floor N hs hδ hε hf) hC hP

/-- **THE END THEOREM OF SU(2) FROM THE SIGNED TEST AND A BOUND OF THE CONCENTRATION.** The first
premise is the test of the signed magnetic excess on the full two-loop advances at all large
doublings, with any constant, and one bound, at arbitrarily late blocks of doublings, of the
normalized cost `block N K`: the sum over `k ∈ [K, 2 K)` of the integrals over the final ascents
of the square of the nonlinear heat response above `k`, divided by `K²`; the other premises stand
along the orbits of the two-loop step. -/
theorem su2_complete_of_advances_and_blocks (N : ℕ) [NeZero N]
    (hs : A₂ (187 / 1000) N ≤ 1 / 80) {B C : ℝ} (hb : ∀ᶠ k : ℕ in atTop, advanceTest₂ N B k)
    (hq : ∃ᶠ K : ℕ in atTop, block N K ≤ C) {Y : ℝ} {J : ℕ} (hP : PremisesAlongOrbits N Y J) :
    Nonempty (GroundedYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂) := by
  obtain ⟨_, hC⟩ := exists_stepBound_of_advances N hs hb
  exact su2_complete_of_step_and_escape N hs
    ((escape_iff_cold N hs).mpr (cold_of_bounded_blocks N hs hq)) hC hP

/-- **THE SAME WITH ONE MORE LOGARITHM ON THE DYADIC BLOCKS.** The bound of the normalized cost is
asked, for every ceiling `R`, on the late dyadic blocks whose last first crossing lies below `R`
alone, with a constant that may depend on `R` and a factor `j + 1`. -/
theorem su2_complete_of_advances_and_dyadic_blocks (N : ℕ) [NeZero N]
    (hs : A₂ (187 / 1000) N ≤ 1 / 80) {B : ℝ} (hb : ∀ᶠ k : ℕ in atTop, advanceTest₂ N B k)
    (hq : ∀ R : ℝ, 187 / 1000 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
      first₂ N (2 ^ (j + 1)) ≤ R → block N (2 ^ j) ≤ C * (j + 1))
    {Y : ℝ} {J : ℕ} (hP : PremisesAlongOrbits N Y J) :
    Nonempty (GroundedYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group L₂) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F₂) := by
  obtain ⟨_, hC⟩ := exists_stepBound_of_advances N hs hb
  exact su2_complete_of_step_and_escape N hs
    ((escape_iff_cold N hs).mpr (cold_of_dyadic_blocks N hs hq)) hC hP

end

end Aperanton.EndTheoremOfSU2FromTheSignedTestAndNoStallAlongTheOrbitsOfTheTwoLoopStep4D
