/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EndTheoremOfSU2WithStepsOverSingleRungsAndTheFiveStatementsOfTheTower4D

/-!
# The carries of the three tower pairs of SU(2) from steps at infinitely many levels

Namespace `Aperanton.TowerPairRungStepsAtInfinitelyManyLevels`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The steps `PairRungSteps` of a pair over single rungs and the sign of the three pairs of SU(2)
at the levels (root 2570), the carry `PairCarry` of root 2530, and the end theorem of SU(2)
with steps and five statements (root 2572).

## What it proves

* `PairRungStepsFrequently S a side β cone`: the steps of a pair over single rungs AT
  INFINITELY MANY LEVELS: the window sizes and their admission as in `PairRungSteps`, and the
  errors with their partial sums and the steps asked at infinitely many levels `j` in the
  place of every large level.
* `pairRungStepsFrequently_of_pairRungSteps`: the steps at every large level give them.
* `pairCarry_of_frequentRungSteps`: the steps at infinitely many levels and the sign at the
  levels give `PairCarry (1 / 2)`.
* `su2_threeTowerCarries_of_frequentRungSteps`: the three carries of SU(2) from them.
* `su2_complete_of_cold_schedule_frequent_steps_and_five_statements`: the end theorem of root
  2572 with the three steps asked at infinitely many levels.

## Why

The carry `PairCarry` asks ONE level for every bound of the window size. Steps from every
large level on are more than it reads; steps at infinitely many levels are what it reads, the
form in which the steps of the smeared numbers of the four-point member are typed (root 2565).
A hypothesis of an end theorem is taken in the weakest form its proof reads.

## The controls

With the steps at every large level the hypotheses are those of root 2572
(`pairRungStepsFrequently_of_pairRungSteps`). With steps at finitely many levels only, no level
is found beyond a given bound of the window size, and the proof names the infinitely many
levels at its one step (`Filter.Frequently.and_eventually`).

## The field it works towards

The end theorem of SU(2) with every hypothesis on the rungs as a step, in the weakest form of
the three tower steps that the carry reads. The steps and the other hypotheses are
hypotheses; no statement of the library holds them.
-/

set_option autoImplicit false

namespace Aperanton.TowerPairRungStepsAtInfinitelyManyLevels

noncomputable section

section StepsAndCarries

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecEuclideanModel4D (cubeBump_integral_re_pos)
open Aperanton.CompactSimpleGaugeData4D (FaithfulGaugeCarrier)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ShortDistanceVarianceFloor4D (TimePositiveSchwartz4D)
open Aperanton.GaugeCurvatureDualAndStress4D
  (plaqDualPseudoscalarField plaqStressTensorField plaqDualPseudoscalarField_shift
    plaqStressTensorField_shift)
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4 infNormZ4)
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq natAbs_le_infNorm normSq_le)
open Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
  (exists_coord_eq_infNorm abs_coord_eq_infNorm)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
  (wCov)
open Aperanton.PairOfTwoStressCubesOfSU2AtTheScaleOfTheLatticeWithItsKernel4D
  (normSq_pos_of_infNorm)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (cellGap idxSite_one_eq abs_floor_sub_floor_sub_lt)
open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D
  (su2_pseudoscalar_pair_neg su2_offdiag_pair_cone)
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D
  (canonicalReflWired_threeFloor_obs_and_zero_mean)
open Aperanton.ClayCompleteJaffeWittenTarget4D
  (latticeMixedSchwinger DisplacedPlaqMonomial4D ClosedLoopPoly4D)
open Aperanton.MultiChannelWightmanAndEMT4D (embedTag4D)
open Aperanton.RescaledOffDiagShellBound4D (centredShiftScale)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D (idcRawField)
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D (canonicalReflWiredPUV)
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D (kroneckerThetaSign)
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
  (freeBaseRenorm4D tunedHypercubicReflWiredTower4D)
open Aperanton.Layer3BSmallFieldFloorsWardAndEvenJetOPEDischarge4D
  (tunedTower_pseudoscalar_and_betaSq_stress_floors_on_ymExpect4D)
open scoped Real
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D
open Aperanton.LawOfTheDifferenceOfTwoCurvatureComponents4D
  (su2_curvDiff_pair_cone curvQuadRaw_eq_bilinear)
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D (ivfsWeylCurvDiff)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2
open Aperanton.CarryOfTheTwoPointFunctionFromOneRungStepsWithViolationsOfScaling4D
  (carry_of_steps tendsto_exp_sub_one)
open Aperanton.TowerPairRungStepsOfSU2

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## Section 1. The steps at infinitely many levels, and the carry they give -/

/-- **THE STEPS OF A PAIR OVER SINGLE RUNGS AT INFINITELY MANY LEVELS.** As `PairRungSteps` of
root 2570, with the errors, their partial sums and the steps asked at infinitely many levels
`j` in the place of every large level: there are window sizes `t j`, unbounded, with
`16 (t j)³⁶ ≤ side j` and `(t j)³⁰⁰ ≤ β j` from a level on, errors `e j m` and bounds `σ j → 0`,
such that at infinitely many levels `j`: `e j m ≥ 0` at `m ≥ j`, the partial sums of `e j` from
`j` are at most `σ j`, and at every rung `m ≥ j` and every pair of the window of the level `j`
with its gap in `cone`, the value at the rung `m + 1` is within `e j m` times the size of the
value at the rung `m` of that value. -/
def PairRungStepsFrequently (S : ℕ → SpacetimeN 2 → ℝ) (a : ℕ → ℝ) (side : ℕ → ℕ)
    (β : ℕ → ℝ) (cone : SiteZ4 → Prop) : Prop :=
  ∃ (t : ℕ → ℕ) (e : ℕ → ℕ → ℝ) (σ : ℕ → ℝ), Tendsto t atTop atTop ∧
    (∀ᶠ j in atTop, 16 * t j ^ 36 ≤ side j) ∧
    (∀ᶠ j in atTop, (t j : ℝ) ^ 300 ≤ β j) ∧ Tendsto σ atTop (𝓝 0) ∧
    ∃ᶠ j in atTop, (∀ m, j ≤ m → 0 ≤ e j m) ∧
      (∀ M, ∑ m ∈ Finset.Ico j M, e j m ≤ σ j) ∧
      ∀ m, j ≤ m → ∀ x : SpacetimeN 2,
        t j ≤ infNormZ4 (cellGap (a j) x) → infNormZ4 (cellGap (a j) x) + 1 ≤ 8 * t j →
        cone (cellGap (a j) x) → |S (m + 1) x - S m x| ≤ e j m * |S m x|

/-- The steps at every large level are steps at infinitely many levels. -/
theorem pairRungStepsFrequently_of_pairRungSteps {S : ℕ → SpacetimeN 2 → ℝ} {a : ℕ → ℝ}
    {side : ℕ → ℕ} {β : ℕ → ℝ} {cone : SiteZ4 → Prop} (h : PairRungSteps S a side β cone) :
    PairRungStepsFrequently S a side β cone := by
  obtain ⟨t, e, σ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨t, e, σ, h1, h2, h3, h4, h5.frequently⟩

/-- **THE CARRY OF A PAIR FROM ITS STEPS AT INFINITELY MANY LEVELS.** If a pair has the steps
`PairRungStepsFrequently` and is not positive at the levels of every admitted window sequence,
at the pairs of the window with their gap in the cone, then it has the carry
`PairCarry (1 / 2)`. -/
theorem pairCarry_of_frequentRungSteps {S : ℕ → SpacetimeN 2 → ℝ} {a : ℕ → ℝ}
    {side : ℕ → ℕ} {β : ℕ → ℝ} {cone : SiteZ4 → Prop}
    (h : PairRungStepsFrequently S a side β cone)
    (hneg : ∀ t : ℕ → ℕ, Tendsto t atTop atTop →
      (∀ᶠ j in atTop, 16 * t j ^ 36 ≤ side j) → (∀ᶠ j in atTop, (t j : ℝ) ^ 300 ≤ β j) →
      ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
        t j ≤ infNormZ4 (cellGap (a j) x) → infNormZ4 (cellGap (a j) x) + 1 ≤ 8 * t j →
        cone (cellGap (a j) x) → S j x ≤ 0) :
    PairCarry (1 / 2) S a side β cone := by
  intro T₀
  obtain ⟨t, e, σ, httop, hside, hβt, hσ0, hstep⟩ := h
  have hη2 : ∀ᶠ j in atTop, Real.exp (σ j) - 1 < 1 / 2 :=
    (tendsto_order.1 (tendsto_exp_sub_one hσ0)).2 (1 / 2) (by norm_num)
  obtain ⟨j, ⟨he, hσ, hst⟩, hT, hs, hb, hη, hn⟩ :=
    (hstep.and_eventually ((httop.eventually_ge_atTop T₀).and
      (hside.and (hβt.and (hη2.and (hneg t httop hside hβt)))))).exists
  refine ⟨j, t j, hT, hs, hb, Filter.eventually_atTop.mpr ⟨j, fun m hm x h1 h2 h3 => ?_⟩⟩
  have h4 := carry_of_steps (S := S)
    (W := fun y => t j ≤ infNormZ4 (cellGap (a j) y) ∧
      infNormZ4 (cellGap (a j) y) + 1 ≤ 8 * t j ∧ cone (cellGap (a j) y))
    (e := e j) (σ := σ j) he hσ (fun i hi y hy => hst i hi y hy.1 hy.2.1 hy.2.2) m hm x
    ⟨h1, h2, h3⟩
  have h5 := hn x h1 h2 h3
  rw [abs_of_nonpos h5] at h4
  have h7 := (abs_le.mp h4).2
  have h8 : (Real.exp (σ j) - 1) * -S j x ≤ 1 / 2 * -S j x :=
    mul_le_mul_of_nonneg_right hη.le (by linarith only [h5])
  linarith only [h7, h8]

/-! ## Section 2. The three carries of SU(2) -/

/-- **THE CARRIES OF THE THREE TOWER PAIRS OF SU(2) FROM THEIR STEPS AT INFINITELY MANY
LEVELS.** Along the spacings and the tori of a schedule, for every sequence of couplings and
every factor `ζW`: if the pseudoscalar pair, the pair of the component `(0, 1)` of the stress
field and the pair of the difference field with the factor `ζW²` have the steps
`PairRungStepsFrequently` (the last two at the gaps in the cone `15 |n|² ≤ 16 n₀²`), then the
first two have the carry `PairCarry (1 / 2)` of root 2530 and the third the carry
`DiffPairCarry (1 / 2)` of root 2557. -/
theorem su2_threeTowerCarries_of_frequentRungSteps (L : IsCompactConnectedSimpleLieGroup G₂)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G₂ d_sc)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hchi : L.carrier.wilsonPlaq = χ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc ζW : ℕ → ℝ)
    (h0 : PairRungStepsFrequently (pseudoPair ℓ_conf M₁ K β_sc) (twoLoopSpacing ℓ_conf M₁)
      (twoLoopTorusSide M₁ K) β_sc (fun _ ↦ True))
    (h1 : PairRungStepsFrequently (stressPair ℓ_conf M₁ K β_sc) (twoLoopSpacing ℓ_conf M₁)
      (twoLoopTorusSide M₁ K) β_sc (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : PairRungStepsFrequently (diffPair ζW ℓ_conf M₁ K β_sc) (twoLoopSpacing ℓ_conf M₁)
      (twoLoopTorusSide M₁ K) β_sc (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2)) :
    PairCarry (1 / 2) (pseudoPair ℓ_conf M₁ K β_sc) (twoLoopSpacing ℓ_conf M₁)
        (twoLoopTorusSide M₁ K) β_sc (fun _ ↦ True) ∧
      PairCarry (1 / 2) (stressPair ℓ_conf M₁ K β_sc) (twoLoopSpacing ℓ_conf M₁)
        (twoLoopTorusSide M₁ K) β_sc (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2) ∧
      DiffPairCarry (1 / 2) ζW ℓ_conf M₁ K β_sc :=
  ⟨pairCarry_of_frequentRungSteps h0
      (su2_pseudoPair_nonpos_at_levels L F_sc hplaq hchi hℓ M₁ K β_sc),
    pairCarry_of_frequentRungSteps h1
      (su2_stressPair_nonpos_at_levels L F_sc hplaq hchi hℓ M₁ K β_sc),
    pairCarry_of_frequentRungSteps h2
      (su2_diffPair_nonpos_at_levels L F_sc hplaq hchi ℓ_conf M₁ K β_sc ζW)⟩

end StepsAndCarries

section EndTheorem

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
open Aperanton.EndTheoremOfSU2WithStepsAndFiveStatements4D (su2ColdFourKindTower)

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful

/-! ## Section 3. The end theorem -/

/-- **THE END THEOREM OF SU(2) WITH THE THREE TOWER STEPS AT INFINITELY MANY LEVELS.** The end
theorem of root 2572 with `PairRungStepsFrequently` in the place of `PairRungSteps`: IF a cold
schedule of the defining carrier of SU(2); the bundle with the moment
bounds of the annulus mean, the midpoint clause, the steps of the two-point function and the
steps of the smeared numbers of the four-point member, along its schedule of two loops on the
tori of a `K` with `m ≤ K m`; the steps `PairRungStepsFrequently` of the pseudoscalar pair, of
the stress pair and of the pair of the difference field with the factor of the fourth kind;
the bounds
of the parameters of the tower with four kinds; the joint excess variance of root 2314 for
the raw fields of that tower at the exponents `canonicalReflWiredPUV` with the curvature tags
set to `q`; and the rotation conjunct, the Ward conjunct, the conjuncts of every limit and the
conjuncts of the expansion of that tower, THEN `GroundedYangMills4D`,
`ClayCompleteYangMills4D` and `ClayCompleteFaithfulYangMills4D` of SU(2) are inhabited. -/
theorem su2_complete_of_cold_schedule_frequent_steps_and_five_statements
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
    (h0 : PairRungStepsFrequently (pseudoPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e) (fun _ ↦ True))
    (h1 : PairRungStepsFrequently (stressPair ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
      (twoLoopSpacing ℓ_conf M) (twoLoopTorusSide M K)
      (twoLoopBetaSchedule SU2Group L₂ b e)
      (fun n ↦ 15 * normSq n ≤ 16 * ((n 0 : ℤ) : ℝ) ^ 2))
    (h2 : PairRungStepsFrequently (diffPair ζW ℓ_conf M K (twoLoopBetaSchedule SU2Group L₂ b e))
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
  obtain ⟨c0, c1, c2⟩ := su2_threeTowerCarries_of_frequentRungSteps L₂ F₂ rfl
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

end EndTheorem

end

end Aperanton.TowerPairRungStepsAtInfinitelyManyLevels
