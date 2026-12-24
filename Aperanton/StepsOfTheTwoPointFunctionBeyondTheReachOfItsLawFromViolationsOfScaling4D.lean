/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
import Aperanton.CarryOfTheTwoPointFunctionFromOneRungStepsWithViolationsOfScaling4D

/-!
# The steps of the two-point function beyond the reach of its law, from violations of scaling
of the power three halves

Namespace
`Aperanton.StepsOfTheTwoPointFunctionBeyondTheReachOfItsLawFromViolationsOfScaling4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The steps beyond the reach `TwoPointStepsBeyondReach` (the module of the carry from the steps
beyond the reach), the reach `PairInReach` (root 2439), the carry `TwoPointCarry` (root 2391),
and the sums of the errors of a step with violations of scaling (`sum_inv_three_halves_Ico_le`,
`sum_half_pow_Ico_le`, `tendsto_violation_bound`, root 2435).

## What it proves

* `twoPointStepsBeyondReach_of_scaling_violation`: for every compact group and every carrier,
  along couplings with a linear floor `b₀ + γ m ≤ β m`, `b₀ > 0`, `γ > 0`, and windows `t j`,
  monotone and unbounded, with `(8 t j) ^ 300 ≤ β j` from a level on: if from a level `j` on,
  at every rung `m ≥ j` and every pair of the window of the level `j` that is not within the
  reach of the law at the rung `m + 1`,
  `|torusPair (m + 1) x - torusPair m x| ≤
  (C / (β m sqrt (β m)) + B (1/2) ^ (m - j) / (t j)²) |torusPair m x|`,
  then `TwoPointStepsBeyondReach` holds.
* `su2_twoPointCarry_of_scaling_violation_steps_beyond_reach_twoLoop`: for SU(2) in the
  fundamental representation with `c_R = 4`, along every faithful schedule of two loops with
  first coupling at least twice the slope of one loop and corrections at least minus that
  slope tending to zero: that one inequality, at the rungs beyond the reach, gives the carry
  `TwoPointCarry`.

## The row

Root 2435 concludes the carry from this inequality asked at EVERY rung and every pair of the
window. The module of the carry from the steps beyond the reach removes the rungs within the
reach of the law. Here the two are put together: the hypothesis on the two-point function of
the end theorems of SU(2) is ONE inequality, with two constants `C` and `B`, at the rungs where
the pair is beyond the reach of the law of the pair.

## The constant at the values the hypotheses force

Along the schedule of two loops the floor is `b₀ = c_1`, `γ = c_1 log 2`, `c_1` the slope of
one loop. The sums of the errors from the level `j` are at most
`C (1 / (y sqrt y) + 2 / (γ sqrt y)) + 2 B / (t j)²` at `y = b₀ + γ j`, which tends to zero.
For SU(2), `c_1 = 11 / (6 π²)`, which is 0.1858, and `γ` is 0.1288: at the level `j = 100` the
first part is `C` times 4.32, at `j = 10000` it is `C` times 0.433. The bound is small only at
high levels: the statement is asymptotic.

## The controls

With `C = 0` and `B = 0` the hypothesis says that the two-point function does not move beyond
the reach, and the bound of the sums is zero. An error `C / β m` with no square root is not
taken: its sums grow like the logarithm of the number of rungs (root 2435).

## The field it works towards

The hypothesis `TwoPointCarry` of the two-point clause, for SU(2): it follows from one
inequality on the step of the two-point function over one rung, at the rungs beyond the reach
of the law of the pair. That inequality is the hypothesis of the statements of this module.
-/

set_option autoImplicit false

namespace Aperanton.StepsOfTheTwoPointFunctionBeyondTheReachOfItsLawFromViolationsOfScaling4D

open Filter Topology MeasureTheory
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
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4 infNormZ4)
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.ColdCubeAllAxisCellCovAndTail4D (cubeCubeCov)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (normSq normSq_le sq_infNorm_le_normSq)
open Aperanton.TwoPointFunctionOfTheSU2CubeFieldAtTheScaleOfTheLatticeWithItsConstant4D
  (su2_cube_pair_law)
open Aperanton.TwoPointClauseOfSU2AtTheScaleOfTheLatticeWithTheConstantOfTheClause4D
  (clause_form_bound tail_le)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
open Aperanton.TwoLoopMatchOfTheTwoPointFunctionFromAProfile4D (pairWindow_dist_sandwich)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
  (natAbs_le_infNorm)
open Aperanton.ShortDistanceLawOfATwoPointFunctionFromItsLatticeScaleLawAndItsCarry4D
open Aperanton.CarryOfTheTwoPointFunctionOfSU2OverAnyFixedNumberOfRungsWithinTheReachOfItsLaw4D
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
open Aperanton.CarryOfTheTwoPointFunctionFromOneRungStepsWithViolationsOfScaling4D
  (sum_inv_three_halves_Ico_le sum_half_pow_Ico_le tendsto_violation_bound)
open Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D
  (faithfulTwoLoopBetaSchedule_linear_floor)
open scoped Real

noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## The steps beyond the reach from violations of scaling -/

/-- THE STEPS BEYOND THE REACH FROM VIOLATIONS OF SCALING. If the couplings have a linear floor
`b₀ + γ m ≤ β m` with `b₀ > 0` and `γ > 0`, the windows `t j` are monotone and unbounded with
`(8 t j) ^ 300 ≤ β j` from a level on, and from a level `j` on the step of the two-point
function at every rung `m ≥ j` and every pair of the window of the level `j` that is not
within the reach of the law at the rung `m + 1` is at most
`C / (β m sqrt (β m)) + B (1/2) ^ (m - j) / (t j)²` times its size, then the steps
`TwoPointStepsBeyondReach` hold. -/
theorem twoPointStepsBeyondReach_of_scaling_violation {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    {F : FaithfulGaugeCarrier G d} {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}
    {β_sc : ℕ → ℝ} {t : ℕ → ℕ} {b₀ γ C B : ℝ}
    (hb₀ : 0 < b₀) (hγ : 0 < γ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (htmono : Monotone t) (httop : Tendsto t atTop atTop)
    (hβ8 : ∀ᶠ j in atTop, ((8 * t j : ℕ) : ℝ) ^ 300 ≤ β_sc j)
    (hfloor : ∀ m : ℕ, b₀ + γ * (m : ℝ) ≤ β_sc m)
    (hstep : ∀ᶠ j in atTop, ∀ m, j ≤ m → ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
      ¬ PairInReach ℓ_conf M₁ K β_sc (m + 1) x →
      |torusPair F ℓ_conf M₁ K β_sc (m + 1) x - torusPair F ℓ_conf M₁ K β_sc m x| ≤
        (C / (β_sc m * Real.sqrt (β_sc m)) + B * (1 / (2 : ℝ)) ^ (m - j) / (t j : ℝ) ^ 2) *
          |torusPair F ℓ_conf M₁ K β_sc m x|) :
    TwoPointStepsBeyondReach F ℓ_conf M₁ K β_sc := by
  have hβ0 : ∀ m : ℕ, 0 < β_sc m := fun m =>
    lt_of_lt_of_le (by positivity) (hfloor m)
  refine ⟨t,
    fun j m => C / (β_sc m * Real.sqrt (β_sc m)) + B * (1 / (2 : ℝ)) ^ (m - j) / (t j : ℝ) ^ 2,
    fun j => C * (1 / ((b₀ + γ * (j : ℝ)) * Real.sqrt (b₀ + γ * (j : ℝ))) +
      2 / (γ * Real.sqrt (b₀ + γ * (j : ℝ)))) + 2 * B / (t j : ℝ) ^ 2,
    htmono, httop, hβ8, tendsto_violation_bound hγ C B httop, ?_⟩
  filter_upwards [hstep] with j hj
  refine ⟨fun m _ => ?_, fun M => ?_, hj⟩
  · have h1 : 0 ≤ C / (β_sc m * Real.sqrt (β_sc m)) :=
      div_nonneg hC (mul_pos (hβ0 m) (Real.sqrt_pos.mpr (hβ0 m))).le
    have h2 : 0 ≤ B * (1 / (2 : ℝ)) ^ (m - j) / (t j : ℝ) ^ 2 :=
      div_nonneg (mul_nonneg hB (by positivity)) (sq_nonneg _)
    exact add_nonneg h1 h2
  · have hs1 : ∑ m ∈ Finset.Ico j M, C / (β_sc m * Real.sqrt (β_sc m)) ≤
        C * (1 / ((b₀ + γ * (j : ℝ)) * Real.sqrt (b₀ + γ * (j : ℝ))) +
          2 / (γ * Real.sqrt (b₀ + γ * (j : ℝ)))) := by
      have e : ∀ m ∈ Finset.Ico j M, C / (β_sc m * Real.sqrt (β_sc m)) =
          C * (1 / (β_sc m * Real.sqrt (β_sc m))) := fun m _ => by rw [mul_one_div]
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_inv_three_halves_Ico_le hb₀ hγ hfloor j M) hC
    have hs2 : ∑ m ∈ Finset.Ico j M, B * (1 / (2 : ℝ)) ^ (m - j) / (t j : ℝ) ^ 2 ≤
        2 * B / (t j : ℝ) ^ 2 := by
      have e : ∀ m ∈ Finset.Ico j M, B * (1 / (2 : ℝ)) ^ (m - j) / (t j : ℝ) ^ 2 =
          B / (t j : ℝ) ^ 2 * (1 / (2 : ℝ)) ^ (m - j) := fun m _ => by ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left (sum_half_pow_Ico_le j M)
        (div_nonneg hB (sq_nonneg (t j : ℝ)))
      have e2 : B / (t j : ℝ) ^ 2 * 2 = 2 * B / (t j : ℝ) ^ 2 := by ring
      rw [e2] at h
      exact h
    rw [Finset.sum_add_distrib]
    exact add_le_add hs1 hs2

/-! ## The carry of SU(2) from that one inequality -/

/-- THE CARRY OF SU(2) FROM ONE INEQUALITY AT THE RUNGS BEYOND THE REACH. For SU(2) in the
fundamental representation with `c_R = 4`, along the schedule
`faithfulTwoLoopBetaSchedule F β_cross δβ` with `2 c_1 ≤ β_cross`, `-c_1 ≤ δβ m` and `δβ → 0`,
`c_1` the slope of one loop: if from a level `j` on the step of the two-point function at
every rung `m ≥ j` and every pair of the window of the level `j` that is not within the reach
of the law at the rung `m + 1` is at most `C / (β m sqrt (β m)) + B (1/2) ^ (m - j) / (t j)²`
times its size, the carry `TwoPointCarry` holds. -/
theorem su2_twoPointCarry_of_scaling_violation_steps_beyond_reach_twoLoop
    (F_sc : FaithfulGaugeCarrier G₂ 2) (hplaq : F_sc.wilsonPlaq = χ) (hcR : F_sc.c_R = 4)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    {t : ℕ → ℕ} {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (htmono : Monotone t) (httop : Tendsto t atTop atTop)
    (hβ8 : ∀ᶠ j in atTop,
      ((8 * t j : ℕ) : ℝ) ^ 300 ≤ faithfulTwoLoopBetaSchedule F_sc β_cross δβ j)
    (hstep : ∀ᶠ j in atTop, ∀ m, j ≤ m → ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
      ¬ PairInReach ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) (m + 1) x →
      |torusPair F_sc ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) (m + 1) x -
          torusPair F_sc ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) m x| ≤
        (C / (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m *
              Real.sqrt (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)) +
            B * (1 / (2 : ℝ)) ^ (m - j) / (t j : ℝ) ^ 2) *
          |torusPair F_sc ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) m x|) :
    TwoPointCarry F_sc ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F_sc β_cross δβ) := by
  have hcRpos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hc₁ : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope
    positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact su2_twoPointCarry_of_steps_beyond_reach_twoLoop F_sc hplaq hcR hℓ K hβc hδ_lo hδ_zero
    (twoPointStepsBeyondReach_of_scaling_violation hc₁ (mul_pos hc₁ hlog) hC hB htmono httop
      hβ8 (fun m => faithfulTwoLoopBetaSchedule_linear_floor F_sc hβc hδ_lo m) hstep)

end

end Aperanton.StepsOfTheTwoPointFunctionBeyondTheReachOfItsLawFromViolationsOfScaling4D
