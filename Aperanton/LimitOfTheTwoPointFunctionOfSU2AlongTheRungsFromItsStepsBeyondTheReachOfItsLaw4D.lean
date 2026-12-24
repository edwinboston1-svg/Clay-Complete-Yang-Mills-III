/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
import Aperanton.CarryOfTheTwoPointFunctionFromOneRungStepsWithViolationsOfScaling4D

/-!
# The limit of the two-point function of SU(2) along the rungs, from its steps beyond the reach
of its law

Namespace
`Aperanton.LimitOfTheTwoPointFunctionOfSU2AlongTheRungsFromItsStepsBeyondTheReachOfItsLaw4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The site two-point function `torusPair` of the rescaled cube field of Wilson's SU(2) law at the
levels of a schedule (root 2391), the reach `PairInReach` of the law of the pair (root 2439),
the steps beyond the reach `TwoPointStepsBeyondReach` and the comparison at every later level
`su2_carry_at_every_size_of_steps_beyond_reach` (the module of the carry from the steps beyond
the reach), and the bound `gronwall_steps` of a sequence with small relative steps (root 2435).

## What it proves

* `tendsto_of_summable_relative_steps`: a sequence whose step from an index on is at most
  `e m` times its size, with `e m ≥ 0` and bounded partial sums, has a limit.
  `abs_limit_sub_le`: a bound of all its later values against a number holds for the limit.
* `scaled_limit_near`: if `A S` is within `ε₁` of `L` and `G` is within `ε₂ |S|` of `S`, then
  `A G` is within `ε₂ (L + ε₁) + ε₁` of `L`.
* `eventually_levels_within_reach_few`, `eventually_exists_beyond_reach`: along the relation of
  one loop, from a level `j` on, a pair whose cells are at least two apart at the level `j` is
  within the reach `d` rungs on only if `d log 2 ≤ log (1 / a_j)`; so from some rung on it is
  beyond the reach at every rung.
* `su2_twoPoint_tendsto_of_steps_beyond_reach`: for SU(2) in the fundamental representation,
  along couplings with the relation of one loop, from the steps beyond the reach: for every
  `ε > 0`, from a level `j` on, at every pair of the window of the level `j` the two-point
  function `torusPair m x` HAS A LIMIT as `m → ∞`, over all the rungs, and the limit is within
  `ε |torusPair j x|` of `torusPair j x`.
* `su2_twoPoint_limit_law_of_steps_beyond_reach`: THE LIMIT OBEYS THE LAW OF THE PAIR: with `n`
  the gap of the cells at the level `j`, `|n|⁸ (β j)² (c_R (a j)⁴)² G` is within `ε` of
  `1 / (16 π⁴)`.
* `su2_exists_twoPoint_limit_of_steps_beyond_reach`: the same from the bundle
  `TwoPointStepsBeyondReach`, with its windows.

## The row

The carry `TwoPointCarry` compares the two-point function at a level with its values at all
later levels; it does not say that those values converge. The step over one rung with errors of
bounded sum says more: the values form a sequence with summable relative steps, which has a
limit. A pair of the window of a level is beyond the reach of the law at every rung from some
rung on, so there the step of the hypothesis `TwoPointStepsBeyondReach` is at hand at every
rung, and the limit exists at every pair of every window from a level on: no subsequence of the
rungs is taken. The limit is the two-point function of the continuum at that pair, and it
obeys the law of the pair with the coupling of the level of its window.

## The constant at the values the hypotheses force

For the law at the limit within `ε` the proof takes the law at the level `j` within `ε / 2` and
the limit within `ε₂ = min (ε, ε / (2 (L + ε / 2)))` times the size of the value at the level
`j`, `L = 1 / (16 π⁴)`: then `ε₂ (L + ε / 2) + ε / 2 ≤ ε`. The pair is beyond the reach from the
rung `j + D` on, `D` the first integer above `log (1 / a_j) / log 2`.

## The controls

A sequence with steps `1 / m` times its size and positive values grows without bound: the
partial sums of the errors are not bounded, and the first statement does not apply. With the
errors zero the sequence is constant from the index on and the limit is that value. The limit
is taken at one pair; no statement is made on the dependence of the limit on the pair.

## The field it works towards

The two-point function of the continuum at short distance, for SU(2): from the step over one
rung at the rungs beyond the reach of the law of the pair, with errors whose sums above a level
tend to zero, it exists as the limit over all the rungs at every pair of the windows, and it
obeys the law of the pair with the constant `1 / (16 π⁴)`. That step is the hypothesis of the
statements of this module.
-/

set_option autoImplicit false

namespace Aperanton.LimitOfTheTwoPointFunctionOfSU2AlongTheRungsFromItsStepsBeyondTheReachOfItsLaw4D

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
open Aperanton.CarryOfTheTwoPointFunctionFromOneRungStepsWithViolationsOfScaling4D (gronwall_steps)
open scoped Real

noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

/-! ## A sequence with summable relative steps converges -/

/-- A SEQUENCE WITH SUMMABLE RELATIVE STEPS CONVERGES. If from an index `j₀` on the step of a
sequence is at most `e m` times its size, with `e m ≥ 0` and the partial sums of `e` from `j₀`
at most `σ`, the sequence has a limit. -/
theorem tendsto_of_summable_relative_steps {u e : ℕ → ℝ} {σ : ℝ} {j₀ : ℕ}
    (he : ∀ m, j₀ ≤ m → 0 ≤ e m) (hσ : ∀ M, ∑ m ∈ Finset.Ico j₀ M, e m ≤ σ)
    (hstep : ∀ m, j₀ ≤ m → |u (m + 1) - u m| ≤ e m * |u m|) :
    ∃ G : ℝ, Tendsto u atTop (𝓝 G) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.exp σ * |u j₀| := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg (Real.exp_pos σ).le (abs_nonneg _)
  have hbd : ∀ m, j₀ ≤ m → |u m| ≤ B := by
    intro m hm
    have h := (gronwall_steps he hstep m hm).1
    have h2 : Real.exp (∑ i ∈ Finset.Ico j₀ m, e i) ≤ Real.exp σ :=
      Real.exp_le_exp.mpr (hσ m)
    rw [hB]
    exact h.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  have hd : ∀ n : ℕ, dist (u (n + j₀)) (u (n.succ + j₀)) ≤ B * e (n + j₀) := by
    intro n
    have hn : j₀ ≤ n + j₀ := Nat.le_add_left j₀ n
    have h1 := hstep (n + j₀) hn
    have h2 := mul_le_mul_of_nonneg_left (hbd (n + j₀) hn) (he (n + j₀) hn)
    have e1 : n.succ + j₀ = n + j₀ + 1 := by omega
    rw [Real.dist_eq, abs_sub_comm, e1]
    linarith only [h1, h2]
  have hsum : Summable (fun n : ℕ => B * e (n + j₀)) := by
    refine summable_of_sum_range_le (c := B * σ)
      (fun n => mul_nonneg hB0 (he (n + j₀) (Nat.le_add_left j₀ n))) fun n => ?_
    have h3 : ∑ i ∈ Finset.range n, B * e (i + j₀) =
        B * ∑ m ∈ Finset.Ico j₀ (j₀ + n), e m := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm]
    have h4 : B * ∑ m ∈ Finset.Ico j₀ (j₀ + n), e m ≤ B * σ :=
      mul_le_mul_of_nonneg_left (hσ (j₀ + n)) hB0
    exact h3.trans_le h4
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable (f := fun n : ℕ => u (n + j₀))
      (fun n : ℕ => B * e (n + j₀)) hd hsum)
  exact ⟨G, (tendsto_add_atTop_iff_nat j₀).mp hG⟩

/-- A bound that all the values of a sequence from an index on have against a number holds for
its limit. -/
theorem abs_limit_sub_le {u : ℕ → ℝ} {G c B : ℝ} {j : ℕ} (hG : Tendsto u atTop (𝓝 G))
    (h : ∀ m, j ≤ m → |u m - c| ≤ B) : |G - c| ≤ B := by
  have h1 : Tendsto (fun m => |u m - c|) atTop (𝓝 |G - c|) := (hG.sub_const c).abs
  exact le_of_tendsto h1 (Filter.eventually_atTop.mpr ⟨j, h⟩)

/-! ## The reading of a law at a limit -/

/-- If `A S` is within `ε₁` of `L ≥ 0` and `G` is within `ε₂` times the size of `S` of `S`, with
`A ≥ 0`, then `A G` is within `ε₂ (L + ε₁) + ε₁` of `L`. -/
theorem scaled_limit_near {A S G L ε₁ ε₂ : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hε₂ : 0 ≤ ε₂)
    (h1 : |A * S - L| ≤ ε₁) (h2 : |G - S| ≤ ε₂ * |S|) :
    |A * G - L| ≤ ε₂ * (L + ε₁) + ε₁ := by
  have hAS : |A * S| ≤ L + ε₁ := by
    have h := abs_sub_abs_le_abs_sub (A * S) L
    rw [abs_of_nonneg hL] at h
    linarith only [h, h1]
  have h3 : |A * G - A * S| ≤ ε₂ * (L + ε₁) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hA]
    have h4 := mul_le_mul_of_nonneg_left h2 hA
    have h5 : A * (ε₂ * |S|) = ε₂ * |A * S| := by
      rw [abs_mul, abs_of_nonneg hA]
      ring
    have h6 := mul_le_mul_of_nonneg_left hAS hε₂
    linarith only [h4, h5, h6]
  have h7 := abs_sub_le (A * G) (A * S) L
  linarith only [h7, h3, h1]

/-! ## Within the reach the levels are few; beyond a rung the pair is beyond the reach -/

/-- WITHIN THE REACH THE LEVELS ARE FEW. Along spacings that halve and tend to zero and couplings
with the relation of one loop: from a level `j` on, if a pair whose cells are at least two apart
at the level `j` has cells `n` apart at the level `j + d` with `|n| ^ 300 ≤ β (j + d)`, then
`d log 2 ≤ log (1 / a j)`. -/
theorem eventually_levels_within_reach_few {a β : ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (ha : ∀ j, 0 < a j) (hhalf : ∀ j, a (j + 1) = a j / 2) (ha0 : Tendsto a atTop (𝓝 0))
    (hAF : Tendsto (fun j => Real.log (1 / a j) / β j) atTop (𝓝 (1 / c₁))) :
    ∀ᶠ j in atTop, ∀ d : ℕ, ∀ x : SpacetimeN 2,
      2 ≤ infNormZ4 (cellGap (a j) x) →
      (infNormZ4 (cellGap (a (j + d)) x) : ℝ) ^ 300 ≤ β (j + d) →
        (d : ℝ) * Real.log 2 ≤ Real.log (1 / a j) := by
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ, C₀ = 2 * c₁ := ⟨_, rfl⟩
  have hC₀ : 0 < C₀ := by
    rw [hC₀def]
    linarith only [hc₁]
  have hℓ := tendsto_log_inv_spacing ha ha0
  have hbig := hℓ.eventually_ge_atTop (C₀ * 2)
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
    ((eventually_coupling_between hc₁ ha ha0 hAF one_pos).and hbig)
  refine Filter.eventually_atTop.mpr ⟨J, ?_⟩
  intro j hj d x h2 hreach
  obtain ⟨_, hLbig⟩ := hJ j hj
  obtain ⟨⟨_, _, _, hd2⟩, _⟩ := hJ (j + d) (hj.trans (Nat.le_add_right j d))
  have hLd := log_inv_spacing_add ha hhalf j d
  rw [hLd] at hd2
  have hg := two_pow_le_infNormZ4_cellGap hhalf h2 d
  have hβ' : β (j + d) ≤ C₀ * (Real.log (1 / a j) + (d : ℝ) * Real.log 2) := by
    rw [hC₀def]
    linarith only [hd2]
  have hLbig' : C₀ * (1 + 1) ≤ (1 : ℝ) ^ 2 * Real.log (1 / a j) := by
    rw [one_pow, one_mul]
    linarith only [hLbig]
  have h := level_gap_small_of_reach hC₀ one_pos hLbig' hg hreach hβ'
  linarith only [h]

/-- BEYOND A RUNG THE PAIR IS BEYOND THE REACH. Along couplings with the relation of one loop:
from a level `j` on, for every pair whose cells are at least two apart at the level `j` there is
a rung `j₀ ≥ j` such that at every rung `m ≥ j₀` the pair is not within the reach at the rung
`m + 1`. -/
theorem eventually_exists_beyond_reach {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / c₁))) :
    ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
      2 ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
        ∃ j₀ : ℕ, j ≤ j₀ ∧ ∀ m, j₀ ≤ m → ¬ PairInReach ℓ_conf M₁ K β_sc (m + 1) x := by
  obtain ⟨hapos, _, hahalf, ha0⟩ :=
    twoLoopSpacing_properties hℓ (Nat.pos_of_ne_zero (NeZero.ne M₁))
  filter_upwards [eventually_levels_within_reach_few hc₁ hapos hahalf ha0 hAF] with j hj x h2
  obtain ⟨D, hD⟩ := exists_nat_gt (Real.log (1 / twoLoopSpacing ℓ_conf M₁ j) / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨j + D, Nat.le_add_right j D, fun m hm hP => ?_⟩
  have hjm : j ≤ m + 1 := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjm
  unfold PairInReach at hP
  rw [hd] at hP
  have h := hj d x h2 hP.1
  have hDd : (D : ℝ) < (d : ℝ) := by
    have h3 : D < d := by omega
    exact_mod_cast h3
  have h4 := (div_lt_iff₀ hlog2).mp (hD.trans hDd)
  linarith only [h, h4]

/-! ## The limit of the two-point function of SU(2) along the rungs -/

/-- THE LIMIT ALONG THE RUNGS, FROM THE STEPS BEYOND THE REACH. For SU(2) in the fundamental
representation, along couplings with the relation of one loop, windows `t j → ∞` with
`(8 t j) ^ 300 ≤ β j` from a level on, and steps over one rung at the rungs beyond the reach of
the law with errors whose sums from the level `j` are at most `σ j → 0`: for every `ε > 0`, from
a level `j` on, at every pair of the window of the level `j` the two-point function has a limit
along the rungs, and the limit is within `ε` times the size of the value at the level `j` of
that value. -/
theorem su2_twoPoint_tendsto_of_steps_beyond_reach (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    {t : ℕ → ℕ} {e : ℕ → ℕ → ℝ} {σ : ℕ → ℝ} (httop : Tendsto t atTop atTop)
    (hβ8 : ∀ᶠ j in atTop, ((8 * t j : ℕ) : ℝ) ^ 300 ≤ β_sc j)
    (hσ0 : Tendsto σ atTop (𝓝 0))
    (hstep : ∀ᶠ j in atTop, (∀ m, j ≤ m → 0 ≤ e j m) ∧
      (∀ M, ∑ m ∈ Finset.Ico j M, e j m ≤ σ j) ∧
      ∀ m, j ≤ m → ∀ x : SpacetimeN 2,
        t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
        infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
        ¬ PairInReach ℓ_conf M₁ K β_sc (m + 1) x →
        |torusPair F_sc ℓ_conf M₁ K β_sc (m + 1) x - torusPair F_sc ℓ_conf M₁ K β_sc m x| ≤
          e j m * |torusPair F_sc ℓ_conf M₁ K β_sc m x|) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
        ∃ G : ℝ, Tendsto (fun m => torusPair F_sc ℓ_conf M₁ K β_sc m x) atTop (𝓝 G) ∧
          |G - torusPair F_sc ℓ_conf M₁ K β_sc j x| ≤
            ε * |torusPair F_sc ℓ_conf M₁ K β_sc j x| := by
  intro ε hε
  have hc₁ : (0 : ℝ) < 11 / (24 * π ^ 2) * 4 := by positivity
  filter_upwards [su2_carry_at_every_size_of_steps_beyond_reach F_sc hplaq hℓ K hAF httop hβ8
      hσ0 hstep ε hε, hstep, eventually_exists_beyond_reach hℓ K hc₁ hAF,
    httop.eventually_ge_atTop 2] with j hcar hs hbr ht2 x hw1 hw2
  obtain ⟨he, hsum, hst⟩ := hs
  obtain ⟨j₀, hj₀, hbeyond⟩ := hbr x (ht2.trans hw1)
  have he' : ∀ m, j₀ ≤ m → 0 ≤ e j m := fun m hm => he m (hj₀.trans hm)
  have hsum' : ∀ M, ∑ m ∈ Finset.Ico j₀ M, e j m ≤ σ j := by
    intro M
    have hsub : Finset.Ico j₀ M ⊆ Finset.Ico j M := Finset.Ico_subset_Ico_left hj₀
    have hle : ∑ m ∈ Finset.Ico j₀ M, e j m ≤ ∑ m ∈ Finset.Ico j M, e j m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i hi _ => he i (Finset.mem_Ico.mp hi).1)
    exact hle.trans (hsum M)
  have hst' : ∀ m, j₀ ≤ m →
      |torusPair F_sc ℓ_conf M₁ K β_sc (m + 1) x - torusPair F_sc ℓ_conf M₁ K β_sc m x| ≤
        e j m * |torusPair F_sc ℓ_conf M₁ K β_sc m x| :=
    fun m hm => hst m (hj₀.trans hm) x hw1 hw2 (hbeyond m hm)
  obtain ⟨G, hG⟩ := tendsto_of_summable_relative_steps
    (u := fun m => torusPair F_sc ℓ_conf M₁ K β_sc m x) (e := e j) he' hsum' hst'
  exact ⟨G, hG, abs_limit_sub_le hG (fun m hm => hcar m hm x hw1 hw2)⟩

/-- THE LIMIT OBEYS THE LAW OF THE PAIR. Under the hypotheses of
`su2_twoPoint_tendsto_of_steps_beyond_reach`: for every `ε > 0`, from a level `j` on, at every
pair of the window of the level `j` the two-point function has a limit `G` along the rungs,
within `ε` times the size of its value at the level `j` of that value, and the law of the pair
at the level `j` holds for the limit: `|n|⁸ (β j)² (c_R (a j)⁴)² G` is within `ε` of
`1 / (16 π⁴)`. -/
theorem su2_twoPoint_limit_law_of_steps_beyond_reach (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    {t : ℕ → ℕ} {e : ℕ → ℕ → ℝ} {σ : ℕ → ℝ} (httop : Tendsto t atTop atTop)
    (hβ8 : ∀ᶠ j in atTop, ((8 * t j : ℕ) : ℝ) ^ 300 ≤ β_sc j)
    (hσ0 : Tendsto σ atTop (𝓝 0))
    (hstep : ∀ᶠ j in atTop, (∀ m, j ≤ m → 0 ≤ e j m) ∧
      (∀ M, ∑ m ∈ Finset.Ico j M, e j m ≤ σ j) ∧
      ∀ m, j ≤ m → ∀ x : SpacetimeN 2,
        t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
        infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
        ¬ PairInReach ℓ_conf M₁ K β_sc (m + 1) x →
        |torusPair F_sc ℓ_conf M₁ K β_sc (m + 1) x - torusPair F_sc ℓ_conf M₁ K β_sc m x| ≤
          e j m * |torusPair F_sc ℓ_conf M₁ K β_sc m x|) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
        ∃ G : ℝ, Tendsto (fun m => torusPair F_sc ℓ_conf M₁ K β_sc m x) atTop (𝓝 G) ∧
          |G - torusPair F_sc ℓ_conf M₁ K β_sc j x| ≤
            ε * |torusPair F_sc ℓ_conf M₁ K β_sc j x| ∧
          |normSq (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) ^ 4 *
              (β_sc j ^ 2 * ((F_sc.c_R * twoLoopSpacing ℓ_conf M₁ j ^ 4) ^ 2 * G)) -
            1 / (16 * π ^ 4)| ≤ ε := by
  intro ε hε
  have hc₁ : (0 : ℝ) < 11 / (24 * π ^ 2) * 4 := by positivity
  have hL : (0 : ℝ) < 1 / (16 * π ^ 4) := by positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 1 / (16 * π ^ 4) + ε / 2 := ⟨_, rfl⟩
  have hP0 : 0 < P := by
    rw [hP]
    linarith only [hL, hε]
  have hden : 0 < 2 * P := by linarith only [hP0]
  obtain ⟨ε₂, hε₂def⟩ : ∃ ε₂ : ℝ, ε₂ = min ε (ε / (2 * P)) := ⟨_, rfl⟩
  have hε₂0 : 0 < ε₂ := by
    rw [hε₂def]
    exact lt_min hε (div_pos hε hden)
  have hε₂ε : ε₂ ≤ ε := by
    rw [hε₂def]
    exact min_le_left _ _
  have hε₂b : ε₂ * (1 / (16 * π ^ 4) + ε / 2) ≤ ε / 2 := by
    have h1 : ε₂ ≤ ε / (2 * P) := by
      rw [hε₂def]
      exact min_le_right _ _
    have h2 := (le_div_iff₀ hden).mp h1
    rw [← hP]
    linarith only [h2]
  obtain ⟨T₀, hT₀⟩ :=
    su2_law_within_reach F_sc hplaq hℓ (M₁ := M₁) K β_sc (ε / 2) (half_pos hε)
  have hreach0 := window_within_reach hℓ K hc₁ hAF httop hβ8
  filter_upwards [su2_twoPoint_tendsto_of_steps_beyond_reach F_sc hplaq hℓ K hAF httop hβ8 hσ0
      hstep ε₂ hε₂0, hT₀, hreach0, httop.eventually_ge_atTop T₀] with j hlim hlaw hr ht x hw1 hw2
  obtain ⟨G, hG, hclose⟩ := hlim x hw1 hw2
  have hlawx := hlaw x (ht.trans hw1) (hr x hw2)
  refine ⟨G, hG, hclose.trans (mul_le_mul_of_nonneg_right hε₂ε (abs_nonneg _)), ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = normSq (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) ^ 4 *
      (β_sc j ^ 2 * (F_sc.c_R * twoLoopSpacing ℓ_conf M₁ j ^ 4) ^ 2) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  have e1 : ∀ S : ℝ, normSq (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) ^ 4 *
      (β_sc j ^ 2 * ((F_sc.c_R * twoLoopSpacing ℓ_conf M₁ j ^ 4) ^ 2 * S)) = A * S := by
    intro S
    rw [hA]
    ring
  rw [e1] at hlawx ⊢
  have h := scaled_limit_near hA0 hL.le hε₂0.le hlawx hclose
  linarith only [h, hε₂b]

/-- THE LIMIT OF THE TWO-POINT FUNCTION OF SU(2) FROM THE STEPS BEYOND THE REACH. For SU(2) in
the fundamental representation, along couplings with the relation of one loop:
`TwoPointStepsBeyondReach` gives windows `t j`, monotone and unbounded, such that for every
`ε > 0`, from a level `j` on, at every pair of the window of the level `j`, the two-point
function has a limit along ALL the rungs, the limit is within `ε` times the size of its value
at the level `j` of that value, and the limit obeys the law of the pair at the level `j` with
the constant `1 / (16 π⁴)` within `ε`. -/
theorem su2_exists_twoPoint_limit_of_steps_beyond_reach (F_sc : FaithfulGaugeCarrier G₂ 2)
    (hplaq : F_sc.wilsonPlaq = χ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) {β_sc : ℕ → ℝ}
    (hAF : Tendsto (fun m => Real.log (1 / twoLoopSpacing ℓ_conf M₁ m) / β_sc m) atTop
      (𝓝 (1 / (11 / (24 * π ^ 2) * 4))))
    (h : TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K β_sc) :
    ∃ t : ℕ → ℕ, Monotone t ∧ Tendsto t atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : SpacetimeN 2,
        t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
        infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
          ∃ G : ℝ, Tendsto (fun m => torusPair F_sc ℓ_conf M₁ K β_sc m x) atTop (𝓝 G) ∧
            |G - torusPair F_sc ℓ_conf M₁ K β_sc j x| ≤
              ε * |torusPair F_sc ℓ_conf M₁ K β_sc j x| ∧
            |normSq (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) ^ 4 *
                (β_sc j ^ 2 * ((F_sc.c_R * twoLoopSpacing ℓ_conf M₁ j ^ 4) ^ 2 * G)) -
              1 / (16 * π ^ 4)| ≤ ε := by
  obtain ⟨t, e, σ, htmono, httop, hβ8, hσ0, hstep⟩ := h
  exact ⟨t, htmono, httop,
    su2_twoPoint_limit_law_of_steps_beyond_reach F_sc hplaq hℓ K hAF httop hβ8 hσ0 hstep⟩

end

end Aperanton.LimitOfTheTwoPointFunctionOfSU2AlongTheRungsFromItsStepsBeyondTheReachOfItsLaw4D
