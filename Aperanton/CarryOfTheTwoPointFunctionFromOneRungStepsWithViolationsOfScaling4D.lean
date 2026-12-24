/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
import Aperanton.ColdSequenceFromAStepWithViolationsOfScalingOfThePowerThreeHalvesOfTheCoupling4D

/-!
# The carry of the two-point function from one-rung steps with violations of scaling

Namespace
`Aperanton.CarryOfTheTwoPointFunctionFromOneRungStepsWithViolationsOfScaling4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

Any sequence of real functions `S m` on a set; the site two-point function `torusPair` of the
rescaled cube field at the rungs of a schedule and its carry `TwoPointCarry` (root 2391); the
two-loop schedule `faithfulTwoLoopBetaSchedule` with its linear floor; the sum of the inverse
powers three halves over a ladder of root 2092.

## What it proves

* `gronwall_steps`: for real sequences `u`, `e` with `e m ≥ 0` and
  `|u (m + 1) - u m| ≤ e m |u m|` from an index `j` on, at every `M ≥ j`:
  `|u M| ≤ exp (∑_{j ≤ m < M} e m) |u j|` and `|u M - u j| ≤ (exp (∑_{j ≤ m < M} e m) - 1) |u j|`.
* `carry_of_steps`: for functions `S m`, a set `W` of their arguments and an index `j`: if at
  every `m ≥ j` and every `x` of `W`, `|S (m + 1) x - S m x| ≤ e m |S m x|` with `e m ≥ 0`, and
  the partial sums of `e` from `j` are at most `σ`, then at every `m ≥ j` and every `x` of `W`:
  `|S m x - S j x| ≤ (exp σ - 1) |S j x|`.
* `TwoPointRungSteps F ℓ M₁ K β`, THE STEPS OVER SINGLE RUNGS: there are windows `t j`, monotone
  and unbounded, with `(t j)³⁰⁰ ≤ β j` from a level on, errors `e j m` and bounds `σ j → 0` such
  that from a level `j` on: `e j m ≥ 0` for `m ≥ j`, the partial sums of `e j` from `j` are at
  most `σ j`, and at every `m ≥ j` and every pair `x` whose cells are in the window of the
  level `j`: `|torusPair (m + 1) x - torusPair m x| ≤ e j m |torusPair m x|`.
* `twoPointCarry_of_rungSteps`: THE CARRY FROM THE STEPS. `TwoPointRungSteps` gives
  `TwoPointCarry`, with the errors `η j = exp (σ j) - 1`.
* `sum_half_pow_Ico_le`, `sum_inv_three_halves_Ico_le`: every partial sum of `(1/2) ^ (m - j)`
  from `j` is at most `2`; with a linear floor `b₀ + γ m ≤ β m`, every partial sum of
  `1 / (β m sqrt (β m))` from `j` is at most `1 / (y sqrt y) + 2 / (γ sqrt y)`, `y = b₀ + γ j`.
* `twoPointRungSteps_of_scaling_violation`: THE STEPS FROM VIOLATIONS OF SCALING. If the
  couplings have a linear floor `b₀ + γ m ≤ β m` with `b₀ > 0`, `γ > 0`, and from a level `j`
  on, at every rung `m ≥ j` and every pair of the window of the level `j`,
  `|torusPair (m + 1) x - torusPair m x| ≤
  (C / (β m sqrt (β m)) + B (1/2) ^ (m - j) / (t j)²) |torusPair m x|`,
  then `TwoPointRungSteps` holds.
* `twoPointCarry_of_scaling_violation_steps_twoLoop`: THE CARRY ALONG A TWO-LOOP SCHEDULE FROM
  ONE-RUNG STEPS WITH VIOLATIONS OF SCALING. Along `faithfulTwoLoopBetaSchedule F β_cross δβ`
  with `2 c_1 ≤ β_cross` and `-c_1 ≤ δβ`, steps with that error at every rung give
  `TwoPointCarry`.
* `axisVec`, `infNormZ4_axisVec`, `normSq_axisVec`, `axisPair`, `cellGap_axisPair`: the lattice
  vector `(N, 0, 0, 0)`, its largest coordinate `N` and its square norm `N²`; the pair of the
  origin and of the point `(k b, 0, 0, 0)`, whose cells at the spacing `a` with `b = 2 ^ p a` are
  `(k 2 ^ p, 0, 0, 0)` apart.
* `no_carry_of_law_at_every_distance`: THE CONTROL. For functions `S m` of a pair of points,
  spacings that halve, positive couplings that tend to infinity and unbounded windows
  `t j ≥ 1`: if the law of the pair, in the words of root 2408, holds with ONE constant
  `Lc > 0` at EVERY lattice distance from a threshold on, at every level, then the carry of
  root 2408 FAILS.

## The two terms of the error

The first term, `C / (β m sqrt (β m))`, is a violation of scaling of the power three halves of
the coupling of the rung: the power of the step of the cold sequence in root 2092
(`coldSequence_of_threeHalvesScalingViolation`). The second term, `B (1/2) ^ (m - j) / (t j)²`,
admits an error of the lattice at the rung `m`: the cells of a pair of the window of the level
`j` are about `2 ^ (m - j) t j` apart at the rung `m`, and an error of the inverse square of
that distance is `4 ^ (j - m) / (t j)²`, which the term admits with room.

## The constant at the values the hypotheses force

With the floor `b₀ + γ m ≤ β m` and `y = b₀ + γ j`, the bound of the level `j` is
`σ j = C (1 / (y sqrt y) + 2 / (γ sqrt y)) + 2 B / (t j)²` and the error of the carry is
`exp (σ j) - 1`. Along the two-loop schedule of SU(2), `b₀ = c_1 = 11 / (6 π²)`, about `0.1858`,
and `γ = c_1 log 2`, about `0.1288`: at a level with `y = 10000`, `C = 1`, `B = 1` and
`t j = 10` the bound is `σ j = 0.000001 + 0.1553 + 0.02`, and the error of the carry is `0.192`;
its largest term falls like the inverse square root of the level.

## The controls

With `e = 0` the statement of `carry_of_steps` says that `S m x` does not depend on `m` from
`j` on. For `S m x = m` at one point, `|S (m + 1) x - S m x| = (1 / m) |S m x|`: the partial
sums of `1 / m` are not bounded, and `S m x / S j x = m / j` is not bounded: the bound on the
partial sums cannot be dropped. An error `C / β m` at every rung along a schedule with a linear
floor has partial sums of the order of the logarithm of the number of rungs, and
`twoPointRungSteps_of_scaling_violation` does not take it: the step of the coupling of the
schedule has to hold the first order of the step of the two-point function.

A pair that keeps its law with one constant at every lattice distance has no carry
(`no_carry_of_law_at_every_distance`): at a fixed pair of points its reading at the level `m`
is the constant over `(β m)²` times a factor that the level does not move, so it tends to zero,
while the carry holds it within a fraction of the reading at the level `j`. The carry is
refuted there at the fraction `1/2`, with the law taken within `Lc / 2`: at a level `m` with
`β m ≥ 3 β j` the law reads at most `(3/2) Lc` and the carry forces at least `(9/4) Lc`. For
Wilson's weight of SU(2) the law is a theorem in the window `t ≤ |n| ≤ 8 t - 1` with
`t³⁰⁰ ≤ β` (root 2354) and not at every distance: beyond the window the pair of a theory with
the carry reads above the law of its own level, by the square of the ratio of the couplings of
the two levels.

## The field it works towards

The carry `TwoPointCarry` of root 2391, from which roots 2391 and 2408 conclude the two-point
clause of `CoverSpanningCutSetLayer2AHyp` (root 626; the premise `h2A` of the end theorem of
root 1594): the carry is here FROM the step of Wilson's two-point function of the cube field
over ONE rung (the spacing halved, the coupling moved one step of the schedule), at a pair at a
fixed place, with a violation of scaling of the power three halves. It is the statement for
the two-point function that root 2092 takes for the cold sequence: one step, with summable
violations of scaling.
-/

set_option autoImplicit false

namespace Aperanton.CarryOfTheTwoPointFunctionFromOneRungStepsWithViolationsOfScaling4D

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
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
open Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D
  (faithfulTwoLoopBetaSchedule_linear_floor)
open Aperanton.ColdSequenceFromAStepWithViolationsOfScalingOfThePowerThreeHalvesOfTheCoupling4D
  (sum_inv_three_halves_ladder_le)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D (normSq)
open scoped Real

noncomputable section

/-! ## Steps of a sequence -/

/-- A sequence whose steps are small against its size: its size and its displacement from an
index `j` on, by the exponential of the partial sums of the errors. -/
theorem gronwall_steps {u e : ℕ → ℝ} {j : ℕ} (he : ∀ m, j ≤ m → 0 ≤ e m)
    (hstep : ∀ m, j ≤ m → |u (m + 1) - u m| ≤ e m * |u m|) (M : ℕ) (hM : j ≤ M) :
    |u M| ≤ Real.exp (∑ m ∈ Finset.Ico j M, e m) * |u j| ∧
      |u M - u j| ≤ (Real.exp (∑ m ∈ Finset.Ico j M, e m) - 1) * |u j| := by
  induction M, hM using Nat.le_induction with
  | base =>
    refine ⟨le_of_eq ?_, le_of_eq ?_⟩
    · rw [Finset.Ico_self, Finset.sum_empty, Real.exp_zero, one_mul]
    · rw [Finset.Ico_self, Finset.sum_empty, Real.exp_zero, sub_self, sub_self, zero_mul,
        abs_zero]
  | succ M hM ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Finset.sum_Ico_succ_top hM, Real.exp_add]
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (∑ m ∈ Finset.Ico j M, e m) := ⟨_, rfl⟩
    rw [← hE] at ih1 ih2 ⊢
    have hE0 : 0 < E := by
      rw [hE]
      exact Real.exp_pos _
    have h0 := he M hM
    have hs := hstep M hM
    have hexp : 1 + e M ≤ Real.exp (e M) := by
      have h := Real.add_one_le_exp (e M)
      linarith only [h]
    have huj : 0 ≤ |u j| := abs_nonneg _
    have h1 : e M * |u M| ≤ e M * (E * |u j|) := mul_le_mul_of_nonneg_left ih1 h0
    have hA : |u (M + 1)| ≤ |u M| + e M * |u M| := by
      have h := abs_sub_abs_le_abs_sub (u (M + 1)) (u M)
      linarith only [h, hs]
    have hB : |u (M + 1) - u j| ≤ e M * |u M| + |u M - u j| := by
      have h := abs_sub_le (u (M + 1)) (u M) (u j)
      linarith only [h, hs]
    have hkey : E * |u j| + e M * (E * |u j|) ≤ E * Real.exp (e M) * |u j| := by
      have h := mul_le_mul_of_nonneg_right hexp (mul_nonneg hE0.le huj)
      have e1 : (1 + e M) * (E * |u j|) = E * |u j| + e M * (E * |u j|) := by ring
      have e2 : Real.exp (e M) * (E * |u j|) = E * Real.exp (e M) * |u j| := by ring
      rw [e1, e2] at h
      exact h
    constructor
    · linarith only [hA, ih1, h1, hkey]
    · have e3 : (E * Real.exp (e M) - 1) * |u j| = E * Real.exp (e M) * |u j| - |u j| := by
        ring
      have e4 : (E - 1) * |u j| = E * |u j| - |u j| := by ring
      rw [e3]
      rw [e4] at ih2
      linarith only [hB, ih2, h1, hkey]

/-- THE CARRY OF A SEQUENCE OF FUNCTIONS FROM ITS STEPS. If from an index `j` on the step of
`S` at every point of a set is at most `e m` times its size, with `e m ≥ 0` and the partial
sums of `e` from `j` at most `σ`, then at every later index and every point of the set the
displacement of `S` from its value at `j` is at most `exp σ - 1` times the size of that
value. -/
theorem carry_of_steps {X : Type*} {S : ℕ → X → ℝ} {W : X → Prop} {e : ℕ → ℝ} {σ : ℝ} {j : ℕ}
    (he : ∀ m, j ≤ m → 0 ≤ e m) (hσ : ∀ M, ∑ m ∈ Finset.Ico j M, e m ≤ σ)
    (hstep : ∀ m, j ≤ m → ∀ x, W x → |S (m + 1) x - S m x| ≤ e m * |S m x|)
    (m : ℕ) (hm : j ≤ m) (x : X) (hx : W x) :
    |S m x - S j x| ≤ (Real.exp σ - 1) * |S j x| := by
  have hg := (gronwall_steps (u := fun i => S i x) (e := e) (j := j) he
    (fun i hi => hstep i hi x hx) m hm).2
  exact hg.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (Real.exp_le_exp.mpr (hσ m)) 1) (abs_nonneg _))

/-- The errors `exp (σ j) - 1` tend to zero with the bounds `σ j`. -/
theorem tendsto_exp_sub_one {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 0)) :
    Tendsto (fun j => Real.exp (σ j) - 1) atTop (𝓝 0) := by
  have h := ((Real.continuous_exp.tendsto 0).comp hσ).sub_const 1
  rw [Real.exp_zero, sub_self] at h
  exact h

/-! ## The steps of the two-point function over single rungs -/

/-- THE STEPS OF THE TWO-POINT FUNCTION OVER SINGLE RUNGS. There are window sizes `t j`,
monotone and unbounded, with `(t j)³⁰⁰ ≤ β j` from a level on, errors `e j m` and bounds
`σ j → 0`, such that from a level `j` on: `e j m ≥ 0` at `m ≥ j`, the partial sums of `e j` from
`j` are at most `σ j`, and at every rung `m ≥ j` and every pair whose cells are between `t j`
and `8 t j - 1` apart at the level `j`, the two-point function of the pair at the rung `m + 1`
is within `e j m` times the size of its value at the rung `m` of that value. -/
def TwoPointRungSteps {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (t : ℕ → ℕ) (e : ℕ → ℕ → ℝ) (σ : ℕ → ℝ), Monotone t ∧ Tendsto t atTop atTop ∧
    (∀ᶠ j in atTop, (t j : ℝ) ^ 300 ≤ β_sc j) ∧ Tendsto σ atTop (𝓝 0) ∧
    ∀ᶠ j in atTop, (∀ m, j ≤ m → 0 ≤ e j m) ∧
      (∀ M, ∑ m ∈ Finset.Ico j M, e j m ≤ σ j) ∧
      ∀ m, j ≤ m → ∀ x : SpacetimeN 2,
        t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
        infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
        |torusPair F ℓ_conf M₁ K β_sc (m + 1) x - torusPair F ℓ_conf M₁ K β_sc m x| ≤
          e j m * |torusPair F ℓ_conf M₁ K β_sc m x|

/-- THE CARRY FROM THE STEPS OVER SINGLE RUNGS. The steps `TwoPointRungSteps` give the carry
`TwoPointCarry`, with the errors `exp (σ j) - 1`. -/
theorem twoPointCarry_of_rungSteps {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} {F : FaithfulGaugeCarrier G d} {ℓ_conf : ℝ}
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (h : TwoPointRungSteps F ℓ_conf M₁ K β_sc) : TwoPointCarry F ℓ_conf M₁ K β_sc := by
  obtain ⟨t, e, σ, htmono, httop, hβt, hσ0, hstep⟩ := h
  refine ⟨t, fun j => Real.exp (σ j) - 1, htmono, httop, hβt, tendsto_exp_sub_one hσ0, ?_⟩
  filter_upwards [hstep] with j hj
  obtain ⟨he, hσ, hst⟩ := hj
  refine Filter.eventually_atTop.mpr ⟨j, fun m hm x hw1 hw2 => ?_⟩
  exact carry_of_steps (S := torusPair F ℓ_conf M₁ K β_sc)
    (W := fun y => t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) y) ∧
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) y) + 1 ≤ 8 * t j)
    (e := e j) (σ := σ j) he hσ (fun i hi y hy => hst i hi y hy.1 hy.2) m hm x ⟨hw1, hw2⟩

/-! ## Steps with violations of scaling -/

/-- The partial sums of the powers of one half from an index are at most `2`. -/
theorem sum_half_pow_Ico_le (j M : ℕ) :
    ∑ m ∈ Finset.Ico j M, (1 / (2 : ℝ)) ^ (m - j) ≤ 2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  have e : ∀ k ∈ Finset.range (M - j), (1 / (2 : ℝ)) ^ (j + k - j) = (1 / (2 : ℝ)) ^ k :=
    fun k _ => by rw [Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl e]
  exact sum_geometric_two_le _

/-- THE INVERSE POWERS THREE HALVES ALONG A LINEAR FLOOR, FROM AN INDEX: every partial sum of
`1 / (β m sqrt (β m))` from `j` is at most `1 / (y sqrt y) + 2 / (γ sqrt y)` with
`y = b₀ + γ j`. -/
theorem sum_inv_three_halves_Ico_le {β : ℕ → ℝ} {b₀ γ : ℝ} (hb₀ : 0 < b₀) (hγ : 0 < γ)
    (hfloor : ∀ m : ℕ, b₀ + γ * (m : ℝ) ≤ β m) (j M : ℕ) :
    ∑ m ∈ Finset.Ico j M, 1 / (β m * Real.sqrt (β m)) ≤
      1 / ((b₀ + γ * (j : ℝ)) * Real.sqrt (b₀ + γ * (j : ℝ))) +
        2 / (γ * Real.sqrt (b₀ + γ * (j : ℝ))) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hbase : 0 < b₀ + γ * (j : ℝ) := by positivity
  exact sum_inv_three_halves_ladder_le hbase hγ (fun k => β (j + k))
    (fun k => by
      have h := hfloor (j + k)
      have e : b₀ + γ * ((j + k : ℕ) : ℝ) = b₀ + γ * (j : ℝ) + (k : ℝ) * γ := by
        push_cast
        ring
      rw [e] at h
      exact h) (M - j)

/-- The bounds of the partial sums tend to zero. -/
theorem tendsto_violation_bound {b₀ γ : ℝ} (hγ : 0 < γ) (C B : ℝ) {t : ℕ → ℕ}
    (httop : Tendsto t atTop atTop) :
    Tendsto (fun j : ℕ =>
      C * (1 / ((b₀ + γ * (j : ℝ)) * Real.sqrt (b₀ + γ * (j : ℝ))) +
          2 / (γ * Real.sqrt (b₀ + γ * (j : ℝ)))) + 2 * B / (t j : ℝ) ^ 2) atTop (𝓝 0) := by
  have hy : Tendsto (fun j : ℕ => b₀ + γ * (j : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _
      ((tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop).const_mul_atTop hγ)
  have hsq : Tendsto (fun j : ℕ => Real.sqrt (b₀ + γ * (j : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hy
  have h1 : Tendsto (fun j : ℕ => 1 / ((b₀ + γ * (j : ℝ)) * Real.sqrt (b₀ + γ * (j : ℝ))))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hy.atTop_mul_atTop₀ hsq)
  have h2 : Tendsto (fun j : ℕ => 2 / (γ * Real.sqrt (b₀ + γ * (j : ℝ)))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hsq.const_mul_atTop hγ)
  have ht : Tendsto (fun j : ℕ => (t j : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop).comp httop
  have h3 : Tendsto (fun j : ℕ => 2 * B / (t j : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp ht)
  have h := ((h1.add h2).const_mul C).add h3
  have e0 : C * ((0 : ℝ) + 0) + 0 = 0 := by ring
  rw [e0] at h
  exact h

/-- THE STEPS FROM VIOLATIONS OF SCALING. If the couplings have a linear floor
`b₀ + γ m ≤ β m` with `b₀ > 0` and `γ > 0`, and from a level `j` on the step of the two-point
function at every rung `m ≥ j` and every pair of the window of the level `j` is at most
`C / (β m sqrt (β m)) + B (1/2) ^ (m - j) / (t j)²` times its size, then the steps
`TwoPointRungSteps` hold. -/
theorem twoPointRungSteps_of_scaling_violation {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} {F : FaithfulGaugeCarrier G d} {ℓ_conf : ℝ}
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ} {t : ℕ → ℕ} {b₀ γ C B : ℝ}
    (hb₀ : 0 < b₀) (hγ : 0 < γ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (htmono : Monotone t) (httop : Tendsto t atTop atTop)
    (hβt : ∀ᶠ j in atTop, (t j : ℝ) ^ 300 ≤ β_sc j)
    (hfloor : ∀ m : ℕ, b₀ + γ * (m : ℝ) ≤ β_sc m)
    (hstep : ∀ᶠ j in atTop, ∀ m, j ≤ m → ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
      |torusPair F ℓ_conf M₁ K β_sc (m + 1) x - torusPair F ℓ_conf M₁ K β_sc m x| ≤
        (C / (β_sc m * Real.sqrt (β_sc m)) + B * (1 / (2 : ℝ)) ^ (m - j) / (t j : ℝ) ^ 2) *
          |torusPair F ℓ_conf M₁ K β_sc m x|) :
    TwoPointRungSteps F ℓ_conf M₁ K β_sc := by
  have hβ0 : ∀ m : ℕ, 0 < β_sc m := fun m =>
    lt_of_lt_of_le (by positivity) (hfloor m)
  refine ⟨t,
    fun j m => C / (β_sc m * Real.sqrt (β_sc m)) + B * (1 / (2 : ℝ)) ^ (m - j) / (t j : ℝ) ^ 2,
    fun j => C * (1 / ((b₀ + γ * (j : ℝ)) * Real.sqrt (b₀ + γ * (j : ℝ))) +
      2 / (γ * Real.sqrt (b₀ + γ * (j : ℝ)))) + 2 * B / (t j : ℝ) ^ 2,
    htmono, httop, hβt, tendsto_violation_bound hγ C B httop, ?_⟩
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

/-- THE CARRY ALONG A TWO-LOOP SCHEDULE FROM ONE-RUNG STEPS WITH VIOLATIONS OF SCALING. Along
the schedule `faithfulTwoLoopBetaSchedule F β_cross δβ` with `2 c_1 ≤ β_cross` and
`-c_1 ≤ δβ m`, `c_1` the one-loop slope of `F`: if from a level `j` on the step of the two-point
function at every rung `m ≥ j` and every pair of the window of the level `j` is at most
`C / (β m sqrt (β m)) + B (1/2) ^ (m - j) / (t j)²` times its size, the carry `TwoPointCarry`
holds. -/
theorem twoPointCarry_of_scaling_violation_steps_twoLoop {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ m)
    {t : ℕ → ℕ} {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (htmono : Monotone t) (httop : Tendsto t atTop atTop)
    (hβt : ∀ᶠ j in atTop, (t j : ℝ) ^ 300 ≤ faithfulTwoLoopBetaSchedule F β_cross δβ j)
    (hstep : ∀ᶠ j in atTop, ∀ m, j ≤ m → ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) →
      infNormZ4 (cellGap (twoLoopSpacing ℓ_conf M₁ j) x) + 1 ≤ 8 * t j →
      |torusPair F ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F β_cross δβ) (m + 1) x -
          torusPair F ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F β_cross δβ) m x| ≤
        (C / (faithfulTwoLoopBetaSchedule F β_cross δβ m *
              Real.sqrt (faithfulTwoLoopBetaSchedule F β_cross δβ m)) +
            B * (1 / (2 : ℝ)) ^ (m - j) / (t j : ℝ) ^ 2) *
          |torusPair F ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F β_cross δβ) m x|) :
    TwoPointCarry F ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F β_cross δβ) := by
  have hcR : 0 < F.c_R := F.hc_R_pos
  have hc₁ : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope
    positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact twoPointCarry_of_rungSteps (twoPointRungSteps_of_scaling_violation hc₁
    (mul_pos hc₁ hlog) hC hB htmono httop hβt
    (fun m => faithfulTwoLoopBetaSchedule_linear_floor F hβc hδ_lo m) hstep)

/-! ## The lattice vector on the axis and the pair of points on the axis -/

/-- The lattice vector `(N, 0, 0, 0)`. -/
def axisVec (N : ℕ) : SiteZ4 := fun μ => if μ = 0 then (N : ℤ) else 0

/-- The largest coordinate of `(N, 0, 0, 0)` is `N`. -/
theorem infNormZ4_axisVec (N : ℕ) : infNormZ4 (axisVec N) = N := by
  apply le_antisymm
  · change (Finset.univ.sup fun μ : Fin 4 => (axisVec N μ).natAbs) ≤ N
    refine Finset.sup_le fun μ _ => ?_
    by_cases h : μ = 0
    · simp [axisVec, h]
    · simp [axisVec, h]
  · have h : (axisVec N 0).natAbs ≤ Finset.univ.sup fun μ : Fin 4 => (axisVec N μ).natAbs :=
      Finset.le_sup (f := fun μ : Fin 4 => (axisVec N μ).natAbs) (Finset.mem_univ (0 : Fin 4))
    have e : (axisVec N 0).natAbs = N := by simp [axisVec]
    rw [e] at h
    exact h

/-- The square norm of `(N, 0, 0, 0)` is `N²`. -/
theorem normSq_axisVec (N : ℕ) : normSq (axisVec N) = (N : ℝ) ^ 2 := by
  change ∑ μ : Fin 4, ((axisVec N μ : ℤ) : ℝ) ^ 2 = (N : ℝ) ^ 2
  rw [Fin.sum_univ_four]
  simp [axisVec]

/-- The pair of the origin and of the point `(k b, 0, 0, 0)`. -/
def axisPair (b : ℝ) (k : ℕ) : SpacetimeN 2 :=
  fun i μ => if i = 1 ∧ μ = 0 then (k : ℝ) * b else 0

/-- At the spacing `a`, the cells of the pair `axisPair (2 ^ p a) k` are `(k 2 ^ p, 0, 0, 0)`
apart. -/
theorem cellGap_axisPair {a : ℝ} (ha : 0 < a) (k p : ℕ) :
    cellGap a (axisPair ((2 : ℝ) ^ p * a) k) = axisVec (k * 2 ^ p) := by
  funext μ
  have ha' : a ≠ 0 := ha.ne'
  have h0 : cellIdx a 2 (axisPair ((2 : ℝ) ^ p * a) k) 0 μ = 0 := by
    have e : axisPair ((2 : ℝ) ^ p * a) k 0 μ = 0 :=
      ite_eq_right fun h => absurd h.1 (by decide)
    change ⌊axisPair ((2 : ℝ) ^ p * a) k 0 μ / a⌋ = 0
    rw [e, zero_div, Int.floor_zero]
  change cellIdx a 2 (axisPair ((2 : ℝ) ^ p * a) k) 1 μ -
    cellIdx a 2 (axisPair ((2 : ℝ) ^ p * a) k) 0 μ = axisVec (k * 2 ^ p) μ
  rw [h0, sub_zero]
  change ⌊axisPair ((2 : ℝ) ^ p * a) k 1 μ / a⌋ = axisVec (k * 2 ^ p) μ
  by_cases hμ : μ = 0
  · have e1 : axisPair ((2 : ℝ) ^ p * a) k 1 μ = (k : ℝ) * ((2 : ℝ) ^ p * a) :=
      ite_eq_left ⟨rfl, hμ⟩
    have e : axisPair ((2 : ℝ) ^ p * a) k 1 μ / a = ((k * 2 ^ p : ℕ) : ℝ) := by
      rw [e1, mul_div_assoc, mul_div_assoc, div_self ha', mul_one,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [e, Int.floor_natCast]
    exact (ite_eq_left hμ).symm
  · have e : axisPair ((2 : ℝ) ^ p * a) k 1 μ = 0 :=
      ite_eq_right fun h => hμ h.2
    rw [e, zero_div, Int.floor_zero]
    exact (ite_eq_right hμ).symm

/-! ## The control: a law with one constant at every lattice distance excludes the carry -/

/-- THE LAW AT EVERY LATTICE DISTANCE EXCLUDES THE CARRY. For functions `S m` of a pair of
points, spacings that halve, positive couplings that tend to infinity and unbounded windows
`t j ≥ 1`: if the law of the pair holds with one constant `Lc > 0` at every lattice distance
from a threshold on, at every level, then the carry beyond the windows fails. -/
theorem no_carry_of_law_at_every_distance
    {a β : ℕ → ℝ} {t : ℕ → ℕ} {S : ℕ → SpacetimeN 2 → ℝ} {c Lc : ℝ}
    (hc : 0 < c) (hLc : 0 < Lc)
    (ha : ∀ j, 0 < a j) (hhalf : ∀ j, a (j + 1) = a j / 2)
    (hβpos : ∀ j, 0 < β j) (hβtop : Tendsto β atTop atTop)
    (ht1 : ∀ j, 1 ≤ t j) (httop : Tendsto t atTop atTop)
    (hfree : ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ (j : ℕ) (x : SpacetimeN 2),
      T ≤ infNormZ4 (cellGap (a j) x) →
        |normSq (cellGap (a j) x) ^ 4 * (β j ^ 2 * ((c * a j ^ 4) ^ 2 * S j x)) - Lc| ≤ ε) :
    ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ m in atTop, ∀ x : SpacetimeN 2,
      t j ≤ infNormZ4 (cellGap (a j) x) → infNormZ4 (cellGap (a j) x) + 1 ≤ 8 * t j →
        |S m x - S j x| ≤ ε * |S j x|) := by
  intro hcarry
  obtain ⟨T, hT⟩ := hfree (Lc / 2) (by positivity)
  have hev := hcarry (1 / 2) (by norm_num)
  have hTj : ∀ᶠ j in atTop, T ≤ t j := httop.eventually_ge_atTop T
  obtain ⟨j, hjc, hjT⟩ := (hev.and hTj).exists
  -- the pair of points and the spacings of the later levels
  obtain ⟨x, hx⟩ : ∃ x : SpacetimeN 2, x = axisPair (a j) (t j) := ⟨_, rfl⟩
  have hpow : ∀ p : ℕ, a j = (2 : ℝ) ^ p * a (j + p) := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
        have e : a (j + (p + 1)) = a (j + p) / 2 := hhalf (j + p)
        calc a j = (2 : ℝ) ^ p * a (j + p) := ih
          _ = (2 : ℝ) ^ (p + 1) * a (j + (p + 1)) := by
              rw [e, pow_succ]
              ring
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (t j : ℝ) ^ 8 * (c * a j ^ 4) ^ 2 := ⟨_, rfl⟩
  have hKpos : 0 < K := by
    have h1 : (0 : ℝ) < (t j : ℝ) ^ 8 := pow_pos (Nat.cast_pos.mpr (ht1 j)) 8
    have h2 : (0 : ℝ) < (c * a j ^ 4) ^ 2 := pow_pos (mul_pos hc (pow_pos (ha j) 4)) 2
    rw [hKdef]
    exact mul_pos h1 h2
  -- the geometry and the law at every later level
  have hgeo : ∀ p : ℕ, infNormZ4 (cellGap (a (j + p)) x) = t j * 2 ^ p ∧
      |K * β (j + p) ^ 2 * S (j + p) x - Lc| ≤ Lc / 2 := by
    intro p
    have hxp : x = axisPair ((2 : ℝ) ^ p * a (j + p)) (t j) := by
      rw [hx, ← hpow p]
    have hgap : cellGap (a (j + p)) x = axisVec (t j * 2 ^ p) := by
      rw [hxp]
      exact cellGap_axisPair (ha (j + p)) (t j) p
    have hinf : infNormZ4 (cellGap (a (j + p)) x) = t j * 2 ^ p := by
      rw [hgap]
      exact infNormZ4_axisVec _
    have hns : normSq (cellGap (a (j + p)) x) = ((t j * 2 ^ p : ℕ) : ℝ) ^ 2 := by
      rw [hgap]
      exact normSq_axisVec _
    have hTle : T ≤ infNormZ4 (cellGap (a (j + p)) x) := by
      rw [hinf]
      calc T ≤ t j := hjT
        _ = t j * 1 := (mul_one _).symm
        _ ≤ t j * 2 ^ p := Nat.mul_le_mul_left _ Nat.one_le_two_pow
    have h := hT (j + p) x hTle
    rw [hns] at h
    have e : (((t j * 2 ^ p : ℕ) : ℝ) ^ 2) ^ 4 *
        (β (j + p) ^ 2 * ((c * a (j + p) ^ 4) ^ 2 * S (j + p) x)) =
        K * β (j + p) ^ 2 * S (j + p) x := by
      rw [hKdef, hpow p]
      push_cast
      ring
    rw [e] at h
    exact ⟨hinf, h⟩
  -- the level j itself
  have hinfj : infNormZ4 (cellGap (a j) x) = t j := by
    have h := (hgeo 0).1
    rw [Nat.add_zero, pow_zero, mul_one] at h
    exact h
  have hbandj : |K * β j ^ 2 * S j x - Lc| ≤ Lc / 2 := by
    have h := (hgeo 0).2
    rw [Nat.add_zero] at h
    exact h
  have hSj : Lc / 2 ≤ K * β j ^ 2 * S j x := by
    have h := (abs_le.mp hbandj).1
    linarith
  have hKβ : 0 < K * β j ^ 2 := mul_pos hKpos (pow_pos (hβpos j) 2)
  have hSjpos : 0 < S j x := by
    by_contra hneg
    have hle : S j x ≤ 0 := not_lt.mp hneg
    nlinarith [mul_nonneg hKβ.le (neg_nonneg.mpr hle)]
  have hwin1 : t j ≤ infNormZ4 (cellGap (a j) x) := hinfj.ge
  have hwin2 : infNormZ4 (cellGap (a j) x) + 1 ≤ 8 * t j := by
    rw [hinfj]
    have h := ht1 j
    omega
  -- a late level with a large coupling
  have hβm : ∀ᶠ m in atTop, 3 * β j ≤ β m := hβtop.eventually_ge_atTop (3 * β j)
  have hmj : ∀ᶠ m in atTop, j ≤ m := eventually_ge_atTop j
  obtain ⟨m, hm1, hm2, hm3⟩ := (hjc.and (hβm.and hmj)).exists
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hm3
  have hcar := hm1 x hwin1 hwin2
  rw [abs_of_pos hSjpos] at hcar
  have hSm : S j x / 2 ≤ S (j + p) x := by
    have h := (abs_le.mp hcar).1
    linarith
  have hβsq : 9 * β j ^ 2 ≤ β (j + p) ^ 2 := by
    have h := pow_le_pow_left₀ (mul_pos (by norm_num : (0 : ℝ) < 3) (hβpos j)).le hm2 2
    have e : (3 * β j) ^ 2 = 9 * β j ^ 2 := by ring
    rw [e] at h
    exact h
  have hA : K * (9 * β j ^ 2) ≤ K * β (j + p) ^ 2 := mul_le_mul_of_nonneg_left hβsq hKpos.le
  have hB : K * (9 * β j ^ 2) * (S j x / 2) ≤ K * β (j + p) ^ 2 * S (j + p) x :=
    mul_le_mul hA hSm (by linarith) (mul_pos hKpos (pow_pos (hβpos (j + p)) 2)).le
  have hC : K * (9 * β j ^ 2) * (S j x / 2) = 9 / 2 * (K * β j ^ 2 * S j x) := by ring
  have hD := (abs_le.mp (hgeo p).2).2
  linarith


end

end Aperanton.CarryOfTheTwoPointFunctionFromOneRungStepsWithViolationsOfScaling4D
