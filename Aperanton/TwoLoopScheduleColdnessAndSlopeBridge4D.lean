/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverClusterDischarge4D
import Aperanton.SwapDefectLogSlope4D

/-!
# Faithful Two-Loop Schedule Coldness from Quantitative Sublevel Slopes and General Two-Loop
  Asymptotic Schedules (`Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D`)

Bridges `(UNB)` / `dyadicLastColdSchedule`
(`Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D`) and quantitative sublevel
slope bounds (`Aperanton.SwapDefectSublevelSlopeAll4D`, `Aperanton.SwapDefectLogSlope4D`) to the
cold-schedule premise `hcold_sc` of `IC-C4` (`Aperanton.IdentityCoverClusterDischarge4D`,
`spanningCutSet_clayComplete4D_of_simplyConnected_clusterFree`).

`W = 0`: exact shift reparametrization of the Caswell-Jones two-loop schedule, closed-endpoint
first-exit ODE comparison on compact coupling steps, and induction along dyadic box doublings.

## What this file proves

* `TSB1` (`faithfulTwoLoopStep`, `faithfulTwoLoopStep_eq`, `tendsto_faithfulTwoLoopStep`,
  `eventually_faithfulTwoLoopStep_pos`, `faithfulTwoLoopBetaSchedule_shift`,
  `faithfulTransmutedLambdaYM_shift`): exact dyadic increment of `faithfulTwoLoopBetaSchedule`,
  its positive limit `faithfulOneLoopSlope F * Real.log 2`, and exact shift invariance of
  `(dyadicConfBase, faithfulTwoLoopBetaSchedule, faithfulTransmutedLambdaYM)`.
* `TSB2` (`clayComplete4D_of_eventuallyCold_twoLoop`): tail coldness (`∀ᶠ m in atTop`) on
  `faithfulTwoLoopBetaSchedule` already suffices for `IC-C4` via dyadic base shift.
* `TSB3` (`faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold`,
  `clayComplete4D_of_coldTwoLoopAsymptotic_schedule`,
  `clayComplete4D_of_lastCold_twoLoopAsymptotics`): ANY bare coupling schedule `β_lat : ℕ → ℝ`
  that is eventually cold at `1 / 80` on `dyadicConfBase M₀ m` and obeys the Caswell-Jones
  two-loop asymptotic law with scale `Λ > 0` reparametrizes identically on a shifted base
  `dyadicConfBase M₀ m₀` as `faithfulTwoLoopBetaSchedule` satisfying `hcold_sc`, discharging
  `IC-C4`; specializing to `dyadicLastColdSchedule G L M₀` eliminates `hcold_sc` whenever
  `lastColdOf G L (2^m M₀)` obeys two-loop asymptotics.
* `TSB4` (`sublevel_stretch_Icc`, `hcold_sc_of_sublevel_slope`,
  `clayComplete4D_of_sublevel_slope_twoLoop`): closed-endpoint linear sublevel stretch on each
  step `[β_sc m, β_sc (m + 1)]` (`1200 * K m * faithfulTwoLoopStep m ≤ 1` where `A ≤ 1 / 75`)
  propagates one cold anchor `A(β_sc 0, M₀) ≤ 1 / 80` to `hcold_sc` for all `m` and fires `IC-C4`.
* `TSB5` (`loglog_stretch_Icc`, `exists_dyadic_boost_to_bar`, `hcold_sc_of_twoBar_logSlope`,
  `clayComplete4D_of_twoBar_logSlope_twoLoop`): closed-endpoint two-bar logarithmic-slope stretch
  (`68 * a'^2 ≤ a`, `a' ≤ 1 / 80`, `c m * Δ_m ≤ log (log (1/a) / log (1/a'))`) plus free dyadic
  anchor boost from `1 / 80` to `a` yields `hcold_sc` and `IC-C4`.
* `TSB6` (`DownwardColdFromLastCold`, `lastColdOf_ge_faithfulTwoLoopSchedule_of_gain`,
  `lastColdOf_ge_faithfulTwoLoopSchedule_of_sublevel_slope`,
  `hcold_sc_of_lastColdOf_gain_and_downwardCold`): `lastColdOf` doubling gain
  `≥ faithfulTwoLoopStep m` implies `β_sc m ≤ lastColdOf G L (dyadicConfBase M₀ m)` for all `m`,
  yielding `hcold_sc` under `DownwardColdFromLastCold` (and NOT without it, as `sSup` of a
  disconnected sublevel set need not keep intermediate couplings cold).

## What this file does not prove

No unconditional bound on `defectSlope`, no unconditional two-loop asymptotic law for
`lastColdOf`, no unconditional `DownwardColdFromLastCold`, and no discharge of `hlayer2A_span` or
`hlayer3B_cf`. `(UNB)` is not proved; `hoffB` is not proved; `hseq` and `hmgf` are not proved;
`hcold_sc` is derived only conditionally from the stated slope or asymptotic hypotheses. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.Klitys

noncomputable section

/-! ## Section 1 (`TSB1`). Exact dyadic step and shift invariance of the two-loop schedule -/

/-- **`TSB1` (`faithfulTwoLoopStep`).** The coupling increment of `faithfulTwoLoopBetaSchedule`
    between dyadic rungs `m` and `m + 1`. -/
def faithfulTwoLoopStep {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (β_cross : ℝ) (δβ : ℕ → ℝ) (m : ℕ) : ℝ :=
  faithfulTwoLoopBetaSchedule F β_cross δβ (m + 1) -
    faithfulTwoLoopBetaSchedule F β_cross δβ m

/-- **`TSB1` (`faithfulTwoLoopStep_eq`).** Explicit decomposition of the dyadic coupling step into
    the constant one-loop step `c₁ * log 2`, the decaying `51 / 121` two-loop correction, and the
    remainder difference `δβ (m + 1) - δβ m`. -/
theorem faithfulTwoLoopStep_eq {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {β_cross : ℝ}
    (hβc : 2 * faithfulOneLoopSlope F ≤ β_cross) (δβ : ℕ → ℝ) (m : ℕ) :
    let c₁ := faithfulOneLoopSlope F
    faithfulTwoLoopStep F β_cross δβ m =
      c₁ * Real.log 2 +
        c₁ * (51 / 121 : ℝ) *
          Real.log (1 + Real.log 2 / (β_cross / c₁ + (m : ℝ) * Real.log 2)) +
        (δβ (m + 1) - δβ m) := by
  intro c₁
  have hc₁ : 0 < c₁ := by
    unfold c₁ faithfulOneLoopSlope
    have hcR := F.hc_R_pos
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < β_cross / c₁ + (m : ℝ) * Real.log 2 := by
    have hdiv : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβc
    have hm : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) hlog2.le
    linarith
  have hnum : 0 < β_cross / c₁ + ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
    push_cast
    linarith
  have hquot :
      (β_cross / c₁ + ((m + 1 : ℕ) : ℝ) * Real.log 2) /
          (β_cross / c₁ + (m : ℝ) * Real.log 2) =
        1 + Real.log 2 / (β_cross / c₁ + (m : ℝ) * Real.log 2) := by
    have hsplit : β_cross / c₁ + ((m + 1 : ℕ) : ℝ) * Real.log 2 =
        (β_cross / c₁ + (m : ℝ) * Real.log 2) + Real.log 2 := by
      push_cast
      ring
    rw [hsplit, add_div, div_self hden.ne']
  have hlog_sub :
      Real.log (β_cross / c₁ + ((m + 1 : ℕ) : ℝ) * Real.log 2) -
          Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) =
        Real.log (1 + Real.log 2 / (β_cross / c₁ + (m : ℝ) * Real.log 2)) := by
    rw [← Real.log_div hnum.ne' hden.ne', hquot]
  unfold faithfulTwoLoopStep faithfulTwoLoopBetaSchedule
  dsimp only
  change (β_cross + ((m + 1 : ℕ) : ℝ) * (c₁ * Real.log 2) +
      c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + ((m + 1 : ℕ) : ℝ) * Real.log 2) +
      δβ (m + 1)) -
    (β_cross + (m : ℝ) * (c₁ * Real.log 2) +
      c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) + δβ m) = _
  rw [← hlog_sub]
  push_cast
  ring

/-- **`TSB1` (`tendsto_faithfulTwoLoopStep`).** Along any `δβ → 0`, the dyadic step of
    `faithfulTwoLoopBetaSchedule` converges to `faithfulOneLoopSlope F * Real.log 2`. -/
theorem tendsto_faithfulTwoLoopStep {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {β_cross : ℝ}
    (hβc : 2 * faithfulOneLoopSlope F ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_zero : Tendsto δβ atTop (𝓝 0)) :
    Tendsto (faithfulTwoLoopStep F β_cross δβ) atTop
      (𝓝 (faithfulOneLoopSlope F * Real.log 2)) := by
  set c₁ := faithfulOneLoopSlope F
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_top : Tendsto (fun m : ℕ ↦ β_cross / c₁ + (m : ℝ) * Real.log 2) atTop atTop :=
    tendsto_const_nhds.add_atTop (Tendsto.atTop_mul_const hlog2 tendsto_natCast_atTop_atTop)
  have hq0 : Tendsto (fun m : ℕ ↦ Real.log 2 / (β_cross / c₁ + (m : ℝ) * Real.log 2))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden_top
  have h1q : Tendsto (fun m : ℕ ↦ 1 + Real.log 2 / (β_cross / c₁ + (m : ℝ) * Real.log 2))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hq0
  have hlog0 : Tendsto
      (fun m : ℕ ↦ Real.log (1 + Real.log 2 / (β_cross / c₁ + (m : ℝ) * Real.log 2)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h1q
  have hrem0 : Tendsto (fun m : ℕ ↦ δβ (m + 1) - δβ m) atTop (𝓝 0) := by
    simpa using (hδ_zero.comp (tendsto_add_atTop_nat 1)).sub hδ_zero
  have hcomb : Tendsto
      (fun m : ℕ ↦ c₁ * Real.log 2 +
        c₁ * (51 / 121 : ℝ) *
          Real.log (1 + Real.log 2 / (β_cross / c₁ + (m : ℝ) * Real.log 2)) +
        (δβ (m + 1) - δβ m))
      atTop (𝓝 (c₁ * Real.log 2)) := by
    have h2 : Tendsto
        (fun m : ℕ ↦ c₁ * (51 / 121 : ℝ) *
          Real.log (1 + Real.log 2 / (β_cross / c₁ + (m : ℝ) * Real.log 2)))
        atTop (𝓝 0) := by
      simpa using hlog0.const_mul (c₁ * (51 / 121 : ℝ))
    simpa using (tendsto_const_nhds.add h2).add hrem0
  exact hcomb.congr fun m ↦ (faithfulTwoLoopStep_eq F hβc δβ m).symm

/-- **`TSB1` (`eventually_faithfulTwoLoopStep_pos`).** Because `c₁ * log 2 > 0`, the dyadic step
    of `faithfulTwoLoopBetaSchedule` is eventually strictly positive whenever `δβ → 0`. -/
theorem eventually_faithfulTwoLoopStep_pos {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {β_cross : ℝ}
    (hβc : 2 * faithfulOneLoopSlope F ≤ β_cross) {δβ : ℕ → ℝ}
    (hδ_zero : Tendsto δβ atTop (𝓝 0)) :
    ∀ᶠ m in atTop, 0 < faithfulTwoLoopStep F β_cross δβ m := by
  have hc₁ : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope
    have hcR := F.hc_R_pos
    positivity
  have hlim_pos : 0 < faithfulOneLoopSlope F * Real.log 2 :=
    mul_pos hc₁ (Real.log_pos (by norm_num))
  exact (tendsto_faithfulTwoLoopStep F hβc hδ_zero).eventually (Ioi_mem_nhds hlim_pos)

/-- Dyadic confinement base shift law: shifting the rung by `m₀` shifts `M₀` to
    `dyadicConfBase M₀ m₀`. -/
theorem dyadicConfBase_shift (M₀ m₀ m : ℕ) :
    dyadicConfBase (dyadicConfBase M₀ m₀) m = dyadicConfBase M₀ (m + m₀) := by
  unfold dyadicConfBase
  rw [pow_add]
  ring

/-- **`TSB1` (`faithfulTwoLoopBetaSchedule_shift`).** Exact shift invariance of
    `faithfulTwoLoopBetaSchedule`: advancing `β_cross` by `m₀ * (c₁ * log 2)` and shifting `δβ` by
    `m₀` shifts the entire schedule by `m₀` rungs with zero error. -/
theorem faithfulTwoLoopBetaSchedule_shift {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (β_cross : ℝ) (δβ : ℕ → ℝ) (m₀ m : ℕ) :
    faithfulTwoLoopBetaSchedule F
        (β_cross + (m₀ : ℝ) * (faithfulOneLoopSlope F * Real.log 2))
        (fun k ↦ δβ (k + m₀)) m =
      faithfulTwoLoopBetaSchedule F β_cross δβ (m + m₀) := by
  set c₁ := faithfulOneLoopSlope F
  have hc₁ : c₁ ≠ 0 := by
    have hpos : 0 < c₁ := by
      unfold c₁ faithfulOneLoopSlope
      have hcR := F.hc_R_pos
      positivity
    exact hpos.ne'
  have harg :
      (β_cross + (m₀ : ℝ) * (c₁ * Real.log 2)) / c₁ + (m : ℝ) * Real.log 2 =
        β_cross / c₁ + ((m + m₀ : ℕ) : ℝ) * Real.log 2 := by
    push_cast
    field_simp
    ring
  unfold faithfulTwoLoopBetaSchedule
  dsimp only
  change (β_cross + (m₀ : ℝ) * (c₁ * Real.log 2)) + (m : ℝ) * (c₁ * Real.log 2) +
      c₁ * (51 / 121 : ℝ) *
        Real.log ((β_cross + (m₀ : ℝ) * (c₁ * Real.log 2)) / c₁ + (m : ℝ) * Real.log 2) +
      δβ (m + m₀) =
    β_cross + ((m + m₀ : ℕ) : ℝ) * (c₁ * Real.log 2) +
      c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + ((m + m₀ : ℕ) : ℝ) * Real.log 2) +
      δβ (m + m₀)
  rw [harg]
  push_cast
  ring

/-- **`TSB1` (`faithfulTransmutedLambdaYM_shift`).** Exact shift invariance of the dimensional
    transmutation scale `Λ_YM` under simultaneous dyadic base shift `m₀`. -/
theorem faithfulTransmutedLambdaYM_shift {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (ℓ_conf : ℝ) (M₀ m₀ : ℕ) (β_cross : ℝ) :
    faithfulTransmutedLambdaYM F ℓ_conf (dyadicConfBase M₀ m₀)
        (β_cross + (m₀ : ℝ) * (faithfulOneLoopSlope F * Real.log 2)) =
      faithfulTransmutedLambdaYM F ℓ_conf M₀ β_cross := by
  set c₁ := faithfulOneLoopSlope F
  have hc₁ : c₁ ≠ 0 := by
    have hpos : 0 < c₁ := by
      unfold c₁ faithfulOneLoopSlope
      have hcR := F.hc_R_pos
      positivity
    exact hpos.ne'
  have hexp_arg :
      -((β_cross + (m₀ : ℝ) * (c₁ * Real.log 2)) / c₁) =
        -(β_cross / c₁) + -((m₀ : ℝ) * Real.log 2) := by
    field_simp
    ring
  have hexp_pow : Real.exp (-((m₀ : ℝ) * Real.log 2)) = ((2 : ℝ) ^ m₀)⁻¹ := by
    have hexp_pos : Real.exp ((m₀ : ℝ) * Real.log 2) = (2 : ℝ) ^ m₀ := by
      rw [mul_comm (m₀ : ℝ) (Real.log 2), ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]
    rw [Real.exp_neg, hexp_pos]
  unfold faithfulTransmutedLambdaYM dyadicConfBase
  change (((2 ^ m₀ * M₀ : ℕ) : ℝ) / ℓ_conf) *
      Real.exp (-((β_cross + (m₀ : ℝ) * (c₁ * Real.log 2)) / c₁)) =
    ((M₀ : ℝ) / ℓ_conf) * Real.exp (-(β_cross / c₁))
  rw [hexp_arg, Real.exp_add, hexp_pow]
  push_cast
  have h2ne : (2 : ℝ) ^ m₀ ≠ 0 := pow_ne_zero m₀ two_ne_zero
  field_simp

/-! ## Section 2 (`TSB2`). Eventual coldness suffices for `IC-C4` -/

/-- **`TSB2` (`clayComplete4D_of_eventuallyCold_twoLoop`).** Tail coldness (`∀ᶠ m in atTop`) on
    `faithfulTwoLoopBetaSchedule` suffices to fire `IC-C4`: shifting the dyadic base to
    `dyadicConfBase M₀ m₀` makes every rung cold while preserving `hlayer2A_span` and
    `hlayer3B_cf`. -/
theorem clayComplete4D_of_eventuallyCold_twoLoop
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_ev : ∀ᶠ m in atTop,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hcold_ev
  have hM₀_pos : 0 < M₀ := NeZero.pos M₀
  have hM₀'_pos : 0 < dyadicConfBase M₀ m₀ := dyadicConfBase_pos hM₀_pos m₀
  have : NeZero (dyadicConfBase M₀ m₀) := ⟨hM₀'_pos.ne'⟩
  have hc₁_nn : 0 ≤ faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope
    have hcR_pos := F_sc.hc_R_pos
    positivity
  have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hβ_shift :
      2 * faithfulOneLoopSlope F_sc ≤
        β_sc₀ + (m₀ : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) := by
    have hadd : 0 ≤ (m₀ : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) :=
      mul_nonneg (Nat.cast_nonneg m₀) (mul_nonneg hc₁_nn hlog2_nn)
    linarith
  have hδ_shift_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc (m + m₀) :=
    fun m ↦ hδ_sc_lo (m + m₀)
  have hδ_shift_zero : Tendsto (fun m : ℕ ↦ δβ_sc (m + m₀)) atTop (𝓝 0) :=
    hδ_sc_zero.comp (tendsto_add_atTop_nat m₀)
  have hcold_shift : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc
          (β_sc₀ + (m₀ : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2))
          (fun k ↦ δβ_sc (k + m₀)) m)
        (dyadicConfBase (dyadicConfBase M₀ m₀) m) ≤ 1 / 80 := by
    intro m
    rw [faithfulTwoLoopBetaSchedule_shift, dyadicConfBase_shift]
    exact hm₀ (m + m₀) (Nat.le_add_left m₀ m)
  exact spanningCutSet_clayComplete4D_of_simplyConnected_clusterFree L F_sc hplaq hcR hℓ
    (M₀ := dyadicConfBase M₀ m₀) hβ_shift hδ_shift_lo hδ_shift_zero hcold_shift
    hlayer2A_span hlayer3B_cf

/-! ## Section 3 (`TSB3`). General cold two-loop-asymptotic schedule weld into `IC-C4` -/

/-- **`TSB3` (`faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold`).** Exact reparametrization:
    any bare coupling schedule `β_lat : ℕ → ℝ` that is eventually cold at `1 / 80` on
    `dyadicConfBase M₀ m` and satisfies the Caswell-Jones two-loop asymptotic law with scale
    `Λ > 0` coincides from some rung `m₀` onward with `faithfulTwoLoopBetaSchedule F β_sc₀ δβ_sc`
    on `M₀' = dyadicConfBase M₀ m₀`, with `faithfulTransmutedLambdaYM F ℓ_conf M₀' β_sc₀ = Λ`
    and `hcold_sc` holding at every `m`. -/
theorem faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M₀ : ℕ} (hM₀ : 0 < M₀) {Λ : ℝ} (hΛ : 0 < Λ) (β_lat : ℕ → ℝ)
    (hasymp : Tendsto
      (fun m : ℕ ↦
        β_lat m / F.c_R -
          (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
          (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
            Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
      atTop (𝓝 0))
    (hcold_ev : ∀ᶠ m in atTop,
      swapDefect4D G F.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80) :
    ∃ (m₀ : ℕ) (β_sc₀ : ℝ) (δβ_sc : ℕ → ℝ),
      2 * faithfulOneLoopSlope F ≤ β_sc₀ ∧
      (∀ m : ℕ, -faithfulOneLoopSlope F ≤ δβ_sc m) ∧
      Tendsto δβ_sc atTop (𝓝 0) ∧
      faithfulTransmutedLambdaYM F ℓ_conf (dyadicConfBase M₀ m₀) β_sc₀ = Λ ∧
      (∀ m : ℕ,
        faithfulTwoLoopBetaSchedule F β_sc₀ δβ_sc m = β_lat (m + m₀)) ∧
      (∀ m : ℕ,
        swapDefect4D G F.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F β_sc₀ δβ_sc m)
          (dyadicConfBase (dyadicConfBase M₀ m₀) m) ≤ 1 / 80) := by
  set c₁ := faithfulOneLoopSlope F
  have hcR : 0 < F.c_R := F.hc_R_pos
  have hcR_ne : F.c_R ≠ 0 := hcR.ne'
  have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; positivity
  have hc₁_ne : c₁ ≠ 0 := hc₁.ne'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM₀R : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
  set q₀ : ℝ := (M₀ : ℝ) / (ℓ_conf * Λ)
  have hq₀ : 0 < q₀ := div_pos hM₀R (mul_pos hℓ hΛ)
  set β_base : ℝ := c₁ * Real.log q₀
  have hβ_div : β_base / c₁ = Real.log q₀ := mul_div_cancel_left₀ (Real.log q₀) hc₁_ne
  have hlog_sp : ∀ k : ℕ,
      Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ k)) =
        β_base / c₁ + (k : ℝ) * Real.log 2 := by
    intro k
    have hsp_eq : 1 / (Λ * twoLoopSpacing ℓ_conf M₀ k) = q₀ * (2 : ℝ) ^ k := by
      unfold q₀ twoLoopSpacing dyadicConfBase
      push_cast
      have hℓ_ne : ℓ_conf ≠ 0 := hℓ.ne'
      have hΛ_ne : Λ ≠ 0 := hΛ.ne'
      have hM_ne : (M₀ : ℝ) ≠ 0 := hM₀R.ne'
      have h2_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      field_simp
    rw [hsp_eq, Real.log_mul hq₀.ne' (pow_ne_zero k two_ne_zero), Real.log_pow, hβ_div]
  set rem : ℕ → ℝ := fun k ↦
    β_lat k -
      (β_base + (k : ℝ) * (c₁ * Real.log 2) +
        c₁ * (51 / 121 : ℝ) * Real.log (β_base / c₁ + (k : ℝ) * Real.log 2))
  have hrem_eq : ∀ k : ℕ,
      rem k = F.c_R *
        (β_lat k / F.c_R -
          (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ k)) -
          (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
            Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ k)))) := by
    intro k
    rw [hlog_sp k]
    dsimp only [rem]
    have hbase_eq : β_base = c₁ * (β_base / c₁) := by rw [hβ_div]
    rw [hbase_eq]
    dsimp only [c₁, faithfulOneLoopSlope]
    field_simp
    ring
  have hrem_zero : Tendsto rem atTop (𝓝 0) := by
    have hmul : Tendsto
        (fun k : ℕ ↦ F.c_R *
          (β_lat k / F.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ k)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ k)))))
        atTop (𝓝 0) := by
      simpa using hasymp.const_mul F.c_R
    exact hmul.congr fun k ↦ (hrem_eq k).symm
  have hev_β : ∀ᶠ (k : ℕ) in atTop, 2 * c₁ ≤ β_base + (k : ℝ) * (c₁ * Real.log 2) := by
    have htop : Tendsto (fun k : ℕ ↦ β_base + (k : ℝ) * (c₁ * Real.log 2)) atTop atTop :=
      tendsto_const_nhds.add_atTop
        (Tendsto.atTop_mul_const (mul_pos hc₁ hlog2) tendsto_natCast_atTop_atTop)
    exact htop.eventually (eventually_ge_atTop (2 * c₁))
  have hev_rem : ∀ᶠ k in atTop, -c₁ ≤ rem k :=
    hrem_zero.eventually (Ici_mem_nhds (neg_lt_zero.mpr hc₁))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hev_β.and (hev_rem.and hcold_ev))
  refine ⟨m₀, β_base + (m₀ : ℝ) * (c₁ * Real.log 2), fun m ↦ rem (m + m₀),
    (hm₀ m₀ le_rfl).1, fun m ↦ (hm₀ (m + m₀) (Nat.le_add_left m₀ m)).2.1,
    hrem_zero.comp (tendsto_add_atTop_nat m₀), ?_, ?_, ?_⟩
  · rw [faithfulTransmutedLambdaYM_shift]
    unfold faithfulTransmutedLambdaYM
    change ((M₀ : ℝ) / ℓ_conf) * Real.exp (-(β_base / c₁)) = Λ
    rw [hβ_div, Real.exp_neg, Real.exp_log hq₀]
    unfold q₀
    have hℓ_ne : ℓ_conf ≠ 0 := hℓ.ne'
    have hΛ_ne : Λ ≠ 0 := hΛ.ne'
    have hM_ne : (M₀ : ℝ) ≠ 0 := hM₀R.ne'
    field_simp
  · intro m
    have hshift := faithfulTwoLoopBetaSchedule_shift F β_base rem m₀ m
    change faithfulTwoLoopBetaSchedule F (β_base + (m₀ : ℝ) * (c₁ * Real.log 2))
        (fun k ↦ rem (k + m₀)) m = β_lat (m + m₀)
    rw [hshift]
    unfold faithfulTwoLoopBetaSchedule
    dsimp only [rem]
    ring
  · intro m
    have hshift := faithfulTwoLoopBetaSchedule_shift F β_base rem m₀ m
    have heq : faithfulTwoLoopBetaSchedule F (β_base + (m₀ : ℝ) * (c₁ * Real.log 2))
        (fun k ↦ rem (k + m₀)) m = β_lat (m + m₀) := by
      change _ = _ at hshift
      rw [hshift]
      unfold faithfulTwoLoopBetaSchedule
      dsimp only [rem]
      ring
    rw [heq, dyadicConfBase_shift]
    exact (hm₀ (m + m₀) (Nat.le_add_left m₀ m)).2.2

/-- **`TSB3` (`clayComplete4D_of_coldTwoLoopAsymptotic_schedule`).** `IC-C4` welded along ANY
    eventually-cold Caswell-Jones two-loop-asymptotic schedule `β_lat : ℕ → ℝ`. -/
theorem clayComplete4D_of_coldTwoLoopAsymptotic_schedule
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {Λ : ℝ} (hΛ : 0 < Λ) (β_lat : ℕ → ℝ)
    (hasymp : Tendsto
      (fun m : ℕ ↦
        β_lat m / F_sc.c_R -
          (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
          (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
            Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
      atTop (𝓝 0))
    (hcold_ev : ∀ᶠ m in atTop,
      swapDefect4D G F_sc.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  have hM₀_pos : 0 < M₀ := NeZero.pos M₀
  obtain ⟨m₀, β_sc₀, δβ_sc, hβ_sc₀, hδ_lo, hδ_zero, _, _, hcold_sc⟩ :=
    faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold F_sc hℓ hM₀_pos hΛ β_lat hasymp hcold_ev
  have : NeZero (dyadicConfBase M₀ m₀) := ⟨(dyadicConfBase_pos hM₀_pos m₀).ne'⟩
  exact spanningCutSet_clayComplete4D_of_simplyConnected_clusterFree L F_sc hplaq hcR hℓ
    (M₀ := dyadicConfBase M₀ m₀) hβ_sc₀ hδ_lo hδ_zero hcold_sc hlayer2A_span hlayer3B_cf

/-- **`TSB3` (`clayComplete4D_of_lastCold_twoLoopAsymptotics`).** `IC-C4` with `hcold_sc`
    eliminated: because `dyadicLastColdSchedule G L M₀` is unconditionally cold at `1 / 80` on
    every dyadic box (`dyadicLastColdSchedule_cold`), if `dyadicLastColdSchedule G L M₀` obeys
    the Caswell-Jones two-loop asymptotic law with some scale `Λ > 0`, `IC-C4` holds directly. -/
theorem clayComplete4D_of_lastCold_twoLoopAsymptotics
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hasymp_lastCold : Tendsto
      (fun m : ℕ ↦
        dyadicLastColdSchedule G L M₀ m / F_sc.c_R -
          (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
          (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
            Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
      atTop (𝓝 0))
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  have hM₀_pos : 0 < M₀ := NeZero.pos M₀
  have hcold_all : ∀ᶠ m in atTop,
      swapDefect4D G F_sc.wilsonPlaq (dyadicLastColdSchedule G L M₀ m)
        (dyadicConfBase M₀ m) ≤ 1 / 80 :=
    Eventually.of_forall fun m ↦ by
      rw [hplaq]
      exact dyadicLastColdSchedule_cold G L hM₀_pos m
  exact clayComplete4D_of_coldTwoLoopAsymptotic_schedule L F_sc hplaq hcR hℓ hΛ
    (dyadicLastColdSchedule G L M₀) hasymp_lastCold hcold_all hlayer2A_span hlayer3B_cf

/-! ## Section 4 (`TSB4`). Closed-endpoint linear sublevel stretch to `hcold_sc` and `IC-C4` -/

/-- **`TSB4` (`sublevel_stretch_Icc`).** Closed-interval first-exit stretch with the slope bound
    asked ONLY on the compact step `Icc b₀ b₁`: if `b₀ ≤ b₁`, `K * (b₁ - b₀) ≤ c₁ - c₀`,
    `f b₀ ≤ c₀ ≤ c₁`, and `f' x ≤ K` whenever `x ∈ Icc b₀ b₁` and `f x ≤ c₁`, then
    `f x ≤ c₁` on all of `Icc b₀ b₁` (in particular at the right endpoint `b₁`). -/
theorem sublevel_stretch_Icc {f f' : ℝ → ℝ} {b₀ b₁ c₀ c₁ K : ℝ}
    (hK : 0 < K) (hb : b₀ ≤ b₁) (hc : c₀ ≤ c₁) (hstep : K * (b₁ - b₀) ≤ c₁ - c₀)
    (hf : ∀ x ∈ Icc b₀ b₁, HasDerivAt f (f' x) x) (h0 : f b₀ ≤ c₀)
    (hslope : ∀ x ∈ Icc b₀ b₁, f x ≤ c₁ → f' x ≤ K) :
    ∀ x ∈ Icc b₀ b₁, f x ≤ c₁ := by
  have hopen : ∀ x ∈ Ico b₀ b₁, f x ≤ c₁ := by
    intro x hx
    rcases hx.1.eq_or_lt with heq | hlt
    · rw [← heq]
      exact h0.trans hc
    · have hd : 0 < x - b₀ := sub_pos.mpr hlt
      have hxb₁ : x - b₀ < b₁ - b₀ := sub_lt_sub_right hx.2 b₀
      have hmul : K * (x - b₀) < c₁ - c₀ :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_left hxb₁ hK) hstep
      have hcc : 0 < c₁ - c₀ := lt_of_le_of_lt (mul_nonneg hK.le hd.le) hmul
      set K₂ : ℝ := (c₁ - c₀) / (x - b₀)
      have hK₂ : 0 < K₂ := div_pos hcc hd
      have hKK : K < K₂ := (lt_div_iff₀ hd).mpr hmul
      have hBcont : Continuous fun y : ℝ ↦ c₀ + K₂ * (y - b₀) := by fun_prop
      have hsub : Icc b₀ x ⊆ Icc b₀ b₁ := fun y hy ↦ ⟨hy.1, hy.2.trans hx.2.le⟩
      have hbound : ∀ z ∈ Icc b₀ x, f z ≤ c₀ + K₂ * (z - b₀) := by
        intro z hz
        refine image_le_of_deriv_right_lt_deriv_boundary' (f := f) (f' := f')
          (B := fun y ↦ c₀ + K₂ * (y - b₀)) (B' := fun _ ↦ K₂)
          (fun y hy ↦ (hf y (hsub hy)).continuousAt.continuousWithinAt)
          (fun y hy ↦ (hf y (hsub ⟨hy.1, hy.2.le⟩)).hasDerivWithinAt) (by simpa using h0)
          hBcont.continuousOn (fun y _ ↦ ?_) (fun y hy hfy ↦ ?_) hz
        · have h := (((hasDerivAt_id' y).sub_const b₀).const_mul K₂).const_add c₀
          simpa using h.hasDerivWithinAt
        · have hyx : y - b₀ < x - b₀ := sub_lt_sub_right hy.2 b₀
          have hBy : c₀ + K₂ * (y - b₀) ≤ c₁ := by
            have hle : K₂ * (y - b₀) ≤ K₂ * (x - b₀) :=
              mul_le_mul_of_nonneg_left hyx.le hK₂.le
            have heq : K₂ * (x - b₀) = c₁ - c₀ := div_mul_cancel₀ (c₁ - c₀) hd.ne'
            linarith
          have hy_mem : y ∈ Icc b₀ b₁ := ⟨hy.1, hy.2.le.trans hx.2.le⟩
          exact lt_of_le_of_lt (hslope y hy_mem ((le_of_eq hfy).trans hBy)) hKK
      have hx_le := hbound x ⟨hlt.le, le_rfl⟩
      have heq : K₂ * (x - b₀) = c₁ - c₀ := div_mul_cancel₀ (c₁ - c₀) hd.ne'
      linarith
  intro x hx
  rcases hx.2.eq_or_lt with hxb₁ | hlt
  · rw [hxb₁]
    rcases hb.eq_or_lt with hbb0 | hbb
    · rw [← hbb0]
      exact h0.trans hc
    · have hcont := (hf b₁ ⟨hb, le_rfl⟩).continuousAt
      have hlim : Tendsto f (𝓝[<] b₁) (𝓝 (f b₁)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ y in 𝓝[<] b₁, f y ≤ c₁ := by
        filter_upwards [Ioo_mem_nhdsLT hbb] with y hy
        exact hopen y ⟨hy.1.le, hy.2⟩
      exact le_of_tendsto hlim hev
  · exact hopen x ⟨hx.1, hlt⟩

/-- **`TSB4` (`hcold_sc_of_sublevel_slope`).** Quantitative sublevel slope discharge of
    `hcold_sc` for ANY `FaithfulGaugeCarrier` (including `Spin(4k)`'s faithful `S_+ ⊕ S_-`
    carrier where `F_sc.wilsonPlaq ≠ L.carrier.wilsonPlaq`): starting from one cold anchor
    `A(β_sc 0, M₀) ≤ 1 / 80`, if each step of `faithfulTwoLoopBetaSchedule` is nonnegative and
    `defectSlope ≤ K m` on the `1 / 75` sublevel of `[β_sc m, β_sc (m + 1)]` with
    `1200 * K m * faithfulTwoLoopStep m ≤ 1`, then `hcold_sc` holds at EVERY dyadic rung `m`. -/
theorem hcold_sc_of_sublevel_slope
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hcold₀ : swapDefect4D G F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc 0) M₀ ≤ 1 / 80)
    (hstep_nn : ∀ m : ℕ, 0 ≤ faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m)
    (K : ℕ → ℝ) (hK : ∀ m : ℕ, 0 < K m)
    (hbudget : ∀ m : ℕ, 1200 * K m * faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m ≤ 1)
    (hslope : ∀ (m : ℕ) (b : ℝ),
      b ∈ Icc (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + 1)) →
      swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ m) ≤ 1 / 75 →
      defectSlope F_sc.wilsonPlaq b (dyadicConfBase M₀ m) ≤ K m) :
    ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80 := by
  set β_sc := faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc
  have hplaq_char : F_sc.wilsonPlaq = charPlaq G F_sc.rep := rfl
  have hcont : Continuous F_sc.wilsonPlaq := by
    rw [hplaq_char]
    exact continuous_charPlaq G F_sc.rep
  have hβ_pos : ∀ m : ℕ, 0 < β_sc m := by
    intro m
    set c₁ := faithfulOneLoopSlope F_sc
    have hc₁ : 0 < c₁ := by
      unfold c₁ faithfulOneLoopSlope
      have hcR := F_sc.hc_R_pos
      positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have harg : 2 ≤ β_sc₀ / c₁ + (m : ℝ) * Real.log 2 := by
      have hdiv : 2 ≤ β_sc₀ / c₁ := (le_div_iff₀ hc₁).mpr hβ_sc₀
      have hm : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) hlog2.le
      linarith
    have hlog_pos : 0 < Real.log (β_sc₀ / c₁ + (m : ℝ) * Real.log 2) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two harg)
    unfold β_sc faithfulTwoLoopBetaSchedule
    dsimp only
    have hm_nn : 0 ≤ (m : ℝ) * (c₁ * Real.log 2) := by positivity
    have h2_pos : 0 < c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (m : ℝ) * Real.log 2) :=
      mul_pos (mul_pos hc₁ (by norm_num)) hlog_pos
    linarith [hδ_sc_lo m]
  intro m
  induction m with
  | zero =>
    simpa [dyadicConfBase] using hcold₀
  | succ m ih =>
    have hNm : 0 < dyadicConfBase M₀ m := dyadicConfBase_pos hM₀ m
    have hbm_le : β_sc m ≤ β_sc (m + 1) := by
      have h := hstep_nn m
      unfold faithfulTwoLoopStep at h
      linarith
    have hstep_le : K m * (β_sc (m + 1) - β_sc m) ≤ (1 / 75 : ℝ) - 1 / 80 := by
      have hb := hbudget m
      unfold faithfulTwoLoopStep at hb
      linarith
    have hder : ∀ b ∈ Icc (β_sc m) (β_sc (m + 1)),
        HasDerivAt (fun x : ℝ ↦ swapDefect4D G F_sc.wilsonPlaq x (dyadicConfBase M₀ m))
          (defectSlope F_sc.wilsonPlaq b (dyadicConfBase M₀ m)) b :=
      fun b hb ↦ hasDerivAt_swapDefect4D hcont (lt_of_lt_of_le (hβ_pos m) hb.1) hNm
    have h75 : swapDefect4D G F_sc.wilsonPlaq (β_sc (m + 1)) (dyadicConfBase M₀ m) ≤ 1 / 75 :=
      sublevel_stretch_Icc (hK m) hbm_le (by norm_num : (1 / 80 : ℝ) ≤ 1 / 75) hstep_le
        hder ih (hslope m) (β_sc (m + 1)) ⟨hbm_le, le_rfl⟩
    have hdya : dyadicConfBase M₀ (m + 1) = 2 * dyadicConfBase M₀ m := by
      unfold dyadicConfBase
      rw [pow_succ']
      ring
    rw [hdya, hplaq_char]
    rw [hplaq_char] at h75
    exact swapDefect4D_double_of_le_seventy_five G F_sc.rep (β_sc (m + 1))
      (dyadicConfBase M₀ m) h75

/-- **`TSB4` (`clayComplete4D_of_sublevel_slope_twoLoop`).** Full `IC-C4` Clay-complete weld from
    one cold anchor and step-wise `1 / 75` sublevel slope bounds along
    `faithfulTwoLoopBetaSchedule`. -/
theorem clayComplete4D_of_sublevel_slope_twoLoop
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold₀ : swapDefect4D G F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc 0) M₀ ≤ 1 / 80)
    (hstep_nn : ∀ m : ℕ, 0 ≤ faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m)
    (K : ℕ → ℝ) (hK : ∀ m : ℕ, 0 < K m)
    (hbudget : ∀ m : ℕ, 1200 * K m * faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m ≤ 1)
    (hslope : ∀ (m : ℕ) (b : ℝ),
      b ∈ Icc (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + 1)) →
      swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ m) ≤ 1 / 75 →
      defectSlope F_sc.wilsonPlaq b (dyadicConfBase M₀ m) ≤ K m)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K_cut : ℕ → ℕ), Tendsto K_cut atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K_cut
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_clusterFree L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero
    (hcold_sc_of_sublevel_slope F_sc (NeZero.pos M₀) hβ_sc₀ hδ_sc_lo hcold₀ hstep_nn K
      hK hbudget hslope)
    hlayer2A_span hlayer3B_cf

/-! ## Section 5 (`TSB5`). Closed-endpoint two-bar logarithmic slope stretch to `hcold_sc` -/

/-- **`TSB5` (`loglog_stretch_Icc`).** Closed-interval two-bar logarithmic-slope stretch with the
    slope bound asked ONLY on the compact step `Icc b₀ b₁`: if `b₀ ≤ b₁`, `0 < a₀ ≤ a₁ < 1`,
    `0 < c`, `c * (b₁ - b₀) ≤ log (log (1 / a₀) / log (1 / a₁))`, `f b₀ ≤ a₀`, and
    `f' x ≤ c * f x * log (1 / f x)` whenever `x ∈ Icc b₀ b₁` and `0 < f x ≤ a₁`, then
    `f x ≤ a₁` on all of `Icc b₀ b₁` (including the right endpoint `b₁`). -/
theorem loglog_stretch_Icc {f f' : ℝ → ℝ} {b₀ b₁ a₀ a₁ c : ℝ}
    (ha₀ : 0 < a₀) (ha₀₁ : a₀ ≤ a₁) (ha₁ : a₁ < 1) (hc : 0 < c) (hb : b₀ ≤ b₁)
    (hstep : c * (b₁ - b₀) ≤ Real.log (Real.log (1 / a₀) / Real.log (1 / a₁)))
    (hf : ∀ x ∈ Icc b₀ b₁, HasDerivAt f (f' x) x) (h0 : f b₀ ≤ a₀)
    (hslope : ∀ x ∈ Icc b₀ b₁, 0 < f x → f x ≤ a₁ →
      f' x ≤ c * f x * Real.log (1 / f x)) :
    ∀ x ∈ Icc b₀ b₁, f x ≤ a₁ := by
  obtain ⟨hL₁, hL₁₀⟩ := log_bars ha₀ ha₀₁ ha₁
  have hL₀ : 0 < Real.log (1 / a₀) := lt_of_lt_of_le hL₁ hL₁₀
  have ha₁pos : 0 < a₁ := lt_of_lt_of_le ha₀ ha₀₁
  set T : ℝ := Real.log (Real.log (1 / a₀) / Real.log (1 / a₁))
  have hopen : ∀ x ∈ Ico b₀ b₁, f x ≤ a₁ := by
    intro x hx
    rcases hx.1.eq_or_lt with heq | hlt
    · rw [← heq]
      exact h0.trans ha₀₁
    · have hd : 0 < x - b₀ := sub_pos.mpr hlt
      have hxb₁ : x - b₀ < b₁ - b₀ := sub_lt_sub_right hx.2 b₀
      have hmul : c * (x - b₀) < T := lt_of_lt_of_le (mul_lt_mul_of_pos_left hxb₁ hc) hstep
      have hTpos : 0 < T := lt_of_le_of_lt (mul_nonneg hc.le hd.le) hmul
      set c₂ : ℝ := T / (x - b₀)
      have hc₂ : 0 < c₂ := div_pos hTpos hd
      have hcc : c < c₂ := (lt_div_iff₀ hd).mpr hmul
      have hsub : Icc b₀ x ⊆ Icc b₀ b₁ := fun y hy ↦ ⟨hy.1, hy.2.trans hx.2.le⟩
      have hbound : ∀ z ∈ Icc b₀ x, f z ≤ logBarrier (Real.log (1 / a₀)) c₂ b₀ z := by
        intro z hz
        refine image_le_of_deriv_right_lt_deriv_boundary' (f := f) (f' := f')
          (B := fun y ↦ logBarrier (Real.log (1 / a₀)) c₂ b₀ y)
          (B' := fun y ↦ c₂ * (Real.log (1 / a₀) * Real.exp (-(c₂ * (y - b₀)))) *
            logBarrier (Real.log (1 / a₀)) c₂ b₀ y)
          (fun y hy ↦ (hf y (hsub hy)).continuousAt.continuousWithinAt)
          (fun y hy ↦ (hf y (hsub ⟨hy.1, hy.2.le⟩)).hasDerivWithinAt) ?_
          (fun y _ ↦ (logBarrier_hasDerivAt _ c₂ b₀ y).continuousAt.continuousWithinAt)
          (fun y _ ↦ (logBarrier_hasDerivAt _ c₂ b₀ y).hasDerivWithinAt)
          (fun y hy hfy ↦ ?_) hz
        · rw [logBarrier_start ha₀]
          exact h0
        · have hBpos := logBarrier_pos (Real.log (1 / a₀)) c₂ b₀ y
          have hyx : y - b₀ < x - b₀ := sub_lt_sub_right hy.2 b₀
          have hcy : c₂ * (y - b₀) ≤ T := by
            have hle : c₂ * (y - b₀) ≤ c₂ * (x - b₀) :=
              mul_le_mul_of_nonneg_left hyx.le hc₂.le
            have heq : c₂ * (x - b₀) = T := div_mul_cancel₀ T hd.ne'
            linarith
          have hBle : logBarrier (Real.log (1 / a₀)) c₂ b₀ y ≤ a₁ := by
            have h := exp_neg_mul_exp_le hL₀ hL₁ hcy
            rw [exp_neg_log_one_div ha₁pos] at h
            exact h
          have hfpos : 0 < f y := by rw [hfy]; exact hBpos
          have hfle : f y ≤ a₁ := by rw [hfy]; exact hBle
          have hy_mem : y ∈ Icc b₀ b₁ := ⟨hy.1, hy.2.le.trans hx.2.le⟩
          have hs := hslope y hy_mem hfpos hfle
          rw [hfy, log_one_div_logBarrier] at hs
          have hE : 0 < Real.log (1 / a₀) * Real.exp (-(c₂ * (y - b₀))) :=
            mul_pos hL₀ (Real.exp_pos _)
          have hprod : 0 < logBarrier (Real.log (1 / a₀)) c₂ b₀ y *
              (Real.log (1 / a₀) * Real.exp (-(c₂ * (y - b₀)))) := mul_pos hBpos hE
          have hlt_c := mul_lt_mul_of_pos_right hcc hprod
          calc f' y ≤ c * logBarrier (Real.log (1 / a₀)) c₂ b₀ y *
                (Real.log (1 / a₀) * Real.exp (-(c₂ * (y - b₀)))) := hs
            _ = c * (logBarrier (Real.log (1 / a₀)) c₂ b₀ y *
                (Real.log (1 / a₀) * Real.exp (-(c₂ * (y - b₀))))) := by ring
            _ < c₂ * (logBarrier (Real.log (1 / a₀)) c₂ b₀ y *
                (Real.log (1 / a₀) * Real.exp (-(c₂ * (y - b₀))))) := hlt_c
            _ = c₂ * (Real.log (1 / a₀) * Real.exp (-(c₂ * (y - b₀)))) *
                logBarrier (Real.log (1 / a₀)) c₂ b₀ y := by ring
      have hx_le := hbound x ⟨hlt.le, le_rfl⟩
      have heq : c₂ * (x - b₀) = T := div_mul_cancel₀ T hd.ne'
      have hBx : logBarrier (Real.log (1 / a₀)) c₂ b₀ x ≤ a₁ := by
        unfold logBarrier
        have h := exp_neg_mul_exp_le hL₀ hL₁ heq.le
        rw [exp_neg_log_one_div ha₁pos] at h
        exact h
      exact hx_le.trans hBx
  intro x hx
  rcases hx.2.eq_or_lt with hxb₁ | hlt
  · rw [hxb₁]
    rcases hb.eq_or_lt with hbb0 | hbb
    · rw [← hbb0]
      exact h0.trans ha₀₁
    · have hcont := (hf b₁ ⟨hb, le_rfl⟩).continuousAt
      have hlim : Tendsto f (𝓝[<] b₁) (𝓝 (f b₁)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ y in 𝓝[<] b₁, f y ≤ a₁ := by
        filter_upwards [Ioo_mem_nhdsLT hbb] with y hy
        exact hopen y ⟨hy.1.le, hy.2⟩
      exact le_of_tendsto hlim hev
  · exact hopen x ⟨hx.1, hlt⟩

/-- **`TSB5` (`exists_dyadic_boost_to_bar`).** Free anchor boost via doubly exponential dyadic
    decay (`Psychrotes.dyadic_decay`) for ANY `FaithfulGaugeCarrier`: a single cold box
    `A(β, M_init) ≤ 1 / 80` reaches ANY arbitrarily low positive bar `a > 0` at
    `dyadicConfBase M_init k₀` with no coupling shift. -/
theorem exists_dyadic_boost_to_bar
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc) {β : ℝ} {M_init : ℕ}
    (hcold : swapDefect4D G F_sc.wilsonPlaq β M_init ≤ 1 / 80)
    {a : ℝ} (ha : 0 < a) :
    ∃ k₀ : ℕ, swapDefect4D G F_sc.wilsonPlaq β (dyadicConfBase M_init k₀) ≤ a := by
  have hplaq_char : F_sc.wilsonPlaq = charPlaq G F_sc.rep := rfl
  have h68a : 0 < 68 * a := by positivity
  have hpow0 : Tendsto (fun n : ℕ ↦ (17 / 20 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hpow0.eventually (Iio_mem_nhds h68a))
  refine ⟨k₀, ?_⟩
  rw [hplaq_char] at hcold ⊢
  have hdec := Aperanton.Psychrotes.dyadic_decay (interfaceICrit_swapDefect4D_char G F_sc.rep)
    hcold k₀
  have hmon : (17 / 20 : ℝ) ^ (2 ^ k₀) ≤ (17 / 20 : ℝ) ^ k₀ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_two_pow_self (n := k₀)).le
  have hlt : (17 / 20 : ℝ) ^ k₀ < 68 * a := hk₀ k₀ le_rfl
  unfold dyadicConfBase
  linarith

/-- **`TSB5` (`hcold_sc_of_twoBar_logSlope`).** Two-bar logarithmic-slope discharge of `hcold_sc`
    for ANY `FaithfulGaugeCarrier` (including `Spin(4k)`'s faithful `S_+ ⊕ S_-` carrier): if
    `0 < a ≤ a' ≤ 1 / 80` with `68 * a'^2 ≤ a`, `A(β_sc 0, M₀) ≤ a`, and on each step
    `[β_sc m, β_sc (m + 1)]` the logarithmic slope is bounded by `c m` with
    `c m * faithfulTwoLoopStep m ≤ log (log (1 / a) / log (1 / a'))`, then `A(β_sc m, 2^m M₀) ≤ a`
    (hence `≤ 1 / 80`, i.e. `hcold_sc`) at EVERY rung `m : ℕ`. -/
theorem hcold_sc_of_twoBar_logSlope
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    {a a' : ℝ} (ha : 0 < a) (haa' : a ≤ a') (ha'80 : a' ≤ 1 / 80) (h68 : 68 * a' ^ 2 ≤ a)
    (hbar₀ : swapDefect4D G F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc 0) M₀ ≤ a)
    (hstep_nn : ∀ m : ℕ, 0 ≤ faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m)
    (c : ℕ → ℝ) (hc : ∀ m : ℕ, 0 < c m)
    (hbudget : ∀ m : ℕ,
      c m * faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m ≤
        Real.log (Real.log (1 / a) / Real.log (1 / a')))
    (hslope : ∀ (m : ℕ) (b : ℝ),
      b ∈ Icc (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + 1)) →
      0 < swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ m) →
      swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ m) ≤ a' →
      defectSlope F_sc.wilsonPlaq b (dyadicConfBase M₀ m) ≤
        c m * swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ m) *
          Real.log (1 / swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ m))) :
    (∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ a) ∧
    (∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) := by
  set β_sc := faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc
  have hplaq_char : F_sc.wilsonPlaq = charPlaq G F_sc.rep := rfl
  have hcont : Continuous F_sc.wilsonPlaq := by
    rw [hplaq_char]
    exact continuous_charPlaq G F_sc.rep
  have IC : InterfaceICrit (swapDefect4D G F_sc.wilsonPlaq) := by
    rw [hplaq_char]
    exact interfaceICrit_swapDefect4D_char G F_sc.rep
  have ha'1 : a' < 1 := lt_of_le_of_lt ha'80 (by norm_num)
  have hβ_pos : ∀ m : ℕ, 0 < β_sc m := by
    intro m
    set c₁ := faithfulOneLoopSlope F_sc
    have hc₁ : 0 < c₁ := by
      unfold c₁ faithfulOneLoopSlope
      have hcR := F_sc.hc_R_pos
      positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have harg : 2 ≤ β_sc₀ / c₁ + (m : ℝ) * Real.log 2 := by
      have hdiv : 2 ≤ β_sc₀ / c₁ := (le_div_iff₀ hc₁).mpr hβ_sc₀
      have hm : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) hlog2.le
      linarith
    have hlog_pos : 0 < Real.log (β_sc₀ / c₁ + (m : ℝ) * Real.log 2) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two harg)
    unfold β_sc faithfulTwoLoopBetaSchedule
    dsimp only
    have hm_nn : 0 ≤ (m : ℝ) * (c₁ * Real.log 2) := by positivity
    have h2_pos : 0 < c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (m : ℝ) * Real.log 2) :=
      mul_pos (mul_pos hc₁ (by norm_num)) hlog_pos
    linarith [hδ_sc_lo m]
  have hbar_all : ∀ m : ℕ, swapDefect4D G F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₀ m) ≤ a := by
    intro m
    induction m with
    | zero =>
      simpa [dyadicConfBase] using hbar₀
    | succ m ih =>
      have hNm : 0 < dyadicConfBase M₀ m := dyadicConfBase_pos hM₀ m
      have hbm_le : β_sc m ≤ β_sc (m + 1) := by
        have h := hstep_nn m
        unfold faithfulTwoLoopStep at h
        linarith
      have hder : ∀ b ∈ Icc (β_sc m) (β_sc (m + 1)),
          HasDerivAt (fun x : ℝ ↦ swapDefect4D G F_sc.wilsonPlaq x (dyadicConfBase M₀ m))
            (defectSlope F_sc.wilsonPlaq b (dyadicConfBase M₀ m)) b :=
        fun b hb ↦ hasDerivAt_swapDefect4D hcont (lt_of_lt_of_le (hβ_pos m) hb.1) hNm
      have ha'_end : swapDefect4D G F_sc.wilsonPlaq (β_sc (m + 1)) (dyadicConfBase M₀ m) ≤ a' :=
        loglog_stretch_Icc ha haa' ha'1 (hc m) hbm_le (hbudget m) hder ih (hslope m)
          (β_sc (m + 1)) ⟨hbm_le, le_rfl⟩
      have hdya : dyadicConfBase M₀ (m + 1) = 2 * dyadicConfBase M₀ m := by
        unfold dyadicConfBase
        rw [pow_succ']
        ring
      rw [hdya]
      have h0 := IC.hA_nonneg (β_sc (m + 1)) (dyadicConfBase M₀ m)
      have hd := IC.hdoub (β_sc (m + 1)) (dyadicConfBase M₀ m) (ha'_end.trans ha'80)
      have hsq : (swapDefect4D G F_sc.wilsonPlaq (β_sc (m + 1)) (dyadicConfBase M₀ m)) ^ 2 ≤
          a' ^ 2 := pow_le_pow_left₀ h0 ha'_end 2
      linarith
  exact ⟨hbar_all, fun m ↦ (hbar_all m).trans (haa'.trans ha'80)⟩

/-- **`TSB5` (`clayComplete4D_of_twoBar_logSlope_twoLoop`).** Full `IC-C4` Clay-complete weld from
    two-bar logarithmic-slope bounds along `faithfulTwoLoopBetaSchedule`. -/
theorem clayComplete4D_of_twoBar_logSlope_twoLoop
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    {a a' : ℝ} (ha : 0 < a) (haa' : a ≤ a') (ha'80 : a' ≤ 1 / 80) (h68 : 68 * a' ^ 2 ≤ a)
    (hbar₀ : swapDefect4D G F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc 0) M₀ ≤ a)
    (hstep_nn : ∀ m : ℕ, 0 ≤ faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m)
    (c : ℕ → ℝ) (hc : ∀ m : ℕ, 0 < c m)
    (hbudget : ∀ m : ℕ,
      c m * faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m ≤
        Real.log (Real.log (1 / a) / Real.log (1 / a')))
    (hslope : ∀ (m : ℕ) (b : ℝ),
      b ∈ Icc (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + 1)) →
      0 < swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ m) →
      swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ m) ≤ a' →
      defectSlope F_sc.wilsonPlaq b (dyadicConfBase M₀ m) ≤
        c m * swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ m) *
          Real.log (1 / swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ m)))
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K_cut : ℕ → ℕ), Tendsto K_cut atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K_cut
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_clusterFree L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero
    (hcold_sc_of_twoBar_logSlope F_sc (NeZero.pos M₀) hβ_sc₀ hδ_sc_lo ha haa' ha'80 h68
      hbar₀ hstep_nn c hc hbudget hslope).2
    hlayer2A_span hlayer3B_cf

/-! ## Section 6 (`TSB6`). `lastColdOf` doubling gains vs `faithfulTwoLoopBetaSchedule` -/

/-- **`TSB6` (`DownwardColdFromLastCold`).** Downward connectedness of the `1 / 80` cold sublevel
    at side `N`: every coupling `0 ≤ β ≤ lastColdOf G L N` is itself cold at `1 / 80`. Note that
    `lastColdOf G L N` is a supremum (`sSup`), so without `DownwardColdFromLastCold` an
    inequality `β ≤ lastColdOf G L N` does NOT imply `swapDefect4D ≤ 1 / 80` at `β`. -/
def DownwardColdFromLastCold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (N : ℕ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → β ≤ lastColdOf G L N →
    swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80

/-- **`TSB6` (`lastColdOf_ge_faithfulTwoLoopSchedule_of_gain`).** If `lastColdOf G L M₀` starts at
    or above `β_sc 0` and each dyadic doubling gains at least `faithfulTwoLoopStep m`, then
    `faithfulTwoLoopBetaSchedule` stays at or below `dyadicLastColdSchedule` at every rung `m`. -/
theorem lastColdOf_ge_faithfulTwoLoopSchedule_of_gain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc) (M₀ : ℕ) (β_sc₀ : ℝ) (δβ_sc : ℕ → ℝ)
    (h0 : faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc 0 ≤ lastColdOf G L M₀)
    (hgain : ∀ m : ℕ,
      lastColdOf G L (dyadicConfBase M₀ m) + faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m ≤
        lastColdOf G L (dyadicConfBase M₀ (m + 1))) :
    ∀ m : ℕ,
      faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m ≤
        dyadicLastColdSchedule G L M₀ m := by
  intro m
  unfold dyadicLastColdSchedule
  induction m with
  | zero =>
    simpa [dyadicConfBase] using h0
  | succ m ih =>
    have hg := hgain m
    unfold faithfulTwoLoopStep at hg
    linarith

/-- **`TSB6` (`lastColdOf_ge_faithfulTwoLoopSchedule_of_sublevel_slope`).** Combining
    `Klitys.lastColdOf_double_of_sublevel_slope_step` (asked ONLY above `lastColdOf`) with
    `lastColdOf_ge_faithfulTwoLoopSchedule_of_gain` keeps `faithfulTwoLoopBetaSchedule` below
    `dyadicLastColdSchedule` at every rung. -/
theorem lastColdOf_ge_faithfulTwoLoopSchedule_of_sublevel_slope
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (β_sc₀ : ℝ) (δβ_sc : ℕ → ℝ)
    (h0 : faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc 0 ≤ lastColdOf G L M₀)
    (hstep_pos : ∀ m : ℕ, 0 < faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m)
    (hslope : ∀ (m : ℕ) (β : ℝ),
      lastColdOf G L (dyadicConfBase M₀ m) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (dyadicConfBase M₀ m) ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β (dyadicConfBase M₀ m) ≤
        1 / (1200 * faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m)) :
    ∀ m : ℕ,
      faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m ≤
        dyadicLastColdSchedule G L M₀ m := by
  refine lastColdOf_ge_faithfulTwoLoopSchedule_of_gain L F_sc M₀ β_sc₀ δβ_sc h0 fun m ↦ ?_
  have hNm : 0 < dyadicConfBase M₀ m := dyadicConfBase_pos hM₀ m
  have hdya : dyadicConfBase M₀ (m + 1) = 2 * dyadicConfBase M₀ m := by
    unfold dyadicConfBase
    rw [pow_succ']
    ring
  rw [hdya]
  exact lastColdOf_double_of_sublevel_slope_step G L hNm (hstep_pos m) (hslope m)

/-- **`TSB6` (`hcold_sc_of_lastColdOf_gain_and_downwardCold`).** Under `DownwardColdFromLastCold`
    at each dyadic side, keeping `faithfulTwoLoopBetaSchedule` below `dyadicLastColdSchedule` via
    `lastColdOf` doubling gains discharges `hcold_sc`. -/
theorem hcold_sc_of_lastColdOf_gain_and_downwardCold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (M₀ : ℕ)
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (h0 : faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc 0 ≤ lastColdOf G L M₀)
    (hgain : ∀ m : ℕ,
      lastColdOf G L (dyadicConfBase M₀ m) + faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m ≤
        lastColdOf G L (dyadicConfBase M₀ (m + 1)))
    (hdown : ∀ m : ℕ, DownwardColdFromLastCold G L (dyadicConfBase M₀ m)) :
    ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80 := by
  have hle := lastColdOf_ge_faithfulTwoLoopSchedule_of_gain L F_sc M₀ β_sc₀ δβ_sc h0 hgain
  intro m
  have hβ_nn : 0 ≤ faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m := by
    set c₁ := faithfulOneLoopSlope F_sc
    have hc₁ : 0 < c₁ := by
      unfold c₁ faithfulOneLoopSlope
      have hcR := F_sc.hc_R_pos
      positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have harg : 2 ≤ β_sc₀ / c₁ + (m : ℝ) * Real.log 2 := by
      have hdiv : 2 ≤ β_sc₀ / c₁ := (le_div_iff₀ hc₁).mpr hβ_sc₀
      have hm : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) hlog2.le
      linarith
    have hlog_pos : 0 < Real.log (β_sc₀ / c₁ + (m : ℝ) * Real.log 2) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two harg)
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    have hm_nn : 0 ≤ (m : ℝ) * (c₁ * Real.log 2) := by positivity
    have h2_pos : 0 < c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (m : ℝ) * Real.log 2) :=
      mul_pos (mul_pos hc₁ (by norm_num)) hlog_pos
    linarith [hδ_sc_lo m]
  rw [hplaq]
  exact hdown m (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) hβ_nn (hle m)

end


end Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

