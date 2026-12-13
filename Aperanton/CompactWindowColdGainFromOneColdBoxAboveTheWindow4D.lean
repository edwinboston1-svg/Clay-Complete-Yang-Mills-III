/-
  Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D
  The free-landing statement of the middle range asks, of each cold dial value of the window,
  a cold dial value at least a fixed step above it, with no upper bound on the landing. So it
  holds FROM one cold dial value above the top of the window, and with a cold anchor it gives a
  cold dial value at or above the top: the statement is about one box at one dial value. With
  the two endpoint bounds of the doubled box, the step row of the scoreboard follows FROM one
  inequality on one box.
-/
import Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D

/-!
# The middle range from one cold box above the window

## What it binds

The swap defect `swapDefect4D` of Wilson's weight at a dial value and a box side, the cold dial
values `ColdCoupling` (some box has swap defect at most `1/80`), the last cold dial value
`lastColdOf` of a box, root 945's free-landing statement of the middle range
`CompactWindowColdGainHyp` on a window `[β_anchor, β_uv)`, the Dobrushin ceiling, the entrance
threshold of the two-loop range `uvTwoLoopEntranceThreshold`, the Caswell-Jones increment, the
statement `UnboundedCold`, the dyadic last cold schedule, and the step row of the scoreboard
(root 941).

## What the module proves

* `OCB1` (`compactWindowColdGain_of_cold_above`, `compactWindowColdGain_of_lastColdOf_gt`).
  ONE COLD DIAL VALUE ABOVE THE WINDOW IS ENOUGH: FROM a cold dial value `b* > β_uv`, the
  statement `CompactWindowColdGainHyp L β_anchor β_uv` holds for every `β_anchor`, with the step
  `b* - β_uv`; in particular FROM one box `N > 0` whose last cold dial value is above `β_uv`.
* `OCB2` (`exists_cold_ge_of_compactWindowColdGain`). THE OTHER WAY, WITH A COLD ANCHOR: FROM a
  cold `β_anchor` and `CompactWindowColdGainHyp L β_anchor β_uv`, some dial value at or above
  `β_uv` is cold (the last cold dial value of a box of side `2^m`).
* `OCB3` (`dobrushinColdCeiling_lt_uvTwoLoopEntranceThreshold`,
  `compactWindowColdGain_dobrushin_uvEntrance_of_lastColdOf_gt`). THE WINDOW OF ROOT 955'S WELD:
  the Dobrushin ceiling is strictly below the entrance threshold of the two-loop range (the
  window is not empty); FROM one box whose last cold dial value is above that threshold, the
  statement on the window from the Dobrushin ceiling to the threshold.
* `OCB4` (`lastColdOf_double_gt_entrance_of_endpoint_lower`). ONE DOUBLING PASSES THE THRESHOLD:
  FROM a box `N₁ > 0` whose last cold dial value `b` is at or above the threshold and the lower
  endpoint bound at that box (the doubled box is cold at `b + Δ₂(b) - C_rem / b²`), the last
  cold dial value of the doubled box is strictly above the threshold: it is at least
  `b + (c₁ log 2) / 2`.
* `OCB5` (`unboundedCold_and_stepRow_of_one_cold_box_at_entrance_and_endpoint_bounds`). THE STEP
  ROW FROM ONE INEQUALITY ON ONE BOX: for a simply connected group with a carrier of the group's
  dimension whose plaquette function is the group's and whose `c_R` is the Killing ratio, and a
  base side at least 13728: FROM one box `N₁ > 0` with
  `uvTwoLoopEntranceThreshold ≤ lastColdOf G L N₁` and the two endpoint bounds of root 955 at
  every box whose last cold dial value is at or above the threshold: `UnboundedCold`, the dyadic
  last cold schedule tends to infinity, and the step row of the scoreboard.

## How it meets the other roots

It is the bed of the finish line's S2 (the step in the middle range): roots 945 and 955 take
`CompactWindowColdGainHyp` from the Dobrushin ceiling (or from `241/2000` for SU(2)) to the
entrance threshold as a hypothesis. `OCB1` and `OCB2` say what it asks: that the cold dial
values pass the top of the window. `OCB5` puts this into root 955's weld: the step row of the
scoreboard (its first hypothesis, `hstep`) is reached FROM the two endpoint bounds of the
doubled box (S1 in its endpoint form) and ONE inequality on ONE box,
`uvTwoLoopEntranceThreshold ≤ lastColdOf G L N₁` (S2). At a fixed box the swap defect is at
least `(1/2) log β` plus a constant of the box for `β ≥ 1` (the library's
`general_exp_swapDefect_ge`), so no fixed box stays cold as `β` grows, and the box of the
inequality has to grow with the threshold.

## Its strength

`OCB1` and the second statement of `OCB3` take one cold dial value above the window as a
hypothesis, `OCB2` takes the cold anchor and the statement itself, `OCB4` takes the lower
endpoint bound at the box, and `OCB5` takes the box and the two endpoint bounds: no statement
of the module derives a cold dial value above a window. The first statement of `OCB3` has no
hypothesis.

## The domain of the theorems

`OCB1`, `OCB2`, `OCB3`, `OCB4`: every compact connected simple Lie group with its matrix
carrier, every pair `β_anchor`, `β_uv` of reals, every box side `N > 0`, every faithful carrier
and every real `C_rem`. `OCB5`: simply connected compact connected simple Lie groups with a
faithful carrier of the group's dimension, plaquette function the group's, `c_R` the Killing
ratio, base side at least 13728.
-/

set_option autoImplicit false

namespace Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.ContinuumRungBridge4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D

noncomputable section

/-- **`OCB1` (`compactWindowColdGain_of_cold_above`).** ONE COLD DIAL VALUE ABOVE THE WINDOW IS
    ENOUGH: from a cold dial value `b* > β_uv`, the free-landing statement holds on
    `[β_anchor, β_uv)` for every `β_anchor`, with the step `b* - β_uv`. -/
theorem compactWindowColdGain_of_cold_above
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β_anchor : ℝ) {β_uv b_star : ℝ}
    (hb : β_uv < b_star)
    (hcold : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) b_star) :
    CompactWindowColdGainHyp L β_anchor β_uv :=
  ⟨b_star - β_uv, by linarith, fun b _ hb_hi _ ↦ ⟨b_star, by linarith, hcold⟩⟩

/-- **`OCB1` (`compactWindowColdGain_of_lastColdOf_gt`).** ONE BOX IS ENOUGH: from a box of side
    `N > 0` whose last cold dial value is above `β_uv`, the free-landing statement holds on
    `[β_anchor, β_uv)` for every `β_anchor`. -/
theorem compactWindowColdGain_of_lastColdOf_gt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β_anchor : ℝ) {β_uv : ℝ} {N : ℕ} (hN : 0 < N)
    (h : β_uv < lastColdOf G L N) :
    CompactWindowColdGainHyp L β_anchor β_uv :=
  compactWindowColdGain_of_cold_above L β_anchor h ⟨N, hN, lastColdOf_mem G L hN⟩

/-- **`OCB2` (`exists_cold_ge_of_compactWindowColdGain`).** THE OTHER WAY, WITH A COLD ANCHOR:
    from a cold `β_anchor` and the free-landing statement on `[β_anchor, β_uv)`, some dial
    value at or above `β_uv` is cold. -/
theorem exists_cold_ge_of_compactWindowColdGain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {β_anchor : ℝ}
    (hcold_anc : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) β_anchor)
    (β_uv : ℝ) (hgain : CompactWindowColdGainHyp L β_anchor β_uv) :
    ∃ b : ℝ, β_uv ≤ b ∧ ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq) b := by
  obtain ⟨m, hm⟩ := uvEntrance_of_compactWindow_coldGain L (M₀ := 1) one_pos hcold_anc β_uv hgain
  have hpos : 0 < dyadicConfBase 1 m := dyadicConfBase_pos one_pos m
  exact ⟨dyadicLastColdSchedule G L 1 m, hm,
    ⟨dyadicConfBase 1 m, hpos, lastColdOf_mem G L hpos⟩⟩

/-- **`OCB3` (`dobrushinColdCeiling_lt_uvTwoLoopEntranceThreshold`).** THE WINDOW IS NOT EMPTY:
    the Dobrushin ceiling is at most `1/24` and the entrance threshold of the two-loop range is
    at least `1`. -/
theorem dobrushinColdCeiling_lt_uvTwoLoopEntranceThreshold
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F_sc : FaithfulGaugeCarrier G d) (d_rep : ℕ) (C_rem : ℝ) :
    dobrushinColdCeiling d_rep < uvTwoLoopEntranceThreshold F_sc d_rep C_rem := by
  have h1 : dobrushinColdCeiling d_rep ≤ 1 / 24 := by
    unfold dobrushinColdCeiling
    rcases Nat.eq_zero_or_pos d_rep with h | h
    · subst h
      norm_num
    · have hd : (1 : ℝ) ≤ (d_rep : ℝ) := by exact_mod_cast h
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
  have h2 : (1 : ℝ) ≤ uvTwoLoopEntranceThreshold F_sc d_rep C_rem :=
    le_max_of_le_right (le_max_of_le_right (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
  linarith

/-- **`OCB3` (`compactWindowColdGain_dobrushin_uvEntrance_of_lastColdOf_gt`).** THE WINDOW OF
    ROOT 955'S WELD FROM ONE BOX: from a box of side `N > 0` whose last cold dial value is above
    the entrance threshold of the two-loop range, the free-landing statement on the window from
    the Dobrushin ceiling to that threshold. -/
theorem compactWindowColdGain_dobrushin_uvEntrance_of_lastColdOf_gt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (C_rem : ℝ) {N : ℕ} (hN : 0 < N)
    (h : uvTwoLoopEntranceThreshold F_sc L.repDim C_rem < lastColdOf G L N) :
    CompactWindowColdGainHyp L (dobrushinColdCeiling L.repDim)
      (uvTwoLoopEntranceThreshold F_sc L.repDim C_rem) :=
  compactWindowColdGain_of_lastColdOf_gt L (dobrushinColdCeiling L.repDim) hN h

/-- **`OCB4` (`lastColdOf_double_gt_entrance_of_endpoint_lower`).** ONE DOUBLING PASSES THE
    THRESHOLD: from a box `N₁ > 0` whose last cold dial value `b` is at or above the entrance
    threshold and the lower endpoint bound at that box (the doubled box is cold at
    `b + Δ₂(b) - C_rem / b²`), the last cold dial value of the doubled box is strictly above
    the threshold. -/
theorem lastColdOf_double_gt_entrance_of_endpoint_lower
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    {C_rem : ℝ} {N₁ : ℕ} (hN₁ : 0 < N₁)
    (hbox : uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤ lastColdOf G L N₁)
    (hlo : swapDefect4D G L.carrier.wilsonPlaq
      (lastColdOf G L N₁ + caswellJonesDyadicIncrement F_sc (lastColdOf G L N₁) -
        C_rem / (lastColdOf G L N₁) ^ (2 : ℕ)) (2 * N₁) ≤ 1 / 80) :
    uvTwoLoopEntranceThreshold F_sc L.repDim C_rem < lastColdOf G L (2 * N₁) := by
  set β_uv := uvTwoLoopEntranceThreshold F_sc L.repDim C_rem
  obtain ⟨huv_pos, _, _, hrem_le⟩ :=
    uvTwoLoopEntranceThreshold_pos_and_anchor_bounds F_sc L.repDim C_rem
  set b := lastColdOf G L N₁
  have hb_pos : 0 < b := lt_of_lt_of_le huv_pos hbox
  have hc₁ : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope
    have := F_sc.hc_R_pos
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcl : 0 < faithfulOneLoopSlope F_sc * Real.log 2 := mul_pos hc₁ hlog2
  have h2nn : 0 ≤ ((51 / 121 : ℝ) * faithfulOneLoopSlope F_sc ^ (2 : ℕ) * Real.log 2) / b :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hlog2.le) hb_pos.le
  have hΔ : faithfulOneLoopSlope F_sc * Real.log 2 ≤ caswellJonesDyadicIncrement F_sc b := by
    change faithfulOneLoopSlope F_sc * Real.log 2 ≤
      faithfulOneLoopSlope F_sc * Real.log 2 +
        ((51 / 121 : ℝ) * faithfulOneLoopSlope F_sc ^ (2 : ℕ) * Real.log 2) / b
    linarith
  have hrem : C_rem / b ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) := by
    rw [div_le_iff₀ (pow_pos hb_pos 2)]
    have hsq : β_uv ^ (2 : ℕ) ≤ b ^ (2 : ℕ) := pow_le_pow_left₀ huv_pos.le hbox 2
    calc C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) * β_uv ^ (2 : ℕ) :=
          hrem_le
      _ ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) * b ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num) hcl.le)
  have hle := le_lastColdOf G L (N := 2 * N₁) (by omega) hlo
  linarith

/-- **`OCB5` (`unboundedCold_and_stepRow_of_one_cold_box_at_entrance_and_endpoint_bounds`).**
    THE STEP ROW FROM ONE INEQUALITY ON ONE BOX: for a simply connected group with a carrier of
    the group's dimension whose plaquette function is the group's and whose `c_R` is the Killing
    ratio, from one box `N₁ > 0` whose last cold dial value is at or above the entrance
    threshold of the two-loop range and the two endpoint bounds of root 955 at every box whose
    last cold dial value is at or above the threshold: `UnboundedCold`, the dyadic last cold
    schedule tends to infinity, and the step row of the scoreboard. -/
theorem unboundedCold_and_stepRow_of_one_cold_box_at_entrance_and_endpoint_bounds
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {M₀ : ℕ} (hM₀_ge : 13728 ≤ M₀) {C_rem : ℝ}
    {N₁ : ℕ} (hN₁ : 0 < N₁)
    (hbox : uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤ lastColdOf G L N₁)
    (hend : ∀ (N : ℕ) [NeZero N],
      uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤ lastColdOf G L N →
      let b := lastColdOf G L N
      let Δ₂ := caswellJonesDyadicIncrement F_sc b
      swapDefect4D G L.carrier.wilsonPlaq (b + Δ₂ - C_rem / b ^ (2 : ℕ)) (2 * N) ≤ 1 / 80 ∧
      ∀ β' : ℝ, b + Δ₂ + C_rem / b ^ (2 : ℕ) < β' →
        1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β' (2 * N)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop ∧
    (∀ {B : ℝ}, 0 < B →
      ∃ δ : ℝ, 0 < δ ∧
        ∃ᶠ k : ℕ in atTop,
          B ≤ lastColdOf G L (2 ^ k * M₀) ∨
            swapDefect4D G L.carrier.wilsonPlaq
              (lastColdOf G L (2 ^ k * M₀) + δ) (2 ^ k * M₀) ≤ 1 / 75) := by
  have : NeZero N₁ := ⟨hN₁.ne'⟩
  obtain ⟨hlo, -⟩ := hend N₁ hbox
  have hgt := lastColdOf_double_gt_entrance_of_endpoint_lower L F_sc hN₁ hbox hlo
  have hcross := compactWindowColdGain_dobrushin_uvEntrance_of_lastColdOf_gt L F_sc C_rem
    (N := 2 * N₁) (by omega) hgt
  have h := simplyConnected_twoStage_endpoint_unboundedCold_hasymp_and_clayComplete4D L F_sc
    hplaq hcR (ℓ_conf := 1) one_pos hM₀_ge hcross hend
  exact ⟨h.1, h.2.1, fun {B} hB ↦ h.2.2.1 hB⟩

end

end Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D
