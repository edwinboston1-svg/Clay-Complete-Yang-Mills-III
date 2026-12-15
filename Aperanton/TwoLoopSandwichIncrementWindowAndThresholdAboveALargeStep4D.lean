/-
  Aperanton.TwoLoopSandwichIncrementWindowAndThresholdAboveALargeStep4D
  The sandwich by cold tilts above a threshold, with the two size conditions of the anchor,
  confines every doubling step of the last cold coupling above the threshold to a window.  A side
  whose doubling step lies outside the window is below every such threshold.
-/
import Aperanton.FluxSurfaceGasStarTableAndColdWindowStatement4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# The window of the doubling step of the last cold coupling under the sandwich

## What it binds
`lastColdOf` and `le_lastColdOf` (the last cold coupling of a side), `swapDefect4D`,
`UVColdTiltTwoLoopSandwichAboveHyp` and `lastColdOf_double_twoLoop_sandwich_of_coldTilts` (root
942: the sandwich by cold tilts above a threshold `β_uv` with the remainder constant `C_rem`, and
its two-sided form on the last cold coupling), `faithfulOneLoopSlope` (the one-loop slope
`c₁ = 11 c_R / (24 π²)` of a faithful carrier), and the two size conditions of root 1283's
`coldSequence_of_one_cold_box_and_sandwich`: `c₁ ≤ β_uv` and
`C_rem ≤ (1 / 2) (c₁ log 2) β_uv²`.

## What it proves
* `SIW1` (`lastColdOf_double_sub_mem_of_sandwich`): THE WINDOW.  FROM the sandwich above `β_uv`
  and the two size conditions, for a carrier with `0 < c_R`: at every side `N` whose last cold
  coupling is at or above `β_uv`,
  `(1 / 2) c₁ log 2 ≤ lastColdOf (2 N) - lastColdOf N ≤ (3 / 2 + 51 / 121) c₁ log 2`.
* `SIW2` (`lastColdOf_lt_threshold_of_double_step_gt`) and `SIW3`
  (`lastColdOf_lt_threshold_of_double_step_lt`): A SIDE WHOSE DOUBLING STEP LIES OUTSIDE THE
  WINDOW IS BELOW EVERY THRESHOLD.  If `lastColdOf (2 N) - lastColdOf N` is above
  `(3 / 2 + 51 / 121) c₁ log 2`, or below `(1 / 2) c₁ log 2`, then every `β_uv` that meets the two
  size conditions and carries the sandwich has `lastColdOf N < β_uv`.
* `SIW4` (`not_cold_at_or_above_threshold_of_double_step_gt`): under the hypothesis of `SIW2` the
  box of side `N` is not cold at any coupling at or above such a threshold: the one cold box that
  root 1283 asks as the anchor is not a box of that side.
* `SIW5` (`sandwich_window_numbers_of_cR_eq_four`): for a carrier with `c_R = 4`,
  `1 / 16 < (1 / 2) c₁ log 2` and `(3 / 2 + 51 / 121) c₁ log 2 < 1 / 4`.
* `SIW6` (`su2_lastColdOf_lt_threshold_of_double_step_ge_quarter`), `SIW7`
  (`su2_lastColdOf_lt_threshold_of_two_readings`), `SIW8`
  (`su2_not_cold_at_or_above_threshold_of_double_step_ge_quarter`): for SU(2) and a carrier with
  `c_R = 4`: a side `N` with `1 / 4 ≤ lastColdOf (2 N) - lastColdOf N` is below every threshold
  of the anchor; the same from an upper bound `x` of `lastColdOf N` and a lower bound `y` of
  `lastColdOf (2 N)` with `1 / 4 ≤ y - x`; and the box of side `N` is not cold at any coupling
  at or above such a threshold.
* `SIW9` (`su2_lastColdOf_lt_threshold_of_double_step_le_sixteenth`): for SU(2) and a carrier
  with `c_R = 4`: a side `N` with `lastColdOf (2 N) - lastColdOf N ≤ 1 / 16` is below every
  threshold of the anchor.

## From which hypotheses
`SIW1` to `SIW4` and `SIW6` to `SIW9` take the sandwich `UVColdTiltTwoLoopSandwichAboveHyp` and
the two size conditions as hypotheses; no statement of this module derives the sandwich at a
threshold, and no statement derives a value or a bound of `lastColdOf` at a side.  `SIW6` to
`SIW9` take the size of a doubling step, or two bounds of last cold couplings, as hypotheses.
`SIW5` has no hypothesis beyond `c_R = 4`.

## The readings on file
`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/s2front/STAKE.md` (Monte Carlo): the last
cold couplings of the sides 2, 3 and 4 of SU(2) with its fundamental character read `0.5658`
(half-width `0.0184`), `0.8685` (`0.0110`) and `0.9938` (`0.0200`); the step from the side 2 to
the side 4 reads `0.428`.  These are readings, not statements of the kernel: `SIW7` takes two
bounds of that kind as hypotheses.  With `x = 0.5842` and `y = 0.9738`, the ends of the two
half-widths, `y - x = 0.3896`, which is above `1 / 4`.
-/

namespace Aperanton.SandwichIncrementWindow

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D

/-! ## The window -/

/-- **`SIW1`. THE WINDOW.**  FROM the sandwich by cold tilts above `β_uv` and the two size
conditions of the anchor, for a carrier with `0 < c_R`: at every side whose last cold coupling is
at or above `β_uv`, the doubling step of the last cold coupling lies between `(1 / 2) c₁ log 2`
and `(3 / 2 + 51 / 121) c₁ log 2`. -/
theorem lastColdOf_double_sub_mem_of_sandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hcR : 0 < F.c_R) {β_uv C_rem : ℝ}
    (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem)
    (N : ℕ) [NeZero N] (hN : β_uv ≤ lastColdOf G L N) :
    (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) ≤
        lastColdOf G L (2 * N) - lastColdOf G L N ∧
      lastColdOf G L (2 * N) - lastColdOf G L N ≤
        (3 / 2 + 51 / 121 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) := by
  obtain ⟨_, hall⟩ := hsand
  obtain ⟨hnn, hlo, hhi⟩ := hall N hN
  have habs : |lastColdOf G L (2 * N) - lastColdOf G L N - faithfulOneLoopSlope F * Real.log 2 -
      ((51 / 121 : ℝ) * faithfulOneLoopSlope F ^ (2 : ℕ) * Real.log 2) / lastColdOf G L N| ≤
        C_rem / lastColdOf G L N ^ (2 : ℕ) :=
    lastColdOf_double_twoLoop_sandwich_of_coldTilts L F hnn hlo hhi
  have hc₁ : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope
    exact mul_pos (by positivity) hcR
  have hℓ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ : 0 < β_uv := lt_of_lt_of_le hc₁ hc1
  have hb : 0 < lastColdOf G L N := lt_of_lt_of_le hβ hN
  have hcℓ : 0 < faithfulOneLoopSlope F * Real.log 2 := mul_pos hc₁ hℓ
  have hE : C_rem / lastColdOf G L N ^ (2 : ℕ) ≤
      (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) := by
    rw [div_le_iff₀ (pow_pos hb 2)]
    have hsq : β_uv ^ (2 : ℕ) ≤ lastColdOf G L N ^ (2 : ℕ) := pow_le_pow_left₀ hβ.le hN 2
    have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) := by linarith
    have hm := mul_le_mul_of_nonneg_left hsq hhalf
    linarith
  have hT0 : 0 ≤ ((51 / 121 : ℝ) * faithfulOneLoopSlope F ^ (2 : ℕ) * Real.log 2) /
      lastColdOf G L N :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hℓ.le) hb.le
  have hT1 : ((51 / 121 : ℝ) * faithfulOneLoopSlope F ^ (2 : ℕ) * Real.log 2) /
      lastColdOf G L N ≤ (51 / 121 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) := by
    rw [div_le_iff₀ hb]
    have hm := mul_le_mul_of_nonneg_left (hc1.trans hN) hcℓ.le
    linarith
  obtain ⟨h1, h2⟩ := abs_le.mp habs
  constructor <;> linarith

/-! ## A side whose doubling step lies outside the window -/

/-- **`SIW2`.**  A side whose doubling step is above the window is below every threshold that
meets the two size conditions and carries the sandwich. -/
theorem lastColdOf_lt_threshold_of_double_step_gt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hcR : 0 < F.c_R) {N : ℕ} [NeZero N]
    (hstep : (3 / 2 + 51 / 121 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) <
      lastColdOf G L (2 * N) - lastColdOf G L N)
    {β_uv C_rem : ℝ} (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem) :
    lastColdOf G L N < β_uv := by
  by_contra hnot
  have h := (lastColdOf_double_sub_mem_of_sandwich L F hcR hc1 hrem hsand N (not_lt.mp hnot)).2
  linarith

/-- **`SIW3`.**  A side whose doubling step is below the window is below every threshold that
meets the two size conditions and carries the sandwich. -/
theorem lastColdOf_lt_threshold_of_double_step_lt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hcR : 0 < F.c_R) {N : ℕ} [NeZero N]
    (hstep : lastColdOf G L (2 * N) - lastColdOf G L N <
      (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2))
    {β_uv C_rem : ℝ} (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem) :
    lastColdOf G L N < β_uv := by
  by_contra hnot
  have h := (lastColdOf_double_sub_mem_of_sandwich L F hcR hc1 hrem hsand N (not_lt.mp hnot)).1
  linarith

/-- **`SIW4`.**  Under the hypothesis of `SIW2` the box of side `N` is not cold at any coupling at
or above a threshold that meets the two size conditions and carries the sandwich. -/
theorem not_cold_at_or_above_threshold_of_double_step_gt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hcR : 0 < F.c_R) {N : ℕ} [NeZero N]
    (hstep : (3 / 2 + 51 / 121 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) <
      lastColdOf G L (2 * N) - lastColdOf G L N)
    {β_uv C_rem : ℝ} (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem) {β : ℝ} (hβ : β_uv ≤ β) :
    (1 / 80 : ℝ) < swapDefect4D G L.carrier.wilsonPlaq β N := by
  by_contra hnot
  have hle : β ≤ lastColdOf G L N := le_lastColdOf G L (NeZero.pos N) (not_lt.mp hnot)
  have hlt := lastColdOf_lt_threshold_of_double_step_gt L F hcR hstep hc1 hrem hsand
  linarith

/-! ## The numbers of a carrier with `c_R = 4` -/

/-- **`SIW5`.**  For a carrier with `c_R = 4` the lower end of the window is above `1 / 16` and
its upper end is below `1 / 4`. -/
theorem sandwich_window_numbers_of_cR_eq_four {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (hcR : F.c_R = 4) :
    (1 / 16 : ℝ) < (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) ∧
      (3 / 2 + 51 / 121 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) < 1 / 4 := by
  have hpi_lo := Real.pi_gt_d2
  have hpi_hi := Real.pi_lt_d2
  have hpi := Real.pi_pos
  have hl_lo := Real.log_two_gt_d9
  have hl_hi := Real.log_two_lt_d9
  have hp2_lo : (314 / 100 : ℝ) * (314 / 100) < Real.pi ^ 2 := by nlinarith
  have hp2_hi : Real.pi ^ 2 < (315 / 100 : ℝ) * (315 / 100) := by nlinarith
  have hden6 : (0 : ℝ) < 6 * Real.pi ^ 2 := by positivity
  have hden12 : (0 : ℝ) < 12 * Real.pi ^ 2 := by positivity
  have hslope : faithfulOneLoopSlope F = 11 / (6 * Real.pi ^ 2) := by
    unfold faithfulOneLoopSlope
    rw [hcR, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [hslope]
  constructor
  · have h : (1 / 16 : ℝ) < (11 * Real.log 2) / (12 * Real.pi ^ 2) := by
      rw [lt_div_iff₀ hden12]
      linarith
    calc (1 / 16 : ℝ) < (11 * Real.log 2) / (12 * Real.pi ^ 2) := h
      _ = (1 / 2 : ℝ) * (11 / (6 * Real.pi ^ 2) * Real.log 2) := by ring
  · have h : ((3 / 2 + 51 / 121 : ℝ) * 11 * Real.log 2) / (6 * Real.pi ^ 2) < 1 / 4 := by
      rw [div_lt_iff₀ hden6]
      linarith
    calc (3 / 2 + 51 / 121 : ℝ) * (11 / (6 * Real.pi ^ 2) * Real.log 2)
        = ((3 / 2 + 51 / 121 : ℝ) * 11 * Real.log 2) / (6 * Real.pi ^ 2) := by ring
      _ < 1 / 4 := h

/-! ## SU(2) -/

/-- **`SIW6`.**  For SU(2) and a carrier with `c_R = 4`: a side whose doubling step is at least
`1 / 4` is below every threshold that meets the two size conditions and carries the sandwich. -/
theorem su2_lastColdOf_lt_threshold_of_double_step_ge_quarter {d : ℕ}
    (F : FaithfulGaugeCarrier SU2Group d) (hcR : F.c_R = 4) {N : ℕ} [NeZero N]
    (hstep : (1 / 4 : ℝ) ≤
      lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 * N) -
        lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N)
    {β_uv C_rem : ℝ} (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp su2IsCompactConnectedSimpleLieGroup F β_uv C_rem) :
    lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N < β_uv :=
  lastColdOf_lt_threshold_of_double_step_gt su2IsCompactConnectedSimpleLieGroup F
    (by rw [hcR]; norm_num)
    (lt_of_lt_of_le (sandwich_window_numbers_of_cR_eq_four F hcR).2 hstep) hc1 hrem hsand

/-- **`SIW7`.**  The same from two bounds: an upper bound `x` of the last cold coupling of the
side `N` and a lower bound `y` of the last cold coupling of the side `2 N` with
`1 / 4 ≤ y - x`. -/
theorem su2_lastColdOf_lt_threshold_of_two_readings {d : ℕ}
    (F : FaithfulGaugeCarrier SU2Group d) (hcR : F.c_R = 4) {N : ℕ} [NeZero N] {x y : ℝ}
    (hx : lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N ≤ x)
    (hy : y ≤ lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 * N))
    (hxy : (1 / 4 : ℝ) ≤ y - x)
    {β_uv C_rem : ℝ} (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp su2IsCompactConnectedSimpleLieGroup F β_uv C_rem) :
    lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N < β_uv :=
  su2_lastColdOf_lt_threshold_of_double_step_ge_quarter F hcR (by linarith) hc1 hrem hsand

/-- **`SIW8`.**  For SU(2) and a carrier with `c_R = 4`: the box of a side whose doubling step is
at least `1 / 4` is not cold at any coupling at or above a threshold that meets the two size
conditions and carries the sandwich. -/
theorem su2_not_cold_at_or_above_threshold_of_double_step_ge_quarter {d : ℕ}
    (F : FaithfulGaugeCarrier SU2Group d) (hcR : F.c_R = 4) {N : ℕ} [NeZero N]
    (hstep : (1 / 4 : ℝ) ≤
      lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 * N) -
        lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N)
    {β_uv C_rem : ℝ} (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp su2IsCompactConnectedSimpleLieGroup F β_uv C_rem)
    {β : ℝ} (hβ : β_uv ≤ β) :
    (1 / 80 : ℝ) <
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N :=
  not_cold_at_or_above_threshold_of_double_step_gt su2IsCompactConnectedSimpleLieGroup F
    (by rw [hcR]; norm_num)
    (lt_of_lt_of_le (sandwich_window_numbers_of_cR_eq_four F hcR).2 hstep) hc1 hrem hsand hβ

/-- **`SIW9`.**  For SU(2) and a carrier with `c_R = 4`: a side whose doubling step is at most
`1 / 16` is below every threshold that meets the two size conditions and carries the sandwich. -/
theorem su2_lastColdOf_lt_threshold_of_double_step_le_sixteenth {d : ℕ}
    (F : FaithfulGaugeCarrier SU2Group d) (hcR : F.c_R = 4) {N : ℕ} [NeZero N]
    (hstep : lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 * N) -
        lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N ≤ (1 / 16 : ℝ))
    {β_uv C_rem : ℝ} (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp su2IsCompactConnectedSimpleLieGroup F β_uv C_rem) :
    lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N < β_uv :=
  lastColdOf_lt_threshold_of_double_step_lt su2IsCompactConnectedSimpleLieGroup F
    (by rw [hcR]; norm_num)
    (lt_of_le_of_lt hstep (sandwich_window_numbers_of_cR_eq_four F hcR).1) hc1 hrem hsand

end Aperanton.SandwichIncrementWindow
