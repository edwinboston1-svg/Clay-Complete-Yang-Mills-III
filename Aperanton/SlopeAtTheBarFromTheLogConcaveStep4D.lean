/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LastColdOneStepMatchingAtTheExactBar4D
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

/-!
# The slope of the box test at the bar from the log-concave step
(`Aperanton.SlopeAtTheBarFromTheLogConcaveStep4D`, `LCS1` to `LCS4`)

The operator's proposition of 2026-12-10 (the report on the slope of the box test at the bar on
the two-dimensional twin, its section "A route to H-slope from III's own pieces"), in the
kernel. Root 1080's weld asks, as its clause `hslope`, a lower bound `κ |β - β'|` of the
difference of the box test at two couplings of a window of fixed width about each last cold
coupling. This module derives that clause from an upper bound and one new single-function
statement.

## What it binds

The box test `swapDefect4D` at the dyadic sides `2 ^ m * M₀`, the last cold schedule
`dyadicLastColdSchedule`, the exact bar `swapDefect4D_dyadicLastCold_eq_bar` (root 1080), the
doubling law at the next last cold coupling `one_div_seventy_five_le_at_lastColdOf_double`, and
Mathlib's `ConcaveOn.slope_anti_adjacent`.

## What it proves

1. **`LCS1` (`lipschitz_below_of_logConcave_step`).** THE LOG-CONCAVE STEP, for one real
   function `B`. FROM `B a = 1/80`, `1/75 ≤ B b`, `a + w ≤ b`, `b - a ≤ D`, the band
   `|B β - 1/80| ≤ 1/2400` on the window `|β - a| ≤ w`, and concavity of `log B` on
   `[a - w, b]`: for all `β, β'` of the window,
   `(29/2400) (log (32/31) / (D + w)) |β - β'| ≤ |B β - B β'|`.
2. **`LCS2` (`band_of_upper_slope`, `lipschitz_below_of_logConcave_step_of_upper_slope`).** The
   band FROM an upper bound `S` of the slope on the window with `S w ≤ 1/2400`; the step in the
   form the report states it.
3. **`LCS3` (`step_rise_ge`, `step_gain_ge_of_upper_slope`).** THE TWO DIRECTIONS ARE DUAL. The
   box test of the side `2 ^ m * M₀` rises by at least `1/1200` between the last cold coupling
   of that side and the last cold coupling of the doubled side; so an upper bound `S` of its
   slope on that step forces the gain of the step to be at least `1 / (1200 S)`.
4. **`LCS4` (`hslope_of_logConcave_steps`).** ROOT 1080'S CLAUSE `hslope`. FROM `m₀` on: the
   window inside the step, the increments at most `D`, the band on the window, and concavity of
   the logarithm of the box test across the step: the clause `hslope` of
   `clayComplete4D_of_lastCold_oneStep_matching_at_the_bar` with
   `κ = (29/2400) log (32/31) / (D + w)`, and `0 < κ`.

## Its strength

`LCS1` and `LCS2` are statements on one real function and take no hypothesis on the group or
the dimension. `LCS3` and `LCS4` hold for every compact connected simple Lie group with its
carrier: the bar and the doubling law are theorems of the library, with no hypothesis. `LCS4`
takes the band and the log-concavity as hypotheses: the band is an upper bound of the slope on
the window (what root 1078, root 1085 and the walk `unboundedCold_of_linear_slopes` bound from
above), and the log-concavity of the box test in the coupling across one step is the one new
statement. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.SlopeAtTheBarFromTheLogConcaveStep4D

open Filter Topology

noncomputable section

/-! ## Section 1 (`LCS1`). The log-concave step for one real function -/

/-- **`LCS1` (`lipschitz_below_of_logConcave_step`).** THE LOG-CONCAVE STEP. A function that is
    `1/80` at `a`, at least `1/75` at `b`, within `1/2400` of `1/80` on the window
    `|β - a| ≤ w ⊆ [a - w, b]`, and whose logarithm is concave on `[a - w, b]`, with
    `b - a ≤ D`, rises on the window at the rate `(29/2400) log (32/31) / (D + w)` at least. -/
theorem lipschitz_below_of_logConcave_step {B : ℝ → ℝ} {a b w D : ℝ} (hw : 0 ≤ w)
    (hbar : B a = 1 / 80) (hdouble : 1 / 75 ≤ B b) (hab : a + w ≤ b) (hinc : b - a ≤ D)
    (hband : ∀ β, |β - a| ≤ w → |B β - 1 / 80| ≤ 1 / 2400)
    (hconc : ConcaveOn ℝ (Set.Icc (a - w) b) (fun β ↦ Real.log (B β))) :
    ∀ β β', |β - a| ≤ w → |β' - a| ≤ w →
      29 / 2400 * (Real.log (32 / 31) / (D + w)) * |β - β'| ≤ |B β - B β'| := by
  have _ := hbar
  have hlog : 0 < Real.log (32 / 31) := Real.log_pos (by norm_num)
  -- the band in two inequalities
  have hlo : ∀ β, |β - a| ≤ w → 29 / 2400 ≤ B β := fun β hβ ↦ by
    have := abs_le.mp (hband β hβ)
    linarith [this.1]
  have hhi : ∀ β, |β - a| ≤ w → B β ≤ 31 / 2400 := fun β hβ ↦ by
    have := abs_le.mp (hband β hβ)
    linarith [this.2]
  -- the window ends strictly below `b`
  have hab' : a + w < b := by
    refine lt_of_le_of_ne hab fun heq ↦ ?_
    have h1 : B (a + w) ≤ 31 / 2400 := hhi (a + w) (by
      rw [show a + w - a = w by ring, abs_of_nonneg hw])
    rw [heq] at h1
    linarith
  have hDw : 0 < D + w := by linarith
  -- the one-sided statement
  have key : ∀ x y, |x - a| ≤ w → |y - a| ≤ w → x < y →
      29 / 2400 * (Real.log (32 / 31) / (D + w)) * (y - x) ≤ B y - B x := by
    intro x y hx hy hxy
    have hxa := abs_le.mp hx
    have hya := abs_le.mp hy
    have hyb : y < b := by linarith [hya.2]
    have hxmem : x ∈ Set.Icc (a - w) b := ⟨by linarith [hxa.1], by linarith⟩
    have hbmem : b ∈ Set.Icc (a - w) b := ⟨by linarith, le_refl b⟩
    have hBx : 0 < B x := by linarith [hlo x hx]
    have hBy : 0 < B y := by linarith [hlo y hy]
    have hBb : 0 < B b := by linarith
    have hsl := hconc.slope_anti_adjacent hxmem hbmem hxy hyb
    -- the secant from `y` to `b`
    have hnum : Real.log (32 / 31) ≤ Real.log (B b) - Real.log (B y) := by
      have h1 : Real.log (1 / 75) ≤ Real.log (B b) :=
        Real.log_le_log (by norm_num) hdouble
      have h2 : Real.log (B y) ≤ Real.log (31 / 2400) := Real.log_le_log hBy (hhi y hy)
      have h3 : Real.log (1 / 75 : ℝ) - Real.log (31 / 2400) = Real.log (32 / 31) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hden0 : 0 < b - y := by linarith
    have hden : b - y ≤ D + w := by linarith [hya.1]
    have hsec : Real.log (32 / 31) / (D + w) ≤
        (Real.log (B b) - Real.log (B y)) / (b - y) := by
      rw [div_le_div_iff₀ hDw hden0]
      nlinarith [mul_le_mul_of_nonneg_left hden hlog.le,
        mul_le_mul_of_nonneg_right hnum hDw.le]
    -- the secant from `x` to `y` is at least as steep
    have hyx : 0 < y - x := by linarith
    have hΔ : Real.log (32 / 31) / (D + w) * (y - x) ≤ Real.log (B y) - Real.log (B x) :=
      (le_div_iff₀ hyx).mp (le_trans hsec hsl)
    have hγ0 : 0 ≤ Real.log (32 / 31) / (D + w) := (div_pos hlog hDw).le
    have hΔ0 : 0 ≤ Real.log (B y) - Real.log (B x) :=
      le_trans (mul_nonneg hγ0 hyx.le) hΔ
    -- from the logarithm back to `B`
    have hexp : B y = B x * Real.exp (Real.log (B y) - Real.log (B x)) := by
      rw [Real.exp_sub, Real.exp_log hBy, Real.exp_log hBx]
      field_simp
    have h1e : Real.log (B y) - Real.log (B x) + 1 ≤
        Real.exp (Real.log (B y) - Real.log (B x)) := Real.add_one_le_exp _
    have hrise : B x * (Real.log (B y) - Real.log (B x)) ≤ B y - B x := by
      have := mul_le_mul_of_nonneg_left h1e hBx.le
      rw [← hexp] at this
      linarith
    have hBx29 : (29 / 2400 : ℝ) ≤ B x := hlo x hx
    calc 29 / 2400 * (Real.log (32 / 31) / (D + w)) * (y - x)
        = 29 / 2400 * (Real.log (32 / 31) / (D + w) * (y - x)) := by ring
      _ ≤ 29 / 2400 * (Real.log (B y) - Real.log (B x)) :=
          mul_le_mul_of_nonneg_left hΔ (by norm_num)
      _ ≤ B x * (Real.log (B y) - Real.log (B x)) :=
          mul_le_mul_of_nonneg_right hBx29 hΔ0
      _ ≤ B y - B x := hrise
  intro β β' hβ hβ'
  rcases lt_trichotomy β β' with h | h | h
  · have hk := key β β' hβ hβ' h
    rw [abs_of_neg (sub_neg.mpr h)]
    have : B β' - B β ≤ |B β - B β'| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  · subst h
    simp
  · have hk := key β' β hβ' hβ h
    rw [abs_of_pos (sub_pos.mpr h)]
    exact le_trans hk (le_abs_self _)

/-! ## Section 2 (`LCS2`). The band from an upper bound of the slope -/

/-- **`LCS2` (`band_of_upper_slope`).** An upper bound `S` of the slope on the window, anchored
    at `a`, with `S w ≤ 1/2400`, keeps the function within `1/2400` of its value at `a`. -/
theorem band_of_upper_slope {B : ℝ → ℝ} {a w S : ℝ} (hS : 0 ≤ S) (hbar : B a = 1 / 80)
    (hup : ∀ β, |β - a| ≤ w → |B β - B a| ≤ S * |β - a|) (hSw : S * w ≤ 1 / 2400) :
    ∀ β, |β - a| ≤ w → |B β - 1 / 80| ≤ 1 / 2400 := by
  intro β hβ
  have h := hup β hβ
  rw [hbar] at h
  exact le_trans h (le_trans (mul_le_mul_of_nonneg_left hβ hS) hSw)

/-- **`LCS2` (`lipschitz_below_of_logConcave_step_of_upper_slope`).** THE STEP AS THE REPORT
    STATES IT: the doubling value `1/75 ≤ B b`, bounded increments `b - a ≤ D`, an upper bound
    `S` of the slope on the window with `S w ≤ 1/2400` and `a + w ≤ b`, and concavity of
    `log B` on the step give the lower bound of the slope on the whole window. -/
theorem lipschitz_below_of_logConcave_step_of_upper_slope {B : ℝ → ℝ} {a b w D S : ℝ}
    (hw : 0 ≤ w) (hS : 0 ≤ S) (hbar : B a = 1 / 80) (hdouble : 1 / 75 ≤ B b)
    (hab : a + w ≤ b) (hinc : b - a ≤ D)
    (hup : ∀ β, |β - a| ≤ w → |B β - B a| ≤ S * |β - a|) (hSw : S * w ≤ 1 / 2400)
    (hconc : ConcaveOn ℝ (Set.Icc (a - w) b) (fun β ↦ Real.log (B β))) :
    ∀ β β', |β - a| ≤ w → |β' - a| ≤ w →
      29 / 2400 * (Real.log (32 / 31) / (D + w)) * |β - β'| ≤ |B β - B β'| :=
  lipschitz_below_of_logConcave_step hw hbar hdouble hab hinc
    (band_of_upper_slope hS hbar hup hSw) hconc

/-! ## Section 3 (`LCS3`). The rise of the box test across one step -/

section Lie

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.ContinuumRungBridge4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.LastColdOneStepMatchingAtTheExactBar4D
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The box test of the side `2 ^ m * M₀` at the last cold coupling of the doubled side is at
    least `1/75`: the library's doubling law, read at the dyadic schedule. -/
theorem one_div_seventy_five_le_at_next_lastCold (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} (hM₀ : 0 < M₀) (m : ℕ) :
    (1 / 75 : ℝ) ≤ swapDefect4D G L.carrier.wilsonPlaq
      (dyadicLastColdSchedule G L M₀ (m + 1)) (2 ^ m * M₀) := by
  have hN : 0 < 2 ^ m * M₀ := Nat.mul_pos (pow_pos two_pos m) hM₀
  have h := one_div_seventy_five_le_at_lastColdOf_double G L hN
  have e : dyadicLastColdSchedule G L M₀ (m + 1) = lastColdOf G L (2 * (2 ^ m * M₀)) := by
    unfold dyadicLastColdSchedule dyadicConfBase
    congr 1
    ring
  rw [e]
  exact h

/-- **`LCS3` (`step_rise_ge`).** The box test of the side `2 ^ m * M₀` rises by at least
    `1/1200` from the last cold coupling of that side to the last cold coupling of the doubled
    side. -/
theorem step_rise_ge (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (m : ℕ) :
    (1 / 1200 : ℝ) ≤
      swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ (m + 1))
          (2 ^ m * M₀) -
        swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ m) (2 ^ m * M₀) := by
  have h1 := one_div_seventy_five_le_at_next_lastCold L hM₀ m
  have h2 := swapDefect4D_dyadicLastCold_eq_bar L hM₀ m
  rw [h2]
  linarith

/-- **`LCS3` (`step_gain_ge_of_upper_slope`).** THE DUAL DIRECTION: an upper bound `S > 0` of
    the difference quotient of the box test between the two last cold couplings of one step
    forces the gain of the step to be at least `1 / (1200 S)`. -/
theorem step_gain_ge_of_upper_slope (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ}
    (hM₀ : 0 < M₀) (m : ℕ) {S : ℝ} (hS : 0 < S)
    (hup : swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ (m + 1))
          (2 ^ m * M₀) -
        swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ m) (2 ^ m * M₀) ≤
      S * (dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m)) :
    1 / (1200 * S) ≤ dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m := by
  have h := le_trans (step_rise_ge L hM₀ m) hup
  rw [div_le_iff₀ (by positivity)]
  nlinarith [h]

/-! ## Section 4 (`LCS4`). Root 1080's clause `hslope` -/

/-- **`LCS4` (`hslope_of_logConcave_steps`).** ROOT 1080'S CLAUSE `hslope` FROM THE LOG-CONCAVE
    STEP. FROM `m₀` on: the window of half width `w` about the last cold coupling of the side
    `2 ^ m * M₀` ends at or below the next last cold coupling, the increment of the schedule is
    at most `D`, the box test stays within `1/2400` of the bar on the window, and its logarithm
    is concave in the coupling from the cold edge of the window to the next last cold coupling:
    the clause `hslope` of `clayComplete4D_of_lastCold_oneStep_matching_at_the_bar` holds with
    `κ = (29/2400) log (32/31) / (D + w)`, and this `κ` is positive. -/
theorem hslope_of_logConcave_steps (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ}
    (hM₀ : 0 < M₀) {w D : ℝ} (hw : 0 ≤ w) (hDw : 0 < D + w) (m₀ : ℕ)
    (hwin : ∀ m, m₀ ≤ m →
      dyadicLastColdSchedule G L M₀ m + w ≤ dyadicLastColdSchedule G L M₀ (m + 1))
    (hinc : ∀ m, m₀ ≤ m →
      dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m ≤ D)
    (hband : ∀ m, m₀ ≤ m → ∀ β, |β - dyadicLastColdSchedule G L M₀ m| ≤ w →
      |swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀) - 1 / 80| ≤ 1 / 2400)
    (hconc : ∀ m, m₀ ≤ m →
      ConcaveOn ℝ (Set.Icc (dyadicLastColdSchedule G L M₀ m - w)
          (dyadicLastColdSchedule G L M₀ (m + 1)))
        (fun β ↦ Real.log (swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀)))) :
    0 < 29 / 2400 * (Real.log (32 / 31) / (D + w)) ∧
      ∀ m, m₀ ≤ m → ∀ β β',
        |β - dyadicLastColdSchedule G L M₀ m| ≤ w →
        |β' - dyadicLastColdSchedule G L M₀ m| ≤ w →
        29 / 2400 * (Real.log (32 / 31) / (D + w)) * |β - β'| ≤
          |swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀) -
            swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ m * M₀)| := by
  refine ⟨mul_pos (by norm_num) (div_pos (Real.log_pos (by norm_num)) hDw), ?_⟩
  intro m hm β β' hβ hβ'
  exact lipschitz_below_of_logConcave_step
    (B := fun β ↦ swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀)) hw
    (swapDefect4D_dyadicLastCold_eq_bar L hM₀ m)
    (one_div_seventy_five_le_at_next_lastCold L hM₀ m) (hwin m hm) (hinc m hm)
    (hband m hm) (hconc m hm) β β' hβ hβ'

end Lie

end

end Aperanton.SlopeAtTheBarFromTheLogConcaveStep4D
