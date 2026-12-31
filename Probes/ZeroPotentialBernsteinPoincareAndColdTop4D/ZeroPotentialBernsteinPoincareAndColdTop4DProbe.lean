/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive Probe for `Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4D`

Instantiates `ZPBP1a`, `ZPBP1b`, `ZPBP3`, and `ZPBP4` on `SUNGroup 2`.

## What this file does not prove

Probe instantiation only; `(UNB)` is not proved and `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4DProbe

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D
open Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4D

/-- `ZPBP1`: Concrete `16 ^ (-K m)` UV-to-macroscopic ratio squeeze along `K m = m + 3`. -/
theorem probe_uv_div_top_squeeze (m : ℕ) :
    (((1 : ℕ) : ℝ) /
      (dyadicTopSixteenth (twoLoopTorusSide 16 (fun k ↦ k + 3) m) 1 le_rfl : ℝ)) ^ 4 ≤
      ((1 : ℝ) / (2 * 1)) ^ 4 * (1 / 16 : ℝ) ^ (m + 3) := by
  refine uvRadius_div_dyadicTopSixteenth_pow4_le one_pos zero_le_one 16
    (fun k ↦ k + 3) m 1 le_rfl (by omega) ?_
  unfold twoLoopSpacing dyadicConfBase
  have hpos : (16 : ℝ) ≤ ((2 ^ m * 16 : ℕ) : ℝ) := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    exact_mod_cast (by omega : 16 ≤ 2 ^ m * 16)
  push_cast at hpos ⊢
  rw [one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- `ZPBP4`: Concrete `SUNGroup 2` terminal `ymExpect4D ≤ 2` bound on `plaqCubeCellField`. -/
theorem probe_su2_terminal_cell_le_two (β : ℝ) :
    ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq β (cube4 16)
      (fun U ↦ Real.exp ((1 : ℝ) * ballIncrement (SUNGroup 2)
        (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq β 16 8 (16 / 2) 0
        (plaqCubeCellField (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq 0) U)) ≤ 2 := by
  refine terminal_ballIncrement_exp_le_two_of_bdd (SUNGroup 2)
    (continuous_charPlaq (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).rep)
    β (R := 1) (le_refl 1) (by decide : 8 ≤ 16 / 2) 0
    (continuous_plaqCubeCellField
      (continuous_charPlaq (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).rep) 0)
    (C_sh := 1) (B_top := 0) one_pos le_rfl (by norm_num) (fun V ↦ ?_) (by norm_num)
  unfold ballIncrement
  have h16 : 16 / 2 = 8 := rfl
  rw [h16, sub_self, abs_zero]

/-- `ZPBP3`: Signature check on `SUNGroup 2`. -/
theorem probe_zpbp3_ag : ∃ A_G : ℝ, 1 ≤ A_G := by
  obtain ⟨A_G, hAG, _⟩ :=
    zeroPotential_bernstein_shells_and_macro_top_discharges_hoffB
      (sunIsCompactConnectedSimpleLieGroup 2 (by decide))
  exact ⟨A_G, hAG⟩

end Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4DProbe
