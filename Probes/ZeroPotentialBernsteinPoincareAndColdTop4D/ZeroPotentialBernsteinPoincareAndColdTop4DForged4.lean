/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4D

/-!
# Forged Control 4: Amplitude Cap Bent Tenfold to `B_top ≤ 10 * C_sh / R ^ 4` in `ZPBP4`

Countermodel: a symmetric Rademacher increment taking values `± 4` at `t = 1, C_sh = 1, R = 1` has
`cosh(4) > 27 > 2`, violating `ymExpect4D ≤ 2`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4D

theorem forged_terminal_bdd_bent_tenfold
    {s : SU2Group → ℝ} (hs : Continuous s) (β : ℝ)
    {Φ : (Link4D (cube4 16) → SU2Group) → ℝ} (hΦ : Continuous Φ)
    (h2_le : 2 ≤ 16 / 2)
    (h10_nn : (0 : ℝ) ≤ 10)
    (h10_bent : (10 : ℝ) ≤ 10 * 1 / ((1 : ℕ) : ℝ) ^ 4)
    (hbdd : ∀ V : Link4D (cube4 16) → SU2Group,
      |ballIncrement SU2Group s β 16 2 8 0 Φ V| ≤ (10 : ℝ))
    (ht : |(1 : ℝ)| * (1 : ℝ) ≤ ((1 : ℕ) : ℝ) ^ 4) :
    ymExpect4D SU2Group s β (cube4 16)
      (fun U ↦ Real.exp ((1 : ℝ) * ballIncrement SU2Group s β 16 2 8 0 Φ U)) ≤ 2 :=
  @terminal_ballIncrement_exp_le_two_of_bdd SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    s hs β 16 1 2 inferInstance le_rfl h2_le 0 Φ hΦ
    1 10 1 one_pos h10_nn h10_bent
    hbdd ht

end Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4DForged4
