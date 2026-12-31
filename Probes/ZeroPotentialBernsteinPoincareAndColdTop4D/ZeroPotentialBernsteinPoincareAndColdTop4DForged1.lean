/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4D

/-!
# Forged Control 1 (`Rule 15.6`): `|t| * C_sh ≤ R ^ 4` Bent to `|t| * C_sh ≤ 10 * R ^ 4` in `ZPBP2b`

Countermodel: when `b_top = (1 / 2) * C_sh / R ^ 4` and `t = 4 * R ^ 4 / C_sh`, we have
`|t| * b_top = 2 > 1`, crossing the Bernstein exponential pole (`1 - |t| * b_top < 0`).

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4D

theorem forged_bernstein_pole_bent_tenfold
    {s : SU2Group → ℝ} (hs : Continuous s) (β : ℝ)
    {Φ : (Link4D (cube4 16) → SU2Group) → ℝ} (hΦ : Continuous Φ)
    (hΦ_bdd : ∀ U, |Φ U| ≤ (1 : ℝ))
    (h2_le : 2 ≤ 16 / 2)
    (hhalf_nn : (0 : ℝ) ≤ 1 / 2)
    (hhalf_le : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * 1 / ((1 : ℕ) : ℝ) ^ 4)
    {t : ℝ} (ht_bent : |t| * (1 : ℝ) ≤ 10 * ((1 : ℕ) : ℝ) ^ 4)
    (hmom : ∀ k : ℕ, 2 ≤ k →
      ymExpect4D SU2Group s β (cube4 16)
        (fun V ↦ |ballIncrement SU2Group s β 16 2 8 0 Φ V| ^ k) ≤
          ((k.factorial : ℝ) / 2) * ((1 / 2 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (k - 2)) :
    ymExpect4D SU2Group s β (cube4 16)
      (fun U ↦ Real.exp (t * ballIncrement SU2Group s β 16 2 8 0 Φ U)) ≤ 5 / 4 ∧
    ymExpect4D SU2Group s β (cube4 16)
      (fun U ↦ Real.exp (t * ballIncrement SU2Group s β 16 2 8 0 Φ U)) ≤ 2 :=
  @ymExpect4D_exp_terminal_ballIncrement_le_two_of_bernstein SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    s hs β 16 1 2 inferInstance le_rfl h2_le 0 Φ hΦ 1 zero_le_one hΦ_bdd
    1 (1 / 2) (1 / 2) t one_pos hhalf_nn hhalf_nn
    hhalf_le hhalf_le ht_bent hmom

end Aperanton.ZeroPotentialBernsteinPoincareAndColdTop4DForged1
