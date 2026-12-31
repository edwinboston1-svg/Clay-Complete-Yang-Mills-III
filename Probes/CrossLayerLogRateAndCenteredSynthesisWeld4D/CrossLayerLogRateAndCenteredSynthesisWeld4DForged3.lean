/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D

/-!
# Forged Control 3: `Tapered Theorem TB` Gap `<` Bent to `≤`
-/

set_option autoImplicit false

open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D

example
    (ε_tap : ℝ)
    (hTB_bad :
      ε_tap * ((24 : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * 1 * (1 - 2 * (2 * ((24 : ℕ) : ℝ) + 1) / (200 + 1))) :
    0 < (((1 / 2 : ℝ) * 1 * (1 - 2 * (2 * ((24 : ℕ) : ℝ) + 1) / (200 + 1)) -
          ε_tap * ((24 : ℕ) : ℝ)) /
        (1 + 2 * (1 / 2 : ℝ) * 1 / (200 + 1))) := by
  have hr₀ : 1 ≤ (417 : ℕ) := by norm_num
  have hβ : (0 : ℝ) ≤ 10 := by norm_num
  have hC : (0 : ℝ) ≤ 1 := by norm_num
  have hB : (0 : ℝ) ≤ 1 := by norm_num
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hγ : (0 : ℝ) ≤ 1 := by norm_num
  have hθ : (0 : ℝ) < 200 := by norm_num
  have hv : (0 : ℝ) ≤ 1 := by norm_num
  exact (@exists_exitSide_of_taperedTypicalBoundary_rate 2 417 8 24 hr₀
    10 1 1 (1 / 2) 1 ε_tap 200 1 hβ hC hB hc hγ hθ hv hTB_bad).1
