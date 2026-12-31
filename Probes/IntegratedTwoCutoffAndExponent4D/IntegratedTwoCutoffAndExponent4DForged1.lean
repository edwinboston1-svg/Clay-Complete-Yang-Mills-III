/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntegratedTwoCutoffAndExponent4D

/-!
# Forged Control 1 (`linkHaar4D SU2Group` Budget `1` vs `1 / 4` in `ITCE1`)
-/

set_option autoImplicit false

namespace Aperanton.IntegratedTwoCutoffAndExponent4DForged1

open MeasureTheory
open Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.IntegratedTwoCutoffAndExponent4D

/-- Forged1 (lattice-measure control): weakens `η_X + η_Ξ ≤ 1 / 4` to `η_X + η_Ξ ≤ 1` (`hbad`)
    on `linkHaar4D SU2Group (cube4 2)` in `integrated_twoCutoff_logPartition_diff_le`. Must fail
    with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_su2_twoCutoff_logPartition_budget_one
    {X₁ X₂ Ξ₁ Ξ₂ : (Link4D (cube4 2) → SU2Group) → ℝ}
    {η_X η_Ξ : ℝ} (hηX : 0 ≤ η_X) (hηΞ : 0 ≤ η_Ξ)
    (hΞ₁_nn : ∀ U, 0 ≤ Ξ₁ U)
    (hX_diff : ∀ U, |X₂ U - X₁ U| ≤ η_X)
    (hint₁ : Integrable (fun U ↦ Real.exp (X₁ U) * Ξ₁ U) (linkHaar4D SU2Group (cube4 2)))
    (hint₂ : Integrable (fun U ↦ Real.exp (X₂ U) * Ξ₂ U) (linkHaar4D SU2Group (cube4 2)))
    (hint_diff : Integrable (fun U ↦ Real.exp (X₁ U) * |Ξ₂ U - Ξ₁ U|)
      (linkHaar4D SU2Group (cube4 2)))
    (hZ₁_pos : 0 < ∫ U, Real.exp (X₁ U) * Ξ₁ U ∂(linkHaar4D SU2Group (cube4 2)))
    (hcover : (∫ U, Real.exp (X₁ U) * |Ξ₂ U - Ξ₁ U| ∂(linkHaar4D SU2Group (cube4 2))) /
        (∫ U, Real.exp (X₁ U) * Ξ₁ U ∂(linkHaar4D SU2Group (cube4 2))) ≤ Real.exp η_Ξ - 1)
    (hbad : η_X + η_Ξ ≤ 1) :
    0 < ∫ U, Real.exp (X₂ U) * Ξ₂ U ∂(linkHaar4D SU2Group (cube4 2)) ∧
    |Real.log (∫ U, Real.exp (X₂ U) * Ξ₂ U ∂(linkHaar4D SU2Group (cube4 2))) -
      Real.log (∫ U, Real.exp (X₁ U) * Ξ₁ U ∂(linkHaar4D SU2Group (cube4 2)))| ≤
      2 * (η_X + η_Ξ) := by
  have hf := (integrated_twoCutoff_logPartition_diff_le hηX hηΞ hΞ₁_nn hX_diff hint₁ hint₂
    hint_diff hZ₁_pos hcover).2.1
  exact hf hbad

end Aperanton.IntegratedTwoCutoffAndExponent4DForged1
