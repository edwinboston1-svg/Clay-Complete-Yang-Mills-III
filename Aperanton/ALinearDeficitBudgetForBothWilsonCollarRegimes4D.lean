/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D

/-!
# One deficit budget for the two collar estimates

The sixth power at the switch pays for the fifth power of
the chart radius estimate and one power of the scale index.
This yields an explicit common threshold for all scales.
-/
namespace Aperanton.ALinearDeficitBudgetForBothWilsonCollarRegimes4D

open Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D

set_option autoImplicit false
noncomputable section

def collarThreshold (τ : ℝ) (j : ℕ) (β : ℝ) := τ * ((j + 1 : ℕ) : ℝ) / β

theorem threshold_payment (τ : ℝ) (j : ℕ) {β : ℝ} (hb : 0 < β) :
    β * collarThreshold τ j β = τ * ((j + 1 : ℕ) : ℝ) := by
  unfold collarThreshold
  field_simp

theorem linear_threshold {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    {c w T r : ℝ} (hc : 0 < c) (hw : 0 < w) (hT : 0 < T) (hr : 0 < r) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (j : ℕ) (β : ℝ), c * ((j + 1 : ℕ) : ℝ) ≤ β →
      0 < collarThreshold τ j β ∧ collarThreshold τ j β ≤ T ∧
      ((k : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 6 ≤ w * β →
        12 * (2 * ((d * (j + 1) : ℕ) : ℝ) + 1) ^ 2 *
          Real.sqrt (2 * ((d * (j + 1) : ℕ) : ℝ)) * Real.sqrt (collarThreshold τ j β) ≤ r) := by
  let A := 23328 * (d : ℝ) ^ 5
  have hA : 0 < A := by unfold A; positivity
  let τ := min (T * c) (r ^ 2 / (A * w))
  have ht : 0 < τ := by unfold τ; positivity
  refine ⟨τ, ht, fun j β hβ ↦ ?_⟩
  let x := ((j + 1 : ℕ) : ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hb := (mul_pos hc hx).trans_le hβ
  have ht' : 0 < collarThreshold τ j β := div_pos (mul_pos ht hx) hb
  refine ⟨ht', (div_le_iff₀ hb).mpr ?_, fun hswitch ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hx.le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hβ hT.le)
  apply linearChartCap_of_pow_five_mul_le hd hr.le ht'.le
  have hx6 : x ^ 6 ≤ w * β :=
    (le_mul_of_one_le_left (by positivity : 0 ≤ x ^ 6)
      (by exact_mod_cast (show 1 ≤ k from hk) : (1 : ℝ) ≤ k)).trans hswitch
  have htw : τ * (A * w) ≤ r ^ 2 :=
    (le_div_iff₀ (mul_pos hA hw)).mp (min_le_right _ _)
  calc
    23328 * ((d * (j + 1) : ℕ) : ℝ) ^ 5 * collarThreshold τ j β =
        τ * A * (x ^ 6 / β) := by
      rw [collarThreshold, Nat.cast_mul]
      unfold A x
      ring
    _ ≤ τ * A * w := mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mpr hx6) (by positivity)
    _ ≤ r ^ 2 := by rwa [mul_assoc]

end
end Aperanton.ALinearDeficitBudgetForBothWilsonCollarRegimes4D
