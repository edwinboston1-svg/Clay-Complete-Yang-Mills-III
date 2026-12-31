import Aperanton.AmosBoundsAllOrdersAndOneLinkRate4D

/-! Known answers of `AmosBoundsAllOrdersAndOneLinkRate4D`, as staked in section 31.3 of the
pair-tensor page before the first compile: the level of the dimension one is zero; at the order
`n = 0` Amos' upper bound reads `κ K_0 ≤ κ J_0`; the constant of Theorem A against its
denominator; the floor of one quotient is `arsinh (1 / β)`.  Added with the module's last part:
the pair floor at its first instance (the dimension three against twice the dimension two). -/

set_option autoImplicit false

open Real
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.AmosBoundsAllOrdersAndOneLinkRate4D

noncomputable section

/-- Known answer: the level of the dimension one is zero. -/
example (β : ℝ) : linkEnergy 0 β = 0 := by simp [linkEnergy]

/-- Known answer: at the order `n = 0` the upper bound reads `κ K_0 ≤ κ J_0`. -/
example {κ : ℝ} (hκ : 0 ≤ κ) : κ * hbK 0 κ ≤ κ * hbJ 0 κ := by
  have h := amos_upper 0 hκ
  have e : Real.sqrt (κ ^ 2 + (((0 : ℕ) : ℝ) / 2) ^ 2) - ((0 : ℕ) : ℝ) / 2 = κ := by
    simp [Real.sqrt_sq hκ]
  rw [e] at h
  exact h

/-- Known answer: the constant of Theorem A times its denominator is one. -/
example {β : ℝ} (hβ : 0 < β) : kappaA β * (β * linkStep β) = 1 := by
  have h := (mul_pos hβ (linkStep_pos hβ)).ne'
  unfold kappaA
  exact one_div_mul_cancel h

/-- Known answer: the floor of one quotient is `arsinh (1 / β)`. -/
example {β : ℝ} (hβ : 0 < β) : linkStep β = Real.arsinh (1 / β) := linkStep_eq_arsinh hβ

/-- The pair floor at its first instance: the level of the dimension three is at least twice the
    level of the dimension two. -/
example {β : ℝ} (hβ : 0 < β) : 2 * linkEnergy 1 β ≤ linkEnergy 2 β := by
  have h := linkEnergy_superadditive 1 1 hβ
  have e : (1 : ℕ) + 1 = 2 := rfl
  rw [e] at h
  linarith

/-- Theorem A at the dimension two, in one line. -/
example {β : ℝ} (hβ : 0 < β) : -(deriv (linkEnergy 1) β) ≤ kappaA β * linkEnergy 1 β :=
  oneLink_rate 1 le_rfl hβ

end
