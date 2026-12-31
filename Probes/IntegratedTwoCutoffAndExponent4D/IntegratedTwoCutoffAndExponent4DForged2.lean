/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntegratedTwoCutoffAndExponent4D

/-!
# Forged Control 2 (`linkHaar4D SU2Group` Negative `θ` in `ITCE2`)
-/

set_option autoImplicit false

namespace Aperanton.IntegratedTwoCutoffAndExponent4DForged2

open MeasureTheory Finset
open Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.IntegratedTwoCutoffAndExponent4D

/-- Forged2 (lattice-measure control): weakens `0 ≤ θ` to `-1 ≤ θ` (`hθ_bad`) on
    `linkHaar4D SU2Group (cube4 2)` in `seamRP_chessboard_exp_rarity_le`. Must fail with
    `LEAN_RC=1` and `0` `?m`. -/
theorem forged_su2_seamRP_neg_theta_rarity
    (Y : Site4D (cube4 2) → (Link4D (cube4 2) → SU2Group) → ℝ)
    {θ t₀ C₀ : ℝ} (hθ_bad : -1 ≤ θ)
    (hE_int : ∀ F : Site4D (cube4 2) → Bool,
      Integrable (fun U ↦ ∏ x : Site4D (cube4 2), if F x then Real.exp (θ * Y x U) else 1)
        (linkHaar4D SU2Group (cube4 2)))
    (hE_shift : ∀ (F : Site4D (cube4 2) → Bool) (μ_ax : Fin 4) (s : ZMod (cube4 2 μ_ax)),
      (∫ U, (∏ x : Site4D (cube4 2), if F (Function.update x μ_ax (x μ_ax + s))
        then Real.exp (θ * Y x U) else 1) ∂(linkHaar4D SU2Group (cube4 2))) =
      ∫ U, (∏ x : Site4D (cube4 2), if F x then Real.exp (θ * Y x U) else 1)
        ∂(linkHaar4D SU2Group (cube4 2)))
    (hE_seam : ∀ (F : Site4D (cube4 2) → Bool) (μ_ax : Fin 4),
      (∫ U, (∏ x : Site4D (cube4 2), if F x then Real.exp (θ * Y x U) else 1)
        ∂(linkHaar4D SU2Group (cube4 2))) ^ 2 ≤
        (∫ U, (∏ x : Site4D (cube4 2), if (if (x μ_ax).val < 1 then F x
            else F (Function.update x μ_ax
              (((cube4 2 μ_ax - 1 - (x μ_ax).val : ℕ) : ZMod (cube4 2 μ_ax)))))
          then Real.exp (θ * Y x U) else 1) ∂(linkHaar4D SU2Group (cube4 2))) *
        (∫ U, (∏ x : Site4D (cube4 2), if (if (x μ_ax).val < 1
            then F (Function.update x μ_ax
              (((cube4 2 μ_ax - 1 - (x μ_ax).val : ℕ) : ZMod (cube4 2 μ_ax))))
            else F x)
          then Real.exp (θ * Y x U) else 1) ∂(linkHaar4D SU2Group (cube4 2))))
    (hall_exp : (∫ U, (∏ x : Site4D (cube4 2), Real.exp (θ * Y x U))
      ∂(linkHaar4D SU2Group (cube4 2))) ≤
      Real.exp (C₀ * (Fintype.card (Site4D (cube4 2)) : ℝ)))
    (J : Finset (Site4D (cube4 2)))
    (hJ_meas : MeasurableSet {U : Link4D (cube4 2) → SU2Group | ∀ x ∈ J, t₀ ≤ Y x U}) :
    (linkHaar4D SU2Group (cube4 2)
      {U : Link4D (cube4 2) → SU2Group | ∀ x ∈ J, t₀ ≤ Y x U}).toReal ≤
      Real.exp (-((θ * t₀ - C₀) * (J.card : ℝ))) := by
  have hf : 0 ≤ θ → (linkHaar4D SU2Group (cube4 2)
      {U : Link4D (cube4 2) → SU2Group | ∀ x ∈ J, t₀ ≤ Y x U}).toReal ≤
      Real.exp (-((θ * t₀ - C₀) * (J.card : ℝ))) := fun hθ ↦
    (seamRP_chessboard_exp_rarity_le (linkHaar4D SU2Group (cube4 2)) (n := fun _ ↦ 1)
      (fun _ ↦ by decide) (fun _ ↦ rfl) Y hθ hE_int hE_shift hE_seam hall_exp J hJ_meas).2
  exact hf hθ_bad

end Aperanton.IntegratedTwoCutoffAndExponent4DForged2
