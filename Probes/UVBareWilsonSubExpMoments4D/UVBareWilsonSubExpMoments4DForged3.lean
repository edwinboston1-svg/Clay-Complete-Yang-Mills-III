/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVBareWilsonSubExpMoments4D

set_option autoImplicit false

namespace Aperanton.UVBareWilsonSubExpMoments4DForged3

open Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.UVBareWilsonSubExpMoments4D

/-- Forged3 (lattice-measure control): weakens `R + 1 < 2 * m_half` to `R + 1 ≤ 2 * m_half`
    (`hRM_bad`) on `SU2Group` `boxAxialGauge4D` in
    `bareWilson_boxAxialGauge_link_subexp_moments_le`. Must fail with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_bareWilson_axialGauge_wrap_radius
    {m_half R : ℕ} [NeZero m_half] (hRM_bad : R + 1 ≤ 2 * m_half)
    (z₀ : Site4D (cube4 (2 * m_half))) (μ : Fin 4) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1
          (cube4 (2 * m_half))
          (fun U ↦ ((2 : ℝ) -
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (boxAxialGauge4D U z₀ (z₀, μ))) ^ 2) ≤
        3 * (3 * (R : ℝ) * ((boxPlaqs4D (2 * m_half) R z₀).card : ℝ) *
          (2 * A_G * (1 + Real.log 1) / 1)) ^ 2 * (Nat.factorial 2 : ℝ) := by
  obtain ⟨A_G, hAG, hbd⟩ :=
    bareWilson_boxAxialGauge_link_subexp_moments_le su2IsCompactConnectedSimpleLieGroup
  have hz : ∀ α : Fin 4, relBoxCoord4D z₀ z₀ α ≤ R := fun α ↦ by
    unfold relBoxCoord4D; simp
  refine ⟨A_G, hAG, ?_⟩
  have hf := hbd (m_half := m_half) (R := R)
  have hf1 := fun h ↦ (hf h z₀ z₀ hz μ le_rfl (by decide : 1 ≤ 2)).1
  exact hf1 hRM_bad

end Aperanton.UVBareWilsonSubExpMoments4DForged3
