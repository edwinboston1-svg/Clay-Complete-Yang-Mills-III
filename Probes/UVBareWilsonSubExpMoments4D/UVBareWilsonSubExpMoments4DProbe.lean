/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVBareWilsonSubExpMoments4D

set_option autoImplicit false

namespace Aperanton.UVBareWilsonSubExpMoments4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.UVBareWilsonSubExpMoments4D

noncomputable section

/-- `k1`: Concrete `SU2Group` shifted MGF (`≤ 2`) and `k = 2` plaquette-deficit moment on `cube4 2`
    at `β = 1`. -/
theorem k1_su2_bareWilson_plaqDeficit_shifted_mgf_and_k2 (p : Plaquette4D (cube4 2)) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1 (cube4 2)
          (fun U ↦ Real.exp (1 * max 0 (((2 : ℝ) -
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (plaquetteHolonomy4D U p)) -
            A_G * (1 + Real.log 1) / 1))) ≤ 2 ∧
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1 (cube4 2)
          (fun U ↦ ((2 : ℝ) -
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (plaquetteHolonomy4D U p)) ^ 2) ≤
        3 * (2 * A_G * (1 + Real.log 1) / 1) ^ 2 * (Nat.factorial 2 : ℝ) := by
  obtain ⟨A_G, hAG, hbd⟩ :=
    bareWilson_plaqDeficit_shifted_mgf_and_moments_le su2IsCompactConnectedSimpleLieGroup
  have h1 := hbd (N := cube4 2) (fun _ ↦ 1) (fun _ ↦ rfl) le_rfl p
  exact ⟨A_G, hAG, h1.1, h1.2.2 2⟩

/-- `k2`: Concrete `SU2Group` centered `24`-plaquette cube-cell `L^2` moment on `cube4 2` at
    `β = 2`. -/
theorem k2_su2_bareWilson_centered_plaqCubeCell_k2 (x : Site4D (cube4 2)) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 2 (cube4 2)
          (fun U ↦ |plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq x U -
            fieldMean su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 2 (cube4 2)
              (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)| ^ 2) ≤
        6 * (2 * A_G * (1 + Real.log 2) / ((2 : ℝ) * 2)) ^ 2 * (Nat.factorial 2 : ℝ) := by
  obtain ⟨A_G, hAG, hbd⟩ :=
    bareWilson_plaqCubeCell_and_centered_subexp_moments_le su2IsCompactConnectedSimpleLieGroup
  have h1 := hbd (N := cube4 2) (fun _ ↦ 1) (fun _ ↦ rfl) (β := 2) (by norm_num) x
    (by decide : 1 ≤ 2)
  exact ⟨A_G, hAG, h1.2⟩

/-- `k3`: Concrete `SU2Group` contractible `boxAxialGauge4D` link deficit `L^2` moment on
    `cube4 (2 * 2)` (`m_half = 2`, `R = 1`, `R + 1 = 2 < 4`). -/
theorem k3_su2_bareWilson_boxAxialGauge_link_k2 (z₀ : Site4D (cube4 (2 * 2))) (μ : Fin 4) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1 (cube4 (2 * 2))
          (fun U ↦ ((su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) -
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (boxAxialGauge4D U z₀ (z₀, μ))) ^ 2) ≤
        3 * (3 * ((1 : ℕ) : ℝ) * ((boxPlaqs4D (2 * 2) 1 z₀).card : ℝ) *
          (2 * A_G * (1 + Real.log 1) / 1)) ^ 2 * (Nat.factorial 2 : ℝ) := by
  obtain ⟨A_G, hAG, hbd⟩ :=
    bareWilson_boxAxialGauge_link_subexp_moments_le su2IsCompactConnectedSimpleLieGroup
  have hz : ∀ α : Fin 4, relBoxCoord4D z₀ z₀ α ≤ 1 := fun α ↦ by
    unfold relBoxCoord4D; simp
  have h1 := hbd (m_half := 2) (R := 1) (by decide) z₀ z₀ hz μ le_rfl (by decide : 1 ≤ 2)
  exact ⟨A_G, hAG, h1.1⟩

/-- `k4`: Two-sided controls: bare-Wilson `(1 * (1 + Real.log β) / β)^2 * 2! → 0` vs
    `16^m`-rescaled `canonicalCubeScale 1 (twoLoopSpacing 1 2) m * ((1 + log β_m) / β_m) → +∞`. -/
theorem k4_bareWilson_decay_vs_16m_divergence :
    Tendsto (fun β : ℝ ↦ ((1 : ℝ) * (1 + Real.log β) / β) ^ 2 * (Nat.factorial 2 : ℝ))
      atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ ↦ canonicalCubeScale 1 (twoLoopSpacing 1 2) m *
      ((1 + Real.log (max 1 (1 + 1 * (m : ℝ)))) / max 1 (1 + 1 * (m : ℝ))))
      atTop atTop :=
  ⟨su2_large_beta_subexp_decay_vs_unrescaled_16m_foils.1 one_pos (by decide : 1 ≤ 2),
    su2_large_beta_subexp_decay_vs_unrescaled_16m_foils.2 one_pos one_pos (by decide) one_pos
      zero_le_one⟩

end

end Aperanton.UVBareWilsonSubExpMoments4DProbe
