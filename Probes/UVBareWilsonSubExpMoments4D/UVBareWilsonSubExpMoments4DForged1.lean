/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVBareWilsonSubExpMoments4D

set_option autoImplicit false

namespace Aperanton.UVBareWilsonSubExpMoments4DForged1

open Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVBareWilsonSubExpMoments4D

/-- Forged1 (lattice-measure control): weakens `1 ≤ β` to `0 ≤ β` (`hβ_bad`) on `SU2Group`
    `ymExpect4D` in `bareWilson_plaqDeficit_shifted_mgf_and_moments_le`. Must fail with
    `LEAN_RC=1` and `0` `?m`. -/
theorem forged_bareWilson_plaqDeficit_zero_beta
    {β : ℝ} (hβ_bad : 0 ≤ β) (p : Plaquette4D (cube4 2)) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (cube4 2)
          (fun U ↦ ((2 : ℝ) -
            su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (plaquetteHolonomy4D U p))) ≤
        (A_G * (1 + Real.log β) + 2) / β := by
  obtain ⟨A_G, hAG, hbd⟩ :=
    bareWilson_plaqDeficit_shifted_mgf_and_moments_le su2IsCompactConnectedSimpleLieGroup
  refine ⟨A_G, hAG, ?_⟩
  have hf := hbd (N := cube4 2) (fun _ ↦ 1) (fun _ ↦ rfl) (β := β)
  have hf1 := fun h ↦ (hf h p).2.1
  exact hf1 hβ_bad

end Aperanton.UVBareWilsonSubExpMoments4DForged1
