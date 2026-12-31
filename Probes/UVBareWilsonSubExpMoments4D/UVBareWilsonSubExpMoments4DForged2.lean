/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVBareWilsonSubExpMoments4D

set_option autoImplicit false

namespace Aperanton.UVBareWilsonSubExpMoments4DForged2

open Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.UVBareWilsonSubExpMoments4D

/-- Forged2 (lattice-measure control): weakens `1 ≤ k` to `0 ≤ k` (`hk_bad`) on `SU2Group`
    `plaqCubeCellField` in `bareWilson_plaqCubeCell_and_centered_subexp_moments_le`. Must fail with
    `LEAN_RC=1` and `0` `?m`. -/
theorem forged_bareWilson_cubeCell_zero_order
    (x : Site4D (cube4 2)) {k : ℕ} (hk_bad : 0 ≤ k) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1 (cube4 2)
          (fun U ↦ |1 - plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq x
            U| ^ k) ≤
        3 * (2 * A_G * (1 + Real.log 1) / ((2 : ℝ) * 1)) ^ k * (k.factorial : ℝ) := by
  obtain ⟨A_G, hAG, hbd⟩ :=
    bareWilson_plaqCubeCell_and_centered_subexp_moments_le su2IsCompactConnectedSimpleLieGroup
  refine ⟨A_G, hAG, ?_⟩
  have hf := hbd (N := cube4 2) (fun _ ↦ 1) (fun _ ↦ rfl) le_rfl x (k := k)
  have hf1 := fun h ↦ (hf h).1
  exact hf1 hk_bad

end Aperanton.UVBareWilsonSubExpMoments4DForged2
