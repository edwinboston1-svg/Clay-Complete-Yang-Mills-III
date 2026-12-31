/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSignedPerm384AndLayer2ASynthesis4D

set_option autoImplicit false

namespace Aperanton.UVSignedPerm384AndLayer2ASynthesis4DForged4

open Matrix Finset
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D

/-- Forged4: replaces the degree-`4` `O(4)` restoration ratio `4 * P₄ ![1, 0, 0, 0]` by
    `2 * P₄ ![1, 0, 0, 0]` (`hrel_bad`, which holds for anisotropic `hypercubicQuartic4`!) in
    `signedPerm4_polynomial_selection_rules_deg3_and_deg4`. Must fail with `LEAN_RC=1` and
    `0` `?m`. -/
theorem forged_quartic_o4_ratio_two
    (c₄ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hinv : ∀ (g : SignedPerm4) (v : Spacetime4),
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        c₄ μ ν ρ σ * ((g • v) μ * (g • v) ν * (g • v) ρ * (g • v) σ)) =
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        c₄ μ ν ρ σ * (v μ * v ν * v ρ * v σ)))
    (hrel_bad :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        c₄ μ ν ρ σ *
          ((![1, 1, 0, 0] : Spacetime4) μ * (![1, 1, 0, 0] : Spacetime4) ν *
            (![1, 1, 0, 0] : Spacetime4) ρ * (![1, 1, 0, 0] : Spacetime4) σ)) =
      2 * (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        c₄ μ ν ρ σ *
          ((![1, 0, 0, 0] : Spacetime4) μ * (![1, 0, 0, 0] : Spacetime4) ν *
            (![1, 0, 0, 0] : Spacetime4) ρ * (![1, 0, 0, 0] : Spacetime4) σ)))
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (v : Spacetime4) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      c₄ μ ν ρ σ *
        (o4Equiv4 Q v μ * o4Equiv4 Q v ν * o4Equiv4 Q v ρ * o4Equiv4 Q v σ)) =
    (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      c₄ μ ν ρ σ * (v μ * v ν * v ρ * v σ)) := by
  have hf := (signedPerm4_polynomial_selection_rules_deg3_and_deg4.2 c₄ hinv).2.mpr
  have hf1 := fun h ↦ hf h Q v
  exact hf1 hrel_bad

end Aperanton.UVSignedPerm384AndLayer2ASynthesis4DForged4
