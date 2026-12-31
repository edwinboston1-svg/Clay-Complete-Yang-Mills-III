/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D

/-!
# Forged Control 1 of `PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D`

Reverses the Cramér–Rao stiffness upper bound `50.10(1)` on `ymExpect4D` into a false lower bound.
Expected: `LEAN_RC=1`, `errors=1` (type mismatch at the Cramér–Rao term).
-/

set_option autoImplicit false

namespace Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4DForged1

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D

theorem forged1 (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {S S' S'' : ℝ → (Link4D N → SU2Group) → ℝ}
    (hS0 : S 0 = wilsonAction4D (charPlaq SU2Group su2FundRep) β)
    (hS : Continuous (Function.uncurry S))
    (hS' : Continuous (Function.uncurry S'))
    (hS'' : Continuous (Function.uncurry S''))
    (hdS : ∀ t U, HasDerivAt (fun τ ↦ S τ U) (S' t U) t)
    (hdS' : ∀ t U, HasDerivAt (fun τ ↦ S' τ U) (S'' t U) t)
    (hJ0 : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (S' 0) = 0)
    (O : (Link4D N → SU2Group) → ℝ) (hOc : Continuous O)
    (hO0 : ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N O = 0)
    (hO2 : 0 < ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N (fun U ↦ (O U) ^ 2)) :
    let E0 := ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β N
    E0 (fun U ↦ -S'' 0 U) - (E0 (fun U ↦ S' 0 U * O U)) ^ 2 / E0 (fun U ↦ (O U) ^ 2) ≤
      E0 (fun U ↦ -S'' 0 U) - (E0 (fun U ↦ (S' 0 U) ^ 2) - (E0 (S' 0)) ^ 2) :=
  (wilson_stiffness_contact_minus_var_and_cramerRao_50_10_1 SU2Group
    (continuous_charPlaq SU2Group su2FundRep) β N hS0 hS hS' hS'' hdS hdS').2 hJ0 O hOc hO0 hO2

end Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4DForged1
