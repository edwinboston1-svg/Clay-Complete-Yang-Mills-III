/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D

/-!
# Forged Control 2 of `PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D`

Bends the lattice partition-function dominance hypothesis `pathPartition4D ≤ wilsonPartition4D`
(`50.3(c)`) in `pinned_mean_current_integral_bound_54_3` to the reversed inequality.
Expected: `LEAN_RC=1`, `errors=1` (type mismatch at `h_wrong_dir`).
-/

set_option autoImplicit false

namespace Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4DForged2

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D

theorem forged2 (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {S S' : ℝ → (Link4D N → SU2Group) → ℝ}
    (hS0 : S 0 = wilsonAction4D (charPlaq SU2Group su2FundRep) β)
    (hS : Continuous (Function.uncurry S))
    (hS' : Continuous (Function.uncurry S'))
    (hdS : ∀ t U, HasDerivAt (fun τ ↦ S τ U) (S' t U) t)
    {T_end : ℝ} (hT : 0 ≤ T_end)
    (h_wrong_dir : ∀ t ∈ Set.Icc (0 : ℝ) T_end,
      wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤
        pathPartition4D SU2Group N S t) :
    1 - pathPartition4D SU2Group N S T_end /
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤
      ∫ t in (0 : ℝ)..T_end, |pathExpect4D SU2Group N S t (S' t)| :=
  (pinned_mean_current_integral_bound_54_3 SU2Group (charPlaq SU2Group su2FundRep) β N
    hS0 hS hS' hdS hT).2 h_wrong_dir

end Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4DForged2
