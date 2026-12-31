/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D

/-!
# Forged Control 4 of `PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D`

Weakens `12 ≤ n` slabs to `11 ≤ n` in `su2_twoWall_twelveSlabs_unboundedCold_of_neutralCold160`
(`7 * (1/2)^11 = 7/2048 > 1/325`, so `11` slabs fail the `1/325` flux bar).
Expected: `LEAN_RC=1`, `errors=1` (type mismatch at `h11`).
-/

set_option autoImplicit false

namespace Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4DForged4

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSU2Sectors4D Aperanton.ColdBoxCompanionSpecs4D Aperanton.SectorPurity
open Aperanton.UnboundedCold
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4D

theorem forged4
    (h11 : ∀ B : ℝ, ∃ (β : ℝ) (L : ℕ) (hL : NeZero L) (n : ℕ),
      B ≤ β ∧ 0 ≤ β ∧ 11 ≤ n ∧
      (letI := hL
       SectorCold (secH SU2Group su2FundRep β L su2Twist)
         (secF SU2Group su2FundRep β L su2Twist) 0 (1 / 160)) ∧
      (letI := hL
       HasTwoWallSlabFactorization SU2Group (charPlaq SU2Group su2FundRep) β
         (boxHalf4D L) su2Twist n 3)) :
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
  (su2_twoWall_twelveSlabs_unboundedCold_of_neutralCold160 h11).2

end Aperanton.PinnedVortexStiffnessCramerRaoAndTwoWallFlux4DForged4
