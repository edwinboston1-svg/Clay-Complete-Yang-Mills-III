/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientGeneralTwistEaterAndFractionalSector4D

/-!
# Forged Control 2 for `Aperanton.QuotientGeneralTwistEaterAndFractionalSector4D`

Lattice-measure control: bends the plaquette-maximum hypothesis `∀ g : SU3Group, s g ≤ s 1` of
`sun_all_center_twists_eaten_and_vortexFreeEnergy_sublinear` (`QGTF2`) on `wilsonPartition4D / Zt`
to the point tautology `s 1 ≤ s 1`. Lean must refuse with `LEAN_RC=1`, `errors=1`, `warnings=0`,
and zero `?m` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.QuotientGeneralTwistEaterAndFractionalSector4DForged2

open Aperanton.Peristrophe Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.QuotientGeneralTwistEaterAndFractionalSector4D

theorem forged_qgtf_unbounded_plaq_action_su3
    (s : SU3Group → ℝ) (hs_cont : Continuous s) (hmax_bad : s 1 ≤ s 1) : True := by
  have hfn : (∀ g : SU3Group, s g ≤ s 1) → True := fun hmax ↦ by
    have _h := (sun_all_center_twists_eaten_and_vortexFreeEnergy_sublinear.{0} 3 (by decide)).2.1
      (N_lat := cube4 2) hs_cont hmax (fun _ ↦ 1)
    trivial
  exact hfn hmax_bad

end Aperanton.QuotientGeneralTwistEaterAndFractionalSector4DForged2
