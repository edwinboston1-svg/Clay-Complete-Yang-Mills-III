/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThickTubeSpreadJensenAndSectorContraction4D

/-!
# Control 2 of `ThickTubeSpreadJensenAndSectorContraction4D`

Weakens `2 ≤ n` to `1 ≤ n` in `sun_unboundedCold_of_finiteWindowNeutralTwist` (`SUNGroup 1` is
trivial/Abelian and has no `IsCompactConnectedSimpleLieGroup`).
-/

set_option autoImplicit false

namespace Aperanton.ThickTubeSpreadJensenAndSectorContraction4DForged2

open Aperanton.LatticeGaugeModel4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UnboundedCold
open Aperanton.ThickTubeSpreadJensenAndSectorContraction4D

theorem forged2 {n : ℕ} (hn_bad : 1 ≤ n)
    (hfin : letI : NeZero n := ⟨by omega⟩; SUNFiniteWindowNeutralTwistHyp n) :
    UnboundedCold (swapDefect4D (SUNGroup n) (charPlaq (SUNGroup n) (sunFundRep n))) :=
  (sun_unboundedCold_of_finiteWindowNeutralTwist (n := n) hn_bad hfin).1

end Aperanton.ThickTubeSpreadJensenAndSectorContraction4DForged2
