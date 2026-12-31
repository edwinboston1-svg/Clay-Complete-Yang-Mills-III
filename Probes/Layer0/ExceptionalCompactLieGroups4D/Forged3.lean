/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExceptionalCompactLieGroups4D

/-!
# Control `Forged3` for `Aperanton.ExceptionalCompactLieGroups4D`

The centre of `E6ScCompactGroup` is claimed to have one element, where
`e6ScCompactGroup_center_card` gives three. Lean must refuse the term with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.Probes.Layer0.ExceptionalCompactLieGroups4DForged3

open Aperanton Aperanton.ExceptionalCompactLieGroups4D

theorem forged3_the_centre_of_e6Sc_with_one_element :
    Nat.card (Subgroup.center E6ScCompactGroup) = 1 :=
  e6ScCompactGroup_center_card

end Aperanton.Probes.Layer0.ExceptionalCompactLieGroups4DForged3
