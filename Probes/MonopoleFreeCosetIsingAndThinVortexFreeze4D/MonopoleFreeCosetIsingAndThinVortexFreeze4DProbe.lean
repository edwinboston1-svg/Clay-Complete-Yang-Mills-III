/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

/-!
# Positive Probe for `Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D`

Instantiates `MFCI1a` (`zmod2Sign_add`) and `MFCI1b` (`su2ZMod2Elem_add_and_char`) on `SU2Group`.

## What this file does not prove

Probe instantiation only; `(UNB)` is not proved and `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D.Probe

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

/-- Concrete `SU2Group` center-character and `ZMod 2` sign checks from `MFCI1a`–`MFCI1b`. -/
theorem probe_mfci_su2_center_sign (a b : ZMod 2) (u : SU2Group) :
    zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b ∧
    (zmod2Sign a) ^ 2 = 1 ∧
    su2ZMod2Elem a ∈ Subgroup.center SU2Group ∧
    charPlaq SU2Group su2FundRep (su2ZMod2Elem a * u) =
      zmod2Sign a * charPlaq SU2Group su2FundRep u := by
  have hz := zmod2Sign_add a b
  have hs := su2ZMod2Elem_add_and_char a b u
  exact ⟨hz.1, hz.2, hs.2.1, hs.2.2.2⟩

end Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D.Probe
