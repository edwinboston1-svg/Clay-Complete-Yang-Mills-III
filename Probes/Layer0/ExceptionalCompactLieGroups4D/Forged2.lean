/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExceptionalCompactLieGroups4D

/-!
# Control `Forged2` for `Aperanton.ExceptionalCompactLieGroups4D`

The classical family `.suSC 2` is passed to `exceptional7_central_cover_and_plaquette_largeField`
with a proof that `.g2` is exceptional in the place of a proof that `.suSC 2` is. Lean must refuse
the argument `h` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.Probes.Layer0.ExceptionalCompactLieGroups4DForged2

open Aperanton Aperanton.CompactSimpleGaugeData4D Aperanton.ExceptionalCompactLieGroups4D

theorem forged2_a_classical_family_passed_as_exceptional
    (h : IsExceptionalFamily CompactSimpleGaugeFamily.g2) : True := by
  have _hcover := exceptional7_central_cover_and_plaquette_largeField
    (CompactSimpleGaugeFamily.suSC 2 (by decide)) h
  trivial

end Aperanton.Probes.Layer0.ExceptionalCompactLieGroups4DForged2
