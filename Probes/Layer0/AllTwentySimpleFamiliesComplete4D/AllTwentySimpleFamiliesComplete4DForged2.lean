/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllTwentySimpleFamiliesComplete4D

/-!
# Forged control 2 for `Aperanton.AllTwentySimpleFamiliesComplete4D`

Claims `SimplyConnectedSpace (SONGroup 3)` (`SO(3)`) and offers `instSimplyConnectedSpaceSUNGroup 3`
(`Type mismatch` at `instSimplyConnectedSpaceSUNGroup 3`).
-/

set_option autoImplicit false

namespace Aperanton.Probes.Layer0.AllTwentySimpleFamiliesComplete4D

open Aperanton.CompactSimpleGaugeData4D Aperanton.AllTwentySimpleFamiliesComplete4D

example : SimplyConnectedSpace (SONGroup 3) :=
  instSimplyConnectedSpaceSUNGroup 3

end Aperanton.Probes.Layer0.AllTwentySimpleFamiliesComplete4D
