/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllTwentySimpleFamiliesComplete4D

/-!
# Forged control 4 for `Aperanton.AllTwentySimpleFamiliesComplete4D`

Passes `so3IsCompactConnectedSimpleLieGroup` to `su2Prod_not_compactConnectedSimpleLieGroup`
(`Application type mismatch` at `so3IsCompactConnectedSimpleLieGroup`).
-/

set_option autoImplicit false

namespace Aperanton.Probes.Layer0.AllTwentySimpleFamiliesComplete4D

open Aperanton.CompactSimpleGaugeData4D Aperanton.AllTwentySimpleFamiliesComplete4D

example : False :=
  su2Prod_not_compactConnectedSimpleLieGroup.false so3IsCompactConnectedSimpleLieGroup

end Aperanton.Probes.Layer0.AllTwentySimpleFamiliesComplete4D
