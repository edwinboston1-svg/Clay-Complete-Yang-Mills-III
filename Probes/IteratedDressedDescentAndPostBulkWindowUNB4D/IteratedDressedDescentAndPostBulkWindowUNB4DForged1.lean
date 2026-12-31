/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D

-- Forged1 (`Rule 15.6`): bends the `swapDefect4D` cold seed bar in
-- `unboundedCold_iff_postBulk_compact_window_divergent_slopes` (`IDDP3d`) from `≤ 1 / 80` to
-- `≤ 1 / 40` on concrete `SUNGroup 3`. Must fail with `mvars = 0`.

set_option autoImplicit false

namespace Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D

theorem forged1 (L : IsCompactConnectedSimpleLieGroup (SUNGroup 3))
    (hcold_bent : swapDefect4D (SUNGroup 3) L.carrier.wilsonPlaq 108 2 ≤ 1 / 40) :
    ∀ k : ℕ, (108 : ℝ) ≤ lastColdOf (SUNGroup 3) L (2 ^ k * (32 * 2)) :=
  (unboundedCold_iff_postBulk_compact_window_divergent_slopes (SUNGroup 3) L
    (M₀ := 2) (β_floor := 108) (Nat.zero_lt_succ 1) hcold_bent).1

end Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4DForged1
