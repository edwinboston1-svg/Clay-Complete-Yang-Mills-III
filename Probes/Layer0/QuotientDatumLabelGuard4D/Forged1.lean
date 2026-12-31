/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientDatumLabelGuard4D

/-!
# Forged control 1 for `Aperanton.QuotientDatumLabelGuard4D` (as staked)

The guard `labelOnly_unboundedCold_reaches_so3` is handed a hypothesis about the structures with
`pi1Order = 2`, a hypothesis that speaks of `swapDefect4D`. It must be refused with one
`Application type mismatch` at `h_bad`.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.AllCompactSimpleLieGroups Aperanton.CompactSimpleGaugeData4D
open Aperanton.UnboundedCold Aperanton.QuotientDatumLabelGuard4D

namespace Aperanton.QuotientDatumLabelGuard4DForged1

theorem forged_label_two
    (h_bad : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G),
      L.quotientDatum.pi1Order = 2 → UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) :
    UnboundedCold
      (swapDefect4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  labelOnly_unboundedCold_reaches_so3 h_bad

end Aperanton.QuotientDatumLabelGuard4DForged1
