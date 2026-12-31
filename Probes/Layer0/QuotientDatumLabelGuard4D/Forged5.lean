/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientDatumLabelGuard4D

/-!
# Forged control 5 for `Aperanton.QuotientDatumLabelGuard4D` (added after the stake)

`Forged1` and `Forged4` as staked claim statements that are true by another route. This one bends
the lattice hypothesis of `labelOnly_reaches_so3` so that the claim is not derivable: the
hypothesis speaks of the defect at the coupling `β + 1`, the conclusion of the defect at `β`. It
must be refused with one `Application type mismatch` at `h_bad`.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.AllCompactSimpleLieGroups Aperanton.CompactSimpleGaugeData4D
open Aperanton.UnboundedCold Aperanton.QuotientDatumLabelGuard4D

namespace Aperanton.QuotientDatumLabelGuard4DForged5

theorem forged_shifted_coupling (P : (ℝ → ℕ → ℝ) → Prop)
    (h_bad : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G),
      L.quotientDatum.pi1Order = 1 →
        P (fun β N ↦ swapDefect4D G L.carrier.wilsonPlaq (β + 1) N)) :
    P (swapDefect4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  labelOnly_reaches_so3 P h_bad

end Aperanton.QuotientDatumLabelGuard4DForged5
