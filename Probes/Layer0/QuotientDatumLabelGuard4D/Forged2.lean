/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientDatumLabelGuard4D

/-!
# Forged control 2 for `Aperanton.QuotientDatumLabelGuard4D`

The library's label on `SO(3)` is claimed to be `1`, by the lemma about the relabelled structure
(false: it is `2`). It must be refused with one type mismatch at the lemma.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.AllCompactSimpleLieGroups Aperanton.CompactSimpleGaugeData4D
open Aperanton.UnboundedCold Aperanton.QuotientDatumLabelGuard4D

namespace Aperanton.QuotientDatumLabelGuard4DForged2

theorem forged_library_label_one :
    so3IsCompactConnectedSimpleLieGroup.quotientDatum.pi1Order = 1 :=
  so3Relabelled_pi1Order

end Aperanton.QuotientDatumLabelGuard4DForged2
