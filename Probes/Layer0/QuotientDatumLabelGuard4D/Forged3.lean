/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientDatumLabelGuard4D

/-!
# Forged control 3 for `Aperanton.QuotientDatumLabelGuard4D`

The root of the relabelled structure is claimed to be `typeA 1` (false: it is `typeG2`). It must
be refused with one type mismatch at the lemma.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.AllCompactSimpleLieGroups Aperanton.CompactSimpleGaugeData4D
open Aperanton.UnboundedCold Aperanton.QuotientDatumLabelGuard4D

namespace Aperanton.QuotientDatumLabelGuard4DForged3

theorem forged_relabelled_root :
    so3Relabelled.quotientDatum.root = CompactSimpleRootType.typeA 1 :=
  root_not_determined_by_group.1

end Aperanton.QuotientDatumLabelGuard4DForged3
