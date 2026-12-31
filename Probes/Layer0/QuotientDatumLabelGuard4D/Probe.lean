/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientDatumLabelGuard4D

/-!
# Known answers (`K1` to `K3`) for `Aperanton.QuotientDatumLabelGuard4D`

Staked on the Layer-0 page, section 4.2, before the module existed.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.AllCompactSimpleLieGroups Aperanton.CompactSimpleGaugeData4D
open Aperanton.UnboundedCold Aperanton.QuotientDatumLabelGuard4D

namespace Aperanton.QuotientDatumLabelGuard4DProbe

/-- **K1.** The two labels are `2` (the library's structure) and `1` (the relabelled one). -/
theorem k1_labels :
    so3IsCompactConnectedSimpleLieGroup.quotientDatum.pi1Order = 2 ∧
      so3Relabelled.quotientDatum.pi1Order = 1 :=
  ⟨so3_library_pi1Order, so3Relabelled_pi1Order⟩

/-- **K2.** The dual Coxeter number and the dimension of the two roots: `(2, 3)` for the
library's root and `(4, 14)` for the relabelled one. -/
theorem k2_root_numbers :
    so3IsCompactConnectedSimpleLieGroup.quotientDatum.root.dualCoxeter = 2 ∧
    so3IsCompactConnectedSimpleLieGroup.quotientDatum.root.lieDim = 3 ∧
    so3Relabelled.quotientDatum.root.dualCoxeter = 4 ∧
    so3Relabelled.quotientDatum.root.lieDim = 14 :=
  ⟨rfl, rfl,
    (congrArg CompactSimpleRootType.dualCoxeter root_not_determined_by_group.1).trans rfl,
    (congrArg CompactSimpleRootType.lieDim root_not_determined_by_group.1).trans rfl⟩

/-- **K3.** The guard `labelOnly_reaches_so3` run on a predicate that holds with no hypothesis on
the label: the defect at `β = 0` and side one is `0`. -/
theorem k3_guard_on_beta_zero :
    swapDefect4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0 1 = 0 :=
  labelOnly_reaches_so3 (fun A ↦ A 0 1 = 0) (by
    intro G _ _ _ _ _ _ _ _ L _
    exact swapDefect4D_beta_zero G L.carrier.wilsonPlaq 1)

end Aperanton.QuotientDatumLabelGuard4DProbe
