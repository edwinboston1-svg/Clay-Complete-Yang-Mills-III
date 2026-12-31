/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientDatumLabelGuard4D

/-!
# Forged control 4 for `Aperanton.QuotientDatumLabelGuard4D` (as staked)

The existence statement of `LG3` is claimed with the labels `1` and `1`, with the library's
structure (label `2`) as its first witness. It must be refused with one type mismatch at
`so3_library_pi1Order`.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.AllCompactSimpleLieGroups Aperanton.CompactSimpleGaugeData4D
open Aperanton.UnboundedCold Aperanton.QuotientDatumLabelGuard4D

namespace Aperanton.QuotientDatumLabelGuard4DForged4

theorem forged_two_labels_one :
    ∃ L₁ L₂ : IsCompactConnectedSimpleLieGroup (SONGroup 3),
      L₁.carrier.wilsonPlaq = L₂.carrier.wilsonPlaq ∧
      L₁.quotientDatum.pi1Order = 1 ∧ L₂.quotientDatum.pi1Order = 1 :=
  ⟨so3IsCompactConnectedSimpleLieGroup, so3Relabelled, so3Relabelled_wilsonPlaq.symm,
    so3_library_pi1Order, so3Relabelled_pi1Order⟩

end Aperanton.QuotientDatumLabelGuard4DForged4
