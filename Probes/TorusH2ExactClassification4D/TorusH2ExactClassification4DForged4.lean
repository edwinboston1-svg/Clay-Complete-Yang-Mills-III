/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TorusH2ExactClassification4D

/-!
# Control `Forged4` for `Aperanton.TorusH2ExactClassification4D`

The probe's `K3` with one bent piece: the value of the isomorphism on the class of the flux sheet
of `f`, at a plane, is claimed to be `0` where it is `f` at that plane. Lean must refuse the term
with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.TorusH2ExactClassification4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.MonopoleFreeOpenCylinder4D
  (Plane4D torusD2 TorusH2 torusFluxPeriod torusFluxSheet torusD2_torusFluxSheet
   torusFluxPeriod_torusFluxSheet)
open Aperanton.TorusH2ExactClassification4D

theorem forged4_iso_on_the_class_of_a_sheet_is_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {Z : Type*} [AddCommGroup Z] (f : Plane4D → Z) (pl : Plane4D) :
    torus4DFluxIso N Z (QuotientAddGroup.mk
      ⟨torusFluxSheet N f, AddMonoidHom.mem_ker.mpr (torusD2_torusFluxSheet f)⟩) pl = 0 :=
  (torus4DFluxIso_mk (torusFluxSheet N f)
    (AddMonoidHom.mem_ker.mpr (torusD2_torusFluxSheet f)) pl).trans
    (torusFluxPeriod_torusFluxSheet f pl)

end Aperanton.TorusH2ExactClassification4DForged4
