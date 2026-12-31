/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TorusH2ExactClassification4D

/-!
# Probe of `Aperanton.TorusH2ExactClassification4D`

Known answers `K1` to `K4` of the page
`DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
sections 7.11 and 7.12. They are finite statements about cochains on the discrete four-torus; none
is a statement about the lattice measure.
-/

set_option autoImplicit false

namespace Aperanton.TorusH2ExactClassification4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.MonopoleFreeOpenCylinder4D
  (Plane4D torusD1 torusD2 TorusH2 torusFluxPeriod torusFluxSheet torusD2_torusFluxSheet
   torusFluxPeriod_torusFluxSheet)
open Aperanton.TorusH2ExactClassification4D

/-- **K1.** On the torus of side 2, with coefficients `ZMod 2`, the second cohomology has 64
    elements. -/
theorem k1_card_at_side_two_with_zmod_two : Nat.card (TorusH2 (cube4 2) (ZMod 2)) = 64 :=
  torus4D_H2_card_zmod_two (cube4 2)

/-- **K2.** `Q1a` at its two hypotheses: a closed 2-cochain whose six flux periods vanish is a
    1-coboundary. -/
theorem k2_exact_of_closed_of_periods_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {Z : Type*} [AddCommGroup Z] (α : Plaquette4D N → Z) (hcl : torusD2 N Z α = 0)
    (hper : ∀ pl : Plane4D, torusFluxPeriod N Z pl α = 0) :
    ∃ η : Link4D N → Z, α = torusD1 N Z η :=
  torus4D_exact_of_closed_of_fluxPeriods_zero α hcl hper

/-- **K3.** The value of the isomorphism on the class of the flux sheet of `f`, at a plane, is the
    value of `f` at that plane. -/
theorem k3_iso_on_the_class_of_a_sheet {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {Z : Type*} [AddCommGroup Z] (f : Plane4D → Z) (pl : Plane4D) :
    torus4DFluxIso N Z (QuotientAddGroup.mk
      ⟨torusFluxSheet N f, AddMonoidHom.mem_ker.mpr (torusD2_torusFluxSheet f)⟩) pl = f pl :=
  (torus4DFluxIso_mk (torusFluxSheet N f)
    (AddMonoidHom.mem_ker.mpr (torusD2_torusFluxSheet f)) pl).trans
    (torusFluxPeriod_torusFluxSheet f pl)

/-- **K4.** On the torus of side 4, the flux sheet moved to the site with all four coordinates 2
    is zero at every plaquette based at the site 0. -/
theorem k4_moved_sheet_is_zero_at_the_origin {Z : Type*} [AddCommGroup Z] (f : Plane4D → Z)
    (pl : Plane4D) :
    shiftedFluxSheet (cube4 4) (fun _ ↦ (2 : ZMod 4)) f ((0 : Site4D (cube4 4)), pl) = 0 :=
  shiftedFluxSheet_antipodal_eq_zero_of_lt 2 f ((0 : Site4D (cube4 (2 * 2))), pl)
    (fun _ ↦ by change (0 : ZMod 4).val < 2; rw [ZMod.val_zero]; norm_num)

end Aperanton.TorusH2ExactClassification4DProbe
