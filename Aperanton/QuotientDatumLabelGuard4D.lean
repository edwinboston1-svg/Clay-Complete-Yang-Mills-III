/-
  Aperanton/QuotientDatumLabelGuard4D.lean

  A GUARD: THE LABELS `pi1Order` AND `root` OF A QUOTIENT DATUM ARE NOT DETERMINED BY THE GROUP, AND
  A STATEMENT THAT CONCLUDES A COLD BOX FROM THE LABEL ALONE CONCLUDES IT FOR `SO(3)`.

  The page: DOCS/III-CLAY-LAYER0-PETER-WEYL-EXCEPTIONAL-AND-UNIVERSAL-COVER-4D-PREREGISTRATION.md,
  section 4 (staked at dbe2c53191, 2026-11-22 00:56 EST, before this file existed); the reading it
  rests on is that page's sections 3.4 to 3.6.

  WHAT THIS FILE PROVES.  `IsCompactConnectedSimpleLieGroup G` ties its `quotientDatum` to `G` by
  one field, the order of the centre.  On `SONGroup 3`, whose centre is trivial:
    LG1 `so3Relabelled`, `so3Relabelled_pi1Order`, `so3_library_pi1Order`: the library's structure
        has `pi1Order = 2`; the same structure with the datum `canonicalSimplyConnectedDatum 1` in
        its place has `pi1Order = 1`.
    LG2 `so3Relabelled_wilsonPlaq`, `so3Relabelled_swapDefect4D`, `so3Relabelled_ymExpect4D`: the
        two structures have the same plaquette function, so the same `swapDefect4D` at every
        coupling and side and the same `ymExpect4D` of every observable on every box.
    LG3 `pi1Order_not_determined_by_group`, `root_not_determined_by_group`: one group, one lattice
        theory, the labels `2` and `1`; the relabelled root is `typeG2`, the library's is not.
    LG4 `labelOnly_unboundedCold_reaches_so3`: THE GUARD.  Any statement that concludes
        `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)` for every structure `L` with
        `L.quotientDatum.pi1Order = 1` concludes it for the library's structure on `SONGroup 3`.
    LG5 `labelOnly_reaches_so3`: the same for every predicate of the defect profile.

  HOW IT BINDS THE LATTICE MEASURE.  LG2, LG4 and LG5 are statements about `swapDefect4D` and
  `ymExpect4D` of the Wilson weight of `SONGroup 3`.

  WHAT IS CLASSICAL (`W = 0`).  Everything: a record update and a rewrite.  What is earned is the
  form: a theorem whose only hypothesis of simple connectedness is the label can be tested
  against LG4, and the hypothesis that does say it is Mathlib's `SimplyConnectedSpace G`.

  WHAT THIS FILE DOES NOT PROVE.  That `SONGroup 3` is not simply connected (true, and not in the
  library).  That `(UNB)` fails for `SONGroup 3`: LG4 is an implication, and the library holds no
  refutation of a cold box for a centre-blind group at growing sides.  Anything about a cold box
  at any coupling.  `(UNB)` is not proved.  The four-dimensional continuum gap is not proved.
  No sorry, no axiom, no native_decide.
-/
import Aperanton.PathHomotopyUniversalCover4D
import Aperanton.UnboundedColdCouplings4D

set_option linter.style.header false
set_option autoImplicit false

namespace Aperanton.QuotientDatumLabelGuard4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.AllCompactSimpleLieGroups Aperanton.CompactSimpleGaugeData4D
open Aperanton.PathHomotopyUniversalCover4D Aperanton.UnboundedCold

/-- **LG1.**  `SO(3)` with the datum that `canonicalSimplyConnectedDatum` gives a group whose
    centre is trivial (root `typeG2`, `pi1Order = 1`).  Every other field is the library's
    structure on `SO(3)`. -/
noncomputable def so3Relabelled : IsCompactConnectedSimpleLieGroup (SONGroup 3) :=
  { so3IsCompactConnectedSimpleLieGroup with
    quotientDatum := canonicalSimplyConnectedDatum 1 le_rfl
    hCenter_card := by
      rw [canonicalSimplyConnectedDatum_centerOrder]
      exact (son_center_odd 3 (by decide) (by decide)).2 }

/-- **LG1.**  The relabelled structure on `SO(3)` has `pi1Order = 1`. -/
theorem so3Relabelled_pi1Order : so3Relabelled.quotientDatum.pi1Order = 1 :=
  canonicalSimplyConnectedDatum_pi1Order 1 le_rfl

/-- **LG1.**  The library's structure on `SO(3)` has `pi1Order = 2`. -/
theorem so3_library_pi1Order :
    so3IsCompactConnectedSimpleLieGroup.quotientDatum.pi1Order = 2 := rfl

/-- **LG2.**  The two structures have the same Wilson plaquette function. -/
theorem so3Relabelled_wilsonPlaq :
    so3Relabelled.carrier.wilsonPlaq = so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq :=
  rfl

/-- **LG2.**  The two structures have the same swap defect at every coupling and every side. -/
theorem so3Relabelled_swapDefect4D (β : ℝ) (N : ℕ) :
    swapDefect4D (SONGroup 3) so3Relabelled.carrier.wilsonPlaq β N =
      swapDefect4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N := by
  rw [so3Relabelled_wilsonPlaq]

/-- **LG2.**  The two structures give every observable the same expectation on every box. -/
theorem so3Relabelled_ymExpect4D (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F : (Link4D N → SONGroup 3) → ℝ) :
    ymExpect4D (SONGroup 3) so3Relabelled.carrier.wilsonPlaq β N F =
      ymExpect4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N F := by
  rw [so3Relabelled_wilsonPlaq]

/-- **LG3.**  The label `pi1Order` is not determined by the group: one group, one lattice theory,
    two structures, the labels `2` and `1`. -/
theorem pi1Order_not_determined_by_group :
    ∃ L₁ L₂ : IsCompactConnectedSimpleLieGroup (SONGroup 3),
      L₁.carrier.wilsonPlaq = L₂.carrier.wilsonPlaq ∧
      L₁.quotientDatum.pi1Order = 2 ∧ L₂.quotientDatum.pi1Order = 1 :=
  ⟨so3IsCompactConnectedSimpleLieGroup, so3Relabelled, so3Relabelled_wilsonPlaq.symm,
    so3_library_pi1Order, so3Relabelled_pi1Order⟩

/-- **LG3.**  The root of the datum is not determined by the group either. -/
theorem root_not_determined_by_group :
    so3Relabelled.quotientDatum.root = CompactSimpleRootType.typeG2 ∧
      so3IsCompactConnectedSimpleLieGroup.quotientDatum.root ≠ CompactSimpleRootType.typeG2 := by
  refine ⟨?_, ?_⟩
  · change (canonicalSimplyConnectedDatum 1 le_rfl).root = CompactSimpleRootType.typeG2
    unfold canonicalSimplyConnectedDatum
    split_ifs with h
    · rfl
    · exact absurd rfl h
  · intro h
    have h2 : so3IsCompactConnectedSimpleLieGroup.quotientDatum.pi1Order *
        so3IsCompactConnectedSimpleLieGroup.quotientDatum.centerOrder =
          CompactSimpleRootType.typeG2.centerOrderSimplyConnected := by
      rw [← h]
      exact so3IsCompactConnectedSimpleLieGroup.quotientDatum.hquot
    rw [so3_library_pi1Order] at h2
    have h1 : CompactSimpleRootType.typeG2.centerOrderSimplyConnected = 1 := rfl
    omega

/-- **LG5.**  A statement about the defect profile that is proved for every structure with
    `pi1Order = 1` holds for the library's structure on `SO(3)`, whose label is `2`. -/
theorem labelOnly_reaches_so3 (P : (ℝ → ℕ → ℝ) → Prop)
    (h : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G),
      L.quotientDatum.pi1Order = 1 → P (swapDefect4D G L.carrier.wilsonPlaq)) :
    P (swapDefect4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) := by
  have h1 := h (SONGroup 3) so3Relabelled so3Relabelled_pi1Order
  rwa [so3Relabelled_wilsonPlaq] at h1

/-- **LG4, THE GUARD.**  A statement that concludes `(UNB)` from the label `pi1Order = 1` alone
    concludes it for the library's structure on `SO(3)`. -/
theorem labelOnly_unboundedCold_reaches_so3
    (h : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G),
      L.quotientDatum.pi1Order = 1 → UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) :
    UnboundedCold
      (swapDefect4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  labelOnly_reaches_so3 UnboundedCold h

end Aperanton.QuotientDatumLabelGuard4D
