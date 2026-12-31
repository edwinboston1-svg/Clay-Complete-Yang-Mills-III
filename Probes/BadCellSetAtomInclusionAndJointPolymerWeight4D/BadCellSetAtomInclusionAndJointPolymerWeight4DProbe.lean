/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D

/-!
# Positive KATs & Axiom Audit for `BadCellSetAtomInclusionAndJointPolymerWeight4D`

## What this file proves
1. `K1` (`kat1_hundred_atom_count_and_two_to_four_disjoint`): `|CellPlaqSlot4D| = 96`,
   `|CellBadAtom4D| = 100`, and global injectivity of `cellPlaqOfSlot` across `(2,2,2,2) →
   (4,4,4,4)`.
2. `K2` (`kat2_su2_orbit01_badCellSet_joint_weight`): instantiates `BCSW4` on `SU2Group` (via
   abstract-`L` wrapper so `whnf` never unfolds `SU2Group`), verifying positive `(C_joint, c_joint)`
   joint exponential weight across all `B` (including `B = ∅`) on `4 × 4 × 4 × 4`.
3. `K3` (`kat3_su2_full_badCellSet_allClasses_joint_weight`): instantiates `BCSW5` (full `100`-atom
   Root-852 `cellBadStepEvent` across all `24` plaquette classes + `4` couplers) on `SU2Group` on
   `4 × 4 × 4 × 4` (`Nc μ = 2 * 2`).
4. `#print axioms` audit strictly inside `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Aperanton.BadCellSetAtomInclusionProbe

open Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D

/-- Abstract-`L` wrapper predicate for `BCSW3` and `BCSW4` on `SU2Group`. -/
def HasBadCellSetJointPolymerWeight
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∃ C_joint c_joint : ℝ, 0 < C_joint ∧ 0 < c_joint ∧
    ∀ (B : Finset (Site4D (fun _ ↦ 4))),
      iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ (1 : ℝ) * 2) 2 (fun _ ↦ 4) 1
          ((⋂ z ∈ B,
            cellOrbit01AndWireBadEvent L (Nf := scaleBox4D 1 (fun _ ↦ 4)) (fun _ ↦ rfl)
              (1 / 1024) 1 z).indicator fun _ ↦ (1 : ℝ)) ≤
        (C_joint * Real.exp (-c_joint * 2)) ^ B.card

/-- `K1`: Exact `96` & `100` atom counts and `(2,2,2,2) → (4,4,4,4)` slot injectivity. -/
theorem kat1_hundred_atom_count_and_two_to_four_disjoint :
    Fintype.card CellPlaqSlot4D = 96 ∧
    Fintype.card CellBadAtom4D = 100 ∧
    Function.Injective (fun p : Site4D (fun _ ↦ 2) × CellPlaqSlot4D ↦
      cellPlaqOfSlot (Nf := fun _ ↦ 4) p.1 p.2) :=
  ⟨card_cellPlaqSlot4D_and_atom4D.1, card_cellPlaqSlot4D_and_atom4D.2,
    (cellPlaqOfSlot_injective_and_mem_iff (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4)
      (fun _ ↦ rfl)).1⟩

private theorem hasBadCellSetJointPolymerWeight_of_lie
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    HasBadCellSetJointPolymerWeight L := by
  obtain ⟨C_j, c_j, hCj, hcj, hbd⟩ :=
    iterTowerExpect4D_orbit01AndWireBadCellSet_joint_weight_le L
      (a_ker := 1) (δ_f := 1 / 1024) (δ_w := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨C_j, c_j, hCj, hcj, fun B ↦
    hbd (fun _ ↦ 4) 2 2 rfl rfl (by norm_num : (1 : ℝ) ≤ 2) B⟩

/-- `K2`: Concrete `SU2Group` instantiation of `BCSW4` on `Nc = (4, 4, 4, 4)`. -/
theorem kat2_su2_orbit01_badCellSet_joint_weight :
    HasBadCellSetJointPolymerWeight su2IsCompactConnectedSimpleLieGroup :=
  hasBadCellSetJointPolymerWeight_of_lie su2IsCompactConnectedSimpleLieGroup

/-- Abstract-`L` wrapper predicate for `BCSW5` (full 100-atom `cellBadStepEvent`) on `SU2Group`. -/
def HasFullBadCellSetAllClassesJointWeight
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∃ C_bad c_bad : ℝ, 0 < C_bad ∧ 0 < c_bad ∧
    ∀ (B : Finset (Site4D (fun _ ↦ 4))),
      iterTowerExpect4D G L.carrier.wilsonPlaq (fun _ ↦ (1 : ℝ) * 2) 2 (fun _ ↦ 4) 1
          ((⋂ z ∈ B,
            cellBadStepEvent L (Nf := scaleBox4D 1 (fun _ ↦ 4)) (fun _ ↦ rfl)
              (1 / 1024) 1 z).indicator fun _ ↦ (1 : ℝ)) ≤
        (C_bad * Real.exp (-c_bad * 2)) ^ B.card

private theorem hasFullBadCellSetAllClassesJointWeight_of_lie
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    HasFullBadCellSetAllClassesJointWeight L := by
  obtain ⟨C_b, c_b, hCb, hcb, hbd⟩ :=
    iterTowerExpect4D_badCellSet_joint_weight_allClasses_le L
      (a_ker := 1) (δ_f := 1 / 1024) (δ_w := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨C_b, c_b, hCb, hcb, fun B ↦
    hbd (fun _ ↦ 4) (fun _ ↦ 2) (fun _ ↦ rfl) (by norm_num : (1 : ℝ) ≤ 2) B⟩

/-- `K3`: Concrete `SU2Group` instantiation of `BCSW5` on `Nc = (4, 4, 4, 4)`. -/
theorem kat3_su2_full_badCellSet_allClasses_joint_weight :
    HasFullBadCellSetAllClassesJointWeight su2IsCompactConnectedSimpleLieGroup :=
  hasFullBadCellSetAllClassesJointWeight_of_lie su2IsCompactConnectedSimpleLieGroup

end Aperanton.BadCellSetAtomInclusionProbe

section AxiomAudit
open Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D
open Aperanton.BadCellSetAtomInclusionProbe

#print axioms kat1_hundred_atom_count_and_two_to_four_disjoint
#print axioms kat2_su2_orbit01_badCellSet_joint_weight
#print axioms kat3_su2_full_badCellSet_allClasses_joint_weight
end AxiomAudit
