/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D

set_option autoImplicit false

namespace Aperanton.NestedBallAnnulusOneRungContractionProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D

/-- `K1`: Concrete `4D` check of `cubeShiftSite_blockSite4D_zeroParity` at the all-`true` vertex
    and all-`false` vertex on `Nc = 2^4`, `Nf = 4^4`. -/
theorem kat1_cubeShiftSite_blockSite4D_corners :
    cubeShiftSite
        (blockSite4D (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4) 0 (fun _ ↦ false))
        (fun _ ↦ true) 0 = 1 ∧
    cubeShiftSite
        (blockSite4D (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4) 0 (fun _ ↦ false))
        (fun _ ↦ false) 0 = 0 := by
  rw [cubeShiftSite_blockSite4D_zeroParity, cubeShiftSite_blockSite4D_zeroParity]
  exact ⟨by decide, by decide⟩

/-- `K2`: Concrete `SU(2)` (`SUNGroup 2`) check of `plaqCubeCellCarrier4D_laws` (`|·| ≤ 1`) and
    `jointRoughGroupProd4D` at `k = 1`. -/
theorem kat2_su2_plaqCubeCellCarrier_bound_and_roughProd :
    |plaqCubeCellCarrier4D (sunIsCompactConnectedSimpleLieGroup 2 (by decide))
      (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4)
      (fun _ ↦ rfl) 0 (fun _ ↦ 1)| ≤ 1 ∧
    jointRoughGroupProd4D (fun _ : Unit ↦ (1 : ℝ)) (fun _ _ ↦ (0 : ℝ)) 1 () = 0 := by
  refine ⟨(plaqCubeCellCarrier4D_laws (sunIsCompactConnectedSimpleLieGroup 2 (by decide))
    (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4) (fun _ ↦ rfl) 0).2.1 (fun _ ↦ 1), ?_⟩
  simp [jointRoughGroupProd4D]

#print axioms kat1_cubeShiftSite_blockSite4D_corners
#print axioms kat2_su2_plaqCubeCellCarrier_bound_and_roughProd

end Aperanton.NestedBallAnnulusOneRungContractionProbe
