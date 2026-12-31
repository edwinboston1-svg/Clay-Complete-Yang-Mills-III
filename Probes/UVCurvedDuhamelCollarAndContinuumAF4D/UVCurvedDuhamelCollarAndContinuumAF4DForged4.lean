/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D

set_option autoImplicit false

namespace Aperanton.UVCurvedDuhamelCollarAndContinuumAF4DForged4

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D

/-- Forged4: hands `duhamelGibbsPartition μ A_base ΔS t = 0` (`hZ_bad : 0 ≤ ...`) where `≠ 0` is
    required in `duhamelGibbs_const_zero_cov_and_two_point_pos_cov_foils`. Must fail with
    `LEAN_RC=1` and `0` `?m`. -/
theorem forged_duhamelGibbs_zero_partition
    (hZ_bad : 0 ≤ duhamelGibbsPartition (probHaar SU2Group) (fun _ ↦ 0) (fun _ ↦ 0) 0) :
    duhamelGibbsExpect (probHaar SU2Group) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 3) 0 = 3 := by
  have hf := duhamelGibbs_const_zero_cov_and_two_point_pos_cov_foils.1
    (probHaar SU2Group) (fun _ ↦ 0) (fun _ ↦ 0) 3 0
  have hf1 := fun h ↦ (hf h).1
  exact hf1 hZ_bad

end Aperanton.UVCurvedDuhamelCollarAndContinuumAF4DForged4
