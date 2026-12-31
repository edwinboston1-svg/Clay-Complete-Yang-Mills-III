/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D

set_option autoImplicit false

namespace Aperanton.UVContractibleAxialGaugeAndPyramidCollar4DForged1

open MeasureTheory
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVOctaveScales4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D

/-- Forged1 (lattice-measure control): weakens `2 * δ ≤ N_m * a_m` to `δ ≤ N_m * a_m` (`hbox_bad`)
    on `siteCorr` of `SU2Group` in `siteCorr_offDiagShell_eq_disjoint_pyr_and_moment_le`. Must fail
    with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_su2_siteCorr_unhalved_box_wrap
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    {δ : ℝ} (hsep : 2 * (2 * ((1 : ℕ) : ℝ) + 3) * twoLoopSpacing 1 1 0 ≤ δ)
    (hbox_bad : δ ≤ (twoLoopTorusSide 1 id 1 : ℝ) * twoLoopSpacing 1 1 1)
    {x : SpacetimeN 2}
    (hx_sh : x ∈ offDiagShell4D 2 δ)
    (hx_bl : x ∈ ballN 2 ((twoLoopTorusSide 1 id 1 : ℝ) * twoLoopSpacing 1 1 1 / 4)) :
    let M_c := uvCoarseSide 1 id 0 1
    let Nc := cube4 M_c
    let a_m := twoLoopSpacing 1 1 1
    let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing 1 1) 1
    let φ_f := faithfulRescaledCubeField F_sc Z_m 1 (scaleBox4D 1 Nc)
    let σ_x : Fin 2 → Site4D (scaleBox4D 1 Nc) :=
      fun i ↦ idxSite (scaleBox4D 1 Nc) (cellIdx a_m 2 x i)
    |siteCorr F_sc.wilsonPlaq 1 (cube4 (twoLoopTorusSide 1 id 1)) a_m
        (faithfulRescaledCubeField F_sc Z_m 1 (cube4 (twoLoopTorusSide 1 id 1))) 2 x| ≤
      (1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2,
        (∫ V : Link4D Nc → SU2Group,
            iterStapledBoltzmann4D SU2Group F_sc.wilsonPlaq (fun _ ↦ 1) 1 Nc 1 V *
              iterTrajExpect SU2Group F_sc.wilsonPlaq (fun _ ↦ 1) 1 Nc 1 V
                (fun ω ↦ |pyrCondExpect SU2Group F_sc.wilsonPlaq (fun _ ↦ 1) 1 M_c 1 1
                  (coarseProjSite 1 (σ_x i)) (fun U ↦ φ_f (σ_x i) U) V ω| ^ 2)
            ∂(linkHaar4D SU2Group Nc)) /
          wilsonPartition4D SU2Group F_sc.wilsonPlaq 1 (scaleBox4D 1 Nc) := by
  have hf := siteCorr_offDiagShell_eq_disjoint_pyr_and_moment_le F_sc (ℓ_conf := 1) one_pos
    (M₁ := 1) 1 (fun _ ↦ 1) id (k := 2) (R₀ := 1) (s := 0) (m := 1)
    (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) (by decide : 0 ≤ 1) (δ := δ) (x := x) hsep
  exact (hf hbox_bad hx_sh hx_bl).2.2

end Aperanton.UVContractibleAxialGaugeAndPyramidCollar4DForged1
