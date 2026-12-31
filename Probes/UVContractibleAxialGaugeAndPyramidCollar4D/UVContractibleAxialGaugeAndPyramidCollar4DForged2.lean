/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D

set_option autoImplicit false

namespace Aperanton.UVContractibleAxialGaugeAndPyramidCollar4DForged2

open Filter MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVOctaveScales4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D

/-- Forged2 (lattice-measure control): weakens `0 < C_pyr` to `0 ≤ C_pyr` (`hC_bad`) on
    `pyrCondExpect` / `siteCorr` of `SU2Group` in `faithful_hoffB_of_single_pyr_subexp_moment`.
    Must fail with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_su2_hoffB_zero_pyr_const
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    {C_pyr : ℝ} (hC_bad : 0 ≤ C_pyr)
    (hpyr_mom : ∀ (s k : ℕ), 2 ≤ k → ∀ᶠ m : ℕ in atTop,
      let M_c := uvCoarseSide 1 id s m
      let Nc := cube4 M_c
      let r := m - s
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing 1 1) m
      let φ_f := faithfulRescaledCubeField F_sc Z_m 1 (scaleBox4D r Nc)
      ∀ y : Site4D (scaleBox4D r Nc),
        (∫ V : Link4D Nc → SU2Group,
            iterStapledBoltzmann4D SU2Group F_sc.wilsonPlaq (fun _ ↦ 1) 1 Nc r V *
              iterTrajExpect SU2Group F_sc.wilsonPlaq (fun _ ↦ 1) 1 Nc r V
                (fun ω ↦ |pyrCondExpect SU2Group F_sc.wilsonPlaq (fun _ ↦ 1) 1 M_c r 1
                  (coarseProjSite r y) (fun U ↦ φ_f y U) V ω| ^ k)
            ∂(linkHaar4D SU2Group Nc)) /
          wilsonPartition4D SU2Group F_sc.wilsonPlaq 1 (scaleBox4D r Nc) ≤
        (C_pyr * ((twoLoopSpacing 1 1 s)⁻¹) ^ 4) ^ k * (k.factorial : ℝ)) :
    ∃ C₀ : ℝ, 0 < C₀ := by
  have hf := faithful_hoffB_of_single_pyr_subexp_moment F_sc (ℓ_conf := 1) one_pos
    (M₁ := 1) (fun _ ↦ 1) id tendsto_id (R₀ := 1) (by decide : 1 ≤ 1) (C_pyr := C_pyr)
  obtain ⟨C₀, hC₀, _⟩ := hf hC_bad (fun _ _ ↦ 1) hpyr_mom
  exact ⟨C₀, hC₀⟩

end Aperanton.UVContractibleAxialGaugeAndPyramidCollar4DForged2
