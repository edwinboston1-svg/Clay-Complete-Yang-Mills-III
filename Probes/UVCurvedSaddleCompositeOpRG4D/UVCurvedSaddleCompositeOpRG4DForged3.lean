/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedSaddleCompositeOpRG4D

set_option autoImplicit false

namespace Aperanton.UVCurvedSaddleCompositeOpRG4DForged3

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVCurvedSaddleCompositeOpRG4D

/-- Forged3: weakens `M_s + r_fluct ≤ 1 / 80` to `M_s + r_fluct ≤ 1` (`hM_bad`) in
    `plaqCubeCellField_multiplicative_saddle_decomp`. Must fail with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_su2_saddle_decomp_large_fluct
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    {M_s r_fluct : ℝ} (hMs : 0 ≤ M_s) (hrf : 0 ≤ r_fluct)
    (hM_bad : M_s + r_fluct ≤ 1)
    (B : Link4D (cube4 2) → F_sc.lieAlg)
    (hB_sad : ∀ i : Site4D (cube4 2) × CellNonTreeIdx,
      siteInfDist (halfSite4D (0 : Site4D (fun μ ↦ 2 * cube4 2 μ))) i.1 ≤ 5 →
        frobNorm (lieSchurSaddle F_sc (cube4 2) 8 B i).1 ≤ M_s)
    (φ : Site4D (cube4 2) × CellNonTreeIdx → F_sc.lieAlg)
    (hφ_loc : ∀ i : Site4D (cube4 2) × CellNonTreeIdx,
      siteInfDist (halfSite4D (0 : Site4D (fun μ ↦ 2 * cube4 2 μ))) i.1 ≤ 5 →
        frobNorm (φ i).1 ≤ r_fluct) :
    0 ≤ saddleCubeQuad F_sc (fun _ ↦ rfl) 8 B (0 : Site4D (fun μ ↦ 2 * cube4 2 μ)) := by
  have hf := @plaqCubeCellField_multiplicative_saddle_decomp SU2Group _ _ _ _ _ _ _ _ 2
    (by decide : 2 ≤ 2) F_sc (cube4 2) inferInstance 8
    (0 : Site4D (fun μ ↦ 2 * cube4 2 μ)) M_s r_fluct hMs hrf
  have hf1 := fun h ↦ (hf h hB_sad hφ_loc).2.1
  exact hf1 hM_bad

end Aperanton.UVCurvedSaddleCompositeOpRG4DForged3
