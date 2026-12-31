/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedSaddleCompositeOpRG4D

set_option autoImplicit false

namespace Aperanton.UVCurvedSaddleCompositeOpRG4DForged2

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVCurvedSaddleCompositeOpRG4D

/-- Forged2: weakens `0 < a` to `0 ≤ a` (`ha_bad`) in `lieSchurSaddle_localBall_frobNorm_le`
    (false at `a = 0` where `nonTreeHessMat` is singular on the toron mode). Must fail with
    `LEAN_RC=1` and `0` `?m`. -/
theorem forged_su2_localBall_saddle_a_ge_zero
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    {a : ℝ} (ha_bad : 0 ≤ a)
    (B : Link4D (cube4 4) → F_sc.lieAlg)
    (hB_glob : ∀ ℓ : Link4D (cube4 4), frobNorm (B ℓ).1 ≤ 1)
    (hB_loc : ∀ ℓ : Link4D (cube4 4), siteInfDist 0 ℓ.1 ≤ 2 + 1 → frobNorm (B ℓ).1 ≤ 0)
    (i : Site4D (cube4 4) × CellNonTreeIdx) (hi : siteInfDist 0 i.1 ≤ 1) :
    frobNorm (lieSchurSaddle F_sc (cube4 4) a B i).1 ≤
      sharpSchurSaddleSupConst a * 0 +
        sharpSchurSaddleTailConst a *
          Real.exp (-(sharpNonTreeCTRate a / 2) * (((2 - 1 : ℕ) : ℝ))) * 1 := by
  have hf := @lieSchurSaddle_localBall_frobNorm_le SU2Group _ _ 2 F_sc (cube4 4) inferInstance
    a 0 1
  exact hf ha_bad le_rfl zero_le_one 0 (R_in := 1) (R_loc := 2) (by decide) B hB_glob hB_loc hi

end Aperanton.UVCurvedSaddleCompositeOpRG4DForged2
