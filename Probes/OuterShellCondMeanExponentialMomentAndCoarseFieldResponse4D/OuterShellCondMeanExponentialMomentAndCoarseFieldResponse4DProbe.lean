/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D

set_option autoImplicit false

namespace Aperanton.OuterShellCondMeanExponentialMomentProbe

open Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D

/-- `K1`: Degenerate `U = 1` check of `unitary_plaqDeficit_eq_half_frobNorm_sub_one_sq` on
    `Matrix.unitaryGroup (Fin 2) ℂ` and `frobNorm_sub_frobNorm_le` at `A = B = 1`. -/
theorem kat1_unitary_identity_deficit_zero_and_frob_reverse :
    ((2 : ℕ) : ℝ) - (Matrix.trace (1 : Matrix.unitaryGroup (Fin 2) ℂ).1).re = 0 ∧
    |frobNorm (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        frobNorm (1 : Matrix (Fin 2) (Fin 2) ℂ)| ≤ 0 := by
  refine ⟨?_, ?_⟩
  · rw [unitary_plaqDeficit_eq_half_frobNorm_sub_one_sq (1 : Matrix.unitaryGroup (Fin 2) ℂ)]
    change (1 / 2 : ℝ) * frobNorm ((1 : Matrix (Fin 2) (Fin 2) ℂ) - 1) ^ 2 = 0
    rw [sub_self, frobNorm_zero]
    ring
  · exact (frobNorm_sub_frobNorm_le
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)).trans
      (by rw [sub_self, frobNorm_zero])

/-- `K2`: Concrete `4D` `4^4` coarse-grid check of stride-`10` (`n = 1`) `3`-block collar
    disjointness across shell groups `0` and `1`. -/
theorem kat2_stride10_collar3_disjoint_and_hole_nesting :
    Disjoint
      (regCollarBlocks (fun _ : Fin 4 ↦ 4) 3
        (strideShellGroup4D (0 : Site4D (fun _ ↦ 4)) 1 0))
      (regCollarBlocks (fun _ : Fin 4 ↦ 4) 3
        (strideShellGroup4D (0 : Site4D (fun _ ↦ 4)) 1 1)) :=
  pairwiseDisjoint_regCollar3_strideShellGroup4D (0 : Site4D (fun _ ↦ 4)) 1 (by decide)

#print axioms kat1_unitary_identity_deficit_zero_and_frob_reverse
#print axioms kat2_stride10_collar3_disjoint_and_hole_nesting

end Aperanton.OuterShellCondMeanExponentialMomentProbe
