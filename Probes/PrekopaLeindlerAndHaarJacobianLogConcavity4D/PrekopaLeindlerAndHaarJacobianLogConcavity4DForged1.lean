/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D

/-!
# Forged Control 1 (`PLHJ2` Lattice-Measure `linkHaar4D SU2Group` Weakening `0 < κ` to `0 ≤ κ`)

Must FAIL with a single Lean type error (`0 ≤ κ` does not establish `0 < κ`) and `0` `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4DForged1

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D

private theorem forged1_zero_kappa_maurey_lattice
    {κ : ℝ} (hκ : 0 ≤ κ) :
    (∫ _U, boxProbExpect 1 (-1) 1 (fun x ↦ (κ / 2) * (x 0) ^ 2)
        (fun x ↦ Real.exp (1 * (x 0 -
          boxProbExpect 1 (-1) 1 (fun y ↦ (κ / 2) * (y 0) ^ 2) (fun y ↦ y 0))))
      ∂(linkHaar4D SU2Group (cube4 2))) ≤
      Real.exp (1 ^ 2 * 1 ^ 2 / κ) := by
  have hlt : (-1 : ℝ) < 1 := by norm_num
  have hm := (@maurey_box_strong_midpoint_convex_subgaussian_mgf 1 (-1) 1 κ 1
    hlt hκ zero_le_one
    (fun x ↦ (κ / 2) * (x 0) ^ 2) (fun x ↦ x 0)
    (continuous_const.mul ((continuous_apply 0).pow 2)) (continuous_apply 0)
    (fun x y _ _ ↦ by
      simp only [Fin.sum_univ_one]
      exact le_of_eq (by ring))
    (fun x y _ _ ↦ by
      simp only [Fin.sum_univ_one, one_mul, Real.sqrt_sq_eq_abs, le_refl]) 1).2
  rw [integral_const, probReal_univ, one_smul]
  exact hm

end Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4DForged1
