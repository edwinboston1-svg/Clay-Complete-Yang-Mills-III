/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D

/-!
# Verification Probe (`k1`–`k4`) for `Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D`
(`PLHJ1`–`PLHJ4`)

Instantiates all four `PLHJ` sections concretely on `[0, 1]^2`, `linkHaar4D SU2Group (cube4 2)`,
the `SU(2)` Lie alcove ball, and the `{0, 1}⁴` axial tree.
-/

set_option autoImplicit false

namespace Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4DProbe

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D

theorem k1_plhj1_interval_and_box :
    Real.sqrt ((∫ _x in (0 : ℝ)..1, (1 : ℝ)) * (∫ _y in (0 : ℝ)..1, (1 : ℝ))) ≤
      ∫ _u in (0 : ℝ)..1, (1 : ℝ) ∧
    Real.sqrt (boxIterIntegral 2 0 1 (fun _ ↦ 1) * boxIterIntegral 2 0 1 (fun _ ↦ 1)) ≤
      boxIterIntegral 2 0 1 (fun _ ↦ 1) := by
  refine ⟨?_, ?_⟩
  · exact prekopa_leindler_interval_pos_midpoint zero_le_one
      continuous_const continuous_const continuous_const
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
      (fun _ _ _ _ ↦ by simp only [mul_one, Real.sqrt_one, le_refl])
  · exact prekopa_leindler_box_pos_midpoint zero_lt_one 2
      continuous_const continuous_const continuous_const
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
      (fun _ _ _ _ ↦ by simp only [mul_one, Real.sqrt_one, le_refl])

theorem k2_plhj2_maurey_zero_potential (t : ℝ) :
    (∫ _U, boxProbExpect 1 (-1) 1 (fun x ↦ (x 0) ^ 2)
        (fun _ ↦ Real.exp (t * 0)) ∂(linkHaar4D SU2Group (cube4 2))) ≤
      Real.exp (0 ^ 2 * t ^ 2 / 2) := by
  have hU_cont : Continuous (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2) := (continuous_apply 0).pow 2
  have hm := (maurey_box_strong_midpoint_convex_subgaussian_mgf 1
    (a := -1) (b := 1) (κ := 2) (L_lip := 0)
    (W := fun x ↦ (x 0) ^ 2) (f := fun _ ↦ (0 : ℝ))
    (by norm_num) (by norm_num) (le_refl 0)
    hU_cont continuous_const
    (fun x y _ _ ↦ by
      simp only [Fin.sum_univ_one]
      have hid : ((x 0 + y 0) / 2) ^ 2 =
          ((x 0) ^ 2 + (y 0) ^ 2) / 2 - (2 / 8 : ℝ) * (x 0 - y 0) ^ 2 := by ring
      linarith)
    (fun _ _ _ _ ↦ by simp only [sub_self, abs_zero, zero_mul, le_refl]) t).2
  have h0 : boxProbExpect 1 (-1) 1 (fun x ↦ (x 0) ^ 2) (fun _ ↦ (0 : ℝ)) = 0 := by
    unfold boxProbExpect
    simp only [zero_mul, boxIterIntegral, intervalIntegral.integral_zero, zero_div]
  rw [h0, sub_zero] at hm
  rw [integral_const, probReal_univ, one_smul]
  exact hm

theorem k3_plhj3_haar_convex :
    0 ≤ su2NegLogSinc (Real.pi / 4) ∧
    2 * su2NegLogSinc (euclidNorm3 (fun _ ↦ 0) / 2) ≤
      (2 * su2NegLogSinc (euclidNorm3 (fun _ ↦ 0) / 2) +
        2 * su2NegLogSinc (euclidNorm3 (fun _ ↦ 0) / 2)) / 2 := by
  have h1 := su2NegLogSinc_strictMono_and_midpoint_convex.1 (Real.pi / 4)
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h0 : euclidNorm3 (fun _ ↦ 0) < 2 * Real.pi := by
    unfold euclidNorm3
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero]
    positivity
  have h2 := su2HaarNegLogJac_midpoint_convex_alcove h0 h0
  have hm : (fun _ : Fin 3 ↦ ((0 : ℝ) + 0) / 2) = fun _ ↦ 0 := by funext _; ring
  rw [hm] at h2
  exact ⟨h1, h2⟩

theorem k4_plhj4_tree_and_unitary :
    (Finset.univ.filter (fun p : (Fin 4 → Bool) × Fin 4 ↦
      p.1 p.2 = false ∧ hypercube4AxialPlaqCount p.1 p.2 = 0)).card = 15 ∧
    Aperanton.SimpleLieMatrixReduction4D.frobNorm
      (((1 : Matrix.unitaryGroup (Fin 2) ℂ) * 1 * 1).1 - 1) ^ 2 ≤ 36 * 0 := by
  refine ⟨hypercube4_axialTree_depth_le_three.1, ?_⟩
  exact unitary_three_plaq_prod_frob_sq_le_36 1 1 1 (le_refl 0)
    (by simp only [Submonoid.coe_one, sub_self,
      Aperanton.SimpleLieMatrixReduction4D.frobNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, le_refl])
    (by simp only [Submonoid.coe_one, sub_self,
      Aperanton.SimpleLieMatrixReduction4D.frobNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, le_refl])
    (by simp only [Submonoid.coe_one, sub_self,
      Aperanton.SimpleLieMatrixReduction4D.frobNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, le_refl])

end Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4DProbe
