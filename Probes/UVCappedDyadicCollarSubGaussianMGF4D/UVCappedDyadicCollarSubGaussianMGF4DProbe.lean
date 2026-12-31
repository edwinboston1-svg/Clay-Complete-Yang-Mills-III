/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCappedDyadicCollarSubGaussianMGF4D

/-!
# Verification Probe (`k1`–`k4`) for `Aperanton.UVCappedDyadicCollarSubGaussianMGF4D`
(`UCDC1`–`UCDC5`)

Instantiates all `UCDC` theorem groups concretely on dyadic UV collars and bare 4D Wilson
`linkHaar4D SU2Group (cube4 2)` / `ymExpect4D SU2Group`.
-/

set_option autoImplicit false

namespace Aperanton.UVCappedDyadicCollarSubGaussianMGF4DProbe

open MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.UVCappedDyadicCollarSubGaussianMGF4D

private lemma k1_ucdc1_radius_sep_and_depth :
    32 * (1 / 32 : ℝ) * (uvCappedCollarRadius 2 5 (1 / 32) 10 : ℝ) ≤ 10 ∧
    uvCappedCollarRadius 2 5 (1 / 32) 10 ≤ 2 ^ (5 - 2) :=
  uvCappedCollar_sep_and_dyadic_depth 2 5 (by norm_num) (by norm_num)

private lemma k2_ucdc2_su2_haar_tower_step (t : ℝ) :
    ∫ U, (Set.univ : Set (Link4D (cube4 2) → SU2Group)).indicator
        (fun _W ↦ Real.exp (t * (0 : ℝ)) * (1 : ℝ)) U ∂(linkHaar4D SU2Group (cube4 2)) ≤
      1 * Real.exp ((1 / 2) * ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) * t ^ 2) := by
  refine tower_step_subgaussian_mgf (linkHaar4D SU2Group (cube4 2)) Set.univ MeasurableSet.univ
    (fun _ ↦ 0) (fun _ ↦ 1) aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ Real.one_le_exp (by positivity))
    ((integrable_const (1 : ℝ)).congr (Filter.Eventually.of_forall fun _ ↦ by simp)) ?_
  simp only [Set.indicator_univ, mul_zero, Real.exp_zero, integral_const, probReal_univ,
    smul_eq_mul, one_mul]
  exact Real.one_le_exp (by positivity)

private lemma k3_ucdc4_shell_target_uv_and_ir :
    (min (1 / 10 : ℝ) (1 / 4))⁻¹ ^ (4 * 2) ≤
      (max 1 (1 / 4 : ℝ)⁻¹) ^ (4 * 2) * (1 + (1 / 10 : ℝ) ^ (-(4 * (2 : ℤ) + 3))) ∧
    (min (10 : ℝ) (1 / 4))⁻¹ ^ (4 * 2) ≤
      (max 1 (1 / 4 : ℝ)⁻¹) ^ (4 * 2) * (1 + (10 : ℝ) ^ (-(4 * (2 : ℤ) + 3))) :=
  ⟨min_uv_cap_inv_pow_le_shell_target (by norm_num) (by norm_num) 2,
    min_uv_cap_inv_pow_le_shell_target (by norm_num) (by norm_num) 2⟩

private lemma k4_ucdc5_su2_ymExpect4D_and_ir_foil :
    uvCappedCollarRadius 2 5 (1 / 32 : ℝ) 100 = 8 ∧
    2 ^ (5 - 2) < Nat.floor ((100 : ℝ) / (32 * (1 / 32 : ℝ))) ∧
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 2 (cube4 2)
      (fun U ↦ ∏ _i : Fin 2,
        Real.exp ((1 / 2 : ℝ) *
          (charPlaq SU2Group su2FundRep (U ((0 : Site4D (cube4 2)), 0)) / 2))) ≤
      (Real.exp (1 / 2)) ^ 2 *
        Real.exp ((1 / 2) * ∑ _i : Fin 2, (1 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2) :=
  ⟨(ymExpect4D_uvCapped_exterior_subgaussian_and_su2_witness.{0}).2.2.1,
    (ymExpect4D_uvCapped_exterior_subgaussian_and_su2_witness.{0}).2.2.2.1,
    (ymExpect4D_uvCapped_exterior_subgaussian_and_su2_witness.{0}).2.2.2.2⟩

end Aperanton.UVCappedDyadicCollarSubGaussianMGF4DProbe
