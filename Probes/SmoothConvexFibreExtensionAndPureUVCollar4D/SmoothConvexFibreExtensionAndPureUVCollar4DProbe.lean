/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D

/-!
# Verification Probe (`k1`–`k5`) for `Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D`
(`SCFE1`–`SCFE5`)
-/

set_option autoImplicit false

namespace Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4DProbe

open MeasureTheory Set Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D

private lemma k1_scfe1_pi_div_three_agree :
    convexCosExt (Real.pi / 3) (Real.pi / 6) = 1 - Real.cos (Real.pi / 6) :=
  (convexCosExt_eq_one_sub_cos_of_abs_le (by linarith [Real.pi_pos])
    (abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)).2.2

private lemma k2_scfe2_midpoint_pi_div_three (x y : ℝ) :
    convexCosExt (Real.pi / 3) ((x + y) / 2) ≤
      (convexCosExt (Real.pi / 3) x + convexCosExt (Real.pi / 3) y) / 2 -
        (Real.cos (Real.pi / 3) / 8) * (x - y) ^ 2 :=
  (convexCosExt_bregman_and_midpoint_strong_convexity
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).2.2 x y

private lemma k3_scfe2b_extended_fibre_zero_coerc (x y : Fin 1 → ℝ) :
    extendedFibrePotential (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) 2 (Real.pi / 3)
        (fun i ↦ (x i + y i) / 2) ≤
      (extendedFibrePotential (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) 2 (Real.pi / 3) x +
        extendedFibrePotential (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) 2 (Real.pi / 3) y) / 2 -
        ((2 * Real.cos (Real.pi / 3) * 1) / 8) * ∑ i : Fin 1, (1 : ℝ) * (x i - y i) ^ 2 :=
  (extendedFibre_agreement_and_midpoint_strong_convexity
    (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) (fun _ ↦ 1) (β := 2) (r₀ := Real.pi / 3) (γ_fib := 1)
    (by norm_num) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (fun v ↦ by simp)).2 x y

private lemma k4_scfe3_su2_linkHaar_mgf_transfer :
    (∫ _U in (Set.univ : Set (Link4D (cube4 2) → SU2Group)),
        (1 : ℝ) * Real.exp ((1 : ℝ) * ((0 : ℝ) - 0)) ∂(linkHaar4D SU2Group (cube4 2))) / 1 ≤
      2 * Real.exp (|(1 : ℝ)| * 0 + (1 / 2 : ℝ) * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2) := by
  have h1 : (1 : ℝ) = ∫ _U : Link4D (cube4 2) → SU2Group, (1 : ℝ)
      ∂(linkHaar4D SU2Group (cube4 2)) := by
    rw [integral_const, probReal_univ, one_smul]
  exact smallField_indicator_mgf_of_extended_subgaussian (linkHaar4D SU2Group (cube4 2))
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) Set.univ MeasurableSet.univ
    (Z_true := 1) (Z_ext := 1) (μ_true := 0) (μ_ext := 0) (η_ext := 0) (δ_μ := 0) (σ := 1) (t := 1)
    one_pos one_pos h1 h1 (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    (integrable_const _) (integrable_const _) (integrable_const _) (integrable_const _)
    (fun _ _ ↦ rfl) (by simp) (by norm_num) (by simp)
    (by
      rw [div_one]
      simp only [sub_zero, mul_zero, Real.exp_zero, mul_one, integral_const, probReal_univ,
        one_smul]
      exact Real.one_le_exp (by norm_num))

private lemma k5_scfe4_and_scfe5_controls :
    (∀ (s : Fin 16) (d : Fin 4), siteBit s d = 0 → cube01AxialDepth s d ≤ 3) ∧
    Real.cos (Real.pi / 3) * (1 / 10 : ℝ) = 1 / 20 :=
  ⟨cube01_axialTree_max_depth_three_decide.2.2.2.2.2,
    scfe_zero_hyp_pi_div_three_and_depth3_controls.2.1⟩

end Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4DProbe
