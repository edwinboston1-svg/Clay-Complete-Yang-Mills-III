/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D

/-!
# Forged Control 1 (`linkHaar4D SU2Group (cube4 2)` Weakening `η_ext ≤ 1 / 2` to `η_ext ≤ 1`)
-/

set_option autoImplicit false

namespace Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4DForged1

open MeasureTheory Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4D

private lemma forged1_su2_linkHaar_eta_le_one
    {η_ext : ℝ} (hη_bad : η_ext ≤ 1)
    (hlf : (∫ _U in (Set.univ : Set (Link4D (cube4 2) → SU2Group))ᶜ, (1 : ℝ)
        ∂(linkHaar4D SU2Group (cube4 2))) ≤ η_ext * 1) :
    (∫ _U in (Set.univ : Set (Link4D (cube4 2) → SU2Group)),
        (1 : ℝ) * Real.exp ((1 : ℝ) * ((0 : ℝ) - 0)) ∂(linkHaar4D SU2Group (cube4 2))) / 1 ≤
      2 * Real.exp (|(1 : ℝ)| * 0 + (1 / 2 : ℝ) * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2) := by
  have h1 : (1 : ℝ) = ∫ _U : Link4D (cube4 2) → SU2Group, (1 : ℝ)
      ∂(linkHaar4D SU2Group (cube4 2)) := by
    rw [integral_const, probReal_univ, one_smul]
  exact smallField_indicator_mgf_of_extended_subgaussian (linkHaar4D SU2Group (cube4 2))
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) Set.univ MeasurableSet.univ
    (Z_true := 1) (Z_ext := 1) (μ_true := 0) (μ_ext := 0) (η_ext := η_ext) (δ_μ := 0)
    (σ := 1) (t := 1)
    one_pos one_pos h1 h1 (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    (integrable_const _) (integrable_const _) (integrable_const _) (integrable_const _)
    (fun _ _ ↦ rfl) hlf hη_bad (by simp)
    (by
      rw [div_one]
      simp only [sub_zero, mul_zero, Real.exp_zero, mul_one, integral_const, probReal_univ,
        one_smul]
      exact Real.one_le_exp (by norm_num))

end Aperanton.SmoothConvexFibreExtensionAndPureUVCollar4DForged1
