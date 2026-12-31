/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSourceCarryingRGAndWeylO4Weld4D

set_option autoImplicit false

namespace Aperanton.UVSourceCarryingRGAndWeylO4Weld4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVSourceCarryingRGAndWeylO4Weld4D

noncomputable section

/-- `k1`: Concrete evaluation of `isoCurvQuad4D_o4_invariant` and
    `rot01_preserves_weyl_vs_perm_kills_weyl` on `F₀` (`F₀ 0 1 = 1, F₀ 1 0 = -1`):
    `isoCurvQuad4D F₀ = 1` is `O(4)`-invariant, `weylSplitQuad4D F₀ = 1` is preserved by `R345`,
    and the 3-permutation matching sum vanishes identically. -/
theorem k1_weyl_vs_o4_concrete :
    let F₀ : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, 1, 0, 0;
        -1, 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0]
    let R345 := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
    isoCurvQuad4D (actOrthogMat4D R345 F₀) = 1 ∧
    weylSplitQuad4D (actOrthogMat4D R345 F₀) = 1 ∧
    weylSplitQuad4D F₀ +
      weylSplitQuad4D (actOrthogMat4D (toOrthogonal (ofPerm (Equiv.swap 1 2))) F₀) +
      weylSplitQuad4D (actOrthogMat4D (toOrthogonal (ofPerm (Equiv.swap 1 3))) F₀) = 0 := by
  intro F₀ R345
  have hskew : F₀ᵀ = -F₀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [F₀]
  have hiso : isoCurvQuad4D F₀ = 1 := by
    unfold isoCurvQuad4D; simp [Fin.sum_univ_four, F₀]; norm_num
  have hf := rot01_alone_admits_weyl_and_fixed_threshold_16m_diverges_foils.1
  have hp := (rot01_preserves_weyl_vs_perm_kills_weyl.2.1 hskew).2
  exact ⟨(isoCurvQuad4D_o4_invariant R345 F₀).2.trans hiso, hf.2.2.2.1, hp⟩

/-- `k2`: Concrete evaluation of `weyl_seven_elevenths_contraction_tendsto_zero` at `m = 1`
    (`1 - 7 / 11 = 4 / 11`) and `m → ∞` (`→ 0`). -/
theorem k2_weyl_seven_elevenths_step1_and_limit :
    (∏ s ∈ Finset.range 1, weylStepFactor (7 / 11 : ℝ) 1 s) = 4 / 11 ∧
    Tendsto (fun m : ℕ ↦ ∏ s ∈ Finset.range m, weylStepFactor (7 / 11 : ℝ) 1 s)
      atTop (𝓝 0) := by
  refine ⟨?_, weyl_seven_elevenths_contraction_tendsto_zero.2⟩
  simp [weylStepFactor]
  norm_num

/-- `k3`: Concrete `SU(2)` `linkHaar4D` instantiation of
    `goodEvent_subexp_moment_and_radius_suppression` and
    `dyadic_curvSq_step_cancels_canonicalCubeScale`. -/
theorem k3_su2_linkHaar_goodEvent_and_scale_cancel :
    (∫ _U : Link4D (cube4 2) → SU2Group, |(0 : ℝ)| ^ 2
        ∂(linkHaar4D SU2Group (cube4 2))) ≤
      (1 : ℝ) ^ 2 * (Nat.factorial 2 : ℝ) +
        (1 : ℝ) ^ 2 * (linkHaar4D SU2Group (cube4 2)).real (Set.univ : Set _)ᶜ ∧
    canonicalCubeScale 1 (twoLoopSpacing 1 1) 5 *
        (3 * ((1 / 16 : ℝ)) ^ (5 - 2) * (2 : ℝ) ^ 2) =
      (1 : ℝ)⁻¹ * 3 * ((twoLoopSpacing 1 1 2)⁻¹) ^ 4 * (2 : ℝ) ^ 2 := by
  have : IsProbabilityMeasure (linkHaar4D SU2Group (cube4 2)) := by
    unfold linkHaar4D; infer_instance
  have hm := goodEvent_subexp_moment_and_radius_suppression.1
    (linkHaar4D SU2Group (cube4 2)) MeasurableSet.univ
    (X := fun _ ↦ 0) (Y := fun _ ↦ 0) (B_max := 1) (C_Y := 1) (k := 2)
    zero_le_one (integrable_const _) ((integrable_const _).indicator MeasurableSet.univ)
    (fun _ ↦ by norm_num) (fun _ _ ↦ le_rfl)
    (by simp [Nat.factorial])
  exact ⟨hm, dyadic_curvSq_step_cancels_canonicalCubeScale one_pos one_pos 1 3 2 (by decide)⟩

/-- `k4`: Concrete two-sided `16^m * exp(-κ m)` divergence (`κ = 1 < 4 log 2`) vs `R_cut = 4`
    convergence (`4 * 1 * log 2 < 1 * 4`). -/
theorem k4_global_union_vs_radius_cut :
    Tendsto (fun m : ℕ ↦ ((16 : ℝ)) ^ m * Real.exp (-(1 : ℝ) * (m : ℝ))) atTop atTop ∧
    Tendsto (fun m : ℕ ↦ ((16 : ℝ)) ^ (1 * m) * Real.exp (-(1 : ℝ) * 4 * (m : ℝ)))
      atTop (𝓝 0) := by
  have hlog2_gt : (1 : ℝ) < 4 * Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hlog2_lt : 4 * ((1 : ℕ) : ℝ) * Real.log 2 < (1 : ℝ) * 4 := by
    have h := Real.log_two_lt_d9
    push_cast
    linarith
  exact ⟨rot01_alone_admits_weyl_and_fixed_threshold_16m_diverges_foils.2 hlog2_gt,
    goodEvent_subexp_moment_and_radius_suppression.{0}.2 hlog2_lt⟩

end

end Aperanton.UVSourceCarryingRGAndWeylO4Weld4DProbe
