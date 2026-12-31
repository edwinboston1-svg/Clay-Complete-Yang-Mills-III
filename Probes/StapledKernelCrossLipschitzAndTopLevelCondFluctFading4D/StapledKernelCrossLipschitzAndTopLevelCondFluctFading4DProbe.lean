/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D

/-!
# Positive KAT and Axiom Probe for `StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D`
-/

set_option autoImplicit false

namespace Aperanton.StapledKernelCrossLipschitzProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D

/-- `K1`: Degenerate `a = 0` check of `stapledPathHolonomy_eq_start_mul_end_inv`,
    `stapledLinkKer_negLog_lip_le`, and `stapledLinkKer_negLog_mixedDiff_le` on `SU2Group`. -/
theorem kat1_zero_a_stapled_factor_and_lip_su2
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (ℓ : Link4D Nc)
    (U₁ U₂ : Link4D (scaleBox4D 1 Nc) → carrierRange su2IsCompactConnectedSimpleLieGroup)
    (v₀ : carrierRange su2IsCompactConnectedSimpleLieGroup)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy U₁ ℓ η σ =
      stapledStartFactor U₁ ℓ η σ * (stapledEndFactor U₁ ℓ η σ)⁻¹ ∧
    |(-Real.log (stapledLinkKer (carrierRange su2IsCompactConnectedSimpleLieGroup)
          (matrixPlaq su2IsCompactConnectedSimpleLieGroup) 0 U₁ ℓ v₀)) -
      (-Real.log (stapledLinkKer (carrierRange su2IsCompactConnectedSimpleLieGroup)
          (matrixPlaq su2IsCompactConnectedSimpleLieGroup) 0 U₂ ℓ v₀))| ≤ 0 := by
  refine ⟨stapledPathHolonomy_eq_start_mul_end_inv U₁ ℓ η σ, ?_⟩
  let δmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun e : Link4D (scaleBox4D 1 Nc) ↦ frobNorm ((U₁ e).1.1 - (U₂ e).1.1))
  have hδ_nn : 0 ≤ δmax := by
    let e₀ : Link4D (scaleBox4D 1 Nc) := (0, 0)
    exact (frobNorm_nonneg _).trans (Finset.le_sup'
      (fun e : Link4D (scaleBox4D 1 Nc) ↦ frobNorm ((U₁ e).1.1 - (U₂ e).1.1))
      (Finset.mem_univ e₀))
  have h := stapledLinkKer_negLog_lip_le su2IsCompactConnectedSimpleLieGroup
    (Nc := Nc) (Nf := scaleBox4D 1 Nc) (fun _ ↦ rfl) 0 ℓ
    (δ := δmax) hδ_nn
    (fun e _ ↦ Finset.le_sup'
      (fun e' : Link4D (scaleBox4D 1 Nc) ↦ frobNorm ((U₁ e').1.1 - (U₂ e').1.1))
      (Finset.mem_univ e)) v₀
  refine h.trans ?_
  norm_num

/-- `K2`: Degenerate `lam = 0` (`B 1 = B 0`) and `B_G = 0` (`G = 0`) checks of
    `flatLayered_arbitraryInnerPot_boundedPickup_fading` with non-convex double-well inner
    potential `J_in y = -((y 0)^2)`. -/
theorem kat2_nonconvex_innerPot_zero_lam_and_contraction :
    let D : ℕ → ℕ := fun _ ↦ 1
    let A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ :=
      fun _ _ x ↦ (x 0) ^ 2
    let B : ℝ → (Fin (D 0) → ℝ) → ℝ := fun _ x ↦ (x 0) ^ 2
    let J_in : (Fin (D 1) → ℝ) → ℝ := fun y ↦ -((y 0) ^ 2)
    let G : (Fin (D 1) → ℝ) → ℝ := fun y ↦ y 0
    |boxProbExpect (flatDim D 1) (-1) 1
        (fun z ↦ J_in (flatHead D 1 z) + flatLayeredDensity D A B 1 1 z)
        (fun z ↦ G (flatHead D 1 z)) -
      boxProbExpect (flatDim D 1) (-1) 1
        (fun z ↦ J_in (flatHead D 1 z) + flatLayeredDensity D A B 1 0 z)
        (fun z ↦ G (flatHead D 1 z))| ≤ 0 ∧
    ((1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) < 1) := by
  intro D A B J_in G
  refine ⟨?_, by norm_num⟩
  have hJin : Continuous J_in := ((continuous_apply 0).pow 2).neg
  have hG : Continuous G := continuous_apply 0
  have hB : Continuous (B 0) := (continuous_apply 0).pow 2
  have hAc : ∀ k < 1, Continuous fun p : (Fin (D (k + 1)) → ℝ) × (Fin (D k) → ℝ) ↦
      A k p.1 p.2 := fun _ _ ↦ ((continuous_apply 0).comp continuous_snd).pow 2
  have hconv : ∀ y : Fin (D 1) → ℝ, (∀ j, y j ∈ Set.Icc (-1 : ℝ) 1) →
      MidConvexOn (flatDim D 0) (-1) 1
        (fun w ↦ A 0 y (flatHead D 0 w) + flatLayeredDensity D A B 0 0 w) 1 := by
    intro _ _ w₁ w₂ _ _
    let i0 : Fin (flatDim D 0) := ⟨0, by decide⟩
    change ((w₁ i0 + w₂ i0) / 2) ^ 2 + ((w₁ i0 + w₂ i0) / 2) ^ 2 ≤
      (((w₁ i0) ^ 2 + (w₁ i0) ^ 2) + ((w₂ i0) ^ 2 + (w₂ i0) ^ 2)) / 2 -
        (1 / 8) * ∑ i : Fin (flatDim D 0), (w₁ i - w₂ i) ^ 2
    have hsum1 : (∑ i : Fin (flatDim D 0), (w₁ i - w₂ i) ^ 2) =
        (w₁ i0 - w₂ i0) ^ 2 :=
      Fin.sum_univ_one (fun i : Fin 1 ↦ (w₁ i - w₂ i) ^ 2)
    rw [hsum1]
    nlinarith [sq_nonneg (w₁ i0 - w₂ i0)]
  have hf := flatLayered_arbitraryInnerPot_boundedPickup_fading
    (D := D) (a := -1) (b := 1) (κ := 1) (ℓ := 0) (lam := 0) (B_G := 1)
    (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
    (A := A) (B := B) 0 hJin hG
    (fun _ hy ↦ abs_le.mpr ⟨(hy 0).1, (hy 0).2⟩)
    hB hB
    (fun _ _ _ _ ↦ by simp [B])
    hAc
    (fun _ _ _ _ _ _ _ _ _ _ ↦ by simp [A])
    hconv hconv
  refine hf.trans ?_
  norm_num

#print axioms kat1_zero_a_stapled_factor_and_lip_su2
#print axioms kat2_nonconvex_innerPot_zero_lam_and_contraction

end Aperanton.StapledKernelCrossLipschitzProbe
