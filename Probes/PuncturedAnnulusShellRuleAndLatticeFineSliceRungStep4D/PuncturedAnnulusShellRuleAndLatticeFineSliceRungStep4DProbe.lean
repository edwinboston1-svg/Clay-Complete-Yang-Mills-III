/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D

set_option autoImplicit false

namespace Aperanton.PuncturedAnnulusShellRuleProbe

open Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D

noncomputable section

private abbrev dimTwo4 : Fin 4 → ℕ := fun _ ↦ 2
private abbrev dimFour4 : Fin 4 → ℕ := fun _ ↦ 4

private lemma hNf_two_four : ∀ μ : Fin 4, dimFour4 μ = 2 * dimTwo4 μ :=
  fun _ ↦ rfl

/-- Positive KAT 1: Full-hole puncture (`H = Finset.univ`) empties every shell
    (`puncturedShellDim4D = 0`) and empty-hole puncture (`H = ∅`) preserves
    `concentricBlockAnnulus4D`. -/
theorem su2_puncturedShellDim_univ_and_empty_kat :
    puncturedShellDim4D su2IsCompactConnectedSimpleLieGroup hNf_two_four
      (0 : Site4D dimTwo4) 0 1 Finset.univ 0 = 0 ∧
    puncturedAnnulus4D (0 : Site4D dimTwo4) 0 1 ∅ =
      ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D.concentricBlockAnnulus4D
        (0 : Site4D dimTwo4) 0 1 := by
  refine ⟨?_, Finset.sdiff_empty⟩
  have hemp : puncturedShell4D (0 : Site4D dimTwo4) 0 1 Finset.univ 0 = ∅ := by
    ext z; simp [puncturedShell4D]
  unfold puncturedShellDim4D regBlockFibreDim
  rw [card_nonTreeIn4D_eq_fortyNine_mul, hemp, Finset.card_empty, Nat.mul_zero, Nat.zero_mul]

/-- Positive KAT 2: `fiveShellWindow_integratedFineSlice_coarse_expLayerCross` on a separable
    quadratic fine density (`L_ker = 0`, `m_dir = 0`, `M_c = 1`, `M_f = 6`) establishes strict
    geometric rate `0 < ρ_f ^ 2 < 1` and exact `0`-constant `ExpLayerCrossLipOn`. -/
theorem fiveShellWindow_zeroCoupling_kat :
    let D_f : ℕ → ℕ := fun _ ↦ 1
    let D_c : ℕ → ℕ := fun _ ↦ 1
    let N_st := expLayerMacroStep ((0 / (1 - (0 : ℝ) ^ 2)) / 2) 0
    let ρ_f := (1 / 2 : ℝ) ^ (1 / (N_st : ℝ))
    0 < ρ_f ^ 2 ∧ ρ_f ^ 2 < 1 ∧
    ExpLayerCrossLipOn D_c (-1) 1
      (0 + 2 * (0 : ℝ) ^ 2 / (ρ_f ^ 2 * Real.sqrt (1 - (0 : ℝ) ^ 2) * 2))
      (ρ_f ^ 2) 1
      (fun _y : Fin (flatDim D_c 1) → ℝ ↦
        boxFreeEnergy (flatDim D_f 6) (-1) 1
          (fun u : Fin (flatDim D_f 6) → ℝ ↦ ∑ idx, (u idx) ^ 2)) := by
  intro D_f D_c N_st ρ_f
  have hsc : MidConvexOn (flatDim D_f 6) (-1) 1
      (fun u : Fin (flatDim D_f 6) → ℝ ↦ ∑ idx, (u idx) ^ 2) 2 := by
    intro x y _ _
    have hpt : ∀ i : Fin (flatDim D_f 6),
        ((x i + y i) / 2) ^ 2 = ((x i) ^ 2 + (y i) ^ 2) / 2 - (2 / 8 : ℝ) * (x i - y i) ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hX : ExpLayerCrossLipOn D_f (-1) 1 0 0 6
      (fun u : Fin (flatDim D_f 6) → ℝ ↦ ∑ idx, (u idx) ^ 2) := by
    intro i j hji hiM z _ u u' _ _ v v' _ _
    -- Separable coordinate sum has zero mixed difference across distinct layers `j < i`
    have hsep : ∀ (N : ℕ) (i' j' : ℕ), j' < i' → i' ≤ N →
        ∀ (z₀ : Fin (flatDim D_f N) → ℝ) (ua ub : Fin (D_f i') → ℝ) (va vb : Fin (D_f j') → ℝ),
          ((∑ idx, (flatLayerSet D_f N i' (flatLayerSet D_f N j' z₀ vb) ub idx) ^ 2) -
              (∑ idx, (flatLayerSet D_f N i' (flatLayerSet D_f N j' z₀ vb) ua idx) ^ 2)) -
            ((∑ idx, (flatLayerSet D_f N i' (flatLayerSet D_f N j' z₀ va) ub idx) ^ 2) -
              (∑ idx, (flatLayerSet D_f N i' (flatLayerSet D_f N j' z₀ va) ua idx) ^ 2)) = 0 := by
      intro N
      induction N with
      | zero => intro i' j' hlt hi0; omega
      | succ N' ih =>
          intro i' j' hlt hi1 z₀ ua ub va vb
          have hsq_app : ∀ (a : Fin (D_f (N' + 1)) → ℝ) (b : Fin (flatDim D_f N') → ℝ),
              (∑ idx : Fin (flatDim D_f (N' + 1)), (Fin.append a b idx) ^ 2) =
                (∑ q, (a q) ^ 2) + (∑ r, (b r) ^ 2) := fun a b ↦ by
            change (∑ idx : Fin (D_f (N' + 1) + flatDim D_f N'), (Fin.append a b idx) ^ 2) = _
            rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
          by_cases htop : i' = N' + 1
          · subst htop
            have hj_ne : j' ≠ N' + 1 := ne_of_lt hlt
            dsimp only [flatLayerSet]
            simp only [hj_ne, ↓reduceDIte]
            have htl : ∀ v₀ : Fin (D_f j') → ℝ,
                flatTail D_f N' (Fin.append (flatHead D_f (N' + 1) z₀)
                  (flatLayerSet D_f N' j' (flatTail D_f N' z₀) v₀)) =
                flatLayerSet D_f N' j' (flatTail D_f N' z₀) v₀ :=
              fun _ ↦ funext fun r ↦ Fin.append_right _ _ r
            rw [htl vb, htl va, hsq_app, hsq_app, hsq_app, hsq_app]
            ring
          · have hj_ne : j' ≠ N' + 1 := by omega
            have hi_le : i' ≤ N' := by omega
            have hstep : ∀ (u₀ : Fin (D_f i') → ℝ) (v₀ : Fin (D_f j') → ℝ),
                (∑ idx : Fin (flatDim D_f (N' + 1)),
                  (flatLayerSet D_f (N' + 1) i'
                    (flatLayerSet D_f (N' + 1) j' z₀ v₀) u₀ idx) ^ 2) =
                (∑ q, (flatHead D_f (N' + 1) z₀ q) ^ 2) +
                (∑ r, (flatLayerSet D_f N' i'
                  (flatLayerSet D_f N' j' (flatTail D_f N' z₀) v₀) u₀ r) ^ 2) :=
              fun u₀ v₀ ↦ by
                dsimp only [flatLayerSet]
                simp only [htop, hj_ne, ↓reduceDIte]
                have hhd : flatHead D_f (N' + 1) (Fin.append (flatHead D_f (N' + 1) z₀)
                    (flatLayerSet D_f N' j' (flatTail D_f N' z₀) v₀)) =
                    flatHead D_f (N' + 1) z₀ := flatHead_succ_append _ _ _ _
                have htl : flatTail D_f N' (Fin.append (flatHead D_f (N' + 1) z₀)
                    (flatLayerSet D_f N' j' (flatTail D_f N' z₀) v₀)) =
                    flatLayerSet D_f N' j' (flatTail D_f N' z₀) v₀ :=
                  funext fun r ↦ Fin.append_right _ _ r
                rw [hhd, htl, hsq_app]
            rw [hstep ub vb, hstep ua vb, hstep ub va, hstep ua va]
            linarith [ih i' j' hlt hi_le (flatTail D_f N' z₀) ua ub va vb]
    rw [hsep 6 i j hji hiM z u u' v v', abs_zero]
    simp
  have hc : Continuous fun p : (Fin (flatDim D_f 6) → ℝ) × (Fin (flatDim D_c 1) → ℝ) ↦
      ∑ idx : Fin (flatDim D_f 6), (p.1 idx) ^ 2 :=
    continuous_finsetSum _ fun idx _ ↦ ((continuous_apply idx).comp continuous_fst).pow 2
  obtain ⟨hp1, hp2, _, hcr⟩ := fiveShellWindow_integratedFineSlice_coarse_expLayerCross
    (D_f := D_f) (D_c := D_c) (a_f := -1) (b_f := 1) (a_c := -1) (b_c := 1)
    (κ_f := 2) (ℓ_f := 0) (γ_f := 0) (L_ker := 0) (m_dir := 0)
    (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) le_rfl
    (M_f := 6) (M_c := 1) (by decide)
    (W_fine := fun u _ ↦ ∑ idx, (u idx) ^ 2) hc
    (fun _ _ ↦ hsc) (fun _ _ ↦ hX)
    (fun _ _ _ _ _ _ _ _ ↦ ⟨fun _ _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp)
  exact ⟨hp1, hp2, hcr⟩

#print axioms su2_puncturedShellDim_univ_and_empty_kat
#print axioms fiveShellWindow_zeroCoupling_kat

end

end Aperanton.PuncturedAnnulusShellRuleProbe
