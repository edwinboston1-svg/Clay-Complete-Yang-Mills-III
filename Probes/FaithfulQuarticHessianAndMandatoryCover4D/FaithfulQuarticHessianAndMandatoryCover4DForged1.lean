/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulQuarticHessianAndMandatoryCover4D

/-!
# Negative Forgery 1 for `Aperanton.FaithfulQuarticHessianAndMandatoryCover4D`

Lattice-measure control: weakens the `linkHaar4D` half-box wrapping `L¹` remainder hypothesis in
`nonWrappingPolymer_to_generalRangeExitTube` from `(1 / 5120 : ℝ)` to `(1 / 1280 : ℝ)`.
-/

set_option autoImplicit false

namespace Aperanton.FaithfulQuarticHessianAndMandatoryCover4DForged1

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.AllCompactSimpleLieGroups Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.PerturbativeUVDriftCone4D

local instance instNeZeroBoxHalfFQMCForged1 (M₀ : ℕ) [NeZero M₀] :
    ∀ μ : Fin 4, NeZero (boxHalf4D M₀ μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩

local instance instNeZeroBoxFullFQMCForged1 (M₀ : ℕ) [NeZero M₀] :
    ∀ μ : Fin 4, NeZero (boxFull4D M₀ μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩

local instance instNeZeroDyadicOneFQMCForged1 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] :
    ∀ μ : Fin 4, NeZero (dyadicGrid N 1 μ) := fun μ ↦
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (N μ))⟩

theorem forged1_weakened_linkHaar4D_half_l1
    {M₀ : ℕ} [NeZero M₀]
    (hr₀ : 2 ≤ sharpReblockPatchRadius)
    (hM₀ : 3 * sharpReblockPatchRadius + 1 ≤ M₀)
    (W_h : Finset (Site4D (dyadicGrid (boxHalf4D M₀) 1)) →
      (Link4D (boxHalf4D M₀) → SUNGroup 3) → ℝ)
    (K_h : Finset (Site4D (dyadicGrid (boxHalf4D M₀) 1)) → ℝ)
    (W_f : Finset (Site4D (dyadicGrid (boxFull4D M₀) 1)) →
      (Link4D (boxFull4D M₀) → SUNGroup 3) → ℝ)
    (E_lf_h : (Link4D (boxHalf4D M₀) → SUNGroup 3) → ℝ)
    (E_lf_f : (Link4D (boxFull4D M₀) → SUNGroup 3) → ℝ)
    (hW_h_cont : ∀ γ, Continuous (W_h γ))
    (hW_f_cont : ∀ γ, Continuous (W_f γ))
    (hE_h_cont : Continuous E_lf_h)
    (hE_f_cont : Continuous E_lf_f)
    (hW_h_emp : ∀ U, W_h ∅ U = 0)
    (hW_f_emp : ∀ V, W_f ∅ V = 0)
    (hΦ_gi : IsPatchGaugeInvariant
      (shortPolymerToPatch4D (Nc := boxHalf4D M₀) sharpReblockPatchRadius (fun _ ↦ rfl) W_h))
    (hpatch_match :
      shortPolymerToPatch4D (Nc := boxFull4D M₀) sharpReblockPatchRadius (fun _ ↦ rfl) W_f =
      shortPolymerToPatch4D (Nc := boxHalf4D M₀) sharpReblockPatchRadius (fun _ ↦ rfl) W_h)
    (hloc_h : ∀ γ U₁ U₂,
      (coarsePolymerProj (Nc := boxHalf4D M₀) (fun _ ↦ rfl) γ).Nonempty →
      torusSpan4D (boxHalf4D M₀)
        (coarsePolymerProj (Nc := boxHalf4D M₀) (fun _ ↦ rfl) γ) ≤ sharpReblockPatchRadius →
      patchAt4D sharpReblockPatchRadius U₁ (anchorSite4D sharpReblockPatchRadius
          (coarsePolymerProj (Nc := boxHalf4D M₀) (fun _ ↦ rfl) γ)) =
        patchAt4D sharpReblockPatchRadius U₂ (anchorSite4D sharpReblockPatchRadius
          (coarsePolymerProj (Nc := boxHalf4D M₀) (fun _ ↦ rfl) γ)) →
      W_h γ U₁ = W_h γ U₂)
    (hshift_h : ∀ (v : Site4D (boxHalf4D M₀)) γ U,
      W_h (equivShiftFinePolymer (Nc := boxHalf4D M₀) (fun _ ↦ rfl) v γ) U =
        W_h γ (fun e ↦ U (e.1 + v, e.2)))
    (hloc_f : ∀ γ V₁ V₂,
      (coarsePolymerProj (Nc := boxFull4D M₀) (fun _ ↦ rfl) γ).Nonempty →
      torusSpan4D (boxFull4D M₀)
        (coarsePolymerProj (Nc := boxFull4D M₀) (fun _ ↦ rfl) γ) ≤ sharpReblockPatchRadius →
      patchAt4D sharpReblockPatchRadius V₁ (anchorSite4D sharpReblockPatchRadius
          (coarsePolymerProj (Nc := boxFull4D M₀) (fun _ ↦ rfl) γ)) =
        patchAt4D sharpReblockPatchRadius V₂ (anchorSite4D sharpReblockPatchRadius
          (coarsePolymerProj (Nc := boxFull4D M₀) (fun _ ↦ rfl) γ)) →
      W_f γ V₁ = W_f γ V₂)
    (hshift_f : ∀ (v : Site4D (boxFull4D M₀)) γ V,
      W_f (equivShiftFinePolymer (Nc := boxFull4D M₀) (fun _ ↦ rfl) v γ) V =
        W_f γ (fun e ↦ V (e.1 + v, e.2)))
    (hWK_h : ∀ γ U, |W_h γ U| ≤ |K_h γ|)
    (hK_shift : ∀ (v : Site4D (boxHalf4D M₀)) γ,
      |K_h (equivShiftFinePolymer (Nc := boxHalf4D M₀) (fun _ ↦ rfl) v γ)| = |K_h γ|)
    (hK_site : sitePolymerNorm kappaBanachUV (dyadicGrid (boxHalf4D M₀) 1) K_h ≤ 1)
    (hRw_h_bd : ∀ U : Link4D (boxHalf4D M₀) → SUNGroup 3,
      |∑ Γ_c : Finset (Site4D (boxHalf4D M₀)),
          reblockPolymerActivity (Nc := boxHalf4D M₀) (fun _ ↦ rfl)
            (sharpReblockPatchRadius + 1) (fun γ ↦ W_h γ U) Γ_c| ≤ 1 / 2560)
    (hRw_f_bd : ∀ V : Link4D (boxFull4D M₀) → SUNGroup 3,
      |∑ Γ_c : Finset (Site4D (boxFull4D M₀)),
          reblockPolymerActivity (Nc := boxFull4D M₀) (fun _ ↦ rfl)
            (sharpReblockPatchRadius + 1) (fun γ ↦ W_f γ V) Γ_c| ≤ 1 / 1280)
    (hdens_h : ∀ U : Link4D (boxHalf4D M₀) → SUNGroup 3,
      ((GradedBridgeReduction4D.blockAlong (SUNGroup 3)
          (sunFaithfulGaugeCarrier 3 (by decide)).continuous_wilsonPlaq []
          (GradedBridgeReduction4D.wilsonTheory (SUNGroup 3)
            (sunFaithfulGaugeCarrier 3 (by decide)).continuous_wilsonPlaq 1)) M₀).half U =
        1 * dressedBoltzmann4D (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq 1 0
          (fun U' ↦ ∑ γ, W_h γ U') U + E_lf_h U)
    (hdens_f : ∀ V : Link4D (boxFull4D M₀) → SUNGroup 3,
      ((GradedBridgeReduction4D.blockAlong (SUNGroup 3)
          (sunFaithfulGaugeCarrier 3 (by decide)).continuous_wilsonPlaq []
          (GradedBridgeReduction4D.wilsonTheory (SUNGroup 3)
            (sunFaithfulGaugeCarrier 3 (by decide)).continuous_wilsonPlaq 1)) M₀).full V =
        1 ^ 2 * dressedBoltzmann4D (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq 1 0
          (fun V' ↦ ∑ γ, W_f γ V') V + E_lf_f V)
    (hElf_h_bad : ∫ U, |E_lf_h U| ∂(linkHaar4D (SUNGroup 3) (boxHalf4D M₀)) ≤
      (1 / 1280 : ℝ) *
        (1 * dressedPartition4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
          1 0 (boxHalf4D M₀)
          (fun U' ↦ localPatchAction4D
            (shortPolymerToPatch4D (Nc := boxHalf4D M₀) sharpReblockPatchRadius
              (fun _ ↦ rfl) W_h) U' +
            ∑ Γ_c : Finset (Site4D (boxHalf4D M₀)),
              reblockPolymerActivity (Nc := boxHalf4D M₀) (fun _ ↦ rfl)
                (sharpReblockPatchRadius + 1) (fun γ ↦ W_h γ U') Γ_c)))
    (hElf_f_l1 : ∫ V, |E_lf_f V| ∂(linkHaar4D (SUNGroup 3) (boxFull4D M₀)) ≤
      (1 / 2560 : ℝ) *
        (1 ^ 2 * dressedPartition4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
          1 0 (boxFull4D M₀)
          (fun V' ↦ localPatchAction4D
            (shortPolymerToPatch4D (Nc := boxHalf4D M₀) sharpReblockPatchRadius
              (fun _ ↦ rfl) W_h) V' +
            ∑ Γ_c : Finset (Site4D (boxFull4D M₀)),
              reblockPolymerActivity (Nc := boxFull4D M₀) (fun _ ↦ rfl)
                (sharpReblockPatchRadius + 1) (fun γ ↦ W_f γ V') Γ_c))) :
    ∃ T : GeneralRangeCoupledExitTheory (SUNGroup 3) 3 (sunFaithfulGaugeCarrier 3 (by decide))
      sharpReblockPatchRadius (16 * 1) M₀,
      T.β_eff = 1 ∧
      T.c_rect = 0 ∧
      T.β_bare = 1 ∧
      T.sharpnesses = [] ∧
      T.Φ_loc =
        shortPolymerToPatch4D (Nc := boxHalf4D M₀) sharpReblockPatchRadius (fun _ ↦ rfl) W_h ∧
      InGeneralRangeCoupledExitTube (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide))
        sharpReblockPatchRadius (16 * 1) 1 2 0 T := by
  let F₃ := sunFaithfulGaugeCarrier 3 (by decide)
  have h1 : (0 : ℝ) ≤ 1 := by norm_num
  have h2 : (1 : ℝ) ≤ 1 := le_rfl
  have h3 : (1 : ℝ) ≤ 2 := by norm_num
  have h4 : |(0 : ℝ)| ≤ 0 := by norm_num
  have h5 : (0 : ℝ) < 1 := by norm_num
  exact nonWrappingPolymer_to_generalRangeExitTube
    (SUNGroup 3) F₃ sharpReblockPatchRadius M₀ hr₀ hM₀
    1 1 2 0 1 0 1 1 h1 h2 h3 h4 h1 h5 [] (fun _ h ↦ False.elim (List.not_mem_nil h))
    W_h K_h W_f E_lf_h E_lf_f
    hW_h_cont hW_f_cont hE_h_cont hE_f_cont hW_h_emp hW_f_emp hΦ_gi hpatch_match
    hloc_h hshift_h hloc_f hshift_f hWK_h hK_shift hK_site hRw_h_bd hRw_f_bd
    hdens_h hdens_f hElf_h_bad hElf_f_l1

end Aperanton.FaithfulQuarticHessianAndMandatoryCover4DForged1
