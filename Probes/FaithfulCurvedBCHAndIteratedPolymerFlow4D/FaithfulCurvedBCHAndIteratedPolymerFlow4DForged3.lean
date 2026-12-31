/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D

/-!
# Negative Forgery 3 for `Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D`

Refuses weakened small-field saddle + fluctuation ceiling `≤ 1` where `≤ 1 / 80` is required.
-/

set_option autoImplicit false

namespace Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4DForged3

open Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.AllCompactSimpleLieGroups Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledHessianWeld4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D

local instance instNeZeroBoxFullFCBMForged3 (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

theorem forged3_weakened_saddle_fluct_bound
    {L_c : ℕ} [NeZero L_c] (h3 : 2 ≤ 3)
    {r_c r_fluct : ℝ} (hrc : 0 ≤ r_c) (hrf : 0 ≤ r_fluct)
    {B : Link4D (boxFull4D L_c) → (sunFaithfulGaugeCarrier 3 h3).lieAlg}
    (hB : ∀ ℓ, frobNorm (B ℓ).1 ≤ r_c)
    {φ : Site4D (boxFull4D L_c) × CellNonTreeIdx → (sunFaithfulGaugeCarrier 3 h3).lieAlg}
    (hφ : ∀ i, frobNorm (φ i).1 ≤ r_fluct)
    (hM_bad : sharpSchurSaddleSupConst aBlockUV * r_c + r_fluct ≤ 1) :
    let F := sunFaithfulGaugeCarrier 3 h3
    let Nc := boxFull4D L_c
    let Nf := boxFull4D (2 * L_c)
    let X_sad := treeZeroLieEmbed F (boxFull4D_double_eq L_c) (lieSchurSaddle F Nc aBlockUV B)
    let Y := treeZeroLieEmbed F (boxFull4D_double_eq L_c) φ
    let Z := treeZeroLieEmbed F (boxFull4D_double_eq L_c) (lieSchurSaddle F Nc aBlockUV B + φ)
    let U : Link4D Nf → SUNGroup 3 := fun e ↦
      expElemFaithful F (X_sad e).1 (X_sad e).2 * expElemFaithful F (Y e).1 (Y e).2
    let v : Link4D Nc → SUNGroup 3 := fun ℓ ↦ expElemFaithful F (B ℓ).1 (B ℓ).2
    let v_avg : Link4D Nc → SUNGroup 3 := fun ℓ ↦
      expElemFaithful F (linStapledAvg (fun e ↦ (Z e).1) ℓ)
        (linStapledAvg_mem_lieAlg_fcbm F Z ℓ)
    |((∑ p : Plaquette4D Nf, ((3 : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) +
        ∑ ℓ : Link4D Nc, Real.log (stapledLinkKer (SUNGroup 3) F.wilsonPlaq aBlockUV U ℓ
          (v_avg ℓ) / stapledLinkKer (SUNGroup 3) F.wilsonPlaq aBlockUV U ℓ (v ℓ))) -
      ((1 / 2 : ℝ) * matrixQuadForm (schurCoarseMat Nc aBlockUV) B +
        (1 / 2 : ℝ) * matrixQuadForm (nonTreeHessMat Nc aBlockUV) φ)| ≤
      (15360 + 120000 * aBlockUV) * (Fintype.card (Site4D Nc) : ℝ) *
        (sharpSchurSaddleSupConst aBlockUV * r_c + r_fluct) ^ 3 := by
  have ha : (0 : ℝ) < aBlockUV := by change (0 : ℝ) < 8; norm_num
  exact multiplicative_saddle_action_cubic_sandwich (G := SUNGroup 3)
    (sunFaithfulGaugeCarrier 3 h3) (Nc := boxFull4D L_c) (Nf := boxFull4D (2 * L_c))
    (boxFull4D_double_eq L_c) ha hrc hrf hB hφ hM_bad

end Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4DForged3
