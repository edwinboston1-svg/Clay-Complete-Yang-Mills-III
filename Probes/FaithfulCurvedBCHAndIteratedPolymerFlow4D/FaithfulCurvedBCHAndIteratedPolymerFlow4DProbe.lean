/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D

/-!
# Positive Probe for `Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D`

Exercises `K1`–`K4` (`FCBM1`–`FCBM4`) under `LINTSET=1` with zero `decide +kernel` and zero
linter-disabling `set_option`.
-/

set_option autoImplicit false

namespace Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4DProbe

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.AllCompactSimpleLieGroups Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledHessianWeld4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D

local instance instNeZeroBoxFullFCBMProbe (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

local instance instNeZeroDyadicGridFCBMProbe (N₀ : Fin 4 → ℕ) [∀ μ, NeZero (N₀ μ)] :
    ∀ (k : ℕ) (μ : Fin 4), NeZero (dyadicGrid N₀ k μ)
  | 0, μ => by change NeZero (N₀ μ); infer_instance
  | k + 1, μ =>
    let _ : NeZero (dyadicGrid N₀ k μ) := instNeZeroDyadicGridFCBMProbe N₀ k μ
    ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (dyadicGrid N₀ k μ))⟩

local instance instNeZeroDyadicSeqFCBMProbe (N₀ : Fin 4 → ℕ) [∀ μ, NeZero (N₀ μ)] :
    ∀ (k : ℕ) (μ : Fin 4), NeZero (dyadicTorusSeq N₀ k μ) :=
  instNeZeroDyadicGridFCBMProbe N₀

/-- `K1`: `faithfulRange` Haar/`SimplyConnectedSpace`/`swapDefect4D` transfer on `SUNGroup 3` and
    Schur's lemma non-injectivity under a central Klein four-group (`FCBM1`). -/
theorem k1_faithfulRange_su3_and_kleinFour_foil
    (β : ℝ) (M : ℕ)
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    {z₁ z₂ : G} (hz₁ : z₁ ∈ Subgroup.center G) (hz₂ : z₂ ∈ Subgroup.center G)
    (hsq₁ : z₁ ^ 2 = 1) (hsq₂ : z₂ ^ 2 = 1)
    (hne₁ : z₁ ≠ 1) (hne₂ : z₂ ≠ 1) (h12 : z₁ ≠ z₂) :
    let F_su3 := sunFaithfulGaugeCarrier 3 (by decide)
    SimplyConnectedSpace (faithfulRange F_su3) ∧
    swapDefect4D (SUNGroup 3) F_su3.wilsonPlaq β M =
      swapDefect4D (faithfulRange F_su3) (faithfulMatrixPlaq F_su3) β M ∧
    ¬ Function.Injective C.rep.ρ := by
  intro F_su3
  have ht := faithfulRange_haar_and_swapDefect_eq F_su3
  exact ⟨ht.2.2.1 (instSimplyConnectedSpaceSUNGroup 3),
    ht.2.2.2.1 β M,
    not_injective_subspaceIrred_of_central_kleinFour C hz₁ hz₂ hsq₁ hsq₂ hne₁ hne₂ h12⟩

/-- `K2`: `FaithfulGaugeCarrier` plaquette BCH, `stapledLinkKer` wire weld, and global exterior
    `expBall` Peierls deficit floor (`FCBM2`). -/
theorem k2_faithful_bch_wire_and_peierls
    {L_c : ℕ} [NeZero L_c]
    (h3 : 2 ≤ 3)
    {X : Link4D (boxFull4D (2 * L_c)) → Matrix (Fin 3) (Fin 3) ℂ}
    (hX : ∀ e, X e ∈ (sunFaithfulGaugeCarrier 3 h3).lieAlg)
    {Y₁ Y₂ : Matrix (Fin 3) (Fin 3) ℂ}
    (hY₁ : Y₁ ∈ (sunFaithfulGaugeCarrier 3 h3).lieAlg)
    (hY₂ : Y₂ ∈ (sunFaithfulGaugeCarrier 3 h3).lieAlg)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hM₀_le : M₀ ≤ 1 / 8)
    (hXb : ∀ e, frobNorm (X e) ≤ M₀)
    (hY₁b : frobNorm Y₁ ≤ M₀) (hY₂b : frobNorm Y₂ ≤ M₀)
    (x : Site4D (boxFull4D (2 * L_c))) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (hlin : frobNorm (linCurv4D X x pq.1.1 pq.1.2) ≤ M₀)
    (ℓ : Link4D (boxFull4D L_c)) :
    let F := sunFaithfulGaugeCarrier 3 h3
    |((3 : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (expLinkFaithful F 1 X hX) (x, pq))) -
        (1 / 2 : ℝ) * frobNorm (latCurv4D 1 X x pq.1.1 pq.1.2) ^ 2| ≤
      100 * (M₀ + M₀ + 1) ^ 6 ∧
    |Real.log (stapledLinkKer (SUNGroup 3) F.wilsonPlaq aBlockUV (expLinkFaithful F 1 X hX) ℓ
          (expElemFaithful F Y₁ hY₁) /
        stapledLinkKer (SUNGroup 3) F.wilsonPlaq aBlockUV (expLinkFaithful F 1 X hX) ℓ
          (expElemFaithful F Y₂ hY₂)) -
      (aBlockUV / 2) * (frobNorm (Y₂ - linStapledAvg X ℓ) ^ 2 -
        frobNorm (Y₁ - linStapledAvg X ℓ) ^ 2)| ≤ 6000 * |aBlockUV| * M₀ ^ 3 ∧
    (∃ δ_p : ℝ, 0 < δ_p ∧ ∀ g : SUNGroup 3,
      faithfulOnto F g ∉ expBall (faithfulRange F) (isClosed_faithfulRange F)
        (haarChartRadius (faithfulRange F) (isClosed_faithfulRange F)) →
      δ_p ≤ 3 - F.wilsonPlaq g) := by
  intro F
  have hbch := faithfulPlaq_bch_curv_bound F 1 hX hM₀ hM₀ hXb x pq
    (by simpa using hlin) (by simpa using hM₀_le.trans (by norm_num))
  have hwire := faithful_stapledLinkKer_bch_quadratic_wire_weld F aBlockUV hX hY₁ hY₂
    hM₀ hM₀_le hXb hY₁b hY₂b ℓ
  have hp := (faithful_peierls_deficit_floor_outside_expBall F
    (haarChartRadius_pos (faithfulRange F) (isClosed_faithfulRange F)) le_rfl).1
  exact ⟨by simpa using hbch, hwire, by simpa using hp⟩

/-- `K3`: Basis-free `lieSchurSaddle` Frobenius bound, square completion, and multiplicative
    `exp(X_sad) * exp(Y)` action sandwich at `aBlockUV` (`FCBM3`). -/
theorem k3_lieSchurSaddle_and_multiplicative_sandwich
    {L_c : ℕ} [NeZero L_c] (h3 : 2 ≤ 3)
    {r_c r_fluct : ℝ} (hrc : 0 ≤ r_c) (hrf : 0 ≤ r_fluct)
    {B : Link4D (boxFull4D L_c) → (sunFaithfulGaugeCarrier 3 h3).lieAlg}
    (hB : ∀ ℓ, frobNorm (B ℓ).1 ≤ r_c)
    {φ : Site4D (boxFull4D L_c) × CellNonTreeIdx → (sunFaithfulGaugeCarrier 3 h3).lieAlg}
    (hφ : ∀ i, frobNorm (φ i).1 ≤ r_fluct)
    (hM_tot : sharpSchurSaddleSupConst aBlockUV * r_c + r_fluct ≤ 1 / 80) :
    let F := sunFaithfulGaugeCarrier 3 h3
    let Nc := boxFull4D L_c
    let Nf := boxFull4D (2 * L_c)
    (∀ i, frobNorm (lieSchurSaddle F Nc aBlockUV B i).1 ≤
      sharpSchurSaddleSupConst aBlockUV * r_c) ∧
    (let X_sad := treeZeroLieEmbed F (boxFull4D_double_eq L_c) (lieSchurSaddle F Nc aBlockUV B)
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
         (sharpSchurSaddleSupConst aBlockUV * r_c + r_fluct) ^ 3) := by
  have ha : (0 : ℝ) < aBlockUV := by change (0 : ℝ) < 8; norm_num
  have hsad := (lieSchurSaddle_frobNorm_and_square_completion
    (sunFaithfulGaugeCarrier 3 h3) (boxFull4D_double_eq L_c) ha hrc hB).1
  have hsand := multiplicative_saddle_action_cubic_sandwich
    (sunFaithfulGaugeCarrier 3 h3) (boxFull4D_double_eq L_c) ha hrc hrf hB hφ hM_tot
  exact ⟨hsad, by simpa using hsand⟩

/-- `K4`: `m`-step downward `sharpReblockPatchRadius = 417` Banach contraction and geometric
    `linkHaar4D` `L¹` remainder propagation across arbitrary `m : ℕ` (`FCBM4`). -/
theorem k4_iterated_banach_and_l1_flow
    {L_c : ℕ} [NeZero L_c]
    (m : ℕ) {δ_max C_lf γ_lf β_floor : ℝ}
    (hδ : 0 ≤ δ_max) (hClf : 0 ≤ C_lf) (hγ : 0 < γ_lf)
    (K_step ΔK : ∀ s : ℕ, Finset (Site4D (dyadicTorusSeq (boxFull4D L_c) s)) → ℝ)
    (hK_top : K_step m = 0)
    (hstep_pt : ∀ s : ℕ, s < m → ∀ Γ,
      |K_step s Γ - reblockPolymerActivity (fun _ ↦ rfl) sharpReblockPatchRadius
        (K_step (s + 1)) Γ| ≤ ΔK s Γ)
    (hΔ_bd : ∀ s : ℕ, s < m →
      polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2)
        (torusSpan4D (dyadicTorusSeq (boxFull4D L_c) s)) (ΔK s) ≤ δ_max)
    (R_step E_step : ∀ s : ℕ, (Link4D (dyadicTorusSeq (boxFull4D L_c) s) → SUNGroup 3) → ℝ)
    (hR_top : ∫ U, |R_step m U| ∂(linkHaar4D (SUNGroup 3)
      (dyadicTorusSeq (boxFull4D L_c) m)) = 0)
    (hR_step : ∀ s : ℕ, s < m →
      ∫ V, |R_step s V| ∂(linkHaar4D (SUNGroup 3) (dyadicTorusSeq (boxFull4D L_c) s)) ≤
        ∫ U, |R_step (s + 1) U| ∂(linkHaar4D (SUNGroup 3)
          (dyadicTorusSeq (boxFull4D L_c) (s + 1))) +
          ∫ V, |E_step s V| ∂(linkHaar4D (SUNGroup 3) (dyadicTorusSeq (boxFull4D L_c) s)))
    (hE_l1 : ∀ s : ℕ, s < m →
      ∫ V, |E_step s V| ∂(linkHaar4D (SUNGroup 3) (dyadicTorusSeq (boxFull4D L_c) s)) ≤
        C_lf * Real.exp (-γ_lf * ((s : ℝ) + β_floor))) :
    polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2)
        (torusSpan4D (boxFull4D L_c)) (K_step 0) ≤ 2 * δ_max ∧
      ∫ V, |R_step 0 V| ∂(linkHaar4D (SUNGroup 3) (boxFull4D L_c)) ≤
        C_lf * Real.exp (-γ_lf * β_floor) / (1 - Real.exp (-γ_lf)) :=
  faithful_multiscale_polymer_and_l1_flow_bound (SUNGroup 3) m hδ hClf hγ K_step ΔK hK_top
    hstep_pt hΔ_bd R_step E_step hR_top hR_step hE_l1

end Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4DProbe
