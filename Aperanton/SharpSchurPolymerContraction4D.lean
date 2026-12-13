/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BlockedWeightSchurExtraction4D
import Aperanton.SharpNonTreeCombesThomas4D
import Aperanton.CubicColdBoxEquivalence4D
import Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
import Aperanton.AllTwentySimpleFamiliesComplete4D

/-!
# Sharp Schur Polymer Contraction and Simply-Connected Cubic/Schur Weld (`SSPC1`–`SSPC4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 33.

## What this file proves

1. **`SSPC1` (`stapledAvgMat_eq_cellStapledMat`, `schurCoarseMat_eq_sharpSchurCoarseMat`,
   `sharpSchurSaddleSupConst`, `schurSaddle_sharp_sup_le`,
   `sharpSchurSaddleSupConst_aBlockUV_lt`):**
   Proves exact matrix identities `stapledAvgMat Nc = cellStapledMat Nc` (`rfl`) and
   `schurCoarseMat Nc a = sharpSchurCoarseMat Nc a` (`rfl`), defines `sharpSchurSaddleSupConst a`
   using `(sharpNonTreeCoercivityConst a, sharpNonTreeCTRate a)`, proves the `Nc`-uniform `ℓ^∞`
   saddle bound `|schurSaddle Nc a B i| ≤ sharpSchurSaddleSupConst a * r_c`, and proves at
   `aBlockUV = 8` that `sharpSchurSaddleSupConst aBlockUV < 10 ^ 21` and
   `10 ^ 40 * sharpSchurSaddleSupConst aBlockUV < schurSaddleSupConst aBlockUV` (`> 10⁴⁰ ×`
   reduction).
2. **`SSPC2` (`sharpReblockPatchRadius`, `sharpNonTree_reblock_banach_half_contract`):**
   Defines `sharpReblockPatchRadius : ℕ := 417` (`r₀ = 416`, `416 / 600 = 52 / 75 > Real.log 2`)
   and proves on every doubled 4D torus `Nf = 2 * Nc` both
   `Real.log 2 ≤ (416 : ℝ) * (sharpNonTreeCTRate aBlockUV / 2)` and one-step `≤ 1 / 2`
   contraction of `polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2)` under
   `reblockPolymerActivity hNf sharpReblockPatchRadius`, contrasted two-sidedly against
   `(416 : ℝ) * (nonTreeCTRate aBlockUV / 2) < (10 : ℝ) ^ (-9 : ℤ) < Real.log 2`.
3. **`SSPC3` (`sharpGaussianSchurBanachConst`,
   `gaussianSchur_sharp_pinned_banach_and_wrap_bounds`):**
   Upgrades `BlockedWeightSchurExtraction4D.gaussianSchur_pinned_banach_and_wrap_bounds` from
   `nonTreeCTRate a / 2` to `sharpNonTreeCTRate a / 2` (`≥ 1 / 600` at `aBlockUV`), proving
   `Nc`-uniform Banach and `L_wrap` wrapping bounds on `gaussianSchurGroupWeight Nc a β`
   with `10 ^ 40 * sharpGaussianSchurBanachConst aBlockUV < gaussianSchurBanachConst aBlockUV`.
4. **`SSPC4` (`simplyConnected_faithful_cubic_and_schurBall_weld`,
   `sun_simplyConnected_cubic_and_schurBall_vs_so3`):**
   Welds `[SimplyConnectedSpace G]` + `F : FaithfulGaugeCarrier G d`
   (`AllTwentySimpleFamiliesComplete4D`), `CubicColdBoxEquivalence4D`,
   `FaithfulTwoLoopScheduleAndStaggeredSchur4D`, and `BlockedWeightSchurExtraction4D`, instantiated
   unconditionally on `SUNGroup N` (`2 ≤ N`) via `instSimplyConnectedSpaceSUNGroup N` and
   contrasted two-sidedly with `¬ SimplyConnectedSpace (SONGroup 3)`.

## Attribution & Candor (`W = 0` on classical tools)

Gaussian Schur complements, Combes–Thomas resolvent decay, Möbius cluster inversion, reflection
positivity, and covering-space monodromy are classical (`W = 0`).

## What this file does not prove

* All polymer Banach and wrapping bounds proved here (`SSPC1`–`SSPC3`) evaluate the Gaussian Schur
  pushforward `gaussianSchurGroupWeight` and the linear `reblockPolymerActivity` operator; no
  nonlinear curved-group remainder bound on `stepSmallFieldWeight` across arbitrarily many dyadic
  steps is proved here.
* `SSPC4` proves the two-sided `cubicDefect ↔ swapDefect4D` equivalence, the `8 * N` cold-cube
  transfer under a `swapDefect4D ≤ 1 / 80` hypothesis, and two-sided `SchurUVTargetBall`
  bare-Wilson admission vs hot-Wilson exclusion; it proves no cold box above the Dobrushin
  strong-coupling window.
* **`(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

namespace Aperanton.SharpSchurPolymerContraction4D

open Finset Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.AllCompactSimpleLieGroups Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D (faithfulCarrier_exp_swapDefect_ge)
open Aperanton.AllTwentySimpleFamiliesComplete4D

noncomputable section

/-! ## Section 1 (`SSPC1`): Exact Schur Matrix Unification and `> 10⁴⁰ ×` Saddle Improvement -/

/-- Exact matrix identity unifying `BlockedWeightSchurExtraction4D.stapledAvgMat` and
    `SharpNonTreeCombesThomas4D.cellStapledMat`. -/
theorem stapledAvgMat_eq_cellStapledMat (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] :
    stapledAvgMat Nc = cellStapledMat Nc :=
  rfl

/-- Exact matrix identity unifying `BlockedWeightSchurExtraction4D.schurCoarseMat` and
    `SharpNonTreeCombesThomas4D.sharpSchurCoarseMat`. -/
theorem schurCoarseMat_eq_sharpSchurCoarseMat
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (a : ℝ) :
    schurCoarseMat Nc a = sharpSchurCoarseMat Nc a :=
  rfl

/-- Upgraded `Nc`-independent `ℓ^∞` operator amplification bound on `schurSaddle Nc a` using
    `(sharpNonTreeCoercivityConst a, sharpNonTreeCTRate a)`. -/
def sharpSchurSaddleSupConst (a : ℝ) : ℝ :=
  (7840 * a / sharpNonTreeCoercivityConst a) *
    (2 / (1 - Real.exp (-(sharpNonTreeCTRate a / 4)))) ^ 4

private lemma stapledAvgMat_col_sum_le_80_sspc {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (j : Site4D Nc × CellNonTreeIdx) :
    (∑ ℓ : Link4D Nc, |stapledAvgMat Nc ℓ j|) ≤ 80 := by
  let backSite : Fin 4 → Site4D Nc := fun μ ↦ Function.update j.1 μ (j.1 μ - 1)
  let S_col : Finset (Link4D Nc) :=
    (Finset.univ : Finset (Fin 4)).image (fun μ ↦ (j.1, μ)) ∪
      (Finset.univ : Finset (Fin 4)).image (fun μ ↦ (backSite μ, μ))
  have hzero_out : ∀ ℓ : Link4D Nc, ℓ ∉ S_col → |stapledAvgMat Nc ℓ j| = 0 := by
    intro ℓ hnot
    have h1 : j.1 ≠ ℓ.1 := by
      intro heq
      apply hnot
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ℓ.2, Finset.mem_univ _, ?_⟩)
      exact Prod.ext heq rfl
    have h2 : j.1 ≠ shiftSite4D ℓ.1 ℓ.2 := by
      intro heq
      apply hnot
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ℓ.2, Finset.mem_univ _, ?_⟩)
      refine Prod.ext ?_ rfl
      funext ρ
      by_cases hρ : ρ = ℓ.2
      · subst hρ
        dsimp [backSite]
        rw [Function.update_self, heq]
        simp [shiftSite4D]
      · dsimp [backSite]
        rw [Function.update_of_ne hρ, heq]
        simp [shiftSite4D, hρ]
    rw [(stapledAvgMat_row_sum_and_support ℓ).2 j h1 h2, abs_zero]
  have hentry_le : ∀ ℓ : Link4D Nc, |stapledAvgMat Nc ℓ j| ≤ 10 := fun ℓ ↦
    (Finset.single_le_sum (f := fun i ↦ |stapledAvgMat Nc ℓ i|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (stapledAvgMat_row_sum_and_support ℓ).1
  have hcard_le : S_col.card ≤ 8 := by
    have hu := Finset.card_union_le
      ((Finset.univ : Finset (Fin 4)).image (fun μ ↦ (j.1, μ)))
      ((Finset.univ : Finset (Fin 4)).image (fun μ ↦ (backSite μ, μ)))
    have hc1 : ((Finset.univ : Finset (Fin 4)).image (fun μ ↦ (j.1, μ))).card ≤ 4 :=
      Finset.card_image_le.trans (by simp)
    have hc2 : ((Finset.univ : Finset (Fin 4)).image (fun μ ↦ (backSite μ, μ))).card ≤ 4 :=
      Finset.card_image_le.trans (by simp)
    exact hu.trans (Nat.add_le_add hc1 hc2)
  rw [← Finset.sum_subset (Finset.subset_univ S_col) fun ℓ _ hnot ↦ hzero_out ℓ hnot]
  calc (∑ ℓ ∈ S_col, |stapledAvgMat Nc ℓ j|)
      ≤ ∑ _ℓ ∈ S_col, (10 : ℝ) := Finset.sum_le_sum fun ℓ _ ↦ hentry_le ℓ
    _ = (S_col.card : ℝ) * 10 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 8 * 10 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by norm_num)
    _ = 80 := by norm_num

private lemma cellInfDist_eq_torusPairDist_sspc {Nc : Fin 4 → ℕ}
    (i j : Site4D Nc × CellNonTreeIdx) :
    cellInfDist Nc i j = (torusPairDist4D i.1 j.1 : ℝ) := by
  unfold cellInfDist torusPairDist4D cyclicCoordDist torusTimeDist
  rfl

/-- **SSPC1a (`schurSaddle_sharp_sup_le`):**
    `Nc`-uniform `ℓ^∞` saddle bound with `sharpSchurSaddleSupConst a`: `|B ℓ| ≤ r_c` implies
    `|schurSaddle Nc a B i| ≤ sharpSchurSaddleSupConst a * r_c`. -/
theorem schurSaddle_sharp_sup_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a r_c : ℝ}
    (ha : 0 < a) (hrc : 0 ≤ r_c) {B : Link4D Nc → ℝ} (hB : ∀ ℓ : Link4D Nc, |B ℓ| ≤ r_c)
    (i : Site4D Nc × CellNonTreeIdx) :
    |schurSaddle Nc a B i| ≤ sharpSchurSaddleSupConst a * r_c := by
  have hcol : ∀ j : Site4D Nc × CellNonTreeIdx,
      |((stapledAvgMat Nc)ᵀ.mulVec B) j| ≤ 80 * r_c := by
    intro j
    change |∑ ℓ : Link4D Nc, stapledAvgMat Nc ℓ j * B ℓ| ≤ 80 * r_c
    calc |∑ ℓ : Link4D Nc, stapledAvgMat Nc ℓ j * B ℓ|
        ≤ ∑ ℓ : Link4D Nc, |stapledAvgMat Nc ℓ j| * |B ℓ| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
          rw [abs_mul]
      _ ≤ ∑ ℓ : Link4D Nc, |stapledAvgMat Nc ℓ j| * r_c :=
          Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hB ℓ) (abs_nonneg _)
      _ = (∑ ℓ : Link4D Nc, |stapledAvgMat Nc ℓ j|) * r_c := (Finset.sum_mul _ _ _).symm
      _ ≤ 80 * r_c := mul_le_mul_of_nonneg_right (stapledAvgMat_col_sum_le_80_sspc j) hrc
  have hinv : ∀ j : Site4D Nc × CellNonTreeIdx,
      |(nonTreeHessMat Nc a)⁻¹ i j| ≤
        (2 / sharpNonTreeCoercivityConst a) *
          Real.exp (-sharpNonTreeCTRate a * (torusPairDist4D i.1 j.1 : ℝ)) := by
    intro j
    have h1 := ((nonTreeHessMat_inv_sharp_decay (Nc := Nc)).2 ha).2 i j
    rwa [cellInfDist_eq_torusPairDist_sspc] at h1
  have hc_pos : 0 < sharpNonTreeCoercivityConst a :=
    lt_min (by norm_num) (by linarith)
  have hrow_inv : (∑ j : Site4D Nc × CellNonTreeIdx, |(nonTreeHessMat Nc a)⁻¹ i j|) ≤
      (98 / sharpNonTreeCoercivityConst a) *
        (2 / (1 - Real.exp (-(sharpNonTreeCTRate a / 4)))) ^ 4 := by
    calc (∑ j : Site4D Nc × CellNonTreeIdx, |(nonTreeHessMat Nc a)⁻¹ i j|)
        ≤ ∑ j : Site4D Nc × CellNonTreeIdx,
            (2 / sharpNonTreeCoercivityConst a) *
              Real.exp (-sharpNonTreeCTRate a * (torusPairDist4D i.1 j.1 : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hinv j
      _ = (2 / sharpNonTreeCoercivityConst a) *
            ∑ y : Site4D Nc, ∑ _c : CellNonTreeIdx,
              Real.exp (-sharpNonTreeCTRate a * (torusPairDist4D i.1 y : ℝ)) := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
      _ = (98 / sharpNonTreeCoercivityConst a) *
            ∑ y : Site4D Nc, Real.exp (-sharpNonTreeCTRate a * (torusPairDist4D i.1 y : ℝ)) := by
          have hc49 : Fintype.card CellNonTreeIdx = 49 := card_cellNonTreeIdx.1
          simp only [Finset.sum_const, Finset.card_univ, hc49, nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ ≤ (98 / sharpNonTreeCoercivityConst a) *
            (2 / (1 - Real.exp (-(sharpNonTreeCTRate a / 4)))) ^ 4 :=
          mul_le_mul_of_nonneg_left
            (sum_site4D_exp_torusPairDist4D_le i.1 (sharpNonTreeCTRate_pos ha))
            (by positivity)
  unfold schurSaddle
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha]
  have hmv : |((nonTreeHessMat Nc a)⁻¹.mulVec ((stapledAvgMat Nc)ᵀ.mulVec B)) i| ≤
      (∑ j : Site4D Nc × CellNonTreeIdx, |(nonTreeHessMat Nc a)⁻¹ i j|) * (80 * r_c) := by
    change |∑ j, (nonTreeHessMat Nc a)⁻¹ i j * ((stapledAvgMat Nc)ᵀ.mulVec B) j| ≤ _
    calc |∑ j, (nonTreeHessMat Nc a)⁻¹ i j * ((stapledAvgMat Nc)ᵀ.mulVec B) j|
        ≤ ∑ j, |(nonTreeHessMat Nc a)⁻¹ i j| * |((stapledAvgMat Nc)ᵀ.mulVec B) j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul]
      _ ≤ ∑ j, |(nonTreeHessMat Nc a)⁻¹ i j| * (80 * r_c) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcol j) (abs_nonneg _)
      _ = (∑ j, |(nonTreeHessMat Nc a)⁻¹ i j|) * (80 * r_c) := (Finset.sum_mul _ _ _).symm
  calc a * |((nonTreeHessMat Nc a)⁻¹.mulVec ((stapledAvgMat Nc)ᵀ.mulVec B)) i|
      ≤ a * ((∑ j, |(nonTreeHessMat Nc a)⁻¹ i j|) * (80 * r_c)) :=
        mul_le_mul_of_nonneg_left hmv ha.le
    _ ≤ a * (((98 / sharpNonTreeCoercivityConst a) *
          (2 / (1 - Real.exp (-(sharpNonTreeCTRate a / 4)))) ^ 4) * (80 * r_c)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hrow_inv (by positivity)) ha.le
    _ = sharpSchurSaddleSupConst a * r_c := by
        unfold sharpSchurSaddleSupConst; ring

private lemma two_mul_sharpNonTreeCTRate_aBlockUV_le_log2 :
    2 * sharpNonTreeCTRate aBlockUV ≤ Real.log 2 := by
  have ha8 : aBlockUV = 8 := rfl
  have hclo : sharpNonTreeCoercivityConst aBlockUV = 1 / 364 := by
    rw [ha8]; unfold sharpNonTreeCoercivityConst; norm_num
  have hchi : sharpNonTreeUpperConst aBlockUV = 224 := by
    rw [ha8]; unfold sharpNonTreeUpperConst; norm_num
  let u := Real.sqrt 224
  let v := Real.sqrt (1 / 364 : ℝ)
  have hu_ge : (14 : ℝ) ≤ u := Real.le_sqrt_of_sq_le (by norm_num)
  have hv_le : v ≤ 1 / 19 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hsub_pos : 0 < u - v := by linarith
  have hadd_pos : 0 < u + v := by linarith [Real.sqrt_nonneg (1 / 364 : ℝ)]
  have hq_le : (u + v) / (u - v) ≤ 2 :=
    (div_le_iff₀ hsub_pos).mpr (by linarith)
  unfold sharpNonTreeCTRate demkoMossSmithRate
  rw [hclo, hchi]
  have hlog : Real.log ((u + v) / (u - v)) ≤ Real.log 2 :=
    Real.log_le_log (div_pos hadd_pos hsub_pos) hq_le
  linarith

private lemma two_div_one_sub_exp_neg_le_sspc {t m : ℝ}
    (hm : 0 < m) (ht : 1 / m ≤ t) :
    0 < 1 - Real.exp (-t) ∧
      2 / (1 - Real.exp (-t)) ≤ 2 * (m + 1) := by
  have ht_pos : 0 < t := lt_of_lt_of_le (one_div_pos.mpr hm) ht
  have hexp_ge : 1 + 1 / m ≤ Real.exp t := by
    have h1 := Real.add_one_le_exp (1 / m)
    have h2 := Real.exp_le_exp.mpr ht
    linarith
  have hm1_pos : 0 < 1 + 1 / m := by positivity
  have hexp_neg_le : Real.exp (-t) ≤ m / (m + 1) := by
    rw [Real.exp_neg]
    have hinv : (Real.exp t)⁻¹ ≤ (1 + 1 / m)⁻¹ :=
      inv_anti₀ hm1_pos hexp_ge
    have heq : (1 + 1 / m)⁻¹ = m / (m + 1) := by
      have hm1 : 0 < m + 1 := by linarith
      field_simp [hm.ne', hm1.ne']
    rwa [heq] at hinv
  have hm1_gt : 0 < m + 1 := by linarith
  have hsub_ge : 1 / (m + 1) ≤ 1 - Real.exp (-t) := by
    have h1 : 1 - m / (m + 1) = 1 / (m + 1) := by field_simp [hm1_gt.ne']; ring
    linarith
  have hsub_pos : 0 < 1 - Real.exp (-t) := lt_of_lt_of_le (one_div_pos.mpr hm1_gt) hsub_ge
  refine ⟨hsub_pos, ?_⟩
  rw [div_le_iff₀ hsub_pos]
  have hmul := mul_le_mul_of_nonneg_left hsub_ge (by linarith : 0 ≤ 2 * (m + 1))
  have hsimp : 2 * (m + 1) * (1 / (m + 1)) = 2 := by field_simp [hm1_gt.ne']
  linarith

private lemma nonTreeCTRate_aBlockUV_le_sspc :
    0 < nonTreeCTRate aBlockUV ∧
      nonTreeCTRate aBlockUV ≤ 1 / (2 * 10 ^ 12) := by
  have ha_pos : (0 : ℝ) < aBlockUV := by unfold aBlockUV; norm_num
  refine ⟨nonTreeCTRate_pos ha_pos, ?_⟩
  have ha8 : aBlockUV = 8 := rfl
  rw [ha8]
  unfold nonTreeCTRate nonTreeCoercivityConst nonTreeOffDiagCap nonTreeUpperConst
  have hmin : min (1 / 46208 : ℝ) (8 / 32) = 1 / 46208 := by norm_num
  have hup : (3072 : ℝ) + 400 * 8 = 6272 := by norm_num
  rw [hmin, hup]
  set x : ℝ := (1 / 46208 : ℝ) / (2 * (3969 * 6272))
  have hx_pos : 0 < 1 + x := by dsimp [x]; norm_num
  have hlog : Real.log (1 + x) ≤ x := by
    have h := Real.add_one_le_exp x
    have hl := Real.log_le_log hx_pos (by linarith : 1 + x ≤ Real.exp x)
    rwa [Real.log_exp] at hl
  have hx_le : x ≤ 1 / (2 * 10 ^ 12) := by dsimp [x]; norm_num
  exact hlog.trans hx_le

private lemma two_div_one_sub_exp_neg_ge_sspc {t : ℝ} (ht_pos : 0 < t) :
    2 / t ≤ 2 / (1 - Real.exp (-t)) := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have h := Real.add_one_le_exp (-t); linarith
  have hle : 1 - Real.exp (-t) ≤ t := by linarith
  have hpos : 0 < 1 - Real.exp (-t) := by
    have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  exact div_le_div_of_nonneg_left (by norm_num) hpos hle

/-- **SSPC1b (`sharpSchurSaddleSupConst_aBlockUV_lt`):**
    At `a = aBlockUV = 8`, `sharpSchurSaddleSupConst aBlockUV < 10 ^ 21` and
    `10 ^ 40 * sharpSchurSaddleSupConst aBlockUV < schurSaddleSupConst aBlockUV`
    (`> 10⁴⁰ ×` reduction of the `ℓ^∞` saddle amplification ceiling). -/
theorem sharpSchurSaddleSupConst_aBlockUV_lt :
    sharpSchurSaddleSupConst aBlockUV < 10 ^ 21 ∧
      10 ^ 40 * sharpSchurSaddleSupConst aBlockUV < schurSaddleSupConst aBlockUV := by
  have ha8 : aBlockUV = 8 := rfl
  have hclo_s : sharpNonTreeCoercivityConst aBlockUV = 1 / 364 := by
    rw [ha8]; unfold sharpNonTreeCoercivityConst; norm_num
  have hclo_l : nonTreeCoercivityConst aBlockUV = 1 / 46208 := by
    rw [ha8]; unfold nonTreeCoercivityConst; norm_num
  have hr_ge : 1 / (1200 : ℝ) ≤ sharpNonTreeCTRate aBlockUV / 4 := by
    have h := sharpNonTreeCTRate_aBlockUV_ge.1; linarith
  obtain ⟨hden_pos, hden_le⟩ :=
    two_div_one_sub_exp_neg_le_sspc (by norm_num : (0 : ℝ) < 1200) hr_ge
  have hb_nn : 0 ≤ 2 / (1 - Real.exp (-(sharpNonTreeCTRate aBlockUV / 4))) :=
    div_nonneg (by norm_num) hden_pos.le
  have hp4_le : (2 / (1 - Real.exp (-(sharpNonTreeCTRate aBlockUV / 4)))) ^ 4 ≤
      (2 * (1200 + 1 : ℝ)) ^ 4 := pow_le_pow_left₀ hb_nn hden_le 4
  have hsharp_lt : sharpSchurSaddleSupConst aBlockUV < 10 ^ 21 := by
    dsimp only [sharpSchurSaddleSupConst]
    rw [hclo_s]
    have ha_eq : 7840 * aBlockUV / (1 / 364 : ℝ) = 7840 * 8 * 364 := by
      rw [ha8]; norm_num
    rw [ha_eq]
    nlinarith [hp4_le]
  obtain ⟨hl_pos, hl_le⟩ := nonTreeCTRate_aBlockUV_le_sspc
  have hl4_pos : 0 < nonTreeCTRate aBlockUV / 4 := by linarith
  have hden_ge1 := two_div_one_sub_exp_neg_ge_sspc hl4_pos
  have hden_ge2 : (16 * 10 ^ 12 : ℝ) ≤ 2 / (nonTreeCTRate aBlockUV / 4) := by
    rw [le_div_iff₀ hl4_pos]; linarith
  have hbase_ge : (16 * 10 ^ 12 : ℝ) ≤ 2 / (1 - Real.exp (-(nonTreeCTRate aBlockUV / 4))) :=
    hden_ge2.trans hden_ge1
  have hp4_ge : (16 * 10 ^ 12 : ℝ) ^ 4 ≤
      (2 / (1 - Real.exp (-(nonTreeCTRate aBlockUV / 4)))) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hbase_ge 4
  have hleg_ge : (10 ^ 62 : ℝ) ≤ schurSaddleSupConst aBlockUV := by
    dsimp only [schurSaddleSupConst]
    rw [hclo_l]
    have ha_eq : 7840 * aBlockUV / (1 / 46208 : ℝ) = 7840 * 8 * 46208 := by
      rw [ha8]; norm_num
    rw [ha_eq]
    nlinarith [hp4_ge]
  exact ⟨hsharp_lt, by nlinarith [hsharp_lt, hleg_ge]⟩

/-! ## Section 2 (`SSPC2`): `r₀ = 416` (`417`) One-Step `≤ 1 / 2` Polymer Banach Contraction -/

/-- Explicit finite coarse patch radius `417` (`r₀ = 416`, vs `~3.2e12` under `nonTreeCTRate`)
    where `reblockPolymerActivity` contracts `polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2)`
    by at least `1 / 2` in a single dyadic step. -/
def sharpReblockPatchRadius : ℕ := 417

/-- **SSPC2 (`sharpNonTree_reblock_banach_half_contract`):**
    On every doubled four-dimensional torus `Nf = 2 * Nc`, `sharpReblockPatchRadius = 417`
    (`r₀ = 416`) satisfies `Real.log 2 ≤ (416 : ℝ) * (sharpNonTreeCTRate aBlockUV / 2)` and
    contracts `polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2)` by `≤ 1 / 2` in one step,
    whereas legacy `nonTreeCTRate aBlockUV` satisfies
    `(416 : ℝ) * (nonTreeCTRate aBlockUV / 2) < (10 : ℝ) ^ (-9 : ℤ) < Real.log 2`. -/
theorem sharpNonTree_reblock_banach_half_contract
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (K_old : Finset (Site4D Nf) → ℝ) :
    Real.log 2 ≤ (416 : ℝ) * (sharpNonTreeCTRate aBlockUV / 2) ∧
    polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2) (torusSpan4D Nc)
        (reblockPolymerActivity hNf sharpReblockPatchRadius K_old) ≤
      (1 / 2 : ℝ) *
        polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2) (torusSpan4D Nf) K_old ∧
    (416 : ℝ) * (nonTreeCTRate aBlockUV / 2) < (10 : ℝ) ^ (-9 : ℤ) ∧
    (416 : ℝ) * (nonTreeCTRate aBlockUV / 2) < Real.log 2 := by
  have hlog_lt := Real.log_two_lt_d9
  have hlog_gt := Real.log_two_gt_d9
  have hrate_ge := sharpNonTreeCTRate_aBlockUV_ge.1
  have hthresh : Real.log 2 ≤ (416 : ℝ) * (sharpNonTreeCTRate aBlockUV / 2) := by
    linarith
  have hκ_nn : 0 ≤ sharpNonTreeCTRate aBlockUV / 2 := by linarith
  have hcon := (reblockPolymerActivity_banach_contract_general
    hNf hκ_nn 416 K_old).2 (by simpa using hthresh)
  have hrad : (416 : ℕ) + 1 = sharpReblockPatchRadius := rfl
  rw [hrad] at hcon
  have hl_le := nonTreeCTRate_aBlockUV_le_sspc.2
  have hl_tiny : (416 : ℝ) * (nonTreeCTRate aBlockUV / 2) < (10 : ℝ) ^ (-9 : ℤ) := by
    norm_num at hl_le ⊢
    linarith
  exact ⟨hthresh, hcon, hl_tiny, by norm_num at hl_tiny; linarith⟩

/-! ## Section 3 (`SSPC3`): Sharp Gaussian Schur Möbius Banach and Wrapping Bounds -/

/-- Upgraded `Nc`-independent Banach-norm constant for `pinnedMobiusActivity` of
    `gaussianSchurGroupWeight` at rate `sharpNonTreeCTRate a / 2`. -/
def sharpGaussianSchurBanachConst (a : ℝ) : ℝ :=
  (1600 * a ^ 2 * Real.exp (2 * sharpNonTreeCTRate a) / sharpNonTreeCoercivityConst a) *
    (2 / (1 - Real.exp (-(sharpNonTreeCTRate a / 8)))) ^ 4

private lemma mobius_pair_eval_sspc {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (V : Link4D Nc → Multiplicative ℝ) {x y : Site4D Nc} (hxy : x ≠ y) :
    let W_g := gaussianSchurGroupWeight Nc a β
    let B : Link4D Nc → ℝ := fun ℓ ↦ (V ℓ).toAdd
    let M := schurCoarseMat Nc a
    mobiusClusterActivity W_g ({x, y} : Finset (Site4D Nc)) V =
      -β * (∑ μ : Fin 4, ∑ ν : Fin 4, B (x, μ) * M (x, μ) (y, ν) * B (y, ν)) := by
  intro W_g B M
  have hZ_pos : 0 < multidimGaussZ (β • nonTreeHessMat Nc a) :=
    (schurCoarseMat_gaussian_integral_pushforward (Nc := Nc) ha hβ B).1
  have hM_symm : ∀ ℓ₁ ℓ₂ : Link4D Nc, M ℓ₂ ℓ₁ = M ℓ₁ ℓ₂ := by
    intro ℓ₁ ℓ₂
    have h := (jointIntraBlockQuad_complete_square_and_min (Nc := Nc) ha).1.apply ℓ₁ ℓ₂
    rwa [star_trivial] at h
  let pairBlk (u v : Site4D Nc) : ℝ :=
    ∑ μ : Fin 4, ∑ ν : Fin 4, B (u, μ) * M (u, μ) (v, ν) * B (v, ν)
  have hpair_symm : pairBlk y x = pairBlk x y := by
    unfold pairBlk
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [hM_symm (x, μ) (y, ν)]; ring
  have hlog_pin : ∀ S : Finset (Site4D Nc),
      Real.log (W_g (pinLinksToSites S V) / W_g (fun _ ↦ 1)) =
        -(β / 2) * ∑ u ∈ S, ∑ v ∈ S, pairBlk u v := by
    intro S
    have hW1 : W_g (fun _ ↦ 1) = multidimGaussZ (β • nonTreeHessMat Nc a) := by
      unfold W_g gaussianSchurGroupWeight
      have hq0 : quadFormMat M (fun _ ↦ ((1 : Multiplicative ℝ)).toAdd) = 0 := by
        unfold quadFormMat; simp
      rw [hq0, mul_zero, Real.exp_zero, mul_one]
    have hratio : W_g (pinLinksToSites S V) / W_g (fun _ ↦ 1) =
        Real.exp (-(β / 2) * quadFormMat M (fun ℓ ↦ if ℓ.1 ∈ S then B ℓ else 0)) := by
      rw [hW1]; unfold W_g gaussianSchurGroupWeight
      rw [mul_div_cancel_left₀ _ hZ_pos.ne']
      have hfn : (fun ℓ : Link4D Nc ↦ (pinLinksToSites S V ℓ).toAdd) =
          (fun ℓ ↦ if ℓ.1 ∈ S then B ℓ else 0) := by
        funext ℓ; unfold pinLinksToSites; split_ifs <;> simp [B]
      rw [hfn]
    rw [hratio, Real.log_exp]
    congr 1
    unfold quadFormMat
    rw [Fintype.sum_prod_type]
    have h1 : (∑ u : Site4D Nc, ∑ μ : Fin 4, ∑ j : Link4D Nc,
          (if u ∈ S then B (u, μ) else 0) * M (u, μ) j * (if j.1 ∈ S then B j else 0)) =
        ∑ u : Site4D Nc, if u ∈ S then (∑ v : Site4D Nc, if v ∈ S then pairBlk u v else 0)
          else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      by_cases hu : u ∈ S
      · simp only [hu, ↓reduceIte]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hv : v ∈ S <;> simp [hv, pairBlk]
      · simp [hu]
    rw [h1, ← Finset.sum_filter]
    have hfilt_S : Finset.univ.filter (fun u : Site4D Nc ↦ u ∈ S) = S := by ext z; simp
    rw [hfilt_S]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter, hfilt_S]
  have hmob_inv := (mobiusCluster_sum_eq_log_ratio W_g V).1
  have hm0 : mobiusClusterActivity W_g ∅ V = 0 := by
    have h := hmob_inv ∅
    rw [Finset.powerset_empty, Finset.sum_singleton, hlog_pin ∅, Finset.sum_empty, mul_zero] at h
    exact h
  have hmx : mobiusClusterActivity W_g {x} V = -(β / 2) * pairBlk x x := by
    have h := hmob_inv {x}
    have hp : ({x} : Finset (Site4D Nc)).powerset = {∅, {x}} := by
      ext T; simp [Finset.subset_singleton_iff]
    rw [hp, Finset.sum_insert (by simp), Finset.sum_singleton, hm0, zero_add,
      hlog_pin {x}, Finset.sum_singleton, Finset.sum_singleton] at h
    exact h
  have hmy : mobiusClusterActivity W_g {y} V = -(β / 2) * pairBlk y y := by
    have h := hmob_inv {y}
    have hp : ({y} : Finset (Site4D Nc)).powerset = {∅, {y}} := by
      ext T; simp [Finset.subset_singleton_iff]
    rw [hp, Finset.sum_insert (by simp), Finset.sum_singleton, hm0, zero_add,
      hlog_pin {y}, Finset.sum_singleton, Finset.sum_singleton] at h
    exact h
  have hmxy := hmob_inv {x, y}
  have hpxy : ({x, y} : Finset (Site4D Nc)).powerset = {∅, {x}, {y}, {x, y}} := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hsub
      by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
      · right; right; right
        exact Subset.antisymm hsub (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      · right; left
        refine Subset.antisymm (fun z hz ↦ ?_) (Finset.singleton_subset_iff.mpr hx)
        rcases Finset.mem_insert.mp (hsub hz) with hzx | hzy
        · exact hzx ▸ Finset.mem_singleton_self x
        · exact absurd (Finset.mem_singleton.mp hzy ▸ hz) hy
      · right; right; left
        refine Subset.antisymm (fun z hz ↦ ?_) (Finset.singleton_subset_iff.mpr hy)
        rcases Finset.mem_insert.mp (hsub hz) with hzx | hzy
        · exact absurd (hzx ▸ hz) hx
        · exact hzy
      · left
        refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
        rcases Finset.mem_insert.mp (hsub hz) with hzx | hzy
        · exact hx (hzx ▸ hz)
        · exact hy (Finset.mem_singleton.mp hzy ▸ hz)
    · rintro (rfl | rfl | rfl | rfl)
      · exact Finset.empty_subset _
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x {y})
      · exact Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      · exact Subset.rfl
  have hn1 : (∅ : Finset (Site4D Nc)) ∉ ({({x} : Finset (Site4D Nc)), {y}, {x, y}} :
      Finset (Finset (Site4D Nc))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(Finset.singleton_ne_empty x).symm, (Finset.singleton_ne_empty y).symm,
      fun h ↦ Finset.notMem_empty x (h ▸ Finset.mem_insert_self x {y})⟩
  have hn2 : ({x} : Finset (Site4D Nc)) ∉ ({{y}, {x, y}} : Finset (Finset (Site4D Nc))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ hxy (Finset.singleton_injective h), fun h ↦ ?_⟩
    have hc := congrArg Finset.card h
    rw [Finset.card_singleton, Finset.card_pair hxy] at hc
    omega
  have hn3 : ({y} : Finset (Site4D Nc)) ≠ {x, y} := by
    intro h
    have hc := congrArg Finset.card h
    rw [Finset.card_singleton, Finset.card_pair hxy] at hc
    omega
  rw [hpxy, Finset.sum_insert hn1, Finset.sum_insert hn2,
    Finset.sum_insert (Finset.notMem_singleton.mpr hn3), Finset.sum_singleton,
    hm0, hmx, hmy, hlog_pin {x, y},
    Finset.sum_pair hxy, Finset.sum_pair hxy, Finset.sum_pair hxy, hpair_symm] at hmxy
  change mobiusClusterActivity W_g {x, y} V = -β * pairBlk x y
  linarith

/-- **SSPC3 (`gaussianSchur_sharp_pinned_banach_and_wrap_bounds`):**
    Upgrades `BlockedWeightSchurExtraction4D.gaussianSchur_pinned_banach_and_wrap_bounds` from
    `nonTreeCTRate a / 2` to `sharpNonTreeCTRate a / 2` (`≥ 1 / 600` at `aBlockUV`), with
    `10 ^ 40 * sharpGaussianSchurBanachConst aBlockUV < gaussianSchurBanachConst aBlockUV`. -/
theorem gaussianSchur_sharp_pinned_banach_and_wrap_bounds
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a β r_c : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hrc : 0 ≤ r_c)
    {V : Link4D Nc → Multiplicative ℝ}
    (hV : ∀ ℓ : Link4D Nc, |(V ℓ).toAdd| ≤ r_c) :
    let W_g := gaussianSchurGroupWeight Nc a β
    (∀ Γ : Finset (Site4D Nc), 3 ≤ Γ.card → mobiusClusterActivity W_g Γ V = 0) ∧
    (∀ L_wrap : ℕ,
      polymerBanachNorm (sharpNonTreeCTRate a / 2) (torusSpan4D Nc)
          (fun γ ↦ pinnedMobiusActivity W_g L_wrap γ V) ≤
        sharpGaussianSchurBanachConst a * β * r_c ^ 2) ∧
    (∀ {L_wrap : ℕ}, 1 ≤ L_wrap →
      |extractedWrapRemainder W_g L_wrap V| ≤
        2 * sharpGaussianSchurBanachConst a * (Fintype.card (Site4D Nc) : ℝ) * β * r_c ^ 2 *
          Real.exp (-(sharpNonTreeCTRate a / 2) * (L_wrap : ℝ))) ∧
    10 ^ 40 * sharpGaussianSchurBanachConst aBlockUV < gaussianSchurBanachConst aBlockUV := by
  intro W_g
  have hvan3 := (gaussianSchur_pinned_banach_and_wrap_bounds (Nc := Nc) ha hβ hrc hV).1
  set B : Link4D Nc → ℝ := fun ℓ ↦ (V ℓ).toAdd
  set M := schurCoarseMat Nc a
  have hM_symm : ∀ ℓ₁ ℓ₂ : Link4D Nc, M ℓ₂ ℓ₁ = M ℓ₁ ℓ₂ := by
    intro ℓ₁ ℓ₂
    have h := (jointIntraBlockQuad_complete_square_and_min (Nc := Nc) ha).1.apply ℓ₁ ℓ₂
    rwa [star_trivial] at h
  let pairBlk (x y : Site4D Nc) : ℝ :=
    ∑ μ : Fin 4, ∑ ν : Fin 4, B (x, μ) * M (x, μ) (y, ν) * B (y, ν)
  have hpair_symm : ∀ x y : Site4D Nc, pairBlk y x = pairBlk x y := by
    intro x y; unfold pairBlk
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [hM_symm (x, μ) (y, ν)]; ring
  have hpair_bd : ∀ {x y : Site4D Nc}, x ≠ y →
      |pairBlk x y| ≤
        (3200 * a ^ 2 * Real.exp (2 * sharpNonTreeCTRate a) / sharpNonTreeCoercivityConst a) *
          r_c ^ 2 * Real.exp (-sharpNonTreeCTRate a * (torusPairDist4D x y : ℝ)) := by
    intro x y hxy
    set K_xy := (200 * a ^ 2 * Real.exp (2 * sharpNonTreeCTRate a) /
      sharpNonTreeCoercivityConst a) *
        Real.exp (-sharpNonTreeCTRate a * (torusPairDist4D x y : ℝ))
    have hterm : ∀ (μ ν : Fin 4),
        |B (x, μ) * M (x, μ) (y, ν) * B (y, ν)| ≤ r_c ^ 2 * K_xy := by
      intro μ ν
      have hne_l : ((x, μ) : Link4D Nc) ≠ (y, ν) := fun h ↦ hxy (congrArg Prod.fst h)
      have hdec := sharpSchurCoarseMat_offDiag_exp_decay (Nc := Nc) ha hne_l
      have hdist_eq : coarseSiteInfDist Nc x y = (torusPairDist4D x y : ℝ) := by
        unfold coarseSiteInfDist
        exact cellInfDist_eq_torusPairDist_sspc (x, ⟨(fun _ ↦ true, 0), by decide⟩)
          (y, ⟨(fun _ ↦ true, 0), by decide⟩)
      rw [← schurCoarseMat_eq_sharpSchurCoarseMat Nc a, hdist_eq] at hdec
      rw [abs_mul, abs_mul]
      have hb_prod : |B (x, μ)| * |B (y, ν)| ≤ r_c ^ 2 := by
        rw [sq]; exact mul_le_mul (hV (x, μ)) (hV (y, ν)) (abs_nonneg _) hrc
      calc |B (x, μ)| * |M (x, μ) (y, ν)| * |B (y, ν)|
          = (|B (x, μ)| * |B (y, ν)|) * |M (x, μ) (y, ν)| := by ring
        _ ≤ r_c ^ 2 * K_xy := mul_le_mul hb_prod hdec (abs_nonneg _) (sq_nonneg r_c)
    calc |pairBlk x y|
        ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |B (x, μ) * M (x, μ) (y, ν) * B (y, ν)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4, (r_c ^ 2 * K_xy) :=
          Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦ hterm μ ν
      _ = (3200 * a ^ 2 * Real.exp (2 * sharpNonTreeCTRate a) / sharpNonTreeCoercivityConst a) *
            r_c ^ 2 * Real.exp (-sharpNonTreeCTRate a * (torusPairDist4D x y : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [K_xy]; ring
  have hself : ∀ z : Site4D Nc, torusPairDist4D z z = 0 := by
    intro z; unfold torusPairDist4D
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun μ _ ↦ by
      unfold torusTimeDist; rw [Nat.dist_self]; omega)
  have hspan_pair : ∀ x y : Site4D Nc,
      torusSpan4D Nc ({x, y} : Finset (Site4D Nc)) = torusPairDist4D x y := by
    intro x y
    have hsymm : torusPairDist4D y x = torusPairDist4D x y := by
      unfold torusPairDist4D
      refine Finset.sup_congr rfl fun μ _ ↦ ?_
      unfold torusTimeDist; rw [Nat.dist_comm]
    unfold torusSpan4D
    apply le_antisymm
    · refine Finset.sup_le fun ⟨u, v⟩ hp ↦ ?_
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
      · rw [hself]; exact Nat.zero_le _
      · exact le_rfl
      · rw [hsymm]
      · rw [hself]; exact Nat.zero_le _
    · exact Finset.le_sup (f := fun p : Site4D Nc × Site4D Nc ↦ torusPairDist4D p.1 p.2)
        (b := (x, y))
        (Finset.mem_product.mpr
          ⟨Finset.mem_insert_self x {y},
            Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩)
  have hc_pos : 0 < sharpNonTreeCoercivityConst a := lt_min (by norm_num) (by linarith)
  have hγ_pos : 0 < sharpNonTreeCTRate a := sharpNonTreeCTRate_pos ha
  refine ⟨hvan3, fun L_wrap ↦ ?_, fun {L_wrap} _hLw1 ↦ ?_, ?_⟩
  · unfold polymerBanachNorm
    have hsub_img : ∀ γ : Finset (Site4D Nc),
        pinnedMobiusActivity W_g L_wrap γ V ≠ 0 →
        ∃ y : Site4D Nc, y ≠ 0 ∧ γ = {0, y} := by
      intro γ hne0
      unfold pinnedMobiusActivity at hne0
      split_ifs at hne0 with hcond
      · have hcard_lt3 : γ.card < 3 := by
          by_contra hge3
          exact hne0 (by rw [hvan3 γ (by omega), mul_zero])
        have hcard_ge2 : 2 ≤ γ.card := by
          by_contra hlt2
          have hc1 : γ.card ≤ 1 := by omega
          have hsub0 : γ ⊆ {0} := fun z hz ↦ by
            have hle := Finset.card_le_card
              (Finset.insert_subset hz (Finset.singleton_subset_iff.mpr hcond.1))
            by_contra hne_z
            rw [Finset.card_insert_of_notMem (by simp [hne_z]), Finset.card_singleton] at hle
            omega
          have hsp0 : torusSpan4D Nc γ = 0 := by
            rcases Finset.subset_singleton_iff.mp hsub0 with rfl | rfl
            · unfold torusSpan4D; simp
            · simpa [hself] using hspan_pair 0 0
          have := hcond.2.1; omega
        have hc2 : γ.card = 2 := by omega
        have her_card : (γ.erase 0).card = 1 := by
          rw [Finset.card_erase_of_mem hcond.1, hc2]
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp her_card
        have hy_mem : y ∈ γ.erase 0 := hy_eq ▸ Finset.mem_singleton_self y
        refine ⟨y, (Finset.mem_erase.mp hy_mem).1, ?_⟩
        rw [← Finset.insert_erase hcond.1, hy_eq]
      · exact absurd rfl hne0
    let S_pairs : Finset (Finset (Site4D Nc)) :=
      (Finset.univ.erase (0 : Site4D Nc)).image fun y ↦ ({0, y} : Finset (Site4D Nc))
    have hvan_out : ∀ γ : Finset (Site4D Nc), γ ∉ S_pairs →
        |pinnedMobiusActivity W_g L_wrap γ V| *
          Real.exp (sharpNonTreeCTRate a / 2 * (torusSpan4D Nc γ : ℝ)) = 0 := by
      intro γ hnot
      by_cases hz : pinnedMobiusActivity W_g L_wrap γ V = 0
      · simp [hz]
      · obtain ⟨y, hy0, rfl⟩ := hsub_img γ hz
        exact absurd
          (Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ y⟩, rfl⟩) hnot
    rw [← Finset.sum_subset (Finset.subset_univ S_pairs) fun γ _ hnot ↦ hvan_out γ hnot]
    have hinj_pair : ∀ y₁ ∈ Finset.univ.erase (0 : Site4D Nc),
        ∀ y₂ ∈ Finset.univ.erase (0 : Site4D Nc),
        ({0, y₁} : Finset (Site4D Nc)) = {0, y₂} → y₁ = y₂ := by
      intro y₁ hy₁ y₂ _ heq
      have h1 : y₁ ≠ 0 := (Finset.mem_erase.mp hy₁).1
      have hm : y₁ ∈ ({0, y₂} : Finset (Site4D Nc)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.resolve_left h1
    rw [Finset.sum_image hinj_pair]
    set C_p := (1600 * a ^ 2 * Real.exp (2 * sharpNonTreeCTRate a) /
      sharpNonTreeCoercivityConst a) * β * r_c ^ 2
    have hy_bd : ∀ y ∈ Finset.univ.erase (0 : Site4D Nc),
        |pinnedMobiusActivity W_g L_wrap {0, y} V| *
          Real.exp (sharpNonTreeCTRate a / 2 * (torusSpan4D Nc {0, y} : ℝ)) ≤
        C_p * Real.exp (-(sharpNonTreeCTRate a / 2) * (torusPairDist4D 0 y : ℝ)) := by
      intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      have h0y : (0 : Site4D Nc) ≠ y := hy0.symm
      rw [hspan_pair 0 y]
      unfold pinnedMobiusActivity
      split_ifs
      · rw [Finset.card_pair h0y, mobius_pair_eval_sspc ha hβ V h0y]
        push_cast
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul, abs_neg, abs_of_pos hβ]
        have hp := hpair_bd h0y
        have hexp_prod : Real.exp (-sharpNonTreeCTRate a * (torusPairDist4D 0 y : ℝ)) *
            Real.exp (sharpNonTreeCTRate a / 2 * (torusPairDist4D 0 y : ℝ)) =
            Real.exp (-(sharpNonTreeCTRate a / 2) * (torusPairDist4D 0 y : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (1 / 2 : ℝ) * (β * |pairBlk 0 y|) *
                Real.exp (sharpNonTreeCTRate a / 2 * (torusPairDist4D 0 y : ℝ))
            ≤ (1 / 2 : ℝ) * (β * ((3200 * a ^ 2 * Real.exp (2 * sharpNonTreeCTRate a) /
                  sharpNonTreeCoercivityConst a) * r_c ^ 2 *
                Real.exp (-sharpNonTreeCTRate a * (torusPairDist4D 0 y : ℝ)))) *
                Real.exp (sharpNonTreeCTRate a / 2 * (torusPairDist4D 0 y : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hp hβ.le) (by norm_num)
          _ = C_p * (Real.exp (-sharpNonTreeCTRate a * (torusPairDist4D 0 y : ℝ)) *
                Real.exp (sharpNonTreeCTRate a / 2 * (torusPairDist4D 0 y : ℝ))) := by
              dsimp [C_p]; ring
          _ = C_p * Real.exp (-(sharpNonTreeCTRate a / 2) * (torusPairDist4D 0 y : ℝ)) := by
              rw [hexp_prod]
      · rw [abs_zero, zero_mul]
        dsimp [C_p]; positivity
    have hCp_nn : 0 ≤ C_p := by dsimp [C_p]; positivity
    have hsum_er : (∑ y ∈ Finset.univ.erase (0 : Site4D Nc),
          Real.exp (-(sharpNonTreeCTRate a / 2) * (torusPairDist4D 0 y : ℝ))) ≤
        ∑ y : Site4D Nc, Real.exp (-(sharpNonTreeCTRate a / 2) * (torusPairDist4D 0 y : ℝ)) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
    have hsum_all := sum_site4D_exp_torusPairDist4D_le (Nc := Nc) 0 (half_pos hγ_pos)
    calc (∑ y ∈ Finset.univ.erase (0 : Site4D Nc),
          |pinnedMobiusActivity W_g L_wrap {0, y} V| *
            Real.exp (sharpNonTreeCTRate a / 2 * (torusSpan4D Nc {0, y} : ℝ)))
        ≤ ∑ y ∈ Finset.univ.erase (0 : Site4D Nc),
            C_p * Real.exp (-(sharpNonTreeCTRate a / 2) * (torusPairDist4D 0 y : ℝ)) :=
          Finset.sum_le_sum hy_bd
      _ = C_p * ∑ y ∈ Finset.univ.erase (0 : Site4D Nc),
            Real.exp (-(sharpNonTreeCTRate a / 2) * (torusPairDist4D 0 y : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_p * (2 / (1 - Real.exp (-(sharpNonTreeCTRate a / 2 / 4)))) ^ 4 :=
          mul_le_mul_of_nonneg_left (hsum_er.trans hsum_all) hCp_nn
      _ = sharpGaussianSchurBanachConst a * β * r_c ^ 2 := by
          unfold sharpGaussianSchurBanachConst; dsimp [C_p]; ring_nf
  · unfold extractedWrapRemainder
    have hsub_wrap : ∀ Γ ∈ Finset.univ.filter
        (fun Γ : Finset (Site4D Nc) ↦ L_wrap ≤ torusSpan4D Nc Γ),
        mobiusClusterActivity W_g Γ V ≠ 0 →
        ∃ p : Site4D Nc × Site4D Nc, p.1 ≠ p.2 ∧ L_wrap ≤ torusPairDist4D p.1 p.2 ∧
          Γ = {p.1, p.2} := by
      intro Γ hΓ hne0
      have hLw_Γ : L_wrap ≤ torusSpan4D Nc Γ := (Finset.mem_filter.mp hΓ).2
      have hlt3 : Γ.card < 3 := by
        by_contra hge3; exact hne0 (hvan3 Γ (by omega))
      have hge2 : 2 ≤ Γ.card := by
        by_contra hlt2
        have hc1 : Γ.card ≤ 1 := by omega
        have hsp0 : torusSpan4D Nc Γ = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h0 | h1
          · rw [Finset.card_eq_zero.mp h0]; unfold torusSpan4D; simp
          · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
            simpa [hself] using hspan_pair x x
        omega
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (by omega : Γ.card = 2)
      rw [hspan_pair x y] at hLw_Γ
      exact ⟨(x, y), hxy, hLw_Γ, rfl⟩
    let F_wrap : Finset (Finset (Site4D Nc)) :=
      Finset.univ.filter (fun Γ : Finset (Site4D Nc) ↦ L_wrap ≤ torusSpan4D Nc Γ)
    let P_wrap : Finset (Site4D Nc × Site4D Nc) :=
      Finset.univ.filter fun p : Site4D Nc × Site4D Nc ↦
        p.1 ≠ p.2 ∧ L_wrap ≤ torusPairDist4D p.1 p.2
    let S_img : Finset (Finset (Site4D Nc)) :=
      P_wrap.image (fun p ↦ ({p.1, p.2} : Finset (Site4D Nc)))
    have hsum_le_pairs :
        |∑ Γ ∈ F_wrap, mobiusClusterActivity W_g Γ V| ≤
          ∑ p ∈ P_wrap, (1 / 2 : ℝ) * (β * |pairBlk p.1 p.2|) := by
      calc |∑ Γ ∈ F_wrap, mobiusClusterActivity W_g Γ V|
          ≤ ∑ Γ ∈ F_wrap, |mobiusClusterActivity W_g Γ V| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ Γ ∈ S_img, |mobiusClusterActivity W_g Γ V| := by
            have hpt : ∀ Γ ∈ F_wrap,
                |mobiusClusterActivity W_g Γ V| =
                  if Γ ∈ S_img then |mobiusClusterActivity W_g Γ V| else 0 := by
              intro Γ hΓ
              by_cases hmem : Γ ∈ S_img
              · simp [hmem]
              · have hz : mobiusClusterActivity W_g Γ V = 0 := by
                  by_contra hne0
                  obtain ⟨p, hp1, hp2, rfl⟩ := hsub_wrap Γ hΓ hne0
                  exact hmem (Finset.mem_image.mpr
                    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp1, hp2⟩, rfl⟩)
                simp [hmem, hz]
            rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ h ↦ (Finset.mem_filter.mp h).2)
              (fun _ _ _ ↦ abs_nonneg _)
        _ ≤ ∑ p ∈ P_wrap, (1 / 2 : ℝ) * (β * |pairBlk p.1 p.2|) := by
            rw [← Finset.sum_fiberwise_of_maps_to
              (g := fun p : Site4D Nc × Site4D Nc ↦ ({p.1, p.2} : Finset (Site4D Nc)))
              (fun p hp ↦ Finset.mem_image_of_mem _ hp)
              (fun p ↦ (1 / 2 : ℝ) * (β * |pairBlk p.1 p.2|))]
            refine Finset.sum_le_sum fun Γ hΓ ↦ ?_
            obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hΓ
            obtain ⟨hp₀_ne, hp₀_L⟩ := (Finset.mem_filter.mp hp₀).2
            rw [mobius_pair_eval_sspc ha hβ V hp₀_ne, abs_mul, abs_neg, abs_of_pos hβ]
            have hp0_rev : (p₀.2, p₀.1) ∈ P_wrap := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀_ne.symm, ?_⟩
              have hsym : torusPairDist4D p₀.2 p₀.1 = torusPairDist4D p₀.1 p₀.2 := by
                rw [← hspan_pair, ← hspan_pair]
                congr 1; ext z; simp [or_comm]
              rwa [hsym]
            have h2mem : ({p₀, (p₀.2, p₀.1)} : Finset (Site4D Nc × Site4D Nc)) ⊆
                P_wrap.filter (fun p ↦ ({p.1, p.2} : Finset (Site4D Nc)) = {p₀.1, p₀.2}) := by
              intro q hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hp₀, rfl⟩
              · refine Finset.mem_filter.mpr ⟨hp0_rev, ?_⟩
                ext z; simp [or_comm]
            have hne_pair : p₀ ≠ (p₀.2, p₀.1) := fun h ↦ hp₀_ne (congrArg Prod.fst h)
            calc β * |pairBlk p₀.1 p₀.2|
                = (1 / 2 : ℝ) * (β * |pairBlk p₀.1 p₀.2|) +
                    (1 / 2 : ℝ) * (β * |pairBlk p₀.2 p₀.1|) := by
                  rw [hpair_symm p₀.2 p₀.1]; ring
              _ = ∑ p ∈ ({p₀, (p₀.2, p₀.1)} : Finset (Site4D Nc × Site4D Nc)),
                    (1 / 2 : ℝ) * (β * |pairBlk p.1 p.2|) := by
                  rw [Finset.sum_insert (by simp [hne_pair]), Finset.sum_singleton]
              _ ≤ ∑ p ∈ P_wrap.filter
                    (fun p ↦ ({p.1, p.2} : Finset (Site4D Nc)) = {p₀.1, p₀.2}),
                    (1 / 2 : ℝ) * (β * |pairBlk p.1 p.2|) :=
                  Finset.sum_le_sum_of_subset_of_nonneg h2mem fun _ _ _ ↦ by positivity
    set K_c := (1600 * a ^ 2 * Real.exp (2 * sharpNonTreeCTRate a) /
      sharpNonTreeCoercivityConst a) * β * r_c ^ 2 *
        Real.exp (-(sharpNonTreeCTRate a / 2) * (L_wrap : ℝ))
    have hKc_nn : 0 ≤ K_c := by dsimp [K_c]; positivity
    have hp_term : ∀ p ∈ P_wrap,
        (1 / 2 : ℝ) * (β * |pairBlk p.1 p.2|) ≤
          K_c * Real.exp (-(sharpNonTreeCTRate a / 2) * (torusPairDist4D p.1 p.2 : ℝ)) := by
      intro p hp
      obtain ⟨hp_ne, hp_Lw⟩ := (Finset.mem_filter.mp hp).2
      have hLw_r : (L_wrap : ℝ) ≤ (torusPairDist4D p.1 p.2 : ℝ) := by exact_mod_cast hp_Lw
      have hexp_sp : Real.exp (-sharpNonTreeCTRate a * (torusPairDist4D p.1 p.2 : ℝ)) ≤
          Real.exp (-(sharpNonTreeCTRate a / 2) * (L_wrap : ℝ)) *
            Real.exp (-(sharpNonTreeCTRate a / 2) * (torusPairDist4D p.1 p.2 : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc (1 / 2 : ℝ) * (β * |pairBlk p.1 p.2|)
          ≤ (1 / 2 : ℝ) * (β * ((3200 * a ^ 2 * Real.exp (2 * sharpNonTreeCTRate a) /
                sharpNonTreeCoercivityConst a) * r_c ^ 2 *
              Real.exp (-sharpNonTreeCTRate a * (torusPairDist4D p.1 p.2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hpair_bd hp_ne) hβ.le) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (β * ((3200 * a ^ 2 * Real.exp (2 * sharpNonTreeCTRate a) /
                sharpNonTreeCoercivityConst a) * r_c ^ 2 *
              (Real.exp (-(sharpNonTreeCTRate a / 2) * (L_wrap : ℝ)) *
                Real.exp (-(sharpNonTreeCTRate a / 2) * (torusPairDist4D p.1 p.2 : ℝ))))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp_sp (by positivity)) hβ.le) (by norm_num)
        _ = K_c * Real.exp (-(sharpNonTreeCTRate a / 2) * (torusPairDist4D p.1 p.2 : ℝ)) := by
            dsimp [K_c]; ring
    calc |∑ Γ ∈ F_wrap, mobiusClusterActivity W_g Γ V|
        ≤ ∑ p ∈ P_wrap,
            K_c * Real.exp (-(sharpNonTreeCTRate a / 2) * (torusPairDist4D p.1 p.2 : ℝ)) :=
          hsum_le_pairs.trans (Finset.sum_le_sum hp_term)
      _ ≤ ∑ p : Site4D Nc × Site4D Nc,
            K_c * Real.exp (-(sharpNonTreeCTRate a / 2) * (torusPairDist4D p.1 p.2 : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg hKc_nn (Real.exp_pos _).le
      _ = K_c * ∑ x : Site4D Nc, ∑ y : Site4D Nc,
            Real.exp (-(sharpNonTreeCTRate a / 2) * (torusPairDist4D x y : ℝ)) := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]
      _ ≤ K_c * ∑ _x : Site4D Nc,
            (2 / (1 - Real.exp (-(sharpNonTreeCTRate a / 2 / 4)))) ^ 4 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x _ ↦
              sum_site4D_exp_torusPairDist4D_le x (half_pos hγ_pos)) hKc_nn
      _ ≤ 2 * sharpGaussianSchurBanachConst a * (Fintype.card (Site4D Nc) : ℝ) * β * r_c ^ 2 *
            Real.exp (-(sharpNonTreeCTRate a / 2) * (L_wrap : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have h1le2 : K_c * ((Fintype.card (Site4D Nc) : ℝ) *
                (2 / (1 - Real.exp (-(sharpNonTreeCTRate a / 2 / 4)))) ^ 4) ≤
              2 * (K_c * ((Fintype.card (Site4D Nc) : ℝ) *
                (2 / (1 - Real.exp (-(sharpNonTreeCTRate a / 2 / 4)))) ^ 4)) := by
            have hprod_nn : 0 ≤ K_c * ((Fintype.card (Site4D Nc) : ℝ) *
                (2 / (1 - Real.exp (-(sharpNonTreeCTRate a / 2 / 4)))) ^ 4) := by
              have hsub_pos : 0 < 1 - Real.exp (-(sharpNonTreeCTRate a / 2 / 4)) := by
                have := Real.exp_lt_one_iff.mpr (by linarith : -(sharpNonTreeCTRate a / 2 / 4) < 0)
                linarith
              positivity
            linarith
          refine h1le2.trans (le_of_eq ?_)
          unfold sharpGaussianSchurBanachConst; dsimp [K_c]; ring_nf
  · -- `10 ^ 40 * sharpGaussianSchurBanachConst aBlockUV < gaussianSchurBanachConst aBlockUV`
    have ha8 : aBlockUV = 8 := rfl
    have hclo_s : sharpNonTreeCoercivityConst aBlockUV = 1 / 364 := by
      rw [ha8]; unfold sharpNonTreeCoercivityConst; norm_num
    have hclo_l : nonTreeCoercivityConst aBlockUV = 1 / 46208 := by
      rw [ha8]; unfold nonTreeCoercivityConst; norm_num
    have hexp2_le : Real.exp (2 * sharpNonTreeCTRate aBlockUV) ≤ 2 := by
      have h := Real.exp_le_exp.mpr two_mul_sharpNonTreeCTRate_aBlockUV_le_log2
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    have hr8_ge : 1 / (2400 : ℝ) ≤ sharpNonTreeCTRate aBlockUV / 8 := by
      have h := sharpNonTreeCTRate_aBlockUV_ge.1; linarith
    obtain ⟨hden_pos, hden_le⟩ :=
      two_div_one_sub_exp_neg_le_sspc (by norm_num : (0 : ℝ) < 2400) hr8_ge
    have hp4_le : (2 / (1 - Real.exp (-(sharpNonTreeCTRate aBlockUV / 8)))) ^ 4 ≤
        (2 * (2400 + 1 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (div_nonneg (by norm_num) hden_pos.le) hden_le 4
    have hsharp_lt : sharpGaussianSchurBanachConst aBlockUV < 10 ^ 23 := by
      dsimp only [sharpGaussianSchurBanachConst]
      rw [hclo_s]
      have ha2_eq : (1600 : ℝ) * aBlockUV ^ 2 = 1600 * 64 := by rw [ha8]; norm_num
      rw [ha2_eq]
      have h1 : (1600 * 64 * Real.exp (2 * sharpNonTreeCTRate aBlockUV) / (1 / 364 : ℝ)) ≤
          1600 * 64 * 2 / (1 / 364 : ℝ) := by linarith
      have hm := mul_le_mul h1 hp4_le
        (pow_nonneg (div_nonneg (by norm_num) hden_pos.le) 4) (by norm_num)
      nlinarith
    obtain ⟨hl_pos, hl_le⟩ := nonTreeCTRate_aBlockUV_le_sspc
    have hl8_pos : 0 < nonTreeCTRate aBlockUV / 8 := by linarith
    have hden_ge1 := two_div_one_sub_exp_neg_ge_sspc hl8_pos
    have hden_ge2 : (32 * 10 ^ 12 : ℝ) ≤ 2 / (nonTreeCTRate aBlockUV / 8) := by
      rw [le_div_iff₀ hl8_pos]; linarith
    have hp4_ge : (32 * 10 ^ 12 : ℝ) ^ 4 ≤
        (2 / (1 - Real.exp (-(nonTreeCTRate aBlockUV / 8)))) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (hden_ge2.trans hden_ge1) 4
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (2 * nonTreeCTRate aBlockUV) :=
      Real.one_le_exp (by linarith)
    have hleg_ge : (10 ^ 63 : ℝ) ≤ gaussianSchurBanachConst aBlockUV := by
      dsimp only [gaussianSchurBanachConst]
      rw [hclo_l]
      have ha2_eq : (1600 : ℝ) * aBlockUV ^ 2 = 1600 * 64 := by rw [ha8]; norm_num
      rw [ha2_eq]
      have h1 : (1600 * 64 * 1 / (1 / 46208 : ℝ)) ≤
          1600 * 64 * Real.exp (2 * nonTreeCTRate aBlockUV) / (1 / 46208 : ℝ) := by linarith
      have hm := mul_le_mul h1 hp4_ge (by norm_num) (by positivity)
      nlinarith
    nlinarith [hsharp_lt, hleg_ge]

/-! ## Section 4 (`SSPC4`): Simply-Connected Faithful Cubic/Swap Equivalence and Schur Ball Weld -/

/-- **SSPC4a (`simplyConnected_faithful_cubic_and_schurBall_weld`):**
    On every `[SimplyConnectedSpace G]` compact connected simple Lie group `(G, L)` with a
    faithful carrier `F : FaithfulGaugeCarrier G d`, `UnboundedCold (cubicDefect G F.rep)` is
    equivalent to `UnboundedCold (swapDefect4D G F.wilsonPlaq)`, every cold box
    `swapDefect4D G F.wilsonPlaq β N ≤ 1 / 80` yields a cold pair of cubes `(8 * N)^4, (16 * N)^4`
    with `cubicDefect G F.rep β (8 * N) ≤ 1 / 120`, every fixed box has `√β` hot growth on `F`,
    and `SchurUVTargetBall G L β_target M₀` admits `wilsonTheory` at `β_target` while excluding
    `wilsonTheory` above a finite hot threshold. -/
theorem simplyConnected_faithful_cubic_and_schurBall_weld
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target)
    (M₀ : ℕ) [NeZero M₀]
    {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (hbar : swapDefect4D G F.wilsonPlaq β N ≤ 1 / 80) :
    (UnboundedCold (cubicDefect G F.rep) ↔ UnboundedCold (swapDefect4D G F.wilsonPlaq)) ∧
    cubicDefect G F.rep β (8 * N) ≤ 1 / 120 ∧
    (∃ c : ℝ, 0 < c ∧ ∀ β' : ℝ, 1 ≤ β' →
      c * Real.sqrt β' ≤ Real.exp (swapDefect4D G F.wilsonPlaq β' M₀)) ∧
    GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β_target ∈
      SchurUVTargetBall G L β_target M₀ ∧
    (∃ b : ℝ, ∀ β' : ℝ, b < β' → 0 ≤ β' →
      GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β' ∉
        SchurUVTargetBall G L β_target M₀) := by
  have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
  have hbar' : swapDefect4D G (charPlaq G F.rep) β N ≤ 1 / 80 := by rwa [← hplaq]
  have hM0_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  exact ⟨by simpa [hplaq] using unboundedCold_cubicDefect_iff_swapDefect4D G F.rep,
    (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G F.rep hβ hN hbar').1,
    faithfulCarrier_exp_swapDefect_ge F hM0_pos,
    bareWilson_mem_schurUVTargetBall G L M₀ hβt le_rfl,
    exists_hot_wilsonTheory_notMem_schurUVTargetBall G L hβt M₀⟩

/-- **SSPC4b (`sun_simplyConnected_cubic_and_schurBall_vs_so3`):**
    Unconditional instantiation of `SSPC4a` across every `SUNGroup N` (`2 ≤ N`) using
    `AllTwentySimpleFamiliesComplete4D.instSimplyConnectedSpaceSUNGroup N` (zero open
    `SimplyConnectedSpace` hypothesis), paired two-sidedly with
    `¬ SimplyConnectedSpace (SONGroup 3)` even on `QuotientDatumLabelGuard4D.so3Relabelled`
    (`pi1Order = 1`). -/
theorem sun_simplyConnected_cubic_and_schurBall_vs_so3
    (N : ℕ) (hN2 : 2 ≤ N)
    {β_target : ℝ}
    (hβt : betaUVFloor (SUNGroup N) (sunIsCompactConnectedSimpleLieGroup N hN2) ≤ β_target)
    (M₀ : ℕ) [NeZero M₀] :
    let L_su := sunIsCompactConnectedSimpleLieGroup N hN2
    let F_su := sunFaithfulGaugeCarrier N hN2
    SimplyConnectedSpace (SUNGroup N) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    Aperanton.QuotientDatumLabelGuard4D.so3Relabelled.quotientDatum.pi1Order = 1 ∧
    (UnboundedCold (cubicDefect (SUNGroup N) F_su.rep) ↔
      UnboundedCold (swapDefect4D (SUNGroup N) F_su.wilsonPlaq)) ∧
    GradedBridgeReduction4D.wilsonTheory (SUNGroup N) L_su.carrier.continuous_wilsonPlaq β_target ∈
      SchurUVTargetBall (SUNGroup N) L_su β_target M₀ ∧
    (∃ b : ℝ, ∀ β' : ℝ, b < β' → 0 ≤ β' →
      GradedBridgeReduction4D.wilsonTheory (SUNGroup N) L_su.carrier.continuous_wilsonPlaq β' ∉
        SchurUVTargetBall (SUNGroup N) L_su β_target M₀) := by
  intro L_su F_su
  obtain ⟨hnot_so3, hpi1_so3⟩ := so3_not_simplyConnectedSpace_and_guard_refusal
  have hplaq : F_su.wilsonPlaq = charPlaq (SUNGroup N) F_su.rep := rfl
  exact ⟨instSimplyConnectedSpaceSUNGroup N, hnot_so3, hpi1_so3,
    by simpa [hplaq] using unboundedCold_cubicDefect_iff_swapDefect4D (SUNGroup N) F_su.rep,
    bareWilson_mem_schurUVTargetBall (SUNGroup N) L_su M₀ hβt le_rfl,
    exists_hot_wilsonTheory_notMem_schurUVTargetBall (SUNGroup N) L_su hβt M₀⟩

end

end Aperanton.SharpSchurPolymerContraction4D
