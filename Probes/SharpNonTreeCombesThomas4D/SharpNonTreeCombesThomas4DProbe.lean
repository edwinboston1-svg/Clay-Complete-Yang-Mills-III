/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SharpNonTreeCombesThomas4D

/-!
# Positive Probe for `Aperanton.SharpNonTreeCombesThomas4D`

Exercises `K1`–`K5` symbolically across arbitrary coarse side `L_c` (`[NeZero L_c]`).
-/

set_option autoImplicit false

namespace Aperanton.SharpNonTreeCombesThomas4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.SharpNonTreeCombesThomas4D

local instance instNeZeroBoxFullSNTCTProbe (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

/-- `K1`: Exact `(-1)^n` parity Combes–Thomas reaches `demkoMossSmithRate` and accelerates the
    legacy `(1/46208, 6272)` constants at `a = 8` by `> 1.5 × 10⁸ ×`. -/
theorem k1_parity_dms_and_legacy
    {L_c : ℕ} [NeZero L_c] {β : ℝ} (hβ : 0 < β) :
    0 < demkoMossSmithRate (1 / 46208) 6272 ∧
    150000000 * nonTreeCTRate 8 < (1 / 15000 : ℝ) ∧
    ∀ i j : Site4D (boxFull4D L_c) × CellNonTreeIdx,
      |((β • nonTreeHessMat (boxFull4D L_c) 8)⁻¹) i j| ≤
        (184832 / β) *
          Real.exp (-(1 / 15000 : ℝ) * cellInfDist (boxFull4D L_c) i j) := by
  have hdms := (parity_reaches_demkoMossSmithRate (c_lo := 1 / 46208) (c_hi := 6272)
    (by norm_num) (by norm_num)).1
  obtain ⟨hrate, hdec⟩ := legacy_nonTreeHessMat_parity_decay (Nc := boxFull4D L_c) hβ
  exact ⟨hdms, hrate, hdec⟩

/-- `K2`: Sharp sparse `24 + 25 a` upper bound (`= 224` at `aBlockUV = 8`) + `= 12 * ∑ φ_i^2`
    two-sided upper mode witness. -/
theorem k2_sharp_upper_and_mode_twelve
    {L_c : ℕ} [NeZero L_c]
    (φ : Site4D (boxFull4D L_c) × CellNonTreeIdx → ℝ) :
    sharpNonTreeUpperConst aBlockUV = 224 ∧
    quadFormMat (nonTreeHessMat (boxFull4D L_c) aBlockUV) φ ≤
      224 * (∑ i : Site4D (boxFull4D L_c) × CellNonTreeIdx, (φ i) ^ 2) ∧
    ∃ φ_hi : Site4D (boxFull4D L_c) × CellNonTreeIdx → ℝ,
      0 < (∑ i, (φ_hi i) ^ 2) ∧
      quadFormMat (nonTreeHessMat (boxFull4D L_c) aBlockUV) φ_hi =
        12 * (∑ i, (φ_hi i) ^ 2) := by
  have hu224 : sharpNonTreeUpperConst aBlockUV = 224 := by
    change (24 : ℝ) + 25 * 8 = 224; norm_num
  have hle := quadFormMat_nonTreeHessMat_le_sharpUpper
    (Nc := boxFull4D L_c) (a := aBlockUV) (by change (0 : ℝ) ≤ 8; norm_num) φ
  rw [hu224] at hle
  obtain ⟨φ_hi, hpos, heq⟩ := exists_mode_quadFormMat_ge_twelve (boxFull4D L_c)
  exact ⟨hu224, hle, φ_hi, hpos, heq aBlockUV⟩

/-- `K3`: Sharp `min (1/364) (a/64)` coercivity (`= 1/364` at `aBlockUV = 8`) + `toronCellMode`
    `< 3` witness refuting naive `[3, 11]` transfer. -/
theorem k3_sharp_coercivity_and_toron_witness
    {L_c : ℕ} [NeZero L_c]
    (φ : Site4D (boxFull4D L_c) × CellNonTreeIdx → ℝ) :
    sharpNonTreeCoercivityConst aBlockUV = 1 / 364 ∧
    (1 / 364 : ℝ) * (∑ i : Site4D (boxFull4D L_c) × CellNonTreeIdx, (φ i) ^ 2) ≤
      quadFormMat (nonTreeHessMat (boxFull4D L_c) aBlockUV) φ ∧
    0 < (∑ i, (toronCellMode (boxFull4D L_c) i) ^ 2) ∧
    quadFormMat (nonTreeHessMat (boxFull4D L_c) aBlockUV) (toronCellMode (boxFull4D L_c)) <
      3 * (∑ i, (toronCellMode (boxFull4D L_c) i) ^ 2) := by
  have hc364 : sharpNonTreeCoercivityConst aBlockUV = 1 / 364 := by
    change min (1 / 364 : ℝ) (8 / 64) = 1 / 364; norm_num
  have hge := quadFormMat_nonTreeHessMat_ge_sharpCoercivity
    (Nc := boxFull4D L_c) (a := aBlockUV) (by change (0 : ℝ) < 8; norm_num) φ
  rw [hc364] at hge
  obtain ⟨hpos, _, hlt3⟩ := toronCellMode_quadFormMat_eq_div_eight (boxFull4D L_c)
  exact ⟨hc364, hge, hpos, hlt3⟩

/-- `K4`: `1 / 300 ≤ sharpNonTreeCTRate aBlockUV` (`> 7 × 10⁹ * nonTreeCTRate aBlockUV`),
    scaled inverse decay, and `det (nonTreeHessMat Nc 0) = 0`. -/
theorem k4_rate_upgrade_and_zero_foil
    {L_c : ℕ} [NeZero L_c] {β : ℝ} (hβ : 0 < β) :
    (1 / 300 : ℝ) ≤ sharpNonTreeCTRate aBlockUV ∧
    7000000000 * nonTreeCTRate aBlockUV < sharpNonTreeCTRate aBlockUV ∧
    (nonTreeHessMat (boxFull4D L_c) 0).det = 0 ∧
    ∀ i j : Site4D (boxFull4D L_c) × CellNonTreeIdx,
      |((β • nonTreeHessMat (boxFull4D L_c) aBlockUV)⁻¹) i j| ≤
        (2 / (β * sharpNonTreeCoercivityConst aBlockUV)) *
          Real.exp (-sharpNonTreeCTRate aBlockUV * cellInfDist (boxFull4D L_c) i j) := by
  obtain ⟨h300, h7b⟩ := sharpNonTreeCTRate_aBlockUV_ge
  have hdet0 := (nonTreeHessMat_inv_sharp_decay (Nc := boxFull4D L_c)).1
  have hdec := (scaled_nonTreeHessMat_inv_sharp_decay
    (Nc := boxFull4D L_c) (a := aBlockUV) (by change (0 : ℝ) < 8; norm_num) hβ).2
  exact ⟨h300, h7b, hdet0, hdec⟩

/-- `K5`: Upgraded coarse Schur matrix off-diagonal decay at rate `sharpNonTreeCTRate`. -/
theorem k5_sharp_schur_offdiag
    {L_c : ℕ} [NeZero L_c]
    {ℓ₁ ℓ₂ : Link4D (boxFull4D L_c)} (hne : ℓ₁ ≠ ℓ₂) :
    |sharpSchurCoarseMat (boxFull4D L_c) aBlockUV ℓ₁ ℓ₂| ≤
      (200 * aBlockUV ^ 2 * Real.exp (2 * sharpNonTreeCTRate aBlockUV) /
          sharpNonTreeCoercivityConst aBlockUV) *
        Real.exp (-sharpNonTreeCTRate aBlockUV *
          coarseSiteInfDist (boxFull4D L_c) ℓ₁.1 ℓ₂.1) :=
  sharpSchurCoarseMat_offDiag_exp_decay (by change (0 : ℝ) < 8; norm_num) hne

end Aperanton.SharpNonTreeCombesThomas4DProbe
