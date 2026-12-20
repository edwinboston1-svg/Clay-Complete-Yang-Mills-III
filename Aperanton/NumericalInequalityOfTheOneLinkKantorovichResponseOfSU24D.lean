/-
  Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D
  The numerical inequality of the one-link response. For `0 ≤ κ ≤ 156/100`, `a ≥ 0`, `b ≥ 0`,
  `a² + b² = 1`, `v > 0` and `(2/3) κ² v² + 4 v ≤ 1`:
  `v + a b³ κ² v² + (κ a) (shc (2 κ a) + shc (κ a)) / 2 · shc (κ b)² / (20 π) / (1 + κ²/8)²
  ≤ 307/1000`.
-/
import Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D

set_option linter.style.header false

/-!
# The numerical inequality of the one-link Kantorovich response of SU(2)

## What it binds
Root 482's `shc`, `shc_eq`, `shc_mono`, `shc_pos`; Mathlib's Taylor bound
`Real.exp_bound'` and `Real.pi_gt_d4` (`3.1415 < π`).

## The statement it supplies
`num_bound` closes the bound of `frame_bound`
(`Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D`) at the constant
`307/1000` of `tiltKR_holds`
(`Aperanton.OneLinkKantorovichStatementOfSU2AndTheColdWindowUpToThirteenHundredths4D`).

## What it proves
* `Tfun`: `Tfun κ a b v = (v + a b³ κ² v²) + (κ a) (shc (2 κ a) + shc (κ a)) / 2 ·
  shc (κ b)² · (1 / (20 π)) / (1 + κ² / 8)²`.
* `exp_tenth`, `exp_grid`, `shc_le_of_exp_le`: `exp (1/10) ≤ 1105171/1000000`, so
  `exp (m/10) ≤ (1105171/1000000)^m`; for `z > 0`, `exp z ≤ U` gives
  `shc z ≤ (U - 1/U) / (2 z)`.
* `shc_g4` to `shc_g32`: rational bounds of `shc` at twenty points `m/10` of the grid.
* `cell`: on a cell `κ₁ ≤ κ ≤ κ₂`, `a₁ ≤ a ≤ a₂` every term of `Tfun` is bounded by its value
  at a corner: `v` by any `vb > 0` with `(2/3) κ₁² vb² + 4 vb ≥ 1`, `b` by any `bb ≥ 0` with
  `bb² ≥ 1 - a₁²`, each `shc` by its bound at a point above its argument, the denominator by
  its value at `κ₁`.
* `cell_0_0` to `cell_4_7` (22 cells), `strip_0` to `strip_4`: the inequality on each cell, by
  rational arithmetic, and on the five strips `0 ≤ κ ≤ 4/5`, `4/5 ≤ κ ≤ 11/10`,
  `11/10 ≤ κ ≤ 13/10`, `13/10 ≤ κ ≤ 29/20`, `29/20 ≤ κ ≤ 39/25`.
* `num_bound`: `Tfun κ a b v ≤ 307/1000` on the whole range.

## How the table was found
The cells and the grid points were found by a search in exact rational arithmetic, with
`1105171/1000000` for `exp (1/10)` and `31415/10000` for `π`; the search and the program that
wrote the cells are kept in `hand_20261210b/krwindow_1219/` (`k8_cells.py`, `k9_gen_num.py`).
The largest bound of a cell is `0.30678`.

## The domain of the theorems
Real numbers.
-/

set_option autoImplicit false

namespace Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D

open Aperanton.Su2OneLinkSharpRow4D

/-- The bound of the one-link response as a function of the norm of the tilt `κ`, the cosine
and sine `a, b` of its angle to the test direction, and the transverse variance `v`. -/
noncomputable def Tfun (κ a b v : ℝ) : ℝ :=
  (v + a * b ^ 3 * κ ^ 2 * v ^ 2) +
    (κ * a) * ((shc (2 * (κ * a)) + shc (κ * a)) / 2) * shc (κ * b) ^ 2 *
      (1 / (20 * Real.pi)) / (1 + κ ^ 2 / 8) ^ 2

lemma exp_tenth : Real.exp (1 / 10) ≤ 1105171 / 1000000 := by
  have h := Real.exp_bound' (x := 1 / 10) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_grid (m : ℕ) : Real.exp ((m : ℝ) / 10) ≤ (1105171 / 1000000) ^ m := by
  have h : Real.exp ((m : ℝ) / 10) = Real.exp (1 / 10) ^ m := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_tenth m

lemma shc_le_of_exp_le {z U : ℝ} (hz : 0 < z) (hU : Real.exp z ≤ U) :
    shc z ≤ (U - 1 / U) / (2 * z) := by
  rw [shc_eq hz.ne', Real.sinh_eq]
  have he := Real.exp_pos z
  have h1 : 1 / U ≤ 1 / Real.exp z := one_div_le_one_div_of_le he hU
  have h2 : Real.exp (-z) = 1 / Real.exp z := by rw [Real.exp_neg, one_div]
  rw [div_div]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- **The cell lemma.** -/
lemma cell {κ a b v κ₁ κ₂ a₁ a₂ vb bb z₁ z₂ S₁ S₂ S₃ k : ℝ}
    (hκ₁0 : 0 ≤ κ₁) (hκ1 : κ₁ ≤ κ) (hκ2 : κ ≤ κ₂) (ha₁0 : 0 ≤ a₁) (ha1 : a₁ ≤ a) (ha2 : a ≤ a₂)
    (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1)
    (hvb : 1 ≤ 2 / 3 * κ₁ ^ 2 * vb ^ 2 + 4 * vb) (hvb0 : 0 < vb)
    (hbb : 1 - a₁ ^ 2 ≤ bb ^ 2) (hbb0 : 0 ≤ bb)
    (hz1 : κ₂ * a₂ ≤ z₁) (hz2 : κ₂ * bb ≤ z₂)
    (hS1 : shc z₁ ≤ S₁) (hS2 : shc (2 * z₁) ≤ S₂) (hS3 : shc z₂ ≤ S₃)
    (hfin : vb + a₂ * bb ^ 3 * κ₂ ^ 2 * vb ^ 2 +
      z₁ * ((S₂ + S₁) / 2) * S₃ ^ 2 / (20 * (31415 / 10000) * (1 + κ₁ ^ 2 / 8) ^ 2) ≤ k) :
    Tfun κ a b v ≤ k := by
  unfold Tfun
  have hκ0 : 0 ≤ κ := hκ₁0.trans hκ1
  have ha0 : 0 ≤ a := ha₁0.trans ha1
  have hκ₂0 : 0 ≤ κ₂ := hκ0.trans hκ2
  have ha₂0 : 0 ≤ a₂ := ha0.trans ha2
  have hκsq : κ₁ ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ hκ₁0 hκ1 2
  have hv : v ≤ vb := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : vb ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hvb0.le hcon.le 2
    have h3 := mul_le_mul hκsq h1 (sq_nonneg vb) (sq_nonneg κ)
    linarith
  have hbbb : b ≤ bb := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : a₁ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha₁0 ha1 2
    have h2 : bb ^ 2 < b ^ 2 := by nlinarith
    linarith
  have ht2 : a * b ^ 3 * κ ^ 2 * v ^ 2 ≤ a₂ * bb ^ 3 * κ₂ ^ 2 * vb ^ 2 := by
    have h1 : b ^ 3 ≤ bb ^ 3 := pow_le_pow_left₀ hb hbbb 3
    have h2 : κ ^ 2 ≤ κ₂ ^ 2 := pow_le_pow_left₀ hκ0 hκ2 2
    have h3 : v ^ 2 ≤ vb ^ 2 := pow_le_pow_left₀ hv0.le hv 2
    have h4 : a * b ^ 3 ≤ a₂ * bb ^ 3 := mul_le_mul ha2 h1 (pow_nonneg hb 3) ha₂0
    have h5 : a * b ^ 3 * κ ^ 2 ≤ a₂ * bb ^ 3 * κ₂ ^ 2 :=
      mul_le_mul h4 h2 (sq_nonneg κ) (mul_nonneg ha₂0 (pow_nonneg hbb0 3))
    exact mul_le_mul h5 h3 (sq_nonneg v)
      (mul_nonneg (mul_nonneg ha₂0 (pow_nonneg hbb0 3)) (sq_nonneg κ₂))
  have hkp0 : 0 ≤ κ * a := mul_nonneg hκ0 ha0
  have hkp : κ * a ≤ z₁ := (mul_le_mul hκ2 ha2 ha0 hκ₂0).trans hz1
  have hkb0 : 0 ≤ κ * b := mul_nonneg hκ0 hb
  have hkb : κ * b ≤ z₂ := (mul_le_mul hκ2 hbbb hb hκ₂0).trans hz2
  have s1 : shc (κ * a) ≤ S₁ := (shc_mono hkp0 hkp).trans hS1
  have s2 : shc (2 * (κ * a)) ≤ S₂ := (shc_mono (by linarith) (by linarith)).trans hS2
  have s3 : shc (κ * b) ≤ S₃ := (shc_mono hkb0 hkb).trans hS3
  have p1 := shc_pos (κ * a)
  have p2 := shc_pos (2 * (κ * a))
  have p3 := shc_pos (κ * b)
  have hz₁0 : 0 ≤ z₁ := hkp0.trans hkp
  have hh1 : (shc (2 * (κ * a)) + shc (κ * a)) / 2 ≤ (S₂ + S₁) / 2 := by linarith
  have hh0 : 0 ≤ (shc (2 * (κ * a)) + shc (κ * a)) / 2 := by linarith
  have hh2 : shc (κ * b) ^ 2 ≤ S₃ ^ 2 := pow_le_pow_left₀ p3.le s3 2
  have hh3 : (κ * a) * ((shc (2 * (κ * a)) + shc (κ * a)) / 2) ≤ z₁ * ((S₂ + S₁) / 2) :=
    mul_le_mul hkp hh1 hh0 hz₁0
  have hnum : (κ * a) * ((shc (2 * (κ * a)) + shc (κ * a)) / 2) * shc (κ * b) ^ 2 ≤
      z₁ * ((S₂ + S₁) / 2) * S₃ ^ 2 :=
    mul_le_mul hh3 hh2 (sq_nonneg _) (mul_nonneg hz₁0 (hh0.trans hh1))
  have hA0 : 0 ≤ (κ * a) * ((shc (2 * (κ * a)) + shc (κ * a)) / 2) * shc (κ * b) ^ 2 :=
    mul_nonneg (mul_nonneg hkp0 hh0) (sq_nonneg _)
  have hπ : (31415 / 10000 : ℝ) ≤ Real.pi := by
    have h := Real.pi_gt_d4
    linarith
  have hd1 : (1 + κ₁ ^ 2 / 8) ^ 2 ≤ (1 + κ ^ 2 / 8) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hDen1 : 0 < 20 * (31415 / 10000 : ℝ) * (1 + κ₁ ^ 2 / 8) ^ 2 := by positivity
  have hDen : 0 < 20 * Real.pi * (1 + κ ^ 2 / 8) ^ 2 := by
    have h := Real.pi_pos
    positivity
  have hden : 20 * (31415 / 10000 : ℝ) * (1 + κ₁ ^ 2 / 8) ^ 2 ≤
      20 * Real.pi * (1 + κ ^ 2 / 8) ^ 2 :=
    mul_le_mul (by linarith) hd1 (by positivity) (by linarith [Real.pi_pos])
  have hX : (κ * a) * ((shc (2 * (κ * a)) + shc (κ * a)) / 2) * shc (κ * b) ^ 2 *
        (1 / (20 * Real.pi)) / (1 + κ ^ 2 / 8) ^ 2 ≤
      z₁ * ((S₂ + S₁) / 2) * S₃ ^ 2 / (20 * (31415 / 10000) * (1 + κ₁ ^ 2 / 8) ^ 2) := by
    rw [mul_one_div, div_div, div_le_div_iff₀ hDen hDen1]
    calc (κ * a) * ((shc (2 * (κ * a)) + shc (κ * a)) / 2) * shc (κ * b) ^ 2 *
          (20 * (31415 / 10000) * (1 + κ₁ ^ 2 / 8) ^ 2)
        ≤ (κ * a) * ((shc (2 * (κ * a)) + shc (κ * a)) / 2) * shc (κ * b) ^ 2 *
          (20 * Real.pi * (1 + κ ^ 2 / 8) ^ 2) := mul_le_mul_of_nonneg_left hden hA0
      _ ≤ z₁ * ((S₂ + S₁) / 2) * S₃ ^ 2 * (20 * Real.pi * (1 + κ ^ 2 / 8) ^ 2) :=
          mul_le_mul_of_nonneg_right hnum hDen.le
  linarith

/-! ### `shc` at the points of the grid -/

lemma shc_g4 : shc (4 / 10) ≤ 10269 / 10000 := by
  have h := exp_grid 4
  have e : ((4 : ℕ) : ℝ) / 10 = 4 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 4 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g5 : shc (5 / 10) ≤ 5211 / 5000 := by
  have h := exp_grid 5
  have e : ((5 : ℕ) : ℝ) / 10 = 5 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 5 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g6 : shc (6 / 10) ≤ 10611 / 10000 := by
  have h := exp_grid 6
  have e : ((6 : ℕ) : ℝ) / 10 = 6 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 6 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g7 : shc (7 / 10) ≤ 10837 / 10000 := by
  have h := exp_grid 7
  have e : ((7 : ℕ) : ℝ) / 10 = 7 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 7 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g8 : shc (8 / 10) ≤ 5551 / 5000 := by
  have h := exp_grid 8
  have e : ((8 : ℕ) : ℝ) / 10 = 8 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 8 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g9 : shc (9 / 10) ≤ 5703 / 5000 := by
  have h := exp_grid 9
  have e : ((9 : ℕ) : ℝ) / 10 = 9 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 9 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g10 : shc (10 / 10) ≤ 11753 / 10000 := by
  have h := exp_grid 10
  have e : ((10 : ℕ) : ℝ) / 10 = 10 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 10 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g11 : shc (11 / 10) ≤ 12143 / 10000 := by
  have h := exp_grid 11
  have e : ((11 : ℕ) : ℝ) / 10 = 11 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 11 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g12 : shc (12 / 10) ≤ 12579 / 10000 := by
  have h := exp_grid 12
  have e : ((12 : ℕ) : ℝ) / 10 = 12 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 12 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g13 : shc (13 / 10) ≤ 2613 / 2000 := by
  have h := exp_grid 13
  have e : ((13 : ℕ) : ℝ) / 10 = 13 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 13 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g14 : shc (14 / 10) ≤ 13603 / 10000 := by
  have h := exp_grid 14
  have e : ((14 : ℕ) : ℝ) / 10 = 14 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 14 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g15 : shc (15 / 10) ≤ 3549 / 2500 := by
  have h := exp_grid 15
  have e : ((15 : ℕ) : ℝ) / 10 = 15 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 15 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g16 : shc (16 / 10) ≤ 928 / 625 := by
  have h := exp_grid 16
  have e : ((16 : ℕ) : ℝ) / 10 = 16 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 16 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g18 : shc (18 / 10) ≤ 8173 / 5000 := by
  have h := exp_grid 18
  have e : ((18 : ℕ) : ℝ) / 10 = 18 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 18 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g20 : shc (20 / 10) ≤ 3627 / 2000 := by
  have h := exp_grid 20
  have e : ((20 : ℕ) : ℝ) / 10 = 20 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 20 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g22 : shc (22 / 10) ≤ 1013 / 500 := by
  have h := exp_grid 22
  have e : ((22 : ℕ) : ℝ) / 10 = 22 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 22 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g24 : shc (24 / 10) ≤ 2847 / 1250 := by
  have h := exp_grid 24
  have e : ((24 : ℕ) : ℝ) / 10 = 24 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 24 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g26 : shc (26 / 10) ≤ 103 / 40 := by
  have h := exp_grid 26
  have e : ((26 : ℕ) : ℝ) / 10 = 26 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 26 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g30 : shc (30 / 10) ≤ 33393 / 10000 := by
  have h := exp_grid 30
  have e : ((30 : ℕ) : ℝ) / 10 = 30 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 30 / 10) (by norm_num) h).trans ?_
  norm_num

lemma shc_g32 : shc (32 / 10) ≤ 38269 / 10000 := by
  have h := exp_grid 32
  have e : ((32 : ℕ) : ℝ) / 10 = 32 / 10 := by norm_num
  rw [e] at h
  refine (shc_le_of_exp_le (z := 32 / 10) (by norm_num) h).trans ?_
  norm_num

/-! ### The cells -/

lemma cell_0_0 {κ a b v : ℝ} (hκ1 : (0 : ℝ) ≤ κ) (hκ2 : κ ≤ (4 / 5 : ℝ)) (ha1 : (0 : ℝ) ≤ a)
    (ha2 : a ≤ (91 / 100 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (0 : ℝ)) (κ₂ := (4 / 5 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (91 / 100 : ℝ))
      (vb := (1 / 4 : ℝ))
    (bb := (1 : ℝ)) (z₁ := 8 / 10) (z₂ := 8 / 10)
    (S₁ := (5551 / 5000 : ℝ)) (S₂ := (928 / 625 : ℝ)) (S₃ := (5551 / 5000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g8
    (by rw [show (2 : ℝ) * (8 / 10) = 16 / 10 by norm_num]; exact shc_g16) shc_g8
    (by norm_num)

lemma cell_0_1 {κ a b v : ℝ} (hκ1 : (0 : ℝ) ≤ κ) (hκ2 : κ ≤ (4 / 5 : ℝ)) (ha1 : (91 / 100 : ℝ) ≤ a)
    (ha2 : a ≤ (1 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (0 : ℝ)) (κ₂ := (4 / 5 : ℝ)) (a₁ := (91 / 100 : ℝ)) (a₂ := (1 : ℝ))
      (vb := (1 / 4 : ℝ))
    (bb := (4147 / 10000 : ℝ)) (z₁ := 8 / 10) (z₂ := 4 / 10)
    (S₁ := (5551 / 5000 : ℝ)) (S₂ := (928 / 625 : ℝ)) (S₃ := (10269 / 10000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g8
    (by rw [show (2 : ℝ) * (8 / 10) = 16 / 10 by norm_num]; exact shc_g16) shc_g4
    (by norm_num)

lemma strip_0 {κ a b v : ℝ} (hκ1 : (0 : ℝ) ≤ κ) (hκ2 : κ ≤ (4 / 5 : ℝ)) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 := by
  rcases le_total a (91 / 100 : ℝ) with h0 | h0
  · exact cell_0_0 hκ1 hκ2 ha0 h0 hb hab hv0 hvan
  exact cell_0_1 hκ1 hκ2 h0 ha1 hb hab hv0 hvan

lemma cell_1_0 {κ a b v : ℝ} (hκ1 : (4 / 5 : ℝ) ≤ κ) (hκ2 : κ ≤ (11 / 10 : ℝ)) (ha1 : (0 : ℝ) ≤ a)
    (ha2 : a ≤ (63 / 100 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (4 / 5 : ℝ)) (κ₂ := (11 / 10 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (63 / 100 : ℝ))
      (vb := (2437 / 10000 : ℝ))
    (bb := (1 : ℝ)) (z₁ := 7 / 10) (z₂ := 11 / 10)
    (S₁ := (10837 / 10000 : ℝ)) (S₂ := (13603 / 10000 : ℝ)) (S₃ := (12143 / 10000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g7
    (by rw [show (2 : ℝ) * (7 / 10) = 14 / 10 by norm_num]; exact shc_g14) shc_g11
    (by norm_num)

lemma cell_1_1 {κ a b v : ℝ} (hκ1 : (4 / 5 : ℝ) ≤ κ) (hκ2 : κ ≤ (11 / 10 : ℝ))
    (ha1 : (63 / 100 : ℝ) ≤ a)
    (ha2 : a ≤ (93 / 100 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (4 / 5 : ℝ)) (κ₂ := (11 / 10 : ℝ)) (a₁ := (63 / 100 : ℝ)) (a₂ := (93 / 100 : ℝ))
      (vb := (2437 / 10000 : ℝ))
    (bb := (3883 / 5000 : ℝ)) (z₁ := 11 / 10) (z₂ := 9 / 10)
    (S₁ := (12143 / 10000 : ℝ)) (S₂ := (1013 / 500 : ℝ)) (S₃ := (5703 / 5000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g11
    (by rw [show (2 : ℝ) * (11 / 10) = 22 / 10 by norm_num]; exact shc_g22) shc_g9
    (by norm_num)

lemma cell_1_2 {κ a b v : ℝ} (hκ1 : (4 / 5 : ℝ) ≤ κ) (hκ2 : κ ≤ (11 / 10 : ℝ))
    (ha1 : (93 / 100 : ℝ) ≤ a)
    (ha2 : a ≤ (1 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (4 / 5 : ℝ)) (κ₂ := (11 / 10 : ℝ)) (a₁ := (93 / 100 : ℝ)) (a₂ := (1 : ℝ))
      (vb := (2437 / 10000 : ℝ))
    (bb := (919 / 2500 : ℝ)) (z₁ := 11 / 10) (z₂ := 5 / 10)
    (S₁ := (12143 / 10000 : ℝ)) (S₂ := (1013 / 500 : ℝ)) (S₃ := (5211 / 5000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g11
    (by rw [show (2 : ℝ) * (11 / 10) = 22 / 10 by norm_num]; exact shc_g22) shc_g5
    (by norm_num)

lemma strip_1 {κ a b v : ℝ} (hκ1 : (4 / 5 : ℝ) ≤ κ) (hκ2 : κ ≤ (11 / 10 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 := by
  rcases le_total a (63 / 100 : ℝ) with h0 | h0
  · exact cell_1_0 hκ1 hκ2 ha0 h0 hb hab hv0 hvan
  rcases le_total a (93 / 100 : ℝ) with h1 | h1
  · exact cell_1_1 hκ1 hκ2 h0 h1 hb hab hv0 hvan
  exact cell_1_2 hκ1 hκ2 h1 ha1 hb hab hv0 hvan

lemma cell_2_0 {κ a b v : ℝ} (hκ1 : (11 / 10 : ℝ) ≤ κ) (hκ2 : κ ≤ (13 / 10 : ℝ)) (ha1 : (0 : ℝ) ≤ a)
    (ha2 : a ≤ (13 / 25 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (11 / 10 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (13 / 25 : ℝ))
      (vb := (1193 / 5000 : ℝ))
    (bb := (1 : ℝ)) (z₁ := 7 / 10) (z₂ := 13 / 10)
    (S₁ := (10837 / 10000 : ℝ)) (S₂ := (13603 / 10000 : ℝ)) (S₃ := (2613 / 2000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g7
    (by rw [show (2 : ℝ) * (7 / 10) = 14 / 10 by norm_num]; exact shc_g14) shc_g13
    (by norm_num)

lemma cell_2_1 {κ a b v : ℝ} (hκ1 : (11 / 10 : ℝ) ≤ κ) (hκ2 : κ ≤ (13 / 10 : ℝ))
    (ha1 : (13 / 25 : ℝ) ≤ a)
    (ha2 : a ≤ (69 / 100 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (11 / 10 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (13 / 25 : ℝ)) (a₂ := (69 / 100 : ℝ))
      (vb := (1193 / 5000 : ℝ))
    (bb := (4271 / 5000 : ℝ)) (z₁ := 9 / 10) (z₂ := 12 / 10)
    (S₁ := (5703 / 5000 : ℝ)) (S₂ := (8173 / 5000 : ℝ)) (S₃ := (12579 / 10000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g9
    (by rw [show (2 : ℝ) * (9 / 10) = 18 / 10 by norm_num]; exact shc_g18) shc_g12
    (by norm_num)

lemma cell_2_2 {κ a b v : ℝ} (hκ1 : (11 / 10 : ℝ) ≤ κ) (hκ2 : κ ≤ (13 / 10 : ℝ))
    (ha1 : (69 / 100 : ℝ) ≤ a)
    (ha2 : a ≤ (9 / 10 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (11 / 10 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (69 / 100 : ℝ)) (a₂ := (9 / 10 : ℝ))
      (vb := (1193 / 5000 : ℝ))
    (bb := (7239 / 10000 : ℝ)) (z₁ := 12 / 10) (z₂ := 10 / 10)
    (S₁ := (12579 / 10000 : ℝ)) (S₂ := (2847 / 1250 : ℝ)) (S₃ := (11753 / 10000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g12
    (by rw [show (2 : ℝ) * (12 / 10) = 24 / 10 by norm_num]; exact shc_g24) shc_g10
    (by norm_num)

lemma cell_2_3 {κ a b v : ℝ} (hκ1 : (11 / 10 : ℝ) ≤ κ) (hκ2 : κ ≤ (13 / 10 : ℝ))
    (ha1 : (9 / 10 : ℝ) ≤ a)
    (ha2 : a ≤ (1 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (11 / 10 : ℝ)) (κ₂ := (13 / 10 : ℝ)) (a₁ := (9 / 10 : ℝ)) (a₂ := (1 : ℝ))
      (vb := (1193 / 5000 : ℝ))
    (bb := (4359 / 10000 : ℝ)) (z₁ := 13 / 10) (z₂ := 6 / 10)
    (S₁ := (2613 / 2000 : ℝ)) (S₂ := (103 / 40 : ℝ)) (S₃ := (10611 / 10000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g13
    (by rw [show (2 : ℝ) * (13 / 10) = 26 / 10 by norm_num]; exact shc_g26) shc_g6
    (by norm_num)

lemma strip_2 {κ a b v : ℝ} (hκ1 : (11 / 10 : ℝ) ≤ κ) (hκ2 : κ ≤ (13 / 10 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 := by
  rcases le_total a (13 / 25 : ℝ) with h0 | h0
  · exact cell_2_0 hκ1 hκ2 ha0 h0 hb hab hv0 hvan
  rcases le_total a (69 / 100 : ℝ) with h1 | h1
  · exact cell_2_1 hκ1 hκ2 h0 h1 hb hab hv0 hvan
  rcases le_total a (9 / 10 : ℝ) with h2 | h2
  · exact cell_2_2 hκ1 hκ2 h1 h2 hb hab hv0 hvan
  exact cell_2_3 hκ1 hκ2 h2 ha1 hb hab hv0 hvan

lemma cell_3_0 {κ a b v : ℝ} (hκ1 : (13 / 10 : ℝ) ≤ κ) (hκ2 : κ ≤ (29 / 20 : ℝ)) (ha1 : (0 : ℝ) ≤ a)
    (ha2 : a ≤ (23 / 50 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (13 / 10 : ℝ)) (κ₂ := (29 / 20 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (23 / 50 : ℝ))
      (vb := (1173 / 5000 : ℝ))
    (bb := (1 : ℝ)) (z₁ := 7 / 10) (z₂ := 15 / 10)
    (S₁ := (10837 / 10000 : ℝ)) (S₂ := (13603 / 10000 : ℝ)) (S₃ := (3549 / 2500 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g7
    (by rw [show (2 : ℝ) * (7 / 10) = 14 / 10 by norm_num]; exact shc_g14) shc_g15
    (by norm_num)

lemma cell_3_1 {κ a b v : ℝ} (hκ1 : (13 / 10 : ℝ) ≤ κ) (hκ2 : κ ≤ (29 / 20 : ℝ))
    (ha1 : (23 / 50 : ℝ) ≤ a)
    (ha2 : a ≤ (3 / 5 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (13 / 10 : ℝ)) (κ₂ := (29 / 20 : ℝ)) (a₁ := (23 / 50 : ℝ)) (a₂ := (3 / 5 : ℝ))
      (vb := (1173 / 5000 : ℝ))
    (bb := (111 / 125 : ℝ)) (z₁ := 9 / 10) (z₂ := 13 / 10)
    (S₁ := (5703 / 5000 : ℝ)) (S₂ := (8173 / 5000 : ℝ)) (S₃ := (2613 / 2000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g9
    (by rw [show (2 : ℝ) * (9 / 10) = 18 / 10 by norm_num]; exact shc_g18) shc_g13
    (by norm_num)

lemma cell_3_2 {κ a b v : ℝ} (hκ1 : (13 / 10 : ℝ) ≤ κ) (hκ2 : κ ≤ (29 / 20 : ℝ))
    (ha1 : (3 / 5 : ℝ) ≤ a)
    (ha2 : a ≤ (7 / 10 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (13 / 10 : ℝ)) (κ₂ := (29 / 20 : ℝ)) (a₁ := (3 / 5 : ℝ)) (a₂ := (7 / 10 : ℝ))
      (vb := (1173 / 5000 : ℝ))
    (bb := (8001 / 10000 : ℝ)) (z₁ := 11 / 10) (z₂ := 12 / 10)
    (S₁ := (12143 / 10000 : ℝ)) (S₂ := (1013 / 500 : ℝ)) (S₃ := (12579 / 10000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g11
    (by rw [show (2 : ℝ) * (11 / 10) = 22 / 10 by norm_num]; exact shc_g22) shc_g12
    (by norm_num)

lemma cell_3_3 {κ a b v : ℝ} (hκ1 : (13 / 10 : ℝ) ≤ κ) (hκ2 : κ ≤ (29 / 20 : ℝ))
    (ha1 : (7 / 10 : ℝ) ≤ a)
    (ha2 : a ≤ (41 / 50 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (13 / 10 : ℝ)) (κ₂ := (29 / 20 : ℝ)) (a₁ := (7 / 10 : ℝ)) (a₂ := (41 / 50 : ℝ))
      (vb := (1173 / 5000 : ℝ))
    (bb := (3571 / 5000 : ℝ)) (z₁ := 12 / 10) (z₂ := 11 / 10)
    (S₁ := (12579 / 10000 : ℝ)) (S₂ := (2847 / 1250 : ℝ)) (S₃ := (12143 / 10000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g12
    (by rw [show (2 : ℝ) * (12 / 10) = 24 / 10 by norm_num]; exact shc_g24) shc_g11
    (by norm_num)

lemma cell_3_4 {κ a b v : ℝ} (hκ1 : (13 / 10 : ℝ) ≤ κ) (hκ2 : κ ≤ (29 / 20 : ℝ))
    (ha1 : (41 / 50 : ℝ) ≤ a)
    (ha2 : a ≤ (1 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (13 / 10 : ℝ)) (κ₂ := (29 / 20 : ℝ)) (a₁ := (41 / 50 : ℝ)) (a₂ := (1 : ℝ))
      (vb := (1173 / 5000 : ℝ))
    (bb := (1431 / 2500 : ℝ)) (z₁ := 15 / 10) (z₂ := 9 / 10)
    (S₁ := (3549 / 2500 : ℝ)) (S₂ := (33393 / 10000 : ℝ)) (S₃ := (5703 / 5000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g15
    (by rw [show (2 : ℝ) * (15 / 10) = 30 / 10 by norm_num]; exact shc_g30) shc_g9
    (by norm_num)

lemma strip_3 {κ a b v : ℝ} (hκ1 : (13 / 10 : ℝ) ≤ κ) (hκ2 : κ ≤ (29 / 20 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 := by
  rcases le_total a (23 / 50 : ℝ) with h0 | h0
  · exact cell_3_0 hκ1 hκ2 ha0 h0 hb hab hv0 hvan
  rcases le_total a (3 / 5 : ℝ) with h1 | h1
  · exact cell_3_1 hκ1 hκ2 h0 h1 hb hab hv0 hvan
  rcases le_total a (7 / 10 : ℝ) with h2 | h2
  · exact cell_3_2 hκ1 hκ2 h1 h2 hb hab hv0 hvan
  rcases le_total a (41 / 50 : ℝ) with h3 | h3
  · exact cell_3_3 hκ1 hκ2 h2 h3 hb hab hv0 hvan
  exact cell_3_4 hκ1 hκ2 h3 ha1 hb hab hv0 hvan

lemma cell_4_0 {κ a b v : ℝ} (hκ1 : (29 / 20 : ℝ) ≤ κ) (hκ2 : κ ≤ (39 / 25 : ℝ)) (ha1 : (0 : ℝ) ≤ a)
    (ha2 : a ≤ (43 / 100 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (29 / 20 : ℝ)) (κ₂ := (39 / 25 : ℝ)) (a₁ := (0 : ℝ)) (a₂ := (43 / 100 : ℝ))
      (vb := (2313 / 10000 : ℝ))
    (bb := (1 : ℝ)) (z₁ := 7 / 10) (z₂ := 16 / 10)
    (S₁ := (10837 / 10000 : ℝ)) (S₂ := (13603 / 10000 : ℝ)) (S₃ := (928 / 625 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g7
    (by rw [show (2 : ℝ) * (7 / 10) = 14 / 10 by norm_num]; exact shc_g14) shc_g16
    (by norm_num)

lemma cell_4_1 {κ a b v : ℝ} (hκ1 : (29 / 20 : ℝ) ≤ κ) (hκ2 : κ ≤ (39 / 25 : ℝ))
    (ha1 : (43 / 100 : ℝ) ≤ a)
    (ha2 : a ≤ (13 / 25 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (29 / 20 : ℝ)) (κ₂ := (39 / 25 : ℝ)) (a₁ := (43 / 100 : ℝ)) (a₂ := (13 / 25 : ℝ))
      (vb := (2313 / 10000 : ℝ))
    (bb := (9029 / 10000 : ℝ)) (z₁ := 9 / 10) (z₂ := 15 / 10)
    (S₁ := (5703 / 5000 : ℝ)) (S₂ := (8173 / 5000 : ℝ)) (S₃ := (3549 / 2500 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g9
    (by rw [show (2 : ℝ) * (9 / 10) = 18 / 10 by norm_num]; exact shc_g18) shc_g15
    (by norm_num)

lemma cell_4_2 {κ a b v : ℝ} (hκ1 : (29 / 20 : ℝ) ≤ κ) (hκ2 : κ ≤ (39 / 25 : ℝ))
    (ha1 : (13 / 25 : ℝ) ≤ a)
    (ha2 : a ≤ (59 / 100 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (29 / 20 : ℝ)) (κ₂ := (39 / 25 : ℝ)) (a₁ := (13 / 25 : ℝ)) (a₂ := (59 / 100 : ℝ))
      (vb := (2313 / 10000 : ℝ))
    (bb := (4271 / 5000 : ℝ)) (z₁ := 10 / 10) (z₂ := 14 / 10)
    (S₁ := (11753 / 10000 : ℝ)) (S₂ := (3627 / 2000 : ℝ)) (S₃ := (13603 / 10000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g10
    (by rw [show (2 : ℝ) * (10 / 10) = 20 / 10 by norm_num]; exact shc_g20) shc_g14
    (by norm_num)

lemma cell_4_3 {κ a b v : ℝ} (hκ1 : (29 / 20 : ℝ) ≤ κ) (hκ2 : κ ≤ (39 / 25 : ℝ))
    (ha1 : (59 / 100 : ℝ) ≤ a)
    (ha2 : a ≤ (13 / 20 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (29 / 20 : ℝ)) (κ₂ := (39 / 25 : ℝ)) (a₁ := (59 / 100 : ℝ)) (a₂ := (13 / 20 : ℝ))
      (vb := (2313 / 10000 : ℝ))
    (bb := (323 / 400 : ℝ)) (z₁ := 11 / 10) (z₂ := 13 / 10)
    (S₁ := (12143 / 10000 : ℝ)) (S₂ := (1013 / 500 : ℝ)) (S₃ := (2613 / 2000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g11
    (by rw [show (2 : ℝ) * (11 / 10) = 22 / 10 by norm_num]; exact shc_g22) shc_g13
    (by norm_num)

lemma cell_4_4 {κ a b v : ℝ} (hκ1 : (29 / 20 : ℝ) ≤ κ) (hκ2 : κ ≤ (39 / 25 : ℝ))
    (ha1 : (13 / 20 : ℝ) ≤ a)
    (ha2 : a ≤ (73 / 100 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (29 / 20 : ℝ)) (κ₂ := (39 / 25 : ℝ)) (a₁ := (13 / 20 : ℝ)) (a₂ := (73 / 100 : ℝ))
      (vb := (2313 / 10000 : ℝ))
    (bb := (19 / 25 : ℝ)) (z₁ := 12 / 10) (z₂ := 12 / 10)
    (S₁ := (12579 / 10000 : ℝ)) (S₂ := (2847 / 1250 : ℝ)) (S₃ := (12579 / 10000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g12
    (by rw [show (2 : ℝ) * (12 / 10) = 24 / 10 by norm_num]; exact shc_g24) shc_g12
    (by norm_num)

lemma cell_4_5 {κ a b v : ℝ} (hκ1 : (29 / 20 : ℝ) ≤ κ) (hκ2 : κ ≤ (39 / 25 : ℝ))
    (ha1 : (73 / 100 : ℝ) ≤ a)
    (ha2 : a ≤ (83 / 100 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (29 / 20 : ℝ)) (κ₂ := (39 / 25 : ℝ)) (a₁ := (73 / 100 : ℝ)) (a₂ := (83 / 100 : ℝ))
      (vb := (2313 / 10000 : ℝ))
    (bb := (1367 / 2000 : ℝ)) (z₁ := 13 / 10) (z₂ := 11 / 10)
    (S₁ := (2613 / 2000 : ℝ)) (S₂ := (103 / 40 : ℝ)) (S₃ := (12143 / 10000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g13
    (by rw [show (2 : ℝ) * (13 / 10) = 26 / 10 by norm_num]; exact shc_g26) shc_g11
    (by norm_num)

lemma cell_4_6 {κ a b v : ℝ} (hκ1 : (29 / 20 : ℝ) ≤ κ) (hκ2 : κ ≤ (39 / 25 : ℝ))
    (ha1 : (83 / 100 : ℝ) ≤ a)
    (ha2 : a ≤ (24 / 25 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (29 / 20 : ℝ)) (κ₂ := (39 / 25 : ℝ)) (a₁ := (83 / 100 : ℝ)) (a₂ := (24 / 25 : ℝ))
      (vb := (2313 / 10000 : ℝ))
    (bb := (2789 / 5000 : ℝ)) (z₁ := 15 / 10) (z₂ := 9 / 10)
    (S₁ := (3549 / 2500 : ℝ)) (S₂ := (33393 / 10000 : ℝ)) (S₃ := (5703 / 5000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g15
    (by rw [show (2 : ℝ) * (15 / 10) = 30 / 10 by norm_num]; exact shc_g30) shc_g9
    (by norm_num)

lemma cell_4_7 {κ a b v : ℝ} (hκ1 : (29 / 20 : ℝ) ≤ κ) (hκ2 : κ ≤ (39 / 25 : ℝ))
    (ha1 : (24 / 25 : ℝ) ≤ a)
    (ha2 : a ≤ (1 : ℝ)) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 :=
  cell (κ₁ := (29 / 20 : ℝ)) (κ₂ := (39 / 25 : ℝ)) (a₁ := (24 / 25 : ℝ)) (a₂ := (1 : ℝ))
      (vb := (2313 / 10000 : ℝ))
    (bb := (7 / 25 : ℝ)) (z₁ := 16 / 10) (z₂ := 5 / 10)
    (S₁ := (928 / 625 : ℝ)) (S₂ := (38269 / 10000 : ℝ)) (S₃ := (5211 / 5000 : ℝ))
    (by norm_num) hκ1 hκ2 (by norm_num) ha1 ha2 hb hab hv0 hvan (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) shc_g16
    (by rw [show (2 : ℝ) * (16 / 10) = 32 / 10 by norm_num]; exact shc_g32) shc_g5
    (by norm_num)

lemma strip_4 {κ a b v : ℝ} (hκ1 : (29 / 20 : ℝ) ≤ κ) (hκ2 : κ ≤ (39 / 25 : ℝ)) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v)
    (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) : Tfun κ a b v ≤ 307 / 1000 := by
  rcases le_total a (43 / 100 : ℝ) with h0 | h0
  · exact cell_4_0 hκ1 hκ2 ha0 h0 hb hab hv0 hvan
  rcases le_total a (13 / 25 : ℝ) with h1 | h1
  · exact cell_4_1 hκ1 hκ2 h0 h1 hb hab hv0 hvan
  rcases le_total a (59 / 100 : ℝ) with h2 | h2
  · exact cell_4_2 hκ1 hκ2 h1 h2 hb hab hv0 hvan
  rcases le_total a (13 / 20 : ℝ) with h3 | h3
  · exact cell_4_3 hκ1 hκ2 h2 h3 hb hab hv0 hvan
  rcases le_total a (73 / 100 : ℝ) with h4 | h4
  · exact cell_4_4 hκ1 hκ2 h3 h4 hb hab hv0 hvan
  rcases le_total a (83 / 100 : ℝ) with h5 | h5
  · exact cell_4_5 hκ1 hκ2 h4 h5 hb hab hv0 hvan
  rcases le_total a (24 / 25 : ℝ) with h6 | h6
  · exact cell_4_6 hκ1 hκ2 h5 h6 hb hab hv0 hvan
  exact cell_4_7 hκ1 hκ2 h6 ha1 hb hab hv0 hvan

/-- **The numerical inequality.** -/
theorem num_bound {κ a b v : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 156 / 100) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ 2 + b ^ 2 = 1) (hv0 : 0 < v) (hvan : 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1) :
    Tfun κ a b v ≤ 307 / 1000 := by
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b]
  rcases le_total κ (4 / 5 : ℝ) with g0 | g0
  · exact strip_0 hκ0 g0 ha ha1 hb hab hv0 hvan
  rcases le_total κ (11 / 10 : ℝ) with g1 | g1
  · exact strip_1 g0 g1 ha ha1 hb hab hv0 hvan
  rcases le_total κ (13 / 10 : ℝ) with g2 | g2
  · exact strip_2 g1 g2 ha ha1 hb hab hv0 hvan
  rcases le_total κ (29 / 20 : ℝ) with g3 | g3
  · exact strip_3 g2 g3 ha ha1 hb hab hv0 hvan
  exact strip_4 g3 (le_trans hκ (by norm_num)) ha ha1 hb hab hv0 hvan

end Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D
