/-
  Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
  The cell lemmas of the numerical inequality of the one-link response with its first part
  kept exactly, and rational bounds of `shc` at the points `m/20` that the table uses.
  `Tfun3 κ a b v = (v + a b³ κ² v² - (κ² v² - 1 + 4 v) c) + (κ a) (shc (2 κ a) + shc (κ a)) / 2 ·
  shc (κ b)² / (20 π) / (1 + κ²/8)²`, `c = a (a - (3/2) b (a² - b²))`.
-/
import Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D
import Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D

set_option linter.style.header false

/-!
# The cell lemmas of the one-link response of SU(2), anisotropy term kept

## What it binds
Root 482's `shc`, `shc_mono`, `shc_pos`; `shc_le_of_exp_le` and the proof of `cell` of
`Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D`; `ab_cube_le` of
`Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D`; Mathlib's Taylor bound
`Real.exp_bound'` and `Real.pi_gt_d4` (`3.1415 < π`).

## The statement it supplies
`cellA`, `cellB` and the bounds `shc_h…` are applied on every cell of the table of
`Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D`.

## What it proves
* `Tfun3`, `Adm3`: the function above, and the constraints `b ≥ 0`, `a² + b² = 1`,
  `0 < v ≤ 1/4`, `1 ≤ (κ² + 4) v² + 3 v`, `(2/3) κ² v² + 4 v ≤ 1` as one proposition.
* `exp_twentieth`, `exp_grid20`: `exp (1/20) ≤ 1051272/1000000`, so
  `exp (m/20) ≤ (1051272/1000000)^m`.
* `xterm_le`: on a cell `κ₁ ≤ κ ≤ κ₂`, `0 ≤ a ≤ a₂`, `0 ≤ b ≤ bb` the term of the arc excess is
  at most `z₁ (S₂ + S₁) / 2 · S₃² / (20 · (31415/10000) · (1 + κ₁²/8)²)` for `z₁ ≥ κ₂ a₂`,
  `z₂ ≥ κ₂ bb` and bounds `S₁`, `S₂`, `S₃` of `shc z₁`, `shc (2 z₁)`, `shc z₂`.
* `cellA`: on a cell, with `(κ₂² + 4) vl² + 3 vl ≤ 1` (so `v ≥ vl`), `vb > 0`,
  `(2/3) κ₁² vb² + 4 vb ≥ 1` (so `v ≤ vb`) and `bb ≥ 0`, `bb² ≥ 1 - a₁²` (so `b ≤ bb`): the
  first part is at most `P + v (1 - 4 P)`, `P = a₂ bb³`, so `Tfun3` is at most the larger of
  its values at `vl` and `vb` plus the bound of `xterm_le`.
* `cellB`: on a cell, with `vl > 0` and `bb` as above, `bl ≥ 0`, `bl² ≤ 1 - a₂²` (so `b ≥ bl`),
  `a₁² + (3/2) a₁ bl - 3 a₂³ bb ≥ 1/4` and `κ₁² vl² + 4 vl - 1 ≥ 0`: the first part is at most
  `vl + κ₁² vl² P - (κ₁² vl² + 4 vl - 1) (a₁² + (3/2) a₁ bl - 3 a₂³ bb)`.
* `shc_h5` to `shc_h70`: rational bounds of `shc` at 47 points `m/20`.

## The domain of the theorems
Real numbers.
-/

set_option autoImplicit false

namespace Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D (shc_le_of_exp_le)
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D (ab_cube_le)

/-- The bound of the one-link response with its first part kept exactly, as a function of the
norm of the tilt `κ`, the cosine and sine `a`, `b` of its angle to the test direction, and the
transverse variance `v`. -/
noncomputable def Tfun3 (κ a b v : ℝ) : ℝ :=
  (v + a * b ^ 3 * κ ^ 2 * v ^ 2 -
      (κ ^ 2 * v ^ 2 - 1 + 4 * v) * (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2)))) +
    (κ * a) * ((shc (2 * (κ * a)) + shc (κ * a)) / 2) * shc (κ * b) ^ 2 *
      (1 / (20 * Real.pi)) / (1 + κ ^ 2 / 8) ^ 2

/-- The constraints of `frame_bound_kept` on `(κ, a, b, v)` other than the ranges of `κ`, `a`. -/
def Adm3 (κ a b v : ℝ) : Prop :=
  0 ≤ b ∧ a ^ 2 + b ^ 2 = 1 ∧ 0 < v ∧ v ≤ 1 / 4 ∧ 1 ≤ (κ ^ 2 + 4) * v ^ 2 + 3 * v ∧
    2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1

lemma exp_twentieth : Real.exp (1 / 20) ≤ 1051272 / 1000000 := by
  have h := Real.exp_bound' (x := 1 / 20) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_grid20 (m : ℕ) : Real.exp ((m : ℝ) / 20) ≤ (1051272 / 1000000) ^ m := by
  have h : Real.exp ((m : ℝ) / 20) = Real.exp (1 / 20) ^ m := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_twentieth m

/-- **The term of the arc excess on a cell.** For `κ₁ ≤ κ ≤ κ₂`, `0 ≤ a ≤ a₂`, `0 ≤ b ≤ bb`: each
`shc` is bounded at a point above its argument and the denominator by its value at `κ₁`. -/
lemma xterm_le {κ a b κ₁ κ₂ a₂ bb z₁ z₂ S₁ S₂ S₃ : ℝ}
    (hκ₁0 : 0 ≤ κ₁) (hκ1 : κ₁ ≤ κ) (hκ2 : κ ≤ κ₂) (ha0 : 0 ≤ a) (ha2 : a ≤ a₂)
    (hb : 0 ≤ b) (hbbb : b ≤ bb) (hz1 : κ₂ * a₂ ≤ z₁) (hz2 : κ₂ * bb ≤ z₂)
    (hS1 : shc z₁ ≤ S₁) (hS2 : shc (2 * z₁) ≤ S₂) (hS3 : shc z₂ ≤ S₃) :
    (κ * a) * ((shc (2 * (κ * a)) + shc (κ * a)) / 2) * shc (κ * b) ^ 2 *
        (1 / (20 * Real.pi)) / (1 + κ ^ 2 / 8) ^ 2 ≤
      z₁ * ((S₂ + S₁) / 2) * S₃ ^ 2 / (20 * (31415 / 10000) * (1 + κ₁ ^ 2 / 8) ^ 2) := by
  have hκ0 : 0 ≤ κ := hκ₁0.trans hκ1
  have hκ₂0 : 0 ≤ κ₂ := hκ0.trans hκ2
  have hκsq : κ₁ ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ hκ₁0 hκ1 2
  have hkp0 : 0 ≤ κ * a := mul_nonneg hκ0 ha0
  have hkp : κ * a ≤ z₁ := (mul_le_mul hκ2 ha2 ha0 hκ₂0).trans hz1
  have hkb0 : 0 ≤ κ * b := mul_nonneg hκ0 hb
  have hkb : κ * b ≤ z₂ := (mul_le_mul hκ2 hbbb hb hκ₂0).trans hz2
  have s1 : shc (κ * a) ≤ S₁ := (shc_mono hkp0 hkp).trans hS1
  have s2 : shc (2 * (κ * a)) ≤ S₂ :=
    (shc_mono (by linarith only [hkp0]) (by linarith only [hkp])).trans hS2
  have s3 : shc (κ * b) ≤ S₃ := (shc_mono hkb0 hkb).trans hS3
  have p1 := shc_pos (κ * a)
  have p2 := shc_pos (2 * (κ * a))
  have p3 := shc_pos (κ * b)
  have hz₁0 : 0 ≤ z₁ := hkp0.trans hkp
  have hh1 : (shc (2 * (κ * a)) + shc (κ * a)) / 2 ≤ (S₂ + S₁) / 2 := by
    linarith only [s1, s2]
  have hh0 : 0 ≤ (shc (2 * (κ * a)) + shc (κ * a)) / 2 := by linarith only [p1, p2]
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
    linarith only [h]
  have hd1 : (1 + κ₁ ^ 2 / 8) ^ 2 ≤ (1 + κ ^ 2 / 8) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hκsq]) 2
  have hDen1 : 0 < 20 * (31415 / 10000 : ℝ) * (1 + κ₁ ^ 2 / 8) ^ 2 := by positivity
  have hDen : 0 < 20 * Real.pi * (1 + κ ^ 2 / 8) ^ 2 := by
    have h := Real.pi_pos
    positivity
  have hden : 20 * (31415 / 10000 : ℝ) * (1 + κ₁ ^ 2 / 8) ^ 2 ≤
      20 * Real.pi * (1 + κ ^ 2 / 8) ^ 2 :=
    mul_le_mul (by linarith only [hπ]) hd1 (by positivity) (by linarith only [Real.pi_pos])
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
  exact hX

/-- **The cell lemma, first kind.** The term of `δ = κ² v² - 1 + 4 v ≥ 0` is left out: the first
part is at most `a b³ + v (1 - 4 a b³) ≤ P + v (1 - 4 P)`, `P = a₂ bb³`, linear in `v`, so at
most its value at `vl` or at `vb`. -/
lemma cellA {κ a b v κ₁ κ₂ a₁ a₂ vl vb bb z₁ z₂ S₁ S₂ S₃ k : ℝ}
    (hκ₁0 : 0 ≤ κ₁) (hκ1 : κ₁ ≤ κ) (hκ2 : κ ≤ κ₂) (ha₁0 : 0 ≤ a₁) (ha1 : a₁ ≤ a) (ha2 : a ≤ a₂)
    (h : Adm3 κ a b v)
    (hvl : (κ₂ ^ 2 + 4) * vl ^ 2 + 3 * vl ≤ 1)
    (hvb : 1 ≤ 2 / 3 * κ₁ ^ 2 * vb ^ 2 + 4 * vb) (hvb0 : 0 < vb)
    (hbb : 1 - a₁ ^ 2 ≤ bb ^ 2) (hbb0 : 0 ≤ bb)
    (hz1 : κ₂ * a₂ ≤ z₁) (hz2 : κ₂ * bb ≤ z₂)
    (hS1 : shc z₁ ≤ S₁) (hS2 : shc (2 * z₁) ≤ S₂) (hS3 : shc z₂ ≤ S₃)
    (hfinl : a₂ * bb ^ 3 + vl * (1 - 4 * (a₂ * bb ^ 3)) +
      z₁ * ((S₂ + S₁) / 2) * S₃ ^ 2 / (20 * (31415 / 10000) * (1 + κ₁ ^ 2 / 8) ^ 2) ≤ k)
    (hfinu : a₂ * bb ^ 3 + vb * (1 - 4 * (a₂ * bb ^ 3)) +
      z₁ * ((S₂ + S₁) / 2) * S₃ ^ 2 / (20 * (31415 / 10000) * (1 + κ₁ ^ 2 / 8) ^ 2) ≤ k) :
    Tfun3 κ a b v ≤ k := by
  obtain ⟨hb, hab, hv0, hv4, hvA, hvan⟩ := h
  unfold Tfun3
  have hκ0 : 0 ≤ κ := hκ₁0.trans hκ1
  have ha0 : 0 ≤ a := ha₁0.trans ha1
  have ha₂0 : 0 ≤ a₂ := ha0.trans ha2
  have hκsq : κ₁ ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ hκ₁0 hκ1 2
  have hκsq2 : κ ^ 2 ≤ κ₂ ^ 2 := pow_le_pow_left₀ hκ0 hκ2 2
  have hv : v ≤ vb := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : vb ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hvb0.le hcon.le 2
    have h3 := mul_le_mul hκsq h1 (sq_nonneg vb) (sq_nonneg κ)
    linarith only [h3, hvb, hvan, hcon]
  have hvge : vl ≤ v := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : v ^ 2 ≤ vl ^ 2 := pow_le_pow_left₀ hv0.le hcon.le 2
    have h2 : κ ^ 2 + 4 ≤ κ₂ ^ 2 + 4 := by linarith only [hκsq2]
    have h3 := mul_le_mul h2 h1 (sq_nonneg v) (by positivity)
    linarith only [h3, hvA, hvl, hcon]
  have hbbb : b ≤ bb := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : a₁ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha₁0 ha1 2
    have h2 : bb ^ 2 < b ^ 2 := pow_lt_pow_left₀ hcon hbb0 (by norm_num)
    linarith only [h1, h2, hab, hbb]
  have hP : a * b ^ 3 ≤ a₂ * bb ^ 3 :=
    mul_le_mul ha2 (pow_le_pow_left₀ hb hbbb 3) (pow_nonneg hb 3) ha₂0
  have hcab := ab_cube_le ha0 hb hab
  have hvv : 0 ≤ v * (1 - 4 * v) := mul_nonneg hv0.le (by linarith only [hv4])
  have hδ : 0 ≤ κ ^ 2 * v ^ 2 - 1 + 4 * v := by linarith only [hvA, hvv]
  have hdrop : v + a * b ^ 3 * κ ^ 2 * v ^ 2 -
      (κ ^ 2 * v ^ 2 - 1 + 4 * v) * (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2))) ≤
      a * b ^ 3 + v * (1 - 4 * (a * b ^ 3)) := by
    have h := mul_nonneg hδ (sub_nonneg.mpr hcab)
    have e : v + a * b ^ 3 * κ ^ 2 * v ^ 2 -
        (κ ^ 2 * v ^ 2 - 1 + 4 * v) * (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2))) -
        (a * b ^ 3 + v * (1 - 4 * (a * b ^ 3))) =
        -((κ ^ 2 * v ^ 2 - 1 + 4 * v) *
          (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2)) - a * b ^ 3)) := by ring
    linarith only [h, e]
  have hfirst : a * b ^ 3 + v * (1 - 4 * (a * b ^ 3)) ≤
      a₂ * bb ^ 3 + v * (1 - 4 * (a₂ * bb ^ 3)) := by
    have h := mul_le_mul_of_nonneg_right hP (by linarith only [hv4] : (0 : ℝ) ≤ 1 - 4 * v)
    linarith only [h]
  have hX := xterm_le hκ₁0 hκ1 hκ2 ha0 ha2 hb hbbb hz1 hz2 hS1 hS2 hS3
  rcases le_total 0 (1 - 4 * (a₂ * bb ^ 3)) with hs | hs
  · have h := mul_le_mul_of_nonneg_right hv hs
    linarith only [hdrop, hfirst, h, hX, hfinu]
  · have h := mul_le_mul_of_nonpos_right hvge hs
    linarith only [hdrop, hfirst, h, hX, hfinl]

/-- **The cell lemma, second kind.** Where `c = a (a - (3/2) b (a² - b²)) ≥ 1/4` the first part
`v + a b³ κ² v² - (κ² v² - 1 + 4 v) c` decreases in `v` and in `κ`:
it is at most `vl + κ₁² vl² · a b³ - (κ₁² vl² + 4 vl - 1) c`, and
`c = a² + (3/2) a b - 3 a³ b ≥ a₁² + (3/2) a₁ bl - 3 a₂³ bb`. -/
lemma cellB {κ a b v κ₁ κ₂ a₁ a₂ vl bb bl z₁ z₂ S₁ S₂ S₃ k : ℝ}
    (hκ₁0 : 0 ≤ κ₁) (hκ1 : κ₁ ≤ κ) (hκ2 : κ ≤ κ₂) (ha₁0 : 0 ≤ a₁) (ha1 : a₁ ≤ a) (ha2 : a ≤ a₂)
    (h : Adm3 κ a b v)
    (hvl : (κ₂ ^ 2 + 4) * vl ^ 2 + 3 * vl ≤ 1) (hvl0 : 0 < vl)
    (hbb : 1 - a₁ ^ 2 ≤ bb ^ 2) (hbb0 : 0 ≤ bb)
    (hbl : bl ^ 2 ≤ 1 - a₂ ^ 2) (hbl0 : 0 ≤ bl)
    (hc4 : 1 / 4 ≤ a₁ ^ 2 + 3 / 2 * a₁ * bl - 3 * a₂ ^ 3 * bb)
    (hδl : 0 ≤ κ₁ ^ 2 * vl ^ 2 + 4 * vl - 1)
    (hz1 : κ₂ * a₂ ≤ z₁) (hz2 : κ₂ * bb ≤ z₂)
    (hS1 : shc z₁ ≤ S₁) (hS2 : shc (2 * z₁) ≤ S₂) (hS3 : shc z₂ ≤ S₃)
    (hfin : vl + κ₁ ^ 2 * vl ^ 2 * (a₂ * bb ^ 3) -
        (κ₁ ^ 2 * vl ^ 2 + 4 * vl - 1) * (a₁ ^ 2 + 3 / 2 * a₁ * bl - 3 * a₂ ^ 3 * bb) +
      z₁ * ((S₂ + S₁) / 2) * S₃ ^ 2 / (20 * (31415 / 10000) * (1 + κ₁ ^ 2 / 8) ^ 2) ≤ k) :
    Tfun3 κ a b v ≤ k := by
  obtain ⟨hb, hab, hv0, hv4, hvA, hvan⟩ := h
  unfold Tfun3
  have hκ0 : 0 ≤ κ := hκ₁0.trans hκ1
  have ha0 : 0 ≤ a := ha₁0.trans ha1
  have ha₂0 : 0 ≤ a₂ := ha0.trans ha2
  have hκsq : κ₁ ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ hκ₁0 hκ1 2
  have hκsq2 : κ ^ 2 ≤ κ₂ ^ 2 := pow_le_pow_left₀ hκ0 hκ2 2
  have hvge : vl ≤ v := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : v ^ 2 ≤ vl ^ 2 := pow_le_pow_left₀ hv0.le hcon.le 2
    have h2 : κ ^ 2 + 4 ≤ κ₂ ^ 2 + 4 := by linarith only [hκsq2]
    have h3 := mul_le_mul h2 h1 (sq_nonneg v) (by positivity)
    linarith only [h3, hvA, hvl, hcon]
  have hbbb : b ≤ bb := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : a₁ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha₁0 ha1 2
    have h2 : bb ^ 2 < b ^ 2 := pow_lt_pow_left₀ hcon hbb0 (by norm_num)
    linarith only [h1, h2, hab, hbb]
  have hblb : bl ≤ b := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : a ^ 2 ≤ a₂ ^ 2 := pow_le_pow_left₀ ha0 ha2 2
    have h2 : b ^ 2 < bl ^ 2 := pow_lt_pow_left₀ hcon hb (by norm_num)
    linarith only [h1, h2, hab, hbl]
  have hP : a * b ^ 3 ≤ a₂ * bb ^ 3 :=
    mul_le_mul ha2 (pow_le_pow_left₀ hb hbbb 3) (pow_nonneg hb 3) ha₂0
  have hc_eq : a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2)) = a ^ 2 + 3 / 2 * a * b - 3 * a ^ 3 * b := by
    linear_combination (3 / 2 * a * b) * hab
  have hcab := ab_cube_le ha0 hb hab
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2)) := ⟨_, rfl⟩
  rw [← hcdef] at hc_eq hcab ⊢
  have hclo : a₁ ^ 2 + 3 / 2 * a₁ * bl - 3 * a₂ ^ 3 * bb ≤ c := by
    rw [hc_eq]
    have h1 : a₁ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha₁0 ha1 2
    have h2 : a₁ * bl ≤ a * b := mul_le_mul ha1 hblb hbl0 ha0
    have h3 : a ^ 3 * b ≤ a₂ ^ 3 * bb :=
      mul_le_mul (pow_le_pow_left₀ ha0 ha2 3) hbbb hb (pow_nonneg ha₂0 3)
    linarith only [h1, h2, h3]
  have hc4' : 1 / 4 ≤ c := hc4.trans hclo
  have hvsq : vl ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hvl0.le hvge 2
  have hkv : κ₁ ^ 2 * vl ^ 2 ≤ κ ^ 2 * v ^ 2 := mul_le_mul hκsq hvsq (sq_nonneg _) (sq_nonneg _)
  have h1 := mul_nonneg (sub_nonneg.mpr hvge) (by linarith only [hc4'] : (0 : ℝ) ≤ 4 * c - 1)
  have h2 : 0 ≤ (c - a * b ^ 3) * (κ ^ 2 * v ^ 2 - κ₁ ^ 2 * vl ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hcab) (sub_nonneg.mpr hkv)
  have e : v + a * b ^ 3 * κ ^ 2 * v ^ 2 - (κ ^ 2 * v ^ 2 - 1 + 4 * v) * c -
      (vl + κ₁ ^ 2 * vl ^ 2 * (a * b ^ 3) - (κ₁ ^ 2 * vl ^ 2 + 4 * vl - 1) * c) =
      (v - vl) * (1 - 4 * c) - (c - a * b ^ 3) * (κ ^ 2 * v ^ 2 - κ₁ ^ 2 * vl ^ 2) := by ring
  have h3 : κ₁ ^ 2 * vl ^ 2 * (a * b ^ 3) ≤ κ₁ ^ 2 * vl ^ 2 * (a₂ * bb ^ 3) :=
    mul_le_mul_of_nonneg_left hP (by positivity)
  have h4 : (κ₁ ^ 2 * vl ^ 2 + 4 * vl - 1) * (a₁ ^ 2 + 3 / 2 * a₁ * bl - 3 * a₂ ^ 3 * bb) ≤
      (κ₁ ^ 2 * vl ^ 2 + 4 * vl - 1) * c := mul_le_mul_of_nonneg_left hclo hδl
  have hX := xterm_le hκ₁0 hκ1 hκ2 ha0 ha2 hb hbbb hz1 hz2 hS1 hS2 hS3
  linarith only [e, h1, h2, h3, h4, hX, hfin]

/-! ### `shc` at the points of the grid `m / 20` -/

lemma shc_h5 : shc (5 / 20) ≤ 2021 / 2000 := by
  have h := exp_grid20 5
  rw [show ((5 : ℕ) : ℝ) / 20 = 5 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 5 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h8 : shc (8 / 20) ≤ 10269 / 10000 := by
  have h := exp_grid20 8
  rw [show ((8 : ℕ) : ℝ) / 20 = 8 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 8 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h9 : shc (9 / 20) ≤ 5171 / 5000 := by
  have h := exp_grid20 9
  rw [show ((9 : ℕ) : ℝ) / 20 = 9 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 9 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h10 : shc (10 / 20) ≤ 10423 / 10000 := by
  have h := exp_grid20 10
  rw [show ((10 : ℕ) : ℝ) / 20 = 10 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 10 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h11 : shc (11 / 20) ≤ 10513 / 10000 := by
  have h := exp_grid20 11
  rw [show ((11 : ℕ) : ℝ) / 20 = 11 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 11 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h12 : shc (12 / 20) ≤ 2653 / 2500 := by
  have h := exp_grid20 12
  rw [show ((12 : ℕ) : ℝ) / 20 = 12 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 12 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h13 : shc (13 / 20) ≤ 134 / 125 := by
  have h := exp_grid20 13
  rw [show ((13 : ℕ) : ℝ) / 20 = 13 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 13 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h14 : shc (14 / 20) ≤ 5419 / 5000 := by
  have h := exp_grid20 14
  rw [show ((14 : ℕ) : ℝ) / 20 = 14 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 14 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h15 : shc (15 / 20) ≤ 2193 / 2000 := by
  have h := exp_grid20 15
  rw [show ((15 : ℕ) : ℝ) / 20 = 15 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 15 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h16 : shc (16 / 20) ≤ 5551 / 5000 := by
  have h := exp_grid20 16
  rw [show ((16 : ℕ) : ℝ) / 20 = 16 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 16 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h17 : shc (17 / 20) ≤ 11249 / 10000 := by
  have h := exp_grid20 17
  rw [show ((17 : ℕ) : ℝ) / 20 = 17 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 17 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h18 : shc (18 / 20) ≤ 5703 / 5000 := by
  have h := exp_grid20 18
  rw [show ((18 : ℕ) : ℝ) / 20 = 18 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 18 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h19 : shc (19 / 20) ≤ 5787 / 5000 := by
  have h := exp_grid20 19
  rw [show ((19 : ℕ) : ℝ) / 20 = 19 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 19 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h20 : shc (20 / 20) ≤ 11753 / 10000 := by
  have h := exp_grid20 20
  rw [show ((20 : ℕ) : ℝ) / 20 = 20 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 20 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h21 : shc (21 / 20) ≤ 5971 / 5000 := by
  have h := exp_grid20 21
  rw [show ((21 : ℕ) : ℝ) / 20 = 21 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 21 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h22 : shc (22 / 20) ≤ 12143 / 10000 := by
  have h := exp_grid20 22
  rw [show ((22 : ℕ) : ℝ) / 20 = 22 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 22 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h23 : shc (23 / 20) ≤ 2471 / 2000 := by
  have h := exp_grid20 23
  rw [show ((23 : ℕ) : ℝ) / 20 = 23 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 23 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h24 : shc (24 / 20) ≤ 629 / 500 := by
  have h := exp_grid20 24
  rw [show ((24 : ℕ) : ℝ) / 20 = 24 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 24 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h25 : shc (25 / 20) ≤ 801 / 625 := by
  have h := exp_grid20 25
  rw [show ((25 : ℕ) : ℝ) / 20 = 25 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 25 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h26 : shc (26 / 20) ≤ 2613 / 2000 := by
  have h := exp_grid20 26
  rw [show ((26 : ℕ) : ℝ) / 20 = 26 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 26 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h27 : shc (27 / 20) ≤ 13327 / 10000 := by
  have h := exp_grid20 27
  rw [show ((27 : ℕ) : ℝ) / 20 = 27 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 27 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h28 : shc (28 / 20) ≤ 13603 / 10000 := by
  have h := exp_grid20 28
  rw [show ((28 : ℕ) : ℝ) / 20 = 28 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 28 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h29 : shc (29 / 20) ≤ 3473 / 2500 := by
  have h := exp_grid20 29
  rw [show ((29 : ℕ) : ℝ) / 20 = 29 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 29 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h30 : shc (30 / 20) ≤ 3549 / 2500 := by
  have h := exp_grid20 30
  rw [show ((30 : ℕ) : ℝ) / 20 = 30 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 30 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h31 : shc (31 / 20) ≤ 2903 / 2000 := by
  have h := exp_grid20 31
  rw [show ((31 : ℕ) : ℝ) / 20 = 31 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 31 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h32 : shc (32 / 20) ≤ 928 / 625 := by
  have h := exp_grid20 32
  rw [show ((32 : ℕ) : ℝ) / 20 = 32 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 32 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h33 : shc (33 / 20) ≤ 7599 / 5000 := by
  have h := exp_grid20 33
  rw [show ((33 : ℕ) : ℝ) / 20 = 33 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 33 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h34 : shc (34 / 20) ≤ 3891 / 2500 := by
  have h := exp_grid20 34
  rw [show ((34 : ℕ) : ℝ) / 20 = 34 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 34 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h35 : shc (35 / 20) ≤ 7973 / 5000 := by
  have h := exp_grid20 35
  rw [show ((35 : ℕ) : ℝ) / 20 = 35 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 35 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h36 : shc (36 / 20) ≤ 8173 / 5000 := by
  have h := exp_grid20 36
  rw [show ((36 : ℕ) : ℝ) / 20 = 36 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 36 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h38 : shc (38 / 20) ≤ 8601 / 5000 := by
  have h := exp_grid20 38
  rw [show ((38 : ℕ) : ℝ) / 20 = 38 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 38 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h40 : shc (40 / 20) ≤ 3627 / 2000 := by
  have h := exp_grid20 40
  rw [show ((40 : ℕ) : ℝ) / 20 = 40 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 40 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h42 : shc (42 / 20) ≤ 19153 / 10000 := by
  have h := exp_grid20 42
  rw [show ((42 : ℕ) : ℝ) / 20 = 42 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 42 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h44 : shc (44 / 20) ≤ 20261 / 10000 := by
  have h := exp_grid20 44
  rw [show ((44 : ℕ) : ℝ) / 20 = 44 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 44 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h46 : shc (46 / 20) ≤ 10733 / 5000 := by
  have h := exp_grid20 46
  rw [show ((46 : ℕ) : ℝ) / 20 = 46 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 46 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h48 : shc (48 / 20) ≤ 22777 / 10000 := by
  have h := exp_grid20 48
  rw [show ((48 : ℕ) : ℝ) / 20 = 48 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 48 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h50 : shc (50 / 20) ≤ 12101 / 5000 := by
  have h := exp_grid20 50
  rw [show ((50 : ℕ) : ℝ) / 20 = 50 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 50 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h52 : shc (52 / 20) ≤ 25751 / 10000 := by
  have h := exp_grid20 52
  rw [show ((52 : ℕ) : ℝ) / 20 = 52 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 52 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h54 : shc (54 / 20) ≤ 3429 / 1250 := by
  have h := exp_grid20 54
  rw [show ((54 : ℕ) : ℝ) / 20 = 54 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 54 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h56 : shc (56 / 20) ≤ 29259 / 10000 := by
  have h := exp_grid20 56
  rw [show ((56 : ℕ) : ℝ) / 20 = 56 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 56 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h58 : shc (58 / 20) ≤ 15621 / 5000 := by
  have h := exp_grid20 58
  rw [show ((58 : ℕ) : ℝ) / 20 = 58 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 58 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h60 : shc (60 / 20) ≤ 6679 / 2000 := by
  have h := exp_grid20 60
  rw [show ((60 : ℕ) : ℝ) / 20 = 60 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 60 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h62 : shc (62 / 20) ≤ 35733 / 10000 := by
  have h := exp_grid20 62
  rw [show ((62 : ℕ) : ℝ) / 20 = 62 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 62 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h64 : shc (64 / 20) ≤ 38271 / 10000 := by
  have h := exp_grid20 64
  rw [show ((64 : ℕ) : ℝ) / 20 = 64 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 64 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h66 : shc (66 / 20) ≤ 41027 / 10000 := by
  have h := exp_grid20 66
  rw [show ((66 : ℕ) : ℝ) / 20 = 66 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 66 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h68 : shc (68 / 20) ≤ 44019 / 10000 := by
  have h := exp_grid20 68
  rw [show ((68 : ℕ) : ℝ) / 20 = 68 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 68 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h70 : shc (70 / 20) ≤ 11817 / 2500 := by
  have h := exp_grid20 70
  rw [show ((70 : ℕ) : ℝ) / 20 = 70 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 70 / 20) (by norm_num) h).trans (by norm_num)

end Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
