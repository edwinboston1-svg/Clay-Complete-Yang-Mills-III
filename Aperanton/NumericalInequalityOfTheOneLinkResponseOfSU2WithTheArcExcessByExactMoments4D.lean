/-
  Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
  The cell lemmas of the numerical inequality of the one-link response of SU(2) with the arc
  excess bounded by exact Haar moments: `Tfun4 κ a b v`, the bound of `frame_bound_exact` divided
  by `(∫ dens)²`, on a cell `κ₁ ≤ κ ≤ κ₂`, `a₁ ≤ a ≤ a₂`.
-/
import Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D
import Aperanton.OneLinkCovarianceBoundOfSU2WithTheArcExcessByExactMoments4D

set_option linter.style.header false

/-!
# The cell lemmas of the one-link response of SU(2), arc excess by exact Haar moments

## What it binds
`cellA`, `cellB` and their proofs, `exp_grid20` and the bounds `shc_h…` of root 1540;
`shc_le_of_exp_le` of root 1533; `ab_cube_le` of root 1538; `xpoly`, `lamK`, `lamK_nonneg` of
`Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D`;
root 482's `shc`, `shc_mono`, `one_le_shc`.

## The statement it supplies
`cellA4` and `cellB4` are the two bounds of a cell that the tables of
`Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsFirstPart4D`
and
`Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMomentsSecondPart4D`
apply.

## What it proves
* `Tfun4`, `Adm4`: the bound of `frame_bound_exact` divided by `(∫ dens)²`, with
  `∫ dens ≥ 1 + κ²/8 + κ⁴/192`, and the constraints on `(κ, a, b, v)`.
* `xpoly_nonneg`, `xpoly_mono`: `xpoly` is nonnegative and increasing in both arguments on the
  nonnegative reals.
* `vlow_of_next`: on `κ ≤ κ₂`, with `r ≥ 0`, `κ₂⁴ ≤ r² (36 + κ₂²)` and `vl (4 + r) ≤ 1`, the
  constraint `(4 + κ² / √(36 + κ²)) v ≥ 1` gives `v ≥ vl`.
* `xterm4_le`: on a cell the term of the arc excess is at most
  `z₁ · xpoly (S₃ - 1) ((S₂ - 1) / 4) / ((31415/10000) (1 + κ₁²/8 + κ₁⁴/192)²)`, for `z₁ ≥ κ₂ a₂`,
  `S₂ ≥ shc (2 z₁)` and `S₃ ≥ shc z₂`, `z₂ ≥ κ₂ bb`.
* `cellA4`, `cellB4`: the two cell lemmas of root 1540 for `Tfun4`, with the lower bound of `v`
  from `vlow_of_next`.
* `shc_h4`, `shc_h6`, `shc_h72`: `shc` at the further points `4/20`, `6/20`, `72/20` of the grid.

## The domain of the theorems
Real numbers.
-/

set_option autoImplicit false

namespace Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D (shc_le_of_exp_le)
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D (ab_cube_le)
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D (exp_grid20)
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D (xpoly lamK)
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D (lamK_nonneg)

/-- The bound of the one-link response with the arc excess by exact Haar moments, as a function
of the norm of the tilt `κ`, the cosine and sine `a`, `b` of its angle to the test direction,
and the transverse variance `v`. -/
noncomputable def Tfun4 (κ a b v : ℝ) : ℝ :=
  (v + a * b ^ 3 * κ ^ 2 * v ^ 2 -
      (κ ^ 2 * v ^ 2 - 1 + 4 * v) * (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2)))) +
    (κ * a) * xpoly (shc (κ * b) - 1) (lamK (κ * a)) / Real.pi /
      (1 + κ ^ 2 / 8 + κ ^ 4 / 192) ^ 2

/-- The constraints of `frame_bound_exact` on `(κ, a, b, v)` other than the ranges of `κ`,
`a`. -/
def Adm4 (κ a b v : ℝ) : Prop :=
  0 ≤ b ∧ a ^ 2 + b ^ 2 = 1 ∧ 0 < v ∧ v ≤ 1 / 4 ∧ 1 ≤ (κ ^ 2 + 4) * v ^ 2 + 3 * v ∧
    1 ≤ (4 + κ ^ 2 / Real.sqrt (36 + κ ^ 2)) * v ∧ 2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1

/-! ### The polynomial of the arc excess -/

lemma xpoly_nonneg {ω l : ℝ} (hω : 0 ≤ ω) (hl : 0 ≤ l) : 0 ≤ xpoly ω l := by
  unfold xpoly
  have h1 : 0 ≤ 1 / 20 + 29 / 504 * ω + 1 / 84 * ω ^ 2 := by positivity
  have h2 : 0 ≤ 107 / 2520 + 185 / 4032 * ω + 11 / 1344 * ω ^ 2 := by positivity
  have h3 := mul_nonneg hl h2
  linarith only [h1, h3]

lemma xpoly_mono {ω ω' l l' : ℝ} (hω : 0 ≤ ω) (hωω : ω ≤ ω') (hl : 0 ≤ l) (hll : l ≤ l') :
    xpoly ω l ≤ xpoly ω' l' := by
  unfold xpoly
  have hω' : 0 ≤ ω' := hω.trans hωω
  have hsq : ω ^ 2 ≤ ω' ^ 2 := pow_le_pow_left₀ hω hωω 2
  have h2 : 0 ≤ 107 / 2520 + 185 / 4032 * ω + 11 / 1344 * ω ^ 2 := by positivity
  have h3 : 107 / 2520 + 185 / 4032 * ω + 11 / 1344 * ω ^ 2 ≤
      107 / 2520 + 185 / 4032 * ω' + 11 / 1344 * ω' ^ 2 := by linarith only [hωω, hsq]
  have h4 := mul_le_mul hll h3 h2 (hl.trans hll)
  linarith only [hωω, hsq, h4]

/-! ### The lower bound of the transverse variance on a strip -/

/-- On `κ ≤ κ₂`, with `r ≥ κ₂² / √(36 + κ₂²)` and `vl (4 + r) ≤ 1`: `v ≥ vl`. -/
lemma vlow_of_next {κ κ₂ v r vl : ℝ} (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ κ₂) (hv0 : 0 < v)
    (hvN : 1 ≤ (4 + κ ^ 2 / Real.sqrt (36 + κ ^ 2)) * v)
    (hr0 : 0 ≤ r) (hr : κ₂ ^ 4 ≤ r ^ 2 * (36 + κ₂ ^ 2)) (hvl : vl * (4 + r) ≤ 1) : vl ≤ v := by
  have hs : 0 < Real.sqrt (36 + κ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : Real.sqrt (36 + κ ^ 2) ^ 2 = 36 + κ ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : κ ^ 2 ≤ κ₂ ^ 2 := pow_le_pow_left₀ hκ0 hκ2 2
  have h2 : κ ^ 4 ≤ κ₂ ^ 4 := pow_le_pow_left₀ hκ0 hκ2 4
  have h5 : κ ^ 2 * κ₂ ^ 2 * κ ^ 2 ≤ κ ^ 2 * κ₂ ^ 2 * κ₂ ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : κ ^ 4 * (36 + κ₂ ^ 2) ≤ κ₂ ^ 4 * (36 + κ ^ 2) := by linarith only [h2, h5]
  have h6 : κ₂ ^ 4 * (36 + κ ^ 2) ≤ r ^ 2 * (36 + κ₂ ^ 2) * (36 + κ ^ 2) :=
    mul_le_mul_of_nonneg_right hr (by positivity)
  have h7 : κ ^ 4 * (36 + κ₂ ^ 2) ≤ r ^ 2 * (36 + κ ^ 2) * (36 + κ₂ ^ 2) := by
    linarith only [h3, h6]
  have hk4 : κ ^ 4 ≤ r ^ 2 * (36 + κ ^ 2) :=
    le_of_mul_le_mul_right h7 (by positivity)
  have h8 : (κ ^ 2) ^ 2 ≤ (r * Real.sqrt (36 + κ ^ 2)) ^ 2 := by
    rw [mul_pow, hs2]
    linarith only [hk4]
  have hw : κ ^ 2 ≤ r * Real.sqrt (36 + κ ^ 2) :=
    (abs_le_of_sq_le_sq' h8 (mul_nonneg hr0 hs.le)).2
  have hq : κ ^ 2 / Real.sqrt (36 + κ ^ 2) ≤ r := by
    rw [div_le_iff₀ hs]
    exact hw
  by_contra hcon
  rw [not_le] at hcon
  have h9 : (4 + κ ^ 2 / Real.sqrt (36 + κ ^ 2)) * v ≤ (4 + r) * v :=
    mul_le_mul_of_nonneg_right (by linarith only [hq]) hv0.le
  have h10 : (4 + r) * v < (4 + r) * vl := mul_lt_mul_of_pos_left hcon (by linarith only [hr0])
  linarith only [hvN, h9, h10, hvl]

/-! ### The term of the arc excess on a cell -/

/-- **The term of the arc excess on a cell.** For `κ₁ ≤ κ ≤ κ₂`, `0 ≤ a ≤ a₂`, `0 ≤ b ≤ bb`,
with `κ₂ a₂ ≤ z₁`, `κ₂ bb ≤ z₂` and bounds `S₂`, `S₃` of `shc (2 z₁)`, `shc z₂`. -/
lemma xterm4_le {κ a b κ₁ κ₂ a₂ bb z₁ z₂ S₂ S₃ : ℝ}
    (hκ₁0 : 0 ≤ κ₁) (hκ1 : κ₁ ≤ κ) (hκ2 : κ ≤ κ₂) (ha0 : 0 ≤ a) (ha2 : a ≤ a₂)
    (hb : 0 ≤ b) (hbbb : b ≤ bb) (hz1 : κ₂ * a₂ ≤ z₁) (hz2 : κ₂ * bb ≤ z₂)
    (hS2 : shc (2 * z₁) ≤ S₂) (hS3 : shc z₂ ≤ S₃) :
    (κ * a) * xpoly (shc (κ * b) - 1) (lamK (κ * a)) / Real.pi /
        (1 + κ ^ 2 / 8 + κ ^ 4 / 192) ^ 2 ≤
      z₁ * ((1 / 20 + 29 / 504 * (S₃ - 1) + 1 / 84 * (S₃ - 1) ^ 2) +
        (S₂ - 1) / 4 * (107 / 2520 + 185 / 4032 * (S₃ - 1) + 11 / 1344 * (S₃ - 1) ^ 2)) /
      (31415 / 10000 * (1 + κ₁ ^ 2 / 8 + κ₁ ^ 4 / 192) ^ 2) := by
  have hκ0 : 0 ≤ κ := hκ₁0.trans hκ1
  have hκ₂0 : 0 ≤ κ₂ := hκ0.trans hκ2
  have hκsq : κ₁ ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ hκ₁0 hκ1 2
  have hκ4 : κ₁ ^ 4 ≤ κ ^ 4 := pow_le_pow_left₀ hκ₁0 hκ1 4
  have hkp0 : 0 ≤ κ * a := mul_nonneg hκ0 ha0
  have hkp : κ * a ≤ z₁ := (mul_le_mul hκ2 ha2 ha0 hκ₂0).trans hz1
  have hkb0 : 0 ≤ κ * b := mul_nonneg hκ0 hb
  have hkb : κ * b ≤ z₂ := (mul_le_mul hκ2 hbbb hb hκ₂0).trans hz2
  have hz₁0 : 0 ≤ z₁ := hkp0.trans hkp
  have hω0 : 0 ≤ shc (κ * b) - 1 := by linarith only [one_le_shc (κ * b)]
  have hω1 : shc (κ * b) - 1 ≤ S₃ - 1 := by
    have h := (shc_mono hkb0 hkb).trans hS3
    linarith only [h]
  have hl0 : 0 ≤ lamK (κ * a) := lamK_nonneg _
  have hl1 : lamK (κ * a) ≤ (S₂ - 1) / 4 := by
    unfold lamK
    have h := (shc_mono (by linarith only [hkp0] : (0 : ℝ) ≤ 2 * (κ * a))
      (by linarith only [hkp] : 2 * (κ * a) ≤ 2 * z₁)).trans hS2
    linarith only [h]
  have hx0 : 0 ≤ xpoly (shc (κ * b) - 1) (lamK (κ * a)) := xpoly_nonneg hω0 hl0
  have hx1 : xpoly (shc (κ * b) - 1) (lamK (κ * a)) ≤ xpoly (S₃ - 1) ((S₂ - 1) / 4) :=
    xpoly_mono hω0 hω1 hl0 hl1
  have hnum : (κ * a) * xpoly (shc (κ * b) - 1) (lamK (κ * a)) ≤
      z₁ * xpoly (S₃ - 1) ((S₂ - 1) / 4) := mul_le_mul hkp hx1 hx0 hz₁0
  have hA0 : 0 ≤ (κ * a) * xpoly (shc (κ * b) - 1) (lamK (κ * a)) := mul_nonneg hkp0 hx0
  have hπ : (31415 / 10000 : ℝ) ≤ Real.pi := by
    have h := Real.pi_gt_d4
    linarith only [h]
  have hd1 : (1 + κ₁ ^ 2 / 8 + κ₁ ^ 4 / 192) ^ 2 ≤ (1 + κ ^ 2 / 8 + κ ^ 4 / 192) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hκsq, hκ4]) 2
  have hDen1 : 0 < (31415 / 10000 : ℝ) * (1 + κ₁ ^ 2 / 8 + κ₁ ^ 4 / 192) ^ 2 := by positivity
  have hDen : 0 < Real.pi * (1 + κ ^ 2 / 8 + κ ^ 4 / 192) ^ 2 := by
    have h := Real.pi_pos
    positivity
  have hden : (31415 / 10000 : ℝ) * (1 + κ₁ ^ 2 / 8 + κ₁ ^ 4 / 192) ^ 2 ≤
      Real.pi * (1 + κ ^ 2 / 8 + κ ^ 4 / 192) ^ 2 :=
    mul_le_mul hπ hd1 (by positivity) (by linarith only [Real.pi_pos])
  have hxe : xpoly (S₃ - 1) ((S₂ - 1) / 4) =
      (1 / 20 + 29 / 504 * (S₃ - 1) + 1 / 84 * (S₃ - 1) ^ 2) +
        (S₂ - 1) / 4 * (107 / 2520 + 185 / 4032 * (S₃ - 1) + 11 / 1344 * (S₃ - 1) ^ 2) := rfl
  rw [← hxe, div_div, div_le_div_iff₀ hDen hDen1]
  calc (κ * a) * xpoly (shc (κ * b) - 1) (lamK (κ * a)) *
        (31415 / 10000 * (1 + κ₁ ^ 2 / 8 + κ₁ ^ 4 / 192) ^ 2)
      ≤ (κ * a) * xpoly (shc (κ * b) - 1) (lamK (κ * a)) *
        (Real.pi * (1 + κ ^ 2 / 8 + κ ^ 4 / 192) ^ 2) := mul_le_mul_of_nonneg_left hden hA0
    _ ≤ z₁ * xpoly (S₃ - 1) ((S₂ - 1) / 4) * (Real.pi * (1 + κ ^ 2 / 8 + κ ^ 4 / 192) ^ 2) :=
        mul_le_mul_of_nonneg_right hnum hDen.le

/-! ### The two cell lemmas -/

/-- **The cell lemma, first kind.** The term of `δ = κ² v² - 1 + 4 v ≥ 0` is left out: the first
part is at most `a b³ + v (1 - 4 a b³) ≤ P + v (1 - 4 P)`, `P = a₂ bb³`, linear in `v`, so at
most its value at `vl` or at `vb`. -/
lemma cellA4 {κ a b v κ₁ κ₂ a₁ a₂ vl vb bb r z₁ z₂ S₂ S₃ k : ℝ}
    (hκ₁0 : 0 ≤ κ₁) (hκ1 : κ₁ ≤ κ) (hκ2 : κ ≤ κ₂) (ha₁0 : 0 ≤ a₁) (ha1 : a₁ ≤ a) (ha2 : a ≤ a₂)
    (h : Adm4 κ a b v)
    (hr0 : 0 ≤ r) (hr : κ₂ ^ 4 ≤ r ^ 2 * (36 + κ₂ ^ 2)) (hvl : vl * (4 + r) ≤ 1)
    (hvb : 1 ≤ 2 / 3 * κ₁ ^ 2 * vb ^ 2 + 4 * vb) (hvb0 : 0 < vb)
    (hbb : 1 - a₁ ^ 2 ≤ bb ^ 2) (hbb0 : 0 ≤ bb)
    (hz1 : κ₂ * a₂ ≤ z₁) (hz2 : κ₂ * bb ≤ z₂)
    (hS2 : shc (2 * z₁) ≤ S₂) (hS3 : shc z₂ ≤ S₃)
    (hfinl : a₂ * bb ^ 3 + vl * (1 - 4 * (a₂ * bb ^ 3)) +
      z₁ * ((1 / 20 + 29 / 504 * (S₃ - 1) + 1 / 84 * (S₃ - 1) ^ 2) +
          (S₂ - 1) / 4 * (107 / 2520 + 185 / 4032 * (S₃ - 1) + 11 / 1344 * (S₃ - 1) ^ 2)) /
        (31415 / 10000 * (1 + κ₁ ^ 2 / 8 + κ₁ ^ 4 / 192) ^ 2) ≤ k)
    (hfinu : a₂ * bb ^ 3 + vb * (1 - 4 * (a₂ * bb ^ 3)) +
      z₁ * ((1 / 20 + 29 / 504 * (S₃ - 1) + 1 / 84 * (S₃ - 1) ^ 2) +
          (S₂ - 1) / 4 * (107 / 2520 + 185 / 4032 * (S₃ - 1) + 11 / 1344 * (S₃ - 1) ^ 2)) /
        (31415 / 10000 * (1 + κ₁ ^ 2 / 8 + κ₁ ^ 4 / 192) ^ 2) ≤ k) :
    Tfun4 κ a b v ≤ k := by
  obtain ⟨hb, hab, hv0, hv4, hvA, hvN, hvan⟩ := h
  unfold Tfun4
  have hκ0 : 0 ≤ κ := hκ₁0.trans hκ1
  have ha0 : 0 ≤ a := ha₁0.trans ha1
  have ha₂0 : 0 ≤ a₂ := ha0.trans ha2
  have hκsq : κ₁ ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ hκ₁0 hκ1 2
  have hv : v ≤ vb := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : vb ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hvb0.le hcon.le 2
    have h3 := mul_le_mul hκsq h1 (sq_nonneg vb) (sq_nonneg κ)
    linarith only [h3, hvb, hvan, hcon]
  have hvge : vl ≤ v := vlow_of_next hκ0 hκ2 hv0 hvN hr0 hr hvl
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
  have hX := xterm4_le hκ₁0 hκ1 hκ2 ha0 ha2 hb hbbb hz1 hz2 hS2 hS3
  rcases le_total 0 (1 - 4 * (a₂ * bb ^ 3)) with hs | hs
  · have h := mul_le_mul_of_nonneg_right hv hs
    linarith only [hdrop, hfirst, h, hX, hfinu]
  · have h := mul_le_mul_of_nonpos_right hvge hs
    linarith only [hdrop, hfirst, h, hX, hfinl]

/-- **The cell lemma, second kind.** Where `c = a (a - (3/2) b (a² - b²)) ≥ 1/4` the first part
`v + a b³ κ² v² - (κ² v² - 1 + 4 v) c` decreases in `v` and in `κ`:
it is at most `vl + κ₁² vl² · a b³ - (κ₁² vl² + 4 vl - 1) c`, and
`c = a² + (3/2) a b - 3 a³ b ≥ a₁² + (3/2) a₁ bl - 3 a₂³ bb`. -/
lemma cellB4 {κ a b v κ₁ κ₂ a₁ a₂ vl bb bl r z₁ z₂ S₂ S₃ k : ℝ}
    (hκ₁0 : 0 ≤ κ₁) (hκ1 : κ₁ ≤ κ) (hκ2 : κ ≤ κ₂) (ha₁0 : 0 ≤ a₁) (ha1 : a₁ ≤ a) (ha2 : a ≤ a₂)
    (h : Adm4 κ a b v)
    (hr0 : 0 ≤ r) (hr : κ₂ ^ 4 ≤ r ^ 2 * (36 + κ₂ ^ 2)) (hvl : vl * (4 + r) ≤ 1) (hvl0 : 0 < vl)
    (hbb : 1 - a₁ ^ 2 ≤ bb ^ 2) (hbb0 : 0 ≤ bb)
    (hbl : bl ^ 2 ≤ 1 - a₂ ^ 2) (hbl0 : 0 ≤ bl)
    (hc4 : 1 / 4 ≤ a₁ ^ 2 + 3 / 2 * a₁ * bl - 3 * a₂ ^ 3 * bb)
    (hδl : 0 ≤ κ₁ ^ 2 * vl ^ 2 + 4 * vl - 1)
    (hz1 : κ₂ * a₂ ≤ z₁) (hz2 : κ₂ * bb ≤ z₂)
    (hS2 : shc (2 * z₁) ≤ S₂) (hS3 : shc z₂ ≤ S₃)
    (hfin : vl + κ₁ ^ 2 * vl ^ 2 * (a₂ * bb ^ 3) -
        (κ₁ ^ 2 * vl ^ 2 + 4 * vl - 1) * (a₁ ^ 2 + 3 / 2 * a₁ * bl - 3 * a₂ ^ 3 * bb) +
      z₁ * ((1 / 20 + 29 / 504 * (S₃ - 1) + 1 / 84 * (S₃ - 1) ^ 2) +
          (S₂ - 1) / 4 * (107 / 2520 + 185 / 4032 * (S₃ - 1) + 11 / 1344 * (S₃ - 1) ^ 2)) /
        (31415 / 10000 * (1 + κ₁ ^ 2 / 8 + κ₁ ^ 4 / 192) ^ 2) ≤ k) :
    Tfun4 κ a b v ≤ k := by
  obtain ⟨hb, hab, hv0, hv4, hvA, hvN, hvan⟩ := h
  unfold Tfun4
  have hκ0 : 0 ≤ κ := hκ₁0.trans hκ1
  have ha0 : 0 ≤ a := ha₁0.trans ha1
  have ha₂0 : 0 ≤ a₂ := ha0.trans ha2
  have hκsq : κ₁ ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ hκ₁0 hκ1 2
  have hvge : vl ≤ v := vlow_of_next hκ0 hκ2 hv0 hvN hr0 hr hvl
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
  have hX := xterm4_le hκ₁0 hκ1 hκ2 ha0 ha2 hb hbbb hz1 hz2 hS2 hS3
  linarith only [e, h1, h2, h3, h4, hX, hfin]

/-! ### `shc` at further points of the grid `m / 20` -/

lemma shc_h4 : shc (4 / 20) ≤ 10067 / 10000 := by
  have h := exp_grid20 4
  rw [show ((4 : ℕ) : ℝ) / 20 = 4 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 4 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h6 : shc (6 / 20) ≤ 10151 / 10000 := by
  have h := exp_grid20 6
  rw [show ((6 : ℕ) : ℝ) / 20 = 6 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 6 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h72 : shc (72 / 20) ≤ 50797 / 10000 := by
  have h := exp_grid20 72
  rw [show ((72 : ℕ) : ℝ) / 20 = 72 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 72 / 20) (by norm_num) h).trans (by norm_num)

end Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D
