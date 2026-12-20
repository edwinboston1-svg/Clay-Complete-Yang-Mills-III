/-
  Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D
  The cell lemmas of the numerical inequality of the one-link response of SU(2) with the class
  weights compared by their variance: `Tfun5 t κ a b v`, the bound of `frame_bound_var` divided
  by `(∫ dens)²`, on a cell `κ₁ ≤ κ ≤ κ₂`, `a₁ ≤ a ≤ a₂`, for `0 ≤ t ≤ 1`.
-/
import Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D

set_option linter.style.header false

/-!
# The cell lemmas of the one-link response of SU(2), class weights by their variance

## What it binds
`Tfun4`, `Adm4`, `vlow_of_next`, `xterm4_le` and the proofs of `cellA4`, `cellB4` of root 1550;
`exp_grid20` of root 1540; `shc_le_of_exp_le` of root 1533; `ab_cube_le` of root 1538; `xpoly`,
`lamK` of root 1548; root 482's `shc`.

## The statement it supplies
`cellA5` and `cellB5` are the two bounds of a cell that the four parts of the table apply at
`t = 3/5`:
`Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFirstPart4D`
to
`Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeightsFourthPart4D`.

## What it proves
* `Tfun5`, `Tfun5_one`: the bound of `frame_bound_var` divided by `(∫ dens)²`, with
  `∫ dens ≥ 1 + κ²/8 + κ⁴/192`; at `t = 1` it is `Tfun4`.
* `ct_ge`: for `0 ≤ t ≤ 1`, `a, b ≥ 0`, `a² + b² = 1`:
  `t a b³ ≤ (1 - t) a² + t a (a - (3/2) b (a² - b²))`.
* `cellA5`, `cellB5`: the two cell lemmas of root 1550 for `Tfun5 t`, `0 ≤ t ≤ 1`: the first
  with `P = t a₂ bb³`, the second with the lower bound `a₁² + t ((3/2) a₁ bl - 3 a₂³ bb)` of the
  comparison term, where that bound is at least `1/4`.
* `shc_h2`, `shc_h3`, `shc_h7`, `shc_h74`, `shc_h76`: `shc` at the further points `2/20`, `3/20`,
  `7/20`, `74/20`, `76/20` of the grid.

## From which hypotheses
As named in each statement.

## The domain of the theorems
Real numbers.
-/

set_option autoImplicit false

namespace Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D

open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D (shc_le_of_exp_le)
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D (ab_cube_le)
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D (exp_grid20)
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D (xpoly lamK)
open Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D

/-- The bound of the one-link response with the term of the class weights multiplied by `t`, as
a function of the norm of the tilt `κ`, the cosine and sine `a`, `b` of its angle to the test
direction, and the transverse variance `v`. -/
noncomputable def Tfun5 (t κ a b v : ℝ) : ℝ :=
  (v + t * (a * b ^ 3) * κ ^ 2 * v ^ 2 -
      (κ ^ 2 * v ^ 2 - 1 + 4 * v) *
        ((1 - t) * a ^ 2 + t * (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2))))) +
    (κ * a) * xpoly (shc (κ * b) - 1) (lamK (κ * a)) / Real.pi /
      (1 + κ ^ 2 / 8 + κ ^ 4 / 192) ^ 2

/-- At `t = 1` the bound is `Tfun4`. -/
lemma Tfun5_one (κ a b v : ℝ) : Tfun5 1 κ a b v = Tfun4 κ a b v := by
  unfold Tfun5 Tfun4
  ring

/-- The comparison term `(1 - t) a² + t c`, `c = a (a - (3/2) b (a² - b²))`, is at least
`t a b³` for `0 ≤ t ≤ 1`. -/
lemma ct_ge {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha0 : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ 2 + b ^ 2 = 1) :
    t * (a * b ^ 3) ≤ (1 - t) * a ^ 2 + t * (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2))) := by
  have hcab := ab_cube_le ha0 hb hab
  have h1 : 0 ≤ (1 - t) * a ^ 2 := mul_nonneg (by linarith only [ht1]) (sq_nonneg a)
  have h2 := mul_le_mul_of_nonneg_left hcab ht0
  linarith only [h1, h2]

/-! ### The two cell lemmas -/

/-- **The cell lemma, first kind.** The term of `δ = κ² v² - 1 + 4 v ≥ 0` is left out: the first
part is at most `t a b³ + v (1 - 4 t a b³) ≤ P + v (1 - 4 P)`, `P = t a₂ bb³`, linear in `v`, so
at most its value at `vl` or at `vb`. -/
lemma cellA5 {t κ a b v κ₁ κ₂ a₁ a₂ vl vb bb r z₁ z₂ S₂ S₃ k : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hκ₁0 : 0 ≤ κ₁) (hκ1 : κ₁ ≤ κ) (hκ2 : κ ≤ κ₂) (ha₁0 : 0 ≤ a₁) (ha1 : a₁ ≤ a) (ha2 : a ≤ a₂)
    (h : Adm4 κ a b v)
    (hr0 : 0 ≤ r) (hr : κ₂ ^ 4 ≤ r ^ 2 * (36 + κ₂ ^ 2)) (hvl : vl * (4 + r) ≤ 1)
    (hvb : 1 ≤ 2 / 3 * κ₁ ^ 2 * vb ^ 2 + 4 * vb) (hvb0 : 0 < vb)
    (hbb : 1 - a₁ ^ 2 ≤ bb ^ 2) (hbb0 : 0 ≤ bb)
    (hz1 : κ₂ * a₂ ≤ z₁) (hz2 : κ₂ * bb ≤ z₂)
    (hS2 : shc (2 * z₁) ≤ S₂) (hS3 : shc z₂ ≤ S₃)
    (hfinl : t * (a₂ * bb ^ 3) + vl * (1 - 4 * (t * (a₂ * bb ^ 3))) +
      z₁ * ((1 / 20 + 29 / 504 * (S₃ - 1) + 1 / 84 * (S₃ - 1) ^ 2) +
          (S₂ - 1) / 4 * (107 / 2520 + 185 / 4032 * (S₃ - 1) + 11 / 1344 * (S₃ - 1) ^ 2)) /
        (31415 / 10000 * (1 + κ₁ ^ 2 / 8 + κ₁ ^ 4 / 192) ^ 2) ≤ k)
    (hfinu : t * (a₂ * bb ^ 3) + vb * (1 - 4 * (t * (a₂ * bb ^ 3))) +
      z₁ * ((1 / 20 + 29 / 504 * (S₃ - 1) + 1 / 84 * (S₃ - 1) ^ 2) +
          (S₂ - 1) / 4 * (107 / 2520 + 185 / 4032 * (S₃ - 1) + 11 / 1344 * (S₃ - 1) ^ 2)) /
        (31415 / 10000 * (1 + κ₁ ^ 2 / 8 + κ₁ ^ 4 / 192) ^ 2) ≤ k) :
    Tfun5 t κ a b v ≤ k := by
  obtain ⟨hb, hab, hv0, hv4, hvA, hvN, hvan⟩ := h
  unfold Tfun5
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
  have hPt : t * (a * b ^ 3) ≤ t * (a₂ * bb ^ 3) := mul_le_mul_of_nonneg_left hP ht0
  have hct := ct_ge ht0 ht1 ha0 hb hab
  have hvv : 0 ≤ v * (1 - 4 * v) := mul_nonneg hv0.le (by linarith only [hv4])
  have hδ : 0 ≤ κ ^ 2 * v ^ 2 - 1 + 4 * v := by linarith only [hvA, hvv]
  obtain ⟨ct, hctdef⟩ : ∃ ct : ℝ,
      ct = (1 - t) * a ^ 2 + t * (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2))) := ⟨_, rfl⟩
  rw [← hctdef] at hct ⊢
  have hdrop : v + t * (a * b ^ 3) * κ ^ 2 * v ^ 2 - (κ ^ 2 * v ^ 2 - 1 + 4 * v) * ct ≤
      t * (a * b ^ 3) + v * (1 - 4 * (t * (a * b ^ 3))) := by
    have h := mul_nonneg hδ (sub_nonneg.mpr hct)
    have e : v + t * (a * b ^ 3) * κ ^ 2 * v ^ 2 - (κ ^ 2 * v ^ 2 - 1 + 4 * v) * ct -
        (t * (a * b ^ 3) + v * (1 - 4 * (t * (a * b ^ 3)))) =
        -((κ ^ 2 * v ^ 2 - 1 + 4 * v) * (ct - t * (a * b ^ 3))) := by ring
    linarith only [h, e]
  have hfirst : t * (a * b ^ 3) + v * (1 - 4 * (t * (a * b ^ 3))) ≤
      t * (a₂ * bb ^ 3) + v * (1 - 4 * (t * (a₂ * bb ^ 3))) := by
    have h := mul_le_mul_of_nonneg_right hPt (by linarith only [hv4] : (0 : ℝ) ≤ 1 - 4 * v)
    linarith only [h]
  have hX := xterm4_le hκ₁0 hκ1 hκ2 ha0 ha2 hb hbbb hz1 hz2 hS2 hS3
  rcases le_total 0 (1 - 4 * (t * (a₂ * bb ^ 3))) with hs | hs
  · have h := mul_le_mul_of_nonneg_right hv hs
    linarith only [hdrop, hfirst, h, hX, hfinu]
  · have h := mul_le_mul_of_nonpos_right hvge hs
    linarith only [hdrop, hfirst, h, hX, hfinl]

/-- **The cell lemma, second kind.** Where the comparison term
`c_t = (1 - t) a² + t a (a - (3/2) b (a² - b²)) = a² + t ((3/2) a b - 3 a³ b)` is at least `1/4`,
the first part `v + t a b³ κ² v² - (κ² v² - 1 + 4 v) c_t` decreases in `v` and in `κ`: it is at
most `vl + κ₁² vl² · t a b³ - (κ₁² vl² + 4 vl - 1) c_t`, and
`c_t ≥ a₁² + t ((3/2) a₁ bl - 3 a₂³ bb)`. -/
lemma cellB5 {t κ a b v κ₁ κ₂ a₁ a₂ vl bb bl r z₁ z₂ S₂ S₃ k : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hκ₁0 : 0 ≤ κ₁) (hκ1 : κ₁ ≤ κ) (hκ2 : κ ≤ κ₂) (ha₁0 : 0 ≤ a₁) (ha1 : a₁ ≤ a) (ha2 : a ≤ a₂)
    (h : Adm4 κ a b v)
    (hr0 : 0 ≤ r) (hr : κ₂ ^ 4 ≤ r ^ 2 * (36 + κ₂ ^ 2)) (hvl : vl * (4 + r) ≤ 1) (hvl0 : 0 < vl)
    (hbb : 1 - a₁ ^ 2 ≤ bb ^ 2) (hbb0 : 0 ≤ bb)
    (hbl : bl ^ 2 ≤ 1 - a₂ ^ 2) (hbl0 : 0 ≤ bl)
    (hc4 : 1 / 4 ≤ a₁ ^ 2 + t * (3 / 2 * a₁ * bl - 3 * a₂ ^ 3 * bb))
    (hδl : 0 ≤ κ₁ ^ 2 * vl ^ 2 + 4 * vl - 1)
    (hz1 : κ₂ * a₂ ≤ z₁) (hz2 : κ₂ * bb ≤ z₂)
    (hS2 : shc (2 * z₁) ≤ S₂) (hS3 : shc z₂ ≤ S₃)
    (hfin : vl + κ₁ ^ 2 * vl ^ 2 * (t * (a₂ * bb ^ 3)) -
        (κ₁ ^ 2 * vl ^ 2 + 4 * vl - 1) * (a₁ ^ 2 + t * (3 / 2 * a₁ * bl - 3 * a₂ ^ 3 * bb)) +
      z₁ * ((1 / 20 + 29 / 504 * (S₃ - 1) + 1 / 84 * (S₃ - 1) ^ 2) +
          (S₂ - 1) / 4 * (107 / 2520 + 185 / 4032 * (S₃ - 1) + 11 / 1344 * (S₃ - 1) ^ 2)) /
        (31415 / 10000 * (1 + κ₁ ^ 2 / 8 + κ₁ ^ 4 / 192) ^ 2) ≤ k) :
    Tfun5 t κ a b v ≤ k := by
  obtain ⟨hb, hab, hv0, hv4, hvA, hvN, hvan⟩ := h
  unfold Tfun5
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
  have hPt : t * (a * b ^ 3) ≤ t * (a₂ * bb ^ 3) := mul_le_mul_of_nonneg_left hP ht0
  have hct := ct_ge ht0 ht1 ha0 hb hab
  have hct_eq : (1 - t) * a ^ 2 + t * (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2))) =
      a ^ 2 + t * (3 / 2 * a * b - 3 * a ^ 3 * b) := by
    linear_combination (t * (3 / 2 * a * b)) * hab
  obtain ⟨ct, hctdef⟩ : ∃ ct : ℝ,
      ct = (1 - t) * a ^ 2 + t * (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2))) := ⟨_, rfl⟩
  rw [← hctdef] at hct hct_eq ⊢
  have hclo : a₁ ^ 2 + t * (3 / 2 * a₁ * bl - 3 * a₂ ^ 3 * bb) ≤ ct := by
    rw [hct_eq]
    have h1 : a₁ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha₁0 ha1 2
    have h2 : a₁ * bl ≤ a * b := mul_le_mul ha1 hblb hbl0 ha0
    have h3 : a ^ 3 * b ≤ a₂ ^ 3 * bb :=
      mul_le_mul (pow_le_pow_left₀ ha0 ha2 3) hbbb hb (pow_nonneg ha₂0 3)
    have h4 : t * (3 / 2 * a₁ * bl - 3 * a₂ ^ 3 * bb) ≤ t * (3 / 2 * a * b - 3 * a ^ 3 * b) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, h3]) ht0
    linarith only [h1, h4]
  have hc4' : 1 / 4 ≤ ct := hc4.trans hclo
  have hvsq : vl ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hvl0.le hvge 2
  have hkv : κ₁ ^ 2 * vl ^ 2 ≤ κ ^ 2 * v ^ 2 := mul_le_mul hκsq hvsq (sq_nonneg _) (sq_nonneg _)
  have h1 := mul_nonneg (sub_nonneg.mpr hvge) (by linarith only [hc4'] : (0 : ℝ) ≤ 4 * ct - 1)
  have h2 : 0 ≤ (ct - t * (a * b ^ 3)) * (κ ^ 2 * v ^ 2 - κ₁ ^ 2 * vl ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hct) (sub_nonneg.mpr hkv)
  have e : v + t * (a * b ^ 3) * κ ^ 2 * v ^ 2 - (κ ^ 2 * v ^ 2 - 1 + 4 * v) * ct -
      (vl + κ₁ ^ 2 * vl ^ 2 * (t * (a * b ^ 3)) - (κ₁ ^ 2 * vl ^ 2 + 4 * vl - 1) * ct) =
      (v - vl) * (1 - 4 * ct) - (ct - t * (a * b ^ 3)) * (κ ^ 2 * v ^ 2 - κ₁ ^ 2 * vl ^ 2) := by
    ring
  have h3 : κ₁ ^ 2 * vl ^ 2 * (t * (a * b ^ 3)) ≤ κ₁ ^ 2 * vl ^ 2 * (t * (a₂ * bb ^ 3)) :=
    mul_le_mul_of_nonneg_left hPt (by positivity)
  have h4 : (κ₁ ^ 2 * vl ^ 2 + 4 * vl - 1) * (a₁ ^ 2 + t * (3 / 2 * a₁ * bl - 3 * a₂ ^ 3 * bb)) ≤
      (κ₁ ^ 2 * vl ^ 2 + 4 * vl - 1) * ct := mul_le_mul_of_nonneg_left hclo hδl
  have hX := xterm4_le hκ₁0 hκ1 hκ2 ha0 ha2 hb hbbb hz1 hz2 hS2 hS3
  linarith only [e, h1, h2, h3, h4, hX, hfin]

/-! ### `shc` at further points of the grid `m / 20` -/

lemma shc_h2 : shc (2 / 20) ≤ 10017 / 10000 := by
  have h := exp_grid20 2
  rw [show ((2 : ℕ) : ℝ) / 20 = 2 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 2 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h3 : shc (3 / 20) ≤ 5019 / 5000 := by
  have h := exp_grid20 3
  rw [show ((3 : ℕ) : ℝ) / 20 = 3 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 3 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h7 : shc (7 / 20) ≤ 5103 / 5000 := by
  have h := exp_grid20 7
  rw [show ((7 : ℕ) : ℝ) / 20 = 7 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 7 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h74 : shc (74 / 20) ≤ 54629 / 10000 := by
  have h := exp_grid20 74
  rw [show ((74 : ℕ) : ℝ) / 20 = 74 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 74 / 20) (by norm_num) h).trans (by norm_num)

lemma shc_h76 : shc (76 / 20) ≤ 7349 / 1250 := by
  have h := exp_grid20 76
  rw [show ((76 : ℕ) : ℝ) / 20 = 76 / 20 by norm_num] at h
  exact (shc_le_of_exp_le (z := 76 / 20) (by norm_num) h).trans (by norm_num)

end Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2ByTheVarianceOfTheClassWeights4D
