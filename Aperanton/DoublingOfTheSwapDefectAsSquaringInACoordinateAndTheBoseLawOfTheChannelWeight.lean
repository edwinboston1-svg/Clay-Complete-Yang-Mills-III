/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SwapDefectChain
import Aperanton.KampyleAdelicAmplitudes

/-!
# Doubling of the swap defect as squaring in a coordinate, and the Bose law of the channel weight

WHAT IT BINDS. The swap defect of the library, `SwapDefectSpine.swapDefect r_t r_2t =
2 log (1 + r_t) - log (1 + r_2t)`, with its data `SwapDefectSpine.H1Data` (three ratios
`r_t`, `r_2t`, `r_4t` with `r_2t ≤ r_t` and `r_2t ≤ r_t ^ 2`), the map `B_sharp` of Theorem B♯
and its `psi`. And the channel weight of `KampyleAdelicAmplitudes`: the weight
`(finitePlace q hq hq1).w x = (q - 1) / (q ^ x - 1)` of a place of the tree sums, its law of
the composite channel `TreePlace.w_add`, and the sum `tree4` over the four strata of four legs.

WHAT IT PROVES.
* TWO LEVELS. `twoLevel r`: the data `r`, `r ^ 2`, `r ^ 4`. `psi_twoLevel`:
  `psi (2 r / (1 + r ^ 2)) = r`; `levelRatio_twoLevel`, `levelRatio_doubling`: in the coordinate
  `levelRatio D = psi (exp D - 1)` the defect of two levels is `r` and its doubling is the
  square. `swapDefect_twoLevel_doubling`: `D(2t) = B_sharp (D(t)) - log (1 + r ^ 4)`.
  `ratio_eq_psi_iff_two_level`: for every data with `D(t) < log 2`, the first inequality of
  Theorem B♯, `r_t ≤ psi (exp D(t) - 1)`, is an equality exactly when `r_2t = r_t ^ 2`.
* ONE OSCILLATOR. `boson x`: the data `x / (1 - x)`, `x² / (1 - x²)`, `x⁴ / (1 - x⁴)`.
  `exp_swapDefect_boson`: `exp D(t) = (1 + x) / (1 - x)`; `swapDefect_boson_doubling`:
  `D(2t) = log (cosh D(t))`; `oscCoord_boson`, `oscCoord_doubling`, `oscCoord_eq_tanh`: in the
  coordinate `oscCoord D = (exp D - 1) / (exp D + 1) = tanh (D / 2)` the defect is `x` and its
  doubling is the square. `log_cosh_le_B_sharp`: `log (cosh D) ≤ B_sharp D` on `[0, log 2)`.
* THE BOSE NUMBER `bose w = 1 / (exp w - 1)`. `one_add_inv_bose`: `1 + 1 / bose w = exp w`;
  `bose_add`: `bose (a + b) (1 + bose a + bose b) = bose a * bose b`; `bose_neg`:
  `bose (-w) = -1 - bose w`; `bose_two_mul`; `bose_eq_ratio`: the level sum `x / (1 - x)` of
  the oscillator at `x = exp (-w)` is `bose w`.
* THE CHANNEL WEIGHT. `finitePlace_w`: the weight of a finite place is `(q - 1)` times the Bose
  number at `x log q`; `finitePlace_w_add_of_bose`: its law of the composite channel from
  `bose_add`; `tree4_hidden_zero`: the sum over the four strata at the exponents `a`, `-a`, `1`
  is zero, from `bose_neg`.
* THE CLASSES OF INDEX TWO. `classDefect`, `classDefect_mixed`: for a function of the subgroups
  of a group and two homomorphisms to `ℤ/2`, the mixed identity of Lemma 1 of the spine holds
  for the pair; `sum_classDefect`; `classOf`, `index_ker_classOf`: a vector of `(ℤ/2)^d` that
  is not zero cuts a sublattice of index two of `ℤ^d`; `card_nonzero_classes`: there are
  `2 ^ d - 1` of them.

THE FIELD IT WORKS TOWARDS. The doubling step of the swap defect (Theorems B♯ and E♯ of the
spine): the two spectra on which the step is an identity, the equality case of its first
inequality, and the group law that the doubling of the oscillator shares with the channel
weight of the tree sums.

ENTERED ON THE FAST PATH (the order of 2026-12-22): PROBE AND FORGED CLAIM OWED. The module is a
root without its probe and its forged claim; both are owed.
-/

set_option autoImplicit false

namespace Aperanton.DoublingOfTheSwapDefectAsSquaringInACoordinateAndTheBoseLawOfTheChannelWeight

open SwapDefectSpine (swapDefect exp_swapDefect H1Data psi B_sharp theorem_A theorem_B_sharp
  psi_quad_inv le_of_quad_frac_le psi_nonneg psi_le_one psi_le_self)
open Aperanton.KampyleAdelicAmplitudes (finitePlace tree4)

noncomputable section

/-! ## Two levels: the doubling is the square of the ratio -/

/-- The data of a spectrum of two levels with the ratio `r` at the time `t`. -/
def twoLevel (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : H1Data where
  r_t := r
  r_2t := r ^ 2
  r_4t := r ^ 4
  hr_t := h0
  hr_2t := sq_nonneg r
  hr_4t := by positivity
  hle_mono := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  hle_sq := le_refl _

theorem exp_swapDefect_twoLevel {r : ℝ} (h0 : 0 ≤ r) :
    Real.exp (swapDefect r (r ^ 2)) - 1 = 2 * r / (1 + r ^ 2) := by
  have hd : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
  rw [exp_swapDefect r (r ^ 2) h0 (sq_nonneg r), div_sub_one hd]
  congr 1
  ring

/-- `psi` inverts the map `r ↦ 2 r / (1 + r²)` on `[0, 1]`. -/
theorem psi_twoLevel {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : psi (2 * r / (1 + r ^ 2)) = r := by
  have hd : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have hy0 : 0 ≤ 2 * r / (1 + r ^ 2) := div_nonneg (by linarith) hd.le
  have hy1 : 2 * r / (1 + r ^ 2) ≤ 1 := by
    rw [div_le_one hd]
    nlinarith [sq_nonneg (1 - r)]
  have hq := psi_quad_inv hy0 hy1
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h]
    norm_num [SwapDefectSpine.psi]
  · have hylt : 2 * r / (1 + r ^ 2) < 1 := by
      rw [div_lt_one hd]
      nlinarith [pow_pos (sub_pos.mpr h) 2]
    have hp1 : psi (2 * r / (1 + r ^ 2)) < 1 := lt_of_le_of_lt (psi_le_self hy0) hylt
    exact le_antisymm
      (le_of_quad_frac_le (psi_nonneg hy0) hp1 h0 h1 (le_of_eq hq))
      (le_of_quad_frac_le h0 h (psi_nonneg hy0) (psi_le_one hy0 hy1) (le_of_eq hq.symm))

theorem B_sharp_twoLevel {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    B_sharp (swapDefect r (r ^ 2)) = 2 * Real.log (1 + r ^ 2) := by
  unfold SwapDefectSpine.B_sharp
  rw [exp_swapDefect_twoLevel h0, psi_twoLevel h0 h1]

/-- **The law of two levels.** The defect of the doubled time is the sharp map of the defect
less `log (1 + r⁴)`. -/
theorem swapDefect_twoLevel_doubling {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    swapDefect (r ^ 2) (r ^ 4) = B_sharp (swapDefect r (r ^ 2)) - Real.log (1 + r ^ 4) := by
  rw [B_sharp_twoLevel h0 h1]
  rfl

/-- The coordinate of a defect in which the doubling of two levels is a square. -/
def levelRatio (D : ℝ) : ℝ := psi (Real.exp D - 1)

theorem levelRatio_twoLevel {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    levelRatio (swapDefect r (r ^ 2)) = r := by
  unfold levelRatio
  rw [exp_swapDefect_twoLevel h0, psi_twoLevel h0 h1]

/-- **Doubling is squaring** in the coordinate of two levels. -/
theorem levelRatio_doubling {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    levelRatio (swapDefect (r ^ 2) (r ^ 4)) = levelRatio (swapDefect r (r ^ 2)) ^ 2 := by
  have e : r ^ 4 = (r ^ 2) ^ 2 := by ring
  rw [levelRatio_twoLevel h0 h1, e, levelRatio_twoLevel (sq_nonneg r) (pow_le_one₀ h0 h1)]

/-- **The equality case of Theorem B♯.** Below `log 2`, the ratio equals `psi (exp D - 1)`
exactly when the spectrum doubles as two levels do. -/
theorem ratio_eq_psi_iff_two_level (h : H1Data) (hD : swapDefect h.r_t h.r_2t < Real.log 2) :
    h.r_t = psi (Real.exp (swapDefect h.r_t h.r_2t) - 1) ↔ h.r_2t = h.r_t ^ 2 := by
  obtain ⟨hD0, h1r, _, _⟩ := theorem_A h
  have hexp_lt2 : Real.exp (swapDefect h.r_t h.r_2t) < 2 := by
    have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    linarith [Real.exp_lt_exp.mpr hD]
  have hr1 : h.r_t ≤ 1 := by linarith
  have hexp := exp_swapDefect h.r_t h.r_2t h.hr_t h.hr_2t
  have hd : (0 : ℝ) < 1 + h.r_t ^ 2 := by positivity
  have hs : (0 : ℝ) < 1 + h.r_2t := by linarith [h.hr_2t]
  have hp : (0 : ℝ) < (1 + h.r_t) ^ 2 := pow_pos (by linarith [h.hr_t]) 2
  constructor
  · intro heq
    have heta0 : 0 ≤ Real.exp (swapDefect h.r_t h.r_2t) - 1 := by
      linarith [Real.one_le_exp hD0]
    have heta1 : Real.exp (swapDefect h.r_t h.r_2t) - 1 ≤ 1 := by linarith
    have hq := psi_quad_inv heta0 heta1
    rw [← heq, hexp] at hq
    have e1 : (1 + h.r_t) ^ 2 / (1 + h.r_t ^ 2) = 2 * h.r_t / (1 + h.r_t ^ 2) + 1 := by
      rw [div_add_one hd.ne']
      congr 1
      ring
    have e2 : (1 + h.r_t) ^ 2 / (1 + h.r_t ^ 2) = (1 + h.r_t) ^ 2 / (1 + h.r_2t) := by
      rw [e1, hq]
      ring
    rw [div_eq_div_iff hd.ne' hs.ne'] at e2
    have e3 : 1 + h.r_2t = 1 + h.r_t ^ 2 := mul_left_cancel₀ hp.ne' e2
    linarith
  · intro heq
    rw [heq, exp_swapDefect_twoLevel h.hr_t, psi_twoLevel h.hr_t hr1]

/-! ## One oscillator: the doubling is the square of `x`, and `D(2t) = log cosh D(t)` -/

theorem one_sub_sq_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 < 1 - x ^ 2 := by nlinarith

/-- The data of the levels of one oscillator, `x` the ratio of consecutive levels at the time
`t`: the sums of the powers of the ratios are `1 / (1 - x)`, `1 / (1 - x²)`, `1 / (1 - x⁴)`. -/
def boson (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) : H1Data where
  r_t := x / (1 - x)
  r_2t := x ^ 2 / (1 - x ^ 2)
  r_4t := x ^ 4 / (1 - x ^ 4)
  hr_t := div_nonneg h0 (sub_pos.mpr h1).le
  hr_2t := div_nonneg (sq_nonneg x) (one_sub_sq_pos h0 h1).le
  hr_4t := div_nonneg (by positivity) (by
    have h2 := one_sub_sq_pos h0 h1
    nlinarith [mul_nonneg (sq_nonneg x) h2.le])
  hle_mono := by
    rw [div_le_div_iff₀ (one_sub_sq_pos h0 h1) (sub_pos.mpr h1)]
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1.le)]
  hle_sq := by
    rw [div_pow, div_le_div_iff₀ (one_sub_sq_pos h0 h1) (pow_pos (sub_pos.mpr h1) 2)]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg x) h0) (sub_nonneg.mpr h1.le)]

theorem one_add_ratio {x : ℝ} (h1 : x < 1) : 1 + x / (1 - x) = 1 / (1 - x) := by
  rw [one_add_div (sub_pos.mpr h1).ne']
  congr 1
  ring

theorem exp_swapDefect_boson {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Real.exp (swapDefect (x / (1 - x)) (x ^ 2 / (1 - x ^ 2))) = (1 + x) / (1 - x) := by
  have hx : (0 : ℝ) < 1 - x := sub_pos.mpr h1
  have hx2 : (0 : ℝ) < 1 - x ^ 2 := one_sub_sq_pos h0 h1
  rw [exp_swapDefect _ _ (div_nonneg h0 hx.le) (div_nonneg (sq_nonneg x) hx2.le),
    one_add_ratio h1, one_add_ratio (x := x ^ 2) (by linarith), div_pow, div_div_div_eq,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hx.ne') one_ne_zero) hx.ne']
  ring

/-- **The law of one oscillator.** `D(2t) = log (cosh D(t))`. -/
theorem swapDefect_boson_doubling {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    swapDefect (x ^ 2 / (1 - x ^ 2)) (x ^ 4 / (1 - x ^ 4)) =
      Real.log (Real.cosh (swapDefect (x / (1 - x)) (x ^ 2 / (1 - x ^ 2)))) := by
  have hx : (0 : ℝ) < 1 - x := sub_pos.mpr h1
  have hp : (0 : ℝ) < 1 + x := by linarith
  have hx2 : (0 : ℝ) < 1 - x ^ 2 := one_sub_sq_pos h0 h1
  have e4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
  have hE := exp_swapDefect_boson h0 h1
  have hE2 := exp_swapDefect_boson (sq_nonneg x) (show x ^ 2 < 1 by linarith)
  apply Real.exp_injective
  rw [e4, hE2, Real.exp_log (Real.cosh_pos _), Real.cosh_eq, Real.exp_neg, hE, inv_div,
    div_add_div _ _ hx.ne' hp.ne', div_div,
    div_eq_div_iff hx2.ne' (mul_ne_zero (mul_ne_zero hx.ne' hp.ne') two_ne_zero)]
  ring

/-- The coordinate of a defect in which the doubling of one oscillator is a square. -/
def oscCoord (D : ℝ) : ℝ := (Real.exp D - 1) / (Real.exp D + 1)

theorem oscCoord_eq_tanh (D : ℝ) : oscCoord D = Real.tanh (D / 2) := by
  have hE : Real.exp D = Real.exp (D / 2) * Real.exp (D / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hi : Real.exp (D / 2) * (Real.exp (D / 2))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.exp_pos _).ne'
  unfold oscCoord
  rw [Real.tanh_eq, Real.exp_neg, hE, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 2 * Real.exp (D / 2) * hi

theorem oscCoord_boson {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    oscCoord (swapDefect (x / (1 - x)) (x ^ 2 / (1 - x ^ 2))) = x := by
  have hx : (0 : ℝ) < 1 - x := sub_pos.mpr h1
  have h2 : (1 : ℝ) + x + (1 - x) = 2 := by ring
  unfold oscCoord
  rw [exp_swapDefect_boson h0 h1, div_sub_one hx.ne', div_add_one hx.ne',
    div_div_div_cancel_right₀ hx.ne', h2, div_eq_iff two_ne_zero]
  ring

/-- **Doubling is squaring** in the coordinate of one oscillator. -/
theorem oscCoord_doubling {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    oscCoord (swapDefect (x ^ 2 / (1 - x ^ 2)) (x ^ 4 / (1 - x ^ 4))) =
      oscCoord (swapDefect (x / (1 - x)) (x ^ 2 / (1 - x ^ 2))) ^ 2 := by
  have hx2 : (0 : ℝ) < 1 - x ^ 2 := one_sub_sq_pos h0 h1
  have e4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
  rw [oscCoord_boson h0 h1, e4, oscCoord_boson (sq_nonneg x) (show x ^ 2 < 1 by linarith)]

theorem one_add_div_one_sub_oscCoord (D : ℝ) :
    (1 + oscCoord D) / (1 - oscCoord D) = Real.exp D := by
  have hp : (0 : ℝ) < Real.exp D + 1 := by positivity
  have h2 : Real.exp D + 1 - (Real.exp D - 1) = 2 := by ring
  unfold oscCoord
  rw [one_add_div hp.ne', one_sub_div hp.ne', div_div_div_cancel_right₀ hp.ne', h2,
    div_eq_iff two_ne_zero]
  ring

/-- The law of the oscillator lies under the sharp map: `log (cosh D) ≤ B♯(D)` below
`log 2`. -/
theorem log_cosh_le_B_sharp {D : ℝ} (hD0 : 0 ≤ D) (hD : D < Real.log 2) :
    Real.log (Real.cosh D) ≤ B_sharp D := by
  have hE1 : 1 ≤ Real.exp D := Real.one_le_exp hD0
  have hx0 : 0 ≤ oscCoord D := div_nonneg (by linarith) (by linarith)
  have hx1 : oscCoord D < 1 := by
    unfold oscCoord
    rw [div_lt_one (by linarith)]
    linarith
  have hDx : swapDefect (oscCoord D / (1 - oscCoord D))
      (oscCoord D ^ 2 / (1 - oscCoord D ^ 2)) = D := by
    apply Real.exp_injective
    rw [exp_swapDefect_boson hx0 hx1, one_add_div_one_sub_oscCoord]
  have h : swapDefect (oscCoord D ^ 2 / (1 - oscCoord D ^ 2))
      (oscCoord D ^ 4 / (1 - oscCoord D ^ 4)) ≤
      B_sharp (swapDefect (oscCoord D / (1 - oscCoord D))
        (oscCoord D ^ 2 / (1 - oscCoord D ^ 2))) :=
    (theorem_B_sharp (boson (oscCoord D) hx0 hx1)
      (show swapDefect (oscCoord D / (1 - oscCoord D))
        (oscCoord D ^ 2 / (1 - oscCoord D ^ 2)) < Real.log 2 by
        rw [hDx]
        exact hD)).2.1
  rw [swapDefect_boson_doubling hx0 hx1, hDx] at h
  exact h

/-! ## The Bose number: the law of the composite channel and the hidden zero -/

/-- The Bose number at the exponent `w`. -/
def bose (w : ℝ) : ℝ := 1 / (Real.exp w - 1)

theorem exp_sub_one_ne_zero {w : ℝ} (hw : w ≠ 0) : Real.exp w - 1 ≠ 0 :=
  sub_ne_zero.mpr fun h => hw (Real.exp_injective (h.trans Real.exp_zero.symm))

/-- The Boltzmann factor from the Bose number. -/
theorem one_add_inv_bose (w : ℝ) : 1 + (bose w)⁻¹ = Real.exp w := by
  unfold bose
  rw [one_div, inv_inv]
  ring

/-- **The law of the Bose number**: the product law of the Boltzmann factors. -/
theorem bose_add {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    bose (a + b) * (1 + bose a + bose b) = bose a * bose b := by
  have h1 := exp_sub_one_ne_zero ha
  have h2 := exp_sub_one_ne_zero hb
  have h3 : Real.exp a * Real.exp b - 1 ≠ 0 := by
    rw [← Real.exp_add]
    exact exp_sub_one_ne_zero hab
  unfold bose
  rw [Real.exp_add, one_add_div h1, div_add_div _ _ h1 h2, div_mul_div_comm,
    div_mul_div_comm, div_eq_div_iff (mul_ne_zero h3 (mul_ne_zero h1 h2)) (mul_ne_zero h1 h2)]
  ring

/-- **The reflection of the Bose number.** -/
theorem bose_neg {w : ℝ} (hw : w ≠ 0) : bose (-w) = -1 - bose w := by
  have h1 := exp_sub_one_ne_zero hw
  have h0 : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
  have hi : Real.exp w * (Real.exp w)⁻¹ = 1 := mul_inv_cancel₀ h0
  have h2 : (Real.exp w)⁻¹ - 1 ≠ 0 := by
    intro h
    have h3 : (Real.exp w)⁻¹ = 1 := by linarith
    rw [inv_eq_one] at h3
    exact h1 (by linarith)
  have hL : 1 / ((Real.exp w)⁻¹ - 1) = -Real.exp w / (Real.exp w - 1) := by
    rw [div_eq_div_iff h2 h1]
    linear_combination hi
  have hR : -1 - 1 / (Real.exp w - 1) = -Real.exp w / (Real.exp w - 1) := by
    rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]
    ring
  unfold bose
  rw [Real.exp_neg, hL, hR]

/-- The duplication of the Bose number. -/
theorem bose_two_mul {w : ℝ} (hw : w ≠ 0) : bose (2 * w) * (1 + 2 * bose w) = bose w ^ 2 := by
  have h := bose_add hw hw (fun h => hw (by linarith))
  rw [two_mul]
  linear_combination h

/-- The level sum of one oscillator is a Bose number: with `x = exp (-w)`, the sum
`x / (1 - x)` of the powers of the ratios is the Bose number at `w`. -/
theorem bose_eq_ratio {w : ℝ} (hw : 0 < w) :
    bose w = Real.exp (-w) / (1 - Real.exp (-w)) := by
  have hE : 1 < Real.exp w := Real.one_lt_exp_iff.mpr hw
  have h0 : Real.exp w ≠ 0 := (Real.exp_pos w).ne'
  have h1 : Real.exp w - 1 ≠ 0 := (sub_pos.mpr hE).ne'
  have hi : Real.exp w * (Real.exp w)⁻¹ = 1 := mul_inv_cancel₀ h0
  have h2 : 1 - (Real.exp w)⁻¹ ≠ 0 := by
    intro h
    have h3 : (Real.exp w)⁻¹ = 1 := by linarith
    rw [inv_eq_one] at h3
    linarith
  unfold bose
  rw [Real.exp_neg, div_eq_div_iff h1 h2]
  linear_combination -hi

/-! ## The channel weight of the tree sums -/

/-- The weight of a channel at a finite place is `(q - 1)` times the Bose number at the
exponent `x log q`. -/
theorem finitePlace_w {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (x : ℝ) :
    (finitePlace q hq hq1).w x = (q - 1) * bose (x * Real.log q) := by
  change (q - 1) / (q ^ x - 1) = (q - 1) * bose (x * Real.log q)
  unfold bose
  rw [Real.rpow_def_of_pos hq, mul_comm x, mul_one_div]

/-- The law of the composite channel at a finite place, from the law of the Bose number. -/
theorem finitePlace_w_add_of_bose {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {x y : ℝ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    (finitePlace q hq hq1).w (x + y) *
        (q - 1 + (finitePlace q hq hq1).w x + (finitePlace q hq hq1).w y) =
      (finitePlace q hq hq1).w x * (finitePlace q hq hq1).w y := by
  have hl : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq hq1
  have h := bose_add (mul_ne_zero hx hl) (mul_ne_zero hy hl)
    (by rw [← add_mul]; exact mul_ne_zero hxy hl)
  rw [finitePlace_w, finitePlace_w, finitePlace_w, add_mul]
  linear_combination (q - 1) ^ 2 * h

/-- **The hidden zero** at four legs: with the exponents `a`, `-a` and `1` the sum over the
four strata vanishes, by the reflection of the Bose number. -/
theorem tree4_hidden_zero {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {a : ℝ} (ha : a ≠ 0) :
    tree4 q ((finitePlace q hq hq1).w a) ((finitePlace q hq hq1).w (-a))
      ((finitePlace q hq hq1).w 1) = 0 := by
  have hl : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq hq1
  rw [(finitePlace q hq hq1).w_one, finitePlace_w, finitePlace_w, neg_mul,
    bose_neg (mul_ne_zero ha hl)]
  unfold KampyleAdelicAmplitudes.tree4
  ring

end

/-! ## The classes of index two: the mixed identity for every pair -/

/-- The defect of a function `g` of the subgroups of `A` at the class `c` and the subgroup
`L`: twice the value at `L` less the value at the kernel of the class in `L`. -/
def classDefect {A : Type*} [AddGroup A] (g : AddSubgroup A → ℝ) (c : A →+ ZMod 2)
    (L : AddSubgroup A) : ℝ :=
  2 * g L - g (L ⊓ c.ker)

/-- **The mixed identity for every pair of classes** (Lemma 1 of the spine at two axes). -/
theorem classDefect_mixed {A : Type*} [AddGroup A] (g : AddSubgroup A → ℝ)
    (c d : A →+ ZMod 2) (L : AddSubgroup A) :
    classDefect g d (L ⊓ c.ker) =
      2 * classDefect g d L - 2 * classDefect g c L + classDefect g c (L ⊓ d.ker) := by
  unfold classDefect
  rw [inf_right_comm L c.ker d.ker]
  ring

/-- The sum of the defects over a finite set of classes. -/
theorem sum_classDefect {A : Type*} [AddGroup A] (g : AddSubgroup A → ℝ)
    (S : Finset (A →+ ZMod 2)) (L : AddSubgroup A) :
    ∑ c ∈ S, classDefect g c L = 2 * S.card * g L - ∑ c ∈ S, g (L ⊓ c.ker) := by
  unfold classDefect
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The class of a vector `c` of `(ℤ/2)^d` on the lattice `ℤ^d`. -/
def classOf {d : ℕ} (c : Fin d → ZMod 2) : (Fin d → ℤ) →+ ZMod 2 where
  toFun v := ∑ i, c i * (v i : ZMod 2)
  map_zero' := by simp
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]

theorem classOf_single {d : ℕ} (c : Fin d → ZMod 2) (i : Fin d) :
    classOf c (Pi.single i 1) = c i := by
  change ∑ j, c j * ((Pi.single i (1 : ℤ) : Fin d → ℤ) j : ZMod 2) = c i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **A class that is not zero cuts a sublattice of index two.** -/
theorem index_ker_classOf {d : ℕ} {c : Fin d → ZMod 2} (hc : c ≠ 0) :
    (classOf c).ker.index = 2 := by
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := Function.ne_iff.mp hc
  have h01 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have hci : c i = 1 := h01 (c i) hi
  have hsurj : Function.Surjective (classOf c) := by
    intro z
    by_cases hz : z = 0
    · exact ⟨0, by rw [map_zero, hz]⟩
    · exact ⟨Pi.single i 1, by rw [classOf_single, hci, h01 z hz]⟩
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top,
    Nat.card_zmod]

/-- There are `2 ^ d - 1` classes that are not zero. -/
theorem card_nonzero_classes (d : ℕ) :
    (Finset.univ.erase (0 : Fin d → ZMod 2)).card = 2 ^ d - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

end Aperanton.DoublingOfTheSwapDefectAsSquaringInACoordinateAndTheBoseLawOfTheChannelWeight
