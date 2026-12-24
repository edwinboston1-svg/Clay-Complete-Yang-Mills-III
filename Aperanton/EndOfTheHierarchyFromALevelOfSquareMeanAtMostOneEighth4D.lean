/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OneZoomOfTheHierarchyInTheSquareMeanAndTheColdEndOfAChainOnEverySide4D

/-!
# The end of the hierarchy from a level of square mean at most one eighth

Namespace `Aperanton.EndOfTheHierarchyFromALevelOfSquareMeanAtMostOneEighth4D`.

`E k` stands for `zoomSq G (levelFun s β k) (4 * levelSet β k)`, the square mean from one of
the normalised fourth power of the weight of the level `k` (root 2453).

* `exp_eight_neg_log_sub_one_le`: for `0 ≤ x ≤ 1/64`,
  `exp (2 (4 (-log (1 - x)))) - 1 ≤ (512 / 55) x`.
* `zoomSq_levelFun_succ_le_pow`: ONE ZOOM BELOW THE THRESHOLD. If `E k ≤ 1/8`, then
  `E (k + 1) ≤ 87 (E k)⁴`.
* `zoomSq_levelFun_add_le`: if `E k ≤ 1/8`, then `E (k + j) ≤ (1/8) (1/5)^j` at every `j`.
* `abs_levelDefect_add_succ_le`: THE END OF THE HIERARCHY. For a continuous `s`, any `β`, a
  level `k` with `E k ≤ 1/8` and a side `L > 0`:
  `|levelDefect s β (k + j + 1) L| ≤ 6 L⁴ (1/25)^j` at every `j`.
* `levelDefect_add_three_le_of_zoomSq_le`: on the side one, the comparison at the level `k + 3`
  is at most `6 / 625 ≤ 1/80`.
* `zoomSq_le_one_eighth_of_abs_sub_le`, `abs_levelDefect_add_succ_le_of_abs_sub_le`: for `β ≥ 0`,
  a level within `B` of a constant with `exp (2 (4 levelSet β k · B)) - 1 ≤ 1/3` (at a level
  `k ≥ 1`: `B ≤ 0.0359`) has `E k ≤ 1/9`, and the end of the hierarchy follows from it.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: for `x ≤ 1/64`, `-log (1 - x) ≤ (64/63) x`,
so the exponent is at most `8/63` and `exp y - 1 ≤ (63/55) y`; `(512/55)² = 86.7`; at
`E = 1/8` the next square mean is at most `87 / 4096 = 0.0212`, a fall by the factor `5.9`. For
the weight `1 + 2 u χ` of SU(2) the threshold `E ≤ 1/8` stands near `u = 0.044` (`E` near
`64 u²`; a desk value, no kernel statement). The bound `6 L⁴ / 25^j` is `0.24`, `0.0096`,
`0.00038` on the side one at `j = 1, 2, 3`.

THE CONTROLS: at `j = 0` the second statement is the hypothesis; the true fall is of the fourth
order (`E (k + 1) ≤ 87 (E k)⁴`), the stated one is geometric; for the constant weight every
`E k` is `0` and every comparison is `0`.

THE FIELD IT WORKS TOWARDS: the end of the hierarchy of the first premise (the comparison of
the boxes at the levels tends to `0` on every side), with no hypothesis from a level of square
mean at most `1/8` on; that every setting has such a level is a statement on the levels before
it, and the bound of the curvature or of the shift on a chain stays a hypothesis.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.EndOfTheHierarchyFromALevelOfSquareMeanAtMostOneEighth4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
open Aperanton.OneZoomOfTheHierarchyInTheSquareMeanAndTheColdEndOfAChainOnEverySide4D

noncomputable section

/-- For `0 ≤ x ≤ 1/64`: `exp (2 (4 (-log (1 - x)))) - 1 ≤ (512 / 55) x`. -/
theorem exp_eight_neg_log_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 64) :
    Real.exp (2 * (4 * -Real.log (1 - x))) - 1 ≤ 512 / 55 * x := by
  have h1x : (0 : ℝ) < 1 - x := by linarith
  have hlog : -Real.log (1 - x) ≤ (1 - x)⁻¹ - 1 := by
    linarith [Real.one_sub_inv_le_log_of_pos h1x]
  have hinv : (1 - x)⁻¹ ≤ 1 + 64 / 63 * x := by
    rw [← one_div, div_le_iff₀ h1x]
    nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ 1 - 64 * x)]
  have hlog0 : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1x.le (by linarith)
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2 * (4 * -Real.log (1 - x)) := ⟨_, rfl⟩
  rw [← hy]
  have hy0 : 0 ≤ y := by rw [hy]; linarith
  have hyx : y ≤ 512 / 63 * x := by rw [hy]; linarith
  have hy1 : y ≤ 8 / 63 := by linarith
  have hone : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he1 : Real.exp y * (1 - y) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
    linarith
  have he2 : Real.exp y ≤ 63 / 55 := by
    nlinarith [mul_nonneg (Real.exp_pos y).le (by linarith : (0 : ℝ) ≤ 8 / 63 - y)]
  have he3 : Real.exp y * y ≤ 63 / 55 * y := mul_le_mul_of_nonneg_right he2 hy0
  linarith

/-- **One zoom below the threshold.** If the square mean of the level `k` is at most `1/8`,
the square mean of the level `k + 1` is at most `87` times its fourth power. -/
theorem zoomSq_levelFun_succ_le_pow {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ) (k : ℕ)
    (hE : zoomSq G (levelFun s β k) (4 * levelSet β k) ≤ 1 / 8) :
    zoomSq G (levelFun s β (k + 1)) (4 * levelSet β (k + 1)) ≤
      87 * zoomSq G (levelFun s β k) (4 * levelSet β k) ^ 4 := by
  have hE0 := zoomSq_nonneg G (levelFun s β k) (4 * levelSet β k)
  have h := zoomSq_levelFun_succ_le hs β k (by linarith)
  generalize zoomSq G (levelFun s β k) (4 * levelSet β k) = E at hE hE0 h ⊢
  have hx0 : 0 ≤ E ^ 2 := sq_nonneg E
  have hx1 : E ^ 2 ≤ 1 / 64 := by nlinarith [mul_nonneg hE0 (sub_nonneg.mpr hE)]
  have hb := exp_eight_neg_log_sub_one_le hx0 hx1
  have hb0 : 0 ≤ Real.exp (2 * (4 * -Real.log (1 - E ^ 2))) - 1 := by
    have hl : Real.log (1 - E ^ 2) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have hy0 : 0 ≤ 2 * (4 * -Real.log (1 - E ^ 2)) := by linarith
    linarith [Real.one_le_exp hy0]
  calc zoomSq G (levelFun s β (k + 1)) (4 * levelSet β (k + 1))
      ≤ (Real.exp (2 * (4 * -Real.log (1 - E ^ 2))) - 1) ^ 2 := h
    _ ≤ (512 / 55 * E ^ 2) ^ 2 := pow_le_pow_left₀ hb0 hb 2
    _ ≤ 87 * E ^ 4 := by nlinarith [sq_nonneg (E ^ 2)]

/-- **The square means below the threshold fall geometrically.** If the square mean of the
level `k` is at most `1/8`, the square mean of the level `k + j` is at most `(1/8) (1/5)^j`. -/
theorem zoomSq_levelFun_add_le {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ) (k : ℕ)
    (hE : zoomSq G (levelFun s β k) (4 * levelSet β k) ≤ 1 / 8) (j : ℕ) :
    zoomSq G (levelFun s β (k + j)) (4 * levelSet β (k + j)) ≤ 1 / 8 * (1 / 5) ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, mul_one]
    exact hE
  | succ j ih =>
    have hE0 := zoomSq_nonneg G (levelFun s β (k + j)) (4 * levelSet β (k + j))
    obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (1 / 5) ^ j := ⟨_, rfl⟩
    have hp0 : 0 ≤ p := by rw [hp]; positivity
    have hp1 : p ≤ 1 := by
      rw [hp]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    rw [← hp] at ih
    have h18 : zoomSq G (levelFun s β (k + j)) (4 * levelSet β (k + j)) ≤ 1 / 8 := by
      linarith [ih, hp1]
    have hstep : zoomSq G (levelFun s β (k + (j + 1))) (4 * levelSet β (k + (j + 1))) ≤
        87 * zoomSq G (levelFun s β (k + j)) (4 * levelSet β (k + j)) ^ 4 :=
      zoomSq_levelFun_succ_le_pow hs β (k + j) h18
    have hE4 : zoomSq G (levelFun s β (k + j)) (4 * levelSet β (k + j)) ^ 4 ≤
        1 / 4096 * p ^ 4 := by
      have h := pow_le_pow_left₀ hE0 ih 4
      have e4 : (1 / 8 * p) ^ 4 = 1 / 4096 * p ^ 4 := by ring
      rw [e4] at h
      exact h
    have hp4 : p ^ 4 ≤ p := by
      have h3 : 0 ≤ p * (1 - p) * (1 + p + p ^ 2) :=
        mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1)) (by positivity)
      nlinarith [h3]
    rw [pow_succ, ← hp]
    linarith [hstep, hE4, hp4, hp0]

/-- **The end of the hierarchy.** For a continuous `s`, a level `k` whose square mean is at
most `1/8` and a side `L > 0`: the comparison of the boxes of the side `L` at the level
`k + j + 1` is at most `6 L⁴ (1/25)^j` in absolute value, at every `j`. -/
theorem abs_levelDefect_add_succ_le {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ) (k : ℕ)
    (hE : zoomSq G (levelFun s β k) (4 * levelSet β k) ≤ 1 / 8) (j L : ℕ) [NeZero L] :
    |levelDefect s β (k + j + 1) L| ≤ 6 * (L : ℝ) ^ 4 * (1 / 25) ^ j := by
  have hEj := zoomSq_levelFun_add_le hs β k hE j
  have hE0 := zoomSq_nonneg G (levelFun s β (k + j)) (4 * levelSet β (k + j))
  have hq1 : ((1 : ℝ) / 5) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h18 : zoomSq G (levelFun s β (k + j)) (4 * levelSet β (k + j)) ≤ 1 / 8 := by
    linarith [hEj, hq1]
  have hend := abs_levelDefect_succ_le hs β (k + j) (by linarith [h18]) L
  generalize zoomSq G (levelFun s β (k + j)) (4 * levelSet β (k + j)) = E at hEj hE0 h18 hend
  have hx0 : 0 ≤ E ^ 2 := sq_nonneg E
  have hx1 : E ^ 2 ≤ 1 / 2 := by nlinarith [mul_nonneg hE0 (sub_nonneg.mpr h18)]
  have hlog := neg_log_one_sub_le_two_mul hx0 hx1
  have hE2 : E ^ 2 ≤ 1 / 64 * (1 / 25) ^ j := by
    have h := pow_le_pow_left₀ hE0 hEj 2
    have e : (1 / 8 * (1 / 5 : ℝ) ^ j) ^ 2 = 1 / 64 * (1 / 25) ^ j := by
      rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
      norm_num
    rw [e] at h
    exact h
  have hL : (0 : ℝ) ≤ (L : ℝ) ^ 4 := by positivity
  calc |levelDefect s β (k + j + 1) L|
      ≤ 192 * (-Real.log (1 - E ^ 2)) * (L : ℝ) ^ 4 := hend
    _ ≤ 192 * (2 * E ^ 2) * (L : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hL
    _ ≤ 192 * (2 * (1 / 64 * (1 / 25) ^ j)) * (L : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE2 (by norm_num))
            (by norm_num)) hL
    _ = 6 * (L : ℝ) ^ 4 * (1 / 25) ^ j := by ring

/-- **On the side one the level three zooms after the threshold is cold.** If the square mean
of the level `k` is at most `1/8`, the comparison of the boxes of the side one at the level
`k + 3` is at most `1/80`. -/
theorem levelDefect_add_three_le_of_zoomSq_le {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ) (k : ℕ)
    (hE : zoomSq G (levelFun s β k) (4 * levelSet β k) ≤ 1 / 8) :
    levelDefect s β (k + 3) 1 ≤ 1 / 80 := by
  have h := abs_levelDefect_add_succ_le hs β k hE 2 1
  have h2 : levelDefect s β (k + 2 + 1) 1 ≤ 6 * ((1 : ℕ) : ℝ) ^ 4 * (1 / 25) ^ 2 :=
    (le_abs_self _).trans h
  have e : (6 : ℝ) * ((1 : ℕ) : ℝ) ^ 4 * (1 / 25) ^ 2 ≤ 1 / 80 := by norm_num
  exact h2.trans e

/-- **A level near a constant stands below the threshold.** For a continuous `s`, `β ≥ 0` and a
level `k` whose class function is within `B` of a constant at every point, with
`exp (2 (4 levelSet β k · B)) - 1 ≤ 1/3`: the square mean of the level `k` is at most `1/8`. -/
theorem zoomSq_le_one_eighth_of_abs_sub_le {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (k : ℕ) {c B : ℝ} (hB : ∀ g : G, |levelFun s β k g - c| ≤ B)
    (hsmall : Real.exp (2 * (4 * levelSet β k * B)) - 1 ≤ 1 / 3) :
    zoomSq G (levelFun s β k) (4 * levelSet β k) ≤ 1 / 8 := by
  have hτ : 0 ≤ 4 * levelSet β k := mul_nonneg (by norm_num) (levelSet_nonneg hβ k)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1)
  have h := zoomSq_le_of_abs_sub_le (continuous_levelFun hs β k) hB hτ
  have hy0 : 0 ≤ 2 * (4 * levelSet β k * B) := mul_nonneg (by norm_num) (mul_nonneg hτ hB0)
  have h0 : 0 ≤ Real.exp (2 * (4 * levelSet β k * B)) - 1 := by
    linarith [Real.one_le_exp hy0]
  calc zoomSq G (levelFun s β k) (4 * levelSet β k)
      ≤ (Real.exp (2 * (4 * levelSet β k * B)) - 1) ^ 2 := h
    _ ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ h0 hsmall 2
    _ ≤ 1 / 8 := by norm_num

/-- **The end of the hierarchy from a level near a constant.** Under the hypotheses of
`zoomSq_le_one_eighth_of_abs_sub_le`, on every side `L > 0`:
`|levelDefect s β (k + j + 1) L| ≤ 6 L⁴ (1/25)^j` at every `j`. -/
theorem abs_levelDefect_add_succ_le_of_abs_sub_le {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (k : ℕ) {c B : ℝ} (hB : ∀ g : G, |levelFun s β k g - c| ≤ B)
    (hsmall : Real.exp (2 * (4 * levelSet β k * B)) - 1 ≤ 1 / 3) (j L : ℕ) [NeZero L] :
    |levelDefect s β (k + j + 1) L| ≤ 6 * (L : ℝ) ^ 4 * (1 / 25) ^ j :=
  abs_levelDefect_add_succ_le hs β k
    (zoomSq_le_one_eighth_of_abs_sub_le hs hβ k hB hsmall) j L

end

end Aperanton.EndOfTheHierarchyFromALevelOfSquareMeanAtMostOneEighth4D
