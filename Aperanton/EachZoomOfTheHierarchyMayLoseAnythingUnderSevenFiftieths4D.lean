/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.EveryLevelOfAnOddClassStandsTwiceAndTheBarSevenFiftieths4D
import Aperanton.TheOpenStepOneZoomAtATime4D

/-!
# Each zoom of the hierarchy may lose anything under seven fiftieths
(`Aperanton.EachZoomOfTheHierarchyMayLoseAnythingUnderSevenFiftieths4D`)

A weight of a square that is reached by weights with finitely many ways has a transfer matrix, and a
quarter of a turn of a doubled side of the slice commutes with it. Its square is the half turn, so
on the states that are odd under the half turn it is a real matrix whose square is `-1`, and every
level of an odd class stands at least twice. With this the doubling law of the box holds for every
such weight at the wider bar `7/50`, and so at every level of the hierarchy of zooms.

WHAT IT HOLDS.

1. `pairs_of_box`: for every weight with finitely many ways, on a class of the slice that is odd
   under the half turn of a side whose half is even, the sum of the squares of the levels, each to
   any power, is at most half the square of their sum.
2. `totOf_law_pairs`, `reached_law_pairs`, `defect_double_pairs`: for every reached weight a box
   that keeps `A < 7/50` keeps at most `71/10 A ^ 2` after one doubling in every direction, and a
   box that keeps less than `885/10000` keeps at most `33/1000` after it.
3. `cold_of_box_under_seven_fiftieths`: a box under `7/50` is cold, six doublings later.
4. `cold_back_through_a_wider_step`, `losesLessThanATenth_of_wider`, `cold_of_each_wider_step`: cold
   passes back through a step that loses anything under `7/50` in boxes as large as we like, with
   any factor, and such a step loses less than a tenth in other boxes.
5. `cold_of_each_wider_step_at_one_box`, `cold_of_each_loss_at_one_box`: with every box named each
   step may lose `55/1000`, in the place of `1/38`, and the losses of the steps are not added.
6. `levelDefect_double_pairs`, `levelLoses_of_wider`, `levelLoses_of_wider_curvature`,
   `cold_box_of_a_loss_at_every_level`, `wilson_cold_levels_of_each_wider_zoom`,
   `unboundedCold_of_each_wider_zoom`: the same at the levels of the hierarchy of zooms; along the
   move of one zoom a curvature down to any `-w` with `w < 28/100` is enough, in the place of
   `21/100`.
7. `cold_beyond_every_bound_of_wider_steps`: a step along the setting may lose as much.
8. `one_zoom_keeps_seven_fiftieths`: where no box is cold at the first setting there is one zoom
   with every box at `7/50` or more before it and large boxes near `0` after it.

FROM WHICH HYPOTHESES. A compact group; a weight of a square that is a limit, under one bound, of
weights that split into finitely many products (Wilson's weight at every setting `β ≥ 0` and every
level of its hierarchy are such weights); for (4) a cold box after the step and the bound of the
loss in boxes as large as we like.

THE CONSTANTS AT THE VALUES THEIR HYPOTHESES FORCE. At `A = 885/10000` the levels of the slice with
no side doubled have a sum at most `1.04638` times the top; the three doublings give the squares
under the top at most `1.685`, `3.273`, `7.683` times `0.04638 ^ 2`, the last `0.01653`, and twice
the logarithm of `1.01653` is `0.0328`, under `33/1000`. So `33/1000 + 55/1000 = 88/1000`, under
`885/10000`, comes back to `33/1000`.

THE CONTROLS. The comparison `log 2` of two equal states is kept by every doubling and is above
every bar here; without the pairs the most that a step may lose at one named box is `385/10000`.

THE FIELD IT WORKS TOWARDS. The cold schedule, the first premise of the end statement of SU(2): cold
boxes at settings beyond every bound follow when each zoom loses less than `7/50` by itself.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Finset

namespace Aperanton.ZoomSevenFiftieths4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.FifteenDoubles4D
open Aperanton.BarSevenFiftieths4D Aperanton.EachZoom4D
open Aperanton.ClayYangMillsDefs (IsCompactConnectedSimpleLieGroup)
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.ColdGainOneTargetWeakCoupling4D (ColdCoupling)
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (moveCurv swapDefect4D_le_convLog_of_le_moveCurv)
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
  (levelSet levelSet_succ levelSet_nonneg levelFun levelFun_succ continuous_levelFun levelFun_conj
    levelDefect levelDefect_zero)
open Aperanton.EndOfTheHierarchyOfACompactConnectedGroup4D (zoomLog)

noncomputable section

/-! ## The three doublings from a lower start -/

section Numbers

/-- What a comparison at most `885/10000` says about the levels of the first slice. -/
lemma start_low {a q A : ℝ} (ha0 : 0 ≤ a) (hq0 : 0 ≤ q) (hqa : q ≤ a) (hqa2 : q ≤ a ^ 2)
    (hA : A = 2 * Real.log (1 + a) - Real.log (1 + q)) (hA1 : A ≤ 885 / 10000) :
    a ≤ 4638 / 100000 := by
  have h1 : 2 * a / (a + 2) ≤ Real.log (1 + a) := Real.le_log_one_add_of_nonneg ha0
  have h2 : Real.log (1 + q) ≤ Real.log (1 + a) := Real.log_le_log (by linarith) (by linarith)
  have h3 : Real.log (1 + q) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + q by linarith); linarith
  have h4 : a ≤ 93 / 1000 := by
    have h5 : 2 * a / (a + 2) ≤ 885 / 10000 := by linarith
    rw [div_le_iff₀ (by linarith)] at h5; linarith
  have h6 : 4 * a / (a + 2) - a ^ 2 ≤ A := by
    have : 4 * a / (a + 2) = 2 * (2 * a / (a + 2)) := by ring
    rw [this, hA]; linarith
  have h8 : 4 * a / (a + 2) ≤ 885 / 10000 + a ^ 2 := by linarith
  rw [div_le_iff₀ (by linarith)] at h8
  by_contra hcon; push Not at hcon
  have s : 0 ≤ a - 4638 / 100000 := by linarith
  have w : 0 ≤ 93 / 1000 - a := by linarith
  nlinarith [mul_nonneg s w, mul_nonneg (mul_nonneg s w) ha0]

/-- The doubling of the time from the lower start, in numbers. -/
lemma last_numbers_low {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 16528 / 1000000) :
    2 * Real.log (1 + q) ≤ 33 / 1000 := by
  have h5 : (0 : ℝ) < 1 + 16528 / 1000000 := by norm_num
  have h1 : Real.log (1 + q) ≤ Real.log (1 + 16528 / 1000000) :=
    Real.log_le_log (by linarith) (by linarith)
  have h2 : 2 * Real.log (1 + 16528 / 1000000) ≤
      (1 + 16528 / 1000000 : ℝ) - (1 + 16528 / 1000000 : ℝ)⁻¹ := by
    have h3 := Real.self_le_sinh_iff.mpr
      (Real.log_nonneg (show (1 : ℝ) ≤ 1 + 16528 / 1000000 by norm_num))
    rw [Real.sinh_log h5] at h3
    linarith
  have h4 : (1 + 16528 / 1000000 : ℝ) - (1 + 16528 / 1000000 : ℝ)⁻¹ ≤ 33 / 1000 := by norm_num
  linarith

end Numbers

section Law

set_option maxHeartbeats 1600000 in
-- three doublings with their numbers in one piece: more steps than the default allows
/-- **THE THREE DOUBLINGS WITH THE ODD LEVELS IN PAIRS, FROM A LOWER START.** `x0`: the levels of
the slice whose sides are all short, `x1`, `x2`, `x3`: those of the slices with one, two and three
sides doubled. -/
theorem law_of_levels_low {J0 J1 J2 J3 : Type*} [Fintype J0] [Fintype J1] [Fintype J2]
    [Fintype J3] (x0 : J0 → ℝ) (x1 : J1 → ℝ) (x2 : J2 → ℝ) (x3 : J3 → ℝ)
    (p0 : ∀ j, 0 ≤ x0 j) (p1 : ∀ j, 0 ≤ x1 j) (p2 : ∀ j, 0 ≤ x2 j) (p3 : ∀ j, 0 ≤ x3 j)
    (e1 : J1 → Fin 1 → ZMod 2) (e2 : J2 → Fin 2 → ZMod 2) (e3 : J3 → Fin 3 → ZMod 2)
    (hpos : 0 < ∑ j, x0 j)
    (sq1 : ∑ j, x1 j ^ 2 = ∑ i, x0 i ^ 4) (sq2 : ∑ j, x2 j ^ 2 = ∑ i, x1 i ^ 4)
    (sq3 : ∑ j, x3 j ^ 2 = ∑ i, x2 i ^ 4)
    (l1 : ∑ j, x1 j ≤ (∑ i, x0 i) ^ 2) (l2 : ∑ j, x2 j ≤ (∑ i, x1 i) ^ 2)
    (l3 : ∑ j, x3 j ≤ (∑ i, x2 i) ^ 2)
    (s1 : ∀ h : Fin 1 → ZMod 2, h ≠ 0 → ∃ s : J0 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x0 i ^ 2 ∧ ∑ j, ch (e1 j) h * x1 j = ∑ i, s i * x0 i ^ 2)
    (s2 : ∀ h : Fin 2 → ZMod 2, h ≠ 0 → ∃ s : J1 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x1 i ^ 2 ∧ ∑ j, ch (e2 j) h * x2 j = ∑ i, s i * x1 i ^ 2)
    (s3 : ∀ h : Fin 3 → ZMod 2, h ≠ 0 → ∃ s : J2 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x2 i ^ 2 ∧ ∑ j, ch (e3 j) h * x3 j = ∑ i, s i * x2 i ^ 2)
    (pr1 : ∀ f : Fin 1 → ZMod 2, f ≠ 0 →
      ∑ j with e1 j = f, x1 j ^ 2 ≤ 1 / 2 * (∑ j with e1 j = f, x1 j) ^ 2)
    (pr2 : ∀ f : Fin 2 → ZMod 2, f ≠ 0 →
      ∑ j with e2 j = f, x2 j ^ 2 ≤ 1 / 2 * (∑ j with e2 j = f, x2 j) ^ 2)
    (pr3 : ∀ f : Fin 3 → ZMod 2, f ≠ 0 →
      ∑ j with e3 j = f, x3 j ^ 2 ≤ 1 / 2 * (∑ j with e3 j = f, x3 j) ^ 2)
    (hA : 2 * Real.log (∑ j, x0 j) - Real.log (∑ j, x0 j ^ 2) ≤ 885 / 10000) :
    2 * Real.log (∑ j, x3 j ^ 2) - Real.log (∑ j, x3 j ^ 4) ≤ 33 / 1000 := by
  classical
  set A := 2 * Real.log (∑ j, x0 j) - Real.log (∑ j, x0 j ^ 2) with hAdef
  -- the first slice
  have hne : (univ : Finset J0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hpos; simp at hpos
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image univ x0 hne
  have hl0 : 0 < x0 i0 := by
    by_contra hneg; push Not at hneg
    have : ∑ j, x0 j ≤ 0 := Finset.sum_nonpos fun j hj => (hi0 j hj).trans hneg
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = (∑ j, x0 j) / x0 i0 - 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (∑ j, x0 j ^ 2) / x0 i0 ^ 2 - 1 := ⟨_, rfl⟩
  have sa : ∑ j, x0 j = x0 i0 * (1 + a) := by rw [ha]; field_simp; ring
  have sq : ∑ j, x0 j ^ 2 = x0 i0 ^ 2 * (1 + q) := by rw [hq]; field_simp; ring
  have ta : ∑ j ∈ univ.erase i0, x0 j = x0 i0 * a := by
    have := under_top x0 i0; rw [sa] at this; linarith
  have tq : ∑ j ∈ univ.erase i0, x0 j ^ 2 = x0 i0 ^ 2 * q := by
    have := under_top (fun j => x0 j ^ 2) i0; rw [sq] at this; linarith
  have ha0 : 0 ≤ a := by
    have h1 : 0 ≤ x0 i0 * a := by rw [← ta]; exact Finset.sum_nonneg fun j _ => p0 j
    exact nonneg_of_mul_nonneg_right h1 hl0
  have hq0 : 0 ≤ q := by
    have h1 : 0 ≤ x0 i0 ^ 2 * q := by rw [← tq]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  have hqa : q ≤ a := by
    have h1 : x0 i0 ^ 2 * q ≤ x0 i0 * (x0 i0 * a) := by
      rw [← tq, ← ta, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        rw [_root_.sq]; exact mul_le_mul_of_nonneg_right (hi0 j (mem_univ j)) (p0 j)
    have h2 : x0 i0 ^ 2 * q ≤ x0 i0 ^ 2 * a := by
      linarith [(by ring : x0 i0 * (x0 i0 * a) = x0 i0 ^ 2 * a)]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hqa2 : q ≤ a ^ 2 := by
    have h1 : x0 i0 ^ 2 * q ≤ x0 i0 ^ 2 * a ^ 2 := by
      rw [← tq]
      refine (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => p0 j).trans (le_of_eq ?_)
      rw [ta]; ring
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hAe : A = 2 * Real.log (1 + a) - Real.log (1 + q) := by
    rw [hAdef, sa, sq, Real.log_mul hl0.ne' (by linarith),
      Real.log_mul (by positivity) (by linarith), Real.log_pow]
    push_cast; ring
  have haM := start_low ha0 hq0 hqa hqa2 hAe hA
  have haM2 : a ^ 2 ≤ (4638 / 100000) ^ 2 := by gcongr
  -- one side
  obtain ⟨j1, hj1, R1, q1, sR1, sq1', hR1, hq1, hqR1, h11, h12⟩ :=
    one_step_pairs x1 x0 p1 p0 e1 sq1 l1 s1 pr1 i0 hl0 (ρ := 1 * a) (κ := 1 * a ^ 2) (by linarith)
      (by rw [sa]; linarith) (by rw [sq]; gcongr; linarith) (by nlinarith)
      (by
        have : (1 + 1 * a) ^ 4 ≤ (1 + 1 * (4638 / 100000 : ℝ)) ^ 4 := by gcongr
        exact this.trans (by norm_num))
  have f1 : R1 ≤ 20 / 100 := first_bound (r := 1) (M := 4638 / 100000) (by norm_num) ha0 haM hR1
    hqR1 h11 (by norm_num)
  obtain ⟨w1, v1⟩ := num_step_pairs (N := 2 ^ 1) (r := 1) (c := 1) (rr := 2090 / 1000)
    (cc := 1685 / 1000) (Q := 20 / 100) (M := 4638 / 100000) (by norm_num) (by norm_num)
    (by norm_num) ha0 haM hR1 hq1 (hqR1.trans f1) h11 h12 rfl rfl rfl rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- two sides
  obtain ⟨j2, hj2, R2, q2, sR2, sq2', hR2, hq2, hqR2, h21, h22⟩ :=
    one_step_pairs x2 x1 p2 p1 e2 sq2 l2 s2 pr2 j1 hj1 (ρ := 2090 / 1000 * a)
      (κ := 1685 / 1000 * a ^ 2) (by positivity) (by rw [sR1]; gcongr) (by rw [sq1']; gcongr)
      (by nlinarith)
      (by
        have : (1 + 2090 / 1000 * a) ^ 4 ≤ (1 + 2090 / 1000 * (4638 / 100000 : ℝ)) ^ 4 := by gcongr
        exact this.trans (by norm_num))
  have f2 : R2 ≤ 45 / 100 := first_bound (r := 2090 / 1000) (M := 4638 / 100000) (by norm_num) ha0
    haM hR2 hqR2 h21 (by norm_num)
  obtain ⟨w2, v2⟩ := num_step_pairs (N := 2 ^ 2) (r := 2090 / 1000) (c := 1685 / 1000)
    (rr := 4474 / 1000) (cc := 3273 / 1000) (Q := 45 / 100) (M := 4638 / 100000) (by norm_num)
    (by norm_num) (by norm_num) ha0 haM hR2 hq2 (hqR2.trans f2) h21 h22 rfl rfl rfl rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- three sides
  obtain ⟨j3, hj3, R3, q3, sR3, sq3', hR3, hq3, hqR3, h31, h32⟩ :=
    one_step_pairs x3 x2 p3 p2 e3 sq3 l3 s3 pr3 j2 hj2 (ρ := 4474 / 1000 * a)
      (κ := 3273 / 1000 * a ^ 2) (by positivity) (by rw [sR2]; gcongr) (by rw [sq2']; gcongr)
      (by nlinarith)
      (by
        have : (1 + 4474 / 1000 * a) ^ 4 ≤ (1 + 4474 / 1000 * (4638 / 100000 : ℝ)) ^ 4 := by gcongr
        exact this.trans (by norm_num))
  have f3 : R3 ≤ 113 / 100 := first_bound (r := 4474 / 1000) (M := 4638 / 100000) (by norm_num) ha0
    haM hR3 hqR3 h31 (by norm_num)
  obtain ⟨w3, v3⟩ := num_step_pairs (N := 2 ^ 3) (r := 4474 / 1000) (c := 3273 / 1000)
    (rr := 10137 / 1000) (cc := 7683 / 1000) (Q := 113 / 100) (M := 4638 / 100000) (by norm_num)
    (by norm_num) (by norm_num) ha0 haM hR3 hq3 (hqR3.trans f3) h31 h32 rfl rfl rfl rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- the doubling of the time
  have t1 : (x3 j3 ^ 2) ^ 2 ≤ ∑ j, x3 j ^ 4 := by
    have := Finset.single_le_sum (f := fun j => x3 j ^ 4) (fun j _ => by positivity) (mem_univ j3)
    refine le_trans (le_of_eq ?_) this; ring
  have t2 : 2 * Real.log (∑ j, x3 j ^ 2) - Real.log (∑ j, x3 j ^ 4) ≤ 2 * Real.log (1 + q3) := by
    have h1 := Real.log_le_log (by positivity) t1
    rw [Real.log_pow] at h1
    rw [sq3', Real.log_mul (by positivity) (by linarith)]
    push_cast at h1; linarith
  have haM3 : 7683 / 1000 * a ^ 2 ≤ 16528 / 1000000 := by
    calc 7683 / 1000 * a ^ 2 ≤ 7683 / 1000 * (4638 / 100000) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  exact t2.trans (last_numbers_low hq3 (w3.trans haM3))

/-- The two laws of the levels in one statement. -/
theorem law_of_levels_both {J0 J1 J2 J3 : Type*} [Fintype J0] [Fintype J1] [Fintype J2]
    [Fintype J3] (x0 : J0 → ℝ) (x1 : J1 → ℝ) (x2 : J2 → ℝ) (x3 : J3 → ℝ)
    (p0 : ∀ j, 0 ≤ x0 j) (p1 : ∀ j, 0 ≤ x1 j) (p2 : ∀ j, 0 ≤ x2 j) (p3 : ∀ j, 0 ≤ x3 j)
    (e1 : J1 → Fin 1 → ZMod 2) (e2 : J2 → Fin 2 → ZMod 2) (e3 : J3 → Fin 3 → ZMod 2)
    (hpos : 0 < ∑ j, x0 j)
    (sq1 : ∑ j, x1 j ^ 2 = ∑ i, x0 i ^ 4) (sq2 : ∑ j, x2 j ^ 2 = ∑ i, x1 i ^ 4)
    (sq3 : ∑ j, x3 j ^ 2 = ∑ i, x2 i ^ 4)
    (l1 : ∑ j, x1 j ≤ (∑ i, x0 i) ^ 2) (l2 : ∑ j, x2 j ≤ (∑ i, x1 i) ^ 2)
    (l3 : ∑ j, x3 j ≤ (∑ i, x2 i) ^ 2)
    (s1 : ∀ h : Fin 1 → ZMod 2, h ≠ 0 → ∃ s : J0 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x0 i ^ 2 ∧ ∑ j, ch (e1 j) h * x1 j = ∑ i, s i * x0 i ^ 2)
    (s2 : ∀ h : Fin 2 → ZMod 2, h ≠ 0 → ∃ s : J1 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x1 i ^ 2 ∧ ∑ j, ch (e2 j) h * x2 j = ∑ i, s i * x1 i ^ 2)
    (s3 : ∀ h : Fin 3 → ZMod 2, h ≠ 0 → ∃ s : J2 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x2 i ^ 2 ∧ ∑ j, ch (e3 j) h * x3 j = ∑ i, s i * x2 i ^ 2)
    (pr1 : ∀ f : Fin 1 → ZMod 2, f ≠ 0 →
      ∑ j with e1 j = f, x1 j ^ 2 ≤ 1 / 2 * (∑ j with e1 j = f, x1 j) ^ 2)
    (pr2 : ∀ f : Fin 2 → ZMod 2, f ≠ 0 →
      ∑ j with e2 j = f, x2 j ^ 2 ≤ 1 / 2 * (∑ j with e2 j = f, x2 j) ^ 2)
    (pr3 : ∀ f : Fin 3 → ZMod 2, f ≠ 0 →
      ∑ j with e3 j = f, x3 j ^ 2 ≤ 1 / 2 * (∑ j with e3 j = f, x3 j) ^ 2) :
    (2 * Real.log (∑ j, x0 j) - Real.log (∑ j, x0 j ^ 2) ≤ 7 / 50 →
      2 * Real.log (∑ j, x3 j ^ 2) - Real.log (∑ j, x3 j ^ 4)
        ≤ 71 / 10 * (2 * Real.log (∑ j, x0 j) - Real.log (∑ j, x0 j ^ 2)) ^ 2) ∧
    (2 * Real.log (∑ j, x0 j) - Real.log (∑ j, x0 j ^ 2) ≤ 885 / 10000 →
      2 * Real.log (∑ j, x3 j ^ 2) - Real.log (∑ j, x3 j ^ 4) ≤ 33 / 1000) :=
  ⟨fun hA ↦ law_of_levels_pairs x0 x1 x2 x3 p0 p1 p2 p3 e1 e2 e3 hpos sq1 sq2 sq3 l1 l2 l3 s1 s2 s3
      pr1 pr2 pr3 hA,
    fun hA ↦ law_of_levels_low x0 x1 x2 x3 p0 p1 p2 p3 e1 e2 e3 hpos sq1 sq2 sq3 l1 l2 l3 s1 s2 s3
      pr1 pr2 pr3 hA⟩

end Law

/-! ## The pairs for every weight with finitely many ways -/

section Slice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The half turns of a slice with the half sides `m`, as matrices on its states. -/
def halfOf (W : Ways G) (m : Fin 3 → ℕ) [DecidableEq (SliceWay (fun a ↦ 2 * m a) W)]
    (h : Fin 3 → ZMod 2) :
    Matrix (SliceWay (fun a ↦ 2 * m a) W) (SliceWay (fun a ↦ 2 * m a) W) ℝ :=
  turnOf W (turn (fun a ↦ 2 * m a) (half m h))

/-- **THE LEVELS OF AN ODD CLASS OF A SLICE STAND IN PAIRS**, for every weight with finitely many
ways. The slice has the half sides `m`, the half of the side `i` even; `lam` are the levels with
their signs. On a class `e` that is odd under the half turn of the side `i` the squares of the
levels, each to the power `L`, have at most half the square of the sum. -/
theorem pairs_of_box (W : Ways G) (m : Fin 3 → ℕ) [∀ a, NeZero (2 * m a)]
    (lam : (Fin 3 → ZMod 2) × SliceWay (fun a ↦ 2 * m a) W → ℝ)
    (hlam : ∀ (L : ℕ) [NeZero L] (h : Fin 3 → ZMod 2),
      totOf W.wt L (fun a ↦ 2 * m a) (half m h) = ∑ j, ch j.1 h * lam j ^ L)
    (L : ℕ) [NeZero L] {i : Fin 3} {c : ℕ} (hi : m i = 2 * c) {e : Fin 3 → ZMod 2}
    (he : e i = 1) :
    ∑ t, (lam (e, t) ^ L) ^ 2 ≤ 1 / 2 * (∑ t, lam (e, t) ^ L) ^ 2 := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Matrix (SliceWay (fun a ↦ 2 * m a) W)
      (SliceWay (fun a ↦ 2 * m a) W) ℝ, T = step (fun a ↦ 2 * m a) W := ⟨_, rfl⟩
  have hTp : T.PosSemidef := by
    rw [hT]
    exact step_posSemidef _ W
  have hPadd : ∀ h k, halfOf W m (h + k) = halfOf W m h * halfOf W m k := fun h k ↦ by
    unfold halfOf
    rw [turn_half_add, turnOf_add]
  have hPT : ∀ h, (halfOf W m h).transpose = halfOf W m h := fun h ↦
    turnOf_transpose _ (by
      rw [← turn_half_add]
      have h1 : h + h = 0 := by funext a; exact CharTwo.add_self_eq_zero _
      rw [h1, turn_half_zero])
  have hPc : ∀ h, Commute (halfOf W m h) T := fun h ↦ by
    rw [hT]
    exact turnOf_comm _ W _
  -- the levels of a class as traces
  have hsum : ∀ (L' : ℕ) [NeZero L'],
      ∑ t, lam (e, t) ^ L' = (T ^ L' * part (halfOf W m) e).trace := by
    intro L' _
    have h1 : ∀ h, (T ^ L' * halfOf W m h).trace = ∑ j, ch j.1 h * lam j ^ L' := by
      intro h
      rw [← hlam L' h, hT]
      exact (totOf_eq_trace_pow W L' _ (half m h)).symm
    rw [trace_mul_part]
    simp_rw [h1]
    exact (sum_class (fun j ↦ lam j ^ L') e).symm
  -- the quarter turn
  obtain ⟨u, hu⟩ : ∃ u : Site3D (fun a ↦ 2 * m a),
      u + u = turn (fun a ↦ 2 * m a) (half m (Pi.single i 1)) :=
    ⟨_, quarter_add_quarter m i hi⟩
  have hJJ : turnOf W u * turnOf W u = halfOf W m (Pi.single i 1) := by
    unfold halfOf
    rw [← turnOf_add, hu]
  have hJT : Commute (turnOf W u) T := by
    rw [hT]
    exact turnOf_comm _ W u
  have hJP : ∀ h, halfOf W m h * turnOf W u = turnOf W u * halfOf W m h := fun h ↦ by
    unfold halfOf
    rw [← turnOf_add, ← turnOf_add, add_comm]
  have hch : ch e (Pi.single i 1) = -1 := by
    unfold ch
    rw [Finset.prod_eq_single i]
    · rw [Pi.single_eq_same, he, mul_one, sg_one]
    · intro a _ ha
      rw [Pi.single_eq_of_ne ha, mul_zero, sg_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h1 := trace_sq_part_le (hTp.pow L) hPadd hPT (fun h ↦ ((hPc h).pow_right L).eq)
    (hJT.pow_right L).eq hJP hJJ hch
  have i2 : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have e1 : ∑ t, (lam (e, t) ^ L) ^ 2 = (T ^ L * T ^ L * part (halfOf W m) e).trace := by
    rw [← pow_add, ← two_mul, ← hsum (2 * L)]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [← pow_mul, mul_comm L 2]
  rw [e1, hsum L]
  exact h1

/-- **THE TWO LAWS FOR A WEIGHT WITH FINITELY MANY WAYS.** `A` is what the box keeps, `A'` what the
box doubled in every direction keeps. -/
theorem totOf_law_pairs (W : Ways G) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    {A A' : ℝ} (hA : A = 2 * Real.log (totOf W.wt N (fun a ↦ 2 * hs 0 N a) 0)
      - Real.log (totOf W.wt (2 * N) (fun a ↦ 2 * hs 0 N a) 0))
    (hA' : A' = 2 * Real.log (totOf W.wt (2 * N) (fun a ↦ 2 * hs 3 N a) 0)
      - Real.log (totOf W.wt (2 * (2 * N)) (fun a ↦ 2 * hs 3 N a) 0)) :
    (A ≤ 7 / 50 → A' ≤ 71 / 10 * A ^ 2) ∧ (A ≤ 885 / 10000 → A' ≤ 33 / 1000) := by
  classical
  have key : ∀ k : ℕ, ∃ lam : (Fin 3 → ZMod 2) × SliceWay (fun a ↦ 2 * hs k N a) W → ℝ,
      (∀ j, 0 ≤ lam j) ∧ ∀ (L : ℕ) [NeZero L] (h : Fin 3 → ZMod 2),
        totOf W.wt L (fun a ↦ 2 * hs k N a) (half (hs k N) h) = ∑ j, ch j.1 h * lam j ^ L :=
    fun k ↦ levels_of_box W (hs k N)
  choose lam h0 hlam using key
  have s1 : ∀ k, ∑ j, lam k j ^ N = totOf W.wt N (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k N 0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_zero_right, one_mul]
  have s2 : ∀ k, ∑ j, (lam k j ^ N) ^ 2 = totOf W.wt (2 * N) (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k (2 * N) 0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_zero_right, one_mul, ← pow_mul, mul_comm N 2]
  have s4 : ∀ k, ∑ j, (lam k j ^ N) ^ 4 = totOf W.wt (2 * (2 * N)) (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k (2 * (2 * N)) 0]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [ch_zero_right, one_mul, ← pow_mul]; congr 1; ring
  have sk : ∀ (k : ℕ) (hk : k < 3) (hk1 : k + 1 ≤ 3) (h : Fin (k + 1) → ZMod 2), h ≠ 0 →
      ∃ s : (Fin 3 → ZMod 2) × SliceWay (fun a ↦ 2 * hs k N a) W → ℝ,
        (∀ i, s i = 1 ∨ s i = -1) ∧ 0 < ∑ i, s i * (lam k i ^ N) ^ 2 ∧
        ∑ j, ch (first hk1 j.1) h * lam (k + 1) j ^ N = ∑ i, s i * (lam k i ^ N) ^ 2 := by
    intro k hk hk1 h hh
    obtain ⟨g, hg⟩ := totOf_turned_down W.back N k hk h hh
    have e1 : ∑ i, ch i.1 g * (lam k i ^ N) ^ 2
        = totOf W.wt (2 * N) (fun a ↦ 2 * hs k N a) (half (hs k N) g) := by
      rw [hlam k (2 * N) g]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm N 2]
    refine ⟨fun i ↦ ch i.1 g, fun i ↦ ch_eq _ _, ?_, ?_⟩
    · rw [e1]; exact totOf_pos W.cont_wt W.pos _ _ _
    · rw [e1, ← hg, hlam (k + 1) N (ext h)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_ext]
  have p : ∀ k j, 0 ≤ lam k j ^ N := fun k j ↦ pow_nonneg (h0 k j) N
  have pr : ∀ (k : ℕ) (hk1 : k + 1 ≤ 3) (f : Fin (k + 1) → ZMod 2), f ≠ 0 →
      ∑ j with first hk1 j.1 = f, (lam (k + 1) j ^ N) ^ 2
        ≤ 1 / 2 * (∑ j with first hk1 j.1 = f, lam (k + 1) j ^ N) ^ 2 := by
    intro k hk1 f hf
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
    refine pairs_of_classes (fun j ↦ lam (k + 1) j ^ N) (p (k + 1)) (first hk1) f fun e he ↦ ?_
    have h1 : e (Fin.castLE hk1 i) = 1 := by
      have h2 : e (Fin.castLE hk1 i) = f i := congrFun he i
      rcases zmod2_cases (f i) with h3 | h3
      · exact absurd h3 hi
      · exact h2.trans h3
    have h4 : hs (k + 1) N (Fin.castLE hk1 i) = 2 * N := ite_eq_left i.isLt
    exact pairs_of_box W (hs (k + 1) N) (lam (k + 1)) (fun L _ h ↦ hlam (k + 1) L h) N h4 h1
  have main := law_of_levels_both (fun j ↦ lam 0 j ^ N) (fun j ↦ lam 1 j ^ N) (fun j ↦ lam 2 j ^ N)
    (fun j ↦ lam 3 j ^ N) (p 0) (p 1) (p 2) (p 3)
    (fun j ↦ first (by norm_num : 0 + 1 ≤ 3) j.1) (fun j ↦ first (by norm_num : 1 + 1 ≤ 3) j.1)
    (fun j ↦ first (by norm_num : 2 + 1 ≤ 3) j.1)
    (by rw [s1]; exact totOf_pos W.cont_wt W.pos _ _ _)
    (by rw [s2, s4]; exact totOf_slice_sq W.back N 0 (by norm_num))
    (by rw [s2, s4]; exact totOf_slice_sq W.back N 1 (by norm_num))
    (by rw [s2, s4]; exact totOf_slice_sq W.back N 2 (by norm_num))
    (by rw [s1, s1]; exact totOf_slice_lin W N 0 (by norm_num))
    (by rw [s1, s1]; exact totOf_slice_lin W N 1 (by norm_num))
    (by rw [s1, s1]; exact totOf_slice_lin W N 2 (by norm_num))
    (sk 0 (by norm_num) (by norm_num)) (sk 1 (by norm_num) (by norm_num))
    (sk 2 (by norm_num) (by norm_num))
    (pr 0 (by norm_num)) (pr 1 (by norm_num)) (pr 2 (by norm_num))
  rw [s1, s2, s2, s4] at main
  subst hA hA'
  exact main

/-- the two laws for a weight with finitely many ways, in terms of what the boxes keep -/
theorem keptOf_law_pairs (W : Ways G) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] :
    (keptOf W.wt N ≤ 7 / 50 → keptOf W.wt (2 * N) ≤ 71 / 10 * keptOf W.wt N ^ 2) ∧
      (keptOf W.wt N ≤ 885 / 10000 → keptOf W.wt (2 * N) ≤ 33 / 1000) := by
  refine totOf_law_pairs W N ?_ ?_
  · unfold keptOf
    rw [totOf_congr W.wt N (sides_none N), totOf_congr W.wt (2 * N) (sides_none N)]
  · unfold keptOf
    rw [totOf_congr W.wt (2 * N) (sides_all N), totOf_congr W.wt (2 * (2 * N)) (sides_all N)]

/-- **THE TWO LAWS FOR EVERY REACHED WEIGHT.** -/
theorem reached_law_pairs {f : G → ℝ} (hf : Reached f) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] :
    (keptOf f N < 7 / 50 → keptOf f (2 * N) ≤ 71 / 10 * keptOf f N ^ 2) ∧
      (keptOf f N < 885 / 10000 → keptOf f (2 * N) ≤ 33 / 1000) := by
  obtain ⟨W, B, hB, hW⟩ := hf.near
  have h1 := tendsto_keptOf hf.cont hf.pos hB hW N
  have h2 := tendsto_keptOf hf.cont hf.pos hB hW (2 * N)
  refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
  · refine le_of_tendsto_of_tendsto h2 ((h1.pow 2).const_mul (71 / 10)) ?_
    exact (h1.eventually_lt_const hA).mono fun K hK ↦ (keptOf_law_pairs (W K) N).1 hK.le
  · exact le_of_tendsto h2 ((h1.eventually_lt_const hA).mono fun K hK ↦
      (keptOf_law_pairs (W K) N).2 hK.le)

/-- **THE TWO LAWS FOR EVERY ENERGY WHOSE WEIGHT IS REACHED.** A box under `7/50` keeps at most
`71/10` times the square after one doubling in every direction; a box under `885/10000` keeps at
most `33/1000`. -/
theorem defect_double_pairs {s : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u)) (N : ℕ) :
    (swapDefect4D G s 1 N < 7 / 50 →
      swapDefect4D G s 1 (2 * N) ≤ 71 / 10 * swapDefect4D G s 1 N ^ 2) ∧
    (swapDefect4D G s 1 N < 885 / 10000 → swapDefect4D G s 1 (2 * N) ≤ 33 / 1000) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : swapDefect4D G s 1 0 = 0 := by simp [swapDefect4D]
    rw [mul_zero, h0]
    norm_num
  have i1 : NeZero N := ⟨hN.ne'⟩
  have i2 : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero hN.ne'⟩
  have i3 : NeZero (2 * (2 * N)) := ⟨mul_ne_zero two_ne_zero i2.ne⟩
  rw [← keptOf_exp s N, ← keptOf_exp s (2 * N)]
  exact reached_law_pairs hs N

/-- **A BOX UNDER `7/50` IS COLD**, for every energy whose weight is reached: six doublings later it
keeps at most a tenth. -/
theorem cold_of_box_under_seven_fiftieths {s : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u)) {N : ℕ}
    (hN : 0 < N) (hA : swapDefect4D G s 1 N < 7 / 50) : Cold s := by
  have h0 := defect_nonneg hs N
  have key : ∀ k : ℕ, swapDefect4D G s 1 (2 ^ k * N) < 7 / 50 ∧
      71 / 10 * swapDefect4D G s 1 (2 ^ k * N) ≤ (71 / 10 * swapDefect4D G s 1 N) ^ 2 ^ k := by
    intro k
    induction k with
    | zero => simpa using hA
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 := defect_nonneg hs (2 ^ k * N)
      have h4 : swapDefect4D G s 1 (2 ^ (k + 1) * N) ≤
          71 / 10 * swapDefect4D G s 1 (2 ^ k * N) ^ 2 := by
        have := (defect_double_pairs hs (2 ^ k * N)).1 h1
        rw [← mul_assoc, ← pow_succ'] at this
        exact this
      refine ⟨lt_of_le_of_lt h4 (by nlinarith), ?_⟩
      calc 71 / 10 * swapDefect4D G s 1 (2 ^ (k + 1) * N)
          ≤ 71 / 10 * (71 / 10 * swapDefect4D G s 1 (2 ^ k * N) ^ 2) := by gcongr
        _ = (71 / 10 * swapDefect4D G s 1 (2 ^ k * N)) ^ 2 := by ring
        _ ≤ ((71 / 10 * swapDefect4D G s 1 N) ^ 2 ^ k) ^ 2 := by gcongr
        _ = _ := by rw [← pow_mul, ← pow_succ]
  have h := (key 6).2
  have h1 : (71 / 10 * swapDefect4D G s 1 N) ^ 2 ^ 6 ≤ (497 / 500) ^ 2 ^ 6 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 : ((497 : ℝ) / 500) ^ 2 ^ 6 ≤ 71 / 100 := by norm_num
  exact ⟨2 ^ 6 * N, by positivity, by linarith⟩

end Slice

/-! ## The steps, with the wider loss -/

section Steps

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **COLD PASSES BACK THROUGH A STEP THAT LOSES ANYTHING UNDER `7/50`.** The step goes from the
energy `s` to the energy `s'` and halves the box; there is a cold box after it. In boxes as large as
we like the box of twice the side keeps before the step at most `c` times what the box keeps after
it, and `ℓ < 7/50` besides. Then there is a cold box before it. -/
theorem cold_back_through_a_wider_step {s s' : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u))
    (hs' : Reached fun u ↦ Real.exp (s' u)) (h : Cold s') {c ℓ : ℝ} (hℓ : ℓ < 7 / 50)
    (loss : ∃ᶠ N : ℕ in atTop, swapDefect4D G s 1 (2 * N) ≤ c * swapDefect4D G s' 1 N + ℓ) :
    Cold s := by
  have h1 := (((h.dies hs').const_mul c).add_const ℓ).eventually_lt_const
    (show c * 0 + ℓ < 7 / 50 by linarith)
  obtain ⟨N, hN, hN', hN0⟩ := (loss.and_eventually (h1.and (eventually_gt_atTop 0))).exists
  exact cold_of_box_under_seven_fiftieths hs (by omega : 0 < 2 * N) (lt_of_le_of_lt hN hN')

/-- **A STEP THAT LOSES ANYTHING UNDER `7/50` LOSES LESS THAN A TENTH IN OTHER BOXES**, when there
is a cold box after it. -/
theorem losesLessThanATenth_of_wider {s s' : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u))
    (hs' : Reached fun u ↦ Real.exp (s' u)) (h : Cold s') {c ℓ : ℝ} (hℓ : ℓ < 7 / 50)
    (loss : ∃ᶠ N : ℕ in atTop, swapDefect4D G s 1 (2 * N) ≤ c * swapDefect4D G s' 1 N + ℓ) :
    LosesLessThanATenth s s' :=
  (cold_back_iff hs hs' h).mp (cold_back_through_a_wider_step hs hs' h hℓ loss)

/-- **EACH STEP STANDS ALONE, WITH THE WIDER LOSS.** A row of energies `s 0, …, s n` whose weights
are reached, the last with a cold box, each step with a factor and a loss under `7/50` of its own:
every one of them has a cold box. -/
theorem cold_of_each_wider_step {s : ℕ → G → ℝ} (hs : ∀ k, Reached fun u ↦ Real.exp (s k u))
    {n : ℕ} (hn : Cold (s n)) (loss : ∀ k < n, ∃ c ℓ : ℝ, ℓ < 7 / 50 ∧ ∃ᶠ N : ℕ in atTop,
      swapDefect4D G (s k) 1 (2 * N) ≤ c * swapDefect4D G (s (k + 1)) 1 N + ℓ) :
    ∀ k ≤ n, Cold (s k) := by
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => exact hn
  | of_succ k hk ih =>
    obtain ⟨c, ℓ, hℓ, h⟩ := loss k hk
    exact cold_back_through_a_wider_step (hs k) (hs (k + 1)) ih hℓ h

/-- **THE SAME WITH EVERY BOX NAMED.** The last box keeps at most `33/1000`. For each step, in the
one box of side `4 ^ m * N` with `k + m + 1 = n`: at most `33/1000` after the step means at most
`88/1000` before it. Then the box of side `4 ^ n * N` keeps at most `33/1000` at the first energy.
-/
theorem cold_of_each_wider_step_at_one_box {s : ℕ → G → ℝ}
    (hs : ∀ k, Reached fun u ↦ Real.exp (s k u)) {N n : ℕ}
    (hn : swapDefect4D G (s n) 1 N ≤ 33 / 1000)
    (loss : ∀ k m, k + m + 1 = n → swapDefect4D G (s (k + 1)) 1 (4 ^ m * N) ≤ 33 / 1000 →
      swapDefect4D G (s k) 1 (2 * (4 ^ m * N)) ≤ 88 / 1000) :
    swapDefect4D G (s 0) 1 (4 ^ n * N) ≤ 33 / 1000 := by
  have key : ∀ m k, k + m = n → swapDefect4D G (s k) 1 (4 ^ m * N) ≤ 33 / 1000 := by
    intro m
    induction m with
    | zero => rintro k rfl; simpa using hn
    | succ m ih =>
      intro k hk
      have h4 := loss k m (by omega) (ih (k + 1) (by omega))
      have h6 : 4 ^ (m + 1) * N = 2 * (2 * (4 ^ m * N)) := by rw [pow_succ]; ring
      rw [h6]
      exact (defect_double_pairs (hs k) (2 * (4 ^ m * N))).2 (lt_of_le_of_lt h4 (by norm_num))
  simpa using key n 0 (by omega)

/-- **EACH STEP MAY LOSE `55/1000`**, every box named; the losses of the steps are not added. -/
theorem cold_of_each_loss_at_one_box {s : ℕ → G → ℝ}
    (hs : ∀ k, Reached fun u ↦ Real.exp (s k u)) {N n : ℕ}
    (hn : swapDefect4D G (s n) 1 N ≤ 33 / 1000)
    (loss : ∀ k m, k + m + 1 = n → swapDefect4D G (s k) 1 (2 * (4 ^ m * N)) ≤
      swapDefect4D G (s (k + 1)) 1 (4 ^ m * N) + 55 / 1000) :
    swapDefect4D G (s 0) 1 (4 ^ n * N) ≤ 33 / 1000 :=
  cold_of_each_wider_step_at_one_box hs hn fun k m h1 h2 ↦ (loss k m h1).trans (by linarith)

/-- **A STEP ALONG THE SETTING MAY LOSE ANYTHING UNDER `7/50`, IN LARGE BOXES.** One box under
`7/50` at `y₀`, and one length `h > 0` so that from every setting `y ≥ y₀` with such a box one can
go at least `h` further, with a factor and a loss under `7/50` in boxes as large as we like. Then
there are cold boxes beyond every bound. -/
theorem cold_beyond_every_bound_of_wider_steps {d : ℕ} (R : ContUnitaryRep G d) {y₀ h : ℝ}
    (hh : 0 < h) (h0 : ∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) y₀ N < 7 / 50)
    (step : ∀ y, y₀ ≤ y → (∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) y N < 7 / 50) →
      ∃ y', y + h ≤ y' ∧ ∃ c ℓ : ℝ, ℓ < 7 / 50 ∧ ∃ᶠ N : ℕ in atTop,
        swapDefect4D G (charPlaq G R) y' (2 * N) ≤ c * swapDefect4D G (charPlaq G R) y N + ℓ)
    (B : ℝ) :
    ∃ y, B ≤ y ∧ ∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) y N ≤ 1 / 80 := by
  have down : ∀ y, (∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) y N < 7 / 50) →
      ∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) y N < 21 / 200 := by
    rintro y ⟨N, hN, hA⟩
    exact ⟨64 * (64 * N), by omega,
      lt_of_le_of_lt (cold_of_lt_seven_fiftieths G R y N hA) (by norm_num)⟩
  have dies : ∀ y, (∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) y N < 7 / 50) →
      Tendsto (fun N : ℕ ↦ swapDefect4D G (charPlaq G R) y N) atTop (𝓝 0) := by
    intro y hy
    obtain ⟨N, hN, hA⟩ := down y hy
    exact dies_out_every_side (kept_nonneg G R y) (fun M ↦ swapDefect4D_double_le G R y M)
      (fun m M hm h1 h2 ↦ Aperanton.SwapDefectEverySide.swapDefect4D_le_176 G R y hm h1 h2) hN hA
  refine cold_beyond_every_bound_of_long_steps R hh (down y₀ h0) (fun y hy hc ↦ ?_) B
  obtain ⟨N0, hN0, hA0⟩ := hc
  have hc' : ∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) y N < 7 / 50 :=
    ⟨N0, hN0, hA0.trans (by norm_num)⟩
  obtain ⟨y', h3, c, ℓ, hℓ, hf⟩ := step y hy hc'
  have h4 := (((dies y hc').const_mul c).add_const ℓ).eventually_lt_const
    (show c * 0 + ℓ < 7 / 50 by linarith)
  obtain ⟨N, hN, hN', hN1⟩ := (hf.and_eventually (h4.and (eventually_gt_atTop 0))).exists
  have h5 := ((dies y' ⟨2 * N, by omega, lt_of_le_of_lt hN hN'⟩).comp
    (tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num))).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / 20 by norm_num))
  refine ⟨y', h3, 1, 1 / 20, by norm_num, (h5.mono fun M hM ↦ ?_).frequently⟩
  have h6 : 0 ≤ swapDefect4D G (charPlaq G R) y M := kept_nonneg G R y M
  simp only [Function.comp_apply, id_eq] at hM
  linarith

end Steps

/-! ## The levels of the hierarchy -/

section Levels

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE TWO LAWS AT EVERY LEVEL OF THE HIERARCHY.** -/
theorem levelDefect_double_pairs {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (k N : ℕ) :
    (levelDefect (charPlaq G R) β k N < 7 / 50 →
      levelDefect (charPlaq G R) β k (2 * N) ≤ 71 / 10 * levelDefect (charPlaq G R) β k N ^ 2) ∧
    (levelDefect (charPlaq G R) β k N < 885 / 10000 →
      levelDefect (charPlaq G R) β k (2 * N) ≤ 33 / 1000) := by
  rw [levelDefect_eq _ hβ k N, levelDefect_eq _ hβ k (2 * N)]
  exact defect_double_pairs (reached_zoomLog (reached_wilson R hβ) k) N

/-- **WHAT ONE ZOOM MAY LOSE, WIDER.** With a cold box at the level `k + 1`: a zoom that loses
anything under `7/50` in boxes as large as we like loses less than a tenth in other boxes. -/
theorem levelLoses_of_wider {s : G → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hs : Reached fun u ↦ Real.exp (β * s u)) (k : ℕ)
    (h : ∃ N : ℕ, 0 < N ∧ levelDefect s β (k + 1) N ≤ 1 / 80) {c ℓ : ℝ} (hℓ : ℓ < 7 / 50)
    (loss : ∃ᶠ N : ℕ in atTop, levelDefect s β k (2 * N) ≤ c * levelDefect s β (k + 1) N + ℓ) :
    LevelLosesLessThanATenth s β k := by
  rw [levelLoses_iff s hβ]
  simp only [levelDefect_eq s hβ] at loss
  exact losesLessThanATenth_of_wider (reached_zoomLog hs k) (reached_zoomLog hs (k + 1))
    ((cold_level_iff hβ hs (k + 1)).mpr h) hℓ loss

/-- **FROM THE CURVATURE ALONG THE MOVE, WIDER.** With a cold box at the level `k + 1` a curvature
down to `-w`, for one `w < 28/100`, in boxes as large as we like. -/
theorem levelLoses_of_wider_curvature {s : G → ℝ} (hc : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β)
    (hs : Reached fun u ↦ Real.exp (β * s u)) (k : ℕ)
    (h1 : ∃ N : ℕ, 0 < N ∧ levelDefect s β (k + 1) N ≤ 1 / 80) {w : ℝ} (hw : w < 28 / 100)
    (h : ∃ᶠ N : ℕ in atTop, ∃ _ : NeZero N, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -w ≤ moveCurv G (levelFun s β k) (levelSet β k) N t) : LevelLosesLessThanATenth s β k := by
  refine levelLoses_of_wider hβ hs k h1 (c := 1) (ℓ := w / 2) (by linarith)
    (h.mono fun N ⟨_, hN⟩ ↦ ?_)
  have h2 := swapDefect4D_le_convLog_of_le_moveCurv G (continuous_levelFun hc β k)
    (levelFun_conj hsc β k) (levelSet_nonneg hβ k) N hN
  unfold levelDefect
  rw [levelFun_succ, levelSet_succ, one_mul]
  exact h2

/-- **EVERY ZOOM MAY LOSE `55/1000`, EVERY BOX NAMED.** The box of side `N` keeps at most `33/1000`
at the level `n`; the zoom at each level `k` loses at most `55/1000` in the one box of side
`4 ^ m * N`, `k + m + 1 = n`. Then the box of side `4 ^ n * N` keeps at most `33/1000` at the
setting `β`. -/
theorem cold_box_of_a_loss_at_every_level {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N n : ℕ} (hn : levelDefect (charPlaq G R) β n N ≤ 33 / 1000)
    (loss : ∀ k m, k + m + 1 = n → levelDefect (charPlaq G R) β k (2 * (4 ^ m * N)) ≤
      levelDefect (charPlaq G R) β (k + 1) (4 ^ m * N) + 55 / 1000) :
    swapDefect4D G (charPlaq G R) β (4 ^ n * N) ≤ 33 / 1000 := by
  rw [← levelDefect_zero]
  simp only [levelDefect_eq _ hβ] at hn loss ⊢
  exact cold_of_each_loss_at_one_box (reached_zoomLog (reached_wilson R hβ)) hn loss

/-- **ALL LEVELS ARE COLD WHEN EACH ZOOM LOSES LESS THAN `7/50`**, for every compact simple group
and every setting `β ≥ 0`; each zoom has a factor and a loss of its own. -/
theorem wilson_cold_levels_of_each_wider_zoom (L : IsCompactConnectedSimpleLieGroup G) {β : ℝ}
    (hβ : 0 ≤ β) (loss : ∀ k, ∃ c ℓ : ℝ, ℓ < 7 / 50 ∧ ∃ᶠ N : ℕ in atTop,
      levelDefect L.carrier.wilsonPlaq β k (2 * N) ≤
        c * levelDefect L.carrier.wilsonPlaq β (k + 1) N + ℓ) :
    ∀ k, ∃ N : ℕ, 0 < N ∧ levelDefect L.carrier.wilsonPlaq β k N ≤ 1 / 80 := by
  have hs : Reached fun u ↦ Real.exp (β * L.carrier.wilsonPlaq u) := reached_wilson L.carrier.rep hβ
  obtain ⟨n, hn⟩ := wilson_levels_end_cold L hβ
  intro k
  rw [← cold_level_iff hβ hs k]
  refine cold_of_each_wider_step (reached_zoomLog hs) (n := max n k) (hn _ (le_max_left n k))
    (fun j _ ↦ ?_) k (le_max_right n k)
  obtain ⟨c, ℓ, hℓ, h⟩ := loss j
  simp only [levelDefect_eq _ hβ] at h
  exact ⟨c, ℓ, hℓ, h⟩

/-- **COLD BOXES AT SETTINGS BEYOND EVERY BOUND, FROM ZOOMS THAT LOSE LESS THAN `7/50`.** -/
theorem unboundedCold_of_each_wider_zoom (L : IsCompactConnectedSimpleLieGroup G)
    (h : ∀ B : ℝ, ∃ β, B ≤ β ∧ 0 ≤ β ∧ ∀ k, ∃ c ℓ : ℝ, ℓ < 7 / 50 ∧ ∃ᶠ N : ℕ in atTop,
      levelDefect L.carrier.wilsonPlaq β k (2 * N) ≤
        c * levelDefect L.carrier.wilsonPlaq β (k + 1) N + ℓ) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := fun B ↦ by
  obtain ⟨β, hB, hβ, hk⟩ := h B
  obtain ⟨N, hN, h1⟩ := wilson_cold_levels_of_each_wider_zoom L hβ hk 0
  exact ⟨β, hB, N, hN, by rwa [levelDefect_zero] at h1⟩

/-- **THE CONTROL: ONE ZOOM KEEPS `7/50`.** No box is cold at the setting `β`, as for light at a
high setting. Then there is one zoom with every box keeping at least `7/50` before it, and large
boxes keeping as little as we like after it. -/
theorem one_zoom_keeps_seven_fiftieths [ConnectedSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hR : Function.Injective R.ρ) {β : ℝ} (hβ : 0 ≤ β)
    (h : ¬ ColdCoupling (swapDefect4D G (charPlaq G R)) β) :
    ∃ k, (∀ M : ℕ, 0 < M → 7 / 50 ≤ levelDefect (charPlaq G R) β k M) ∧
      Tendsto (fun M : ℕ ↦ levelDefect (charPlaq G R) β (k + 1) M) atTop (𝓝 0) := by
  obtain ⟨k, h1, h2, -⟩ := one_zoom_undoes_the_cold R hR hβ h
  refine ⟨k, fun M hM ↦ ?_, h2⟩
  by_contra hlt
  rw [not_le, levelDefect_eq _ hβ] at hlt
  obtain ⟨N, hN, hA⟩ :=
    cold_of_box_under_seven_fiftieths (reached_zoomLog (reached_wilson R hβ) k) hM hlt
  have h3 := h1 N hN
  rw [levelDefect_eq _ hβ] at h3
  exact absurd hA (not_lt.mpr h3)

end Levels

end

end Aperanton.ZoomSevenFiftieths4D
