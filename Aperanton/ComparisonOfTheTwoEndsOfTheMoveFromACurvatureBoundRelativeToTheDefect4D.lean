/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D

/-!
# The two ends of the move compared by a factor, from the curvature relative to the defect

Namespace
`Aperanton.ComparisonOfTheTwoEndsOfTheMoveFromACurvatureBoundRelativeToTheDefect4D`.

Along the move of root 1498 (`moveDefect`, with the derivative `moveShift` and the second
derivative `moveCurv`; at the tilt `0` the comparison of the fine boxes at `β`, at the tilt `1`
the comparison of the coarse boxes for the fourfold convolution at `4β`, slope zero at the tilt
`0`), root 1498 compares the two ends by a difference: a lower bound `-w` of the curvature gives
the fine end at most the coarse end plus `w / 2`. Here the two ends are compared by a FACTOR,
from a bound of the curvature that is relative to the defect itself:

* `mul_cos_le_of_rel_second_deriv`: for `f` with the derivative `g` and the second derivative
  `h` on the line, `0 < w ≤ π`, `0 ≤ g 0` and `-(w²) f ≤ h` on `(0, 1)`:
  `f 0 * cos w ≤ f 1`.
* `le_exp_mul_of_rel_log_curv`: for `f` positive on `[0, 1]`, `0 ≤ g 0` and
  `-k f² ≤ h f - g²` on `(0, 1)` (the second derivative of `log f` is at least `-k`):
  `f 0 ≤ exp (k / 2) * f 1`.
* `swapDefect4D_mul_cos_le_convLog_of_rel_moveCurv`: THE FINE END TIMES `cos w` IS AT MOST THE
  COARSE END. For a continuous class function `s`, `0 ≤ β`, `0 < w ≤ π`: if
  `-(w²) * moveDefect t ≤ moveCurv t` on `(0, 1)`, then
  `swapDefect4D G s β (2N) * cos w ≤ swapDefect4D G (convLog s (4β) 0) 1 N`.
* `swapDefect4D_le_convLog_div_cos_of_rel_moveCurv`: for `w < π / 2` the same as
  `swapDefect4D G s β (2N) ≤ swapDefect4D G (convLog s (4β) 0) 1 N / cos w`.
* `swapDefect4D_le_exp_mul_convLog_of_rel_log_moveCurv`: if `moveDefect` is positive on
  `[0, 1]` and `-k * moveDefect² ≤ moveCurv * moveDefect - moveShift²` on `(0, 1)`, then
  `swapDefect4D G s β (2N) ≤ exp (k / 2) * swapDefect4D G (convLog s (4β) 0) 1 N`.
* `grid_from_hierarchy_mul`: THE GRID FROM THE HIERARCHY WITH FACTORS. For numbers `A k N` and
  factors `c k ≥ 0` with `A k (2N) ≤ c k * A (k + 1) N` at every `k`, `N`:
  `A 0 (2ⁿ N) ≤ (∏ k < n, c k) * A n N`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: `cos w` is `0.9689` at `w = 1/4`, `0.8776` at
`w = 1/2` and `0.5403` at `w = 1`; `exp (k / 2)` is `1.2840` at `k = 1/2` and `1.6487` at
`k = 1`. Both constants are attained: `f t = cos (w t)` has `f'' = -(w²) f`, slope zero at `0`
and `f 0 * cos w = f 1`; `f t = exp (-(k t²) / 2)` has the second derivative of its logarithm
equal to `-k`, slope zero at `0` and `f 0 = exp (k / 2) * f 1`.

THE CONTROLS: the hypothesis on the slope at `0` cannot be dropped (`f t = 1 - t` has `f'' = 0`
and `f 0 * cos w > f 1 = 0` for `w < π / 2`); in the first comparison no sign of the defect is
asked along the move; the second asks the defect positive on the whole of `[0, 1]`.

THE FIELD IT WORKS TOWARDS: the bridge `A k (2 N) ≤ A (k + 1) N + w k / 2` of the grid from the
hierarchy (root 2364) and the step `hstep` of root 2092, for the first premise `ColdSchedule` of
the end theorem (root 1594): with these statements a cold coarse end gives a fine end that is
cold up to a factor, from a bound of the curvature along the move by a multiple of the defect,
where root 1498 asks a bound of the curvature by a number below the bar.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.ComparisonOfTheTwoEndsOfTheMoveFromACurvatureBoundRelativeToTheDefect4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D

noncomputable section

/-! ## Section 1. Two comparisons on the unit interval -/

/-- A function with the second derivative at least `-(w²)` times the function on `(0, 1)` and
a slope that is not negative at `0`: its value at `0` times `cos w` is at most its value at
`1`. -/
theorem mul_cos_le_of_rel_second_deriv {f g h : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) {w : ℝ} (hw0 : 0 < w) (hwπ : w ≤ Real.pi)
    (hg0 : 0 ≤ g 0) (hc : ∀ t ∈ Set.Ioo (0 : ℝ) 1, -(w ^ 2) * f t ≤ h t) :
    f 0 * Real.cos w ≤ f 1 := by
  have hlin : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ w * (1 - τ)) (w * (-1)) t := fun t ↦
    ((hasDerivAt_id' t).const_sub 1).const_mul w
  have hsin : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ Real.sin (w * (1 - τ)))
      (Real.cos (w * (1 - t)) * (w * (-1))) t := fun t ↦ (hlin t).sin
  have hcos : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ Real.cos (w * (1 - τ)))
      (-Real.sin (w * (1 - t)) * (w * (-1))) t := fun t ↦ (hlin t).cos
  have hΨ : ∀ t : ℝ, HasDerivAt
      (fun τ : ℝ ↦ g τ * Real.sin (w * (1 - τ)) + w * f τ * Real.cos (w * (1 - τ)))
      ((h t + w ^ 2 * f t) * Real.sin (w * (1 - t))) t := by
    intro t
    have h1 : HasDerivAt
        (fun τ : ℝ ↦ g τ * Real.sin (w * (1 - τ)) + w * f τ * Real.cos (w * (1 - τ)))
        (h t * Real.sin (w * (1 - t)) + g t * (Real.cos (w * (1 - t)) * (w * (-1))) +
          (w * g t * Real.cos (w * (1 - t)) +
            w * f t * (-Real.sin (w * (1 - t)) * (w * (-1))))) t :=
      ((hg t).mul (hsin t)).add (((hf t).const_mul w).mul (hcos t))
    exact h1.congr_deriv (by ring)
  obtain ⟨c, hc01, hcd⟩ := exists_hasDerivAt_eq_slope
    (fun τ : ℝ ↦ g τ * Real.sin (w * (1 - τ)) + w * f τ * Real.cos (w * (1 - τ)))
    (fun t : ℝ ↦ (h t + w ^ 2 * f t) * Real.sin (w * (1 - t))) zero_lt_one
    (fun t _ ↦ (hΨ t).continuousAt.continuousWithinAt) (fun t _ ↦ hΨ t)
  have hcd' : (h c + w ^ 2 * f c) * Real.sin (w * (1 - c)) =
      (g 1 * Real.sin (w * (1 - 1)) + w * f 1 * Real.cos (w * (1 - 1)) -
        (g 0 * Real.sin (w * (1 - 0)) + w * f 0 * Real.cos (w * (1 - 0)))) / (1 - 0) := hcd
  have e1 : g 1 * Real.sin (w * (1 - 1)) + w * f 1 * Real.cos (w * (1 - 1)) = w * f 1 := by
    simp
  have e0 : g 0 * Real.sin (w * (1 - 0)) + w * f 0 * Real.cos (w * (1 - 0)) =
      g 0 * Real.sin w + w * f 0 * Real.cos w := by
    simp
  rw [e1, e0, sub_zero, div_one] at hcd'
  have hsinc : 0 ≤ Real.sin (w * (1 - c)) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hw0.le (by linarith [hc01.2])) ?_
    calc w * (1 - c) ≤ w * 1 := mul_le_mul_of_nonneg_left (by linarith [hc01.1]) hw0.le
      _ = w := mul_one w
      _ ≤ Real.pi := hwπ
  have hnn : 0 ≤ (h c + w ^ 2 * f c) * Real.sin (w * (1 - c)) :=
    mul_nonneg (by linarith [hc c hc01]) hsinc
  rw [hcd'] at hnn
  have hsinw : 0 ≤ Real.sin w := Real.sin_nonneg_of_nonneg_of_le_pi hw0.le hwπ
  have hkey : w * (f 0 * Real.cos w) ≤ w * f 1 := by
    nlinarith [mul_nonneg hg0 hsinw]
  exact le_of_mul_le_mul_left hkey hw0

/-- A function that is positive on `[0, 1]`, with a slope that is not negative at `0` and the
second derivative of its logarithm at least `-k` on `(0, 1)`: its value at `0` is at most
`exp (k / 2)` times its value at `1`. -/
theorem le_exp_mul_of_rel_log_curv {f g h : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) {k : ℝ}
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < f t) (hg0 : 0 ≤ g 0)
    (hc : ∀ t ∈ Set.Ioo (0 : ℝ) 1, -k * f t ^ 2 ≤ h t * f t - g t ^ 2) :
    f 0 ≤ Real.exp (k / 2) * f 1 := by
  have hΘ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ ↦ g τ / f τ + k * τ)
      ((h t * f t - g t * g t) / f t ^ 2 + k) t := by
    intro t ht
    have h1 := ((hg t).div (hf t) (hpos t ht).ne').add ((hasDerivAt_id' t).const_mul k)
    exact h1.congr_deriv (by ring)
  have hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t / f t + k * t := by
    intro t ht
    have h00 : 0 ≤ g 0 / f 0 + k * 0 := by
      rw [mul_zero, add_zero]
      exact div_nonneg hg0 (hpos 0 ⟨le_rfl, zero_le_one⟩).le
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0]
      exact h00
    · obtain ⟨c, hc0t, hcd⟩ := exists_hasDerivAt_eq_slope
        (fun τ : ℝ ↦ g τ / f τ + k * τ)
        (fun s : ℝ ↦ (h s * f s - g s * g s) / f s ^ 2 + k) h0
        (fun s hs ↦ (hΘ s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
        (fun s hs ↦ hΘ s ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩)
      have hc01 : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hc0t.1, hc0t.2.trans_le ht.2⟩
      have hfc : 0 < f c := hpos c ⟨hc01.1.le, hc01.2.le⟩
      have hder : 0 ≤ (h c * f c - g c * g c) / f c ^ 2 + k := by
        have h2 := hc c hc01
        have h3 : -k ≤ (h c * f c - g c * g c) / f c ^ 2 := by
          rw [le_div_iff₀ (pow_pos hfc 2)]
          nlinarith [h2]
        linarith
      have hcd' : (h c * f c - g c * g c) / f c ^ 2 + k =
          (g t / f t + k * t - (g 0 / f 0 + k * 0)) / (t - 0) := hcd
      rw [hcd', sub_zero] at hder
      have hdiff : 0 ≤ g t / f t + k * t - (g 0 / f 0 + k * 0) := by
        by_contra hneg
        have hlt : g t / f t + k * t - (g 0 / f 0 + k * 0) < 0 := not_le.mp hneg
        have := div_neg_of_neg_of_pos hlt h0
        linarith
      linarith
  have hΞ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ Real.log (f τ) + k * (τ * τ) / 2) (g t / f t + k * t) t := by
    intro t ht
    have h1 := ((hf t).log (hpos t ht).ne').add
      ((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul k).div_const 2)
    exact h1.congr_deriv (by ring)
  obtain ⟨c, hc01, hcd⟩ := exists_hasDerivAt_eq_slope
    (fun τ : ℝ ↦ Real.log (f τ) + k * (τ * τ) / 2) (fun t : ℝ ↦ g t / f t + k * t)
    zero_lt_one (fun t ht ↦ (hΞ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hΞ t ⟨ht.1.le, ht.2.le⟩)
  have hcd' : g c / f c + k * c =
      (Real.log (f 1) + k * (1 * 1) / 2 - (Real.log (f 0) + k * (0 * 0) / 2)) / (1 - 0) := hcd
  have hcn := hA c ⟨hc01.1.le, hc01.2.le⟩
  rw [hcd'] at hcn
  have e : (Real.log (f 1) + k * (1 * 1) / 2 - (Real.log (f 0) + k * (0 * 0) / 2)) / (1 - 0) =
      Real.log (f 1) + k / 2 - Real.log (f 0) := by ring
  rw [e] at hcn
  have hlog : Real.log (f 0) ≤ Real.log (f 1) + k / 2 := by linarith
  have h0pos : 0 < f 0 := hpos 0 ⟨le_rfl, zero_le_one⟩
  have h1pos : 0 < f 1 := hpos 1 ⟨zero_le_one, le_rfl⟩
  calc f 0 = Real.exp (Real.log (f 0)) := (Real.exp_log h0pos).symm
    _ ≤ Real.exp (Real.log (f 1) + k / 2) := Real.exp_le_exp.mpr hlog
    _ = Real.exp (k / 2) * f 1 := by rw [Real.exp_add, Real.exp_log h1pos, mul_comm]

/-- **The grid from the hierarchy with factors.** If one zoom costs the level `k` a factor
`c k ≥ 0`, then `n` zooms cost the product of the factors. -/
theorem grid_from_hierarchy_mul {A : ℕ → ℕ → ℝ} {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (bridge : ∀ k N : ℕ, A k (2 * N) ≤ c k * A (k + 1) N) (n N : ℕ) :
    A 0 (2 ^ n * N) ≤ (∏ k ∈ Finset.range n, c k) * A n N := by
  induction n generalizing N with
  | zero => simp
  | succ n ih =>
    have h1 := ih (2 * N)
    have h2 := bridge n N
    have hp : 0 ≤ ∏ k ∈ Finset.range n, c k := Finset.prod_nonneg fun k _ ↦ hc k
    have e : 2 ^ (n + 1) * N = 2 ^ n * (2 * N) := by ring
    rw [e, Finset.prod_range_succ]
    calc A 0 (2 ^ n * (2 * N)) ≤ (∏ k ∈ Finset.range n, c k) * A n (2 * N) := h1
      _ ≤ (∏ k ∈ Finset.range n, c k) * (c n * A (n + 1) N) :=
          mul_le_mul_of_nonneg_left h2 hp
      _ = (∏ k ∈ Finset.range n, c k) * c n * A (n + 1) N := by ring

/-! ## Section 2. The two ends of the move -/

/-- **The fine end times `cos w` is at most the coarse end.** For a continuous class function
`s`, `0 ≤ β` and `0 < w ≤ π`: if the curvature along the move is at least `-(w²)` times the
comparison along the move on `(0, 1)`, the comparison of the fine boxes at `β` times `cos w` is
at most the comparison of the coarse boxes for the fourfold convolution at `4β`. -/
theorem swapDefect4D_mul_cos_le_convLog_of_rel_moveCurv (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    [NeZero N] {w : ℝ} (hw0 : 0 < w) (hwπ : w ≤ Real.pi)
    (hw : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -(w ^ 2) * moveDefect G s β N t ≤ moveCurv G s β N t) :
    swapDefect4D G s β (2 * N) * Real.cos w ≤ swapDefect4D G (convLog s (4 * β) 0) 1 N := by
  have h := mul_cos_le_of_rel_second_deriv (hasDerivAt_moveDefect G hs β N)
    (hasDerivAt_moveShift G hs β N) hw0 hwπ (moveShift_zero G hs β N).ge hw
  rw [moveDefect_zero G s hβ N, moveDefect_one G hs hsc β N] at h
  exact h

/-- The same comparison for `w < π / 2`, with the coarse end divided by `cos w`. -/
theorem swapDefect4D_le_convLog_div_cos_of_rel_moveCurv (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    [NeZero N] {w : ℝ} (hw0 : 0 < w) (hw2 : w < Real.pi / 2)
    (hw : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -(w ^ 2) * moveDefect G s β N t ≤ moveCurv G s β N t) :
    swapDefect4D G s β (2 * N) ≤
      swapDefect4D G (convLog s (4 * β) 0) 1 N / Real.cos w := by
  have hcos : 0 < Real.cos w :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hw2⟩
  have h := swapDefect4D_mul_cos_le_convLog_of_rel_moveCurv G hs hsc hβ N hw0
    (by linarith [Real.pi_pos]) hw
  exact (le_div_iff₀ hcos).mpr h

/-- **The fine end is at most `exp (k / 2)` times the coarse end.** For a continuous class
function `s` and `0 ≤ β`: if the comparison along the move is positive on `[0, 1]` and the
second derivative of its logarithm is at least `-k` on `(0, 1)`, the comparison of the fine
boxes at `β` is at most `exp (k / 2)` times the comparison of the coarse boxes for the fourfold
convolution at `4β`. -/
theorem swapDefect4D_le_exp_mul_convLog_of_rel_log_moveCurv (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    [NeZero N] {k : ℝ}
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < moveDefect G s β N t)
    (hk : ∀ t ∈ Set.Ioo (0 : ℝ) 1, -k * moveDefect G s β N t ^ 2 ≤
      moveCurv G s β N t * moveDefect G s β N t - moveShift G s β N t ^ 2) :
    swapDefect4D G s β (2 * N) ≤
      Real.exp (k / 2) * swapDefect4D G (convLog s (4 * β) 0) 1 N := by
  have h := le_exp_mul_of_rel_log_curv (hasDerivAt_moveDefect G hs β N)
    (hasDerivAt_moveShift G hs β N) hpos (moveShift_zero G hs β N).ge hk
  rw [moveDefect_zero G s hβ N, moveDefect_one G hs hsc β N] at h
  exact h

end

end Aperanton.ComparisonOfTheTwoEndsOfTheMoveFromACurvatureBoundRelativeToTheDefect4D
