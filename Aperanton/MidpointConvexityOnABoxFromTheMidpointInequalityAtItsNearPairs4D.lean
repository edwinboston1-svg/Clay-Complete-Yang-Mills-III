/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LayerSchurModulusAndExteriorFadingRate4D
/-!
# Midpoint convexity on a box from the midpoint inequality at its near pairs

Namespace `Aperanton.MidpointConvexityOnABoxFromTheMidpointInequalityAtItsNearPairs4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`MidConvexOn` of root 868: `MidConvexOn D a b W κ` is the midpoint inequality
`W ((x + y) / 2) ≤ (W x + W y) / 2 - (κ / 8) Σ (x i - y i)²` at all pairs of points of the box
`[a, b]^D`.

## What it proves

1. `midpoint_le_of_quarter_distance`: THE DOUBLING. If the midpoint inequality with the
   modulus `κ` holds at the pairs of points of the box whose squared distance is at most `s`,
   it holds at the pairs whose squared distance is at most `4 s`.
2. `midConvexOn_of_near`: if for some `δ > 0` the midpoint inequality with the modulus `κ`
   holds at every pair of points of the box whose squared distance is at most `δ`, then
   `MidConvexOn D a b W κ`: the same modulus on the whole box.
3. `midConvexOn_of_near_coordinates`: the same from the pairs with `|x i - y i| ≤ η` at every
   coordinate, for some `η > 0`.

No continuity and no measurability of `W` is asked, and the modulus may have any sign.

## The row

On file before this module: `MidConvexOn` with its rules for sums and smaller moduli (root
868), along the dyadic points of a ray (`midConvexOn_dyadic_le`), along a segment
(`midConvex_on_segment_of_midConvexOn`), under convex combinations, reindexings and slices,
and the statements that conclude it for the chart potentials of Wilson's weight and of the
classical chain; fifty-two modules of the library name it (read on 2026-12-25 at 15:48).
The statements of roots 2429, 2617, 2618 and 2627 for the weight of the first block level
bound the off-chart part of a chart triple by the sums of its half difference, which are
small at near pairs. Here: a modulus at the near pairs of a box is a modulus on the box, so
a statement of that kind is asked at near pairs alone and the half side of the box stays
free.

## The constants at the values the hypotheses force

The modulus `κ` passes with no loss. The number of doublings in the proof of statement 2 at a
pair is the least `k` with `4^k δ` at least the squared distance of the pair, at most
`log_4 (D (b - a)² / δ) + 1`; the statement holds no trace of it.

## The controls

`δ` at least `D (b - a)²`: the hypothesis is `MidConvexOn` itself. `W x = (κ / 2) Σ (x i)²`:
the midpoint inequality with the modulus `κ` is an equality at every pair, and the three
uses of the hypothesis in the doubling add up to the equality at the doubled pair, so the
modulus cannot be raised by the passage. The box enters through its convexity alone: the
midpoint and the two quarter points of a pair of the box lie in the box.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts
(d1), (d2) of the rung theorem, the plan of the seven statements, section 3): `MidConvexOn`
of the chart potential `stepChartPot` (root 2591) of a step at the weight of a level, on the
chart box of a region, which root 2593 and the member (a1) of the class of a level take as
their hypothesis. With statement 2 that modulus is proved from the midpoint inequality at
near pairs, at the level below the top from root 2627 with the smallness of root 2429 read
at the pair. For the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second
premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`midpoint_le_of_quarter_distance`; `midConvexOn_of_near`; `midConvexOn_of_near_coordinates`.

## The proofs

(1) For a pair `x`, `y` with the midpoint `m` and the quarter points `p = (x + m) / 2`,
`q = (m + y) / 2`: the pairs `(x, m)`, `(m, y)`, `(p, q)` have a quarter of the squared
distance of `(x, y)`, and `m` is the midpoint of `(p, q)`; the three inequalities
`W p ≤ (W x + W m) / 2 - κ S / 32`, `W q ≤ (W m + W y) / 2 - κ S / 32`,
`W m ≤ (W p + W q) / 2 - κ S / 32` give `W m ≤ (W x + W y) / 2 - κ S / 8`. (2) Induction on
`k` for the pairs of squared distance at most `4^k δ`, by (1); every pair is reached because
the powers of four are unbounded. (3) A term of a sum of squares is at most the sum.

## The domain of the statements

Every dimension `D`, every real `a`, `b`, `κ`, every function `W` on the coordinates.
-/

set_option autoImplicit false

namespace Aperanton.MidpointConvexityOnABoxFromTheMidpointInequalityAtItsNearPairs4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D

noncomputable section

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D (MidConvexOn)

/-! ## Section 1. The doubling of the distance of the pairs -/

/-- **THE MIDPOINT INEQUALITY AT THE PAIRS OF A DOUBLED DISTANCE.** If the midpoint inequality
    with the modulus `κ` holds at the pairs of points of a box whose squared distance is at
    most `s`, it holds at the pairs whose squared distance is at most `4 s`: the midpoint `m`
    of `x`, `y` is the midpoint of the two quarter points, and the three pairs `(x, m)`,
    `(m, y)` and the pair of the quarter points have a quarter of the squared distance. -/
theorem midpoint_le_of_quarter_distance {D : ℕ} {a b κ s : ℝ} {W : (Fin D → ℝ) → ℝ}
    (h : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      (∑ i : Fin D, (x i - y i) ^ 2) ≤ s →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (x y : Fin D → ℝ) (hx : ∀ i, x i ∈ Set.Icc a b) (hy : ∀ i, y i ∈ Set.Icc a b)
    (hS : (∑ i : Fin D, (x i - y i) ^ 2) ≤ 4 * s) :
    W (fun i ↦ (x i + y i) / 2) ≤
      (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m : Fin D → ℝ, m = fun i ↦ (x i + y i) / 2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin D → ℝ, p = fun i ↦ (x i + m i) / 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin D → ℝ, q = fun i ↦ (m i + y i) / 2 := ⟨_, rfl⟩
  have hmi : ∀ i, m i = (x i + y i) / 2 := fun i ↦ by rw [hm]
  have hpi : ∀ i, p i = (x i + m i) / 2 := fun i ↦ by rw [hp]
  have hqi : ∀ i, q i = (m i + y i) / 2 := fun i ↦ by rw [hq]
  have hmb : ∀ i, m i ∈ Set.Icc a b := fun i ↦ by
    rw [hmi i]
    exact ⟨by linarith only [(hx i).1, (hy i).1], by linarith only [(hx i).2, (hy i).2]⟩
  have hpb : ∀ i, p i ∈ Set.Icc a b := fun i ↦ by
    rw [hpi i]
    exact ⟨by linarith only [(hx i).1, (hmb i).1], by linarith only [(hx i).2, (hmb i).2]⟩
  have hqb : ∀ i, q i ∈ Set.Icc a b := fun i ↦ by
    rw [hqi i]
    exact ⟨by linarith only [(hmb i).1, (hy i).1], by linarith only [(hmb i).2, (hy i).2]⟩
  have e1 : (∑ i : Fin D, (x i - m i) ^ 2) = (∑ i : Fin D, (x i - y i) ^ 2) / 4 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hmi i]
      ring
  have e2 : (∑ i : Fin D, (m i - y i) ^ 2) = (∑ i : Fin D, (x i - y i) ^ 2) / 4 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hmi i]
      ring
  have e3 : (∑ i : Fin D, (p i - q i) ^ 2) = (∑ i : Fin D, (x i - y i) ^ 2) / 4 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hpi i, hqi i]
      ring
  have hle : (∑ i : Fin D, (x i - y i) ^ 2) / 4 ≤ s := by linarith only [hS]
  have i1 := h x m hx hmb (by
    rw [e1]
    exact hle)
  have i2 := h m y hmb hy (by
    rw [e2]
    exact hle)
  have i3 := h p q hpb hqb (by
    rw [e3]
    exact hle)
  have emid : (fun i ↦ (p i + q i) / 2) = m := by
    funext i
    rw [hpi i, hqi i, hmi i]
    ring
  rw [← hp, e1] at i1
  rw [← hq, e2] at i2
  rw [emid, e3] at i3
  rw [← hm]
  linarith only [i1, i2, i3]

/-! ## Section 2. From the near pairs of a box to all its pairs -/

/-- **MIDPOINT CONVEXITY ON A BOX FROM THE MIDPOINT INEQUALITY AT ITS NEAR PAIRS.** If for some
    `δ > 0` the midpoint inequality with the modulus `κ` holds at every pair of points of the
    box `[a, b]^D` whose squared distance is at most `δ`, then `W` has the modulus `κ` on the
    box (`MidConvexOn`, root 868). No continuity of `W` is asked. -/
theorem midConvexOn_of_near {D : ℕ} {a b κ δ : ℝ} {W : (Fin D → ℝ) → ℝ} (hδ : 0 < δ)
    (h : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      (∑ i : Fin D, (x i - y i) ^ 2) ≤ δ →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2) :
    MidConvexOn D a b W κ := by
  have key : ∀ k : ℕ, ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      (∀ i, y i ∈ Set.Icc a b) → (∑ i : Fin D, (x i - y i) ^ 2) ≤ 4 ^ k * δ →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro x y hx hy hS
      rw [pow_zero, one_mul] at hS
      exact h x y hx hy hS
    | succ k ih =>
      intro x y hx hy hS
      have e : (4 : ℝ) ^ (k + 1) * δ = 4 * (4 ^ k * δ) := by
        rw [pow_succ]
        ring
      rw [e] at hS
      exact midpoint_le_of_quarter_distance ih x y hx hy hS
  intro x y hx hy
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∑ i : Fin D, (x i - y i) ^ 2) / δ)
    (by norm_num : (1 : ℝ) < 4)
  rw [div_lt_iff₀ hδ] at hk
  exact key k x y hx hy hk.le

/-- **THE SAME FROM THE PAIRS WHOSE COORDINATES ARE NEAR.** If the midpoint inequality with the
    modulus `κ` holds at every pair of points of the box with `|x i - y i| ≤ η` at every
    coordinate, for some `η > 0`, then `W` has the modulus `κ` on the box. -/
theorem midConvexOn_of_near_coordinates {D : ℕ} {a b κ η : ℝ} {W : (Fin D → ℝ) → ℝ}
    (hη : 0 < η)
    (h : ∀ x y : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → (∀ i, y i ∈ Set.Icc a b) →
      (∀ i, |x i - y i| ≤ η) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2) :
    MidConvexOn D a b W κ := by
  refine midConvexOn_of_near (pow_pos hη 2) fun x y hx hy hS ↦ h x y hx hy fun i ↦ ?_
  have hi : (x i - y i) ^ 2 ≤ ∑ j : Fin D, (x j - y j) ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ (x j - y j) ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq (hi.trans hS) hη.le

end

end Aperanton.MidpointConvexityOnABoxFromTheMidpointInequalityAtItsNearPairs4D
