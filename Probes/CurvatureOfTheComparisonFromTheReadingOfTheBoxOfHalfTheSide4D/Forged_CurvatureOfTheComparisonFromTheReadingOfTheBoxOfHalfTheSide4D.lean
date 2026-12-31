import Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D

/-!
# A forged claim on `CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D`

The statement on the sums over the two circles with no premise on the term at the distance `N`
of the circle of `2N` steps, the term of the two layers at opposite stops. The claim is false:
at `N = 1`, with `A = B = 0`, the terms `(0, 100)` on the circle of two steps and `0` on the
circle of four, its premises hold and the difference of the two sums is `100` (the known answer
K6 of the probe of this module). Staked before the run: the kernel refuses it with one error,
an application type mismatch at the argument in the place of that premise, where the premise on
the terms of the circle of `4N` steps is given and `ch N ≤ B + A` is expected.
-/

set_option autoImplicit false

open Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D

example (N : ℕ) (hN : 1 ≤ N) (ch cf : ℕ → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∀ i, i < N → ch i - cf i ≤ A)
    (h2 : ∀ i, N + 1 ≤ i → i < 2 * N → ch i - cf (i + 2 * N) ≤ A)
    (h4 : ∀ i, N ≤ i → i ≤ 3 * N → -cf i ≤ B) :
    ∑ i ∈ Finset.range (2 * N), ch i - ∑ i ∈ Finset.range (2 * (2 * N)), cf i ≤
      (2 * (N : ℝ) + 1) * A + (2 * (N : ℝ) + 2) * B :=
  sum_half_sub_sum_full_le N hN ch cf hA hB h1 h2 h4 h4
