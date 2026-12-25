/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LevelsOfAFunctionOfTimeAndLengthFromItsPositivityInTheMirrorOfTheTime4D
import Aperanton.PositiveSumsOfAKernelSummedAlongPathsAgainstAWeight4D
import Aperanton.ContinuumO4Restoration4D

/-!
# The invariance under `O(4)` of a function of one separation from its positivity in two mirrors
(`Aperanton.O4InvarianceOfAFunctionOfOneSeparationFromItsPositivityInTwoMirrors4D`)

A real function `g` of one separation of the four-dimensional space, as the two-point function of
a limit of the rungs is one: continuous away from the origin, unchanged by the permutations and
the changes of sign of the four axes, positive in the mirror of the time and in the mirror that
exchanges the time and the first length, and at most the eighth power of the inverse distance.
Here such a function is proved to be unchanged by every element of `O(4)`.

## What it proves

1. **O(4) from two mirrors** (`o4_invariant_of_two_mirrors`). If `TwoMirrorPositive g`, then
   `g (Q.1.mulVec v) = g v` for every `Q` of `O(4)` and every `v`.
2. **The plane** (`plane_round`). Under the same hypothesis
   `g ![t, x, c, d] = g ![t', x', c, d]` whenever `t² + x² = t'² + x'²`.
3. **The sum along a line** (`alongLine`, `mirrorPositive_alongLine`,
   `mirrorPositive_eighth_alongLine`, `alongLine_rise`, `alongLine_round`). For a continuous
   weight `w` of compact support and a direction `(a, b)` of the two other lengths, the sum of
   `w y * w y' * g ![t, x, (y' - y) * a, (y' - y) * b]` over the pairs of places of the line is,
   as a function of `(t, x)`, positive in the mirror of the time in the sense of `MirrorPositive`,
   and so is that function turned by an eighth of the circle; for a direction of the length one
   it is at most a multiple of the seventh power of the inverse time on the axis; so it depends
   on `t² + x²` alone.
4. **Two even functions with the same sums are equal** (`eq_of_weighedPairs_eq`). Two continuous
   even functions of a difference whose sums against `w y * w y'` agree for every continuous
   weight of compact support are equal.
5. **The bound in every direction from the bound on the axis** (`abs_le_axis`, `bound_of_axis`,
   `twoMirrorPositive_of_axis_bound`). A function that is positive in the mirror of the time and
   unchanged by the changes of sign of the axes is, at a separation of the time `t > 0`, at most
   its value on the axis of the time at `t`. So the bound of the eighth power is asked on the
   axis of the time at short distances alone, with a bound by any power in every direction: the
   sixth clause of `TwoMirrorPositive` follows.
6. **A control** (`twoMirrorPositive_const`). A constant that is not negative satisfies the
   hypothesis.

## From which hypotheses

The six clauses of `TwoMirrorPositive` and nothing else: no measure, no Hilbert space, no
operator, no function of more than two points and no bound on chains of insertions is a
hypothesis. In `twoMirrorPositive_of_axis_bound` the sixth clause is replaced by two weaker
bounds: `g ![r, 0, 0, 0] ≤ C₂ r⁻⁸` for `0 < r ≤ r₀`, and `|g v| ≤ C₁ (1 + |v|⁻²ᴺ)` for some `N`.

## The constants at the values the hypotheses force

The bound asked is the eighth power of the inverse distance, the power of the two-point function
of a field of the dimension four. The sum along a line then rises as the seventh power, below the
bar of the eighth power of `round_of_two_mirrors` of root 2485. The constant of the rise is
`L (C L + C H π)`, with `C` the constant of the bound, `L` the integral of `|w|` and `H` a bound
of `|w|`; no statement names it. In `bound_of_axis` the constant of the bound in every direction
is `256 |C₂| + C₁ (1 + r₀⁻²ᴺ)`: the factor `256 = 4⁴` is the price of the largest of the four
coordinates against the distance, `|v|² ≤ 4 max_μ v_μ²`.

## The controls

`twoMirrorPositive_const` is an instance of the hypothesis. The sum along a line is needed: at
the eighth power itself a function of a time and a length with both mirrors need not be round
(`eighth_power_is_the_edge` of root 2485). The sum is taken along ONE line of the two other
lengths, in every direction, and the function itself is recovered from the sums by two weights
in the shape of a tent.

## The field it works towards

The midpoint clause of the second premise at two points (the second conjunct of
`CoverAnnulusOrdersLayer2AHyp`, root 2371; `InvariantLimits` of root 2507 at two points): the
two-point function of a limit of the rungs, as a function of the separation, is positive in the
mirror of the time, which is exact at every rung, and in the mirror of two exchanged directions,
which root 2497 gives along a cold schedule with a loss that fades; with a bound of the eighth
power it is unchanged by `O(4)`.

## The row

Root 2485 proves the roundness of a function of a time and a length from two sums over levels
and a rise below the eighth power. The module of the levels (`levels_of_mirrorPositive`,
`round_of_two_positivities`) concludes the two sums over levels from two positivities. The module
of the paths (`pos_along_paths`) passes a positivity to sums along paths. Roots 2512 and 2515
prove the invariance under the turns of the plane for functions of the finite lists of labelled
places of the PLANE, from the positivity over all pairs of words and a bound on the chains of
insertions at every order (`turn_invariant`, `OneMirror.turn_of_two_mirrors`). Here the function
is a function of ONE separation of the four-dimensional space, the positivities asked are its
own, and the conclusion is the invariance under all of `O(4)`; the closing step is
`closedSubmonoid_perm_and_rot01_eq_top` of the module `ContinuumO4Restoration4D`.

## The proofs

The kernel of the mirror of the time on the points of positive time, and the kernel of the mirror
of the exchange on the points whose time is ahead of their first length, are kernels with
positive sums over the pairs; along the lines `y ↦ (t, x, y a, y b)` the positivity along paths
gives the first clause of `MirrorPositive` for the sum along a line and for its turn by an eighth
of the circle. The other clauses are the symmetries of `g` under the integral, the continuity of
an integral with a dominated integrand, and the bound. On the axis the sum is at most
`L (C L + C H t⁻⁶ ∫ (t² + s²)⁻¹ ds)` and the last integral is `π / t`. So the sum along a line is
round. Two tents, one at the place `0` and one at the place `s₀`, recover the value of an even
continuous function at `s₀` from its sums, so `g` itself is unchanged by the turns of the plane
of the time and the first length at every place of the two other lengths. The elements of `O(4)`
that leave `g` as it is form a closed submonoid with the permutations of the axes and the turn of
the cosine `3/5`; it is all of `O(4)`. For the bound from the axis: the positivity in the mirror
of the time at the two points `(t/2, 0, 0, 0)` and `(t/2, x, c, d)` with the coefficients
`(1, 1)` and `(1, -1)` gives `|g (t, x, c, d)| ≤ g (t, 0, 0, 0)`; a permutation of the axes and a
change of sign bring the largest coordinate of a separation to the time, and the square of the
distance is at most four times the square of that coordinate.

## The names it supplies

`vec4_congr`, `vec4_eta`, `continuous_vec4`, `PermInvariant`, `FlipInvariant`, `TimePositive`,
`DiagPositive`, `TwoMirrorPositive`, `const_sum_nonneg`, `twoMirrorPositive_const`, `flip_zero`,
`flip_one`, `flip_two`, `flip_three`, `flip_23`, `flip_123`, `flip_all`, `swap01`,
`poleConst_nonneg`, `abs_le_axis`, `abs_le_axis_abs`, `sum_sq_axis`, `bound_of_axis`,
`twoMirrorPositive_of_axis_bound`, `tKer`, `dKer`, `tKer_symm`, `dKer_symm`, `Ahead0`, `Ahead1`,
`posKernel_time`, `posKernel_diag`, `weighedPairs`, `integrable_pairs`, `integrable_weights`,
`weighedPairs_iterated`, `weighedPairs_add_left`, `weighedPairs_add_right`,
`weighedPairs_sub_fun`, `weighedPairs_neg_fun`, `tentWeight`, `continuous_tentWeight`,
`tentWeight_nonneg`, `tentWeight_eq_zero`, `tentWeight_self`, `hasCompactSupport_tentWeight`,
`integral_tentWeight_pos`, `tentWeight_pairs_ge`, `not_pos_of_weighedPairs_zero`,
`weighedPairs_zero_imp_zero`, `eq_of_weighedPairs_eq`, `lineVec`, `sum_sq_lineVec`,
`lineVec_ne_zero`, `continuous_lineVec_s`, `continuous_lineVec_tx`, `tKer_lineVec`, `eighth_sq`,
`ahead_of_pos`, `dKer_lineVec`, `line_even`, `continuous_g_line`, `alongLine`,
`alongLine_congr`, `alongLine_even`, `alongLine_swap`, `alongLine_turn`, `abs_g_line_le`,
`abs_alongLine_le`, `continuousAt_alongLine`, `alongLine_pos`,
`alongLine_eighth_pos`, `inv_scaled`, `integrable_inv_sq_add_sq`, `integral_inv_sq_add_sq`,
`inv_pow_four_le`, `pole_le_of_weighedPairs`, `abs_g_axis_le`, `rpow_neg_seven`,
`alongLine_rise`, `mirrorPositive_alongLine`, `mirrorPositive_eighth_alongLine`,
`alongLine_round`, `exists_unit_dir`, `plane_round`, `turnSubmonoid`, `mem_turnSubmonoid`,
`mulVec_ne_zero`, `continuous_g_mulVec`, `isClosed_turnSubmonoid`, `perm_mem`, `rot_mem`,
`turnSubmonoid_eq_top`, `o4_invariant_of_two_mirrors`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.TwoPointFromTwoMirrors4D

open Aperanton
open Aperanton.ClayYangMillsDefs (Spacetime4)
open Aperanton.LevelsFromMirror4D (MirrorPositive round_of_two_positivities)
open Aperanton.KernelAlongPaths4D (PosKernel pos_along_paths)
open Aperanton.LatticeGroup4D.SignedPerm4 (toOrthogonal ofPerm toOrthogonal_mulVec ofPerm_smul)
open Aperanton.ContinuumO4Restoration4D (rot01Orthogonal rot01Matrix_mulVec
  closedSubmonoid_perm_and_rot01_eq_top)

noncomputable section

/-! ## Vectors with four entries -/

section Vectors

theorem vec4_congr {a a' b b' c c' d d' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') : (![a, b, c, d] : Spacetime4) = ![a', b', c', d'] := by
  rw [ha, hb, hc, hd]

theorem vec4_eta (v : Spacetime4) : v = ![v 0, v 1, v 2, v 3] := by
  funext μ
  fin_cases μ <;> rfl

theorem continuous_vec4 {X : Type*} [TopologicalSpace X] {f0 f1 f2 f3 : X → ℝ}
    (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2) (h3 : Continuous f3) :
    Continuous fun q : X ↦ (![f0 q, f1 q, f2 q, f3 q] : Spacetime4) := by
  refine continuous_pi fun μ ↦ ?_
  fin_cases μ
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end Vectors

/-! ## The hypothesis -/

section Hypothesis

/-- Unchanged by the permutations of the four axes. -/
def PermInvariant (g : Spacetime4 → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 4)) (v : Spacetime4), g (fun μ ↦ v (σ μ)) = g v

/-- Unchanged by the change of the sign of one axis. -/
def FlipInvariant (g : Spacetime4 → ℝ) : Prop :=
  ∀ (μ : Fin 4) (v : Spacetime4), g (fun ν ↦ if ν = μ then -(v ν) else v ν) = g v

/-- Positive in the mirror of the time: for points of positive time, the sum over the pairs of a
point and a mirrored point is not negative. -/
def TimePositive (g : Spacetime4 → ℝ) : Prop :=
  ∀ (n : ℕ) (p : Fin n → Spacetime4) (c : Fin n → ℝ), (∀ i, 0 < p i 0) →
    0 ≤ ∑ i, ∑ j, c i * c j *
      g ![p j 0 + p i 0, p j 1 - p i 1, p j 2 - p i 2, p j 3 - p i 3]

/-- Positive in the mirror that exchanges the time and the first length: for points whose time is
ahead of their first length, the sum over the pairs of a point and a mirrored point is not
negative. -/
def DiagPositive (g : Spacetime4 → ℝ) : Prop :=
  ∀ (n : ℕ) (p : Fin n → Spacetime4) (c : Fin n → ℝ), (∀ i, p i 1 < p i 0) →
    0 ≤ ∑ i, ∑ j, c i * c j *
      g ![p j 0 - p i 1, p j 1 - p i 0, p j 2 - p i 2, p j 3 - p i 3]

/-- **POSITIVE IN TWO MIRRORS.** A real function `g` of one separation of the four-dimensional
space: continuous away from the origin, unchanged by the permutations of the four axes and by the
change of the sign of an axis, positive in the mirror of the time and in the mirror that
exchanges the time and the first length, and at most the eighth power of the inverse distance. -/
structure TwoMirrorPositive (g : Spacetime4 → ℝ) : Prop where
  /-- continuous away from the origin -/
  cont : ∀ v : Spacetime4, v ≠ 0 → ContinuousAt g v
  /-- unchanged by the permutations of the four axes -/
  perm : PermInvariant g
  /-- unchanged by the change of the sign of one axis -/
  flip : FlipInvariant g
  /-- positive in the mirror of the time -/
  timePos : TimePositive g
  /-- positive in the mirror that exchanges the time and the first length -/
  diagPos : DiagPositive g
  /-- at most the eighth power of the inverse distance, and bounded far away -/
  bound : ∃ C : ℝ, ∀ v : Spacetime4, v ≠ 0 → |g v| ≤ C * (1 + ((∑ μ, v μ ^ 2) ^ 4)⁻¹)

theorem const_sum_nonneg {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (k : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, k i * k j * c := by
  have e : ∑ i, ∑ j, k i * k j * c = (∑ i, k i) * (∑ j, k j) * c := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
  rw [e]
  exact mul_nonneg (mul_self_nonneg _) hc

/-- **A CONTROL.** A constant that is not negative is positive in two mirrors. -/
theorem twoMirrorPositive_const {c : ℝ} (hc : 0 ≤ c) :
    TwoMirrorPositive fun _ : Spacetime4 ↦ c where
  cont := fun _ _ ↦ continuousAt_const
  perm := fun _ _ ↦ rfl
  flip := fun _ _ ↦ rfl
  timePos := fun _ _ k _ ↦ const_sum_nonneg hc k
  diagPos := fun _ _ k _ ↦ const_sum_nonneg hc k
  bound := ⟨c, fun v _ ↦ by
    have hX : 0 ≤ ((∑ μ, v μ ^ 2) ^ 4)⁻¹ :=
      inv_nonneg.mpr (pow_nonneg (Finset.sum_nonneg fun μ _ ↦ sq_nonneg (v μ)) 4)
    have h1 := mul_nonneg hc hX
    change |c| ≤ c * (1 + ((∑ μ, v μ ^ 2) ^ 4)⁻¹)
    rw [abs_of_nonneg hc]
    linarith⟩

variable {g : Spacetime4 → ℝ}

theorem flip_zero (hflip : FlipInvariant g) (t x c d : ℝ) :
    g ![-t, x, c, d] = g ![t, x, c, d] := by
  have e : (fun ν : Fin 4 ↦ if ν = 0 then -((![t, x, c, d] : Spacetime4) ν)
      else (![t, x, c, d] : Spacetime4) ν) = ![-t, x, c, d] := by
    funext ν
    fin_cases ν <;> rfl
  exact (congrArg g e).symm.trans (hflip 0 ![t, x, c, d])

theorem flip_one (hflip : FlipInvariant g) (t x c d : ℝ) :
    g ![t, -x, c, d] = g ![t, x, c, d] := by
  have e : (fun ν : Fin 4 ↦ if ν = 1 then -((![t, x, c, d] : Spacetime4) ν)
      else (![t, x, c, d] : Spacetime4) ν) = ![t, -x, c, d] := by
    funext ν
    fin_cases ν <;> rfl
  exact (congrArg g e).symm.trans (hflip 1 ![t, x, c, d])

theorem flip_two (hflip : FlipInvariant g) (t x c d : ℝ) :
    g ![t, x, -c, d] = g ![t, x, c, d] := by
  have e : (fun ν : Fin 4 ↦ if ν = 2 then -((![t, x, c, d] : Spacetime4) ν)
      else (![t, x, c, d] : Spacetime4) ν) = ![t, x, -c, d] := by
    funext ν
    fin_cases ν <;> rfl
  exact (congrArg g e).symm.trans (hflip 2 ![t, x, c, d])

theorem flip_three (hflip : FlipInvariant g) (t x c d : ℝ) :
    g ![t, x, c, -d] = g ![t, x, c, d] := by
  have e : (fun ν : Fin 4 ↦ if ν = 3 then -((![t, x, c, d] : Spacetime4) ν)
      else (![t, x, c, d] : Spacetime4) ν) = ![t, x, c, -d] := by
    funext ν
    fin_cases ν <;> rfl
  exact (congrArg g e).symm.trans (hflip 3 ![t, x, c, d])

theorem flip_23 (hflip : FlipInvariant g) (t x c d : ℝ) :
    g ![t, x, -c, -d] = g ![t, x, c, d] :=
  (flip_two hflip t x c (-d)).trans (flip_three hflip t x c d)

theorem flip_123 (hflip : FlipInvariant g) (t x c d : ℝ) :
    g ![t, -x, -c, -d] = g ![t, x, c, d] :=
  (flip_one hflip t x (-c) (-d)).trans (flip_23 hflip t x c d)

theorem flip_all (hflip : FlipInvariant g) (t x c d : ℝ) :
    g ![-t, -x, -c, -d] = g ![t, x, c, d] :=
  (flip_zero hflip t (-x) (-c) (-d)).trans (flip_123 hflip t x c d)

theorem swap01 (hperm : PermInvariant g) (t x c d : ℝ) :
    g ![x, t, c, d] = g ![t, x, c, d] := by
  have e : (fun μ : Fin 4 ↦ (![t, x, c, d] : Spacetime4) (Equiv.swap (0 : Fin 4) 1 μ)) =
      ![x, t, c, d] := by
    funext μ
    fin_cases μ <;> rfl
  exact (congrArg g e).symm.trans (hperm (Equiv.swap 0 1) ![t, x, c, d])

/-- The constant of a bound by a power of the inverse distance is not negative. -/
theorem poleConst_nonneg {C : ℝ} {N : ℕ}
    (hC : ∀ v : Spacetime4, v ≠ 0 → |g v| ≤ C * (1 + ((∑ μ, v μ ^ 2) ^ N)⁻¹)) : 0 ≤ C := by
  have hv : (fun _ : Fin 4 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have h1 := (abs_nonneg _).trans (hC _ hv)
  have h2 : 0 < 1 + ((∑ μ : Fin 4, (1 : ℝ) ^ 2) ^ N)⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos
      (inv_nonneg.mpr (pow_nonneg (Finset.sum_nonneg fun μ _ ↦ sq_nonneg (1 : ℝ)) N))
  exact nonneg_of_mul_nonneg_left h1 h2

end Hypothesis

/-! ## The bound in every direction from the bound on the axis of the time -/

section AxisBound

variable {g : Spacetime4 → ℝ}

/-- **THE AXIS OF THE TIME DOMINATES.** A function that is positive in the mirror of the time and
unchanged by the changes of sign of the axes is, at a separation of the time `t > 0`, at most its
value on the axis of the time at `t`. -/
theorem abs_le_axis (hflip : FlipInvariant g) (htime : TimePositive g) {t : ℝ} (ht : 0 < t)
    (x c d : ℝ) : |g ![t, x, c, d]| ≤ g ![t, 0, 0, 0] := by
  have hp : ∀ i : Fin 2,
      0 < (![![t / 2, 0, 0, 0], ![t / 2, x, c, d]] : Fin 2 → Spacetime4) i 0 := by
    intro i
    fin_cases i <;> exact half_pos ht
  have ea : g ![t / 2 + t / 2, (0 : ℝ) - 0, (0 : ℝ) - 0, (0 : ℝ) - 0] = g ![t, 0, 0, 0] :=
    congrArg g (vec4_congr (add_halves t) (sub_zero 0) (sub_zero 0) (sub_zero 0))
  have eb : g ![t / 2 + t / 2, x - 0, c - 0, d - 0] = g ![t, x, c, d] :=
    congrArg g (vec4_congr (add_halves t) (sub_zero x) (sub_zero c) (sub_zero d))
  have ec : g ![t / 2 + t / 2, 0 - x, 0 - c, 0 - d] = g ![t, x, c, d] :=
    (congrArg g (vec4_congr (add_halves t) (zero_sub x) (zero_sub c) (zero_sub d))).trans
      (flip_123 hflip t x c d)
  have ed : g ![t / 2 + t / 2, x - x, c - c, d - d] = g ![t, 0, 0, 0] :=
    congrArg g (vec4_congr (add_halves t) (sub_self x) (sub_self c) (sub_self d))
  have h1 := htime 2 ![![t / 2, 0, 0, 0], ![t / 2, x, c, d]] ![1, 1] hp
  have h2 := htime 2 ![![t / 2, 0, 0, 0], ![t / 2, x, c, d]] ![1, -1] hp
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h1 h2
  change 0 ≤ 1 * 1 * g ![t / 2 + t / 2, (0 : ℝ) - 0, (0 : ℝ) - 0, (0 : ℝ) - 0] +
      1 * 1 * g ![t / 2 + t / 2, x - 0, c - 0, d - 0] +
      (1 * 1 * g ![t / 2 + t / 2, 0 - x, 0 - c, 0 - d] +
        1 * 1 * g ![t / 2 + t / 2, x - x, c - c, d - d]) at h1
  change 0 ≤ 1 * 1 * g ![t / 2 + t / 2, (0 : ℝ) - 0, (0 : ℝ) - 0, (0 : ℝ) - 0] +
      1 * -1 * g ![t / 2 + t / 2, x - 0, c - 0, d - 0] +
      (-1 * 1 * g ![t / 2 + t / 2, 0 - x, 0 - c, 0 - d] +
        -1 * -1 * g ![t / 2 + t / 2, x - x, c - c, d - d]) at h2
  rw [ea, eb, ec, ed] at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem abs_le_axis_abs (hflip : FlipInvariant g) (htime : TimePositive g) {t : ℝ}
    (ht : t ≠ 0) (x c d : ℝ) : |g ![t, x, c, d]| ≤ g ![|t|, 0, 0, 0] := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have h := abs_le_axis hflip htime (neg_pos.mpr hneg) x c d
    rw [flip_zero hflip t x c d] at h
    rw [abs_of_neg hneg]
    exact h
  · rw [abs_of_pos hpos]
    exact abs_le_axis hflip htime hpos x c d

theorem sum_sq_axis (m : ℝ) : ∑ μ, (![m, 0, 0, 0] : Spacetime4) μ ^ 2 = m ^ 2 := by
  rw [Fin.sum_univ_four]
  change m ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = m ^ 2
  ring

/-- **THE BOUND IN EVERY DIRECTION FROM THE BOUND ON THE AXIS.** For a function that is unchanged
by the permutations and the changes of sign of the axes and positive in the mirror of the time:
a bound by any power of the inverse distance, and the bound by the eighth power on the axis of
the time at short distances, give the bound by the eighth power in every direction. -/
theorem bound_of_axis (hperm : PermInvariant g) (hflip : FlipInvariant g)
    (htime : TimePositive g) {C₁ : ℝ} {N : ℕ}
    (crude : ∀ v : Spacetime4, v ≠ 0 → |g v| ≤ C₁ * (1 + ((∑ μ, v μ ^ 2) ^ N)⁻¹))
    {C₂ r₀ : ℝ} (hr₀ : 0 < r₀)
    (axis : ∀ r : ℝ, 0 < r → r ≤ r₀ → g ![r, 0, 0, 0] ≤ C₂ * (r ^ 8)⁻¹) :
    ∃ C : ℝ, ∀ v : Spacetime4, v ≠ 0 → |g v| ≤ C * (1 + ((∑ μ, v μ ^ 2) ^ 4)⁻¹) := by
  have hC₁ : 0 ≤ C₁ := poleConst_nonneg crude
  refine ⟨256 * |C₂| + C₁ * (1 + ((r₀ ^ 2) ^ N)⁻¹), fun v hv ↦ ?_⟩
  obtain ⟨μs, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun μ : Fin 4 ↦ |v μ|)
    ⟨0, Finset.mem_univ 0⟩
  have hmax' : ∀ ν : Fin 4, |v ν| ≤ |v μs| := fun ν ↦ hmax ν (Finset.mem_univ ν)
  have hne : v μs ≠ 0 := by
    intro h0
    apply hv
    funext ν
    have h1 := hmax' ν
    rw [h0, abs_zero] at h1
    exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
  have hm : 0 < |v μs| := abs_pos.mpr hne
  have hsum : ∑ μ, v μ ^ 2 ≤ 4 * |v μs| ^ 2 := by
    rw [Fin.sum_univ_four]
    have h0 := pow_le_pow_left₀ (abs_nonneg (v 0)) (hmax' 0) 2
    have h1 := pow_le_pow_left₀ (abs_nonneg (v 1)) (hmax' 1) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg (v 2)) (hmax' 2) 2
    have h3 := pow_le_pow_left₀ (abs_nonneg (v 3)) (hmax' 3) 2
    have e0 := sq_abs (v 0)
    have e1 := sq_abs (v 1)
    have e2 := sq_abs (v 2)
    have e3 := sq_abs (v 3)
    linarith
  have hS : 0 < ∑ μ, v μ ^ 2 := by
    have h1 : v μs ^ 2 ≤ ∑ μ, v μ ^ 2 :=
      Finset.single_le_sum (f := fun μ ↦ v μ ^ 2) (fun i _ ↦ sq_nonneg (v i))
        (Finset.mem_univ μs)
    have h2 : 0 < v μs ^ 2 := by
      have e := sq_abs (v μs)
      have h3 := pow_pos hm 2
      linarith
    linarith
  have hX : 0 ≤ ((∑ μ, v μ ^ 2) ^ 4)⁻¹ := inv_nonneg.mpr (pow_nonneg hS.le 4)
  have hC₃ : 0 ≤ C₁ * (1 + ((r₀ ^ 2) ^ N)⁻¹) :=
    mul_nonneg hC₁ (add_nonneg zero_le_one (inv_nonneg.mpr (pow_nonneg (sq_nonneg r₀) N)))
  have hC₂ := abs_nonneg C₂
  have eu : (fun μ ↦ v (Equiv.swap 0 μs μ)) =
      ![v μs, v (Equiv.swap 0 μs 1), v (Equiv.swap 0 μs 2), v (Equiv.swap 0 μs 3)] := by
    funext μ
    fin_cases μ
    · exact congrArg v (Equiv.swap_apply_left 0 μs)
    · rfl
    · rfl
    · rfl
  have hgv : g v =
      g ![v μs, v (Equiv.swap 0 μs 1), v (Equiv.swap 0 μs 2), v (Equiv.swap 0 μs 3)] :=
    (hperm (Equiv.swap 0 μs) v).symm.trans (congrArg g eu)
  have hA : |g v| ≤ g ![|v μs|, 0, 0, 0] := by
    rw [hgv]
    exact abs_le_axis_abs hflip htime hne _ _ _
  refine hA.trans ?_
  by_cases hle : |v μs| ≤ r₀
  · have h1 := axis |v μs| hm hle
    have h2 : (|v μs| ^ 8)⁻¹ ≤ 256 * ((∑ μ, v μ ^ 2) ^ 4)⁻¹ := by
      have h3 : (∑ μ, v μ ^ 2) ^ 4 ≤ (4 * |v μs| ^ 2) ^ 4 := pow_le_pow_left₀ hS.le hsum 4
      have e : (4 * |v μs| ^ 2) ^ 4 = 256 * |v μs| ^ 8 := by ring
      rw [e] at h3
      have h4 : (256 * |v μs| ^ 8)⁻¹ ≤ ((∑ μ, v μ ^ 2) ^ 4)⁻¹ := inv_anti₀ (pow_pos hS 4) h3
      rw [mul_inv] at h4
      linarith
    have h5 : C₂ * (|v μs| ^ 8)⁻¹ ≤ |C₂| * (|v μs| ^ 8)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_abs_self C₂) (inv_nonneg.mpr (pow_nonneg hm.le 8))
    have h6 : |C₂| * (|v μs| ^ 8)⁻¹ ≤ |C₂| * (256 * ((∑ μ, v μ ^ 2) ^ 4)⁻¹) :=
      mul_le_mul_of_nonneg_left h2 hC₂
    have h7 := mul_nonneg hC₂ hX
    have h8 := mul_nonneg hC₃ hX
    nlinarith [h1, h5, h6, h7, h8]
  · have hlt : r₀ < |v μs| := not_le.mp hle
    have hne' : (![|v μs|, 0, 0, 0] : Spacetime4) ≠ 0 := fun h ↦ hm.ne' (congrFun h 0)
    have h1 := crude _ hne'
    rw [sum_sq_axis] at h1
    have h2 : ((|v μs| ^ 2) ^ N)⁻¹ ≤ ((r₀ ^ 2) ^ N)⁻¹ :=
      inv_anti₀ (pow_pos (pow_pos hr₀ 2) N)
        (pow_le_pow_left₀ (sq_nonneg r₀) (pow_le_pow_left₀ hr₀.le hlt.le 2) N)
    have h3 := mul_le_mul_of_nonneg_left h2 hC₁
    have h4 := le_abs_self (g ![|v μs|, 0, 0, 0])
    have h7 := mul_nonneg hC₂ hX
    have h8 := mul_nonneg hC₃ hX
    nlinarith [h1, h3, h4, h7, h8]

/-- **POSITIVE IN TWO MIRRORS, WITH THE BOUND ON THE AXIS ALONE.** The bound of the eighth power
is asked on the axis of the time at short distances, and a bound by any power in every
direction. -/
theorem twoMirrorPositive_of_axis_bound (hcont : ∀ v : Spacetime4, v ≠ 0 → ContinuousAt g v)
    (hperm : PermInvariant g) (hflip : FlipInvariant g) (htime : TimePositive g)
    (hdiag : DiagPositive g) {C₁ : ℝ} {N : ℕ}
    (crude : ∀ v : Spacetime4, v ≠ 0 → |g v| ≤ C₁ * (1 + ((∑ μ, v μ ^ 2) ^ N)⁻¹))
    {C₂ r₀ : ℝ} (hr₀ : 0 < r₀)
    (axis : ∀ r : ℝ, 0 < r → r ≤ r₀ → g ![r, 0, 0, 0] ≤ C₂ * (r ^ 8)⁻¹) :
    TwoMirrorPositive g :=
  ⟨hcont, hperm, hflip, htime, hdiag, bound_of_axis hperm hflip htime crude hr₀ axis⟩

end AxisBound

/-! ## The kernels of the two mirrors -/

section Kernels

/-- The kernel of the mirror of the time: the function at the separation of a point from the
mirror image of another. -/
def tKer (g : Spacetime4 → ℝ) (p q : Spacetime4) : ℝ :=
  g ![q 0 + p 0, q 1 - p 1, q 2 - p 2, q 3 - p 3]

/-- The kernel of the mirror that exchanges the time and the first length. -/
def dKer (g : Spacetime4 → ℝ) (p q : Spacetime4) : ℝ :=
  g ![q 0 - p 1, q 1 - p 0, q 2 - p 2, q 3 - p 3]

variable {g : Spacetime4 → ℝ}

theorem tKer_symm (hg : TwoMirrorPositive g) (p q : Spacetime4) : tKer g p q = tKer g q p := by
  have h := flip_123 hg.flip (p 0 + q 0) (q 1 - p 1) (q 2 - p 2) (q 3 - p 3)
  rw [neg_sub, neg_sub, neg_sub] at h
  unfold tKer
  rw [h, add_comm (q 0) (p 0)]

theorem dKer_symm (hg : TwoMirrorPositive g) (p q : Spacetime4) : dKer g p q = dKer g q p := by
  have h := flip_all hg.flip (q 1 - p 0) (q 0 - p 1) (q 2 - p 2) (q 3 - p 3)
  rw [neg_sub, neg_sub, neg_sub, neg_sub] at h
  unfold dKer
  rw [h]
  exact (swap01 hg.perm (q 0 - p 1) (q 1 - p 0) (q 2 - p 2) (q 3 - p 3)).symm

/-- The points of positive time. -/
abbrev Ahead0 : Type := {p : Spacetime4 // 0 < p 0}

/-- The points whose time is ahead of their first length. -/
abbrev Ahead1 : Type := {p : Spacetime4 // p 1 < p 0}

theorem posKernel_time (hg : TwoMirrorPositive g) :
    PosKernel fun p q : Ahead0 ↦ tKer g p.1 q.1 where
  symm := fun p q ↦ tKer_symm hg p.1 q.1
  pos := fun n p c ↦ hg.timePos n (fun i ↦ (p i).1) c fun i ↦ (p i).2

theorem posKernel_diag (hg : TwoMirrorPositive g) :
    PosKernel fun p q : Ahead1 ↦ dKer g p.1 q.1 where
  symm := fun p q ↦ dKer_symm hg p.1 q.1
  pos := fun n p c ↦ hg.diagPos n (fun i ↦ (p i).1) c fun i ↦ (p i).2

end Kernels

/-! ## The sums of pairs against two weights -/

section Pairs

/-- The sum over the pairs of places of a line of a function `F` of their difference, against the
weights `w₁` and `w₂`. -/
def weighedPairs (F w₁ w₂ : ℝ → ℝ) : ℝ := ∫ z : ℝ × ℝ, w₁ z.1 * w₂ z.2 * F (z.2 - z.1)

theorem integrable_pairs {F w₁ w₂ : ℝ → ℝ} (hF : Continuous F) (c₁ : Continuous w₁)
    (k₁ : HasCompactSupport w₁) (c₂ : Continuous w₂) (k₂ : HasCompactSupport w₂) :
    Integrable fun z : ℝ × ℝ ↦ w₁ z.1 * w₂ z.2 * F (z.2 - z.1) := by
  have hcont : Continuous fun z : ℝ × ℝ ↦ w₁ z.1 * w₂ z.2 * F (z.2 - z.1) :=
    ((c₁.comp continuous_fst).mul (c₂.comp continuous_snd)).mul
      (hF.comp (continuous_snd.sub continuous_fst))
  refine hcont.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (k₁.isCompact.prod k₂.isCompact) fun z hz ↦ ?_
  change w₁ z.1 * w₂ z.2 * F (z.2 - z.1) = 0
  by_cases h1 : z.1 ∈ tsupport w₁
  · have h2 : z.2 ∉ tsupport w₂ := fun h2 ↦ hz (Set.mem_prod.mpr ⟨h1, h2⟩)
    rw [image_eq_zero_of_notMem_tsupport h2, mul_zero, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul, zero_mul]

theorem integrable_weights {w₁ w₂ : ℝ → ℝ} (c₁ : Continuous w₁) (k₁ : HasCompactSupport w₁)
    (c₂ : Continuous w₂) (k₂ : HasCompactSupport w₂) :
    Integrable fun z : ℝ × ℝ ↦ w₁ z.1 * w₂ z.2 :=
  (integrable_pairs (F := fun _ ↦ (1 : ℝ)) continuous_const c₁ k₁ c₂ k₂).congr
    (Eventually.of_forall fun z ↦ mul_one (w₁ z.1 * w₂ z.2))

/-- The sum of pairs as two sums, one after the other. -/
theorem weighedPairs_iterated {F w₁ w₂ : ℝ → ℝ} (hF : Continuous F) (c₁ : Continuous w₁)
    (k₁ : HasCompactSupport w₁) (c₂ : Continuous w₂) (k₂ : HasCompactSupport w₂) :
    weighedPairs F w₁ w₂ = ∫ y, ∫ y', w₁ y * w₂ y' * F (y' - y) :=
  integral_prod _ (integrable_pairs hF c₁ k₁ c₂ k₂)

theorem weighedPairs_add_left {F w₁ w₂ k : ℝ → ℝ} (hF : Continuous F) (c₁ : Continuous w₁)
    (k₁ : HasCompactSupport w₁) (c₂ : Continuous w₂) (k₂ : HasCompactSupport w₂)
    (ck : Continuous k) (kk : HasCompactSupport k) :
    weighedPairs F (fun y ↦ w₁ y + w₂ y) k = weighedPairs F w₁ k + weighedPairs F w₂ k := by
  have h := integral_add (integrable_pairs hF c₁ k₁ ck kk) (integrable_pairs hF c₂ k₂ ck kk)
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change (w₁ z.1 + w₂ z.1) * k z.2 * F (z.2 - z.1) =
    w₁ z.1 * k z.2 * F (z.2 - z.1) + w₂ z.1 * k z.2 * F (z.2 - z.1)
  ring

theorem weighedPairs_add_right {F k w₁ w₂ : ℝ → ℝ} (hF : Continuous F) (ck : Continuous k)
    (kk : HasCompactSupport k) (c₁ : Continuous w₁) (k₁ : HasCompactSupport w₁)
    (c₂ : Continuous w₂) (k₂ : HasCompactSupport w₂) :
    weighedPairs F k (fun y ↦ w₁ y + w₂ y) = weighedPairs F k w₁ + weighedPairs F k w₂ := by
  have h := integral_add (integrable_pairs hF ck kk c₁ k₁) (integrable_pairs hF ck kk c₂ k₂)
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change k z.1 * (w₁ z.2 + w₂ z.2) * F (z.2 - z.1) =
    k z.1 * w₁ z.2 * F (z.2 - z.1) + k z.1 * w₂ z.2 * F (z.2 - z.1)
  ring

theorem weighedPairs_sub_fun {F G w₁ w₂ : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (c₁ : Continuous w₁) (k₁ : HasCompactSupport w₁) (c₂ : Continuous w₂)
    (k₂ : HasCompactSupport w₂) :
    weighedPairs (fun s ↦ F s - G s) w₁ w₂ = weighedPairs F w₁ w₂ - weighedPairs G w₁ w₂ := by
  have h := integral_sub (integrable_pairs hF c₁ k₁ c₂ k₂) (integrable_pairs hG c₁ k₁ c₂ k₂)
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change w₁ z.1 * w₂ z.2 * (F (z.2 - z.1) - G (z.2 - z.1)) =
    w₁ z.1 * w₂ z.2 * F (z.2 - z.1) - w₁ z.1 * w₂ z.2 * G (z.2 - z.1)
  ring

theorem weighedPairs_neg_fun (F w₁ w₂ : ℝ → ℝ) :
    weighedPairs (fun s ↦ -F s) w₁ w₂ = -weighedPairs F w₁ w₂ := by
  have h := integral_neg (μ := (volume : Measure (ℝ × ℝ)))
    fun z : ℝ × ℝ ↦ w₁ z.1 * w₂ z.2 * F (z.2 - z.1)
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change w₁ z.1 * w₂ z.2 * -F (z.2 - z.1) = -(w₁ z.1 * w₂ z.2 * F (z.2 - z.1))
  ring

end Pairs

/-! ## Weights in the shape of a tent, and the function from its sums -/

section Tents

/-- A weight in the shape of a tent: the height `δ` at the place `c`, and zero outside
`[c - δ, c + δ]`. -/
def tentWeight (c δ : ℝ) (y : ℝ) : ℝ := max 0 (δ - |y - c|)

theorem continuous_tentWeight (c δ : ℝ) : Continuous (tentWeight c δ) := by
  have h1 : Continuous fun y : ℝ ↦ |y - c| :=
    continuous_abs.comp (continuous_id.sub continuous_const)
  have h2 : Continuous fun y : ℝ ↦ δ - |y - c| := continuous_const.sub h1
  have h3 : Continuous fun y : ℝ ↦ max 0 (δ - |y - c|) := continuous_const.max h2
  exact h3

theorem tentWeight_nonneg (c δ y : ℝ) : 0 ≤ tentWeight c δ y := le_max_left _ _

theorem tentWeight_eq_zero {c δ y : ℝ} (h : δ ≤ |y - c|) : tentWeight c δ y = 0 :=
  max_eq_left (sub_nonpos.mpr h)

theorem tentWeight_self {c δ : ℝ} (hδ : 0 < δ) : tentWeight c δ c = δ := by
  unfold tentWeight
  rw [sub_self, abs_zero, sub_zero]
  exact max_eq_right hδ.le

theorem hasCompactSupport_tentWeight (c δ : ℝ) : HasCompactSupport (tentWeight c δ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := c - δ) (b := c + δ)) fun y hy ↦ ?_
  refine tentWeight_eq_zero ?_
  by_contra hlt
  rw [not_le, abs_lt] at hlt
  apply hy
  rw [Set.mem_Icc]
  constructor <;> linarith [hlt.1, hlt.2]

theorem integral_tentWeight_pos {c δ : ℝ} (hδ : 0 < δ) : 0 < ∫ y, tentWeight c δ y := by
  refine (continuous_tentWeight c δ).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hasCompactSupport_tentWeight c δ) (fun y ↦ tentWeight_nonneg c δ y) (x := c) ?_
  rw [tentWeight_self hδ]
  exact hδ.ne'

/-- The sum of pairs against two tents is at least a lower bound of the function near the
difference of their places, times the two integrals of the tents. -/
theorem tentWeight_pairs_ge {F : ℝ → ℝ} (hF : Continuous F) {m u δ c₁ c₂ : ℝ}
    (hu : c₂ - c₁ = u) (hm : ∀ s : ℝ, |s - u| < 2 * δ → m ≤ F s) :
    m * ((∫ y, tentWeight c₁ δ y) * ∫ y, tentWeight c₂ δ y) ≤
      weighedPairs F (tentWeight c₁ δ) (tentWeight c₂ δ) := by
  have hint := integrable_pairs hF (continuous_tentWeight c₁ δ)
    (hasCompactSupport_tentWeight c₁ δ) (continuous_tentWeight c₂ δ)
    (hasCompactSupport_tentWeight c₂ δ)
  have hintm := integrable_pairs (F := fun _ ↦ m) continuous_const (continuous_tentWeight c₁ δ)
    (hasCompactSupport_tentWeight c₁ δ) (continuous_tentWeight c₂ δ)
    (hasCompactSupport_tentWeight c₂ δ)
  have hle : ∫ z : ℝ × ℝ, tentWeight c₁ δ z.1 * tentWeight c₂ δ z.2 * m ≤
      ∫ z : ℝ × ℝ, tentWeight c₁ δ z.1 * tentWeight c₂ δ z.2 * F (z.2 - z.1) := by
    refine integral_mono hintm hint fun z ↦ ?_
    change tentWeight c₁ δ z.1 * tentWeight c₂ δ z.2 * m ≤
      tentWeight c₁ δ z.1 * tentWeight c₂ δ z.2 * F (z.2 - z.1)
    have hP : 0 ≤ tentWeight c₁ δ z.1 * tentWeight c₂ δ z.2 :=
      mul_nonneg (tentWeight_nonneg c₁ δ z.1) (tentWeight_nonneg c₂ δ z.2)
    by_cases h : |z.1 - c₁| < δ ∧ |z.2 - c₂| < δ
    · have a1 := abs_lt.mp h.1
      have a2 := abs_lt.mp h.2
      have hs : |z.2 - z.1 - u| < 2 * δ := by
        rw [abs_lt]
        constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, hu]
      exact mul_le_mul_of_nonneg_left (hm _ hs) hP
    · have hz : tentWeight c₁ δ z.1 * tentWeight c₂ δ z.2 = 0 := by
        rcases not_and_or.mp h with h1 | h2
        · rw [tentWeight_eq_zero (not_lt.mp h1), zero_mul]
        · rw [tentWeight_eq_zero (not_lt.mp h2), mul_zero]
      exact le_of_eq (by rw [hz, zero_mul, zero_mul])
  have h1 : ∫ z : ℝ × ℝ, tentWeight c₁ δ z.1 * tentWeight c₂ δ z.2 * m =
      (∫ z : ℝ × ℝ, tentWeight c₁ δ z.1 * tentWeight c₂ δ z.2) * m :=
    integral_mul_const m _
  have h2 : ∫ z : ℝ × ℝ, tentWeight c₁ δ z.1 * tentWeight c₂ δ z.2 =
      (∫ y, tentWeight c₁ δ y) * ∫ y, tentWeight c₂ δ y :=
    integral_prod_mul (tentWeight c₁ δ) (tentWeight c₂ δ)
  rw [h1, h2] at hle
  rw [mul_comm]
  exact hle

/-- An even continuous function whose sums against `w y * w y'` vanish for every weight is not
positive anywhere. -/
theorem not_pos_of_weighedPairs_zero {D : ℝ → ℝ} (hD : Continuous D) (eD : ∀ s, D (-s) = D s)
    (h : ∀ w : ℝ → ℝ, Continuous w → HasCompactSupport w → weighedPairs D w w = 0) (s₀ : ℝ) :
    ¬ 0 < D s₀ := by
  intro hpos
  obtain ⟨ε, hε, hεD⟩ := Metric.continuousAt_iff.mp (hD.continuousAt (x := s₀)) (D s₀ / 2)
    (half_pos hpos)
  have hδ : 0 < ε / 2 := half_pos hε
  have hm1 : ∀ s : ℝ, |s - s₀| < 2 * (ε / 2) → D s₀ / 2 ≤ D s := by
    intro s hs
    have h1 : dist s s₀ < ε := by
      rw [Real.dist_eq]
      linarith
    have h2 := hεD h1
    rw [Real.dist_eq] at h2
    have h3 := (abs_lt.mp h2).1
    linarith
  have hm2 : ∀ s : ℝ, |s - -s₀| < 2 * (ε / 2) → D s₀ / 2 ≤ D s := by
    intro s hs
    have a1 := abs_lt.mp hs
    have h1 : |-s - s₀| < 2 * (ε / 2) := by
      rw [abs_lt]
      constructor <;> linarith [a1.1, a1.2]
    have h2 := hm1 (-s) h1
    rw [eD s] at h2
    exact h2
  have c1 := continuous_tentWeight 0 (ε / 2)
  have k1 := hasCompactSupport_tentWeight 0 (ε / 2)
  have c2 := continuous_tentWeight s₀ (ε / 2)
  have k2 := hasCompactSupport_tentWeight s₀ (ε / 2)
  have I1 := integral_tentWeight_pos (c := 0) hδ
  have I2 := integral_tentWeight_pos (c := s₀) hδ
  have hsum := h (fun y ↦ tentWeight 0 (ε / 2) y + tentWeight s₀ (ε / 2) y) (c1.add c2)
    (k1.add k2)
  have h11 := h (tentWeight 0 (ε / 2)) c1 k1
  have h22 := h (tentWeight s₀ (ε / 2)) c2 k2
  have e1 := weighedPairs_add_left
    (k := fun y ↦ tentWeight 0 (ε / 2) y + tentWeight s₀ (ε / 2) y) hD c1 k1 c2 k2
    (c1.add c2) (k1.add k2)
  have e2 := weighedPairs_add_right hD c1 k1 c1 k1 c2 k2
  have e3 := weighedPairs_add_right hD c2 k2 c1 k1 c2 k2
  have g12 := tentWeight_pairs_ge hD (m := D s₀ / 2) (u := s₀) (δ := ε / 2) (c₁ := 0)
    (c₂ := s₀) (sub_zero s₀) hm1
  have g21 := tentWeight_pairs_ge hD (m := D s₀ / 2) (u := -s₀) (δ := ε / 2) (c₁ := s₀)
    (c₂ := 0) (zero_sub s₀) hm2
  have hP : 0 < D s₀ / 2 *
      ((∫ y, tentWeight 0 (ε / 2) y) * ∫ y, tentWeight s₀ (ε / 2) y) :=
    mul_pos (half_pos hpos) (mul_pos I1 I2)
  have hP' : D s₀ / 2 * ((∫ y, tentWeight s₀ (ε / 2) y) * ∫ y, tentWeight 0 (ε / 2) y) =
      D s₀ / 2 * ((∫ y, tentWeight 0 (ε / 2) y) * ∫ y, tentWeight s₀ (ε / 2) y) := by
    ring
  linarith [hsum, e1, e2, e3, h11, h22, g12, g21, hP, hP']

/-- An even continuous function whose sums against `w y * w y'` vanish for every weight is zero. -/
theorem weighedPairs_zero_imp_zero {D : ℝ → ℝ} (hD : Continuous D) (eD : ∀ s, D (-s) = D s)
    (h : ∀ w : ℝ → ℝ, Continuous w → HasCompactSupport w → weighedPairs D w w = 0) (s₀ : ℝ) :
    D s₀ = 0 := by
  have h1 := not_pos_of_weighedPairs_zero hD eD h s₀
  have hneg : ∀ w : ℝ → ℝ, Continuous w → HasCompactSupport w →
      weighedPairs (fun s ↦ -D s) w w = 0 := fun w cw kw ↦ by
    rw [weighedPairs_neg_fun, h w cw kw, neg_zero]
  have h2 : ¬ 0 < -D s₀ :=
    not_pos_of_weighedPairs_zero (D := fun s ↦ -D s) hD.neg
      (fun s ↦ congrArg Neg.neg (eD s)) hneg s₀
  exact le_antisymm (not_lt.mp h1) (by linarith [not_lt.mp h2])

/-- **TWO EVEN CONTINUOUS FUNCTIONS WITH THE SAME SUMS AGAINST EVERY WEIGHT ARE EQUAL.** -/
theorem eq_of_weighedPairs_eq {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (eF : ∀ s, F (-s) = F s) (eG : ∀ s, G (-s) = G s)
    (h : ∀ w : ℝ → ℝ, Continuous w → HasCompactSupport w →
      weighedPairs F w w = weighedPairs G w w) (s₀ : ℝ) : F s₀ = G s₀ := by
  have hz : ∀ w : ℝ → ℝ, Continuous w → HasCompactSupport w →
      weighedPairs (fun s ↦ F s - G s) w w = 0 := fun w cw kw ↦ by
    rw [weighedPairs_sub_fun hF hG cw kw cw kw, h w cw kw, sub_self]
  have h0 : F s₀ - G s₀ = 0 :=
    weighedPairs_zero_imp_zero (D := fun s ↦ F s - G s) (hF.sub hG)
      (fun s ↦ congrArg₂ (fun u v : ℝ ↦ u - v) (eF s) (eG s)) hz s₀
  exact sub_eq_zero.mp h0

end Tents

/-! ## The lines of the two other lengths -/

section Lines

variable {g : Spacetime4 → ℝ}

/-- A point of the plane of the time and the first length, displaced by `s` times the direction
`(a, b)` of the two other lengths. -/
def lineVec (a b t x s : ℝ) : Spacetime4 := ![t, x, s * a, s * b]

theorem sum_sq_lineVec (a b t x s : ℝ) :
    ∑ μ, (lineVec a b t x s) μ ^ 2 = t ^ 2 + x ^ 2 + (s * a) ^ 2 + (s * b) ^ 2 := by
  rw [Fin.sum_univ_four]
  rfl

theorem lineVec_ne_zero {t x : ℝ} (h0 : 0 < t ^ 2 + x ^ 2) (a b s : ℝ) :
    lineVec a b t x s ≠ 0 := by
  intro h
  have ht : t = 0 := congrFun h 0
  have hx : x = 0 := congrFun h 1
  rw [ht, hx] at h0
  norm_num at h0

theorem continuous_lineVec_s (a b t x : ℝ) : Continuous fun s : ℝ ↦ lineVec a b t x s :=
  continuous_vec4 continuous_const continuous_const (continuous_id.mul continuous_const)
    (continuous_id.mul continuous_const)

theorem continuous_lineVec_tx (a b s : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ lineVec a b p.1 p.2 s :=
  continuous_vec4 continuous_fst continuous_snd continuous_const continuous_const

theorem tKer_lineVec (g : Spacetime4 → ℝ) (a b t x y t' x' y' : ℝ) :
    tKer g (lineVec a b t x y) (lineVec a b t' x' y') =
      g (lineVec a b (t + t') (x' - x) (y' - y)) := by
  change g ![t' + t, x' - x, y' * a - y * a, y' * b - y * b] =
    g ![t + t', x' - x, (y' - y) * a, (y' - y) * b]
  exact congrArg g (vec4_congr (add_comm t' t) rfl (sub_mul y' y a).symm (sub_mul y' y b).symm)

theorem eighth_sq (A B : ℝ) :
    ((A - B) / Real.sqrt 2) ^ 2 + ((A + B) / Real.sqrt 2) ^ 2 = A ^ 2 + B ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, div_pow, h2]
  ring

theorem ahead_of_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    -((t + x) / Real.sqrt 2) < (t - x) / Real.sqrt 2 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h : 0 < (t - x) / Real.sqrt 2 + (t + x) / Real.sqrt 2 := by
    rw [← add_div]
    exact div_pos (by linarith) hs
  linarith

theorem dKer_lineVec (hg : TwoMirrorPositive g) (a b t x y t' x' y' : ℝ) :
    dKer g (lineVec a b ((t - x) / Real.sqrt 2) (-((t + x) / Real.sqrt 2)) y)
        (lineVec a b ((t' - x') / Real.sqrt 2) (-((t' + x') / Real.sqrt 2)) y') =
      g (lineVec a b ((t + t' - (x' - x)) / Real.sqrt 2) ((t + t' + (x' - x)) / Real.sqrt 2)
        (y' - y)) := by
  change g ![(t' - x') / Real.sqrt 2 - -((t + x) / Real.sqrt 2),
      -((t' + x') / Real.sqrt 2) - (t - x) / Real.sqrt 2, y' * a - y * a, y' * b - y * b] =
    g ![(t + t' - (x' - x)) / Real.sqrt 2, (t + t' + (x' - x)) / Real.sqrt 2, (y' - y) * a,
      (y' - y) * b]
  have e : (![(t' - x') / Real.sqrt 2 - -((t + x) / Real.sqrt 2),
      -((t' + x') / Real.sqrt 2) - (t - x) / Real.sqrt 2, y' * a - y * a,
      y' * b - y * b] : Spacetime4) =
      ![(t + t' - (x' - x)) / Real.sqrt 2, -((t + t' + (x' - x)) / Real.sqrt 2),
        (y' - y) * a, (y' - y) * b] :=
    vec4_congr (by ring) (by ring) (sub_mul y' y a).symm (sub_mul y' y b).symm
  exact (congrArg g e).trans (flip_one hg.flip _ _ _ _)

theorem line_even (hg : TwoMirrorPositive g) (a b t x s : ℝ) :
    g (lineVec a b t x (-s)) = g (lineVec a b t x s) := by
  change g ![t, x, -s * a, -s * b] = g ![t, x, s * a, s * b]
  rw [neg_mul, neg_mul]
  exact flip_23 hg.flip t x (s * a) (s * b)

theorem continuous_g_line (hg : TwoMirrorPositive g) {t x : ℝ} (h0 : 0 < t ^ 2 + x ^ 2)
    (a b : ℝ) : Continuous fun s : ℝ ↦ g (lineVec a b t x s) := by
  refine continuous_iff_continuousAt.mpr fun s ↦ ?_
  exact ContinuousAt.comp (f := fun s : ℝ ↦ lineVec a b t x s)
    (hg.cont _ (lineVec_ne_zero h0 a b s)) (continuous_lineVec_s a b t x).continuousAt

end Lines

/-! ## The sum along a line -/

section AlongLine

variable {g : Spacetime4 → ℝ}

/-- **THE SUM ALONG A LINE.** The function at the separation `(t, x)` in the plane of the time
and the first length and `(y' - y) (a, b)` in the two other lengths, summed over the pairs of
places `y`, `y'` of the line against the weight `w y * w y'`. -/
def alongLine (g : Spacetime4 → ℝ) (w : ℝ → ℝ) (a b t x : ℝ) : ℝ :=
  weighedPairs (fun s ↦ g (lineVec a b t x s)) w w

theorem alongLine_congr (w : ℝ → ℝ) (a b : ℝ) {t x t' x' : ℝ}
    (h : ∀ s : ℝ, g (lineVec a b t x s) = g (lineVec a b t' x' s)) :
    alongLine g w a b t x = alongLine g w a b t' x' := by
  unfold alongLine weighedPairs
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  exact congrArg (fun r : ℝ ↦ w z.1 * w z.2 * r) (h (z.2 - z.1))

theorem alongLine_even (hg : TwoMirrorPositive g) (w : ℝ → ℝ) (a b t x : ℝ) :
    alongLine g w a b t (-x) = alongLine g w a b t x :=
  alongLine_congr w a b fun s ↦ flip_one hg.flip t x (s * a) (s * b)

theorem alongLine_swap (hg : TwoMirrorPositive g) (w : ℝ → ℝ) (a b t x : ℝ) :
    alongLine g w a b x t = alongLine g w a b t x :=
  alongLine_congr w a b fun s ↦ swap01 hg.perm t x (s * a) (s * b)

theorem alongLine_turn (hg : TwoMirrorPositive g) (w : ℝ → ℝ) (a b t x : ℝ) :
    alongLine g w a b (-x) t = alongLine g w a b t x :=
  alongLine_congr w a b fun s ↦
    (swap01 hg.perm t (-x) (s * a) (s * b)).trans (flip_one hg.flip t x (s * a) (s * b))

theorem abs_g_line_le {C : ℝ}
    (hC : ∀ v : Spacetime4, v ≠ 0 → |g v| ≤ C * (1 + ((∑ μ, v μ ^ 2) ^ 4)⁻¹))
    {t x r : ℝ} (hr : 0 < r) (hrt : r ≤ t ^ 2 + x ^ 2) (a b s : ℝ) :
    |g (lineVec a b t x s)| ≤ C * (1 + (r ^ 4)⁻¹) := by
  have h0 : 0 < t ^ 2 + x ^ 2 := lt_of_lt_of_le hr hrt
  have h1 := hC _ (lineVec_ne_zero h0 a b s)
  rw [sum_sq_lineVec] at h1
  have h2 : r ≤ t ^ 2 + x ^ 2 + (s * a) ^ 2 + (s * b) ^ 2 := by
    have ha := sq_nonneg (s * a)
    have hb := sq_nonneg (s * b)
    linarith
  have h3 : ((t ^ 2 + x ^ 2 + (s * a) ^ 2 + (s * b) ^ 2) ^ 4)⁻¹ ≤ (r ^ 4)⁻¹ :=
    inv_anti₀ (pow_pos hr 4) (pow_le_pow_left₀ hr.le h2 4)
  have hC0 := poleConst_nonneg hC
  have h4 : C * (1 + ((t ^ 2 + x ^ 2 + (s * a) ^ 2 + (s * b) ^ 2) ^ 4)⁻¹) ≤
      C * (1 + (r ^ 4)⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hC0
  exact h1.trans h4

theorem abs_alongLine_le {C : ℝ}
    (hC : ∀ v : Spacetime4, v ≠ 0 → |g v| ≤ C * (1 + ((∑ μ, v μ ^ 2) ^ 4)⁻¹))
    {w : ℝ → ℝ} (cw : Continuous w) (kw : HasCompactSupport w) {t x r : ℝ} (hr : 0 < r)
    (hrt : r ≤ t ^ 2 + x ^ 2) (a b : ℝ) :
    |alongLine g w a b t x| ≤ C * (1 + (r ^ 4)⁻¹) * ∫ z : ℝ × ℝ, |w z.1 * w z.2| := by
  have hprod : Integrable fun z : ℝ × ℝ ↦ |w z.1 * w z.2| :=
    (integrable_weights cw kw cw kw).abs
  have h1 : ‖alongLine g w a b t x‖ ≤
      ∫ z : ℝ × ℝ, ‖w z.1 * w z.2 * g (lineVec a b t x (z.2 - z.1))‖ :=
    norm_integral_le_integral_norm _
  simp only [Real.norm_eq_abs] at h1
  have h2 : ∫ z : ℝ × ℝ, |w z.1 * w z.2 * g (lineVec a b t x (z.2 - z.1))| ≤
      ∫ z : ℝ × ℝ, |w z.1 * w z.2| * (C * (1 + (r ^ 4)⁻¹)) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun z ↦ abs_nonneg _)
      (hprod.mul_const _) (Eventually.of_forall fun z ↦ ?_)
    change |w z.1 * w z.2 * g (lineVec a b t x (z.2 - z.1))| ≤
      |w z.1 * w z.2| * (C * (1 + (r ^ 4)⁻¹))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_g_line_le hC hr hrt a b _) (abs_nonneg _)
  have h3 : ∫ z : ℝ × ℝ, |w z.1 * w z.2| * (C * (1 + (r ^ 4)⁻¹)) =
      C * (1 + (r ^ 4)⁻¹) * ∫ z : ℝ × ℝ, |w z.1 * w z.2| :=
    (integral_mul_const _ _).trans (mul_comm _ _)
  exact (h1.trans h2).trans_eq h3

/-- The sum along a line is continuous at every point of the plane but the origin. -/
theorem continuousAt_alongLine (hg : TwoMirrorPositive g) {w : ℝ → ℝ} (cw : Continuous w)
    (kw : HasCompactSupport w) (a b : ℝ) {t x : ℝ} (h0 : 0 < t ^ 2 + x ^ 2) :
    ContinuousAt (fun p : ℝ × ℝ ↦ alongLine g w a b p.1 p.2) (t, x) := by
  obtain ⟨C, hC⟩ := hg.bound
  have hr : 0 < (t ^ 2 + x ^ 2) / 2 := half_pos h0
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, x), (t ^ 2 + x ^ 2) / 2 < p.1 ^ 2 + p.2 ^ 2 := by
    have hc : Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    have hca : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) (t, x) := hc.continuousAt
    exact Filter.Tendsto.eventually hca (lt_mem_nhds (half_lt_self h0))
  have hprod : Integrable fun z : ℝ × ℝ ↦ |w z.1 * w z.2| :=
    (integrable_weights cw kw cw kw).abs
  change ContinuousAt (fun p : ℝ × ℝ ↦
    ∫ z : ℝ × ℝ, w z.1 * w z.2 * g (lineVec a b p.1 p.2 (z.2 - z.1))) (t, x)
  refine continuousAt_of_dominated
    (bound := fun z : ℝ × ℝ ↦ |w z.1 * w z.2| * (C * (1 + (((t ^ 2 + x ^ 2) / 2) ^ 4)⁻¹)))
    ?_ ?_ (hprod.mul_const _) ?_
  · refine hnear.mono fun p hp ↦ ?_
    have hp0 : 0 < p.1 ^ 2 + p.2 ^ 2 := hr.trans hp
    exact (((cw.comp continuous_fst).mul (cw.comp continuous_snd)).mul
      ((continuous_g_line hg hp0 a b).comp
        (continuous_snd.sub continuous_fst))).aestronglyMeasurable
  · refine hnear.mono fun p hp ↦ Eventually.of_forall fun z ↦ ?_
    change ‖w z.1 * w z.2 * g (lineVec a b p.1 p.2 (z.2 - z.1))‖ ≤
      |w z.1 * w z.2| * (C * (1 + (((t ^ 2 + x ^ 2) / 2) ^ 4)⁻¹))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_g_line_le hC hr hp.le a b _) (abs_nonneg _)
  · refine Eventually.of_forall fun z ↦ ?_
    have hgc : ContinuousAt (fun p : ℝ × ℝ ↦ g (lineVec a b p.1 p.2 (z.2 - z.1))) (t, x) :=
      ContinuousAt.comp (f := fun p : ℝ × ℝ ↦ lineVec a b p.1 p.2 (z.2 - z.1))
        (hg.cont _ (lineVec_ne_zero h0 a b _))
        (continuous_lineVec_tx a b (z.2 - z.1)).continuousAt
    exact continuousAt_const.mul hgc

/-- **THE SUM ALONG A LINE IS POSITIVE IN THE MIRROR OF THE TIME.** -/
theorem alongLine_pos (hg : TwoMirrorPositive g) {w : ℝ → ℝ} (cw : Continuous w)
    (kw : HasCompactSupport w) (a b : ℝ) (n : ℕ) (t x c : Fin n → ℝ) (ht : ∀ i, 0 < t i) :
    0 ≤ ∑ i, ∑ j, c i * c j * alongLine g w a b (t i + t j) (x j - x i) := by
  have hγ : ∀ i : Fin n, Continuous fun z : ℝ × ℝ ↦
      (fun p q : Ahead0 ↦ tKer g p.1 q.1) (⟨lineVec a b (t i) (x i) z.1, ht i⟩ : Ahead0)
        ⟨lineVec a b (t i) (x i) z.2, ht i⟩ := by
    intro i
    have h0 : 0 < (t i + t i) ^ 2 + (x i - x i) ^ 2 :=
      add_pos_of_pos_of_nonneg (pow_pos (add_pos (ht i) (ht i)) 2) (sq_nonneg _)
    have hc' : Continuous fun z : ℝ × ℝ ↦
        g (lineVec a b (t i + t i) (x i - x i) (z.2 - z.1)) :=
      (continuous_g_line hg h0 a b).comp (continuous_snd.sub continuous_fst)
    refine hc'.congr fun z ↦ ?_
    exact (tKer_lineVec g a b (t i) (x i) z.1 (t i) (x i) z.2).symm
  have key := pos_along_paths (posKernel_time hg) cw kw
    (fun (i : Fin n) (y : ℝ) ↦ (⟨lineVec a b (t i) (x i) y, ht i⟩ : Ahead0)) hγ c
  refine key.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h0 : 0 < (t i + t j) ^ 2 + (x j - x i) ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos (add_pos (ht i) (ht j)) 2) (sq_nonneg _)
  have e : alongLine g w a b (t i + t j) (x j - x i) =
      ∫ y, ∫ y', w y * w y' * g (lineVec a b (t i + t j) (x j - x i) (y' - y)) :=
    weighedPairs_iterated (continuous_g_line hg h0 a b) cw kw cw kw
  rw [e]
  refine congrArg (fun r : ℝ ↦ c i * c j * r) ?_
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
  exact congrArg (fun r : ℝ ↦ w y * w y' * r)
    (tKer_lineVec g a b (t i) (x i) y (t j) (x j) y')

/-- **THE SUM ALONG A LINE, TURNED BY AN EIGHTH OF THE CIRCLE, IS POSITIVE IN THE MIRROR OF THE
TIME.** -/
theorem alongLine_eighth_pos (hg : TwoMirrorPositive g) {w : ℝ → ℝ} (cw : Continuous w)
    (kw : HasCompactSupport w) (a b : ℝ) (n : ℕ) (t x c : Fin n → ℝ) (ht : ∀ i, 0 < t i) :
    0 ≤ ∑ i, ∑ j, c i * c j *
      SecondMirror4D.eighth (alongLine g w a b) (t i + t j) (x j - x i) := by
  have hγ : ∀ i : Fin n, Continuous fun z : ℝ × ℝ ↦
      (fun p q : Ahead1 ↦ dKer g p.1 q.1)
        (⟨lineVec a b ((t i - x i) / Real.sqrt 2) (-((t i + x i) / Real.sqrt 2)) z.1,
          ahead_of_pos (ht i) (x i)⟩ : Ahead1)
        ⟨lineVec a b ((t i - x i) / Real.sqrt 2) (-((t i + x i) / Real.sqrt 2)) z.2,
          ahead_of_pos (ht i) (x i)⟩ := by
    intro i
    have h0 : 0 < ((t i + t i - (x i - x i)) / Real.sqrt 2) ^ 2 +
        ((t i + t i + (x i - x i)) / Real.sqrt 2) ^ 2 := by
      rw [eighth_sq]
      exact add_pos_of_pos_of_nonneg (pow_pos (add_pos (ht i) (ht i)) 2) (sq_nonneg _)
    have hc' : Continuous fun z : ℝ × ℝ ↦
        g (lineVec a b ((t i + t i - (x i - x i)) / Real.sqrt 2)
          ((t i + t i + (x i - x i)) / Real.sqrt 2) (z.2 - z.1)) :=
      (continuous_g_line hg h0 a b).comp (continuous_snd.sub continuous_fst)
    refine hc'.congr fun z ↦ ?_
    exact (dKer_lineVec hg a b (t i) (x i) z.1 (t i) (x i) z.2).symm
  have key := pos_along_paths (posKernel_diag hg) cw kw
    (fun (i : Fin n) (y : ℝ) ↦
      (⟨lineVec a b ((t i - x i) / Real.sqrt 2) (-((t i + x i) / Real.sqrt 2)) y,
        ahead_of_pos (ht i) (x i)⟩ : Ahead1)) hγ c
  refine key.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h0 : 0 < ((t i + t j - (x j - x i)) / Real.sqrt 2) ^ 2 +
      ((t i + t j + (x j - x i)) / Real.sqrt 2) ^ 2 := by
    rw [eighth_sq]
    exact add_pos_of_pos_of_nonneg (pow_pos (add_pos (ht i) (ht j)) 2) (sq_nonneg _)
  have e : SecondMirror4D.eighth (alongLine g w a b) (t i + t j) (x j - x i) =
      ∫ y, ∫ y', w y * w y' * g (lineVec a b ((t i + t j - (x j - x i)) / Real.sqrt 2)
        ((t i + t j + (x j - x i)) / Real.sqrt 2) (y' - y)) :=
    weighedPairs_iterated (continuous_g_line hg h0 a b) cw kw cw kw
  rw [e]
  refine congrArg (fun r : ℝ ↦ c i * c j * r) ?_
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
  exact congrArg (fun r : ℝ ↦ w y * w y' * r)
    (dKer_lineVec hg a b (t i) (x i) y (t j) (x j) y')

end AlongLine

/-! ## The rise of the sum along a line -/

section Rise

variable {g : Spacetime4 → ℝ}

theorem inv_scaled (t x : ℝ) : (t ^ 2 + (t * x) ^ 2)⁻¹ = (t ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ := by
  rw [← mul_inv]
  congr 1
  ring

theorem integrable_inv_sq_add_sq {t : ℝ} (ht : 0 < t) :
    Integrable fun s : ℝ ↦ (t ^ 2 + s ^ 2)⁻¹ := by
  have h1 : Integrable fun x : ℝ ↦ (t ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.const_mul _
  have h2 : Integrable fun x : ℝ ↦ (t ^ 2 + (t * x) ^ 2)⁻¹ :=
    h1.congr (Eventually.of_forall fun x ↦ (inv_scaled t x).symm)
  exact (integrable_comp_mul_left_iff (fun s : ℝ ↦ (t ^ 2 + s ^ 2)⁻¹) ht.ne').mp h2

theorem integral_inv_sq_add_sq {t : ℝ} (ht : 0 < t) :
    ∫ s : ℝ, (t ^ 2 + s ^ 2)⁻¹ = Real.pi / t := by
  have h1 : ∫ x : ℝ, (t ^ 2 + (t * x) ^ 2)⁻¹ = |t⁻¹| • ∫ y : ℝ, (t ^ 2 + y ^ 2)⁻¹ :=
    Measure.integral_comp_mul_left (fun s : ℝ ↦ (t ^ 2 + s ^ 2)⁻¹) t
  have h5 : ∫ x : ℝ, (t ^ 2 + (t * x) ^ 2)⁻¹ = ∫ x : ℝ, (t ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ inv_scaled t x)
  have h2 : ∫ x : ℝ, (t ^ 2 + (t * x) ^ 2)⁻¹ = (t ^ 2)⁻¹ * Real.pi := by
    rw [h5, integral_const_mul, integral_univ_inv_one_add_sq]
  rw [h2, abs_of_pos (inv_pos.mpr ht), smul_eq_mul] at h1
  have h3 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have h4 : (t ^ 2)⁻¹ = t⁻¹ * t⁻¹ := by rw [pow_two, mul_inv]
  rw [h4] at h1
  rw [div_eq_mul_inv]
  linear_combination (-t) * h1 + (t⁻¹ * Real.pi - ∫ y : ℝ, (t ^ 2 + y ^ 2)⁻¹) * h3

theorem inv_pow_four_le {t : ℝ} (ht : 0 < t) (s : ℝ) :
    ((t ^ 2 + s ^ 2) ^ 4)⁻¹ ≤ (t ^ 6)⁻¹ * (t ^ 2 + s ^ 2)⁻¹ := by
  have hq : 0 < t ^ 2 + s ^ 2 := add_pos_of_pos_of_nonneg (pow_pos ht 2) (sq_nonneg s)
  have h1 : t ^ 6 * (t ^ 2 + s ^ 2) ≤ (t ^ 2 + s ^ 2) ^ 4 := by
    have hs := sq_nonneg s
    have h2 : (t ^ 2) ^ 3 ≤ (t ^ 2 + s ^ 2) ^ 3 :=
      pow_le_pow_left₀ (pow_nonneg ht.le 2) (by linarith) 3
    have h3 : (t ^ 2) ^ 3 * (t ^ 2 + s ^ 2) ≤ (t ^ 2 + s ^ 2) ^ 3 * (t ^ 2 + s ^ 2) :=
      mul_le_mul_of_nonneg_right h2 hq.le
    have e1 : (t ^ 2) ^ 3 * (t ^ 2 + s ^ 2) = t ^ 6 * (t ^ 2 + s ^ 2) := by ring
    have e2 : (t ^ 2 + s ^ 2) ^ 3 * (t ^ 2 + s ^ 2) = (t ^ 2 + s ^ 2) ^ 4 := by ring
    rw [e1, e2] at h3
    exact h3
  rw [← mul_inv]
  exact inv_anti₀ (mul_pos (pow_pos ht 6) hq) h1

/-- A sum of pairs of a function with a pole of the eighth order at the distance `t`. -/
theorem pole_le_of_weighedPairs {C H t : ℝ} (hC0 : 0 ≤ C) (ht : 0 < t) {w G : ℝ → ℝ}
    (cw : Continuous w) (kw : HasCompactSupport w) (hH : ∀ y, |w y| ≤ H) (hG : Continuous G)
    (hGb : ∀ s : ℝ, |G s| ≤ C * (1 + ((t ^ 2 + s ^ 2) ^ 4)⁻¹)) :
    weighedPairs G w w ≤
      (∫ y, |w y|) * (C * (∫ y, |w y|) + C * H * (t ^ 6)⁻¹ * (Real.pi / t)) := by
  have hH0 : 0 ≤ H := (abs_nonneg (w 0)).trans (hH 0)
  have hwi : Integrable fun y : ℝ ↦ |w y| := (cw.integrable_of_hasCompactSupport kw).abs
  have hI := integrable_inv_sq_add_sq ht
  have hin : ∀ y : ℝ, |∫ y' : ℝ, w y' * G (y' - y)| ≤
      C * (∫ y' : ℝ, |w y'|) + C * H * (t ^ 6)⁻¹ * (Real.pi / t) := by
    intro y
    have hint1 : Integrable fun y' : ℝ ↦ C * |w y'| := hwi.const_mul C
    have hint2 : Integrable fun y' : ℝ ↦ C * H * (t ^ 6)⁻¹ * (t ^ 2 + (y' - y) ^ 2)⁻¹ :=
      (hI.comp_sub_right y).const_mul _
    have h1 : ‖∫ y' : ℝ, w y' * G (y' - y)‖ ≤ ∫ y' : ℝ, ‖w y' * G (y' - y)‖ :=
      norm_integral_le_integral_norm _
    simp only [Real.norm_eq_abs] at h1
    have h2 : ∫ y' : ℝ, |w y' * G (y' - y)| ≤
        ∫ y' : ℝ, (C * |w y'| + C * H * (t ^ 6)⁻¹ * (t ^ 2 + (y' - y) ^ 2)⁻¹) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun y' ↦ abs_nonneg _)
        (hint1.add hint2) (Eventually.of_forall fun y' ↦ ?_)
      change |w y' * G (y' - y)| ≤ C * |w y'| + C * H * (t ^ 6)⁻¹ * (t ^ 2 + (y' - y) ^ 2)⁻¹
      have hq : 0 < t ^ 2 + (y' - y) ^ 2 :=
        add_pos_of_pos_of_nonneg (pow_pos ht 2) (sq_nonneg _)
      have hAQ : |w y'| * ((t ^ 2 + (y' - y) ^ 2) ^ 4)⁻¹ ≤
          H * ((t ^ 6)⁻¹ * (t ^ 2 + (y' - y) ^ 2)⁻¹) :=
        mul_le_mul (hH y') (inv_pow_four_le ht (y' - y))
          (inv_nonneg.mpr (pow_nonneg hq.le 4)) hH0
      have h3 : |w y'| * |G (y' - y)| ≤
          |w y'| * (C * (1 + ((t ^ 2 + (y' - y) ^ 2) ^ 4)⁻¹)) :=
        mul_le_mul_of_nonneg_left (hGb (y' - y)) (abs_nonneg _)
      have h4 := mul_le_mul_of_nonneg_left hAQ hC0
      rw [abs_mul]
      linarith [h3, h4]
    have e1 : ∫ y' : ℝ, (C * |w y'| + C * H * (t ^ 6)⁻¹ * (t ^ 2 + (y' - y) ^ 2)⁻¹) =
        (∫ y' : ℝ, C * |w y'|) + ∫ y' : ℝ, C * H * (t ^ 6)⁻¹ * (t ^ 2 + (y' - y) ^ 2)⁻¹ :=
      integral_add hint1 hint2
    have e2 : ∫ y' : ℝ, C * |w y'| = C * ∫ y' : ℝ, |w y'| := integral_const_mul C _
    have e3 : ∫ y' : ℝ, C * H * (t ^ 6)⁻¹ * (t ^ 2 + (y' - y) ^ 2)⁻¹ =
        C * H * (t ^ 6)⁻¹ * ∫ y' : ℝ, (t ^ 2 + (y' - y) ^ 2)⁻¹ := integral_const_mul _ _
    have e4 : ∫ y' : ℝ, (t ^ 2 + (y' - y) ^ 2)⁻¹ = ∫ s : ℝ, (t ^ 2 + s ^ 2)⁻¹ :=
      integral_sub_right_eq_self (fun s : ℝ ↦ (t ^ 2 + s ^ 2)⁻¹) y
    rw [e1, e2, e3, e4, integral_inv_sq_add_sq ht] at h2
    exact h1.trans h2
  have e0 : weighedPairs G w w = ∫ y : ℝ, ∫ y' : ℝ, w y * w y' * G (y' - y) :=
    weighedPairs_iterated hG cw kw cw kw
  have e5 : ∀ y : ℝ, ∫ y' : ℝ, w y * w y' * G (y' - y) = w y * ∫ y' : ℝ, w y' * G (y' - y) :=
    fun y ↦ (integral_congr_ae (Eventually.of_forall fun y' ↦
      mul_assoc (w y) (w y') (G (y' - y)))).trans
        (integral_const_mul (w y) fun y' : ℝ ↦ w y' * G (y' - y))
  have h6 : ‖∫ y : ℝ, ∫ y' : ℝ, w y * w y' * G (y' - y)‖ ≤
      ∫ y : ℝ, ‖∫ y' : ℝ, w y * w y' * G (y' - y)‖ := norm_integral_le_integral_norm _
  simp only [Real.norm_eq_abs] at h6
  have h7 : ∫ y : ℝ, |∫ y' : ℝ, w y * w y' * G (y' - y)| ≤
      ∫ y : ℝ, |w y| * (C * (∫ y' : ℝ, |w y'|) + C * H * (t ^ 6)⁻¹ * (Real.pi / t)) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ abs_nonneg _)
      (hwi.mul_const _) (Eventually.of_forall fun y ↦ ?_)
    change |∫ y' : ℝ, w y * w y' * G (y' - y)| ≤
      |w y| * (C * (∫ y' : ℝ, |w y'|) + C * H * (t ^ 6)⁻¹ * (Real.pi / t))
    rw [e5 y, abs_mul]
    exact mul_le_mul_of_nonneg_left (hin y) (abs_nonneg _)
  have e8 : ∫ y : ℝ, |w y| * (C * (∫ y' : ℝ, |w y'|) + C * H * (t ^ 6)⁻¹ * (Real.pi / t)) =
      (∫ y : ℝ, |w y|) * (C * (∫ y' : ℝ, |w y'|) + C * H * (t ^ 6)⁻¹ * (Real.pi / t)) :=
    integral_mul_const _ _
  rw [e0]
  exact (le_abs_self _).trans ((h6.trans h7).trans_eq e8)

theorem abs_g_axis_le {C : ℝ}
    (hC : ∀ v : Spacetime4, v ≠ 0 → |g v| ≤ C * (1 + ((∑ μ, v μ ^ 2) ^ 4)⁻¹))
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    |g (lineVec a b t 0 s)| ≤ C * (1 + ((t ^ 2 + s ^ 2) ^ 4)⁻¹) := by
  have h0 : 0 < t ^ 2 + (0 : ℝ) ^ 2 := add_pos_of_pos_of_nonneg (pow_pos ht 2) (sq_nonneg 0)
  have h1 := hC _ (lineVec_ne_zero h0 a b s)
  rw [sum_sq_lineVec] at h1
  have e : t ^ 2 + (0 : ℝ) ^ 2 + (s * a) ^ 2 + (s * b) ^ 2 = t ^ 2 + s ^ 2 * (a ^ 2 + b ^ 2) := by
    ring
  rw [e, hab, mul_one] at h1
  exact h1

theorem rpow_neg_seven {t : ℝ} (ht : 0 < t) : t ^ (-(7 : ℝ)) = t⁻¹ ^ 7 := by
  have h : t ^ (7 : ℝ) = t ^ 7 := by exact_mod_cast Real.rpow_natCast t 7
  rw [Real.rpow_neg ht.le, h, inv_pow]

/-- **THE RISE OF THE SUM ALONG A LINE.** For a direction of the length one the sum along a line
is, on the axis of the time, at most a multiple of the seventh power of the inverse time. -/
theorem alongLine_rise (hg : TwoMirrorPositive g) {w : ℝ → ℝ} (cw : Continuous w)
    (kw : HasCompactSupport w) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ C' : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → alongLine g w a b t 0 ≤ C' * t ^ (-(7 : ℝ)) := by
  obtain ⟨C, hC⟩ := hg.bound
  have hC0 : 0 ≤ C := poleConst_nonneg hC
  obtain ⟨H, hH⟩ := cw.bounded_above_of_compact_support kw
  have hH' : ∀ y, |w y| ≤ H := fun y ↦ (Real.norm_eq_abs (w y)).symm.le.trans (hH y)
  have hL0 : 0 ≤ ∫ y, |w y| := integral_nonneg fun y ↦ abs_nonneg (w y)
  refine ⟨(∫ y, |w y|) * (C * (∫ y, |w y|) + C * H * Real.pi), fun t ht ht1 ↦ ?_⟩
  have h0 : 0 < t ^ 2 + (0 : ℝ) ^ 2 := add_pos_of_pos_of_nonneg (pow_pos ht 2) (sq_nonneg 0)
  have h2 : alongLine g w a b t 0 ≤
      (∫ y, |w y|) * (C * (∫ y, |w y|) + C * H * (t ^ 6)⁻¹ * (Real.pi / t)) :=
    pole_le_of_weighedPairs hC0 ht cw kw hH' (continuous_g_line hg h0 a b)
      (fun s ↦ abs_g_axis_le hC hab ht s)
  have hu : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
  have hu7 : 1 ≤ t⁻¹ ^ 7 := one_le_pow₀ hu
  have e : (t ^ 6)⁻¹ * (Real.pi / t) = Real.pi * t⁻¹ ^ 7 := by
    rw [← inv_pow, div_eq_mul_inv]
    ring
  have e' : C * H * (t ^ 6)⁻¹ * (Real.pi / t) = C * H * (Real.pi * t⁻¹ ^ 7) := by
    rw [← e]
    ring
  rw [e'] at h2
  rw [rpow_neg_seven ht]
  have hpos : 0 ≤ (∫ y, |w y|) * (C * (∫ y, |w y|)) * (t⁻¹ ^ 7 - 1) :=
    mul_nonneg (mul_nonneg hL0 (mul_nonneg hC0 hL0)) (sub_nonneg.mpr hu7)
  nlinarith [h2, hpos]

end Rise

/-! ## The sum along a line is round -/

section Round

variable {g : Spacetime4 → ℝ}

/-- **THE SUM ALONG A LINE IS POSITIVE IN THE MIRROR OF THE TIME**, in the sense of the module of
the levels. -/
theorem mirrorPositive_alongLine (hg : TwoMirrorPositive g) {w : ℝ → ℝ} (cw : Continuous w)
    (kw : HasCompactSupport w) (a b : ℝ) : MirrorPositive (alongLine g w a b) where
  pos := fun n t x c ht ↦ alongLine_pos hg cw kw a b n t x c ht
  even := fun t _ x ↦ alongLine_even hg w a b t x
  cont := fun t ht x ↦ continuousAt_alongLine hg cw kw a b
    (add_pos_of_pos_of_nonneg (pow_pos ht 2) (sq_nonneg x))
  bdd := fun t₀ ht₀ ↦ by
    obtain ⟨C, hC⟩ := hg.bound
    refine ⟨C * (1 + ((t₀ ^ 2) ^ 4)⁻¹) * ∫ z : ℝ × ℝ, |w z.1 * w z.2|, fun t ht ↦ ?_⟩
    have hr : t₀ ^ 2 ≤ t ^ 2 + (0 : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ ht₀.le ht 2
      have h2 := sq_nonneg (0 : ℝ)
      linarith
    exact (le_abs_self _).trans (abs_alongLine_le hC cw kw (pow_pos ht₀ 2) hr a b)

/-- **THE SUM ALONG A LINE, TURNED BY AN EIGHTH OF THE CIRCLE, IS POSITIVE IN THE MIRROR OF THE
TIME**, in the sense of the module of the levels. -/
theorem mirrorPositive_eighth_alongLine (hg : TwoMirrorPositive g) {w : ℝ → ℝ}
    (cw : Continuous w) (kw : HasCompactSupport w) (a b : ℝ) :
    MirrorPositive (SecondMirror4D.eighth (alongLine g w a b)) where
  pos := fun n t x c ht ↦ alongLine_eighth_pos hg cw kw a b n t x c ht
  even := fun t _ x ↦ by
    change alongLine g w a b ((t - -x) / Real.sqrt 2) ((t + -x) / Real.sqrt 2) =
      alongLine g w a b ((t - x) / Real.sqrt 2) ((t + x) / Real.sqrt 2)
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
    exact alongLine_swap hg w a b _ _
  cont := fun t ht x ↦ by
    have h0 : 0 < ((t - x) / Real.sqrt 2) ^ 2 + ((t + x) / Real.sqrt 2) ^ 2 := by
      rw [eighth_sq]
      exact add_pos_of_pos_of_nonneg (pow_pos ht 2) (sq_nonneg x)
    have hc := continuousAt_alongLine hg cw kw a b h0
    have hm : Continuous fun p : ℝ × ℝ ↦
        (((p.1 - p.2) / Real.sqrt 2, (p.1 + p.2) / Real.sqrt 2) : ℝ × ℝ) :=
      ((continuous_fst.sub continuous_snd).div_const _).prodMk
        ((continuous_fst.add continuous_snd).div_const _)
    exact ContinuousAt.comp (g := fun q : ℝ × ℝ ↦ alongLine g w a b q.1 q.2)
      (f := fun p : ℝ × ℝ ↦ (((p.1 - p.2) / Real.sqrt 2, (p.1 + p.2) / Real.sqrt 2) : ℝ × ℝ))
      (x := (t, x)) hc hm.continuousAt
  bdd := fun t₀ ht₀ ↦ by
    obtain ⟨C, hC⟩ := hg.bound
    refine ⟨C * (1 + ((t₀ ^ 2) ^ 4)⁻¹) * ∫ z : ℝ × ℝ, |w z.1 * w z.2|, fun t ht ↦ ?_⟩
    have hr : t₀ ^ 2 ≤ ((t - 0) / Real.sqrt 2) ^ 2 + ((t + 0) / Real.sqrt 2) ^ 2 := by
      rw [eighth_sq]
      have h1 := pow_le_pow_left₀ ht₀.le ht 2
      have h2 := sq_nonneg (0 : ℝ)
      linarith
    exact (le_abs_self _).trans (abs_alongLine_le hC cw kw (pow_pos ht₀ 2) hr a b)

/-- **THE SUM ALONG A LINE IS ROUND.** For a direction of the length one the sum along a line
depends on the distance in the plane of the time and the first length alone. -/
theorem alongLine_round (hg : TwoMirrorPositive g) {w : ℝ → ℝ} (cw : Continuous w)
    (kw : HasCompactSupport w) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) {t x t' x' : ℝ}
    (h0 : 0 < t ^ 2 + x ^ 2) (h : t ^ 2 + x ^ 2 = t' ^ 2 + x' ^ 2) :
    alongLine g w a b t x = alongLine g w a b t' x' := by
  obtain ⟨C', hC'⟩ := alongLine_rise hg cw kw hab
  exact round_of_two_positivities (mirrorPositive_alongLine hg cw kw a b)
    (mirrorPositive_eighth_alongLine hg cw kw a b) (fun t x ↦ alongLine_turn hg w a b t x)
    (fun t x ↦ alongLine_even hg w a b t x) (by norm_num : (7 : ℝ) < 8) hC' h0 h

theorem exists_unit_dir (c d : ℝ) :
    ∃ a b s : ℝ, a ^ 2 + b ^ 2 = 1 ∧ s * a = c ∧ s * b = d := by
  by_cases h : c ^ 2 + d ^ 2 = 0
  · have hc : c = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (by linarith [sq_nonneg c, sq_nonneg d])
    have hd : d = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (by linarith [sq_nonneg c, sq_nonneg d])
    exact ⟨1, 0, 0, by norm_num, by rw [hc, zero_mul], by rw [hd, zero_mul]⟩
  · have hnn : 0 ≤ c ^ 2 + d ^ 2 := add_nonneg (sq_nonneg c) (sq_nonneg d)
    have hpos : 0 < c ^ 2 + d ^ 2 := lt_of_le_of_ne hnn (Ne.symm h)
    have hs : 0 < Real.sqrt (c ^ 2 + d ^ 2) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (c ^ 2 + d ^ 2) ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt hnn
    refine ⟨c / Real.sqrt (c ^ 2 + d ^ 2), d / Real.sqrt (c ^ 2 + d ^ 2),
      Real.sqrt (c ^ 2 + d ^ 2), ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, hsq]
      exact div_self hpos.ne'
    · rw [mul_comm]
      exact div_mul_cancel₀ c hs.ne'
    · rw [mul_comm]
      exact div_mul_cancel₀ d hs.ne'

/-- **THE PLANE.** A function that is positive in two mirrors is unchanged by the turns of the
plane of the time and the first length, at every place of the two other lengths. -/
theorem plane_round (hg : TwoMirrorPositive g) {t x t' x' : ℝ}
    (h : t ^ 2 + x ^ 2 = t' ^ 2 + x' ^ 2) (c d : ℝ) :
    g ![t, x, c, d] = g ![t', x', c, d] := by
  by_cases hz : t ^ 2 + x ^ 2 = 0
  · have hz' : t' ^ 2 + x' ^ 2 = 0 := by
      rw [← h]
      exact hz
    have ht : t = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (by linarith [sq_nonneg t, sq_nonneg x])
    have hx : x = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (by linarith [sq_nonneg t, sq_nonneg x])
    have ht' : t' = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (by linarith [sq_nonneg t', sq_nonneg x'])
    have hx' : x' = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (by linarith [sq_nonneg t', sq_nonneg x'])
    rw [ht, hx, ht', hx']
  · have hnn : 0 ≤ t ^ 2 + x ^ 2 := add_nonneg (sq_nonneg t) (sq_nonneg x)
    have h0 : 0 < t ^ 2 + x ^ 2 := lt_of_le_of_ne hnn (Ne.symm hz)
    have h0' : 0 < t' ^ 2 + x' ^ 2 := by
      rw [← h]
      exact h0
    obtain ⟨a, b, s₀, hab, hc, hd⟩ := exists_unit_dir c d
    have key : g (lineVec a b t x s₀) = g (lineVec a b t' x' s₀) :=
      eq_of_weighedPairs_eq (continuous_g_line hg h0 a b) (continuous_g_line hg h0' a b)
        (fun s ↦ line_even hg a b t x s) (fun s ↦ line_even hg a b t' x' s)
        (fun w cw kw ↦ alongLine_round hg cw kw hab h0 h) s₀
    rw [← hc, ← hd]
    exact key

end Round

/-! ## The turns that leave the function as it is -/

section Turns

variable {g : Spacetime4 → ℝ}

/-- The elements of `O(4)` that leave `g` as it is. -/
def turnSubmonoid (g : Spacetime4 → ℝ) : Submonoid (Matrix.orthogonalGroup (Fin 4) ℝ) where
  carrier := {Q | ∀ v : Spacetime4, g (Q.1.mulVec v) = g v}
  mul_mem' := by
    intro P Q hP hQ v
    have e : (P * Q).1.mulVec v = P.1.mulVec (Q.1.mulVec v) :=
      (Matrix.mulVec_mulVec v P.1 Q.1).symm
    exact (congrArg g e).trans ((hP (Q.1.mulVec v)).trans (hQ v))
  one_mem' := by
    intro v
    have e : (1 : Matrix.orthogonalGroup (Fin 4) ℝ).1.mulVec v = v := Matrix.one_mulVec v
    exact congrArg g e

theorem mem_turnSubmonoid {Q : Matrix.orthogonalGroup (Fin 4) ℝ} :
    Q ∈ turnSubmonoid g ↔ ∀ v : Spacetime4, g (Q.1.mulVec v) = g v :=
  Iff.rfl

theorem mulVec_ne_zero (Q : Matrix.orthogonalGroup (Fin 4) ℝ) {v : Spacetime4} (hv : v ≠ 0) :
    Q.1.mulVec v ≠ 0 := by
  intro h
  apply hv
  have e : (Q⁻¹ * Q).1.mulVec v = (Q⁻¹).1.mulVec (Q.1.mulVec v) :=
    (Matrix.mulVec_mulVec v (Q⁻¹).1 Q.1).symm
  rw [inv_mul_cancel, h, Matrix.mulVec_zero] at e
  exact (Matrix.one_mulVec v).symm.trans e

theorem continuous_g_mulVec (hg : TwoMirrorPositive g) (v : Spacetime4) :
    Continuous fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ g (Q.1.mulVec v) := by
  by_cases hv : v = 0
  · subst hv
    exact continuous_const.congr fun Q ↦ (congrArg g (Matrix.mulVec_zero Q.1)).symm
  · refine continuous_iff_continuousAt.mpr fun Q ↦ ?_
    have hl : Continuous fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ Q.1.mulVec v :=
      Continuous.matrix_mulVec continuous_subtype_val continuous_const
    exact ContinuousAt.comp (f := fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ Q.1.mulVec v)
      (hg.cont _ (mulVec_ne_zero Q hv)) hl.continuousAt

theorem isClosed_turnSubmonoid (hg : TwoMirrorPositive g) :
    IsClosed (turnSubmonoid g : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) := by
  have hset : (turnSubmonoid g : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) =
      ⋂ v : Spacetime4, {Q : Matrix.orthogonalGroup (Fin 4) ℝ | g (Q.1.mulVec v) = g v} := by
    ext Q
    simp only [Set.mem_iInter]
    rfl
  rw [hset]
  exact isClosed_iInter fun v ↦ isClosed_eq (continuous_g_mulVec hg v) continuous_const

theorem perm_mem (hg : TwoMirrorPositive g) (σ : Equiv.Perm (Fin 4)) :
    toOrthogonal (ofPerm σ) ∈ turnSubmonoid g := by
  refine mem_turnSubmonoid.mpr fun v ↦ ?_
  have e : (toOrthogonal (ofPerm σ)).1.mulVec v = fun μ ↦ v (σ μ) := by
    rw [toOrthogonal_mulVec]
    funext μ
    exact ofPerm_smul σ v μ
  exact (congrArg g e).trans (hg.perm σ v)

theorem rot_mem (hg : TwoMirrorPositive g) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    rot01Orthogonal c s hcs ∈ turnSubmonoid g := by
  refine mem_turnSubmonoid.mpr fun v ↦ ?_
  have e : (rot01Orthogonal c s hcs).1.mulVec v =
      ![c * v 0 - s * v 1, s * v 0 + c * v 1, v 2, v 3] := rot01Matrix_mulVec c s v
  have hsq : (c * v 0 - s * v 1) ^ 2 + (s * v 0 + c * v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    have h1 : (c * v 0 - s * v 1) ^ 2 + (s * v 0 + c * v 1) ^ 2 =
        (c ^ 2 + s ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
    rw [h1, hcs, one_mul]
  exact (congrArg g e).trans
    ((plane_round hg hsq (v 2) (v 3)).trans (congrArg g (vec4_eta v).symm))

theorem turnSubmonoid_eq_top (hg : TwoMirrorPositive g) : turnSubmonoid g = ⊤ :=
  closedSubmonoid_perm_and_rot01_eq_top _ (isClosed_turnSubmonoid hg) (perm_mem hg)
    (rot_mem hg (by norm_num))

/-- **O(4) FROM TWO MIRRORS.** A function of one separation that is continuous away from the
origin, unchanged by the permutations and the changes of sign of the axes, positive in the mirror
of the time and in the mirror that exchanges the time and the first length, and at most the
eighth power of the inverse distance, is unchanged by every element of `O(4)`. -/
theorem o4_invariant_of_two_mirrors (hg : TwoMirrorPositive g)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (v : Spacetime4) : g (Q.1.mulVec v) = g v := by
  have h : Q ∈ turnSubmonoid g := by
    rw [turnSubmonoid_eq_top hg]
    exact Submonoid.mem_top Q
  exact mem_turnSubmonoid.mp h v

end Turns

end

end Aperanton.TwoPointFromTwoMirrors4D
