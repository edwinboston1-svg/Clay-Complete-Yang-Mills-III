/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PlaquettesOfAWilsonFieldFromItsActionAndItsForceAtEveryScale4D
import Aperanton.UniformWilsonBoundsForOneGreenVariationAndTheEntireSpinTrace4D

/-!
# The plaquettes of a Wilson field from the largest value of its force, and from a force in layers

Namespace `Aperanton.GreenSumsOfCovariantDifferencesFromTheLargestValueAtEverySite4D`.

## What it binds

A field `U` of SU(2) on the links of a torus of four dimensions. `evolve U 0 t X` is a field `X` of
quaternions on the sites after `t` steps of the lazy walk that carries its values along the links by
`U`, `resolver U n X` one sixteenth of the sum over the times below `n`, and `rise U i X` the
difference of `X` in the direction `i` with the same transport (roots 1917, 1925). The size of `face
U i j x` is the distance of a plaquette from the unit, `mass` the sum of the squares over the sites,
and `force U j x` the derivative of Wilson's action at a link, up to a fixed factor (root 1926).

## What it holds

1. THE HEAT SUM OF A COVARIANT DIFFERENCE FROM ITS LARGEST VALUE (`resolver_rise_sup`): for every
   field `U`, small or not, `resolver U n (rise U i X)` is at most `√n` times the largest value of
   `X`, at every site.
2. FROM TWO NORMS (`resolver_rise_two`): on a torus with sides at least `2 ^ n`, at the time `16 · 4
   ^ n` and for every `m`, it is at most `4 · 2 ^ m` times the largest value plus `5024 / 2 ^ m`
   times the square norm of `X`.
3. THE PLAQUETTES FROM THE LARGEST VALUE OF THE FORCE (`face_le_of_force_sup`): on a torus with
   sides at least `2 ^ k`, if the plaquettes of each plane have the sum of squares at most `S` and
   `10⁷ √S ≤ 1`, every plaquette is at most

       4100 √S / 4 ^ k + 17 · 2 ^ k q ,

   `q` the largest value of the force.
4. THE PLAQUETTES FROM A FORCE IN LAYERS (`face_le_of_layers`): let the size of the force at every
   link be at most the sum of finitely many functions, the `l`-th one at most `q_l` everywhere and
   with the square norm at most `m_l`. Then for any numbers `a_l` every plaquette is at most

       4100 √S / 4 ^ k + (21/5) Σ_l ( 4 · 2 ^ a_l q_l + 5024 m_l / 2 ^ a_l ) .

## From which hypotheses, and what supplies each

The smallness of the action, `10⁷ √S ≤ 1`, free of `k` and of the torus. The two numbers of a layer
come from the force of the noises of a chain of block steps
(`PlaquettesOfLeastChainsOfFramedStepsAtEveryDepth4D`).

## The names that this module holds

`sum_abs_choose_sub`; `central_sq_le`; `sum_weights`; `sum_weights_div_le`; `norm_pow_le_one_of`;
`add_one_pow_mul_sub`; `norm_add_one_pow_mul_sub_le`; `norm_lazy_pow_mul_sub_le`;
`norm_walk_pow_mul_sub_le`; `shift`; `shift_apply`; `norm_shift_le`; `shift_mul`; `shift_zero`;
`shift_commute`; `walk`; `walk_apply`; `norm_one_le`; `norm_walk_pow_sub_le`; `sum_mul_walk`;
`heat`; `heat_succ`; `walk_nonneg`; `heat_nonneg`; `sum_mul_heat`; `sum_heat`; `abs_sign_le`;
`sum_abs_heat_sub_le`; `sum_inv_sqrt_le`; `defect`; `defect_nonneg`; `defect_eq`;
`norm_sub_le_defect`; `norm_advance`; `norm_retreat`; `norm_step_le`; `ratio`; `defect_site`;
`sum_defect`; `size_fall_le`; `norm_evolve_spike_le`; `sum_size_fall_le`; `resolver_rise_sup`;
`face_le_of_force_sup`; `resolver_add`; `mass_resolver_rise_le`; `late_algebra`; `late_block_le`;
`sqrt_time`; `resolver_rise_split`; `resolver_rise_two`; `exists_layers`; `face_le_of_layers`.

## The domain of the statement

Every torus of four dimensions whose sides are at least `2 ^ k`, every field of SU(2) of small
action. Items 1 and 2 have no condition on the field.

## The proof

A covariant walk is never larger than the scalar walk of its sizes. The variance of the values that
meet at a site is the loss of the weighted square norm `Σ ‖X‖² / h`, `h` the scalar heat kernel, so
its sum over all times is at most one. By the inequality of Cauchy and Schwarz the covariant
difference of a walk that starts at one site is, in the sum over the sites, at most a part of this
variance plus the difference of the scalar kernels at two neighbouring sites. The last one is at
most `4 / √(t + 1)` at the time `t`, by the largest binomial coefficient. The sum over the times
below `n` is at most `16 √n`, and the pairing with `X` gives item 1. The times after `4 ^ m` are
read in the square norm. The equation of the curl (root 1926) turns this into items 3 and 4.

## The constants at the values the hypotheses force

AGAINST THE QUANTITY IT STANDS BESIDE: a field of the wave length `2 ^ k` with plaquettes of the
size `s` has a force of the size `s / 2 ^ k`, so `2 ^ k q` is of the size of the plaquettes and the
order of item 3 in `k` is the right one.

## The row

`PlaquettesOfAWilsonFieldFromItsActionAndItsForceAtEveryScale4D` has the plaquettes from the curl of
the force and from its square norm. Here the force is given by its largest value alone, or by a sum
of layers, each read at the scale that fits it: no logarithm of the size of the torus enters.

## The controls

The constant field: all terms are zero. The forged claim leaves the square norms of the layers out:
with one layer and `a = 0` it says that the plaquettes of a small field are at most seventeen times
its largest force and a part of its action that falls with the torus, which fails for a field of a
long wave length. It is refused.

## The field it works towards

Clause (K) of the kernel of a chain of block steps, sections 11.11 and 11.12 of
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`: the
finest plaquettes of the least chain at every depth, for the second hypothesis of the end theorem of
SU(2) (root 2935).
-/

set_option autoImplicit false

namespace Aperanton.GreenSumsOfCovariantDifferencesFromTheLargestValueAtEverySite4D

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D (sum_add_right_eq)
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
  (pairing pairing_symm pairing_sum shift_left)
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D
  (spike spike_at spike_pair)
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face)
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D (heatStep)
open Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D (force)
open Aperanton.HeatKernelDecayAndTransienceOfTheTransverseWilsonWalk4D (size)
open Aperanton.UniformWilsonBoundsForOneGreenVariationAndTheEntireSpinTrace4D (walk_formula)
open Aperanton.PlaquettesOfAWilsonFieldFromItsActionAndItsForceAtEveryScale4D
  (exists_reader face_le_of_green)

/-! ## Section 1. Binomial coefficients -/

theorem sum_abs_choose_sub (m : ℕ) :
    ∑ k ∈ range (2 * m), |((2 * m).choose (k + 1) : ℝ) - (2 * m).choose k| =
      2 * (2 * m).choose m - 2 := by
  have up : ∀ k < m, ((2 * m).choose k : ℝ) ≤ (2 * m).choose (k + 1) := by
    intro k hk
    have h1 : (2 * m).choose k * (k + 1) ≤ (2 * m).choose (k + 1) * (k + 1) := by
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos k)
  have down : ∀ k, m ≤ k → ((2 * m).choose (k + 1) : ℝ) ≤ (2 * m).choose k := by
    intro k hk
    have h1 : (2 * m).choose (k + 1) * (k + 1) ≤ (2 * m).choose k * (k + 1) := by
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos k)
  have hs : ∀ f : ℕ → ℝ, ∑ k ∈ range (2 * m), f k =
      ∑ k ∈ range m, f k + ∑ k ∈ range m, f (m + k) := fun f ↦ by
    rw [two_mul, sum_range_add]
  have h1 : ∑ k ∈ range m, |((2 * m).choose (k + 1) : ℝ) - (2 * m).choose k| =
      (2 * m).choose m - 1 := by
    rw [sum_congr rfl fun k hk ↦ abs_of_nonneg (sub_nonneg.mpr (up k (mem_range.mp hk))),
      sum_range_sub (fun k ↦ ((2 * m).choose k : ℝ)) m, Nat.choose_zero_right, Nat.cast_one]
  have h2 : ∑ k ∈ range m, |((2 * m).choose (m + k + 1) : ℝ) - (2 * m).choose (m + k)| =
      (2 * m).choose m - 1 := by
    have h3 : ∀ k ∈ range m, |((2 * m).choose (m + k + 1) : ℝ) - (2 * m).choose (m + k)| =
        ((2 * m).choose (m + k) : ℝ) - (2 * m).choose (m + (k + 1)) := by
      intro k _
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr (down (m + k) (Nat.le_add_right m k)))
    rw [sum_congr rfl h3, sum_range_sub' (fun k ↦ ((2 * m).choose (m + k) : ℝ)) m, add_zero,
      ← two_mul, Nat.choose_self, Nat.cast_one]
  rw [hs, h1, h2]
  ring

/-- The square of the central binomial weight is at most `1 / (2 m + 1)`. -/
theorem central_sq_le (m : ℕ) : ((m.centralBinom : ℝ) / 4 ^ m) ^ 2 * (2 * m + 1) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h : ((m : ℝ) + 1) * (m + 1).centralBinom = 2 * (2 * m + 1) * m.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have e : ((m + 1).centralBinom : ℝ) / 4 ^ (m + 1) =
        (m.centralBinom : ℝ) / 4 ^ m * ((2 * m + 1) / (2 * (m + 1))) := by
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity), pow_succ]
      linear_combination 2 * 4 ^ m * h
    have h3 : ((2 * (m : ℝ) + 1) / (2 * (m + 1))) ^ 2 * (2 * ((m + 1 : ℕ) : ℝ) + 1) ≤
        2 * m + 1 := by
      push_cast
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    rw [e, mul_pow, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans ih

theorem sum_weights (t : ℕ) :
    ∑ m ∈ range (t + 1), (1 / 4 : ℝ) ^ m * (3 / 4) ^ (t - m) * t.choose m = 1 := by
  rw [← add_pow]
  norm_num

theorem sum_weights_div_le (t : ℕ) :
    ∑ m ∈ range (t + 1), (1 / 4 : ℝ) ^ m * (3 / 4) ^ (t - m) * t.choose m * (1 / (m + 1)) ≤
      4 / (t + 1) := by
  have h := sum_weights (t + 1)
  rw [sum_range_succ'] at h
  have h0 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ 0 * (3 / 4) ^ (t + 1 - 0) * (t + 1).choose 0 := by positivity
  have e : ∀ m ∈ range (t + 1),
      (1 / 4 : ℝ) ^ m * (3 / 4) ^ (t - m) * t.choose m * (1 / (m + 1)) =
        4 / (t + 1) *
          ((1 / 4 : ℝ) ^ (m + 1) * (3 / 4) ^ (t + 1 - (m + 1)) * (t + 1).choose (m + 1)) := by
    intro m _
    have h1 : ((t : ℝ) + 1) * t.choose m = (t + 1).choose (m + 1) * (m + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq t m
    have h2 : (t.choose m : ℝ) * (1 / (m + 1)) = 1 / (t + 1) * (t + 1).choose (m + 1) := by
      rw [mul_one_div, one_div_mul_eq_div, div_eq_div_iff (by positivity) (by positivity)]
      linarith
    rw [Nat.add_sub_add_right, mul_assoc, h2, pow_succ]
    ring
  rw [sum_congr rfl e, ← mul_sum]
  calc _ ≤ 4 / ((t : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := mul_one _

/-! ## Section 2. The difference of a lazy walk in a normed ring -/

section Ring

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

omit [NormedAlgebra ℝ R] in
theorem norm_pow_le_one_of (h1 : ‖(1 : R)‖ ≤ 1) {a : R} (ha : ‖a‖ ≤ 1) (n : ℕ) : ‖a ^ n‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h, pow_zero]
    exact h1
  · exact (norm_pow_le' a h).trans (pow_le_one₀ (norm_nonneg a) ha)

theorem add_one_pow_mul_sub (a : R) (n : ℕ) : (a + 1) ^ n * (1 - a) =
    1 + ∑ k ∈ range n, ((n.choose (k + 1) : ℝ) - n.choose k) • a ^ (k + 1) - a ^ (n + 1) := by
  have h1 : (a + 1) ^ n = ∑ m ∈ range (n + 1), (n.choose m : ℝ) • a ^ m := by
    rw [(Commute.one_right a).add_pow n]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, mul_one, Algebra.smul_def, map_natCast]
    exact (Nat.cast_comm _ _).symm
  have h2 : (∑ m ∈ range (n + 1), (n.choose m : ℝ) • a ^ m) * (1 - a) =
      ∑ m ∈ range (n + 1), (n.choose m : ℝ) • a ^ m -
        ∑ m ∈ range (n + 1), (n.choose m : ℝ) • a ^ (m + 1) := by
    rw [mul_sub, mul_one, sum_mul]
    congr 1
    refine sum_congr rfl fun m _ ↦ ?_
    rw [smul_mul_assoc, ← pow_succ]
  rw [h1, h2, sum_range_succ' (fun m ↦ (n.choose m : ℝ) • a ^ m),
    sum_range_succ (fun m ↦ (n.choose m : ℝ) • a ^ (m + 1)), Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, one_smul, one_smul, pow_zero]
  simp only [sub_smul, sum_sub_distrib]
  abel

theorem norm_add_one_pow_mul_sub_le (h1 : ‖(1 : R)‖ ≤ 1) {a : R} (ha : ‖a‖ ≤ 1) (m : ℕ) :
    ‖(a + 1) ^ (2 * m) * (1 - a)‖ ≤ 2 * m.centralBinom := by
  have hp := norm_pow_le_one_of h1 ha
  have h2 : ‖∑ k ∈ range (2 * m), (((2 * m).choose (k + 1) : ℝ) - (2 * m).choose k) •
      a ^ (k + 1)‖ ≤ 2 * (2 * m).choose m - 2 := by
    rw [← sum_abs_choose_sub m]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hp _)
  rw [add_one_pow_mul_sub, Nat.centralBinom_eq_two_mul_choose]
  have h3 := norm_sub_le (1 + ∑ k ∈ range (2 * m), (((2 * m).choose (k + 1) : ℝ) -
    (2 * m).choose k) • a ^ (k + 1)) (a ^ (2 * m + 1))
  have h4 := norm_add_le (1 : R) (∑ k ∈ range (2 * m), (((2 * m).choose (k + 1) : ℝ) -
    (2 * m).choose k) • a ^ (k + 1))
  have h5 := hp (2 * m + 1)
  linarith

/-- The lazy walk along one invertible contraction: its `m`-th power times a difference. -/
theorem norm_lazy_pow_mul_sub_le (h1 : ‖(1 : R)‖ ≤ 1) {a a' : R} (ha : ‖a‖ ≤ 1) (ha' : ‖a'‖ ≤ 1)
    (h : a * a' = 1) (h' : a' * a = 1) (m : ℕ) :
    ‖((1 / 2 : ℝ) • (1 : R) + (1 / 4 : ℝ) • (a + a')) ^ m * (1 - a)‖ ≤
      2 * ((m.centralBinom : ℝ) / 4 ^ m) := by
  have hc0 : Commute a' a := (h'.trans h.symm : a' * a = a * a')
  have hc : Commute a' ((a + 1) ^ 2) := (hc0.add_right (Commute.one_right a')).pow_right 2
  have e1 : (1 / 2 : ℝ) • (1 : R) + (1 / 4 : ℝ) • (a + a') = (1 / 4 : ℝ) • (a' * (a + 1) ^ 2) := by
    have e2 : a' * (a + 1) ^ 2 = a + (1 + 1) + a' := by
      calc a' * (a + 1) ^ 2 = a' * a * a + (a' * a + a' * a) + a' := by
            rw [sq]
            noncomm_ring
        _ = a + (1 + 1) + a' := by rw [h', one_mul]
    rw [e2]
    module
  have h2 : ‖a' ^ m * ((a + 1) ^ (2 * m) * (1 - a))‖ ≤ 2 * m.centralBinom := by
    refine (norm_mul_le _ _).trans ?_
    calc ‖a' ^ m‖ * ‖(a + 1) ^ (2 * m) * (1 - a)‖ ≤ 1 * (2 * m.centralBinom) :=
          mul_le_mul (norm_pow_le_one_of h1 ha' m) (norm_add_one_pow_mul_sub_le h1 ha m)
            (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [e1, smul_pow, hc.mul_pow, ← pow_mul, smul_mul_assoc, norm_smul, mul_assoc,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (1 / 4 : ℝ) ^ m * ‖a' ^ m * ((a + 1) ^ (2 * m) * (1 - a))‖ ≤
        (1 / 4 : ℝ) ^ m * (2 * m.centralBinom) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by
        rw [one_div_pow]
        ring

/-- **THE DIFFERENCE OF A WALK THAT STEPS IN ONE DIRECTION A QUARTER OF THE TIME** is at most
    `4 / √(t + 1)` after `t` steps, in every normed ring. -/
theorem norm_walk_pow_mul_sub_le (h1 : ‖(1 : R)‖ ≤ 1) {a a' b : R} (ha : ‖a‖ ≤ 1)
    (ha' : ‖a'‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : a * a' = 1) (h' : a' * a = 1) (hab : Commute a b)
    (hab' : Commute a' b) (t : ℕ) :
    ‖((1 / 4 : ℝ) • ((1 / 2 : ℝ) • (1 : R) + (1 / 4 : ℝ) • (a + a')) + (3 / 4 : ℝ) • b) ^ t *
      (1 - a)‖ ≤ 4 / √((t : ℝ) + 1) := by
  have key := norm_lazy_pow_mul_sub_le h1 ha ha' h h'
  have hAb : Commute ((1 / 2 : ℝ) • (1 : R) + (1 / 4 : ℝ) • (a + a')) b :=
    ((Commute.one_left b).smul_left _).add_left ((hab.add_left hab').smul_left _)
  set A : R := (1 / 2 : ℝ) • (1 : R) + (1 / 4 : ℝ) • (a + a') with hA
  have hcs : Commute ((1 / 4 : ℝ) • A) ((3 / 4 : ℝ) • b) := (hAb.smul_left _).smul_right _
  have hs : 0 < √((t : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : √((t : ℝ) + 1) ^ 2 = t + 1 := Real.sq_sqrt (by positivity)
  set s : ℝ := √((t : ℝ) + 1) with hsdef
  have hμν : s / 2 * (2 / s) = 1 := by
    rw [div_mul_div_comm, mul_comm, div_self (by positivity)]
  have hc : ∀ m : ℕ, 2 * ((m.centralBinom : ℝ) / 4 ^ m) ≤ s / 2 * (1 / (m + 1)) + 2 / s := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    set c : ℝ := (m.centralBinom : ℝ) / 4 ^ m with hcdef
    have k1 : c ^ 2 * (2 * m + 1) ≤ 1 := central_sq_le m
    have k2 : c ^ 2 ≤ 1 / (m + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have k3 : 0 ≤ c ^ 2 * m := by positivity
      linarith
    have k4 := mul_le_mul_of_nonneg_left k2 (by positivity : 0 ≤ s / 2)
    have k5 := mul_nonneg (by positivity : 0 ≤ 2 / s) (sq_nonneg (s / 2 * c - 1))
    have k6 : 2 / s * (s / 2 * c - 1) ^ 2 =
        s / 2 * c ^ 2 * (s / 2 * (2 / s)) - 2 * c * (s / 2 * (2 / s)) + 2 / s := by ring
    rw [k6, hμν] at k5
    linarith
  have hterm : ∀ m ∈ range (t + 1),
      ‖((1 / 4 : ℝ) • A) ^ m * ((3 / 4 : ℝ) • b) ^ (t - m) * (t.choose m : R) * (1 - a)‖ ≤
        (1 / 4 : ℝ) ^ m * (3 / 4) ^ (t - m) * t.choose m * (s / 2 * (1 / (m + 1)) + 2 / s) := by
    intro m _
    have e1 : (t.choose m : R) = (t.choose m : ℝ) • (1 : R) := by
      rw [Algebra.smul_def, map_natCast, mul_one]
    have e2 : ((1 / 4 : ℝ) • A) ^ m * ((3 / 4 : ℝ) • b) ^ (t - m) * (t.choose m : R) * (1 - a) =
        ((1 / 4 : ℝ) ^ m * (3 / 4) ^ (t - m) * t.choose m) • (b ^ (t - m) * (A ^ m * (1 - a))) := by
      rw [e1, smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, mul_one, smul_mul_assoc,
        (hAb.pow_pow m (t - m)).eq, mul_assoc (b ^ (t - m))]
    rw [e2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_mul_le _ _).trans ?_
    calc ‖b ^ (t - m)‖ * ‖A ^ m * (1 - a)‖ ≤ 1 * (2 * ((m.centralBinom : ℝ) / 4 ^ m)) :=
          mul_le_mul (norm_pow_le_one_of h1 hb _) (key m) (norm_nonneg _) zero_le_one
      _ ≤ _ := by
          rw [one_mul]
          exact hc m
  rw [hcs.add_pow t, sum_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  have e3 : ∑ m ∈ range (t + 1), (1 / 4 : ℝ) ^ m * (3 / 4) ^ (t - m) * t.choose m *
      (s / 2 * (1 / (m + 1)) + 2 / s) =
        s / 2 * ∑ m ∈ range (t + 1),
          (1 / 4 : ℝ) ^ m * (3 / 4) ^ (t - m) * t.choose m * (1 / (m + 1)) +
        2 / s * ∑ m ∈ range (t + 1), (1 / 4 : ℝ) ^ m * (3 / 4) ^ (t - m) * t.choose m := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun m _ ↦ by ring
  rw [e3, sum_weights, mul_one]
  have h5 := mul_le_mul_of_nonneg_left (sum_weights_div_le t) (by positivity : 0 ≤ s / 2)
  have h6 : s / 2 * (4 / ((t : ℝ) + 1)) = 2 / s := by
    rw [← hs2, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring
  calc _ ≤ 2 / s + 2 / s := by linarith
    _ = 4 / s := by ring

end Ring

/-! ## Section 3. The scalar walk on the torus -/

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Site4D N → ℍ)

/-- The shift of a function on the torus. -/
def shift (d : Λ) : (Λ → ℝ) →L[ℝ] (Λ → ℝ) :=
  ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj (x + d)

omit [∀ (i : Fin 4), NeZero (N i)] in
theorem shift_apply (d : Λ) (f : Λ → ℝ) (x : Λ) : shift d f x = f (x + d) := rfl

theorem norm_shift_le (d : Λ) : ‖shift d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun x ↦ norm_le_pi_norm f (x + d)

omit [∀ (i : Fin 4), NeZero (N i)] in
theorem shift_mul (d e : Λ) : shift d * shift e = shift (d + e) :=
  ContinuousLinearMap.ext fun f ↦ funext fun x ↦ congrArg f (add_assoc x d e)

omit [∀ (i : Fin 4), NeZero (N i)] in
theorem shift_zero : shift (0 : Λ) = 1 :=
  ContinuousLinearMap.ext fun f ↦ funext fun x ↦ congrArg f (add_zero x)

omit [∀ (i : Fin 4), NeZero (N i)] in
theorem shift_commute (d e : Λ) : Commute (shift d) (shift e) := by
  change shift d * shift e = shift e * shift d
  rw [shift_mul, shift_mul, add_comm]

/-- One step of the scalar walk: half the value and a sixteenth of each of the eight neighbours. -/
def walk : (Λ → ℝ) →L[ℝ] (Λ → ℝ) :=
  (1 / 2 : ℝ) • 1 + (1 / 16 : ℝ) • ∑ i, (shift (unitStep i) + shift (-unitStep i))

omit [∀ (i : Fin 4), NeZero (N i)] in
theorem walk_apply (f : Λ → ℝ) (x : Λ) : walk f x = 1 / 2 * f x +
    1 / 16 * ∑ i, (f (x + unitStep i) + f (x - unitStep i)) := by
  have h : (∑ i : Fin 4, (shift (unitStep i) + shift (-unitStep i)) :
      (Λ → ℝ) →L[ℝ] (Λ → ℝ)) f x =
      ∑ i, (f (x + unitStep i) + f (x - unitStep i)) := by
    rw [_root_.sum_apply, Finset.sum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sub_eq_add_neg]
    rfl
  rw [← h]
  rfl

theorem norm_one_le : ‖(1 : (Λ → ℝ) →L[ℝ] (Λ → ℝ))‖ ≤ 1 := ContinuousLinearMap.norm_id_le

/-- **THE DIFFERENCE OF THE SCALAR WALK** after `t` steps, on the bounded functions. -/
theorem norm_walk_pow_sub_le (i : Fin 4) (t : ℕ) :
    ‖(walk (N := N)) ^ t * (1 - shift (unitStep i))‖ ≤ 4 / √((t : ℝ) + 1) := by
  set b : (Λ → ℝ) →L[ℝ] (Λ → ℝ) := (1 / 2 : ℝ) • 1 +
    (1 / 12 : ℝ) • ∑ j ∈ univ.erase i, (shift (unitStep j) + shift (-unitStep j)) with hbdef
  have e : (walk (N := N)) = (1 / 4 : ℝ) • ((1 / 2 : ℝ) • 1 +
      (1 / 4 : ℝ) • (shift (unitStep i) + shift (-unitStep i))) + (3 / 4 : ℝ) • b := by
    rw [walk, hbdef, ← Finset.add_sum_erase _ _ (mem_univ i)]
    module
  have hb : ‖b‖ ≤ 1 := by
    have h1 : ‖∑ j ∈ univ.erase i, (shift (unitStep j : Λ) + shift (-unitStep j))‖ ≤ 6 := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ ↦ (norm_add_le _ _).trans
        (add_le_add (norm_shift_le _) (norm_shift_le _))).trans (le_of_eq ?_))
      rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hbdef]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
    have h2 := norm_one_le (N := N)
    linarith
  have hcom : ∀ d : Λ, Commute (shift d) b := fun d ↦
    ((Commute.one_right _).smul_right _).add_right ((Commute.sum_right _ _ _ fun j _ ↦
      (shift_commute _ _).add_right (shift_commute _ _)).smul_right _)
  rw [e]
  exact norm_walk_pow_mul_sub_le norm_one_le (norm_shift_le _) (norm_shift_le _) hb
    (by rw [shift_mul, add_neg_cancel, shift_zero]) (by rw [shift_mul, neg_add_cancel, shift_zero])
    (hcom _) (hcom _) t

theorem sum_mul_walk (f g : Λ → ℝ) : ∑ x, f x * walk g x = ∑ x, walk f x * g x := by
  have h : ∀ i : Fin 4, ∑ x, f x * (g (x + unitStep i) + g (x - unitStep i)) =
      ∑ x, (f (x + unitStep i) + f (x - unitStep i)) * g x := by
    intro i
    simp only [mul_add, add_mul, sum_add_distrib]
    have h1 := sum_add_right_eq (fun x ↦ f x * g (x - unitStep i)) (unitStep i)
    have h2 := shift_left (fun x ↦ f x * g (x + unitStep i)) (unitStep i)
    simp only [add_sub_cancel_right, sub_add_cancel] at h1 h2
    rw [← h1, ← h2, add_comm]
  have e1 : ∀ x, f x * walk g x = 1 / 2 * (f x * g x) +
      1 / 16 * ∑ i, f x * (g (x + unitStep i) + g (x - unitStep i)) := by
    intro x
    rw [walk_apply, ← mul_sum]
    ring
  have e2 : ∀ x, walk f x * g x = 1 / 2 * (f x * g x) +
      1 / 16 * ∑ i, (f (x + unitStep i) + f (x - unitStep i)) * g x := by
    intro x
    rw [walk_apply, ← sum_mul]
    ring
  rw [sum_congr rfl fun x _ ↦ e1 x, sum_congr rfl fun x _ ↦ e2 x, sum_add_distrib,
    sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_comm,
    sum_comm (f := fun x i ↦ (f (x + unitStep i) + f (x - unitStep i)) * g x),
    sum_congr rfl fun i _ ↦ h i]

/-- The scalar walk from a site. -/
def heat (x : Λ) : ℕ → Λ → ℝ
  | 0 => fun y ↦ if y = x then 1 else 0
  | t + 1 => walk (heat x t)

omit [∀ (i : Fin 4), NeZero (N i)] in
theorem heat_succ (x : Λ) (t : ℕ) : heat x (t + 1) = walk (heat x t) := rfl

omit [∀ i, NeZero (N i)] in
theorem walk_nonneg {f : Λ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Λ) : 0 ≤ walk f x := by
  rw [walk_apply]
  have h : 0 ≤ ∑ i, (f (x + unitStep i) + f (x - unitStep i)) :=
    sum_nonneg fun i _ ↦ add_nonneg (hf _) (hf _)
  have h2 := hf x
  linarith

omit [∀ i, NeZero (N i)] in
theorem heat_nonneg (x : Λ) (t : ℕ) (y : Λ) : 0 ≤ heat x t y := by
  induction t generalizing y with
  | zero =>
    change 0 ≤ (if y = x then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  | succ t ih => exact walk_nonneg ih y

theorem sum_mul_heat (x : Λ) (t : ℕ) (f : Λ → ℝ) : ∑ y, f y * heat x t y = (walk ^ t) f x := by
  induction t generalizing f with
  | zero =>
    rw [pow_zero]
    change ∑ y, f y * (if y = x then (1 : ℝ) else 0) = f x
    simp
  | succ t ih =>
    rw [heat_succ, sum_mul_walk, ih]
    exact (congrFun (congrArg (fun T : (Λ → ℝ) →L[ℝ] (Λ → ℝ) ↦ T f) (pow_succ walk t)) x).symm

theorem sum_heat (x : Λ) (t : ℕ) : ∑ y, heat x t y = 1 := by
  induction t with
  | zero =>
    change ∑ y, (if y = x then (1 : ℝ) else 0) = 1
    simp
  | succ t ih =>
    have h := sum_mul_walk (fun _ ↦ (1 : ℝ)) (heat x t)
    have h1 : ∀ y : Λ, walk (fun _ ↦ (1 : ℝ)) y = 1 := by
      intro y
      rw [walk_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    simp only [one_mul, h1] at h
    rw [heat_succ, h, ih]

theorem abs_sign_le (a : ℝ) : |((SignType.sign a : SignType) : ℝ)| ≤ 1 := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [sign_neg h]
    simp
  · rw [h, sign_zero]
    simp
  · rw [sign_pos h]
    simp

/-- **THE DIFFERENCE OF THE HEAT KERNEL OF THE SCALAR WALK** in the sum over the sites. -/
theorem sum_abs_heat_sub_le (x : Λ) (t : ℕ) (i : Fin 4) :
    ∑ y, |heat x t (y - unitStep i) - heat x t y| ≤ 4 / √((t : ℝ) + 1) := by
  set g : Λ → ℝ := fun y ↦
    ((SignType.sign (heat x t (y - unitStep i) - heat x t y) : SignType) : ℝ) with hg
  have hg1 : ‖g‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun y ↦ abs_sign_le _
  have e1 : ∑ y, |heat x t (y - unitStep i) - heat x t y| =
      ∑ y, g y * (heat x t (y - unitStep i) - heat x t y) := by
    exact sum_congr rfl fun y _ ↦ (sign_mul_self _).symm
  have e2 : ∑ y, g y * (heat x t (y - unitStep i) - heat x t y) =
      -(∑ y, ((1 - shift (unitStep i)) g) y * heat x t y) := by
    have h1 := sum_add_right_eq (fun y ↦ g y * heat x t (y - unitStep i)) (unitStep i)
    simp only [add_sub_cancel_right] at h1
    have h2 : ∀ y, ((1 - shift (unitStep i)) g) y * heat x t y =
        g y * heat x t y - g (y + unitStep i) * heat x t y := by
      intro y
      rw [← sub_mul]
      rfl
    simp only [mul_sub, sum_sub_distrib, h2]
    rw [← h1]
    ring
  rw [e1, e2, sum_mul_heat]
  set T : (Λ → ℝ) →L[ℝ] (Λ → ℝ) := walk ^ t * (1 - shift (unitStep i)) with hT
  have e3 : (walk ^ t) ((1 - shift (unitStep i)) g) x = T g x := rfl
  rw [e3]
  calc -(T g x) ≤ ‖T g x‖ := neg_le_abs _
    _ ≤ ‖T g‖ := norm_le_pi_norm _ x
    _ ≤ ‖T‖ * ‖g‖ := T.le_opNorm g
    _ ≤ 4 / √((t : ℝ) + 1) * 1 := mul_le_mul (norm_walk_pow_sub_le i t) hg1 (norm_nonneg _)
        (by positivity)
    _ = _ := mul_one _

theorem sum_inv_sqrt_le (n : ℕ) : ∑ t ∈ range n, 4 / √((t : ℝ) + 1) ≤ 8 * √n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have h3 := Real.sq_sqrt hn
    have h5 : 4 / √((n : ℝ) + 1) ≤ 8 * √((n : ℝ) + 1) - 8 * √n := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (√((n : ℝ) + 1) - √n)]
    rw [sum_range_succ, Nat.cast_succ]
    linarith

/-! ## Section 4. The variance of the covariant walk under the scalar walk -/

/-- The square distance of a vector from a number times a second vector, over the number. -/
def defect (a : ℍ) (b : ℝ) (r : ℍ) : ℝ := b⁻¹ * ‖a - b • r‖ ^ 2

theorem defect_nonneg {a : ℍ} {b : ℝ} (hb : 0 ≤ b) (r : ℍ) : 0 ≤ defect a b r :=
  mul_nonneg (inv_nonneg.mpr hb) (sq_nonneg _)

theorem defect_eq {a : ℍ} {b : ℝ} (h : ‖a‖ ≤ b) (r : ℍ) :
    defect a b r = b⁻¹ * ‖a‖ ^ 2 - 2 * inner ℝ a r + b * ‖r‖ ^ 2 := by
  by_cases hb : b = 0
  · have ha : a = 0 := norm_le_zero_iff.mp (h.trans_eq hb)
    rw [defect, hb, ha]
    simp
  · rw [defect, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
    have h1 : b⁻¹ * b = 1 := inv_mul_cancel₀ hb
    calc b⁻¹ * (‖a‖ ^ 2 - 2 * (b * inner ℝ a r) + b ^ 2 * ‖r‖ ^ 2) =
          b⁻¹ * ‖a‖ ^ 2 - 2 * (b⁻¹ * b) * inner ℝ a r + b⁻¹ * b * b * ‖r‖ ^ 2 := by ring
      _ = _ := by rw [h1, mul_one, one_mul]

theorem norm_sub_le_defect {a : ℍ} {b : ℝ} (h : ‖a‖ ≤ b) (r : ℍ) {μ : ℝ} (hμ : 0 < μ) :
    ‖a - b • r‖ ≤ 1 / 2 * (μ * defect a b r + b / μ) := by
  have hb0 : 0 ≤ b := (norm_nonneg a).trans h
  by_cases hb : b = 0
  · have ha : a = 0 := norm_le_zero_iff.mp (h.trans_eq hb)
    rw [defect, hb, ha]
    simp
  · have hb1 : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
    set n : ℝ := ‖a - b • r‖ with hn
    have h1 : b⁻¹ * b = 1 := inv_mul_cancel₀ hb
    have h2 : μ⁻¹ * μ = 1 := inv_mul_cancel₀ hμ.ne'
    have h3 : 0 ≤ μ * b⁻¹ * (n - b * μ⁻¹) ^ 2 := by positivity
    have h4 : μ * b⁻¹ * (n - b * μ⁻¹) ^ 2 =
        μ * (b⁻¹ * n ^ 2) - 2 * n * (b⁻¹ * b) * (μ⁻¹ * μ) + b * μ⁻¹ * (b⁻¹ * b) * (μ⁻¹ * μ) := by
      ring
    rw [h4, h1, h2] at h3
    rw [defect, ← hn, div_eq_mul_inv b μ]
    linarith

omit [∀ i, NeZero (N i)] in
theorem norm_advance (U : Ω) (i : Fin 4) (X : Y) (x : Λ) :
    ‖advance U i X x‖ = ‖X (x + unitStep i)‖ := by
  rw [advance_at, rotate_unit (length_u _ _ _)]

omit [∀ i, NeZero (N i)] in
theorem norm_retreat (U : Ω) (i : Fin 4) (X : Y) (x : Λ) :
    ‖retreat U i X x‖ = ‖X (x - unitStep i)‖ := by
  rw [retreat_at, rotate_unit
    (show ‖(u U i (x - unitStep i))⁻¹‖ = 1 by rw [norm_inv, length_u, inv_one])]

omit [∀ (i : Fin 4), NeZero (N i)] in
theorem norm_step_le (U : Ω) {X : Y} {h : Λ → ℝ} (hX : ∀ x, ‖X x‖ ≤ h x) (x : Λ) :
    ‖heatStep U 0 X x‖ ≤ walk h x := by
  rw [walk_formula, walk_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
  refine add_le_add (mul_le_mul_of_nonneg_left (hX x) (by norm_num))
    (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ ↦
      (norm_add_le _ _).trans ?_)) (by norm_num))
  rw [norm_advance, norm_retreat]
  exact add_le_add (hX _) (hX _)

/-- The squares of a field over a function that bounds it. -/
def ratio (X : Y) (h : Λ → ℝ) : ℝ := ∑ x, (h x)⁻¹ * ‖X x‖ ^ 2

omit [∀ (i : Fin 4), NeZero (N i)] in
/-- **ONE STEP OF THE VARIANCE AT A SITE**: the squares over the weights lose at each site the
    weighted squares of the distances of the eight neighbours and of the value itself from the new
    value. -/
theorem defect_site (U : Ω) {X : Y} {h : Λ → ℝ} (hX : ∀ x, ‖X x‖ ≤ h x) (x : Λ) :
    1 / 2 * defect (X x) (h x) ((walk h x)⁻¹ • heatStep U 0 X x) +
      1 / 16 * ∑ i, (defect (advance U i X x) (h (x + unitStep i))
          ((walk h x)⁻¹ • heatStep U 0 X x) +
        defect (retreat U i X x) (h (x - unitStep i)) ((walk h x)⁻¹ • heatStep U 0 X x)) =
      1 / 2 * ((h x)⁻¹ * ‖X x‖ ^ 2) +
        1 / 16 * ∑ i, ((h (x + unitStep i))⁻¹ * ‖X (x + unitStep i)‖ ^ 2 +
          (h (x - unitStep i))⁻¹ * ‖X (x - unitStep i)‖ ^ 2) -
      (walk h x)⁻¹ * ‖heatStep U 0 X x‖ ^ 2 := by
  set r : ℍ := (walk h x)⁻¹ • heatStep U 0 X x with hr
  have e1 : ∀ i, defect (advance U i X x) (h (x + unitStep i)) r +
      defect (retreat U i X x) (h (x - unitStep i)) r =
        ((h (x + unitStep i))⁻¹ * ‖X (x + unitStep i)‖ ^ 2 +
          (h (x - unitStep i))⁻¹ * ‖X (x - unitStep i)‖ ^ 2) -
        2 * inner ℝ (advance U i X x + retreat U i X x) r +
        (h (x + unitStep i) + h (x - unitStep i)) * ‖r‖ ^ 2 := by
    intro i
    rw [defect_eq (by rw [norm_advance]; exact hX _), defect_eq (by rw [norm_retreat]; exact hX _),
      norm_advance, norm_retreat, inner_add_left]
    ring
  have e2 : inner ℝ (heatStep U 0 X x) r = 1 / 2 * inner ℝ (X x) r +
      1 / 16 * ∑ i, inner ℝ (advance U i X x + retreat U i X x) r := by
    rw [walk_formula, inner_add_left, real_inner_smul_left, real_inner_smul_left, sum_inner]
  have e3 : walk h x * ‖r‖ ^ 2 - 2 * inner ℝ (heatStep U 0 X x) r =
      -((walk h x)⁻¹ * ‖heatStep U 0 X x‖ ^ 2) := by
    rw [hr, norm_smul, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_pow,
      Real.norm_eq_abs, sq_abs]
    by_cases h0 : walk h x = 0
    · rw [h0]
      simp
    · have h1 : (walk h x)⁻¹ * walk h x = 1 := inv_mul_cancel₀ h0
      calc walk h x * ((walk h x)⁻¹ ^ 2 * ‖heatStep U 0 X x‖ ^ 2) -
            2 * ((walk h x)⁻¹ * ‖heatStep U 0 X x‖ ^ 2) =
            (walk h x)⁻¹ * walk h x * ((walk h x)⁻¹ * ‖heatStep U 0 X x‖ ^ 2) -
              2 * ((walk h x)⁻¹ * ‖heatStep U 0 X x‖ ^ 2) := by ring
        _ = _ := by
            rw [h1]
            ring
  rw [sum_congr rfl fun i _ ↦ e1 i, defect_eq (hX x), sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← sum_mul]
  have e4 : walk h x * ‖r‖ ^ 2 = (1 / 2 * h x +
      1 / 16 * ∑ i, (h (x + unitStep i) + h (x - unitStep i))) * ‖r‖ ^ 2 := by
    rw [walk_apply]
  rw [e2, e4] at e3
  linear_combination e3

/-- **ONE STEP OF THE VARIANCE.** -/
theorem sum_defect (U : Ω) {X : Y} {h : Λ → ℝ} (hX : ∀ x, ‖X x‖ ≤ h x) (i : Fin 4) :
    ∑ x, (1 / 2 * defect (X x) (h x) ((walk h x)⁻¹ • heatStep U 0 X x) +
      1 / 16 * defect (retreat U i X x) (h (x - unitStep i))
        ((walk h x)⁻¹ • heatStep U 0 X x)) ≤
      ratio X h - ratio (heatStep U 0 X) (walk h) := by
  have h0 : ∀ x, 0 ≤ h x := fun x ↦ (norm_nonneg _).trans (hX x)
  have h1 : ∀ x, 1 / 2 * defect (X x) (h x) ((walk h x)⁻¹ • heatStep U 0 X x) +
      1 / 16 * defect (retreat U i X x) (h (x - unitStep i))
        ((walk h x)⁻¹ • heatStep U 0 X x) ≤
      1 / 2 * ((h x)⁻¹ * ‖X x‖ ^ 2) +
        1 / 16 * ∑ i, ((h (x + unitStep i))⁻¹ * ‖X (x + unitStep i)‖ ^ 2 +
          (h (x - unitStep i))⁻¹ * ‖X (x - unitStep i)‖ ^ 2) -
      (walk h x)⁻¹ * ‖heatStep U 0 X x‖ ^ 2 := by
    intro x
    rw [← defect_site U hX x]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine le_trans ?_ (single_le_sum (f := fun i ↦
      defect (advance U i X x) (h (x + unitStep i)) ((walk h x)⁻¹ • heatStep U 0 X x) +
        defect (retreat U i X x) (h (x - unitStep i)) ((walk h x)⁻¹ • heatStep U 0 X x))
      (fun j _ ↦ add_nonneg (defect_nonneg (h0 _) _) (defect_nonneg (h0 _) _)) (mem_univ i))
    exact le_add_of_nonneg_left (defect_nonneg (h0 _) _)
  refine (sum_le_sum fun x _ ↦ h1 x).trans (le_of_eq ?_)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
  have h2 : ∀ i : Fin 4, ∑ x, ((h (x + unitStep i))⁻¹ * ‖X (x + unitStep i)‖ ^ 2 +
      (h (x - unitStep i))⁻¹ * ‖X (x - unitStep i)‖ ^ 2) = ratio X h + ratio X h := by
    intro i
    rw [sum_add_distrib, sum_add_right_eq (fun x ↦ (h x)⁻¹ * ‖X x‖ ^ 2) (unitStep i),
      shift_left (fun x ↦ (h x)⁻¹ * ‖X x‖ ^ 2) (unitStep i)]
    rfl
  rw [sum_congr rfl fun i _ ↦ h2 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : ∑ x, (h x)⁻¹ * ‖X x‖ ^ 2 = ratio X h := rfl
  have h4 : ∑ x, (walk h x)⁻¹ * ‖heatStep U 0 X x‖ ^ 2 = ratio (heatStep U 0 X) (walk h) := rfl
  rw [h3, h4]
  push_cast
  ring

/-- The covariant difference of a field below a function, in the sum over the sites. -/
theorem size_fall_le (U : Ω) {X : Y} {h : Λ → ℝ} (hX : ∀ x, ‖X x‖ ≤ h x) (i : Fin 4) {μ : ℝ}
    (hμ : 0 < μ) : size (fall U i X) ≤
      8 * μ * (ratio X h - ratio (heatStep U 0 X) (walk h)) + (∑ x, h x) / μ +
        ∑ x, |h (x - unitStep i) - h x| := by
  have h0 : ∀ x, 0 ≤ h x := fun x ↦ (norm_nonneg _).trans (hX x)
  have key : ∀ x, ‖fall U i X x‖ ≤
      8 * μ * (1 / 2 * defect (X x) (h x) ((walk h x)⁻¹ • heatStep U 0 X x) +
        1 / 16 * defect (retreat U i X x) (h (x - unitStep i))
          ((walk h x)⁻¹ • heatStep U 0 X x)) +
      (1 / (2 * μ) * h (x - unitStep i) + 1 / (2 * μ) * h x) + |h (x - unitStep i) - h x| := by
    intro x
    set r : ℍ := (walk h x)⁻¹ • heatStep U 0 X x with hr
    have hr1 : ‖r‖ ≤ 1 := by
      have k1 := norm_step_le U hX x
      have k2 : 0 ≤ walk h x := (norm_nonneg _).trans k1
      rw [hr, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg k2]
      by_cases k3 : walk h x = 0
      · rw [k3, inv_zero, zero_mul]
        exact zero_le_one
      · rw [inv_mul_le_iff₀ (lt_of_le_of_ne k2 (Ne.symm k3)), mul_one]
        exact k1
    have e : fall U i X x = (retreat U i X x - h (x - unitStep i) • r) - (X x - h x • r) +
        (h (x - unitStep i) - h x) • r := by
      rw [fall_apply, Pi.sub_apply, sub_smul]
      abel
    have t1 := norm_sub_le_defect (a := retreat U i X x) (b := h (x - unitStep i))
      (by rw [norm_retreat]; exact hX _) r hμ
    have t2 := norm_sub_le_defect (hX x) r hμ
    have t3 : ‖(h (x - unitStep i) - h x) • r‖ ≤ |h (x - unitStep i) - h x| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hr1
    have t4 := norm_add_le ((retreat U i X x - h (x - unitStep i) • r) - (X x - h x • r))
      ((h (x - unitStep i) - h x) • r)
    have t5 := norm_sub_le (retreat U i X x - h (x - unitStep i) • r) (X x - h x • r)
    have t6 : 0 ≤ μ * defect (X x) (h x) r := mul_nonneg hμ.le (defect_nonneg (h0 _) _)
    have t7 : ∀ b : ℝ, b / μ = 2 * (1 / (2 * μ) * b) := by
      intro b
      rw [one_div_mul_eq_div, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]
    rw [e]
    rw [t7] at t1 t2
    linarith
  rw [size]
  refine (sum_le_sum fun x _ ↦ key x).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    shift_left h (unitStep i)]
  have h1 := mul_le_mul_of_nonneg_left (sum_defect U hX i) (by positivity : 0 ≤ 8 * μ)
  have h2 : 1 / (2 * μ) * ∑ x, h x + 1 / (2 * μ) * ∑ x, h x = (∑ x, h x) / μ := by
    rw [← two_mul, ← mul_assoc, mul_one_div, div_mul_eq_mul_div, mul_div_mul_left _ _ two_ne_zero]
  linarith

/-! ## Section 5. The Green sum of a covariant difference -/

omit [∀ (i : Fin 4), NeZero (N i)] in
theorem norm_evolve_spike_le (U : Ω) (x : Λ) {v : ℍ} (hv : ‖v‖ ≤ 1) (t : ℕ) (y : Λ) :
    ‖evolve U 0 t (spike x v) y‖ ≤ heat x t y := by
  induction t generalizing y with
  | zero =>
    rw [evolve_zero]
    change ‖(if y = x then v else 0)‖ ≤ (if y = x then (1 : ℝ) else 0)
    split_ifs
    · exact hv
    · exact norm_zero.le
  | succ t ih =>
    rw [evolve_succ]
    exact norm_step_le U ih y

/-- **THE COVARIANT DIFFERENCES OF THE COVARIANT HEAT KERNEL OF ANY FIELD**, summed over the sites
    and over the first `n` times, are at most `16 √n`. -/
theorem sum_size_fall_le (U : Ω) (i : Fin 4) (x : Λ) {v : ℍ} (hv : ‖v‖ ≤ 1) (n : ℕ) :
    ∑ t ∈ range n, size (fall U i (evolve U 0 t (spike x v))) ≤ 16 * √n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn]
    simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
  have hqq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  set F : ℕ → ℝ := fun t ↦ ratio (evolve U 0 t (spike x v)) (heat x t) with hF
  have h1 : ∀ t ∈ range n, size (fall U i (evolve U 0 t (spike x v))) ≤
      8 * (√n / 2) * (F t - F (t + 1)) + 1 / (√n / 2) + 4 / √((t : ℝ) + 1) := by
    intro t _
    have k := size_fall_le U (norm_evolve_spike_le U x hv t) i (half_pos hq)
    rw [sum_heat, ← evolve_succ, ← heat_succ] at k
    exact k.trans (add_le_add le_rfl (sum_abs_heat_sub_le x t i))
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_range_sub', sum_const, card_range,
    nsmul_eq_mul]
  have h2 := sum_inv_sqrt_le n
  have h3 : F 0 ≤ 1 := by
    change ∑ y, (if y = x then (1 : ℝ) else 0)⁻¹ * ‖evolve U 0 0 (spike x v) y‖ ^ 2 ≤ 1
    rw [sum_eq_single x (fun y _ hy ↦ by simp [hy]) (fun h ↦ absurd (mem_univ x) h), evolve_zero,
      spike_at]
    simp only [↓reduceIte, inv_one, one_mul]
    exact pow_le_one₀ (norm_nonneg v) hv
  have h4 : 0 ≤ F n := sum_nonneg fun y _ ↦
    mul_nonneg (inv_nonneg.mpr (heat_nonneg x n y)) (sq_nonneg _)
  have h5 : 8 * (√(n : ℝ) / 2) * (F 0 - F n) ≤ 8 * (√(n : ℝ) / 2) * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 : (n : ℝ) * (1 / (√(n : ℝ) / 2)) = 2 * √(n : ℝ) := by
    rw [mul_one_div, div_eq_iff (by positivity)]
    linarith
  rw [h6]
  linarith

/-- **THE GREEN SUM OF A COVARIANT DIFFERENCE AT EVERY SITE.** For every SU(2) field, every bounded
    field `X` and every number `n` of steps, the sum over the first `n` covariant heat times of the
    covariant difference of `X` is at most `√n` times the largest value of `X`. No smallness of the
    plaquettes enters. -/
theorem resolver_rise_sup (U : Ω) (i : Fin 4) {X : Y} {c : ℝ} (hc : ∀ x, ‖X x‖ ≤ c) (n : ℕ)
    (x : Λ) : ‖resolver U n (rise U i X) x‖ ≤ √n * c := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc x)
  obtain ⟨v, hv, he⟩ := exists_reader (resolver U n (rise U i X)) x
  have e1 : resolver U n (rise U i X) x =
      (1 / 16 : ℝ) • ∑ t ∈ range n, evolve U 0 t (rise U i X) x := by
    rw [resolver, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply]
  have e2 : ∀ t, inner ℝ v (evolve U 0 t (rise U i X) x) ≤
      size (fall U i (evolve U 0 t (spike x v))) * c := by
    intro t
    rw [← spike_pair, evolve_symm, pairing_symm, rise_dual, pairing]
    rw [size, sum_mul]
    refine sum_le_sum fun y _ ↦ ?_
    rw [mul_comm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hc y) (norm_nonneg _))
  rw [he, e1, real_inner_smul_right, inner_sum]
  have h1 := (sum_le_sum fun t (_ : t ∈ range n) ↦ e2 t).trans_eq (sum_mul _ _ _).symm
  have h2 := mul_le_mul_of_nonneg_right (sum_size_fall_le U i x hv n) hc0
  linarith

/-- **EVERY PLAQUETTE FROM THE ACTION AND THE LARGEST FORCE.** Let every side of the torus be at
    least `2 ^ k`, let the open plaquettes of each plane have a square norm at most `S`, with
    `10⁷ √S ≤ 1`, and let the force be at most `q` at every link. Then every plaquette is at most
    `4100 √S / 4 ^ k + 17 · 2 ^ k q`. -/
theorem face_le_of_force_sup (U : Ω) {k : ℕ} (hk : ∀ i, 2 ^ k ≤ N i) {S : ℝ}
    (hS : ∀ a b, mass (face U a b) ≤ S) (hs : 10000000 * √S ≤ 1) {q : ℝ}
    (hq : ∀ j x, ‖force U j x‖ ≤ q) (i j : Fin 4) (x : Λ) :
    ‖face U i j x‖ ≤ 4100 / 4 ^ k * √S + 17 * 2 ^ k * q := by
  have hq0 : 0 ≤ q := (norm_nonneg _).trans (hq 0 x)
  have h := face_le_of_green U hk hS hs (B := 8 * 2 ^ k * q) (fun n hn i j x ↦ ?_) i j x
  · have h1 : 0 ≤ 2 ^ k * q := by positivity
    linarith
  · have e : √((16 * 4 ^ n : ℕ) : ℝ) = 4 * 2 ^ n := by
      have e1 : ((16 * 4 ^ n : ℕ) : ℝ) = (4 * 2 ^ n) ^ 2 := by
        push_cast
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      rw [e1, Real.sqrt_sq (by positivity)]
    rw [map_sub, Pi.sub_apply]
    have h1 := resolver_rise_sup U i (hq j) (16 * 4 ^ n) x
    have h2 := resolver_rise_sup U j (hq i) (16 * 4 ^ n) x
    rw [e] at h1 h2
    have h3 := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn) hq0
    have h4 := norm_sub_le (resolver U (16 * 4 ^ n) (rise U i (force U j)) x)
      (resolver U (16 * 4 ^ n) (rise U j (force U i)) x)
    linarith

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face)
open Aperanton.AnUnnormalizedSumOverCovariantHeatTimesForTheWilsonSlope4D
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D (force)
open Aperanton.PointBoundsForTheAdjointWilsonGreenSumWithOneDerivative4D (gradient)
open Aperanton.DecayOfTheMagneticGreenEnergyByReflectionAlongWilsonLines4D (mass_green)
open Aperanton.PlaquettesOfAWilsonFieldFromItsActionAndItsForceAtEveryScale4D
  (evolve_long face_le_of_green)

local notation "G" => SU2Group
variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "Λ" => Site4D N
local notation "Ω" => (Link4D N → G)
local notation "Y" => (Site4D N → ℍ)

/-! ## Section 6. Late heat times, read in the square norm -/

omit [∀ (i : Fin 4), NeZero (N i)] in
theorem resolver_add (U : Ω) (a b : ℕ) (X : Y) :
    resolver U (a + b) X = resolver U a X + evolve U 0 a (resolver U b X) := by
  have h : ∀ n, resolver U n X = (1 / 16 : ℝ) • ∑ r ∈ range n, evolve U 0 r X := fun n ↦ by
    rw [resolver, LinearMap.smul_apply, LinearMap.sum_apply]
  rw [h, h, h, sum_range_add, smul_add, map_smul, map_sum]
  simp only [evolve_add]

/-- The square norm of a Green sum of a covariant difference grows like the root of the time. -/
theorem mass_resolver_rise_le (U : Ω) (i : Fin 4) (X : Y) (n : ℕ) :
    mass (resolver U n (rise U i X)) ≤ (n / 16 : ℝ) * mass X :=
  (mass_green U _ n).trans (mul_le_mul_of_nonneg_left (gradient U X i n) (by positivity))

theorem late_algebra {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) :
    1449 / (a * a) * (1733 / 1000 * (a * m)) ≤ 2512 / a * m := by
  have e : 2512 / a * m * (a * a) = 2512 * (a * m) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff ha.ne']
    ring
  have h : 0 ≤ a * m := mul_nonneg ha.le hm
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos ha ha), e]
  linarith

/-- **ONE BLOCK OF LATE TIMES.** The heat times from `16 · 4 ^ q` to `64 · 4 ^ q` add to the Green
    sum of a covariant difference at most a number over `2 ^ q` times the square norm. -/
theorem late_block_le (U : Ω) {q : ℕ} (hq : ∀ i, 2 ^ q ≤ N i) (i : Fin 4) (X : Y) (x : Λ) :
    ‖evolve U 0 (16 * 4 ^ q) (resolver U (48 * 4 ^ q) (rise U i X)) x‖ ≤
      2512 / 2 ^ q * √(mass X) := by
  have h1 := evolve_long U hq le_rfl (resolver U (48 * 4 ^ q) (rise U i X)) x
  have e4 : (4 : ℝ) ^ q = 2 ^ q * 2 ^ q := by
    rw [← mul_pow]
    norm_num
  have h2 : √(mass (resolver U (48 * 4 ^ q) (rise U i X))) ≤
      1733 / 1000 * (2 ^ q * √(mass X)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (mass_resolver_rise_le U i X _).trans ?_⟩
    have e1 : (1733 / 1000 * ((2 : ℝ) ^ q * √(mass X))) ^ 2 =
        3003289 / 1000000 * (4 ^ q * mass X) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mass_nn X), sq ((2 : ℝ) ^ q), ← e4]
      norm_num
    have e2 : ((48 * 4 ^ q : ℕ) : ℝ) / 16 * mass X = 3 * (4 ^ q * mass X) := by
      push_cast
      ring
    have h3 : 0 ≤ (4 : ℝ) ^ q * mass X := mul_nonneg (by positivity) (mass_nn X)
    rw [e1, e2]
    linarith
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
  rw [e4]
  exact late_algebra (by positivity) (Real.sqrt_nonneg _)

theorem sqrt_time (n : ℕ) : √((16 * 4 ^ n : ℕ) : ℝ) = 4 * 2 ^ n := by
  have e1 : ((16 * 4 ^ n : ℕ) : ℝ) = (4 * 2 ^ n) ^ 2 := by
    push_cast
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  rw [e1, Real.sqrt_sq (by positivity)]

/-- Early times by the largest value, late times by the square norm. -/
theorem resolver_rise_split (U : Ω) (m : ℕ) (i : Fin 4) {X : Y} {c : ℝ} (hc : ∀ x, ‖X x‖ ≤ c)
    (x : Λ) : ∀ b : ℕ, (∀ i, 2 ^ (m + b) ≤ N i) →
      ‖resolver U (16 * 4 ^ (m + b)) (rise U i X) x‖ ≤
        4 * 2 ^ m * c + 5024 * (1 / 2 ^ m - 1 / 2 ^ (m + b)) * √(mass X)
  | 0, _ => by
    have h := resolver_rise_sup U i hc (16 * 4 ^ m) x
    rw [sqrt_time] at h
    rw [add_zero, sub_self, mul_zero, zero_mul, add_zero]
    exact h
  | b + 1, hb => by
    have hb' : ∀ i, 2 ^ (m + b) ≤ N i := fun i ↦
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (hb i)
    have h1 := resolver_rise_split U m i hc x b hb'
    have h2 := late_block_le U hb' i X x
    have e0 : 16 * 4 ^ (m + (b + 1)) = 16 * 4 ^ (m + b) + 48 * 4 ^ (m + b) := by
      rw [← add_assoc, pow_succ]
      ring
    have e1 : (1 : ℝ) / 2 ^ (m + (b + 1)) = 1 / 2 * (1 / 2 ^ (m + b)) := by
      rw [← add_assoc, pow_succ, one_div_mul_one_div, mul_comm (2 : ℝ)]
    have e2 : 2512 / (2 : ℝ) ^ (m + b) * √(mass X) =
        2512 * (1 / 2 ^ (m + b)) * √(mass X) := by ring
    rw [e0, resolver_add, Pi.add_apply, e1]
    rw [e2] at h2
    have h3 := norm_add_le (resolver U (16 * 4 ^ (m + b)) (rise U i X) x)
      (evolve U 0 (16 * 4 ^ (m + b)) (resolver U (48 * 4 ^ (m + b)) (rise U i X)) x)
    linarith

/-- **THE GREEN SUM OF A COVARIANT DIFFERENCE AT ANY SCALE.** For every number `m`, a field of
    square norm `√(mass X)` with values at most `c` gives at most `4 · 2 ^ m c` and `5024 / 2 ^ m`
    times its square norm. -/
theorem resolver_rise_two (U : Ω) {k n : ℕ} (hk : ∀ i, 2 ^ k ≤ N i) (hn : n ≤ k) (m : ℕ)
    (i : Fin 4) {X : Y} {c : ℝ} (hc : ∀ x, ‖X x‖ ≤ c) (x : Λ) :
    ‖resolver U (16 * 4 ^ n) (rise U i X) x‖ ≤ 4 * 2 ^ m * c + 5024 / 2 ^ m * √(mass X) := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc x)
  rcases le_total n m with h | h
  · have h1 := resolver_rise_sup U i hc (16 * 4 ^ n) x
    rw [sqrt_time] at h1
    have h2 : (2 : ℝ) ^ n ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) h
    have h3 : 0 ≤ 5024 / 2 ^ m * √(mass X) := by positivity
    have h4 := mul_le_mul_of_nonneg_right h2 hc0
    linarith
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
    have hb : ∀ i, 2 ^ (m + b) ≤ N i := fun i ↦
      (Nat.pow_le_pow_right (by norm_num) hn).trans (hk i)
    have h1 := resolver_rise_split U m i hc x b hb
    have h2 : 0 ≤ 1 / (2 : ℝ) ^ (m + b) * √(mass X) := by positivity
    have e : 5024 * (1 / (2 : ℝ) ^ m - 1 / 2 ^ (m + b)) * √(mass X) =
        5024 / 2 ^ m * √(mass X) - 5024 * (1 / 2 ^ (m + b) * √(mass X)) := by ring
    linarith

/-! ## Section 7. The plaquettes from a force in layers -/

omit [∀ (i : Fin 4), NeZero (N i)] in
/-- A field below a sum of functions is a sum of fields below them. -/
theorem exists_layers {ι : Type*} (s : Finset ι) {X : Y} {h : ι → Λ → ℝ}
    (h0 : ∀ l ∈ s, ∀ x, 0 ≤ h l x) (hX : ∀ x, ‖X x‖ ≤ ∑ l ∈ s, h l x) :
    ∃ Z : ι → Y, X = ∑ l ∈ s, Z l ∧ ∀ l ∈ s, ∀ x, ‖Z l x‖ ≤ h l x := by
  refine ⟨fun l x ↦ (h l x / ∑ l ∈ s, h l x) • X x, ?_, fun l hl x ↦ ?_⟩
  · funext x
    rw [Finset.sum_apply, ← sum_smul, ← sum_div]
    by_cases hz : ∑ l ∈ s, h l x = 0
    · have h1 := hX x
      rw [hz] at h1
      rw [norm_le_zero_iff.mp h1, smul_zero]
    · rw [div_self hz, one_smul]
  · have hs : 0 ≤ ∑ l ∈ s, h l x := sum_nonneg fun l hl ↦ h0 l hl x
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (h0 l hl x) hs)]
    by_cases hz : ∑ l ∈ s, h l x = 0
    · rw [hz, div_zero, zero_mul]
      exact h0 l hl x
    · rw [div_mul_eq_mul_div, div_le_iff₀ (lt_of_le_of_ne hs (Ne.symm hz))]
      exact mul_le_mul_of_nonneg_left (hX x) (h0 l hl x)

/-- **EVERY PLAQUETTE FROM THE ACTION AND A FORCE IN LAYERS.** Let the force at every link be at
    most a sum of functions, the layer `l` with values at most `q l` and a square norm at most
    `m l`. Then for any choice of a scale `2 ^ a l` for each layer every plaquette is at most
    `4100 √S / 4 ^ k` and a number times the sum of `2 ^ a l · q l + m l / 2 ^ a l`. -/
theorem face_le_of_layers (U : Ω) {k : ℕ} (hk : ∀ i, 2 ^ k ≤ N i) {S : ℝ}
    (hS : ∀ a b, mass (face U a b) ≤ S) (hs : 10000000 * √S ≤ 1) {ι : Type*} (s : Finset ι)
    {h : ι → Fin 4 → Λ → ℝ} (h0 : ∀ l ∈ s, ∀ j x, 0 ≤ h l j x)
    (hf : ∀ j x, ‖force U j x‖ ≤ ∑ l ∈ s, h l j x) (a : ι → ℕ) {q m : ι → ℝ}
    (hq : ∀ l ∈ s, ∀ j x, h l j x ≤ q l) (hm0 : ∀ l ∈ s, 0 ≤ m l)
    (hm : ∀ l ∈ s, ∀ j, ∑ x, h l j x ^ 2 ≤ m l ^ 2) (i j : Fin 4) (x : Λ) :
    ‖face U i j x‖ ≤ 4100 / 4 ^ k * √S +
      21 / 5 * ∑ l ∈ s, (4 * 2 ^ a l * q l + 5024 / 2 ^ a l * m l) := by
  have key : ∀ n ≤ k, ∀ i j x, ‖resolver U (16 * 4 ^ n) (rise U i (force U j)) x‖ ≤
      ∑ l ∈ s, (4 * 2 ^ a l * q l + 5024 / 2 ^ a l * m l) := by
    intro n hn i j x
    obtain ⟨Z, hZ, hZ'⟩ := exists_layers s (fun l hl ↦ h0 l hl j) (hf j)
    rw [hZ, map_sum, map_sum, Finset.sum_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l hl ↦ ?_)
    refine (resolver_rise_two U hk hn (a l) i
      (fun y ↦ (hZ' l hl y).trans (hq l hl j y)) x).trans ?_
    have hmass : √(mass (Z l)) ≤ m l := Real.sqrt_le_iff.mpr ⟨hm0 l hl,
      (sum_le_sum fun y _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hZ' l hl y) 2).trans (hm l hl j)⟩
    have h1 := mul_le_mul_of_nonneg_left hmass (by positivity : (0 : ℝ) ≤ 5024 / 2 ^ a l)
    linarith
  have h1 := face_le_of_green U hk hS hs
    (B := 2 * ∑ l ∈ s, (4 * 2 ^ a l * q l + 5024 / 2 ^ a l * m l)) (fun n hn i j x ↦ ?_) i j x
  · linarith
  · rw [map_sub, Pi.sub_apply]
    have h2 := key n hn i j x
    have h3 := key n hn j i x
    have h4 := norm_sub_le (resolver U (16 * 4 ^ n) (rise U i (force U j)) x)
      (resolver U (16 * 4 ^ n) (rise U j (force U i)) x)
    linarith

end

end Aperanton.GreenSumsOfCovariantDifferencesFromTheLargestValueAtEverySite4D
