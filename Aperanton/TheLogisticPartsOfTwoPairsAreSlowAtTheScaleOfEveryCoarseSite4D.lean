/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheFramesAndTheLinksOfABlockStepOverFourPairsPayTheFlatForm4D
/-!
# The logistic parts of two pairs are slow at the scale of every coarse site

Namespace `Aperanton.TheLogisticPartsOfTwoPairsAreSlowAtTheScaleOfEveryCoarseSite4D`.

## What it binds

Two points `v` and `v - a` in the exponents of the links and the frames of a block step, and their
mixtures with the parts `e` and `1 - e`: they move by `e a + c` and `(1 - e) a - c` from the first
point, where `c` is a further turn on the links (`mixed`). The parts are the logistic function
`exp ψ / (exp ψ + exp (-ψ))` of a position `ψ` on the fine sites, up to a cut that is small against
the two weights.

## What it proves

1. `partOf_mul`: the product of the parts is the square of the weight `1 / (exp ψ + exp (-ψ))`.
   `partOf_sub`: THE DIFFERENCE OF THE PARTS AT TWO POSITIONS is the product of their weights times
   a difference of two exponentials, exactly.
2. `slowWeight_partMass`: THE WEIGHT OF SLOWLY VARYING PARTS IS A SLOW WEIGHT.
3. `cross_mixed`, `norm_mixed_le`: the four points are those of a parallelogram, and they are as
   long as the given points and the further turn.
4. `wide_mixed_eq`, `thin_mixed_eq`: THE TWO COMBINATIONS AT A NEAR SCALE. At the scale `exp s₀` the
   wide combination is nearly twice the weighted difference of the given points, and the thin one a
   small multiple of it.
5. `slowParts_of_logistic`: FOUR PAIRS WITH LOGISTIC PARTS ARE SLOW AT EVERY COARSE SITE
   (`SlowParts`, set 1222va), with the bounds of the further fields.
6. `weighted_turn_le`: THE FURTHER TURN OF THE MIXTURES IS SMALL AGAINST THE WEIGHTS: the change of
   the parts over a link times a turn is `4 ε / L` times the weighted turn.

## The proof

With `m` for the weight the parts are `m exp ψ` and `m exp (-ψ)`. The polar identity over a
parallelogram has a free scale, and the scale `exp s₀` divides the first part and multiplies the
second one: `m exp (ψ - s₀)` and `m exp (s₀ - ψ)` are left, near `m` where the position is near
`s₀`. The exponential function at small arguments gives the numbers.

## The row

In the inequality between four values of the effective weight of a level the gain is quadratic in
the difference of two configurations with the weight `e (1 - e)`. With logistic parts this weight is
the square of one slowly varying function, and at the scale of each coarse site the weights drop
out.

## The constants at the values the hypotheses force

Within a cube the position varies by a number times `ε`, so `θ` is a number times `ε`, a power of
the distance of the exchange. The cut is `exp (- R)` for a position `R` at its place, below every
power of the coupling for `R` a multiple of its logarithm.

## The controls

At the position `s₀` itself the wide combination is twice the weighted difference and the thin one
is zero up to the cut. The forged claim leaves out that the position is near the scale: far from it
the exponentials are large.

## The field it works towards

The inequality between four values of the effective weight of a level, and with it the exchange of
outsides at every level (roots 2982, 3002), which stands in the second hypothesis of the end theorem
of SU(2) (root 2935).

## The names it supplies

`partMass`; `partOf`; `partSum_pos`; `partMass_pos`; `partMass_mul`; `one_sub_partOf`; `partOf_mul`;
`partOf_pos`; `partOf_lt_one`; `partMass_le_one`; `partOf_sub`; `partMass_le`;
`abs_partMass_sub_le`; `slowWeight_partMass`; `abs_partOf_sub_mul_le`; `mixed`; `cross_mixed`;
`wide_mixed`; `thin_mixed`; `norm_mixed_le`; `wideRest`; `thinRest`; `abs_exp_pair_le`;
`abs_rests_le`; `abs_rests_sub_le`; `wide_mixed_eq`; `thin_mixed_eq`; `scale_le`; `norm_far_le`;
`mixedLinks`; `mixedFrames`; `farField`; `slowParts_of_logistic`; `weighted_turn_le`.

## The domain of the statements

Tori in four dimensions; quaternion exponents of any size; every position with a slope of at most
`ε / L` at most one, every cut that is small against the weights.
-/

set_option autoImplicit false

namespace Aperanton.TheLogisticPartsOfTwoPairsAreSlowAtTheScaleOfEveryCoarseSite4D



noncomputable section

open Finset
open scoped Quaternion RealInnerProductSpace
open Aperanton.LatticeGaugeModel4D
open Aperanton.TheTurnThatLeavesAFluctuationOrthogonalToAllTurnsAtAPairNearTheUnitPair4D
  (SlowWeight)
open Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D (cross)
open Aperanton.WordsOfUnitQuaternionsOverTheFourPointsOfAParallelogramToSecondOrder4D (wide thin)
open Aperanton.TheFramesAndTheLinksOfABlockStepOverFourPairsPayTheFlatForm4D

/-! ## Section 1. The parts of a logistic function -/

section Logistic

/-- **THE WEIGHT OF TWO PARTS** at the position `s`. -/
noncomputable def partMass (s : ℝ) : ℝ := (Real.exp s + Real.exp (-s))⁻¹

/-- **THE FIRST PART** at the position `s`: it runs from zero to one. -/
noncomputable def partOf (s : ℝ) : ℝ := partMass s * Real.exp s

theorem partSum_pos (s : ℝ) : 0 < Real.exp s + Real.exp (-s) :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

theorem partMass_pos (s : ℝ) : 0 < partMass s := inv_pos.mpr (partSum_pos s)

theorem partMass_mul (s : ℝ) : partMass s * (Real.exp s + Real.exp (-s)) = 1 :=
  inv_mul_cancel₀ (partSum_pos s).ne'

/-- The second part. -/
theorem one_sub_partOf (s : ℝ) : 1 - partOf s = partMass s * Real.exp (-s) := by
  have h := partMass_mul s
  unfold partOf
  linarith only [h]

/-- The product of the parts is the square of their weight. -/
theorem partOf_mul (s : ℝ) : partOf s * (1 - partOf s) = partMass s ^ 2 := by
  rw [one_sub_partOf]
  unfold partOf
  have h : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc partMass s * Real.exp s * (partMass s * Real.exp (-s)) =
        partMass s ^ 2 * (Real.exp s * Real.exp (-s)) := by ring
    _ = partMass s ^ 2 := by rw [h, mul_one]

theorem partOf_pos (s : ℝ) : 0 < partOf s := mul_pos (partMass_pos s) (Real.exp_pos _)

theorem partOf_lt_one (s : ℝ) : partOf s < 1 := by
  have h := mul_pos (partMass_pos s) (Real.exp_pos (-s))
  rw [← one_sub_partOf] at h
  linarith only [h]

theorem partMass_le_one (s : ℝ) : partMass s ≤ 1 := by
  have h1 := partOf_mul s
  have h2 := partOf_pos s
  have h3 := partOf_lt_one s
  have h4 : partMass s ^ 2 ≤ 1 := by
    rw [← h1]
    have a1 := mul_le_mul h3.le (by linarith only [h2] : 1 - partOf s ≤ 1)
      (by linarith only [h3]) zero_le_one
    rwa [mul_one] at a1
  exact (sq_le_one_iff₀ (partMass_pos s).le).mp h4

/-- **THE DIFFERENCE OF THE PARTS AT TWO POSITIONS**, exactly. -/
theorem partOf_sub (t s : ℝ) : partOf t - partOf s =
    partMass t * partMass s * (Real.exp (t - s) - Real.exp (s - t)) := by
  have h1 := partMass_mul t
  have h2 := partMass_mul s
  have e1 : Real.exp (t - s) = Real.exp t * Real.exp (-s) := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (s - t) = Real.exp s * Real.exp (-t) := by rw [← Real.exp_add]; ring_nf
  unfold partOf
  rw [e1, e2]
  calc partMass t * Real.exp t - partMass s * Real.exp s =
        partMass t * Real.exp t * (partMass s * (Real.exp s + Real.exp (-s))) -
          partMass s * Real.exp s * (partMass t * (Real.exp t + Real.exp (-t))) := by
        rw [h1, h2, mul_one, mul_one]
    _ = _ := by ring

/-- The weights at two positions. -/
theorem partMass_le (t s : ℝ) : partMass t ≤ Real.exp |t - s| * partMass s := by
  have h1 : Real.exp s + Real.exp (-s) ≤ Real.exp |t - s| * (Real.exp t + Real.exp (-t)) := by
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    refine add_le_add (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
    · linarith only [neg_abs_le (t - s)]
    · linarith only [le_abs_self (t - s)]
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos (partMass_pos t) (partMass_pos s)).le
  have h3 := partMass_mul t
  have h4 := partMass_mul s
  calc partMass t = partMass t * (partMass s * (Real.exp s + Real.exp (-s))) := by rw [h4, mul_one]
    _ = partMass t * partMass s * (Real.exp s + Real.exp (-s)) := by ring
    _ ≤ partMass t * partMass s * (Real.exp |t - s| * (Real.exp t + Real.exp (-t))) := h2
    _ = Real.exp |t - s| * partMass s * (partMass t * (Real.exp t + Real.exp (-t))) := by ring
    _ = Real.exp |t - s| * partMass s := by rw [h3, mul_one]

/-- The weight changes by a small part of itself over a short way. -/
theorem abs_partMass_sub_le {t s : ℝ} (h : |t - s| ≤ 1) :
    |partMass t - partMass s| ≤ 2 * |t - s| * partMass s := by
  have h0 := (partMass_pos s).le
  have h1 := partMass_le t s
  have h2 : Real.exp |t - s| - 1 ≤ 2 * |t - s| := by
    have a1 := Real.abs_exp_sub_one_le (x := |t - s|) (by rwa [abs_abs])
    rw [abs_abs] at a1
    exact (le_abs_self _).trans a1
  have h3 := partMass_le s t
  rw [abs_sub_comm s t] at h3
  have h4 : Real.exp (-|t - s|) * partMass s ≤ partMass t := by
    have a1 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-|t - s|)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at a1
  have h5 : 1 - Real.exp (-|t - s|) ≤ 2 * |t - s| := by
    have a1 := Real.add_one_le_exp (-|t - s|)
    linarith only [a1, abs_nonneg (t - s)]
  have h6 := mul_le_mul_of_nonneg_right h2 h0
  have h7 := mul_le_mul_of_nonneg_right h5 h0
  rw [abs_le]
  constructor
  · linarith only [h4, h7]
  · linarith only [h1, h6]

/-- **THE WEIGHT OF SLOWLY VARYING PARTS IS A SLOW WEIGHT.** -/
theorem slowWeight_partMass {N : Fin 4 → ℕ} {L : ℕ} {ε : ℝ} {ψ : Site4D N → ℝ}
    (hε : ε / L ≤ 1) (hψ : ∀ e : Link4D N, |ψ (shiftSite4D e.1 e.2) - ψ e.1| ≤ ε / L) :
    SlowWeight L (2 * ε) fun z ↦ partMass (ψ z) where
  pos _ := partMass_pos _
  slope e := by
    refine (abs_partMass_sub_le ((hψ e).trans hε)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (partMass_pos _).le
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hψ e) zero_le_two

/-- The change of the parts over one link, over their weight at its first site. -/
theorem abs_partOf_sub_mul_le {t s : ℝ} (h : |t - s| ≤ 1) :
    |partOf t - partOf s| * (Real.exp s + Real.exp (-s)) ≤ 4 * |t - s| * partMass t := by
  have h1 : |Real.exp (t - s) - Real.exp (s - t)| ≤ 4 * |t - s| := by
    have a1 := Real.abs_exp_sub_one_le h
    have a2 := Real.abs_exp_sub_one_le (x := s - t) (by rwa [abs_sub_comm])
    rw [abs_sub_comm s t] at a2
    have a3 := abs_sub (Real.exp (t - s) - 1) (Real.exp (s - t) - 1)
    rw [sub_sub_sub_cancel_right] at a3
    linarith only [a1, a2, a3]
  have h2 := partMass_mul s
  rw [partOf_sub, abs_mul, abs_mul, abs_of_pos (partMass_pos t), abs_of_pos (partMass_pos s)]
  calc partMass t * partMass s * |Real.exp (t - s) - Real.exp (s - t)| *
        (Real.exp s + Real.exp (-s)) = partMass t * |Real.exp (t - s) - Real.exp (s - t)| *
          (partMass s * (Real.exp s + Real.exp (-s))) := by ring
    _ = partMass t * |Real.exp (t - s) - Real.exp (s - t)| := by rw [h2, mul_one]
    _ ≤ partMass t * (4 * |t - s|) := mul_le_mul_of_nonneg_left h1 (partMass_pos t).le
    _ = _ := by ring

end Logistic

/-! ## Section 2. Two points and their two mixtures -/

section Mixed

/-- **TWO POINTS AND THEIR TWO MIXTURES** in the exponents: `v` and `v - a` are the given points,
    and the mixtures move by `e a + c` and `(1 - e) a - c` from the first one. They are the four
    points of a parallelogram in the order of `cross`. -/
def mixed (e : ℝ) (v a c : ℍ) : Fin 4 → ℍ :=
  ![v, v - (e • a + c), v - ((1 - e) • a - c), v - a]

theorem cross_mixed (e : ℝ) (v a c : ℍ) : cross (mixed e v a c) = 0 := by
  change v - (v - (e • a + c)) - (v - ((1 - e) • a - c)) + (v - a) = 0
  module

theorem wide_mixed (l e : ℝ) (v a c : ℍ) :
    wide l (mixed e v a c) = l⁻¹ • (e • a + c) + l • ((1 - e) • a - c) := by
  change l⁻¹ • (v - (v - (e • a + c))) + l • (v - (v - ((1 - e) • a - c))) = _
  rw [sub_sub_cancel, sub_sub_cancel]

theorem thin_mixed (l e : ℝ) (v a c : ℍ) :
    thin l (mixed e v a c) = l⁻¹ • (e • a + c) - l • ((1 - e) • a - c) := by
  change l⁻¹ • (v - (v - (e • a + c))) - l • (v - (v - ((1 - e) • a - c))) = _
  rw [sub_sub_cancel, sub_sub_cancel]

/-- The mixtures are no longer than the given points and the further turn. -/
theorem norm_mixed_le {e : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1) {v a c : ℍ} {b : ℝ} (hv : ‖v‖ ≤ b)
    (hv' : ‖v - a‖ ≤ b) (k : Fin 4) : ‖mixed e v a c k‖ ≤ b + ‖c‖ := by
  have c0 := norm_nonneg c
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖v - t • a‖ ≤ b := by
    intro t t0 t1
    have a1 : v - t • a = (1 - t) • v + t • (v - a) := by module
    rw [a1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [t1] : (0 : ℝ) ≤ 1 - t),
      Real.norm_of_nonneg t0]
    have a2 := mul_le_mul_of_nonneg_left hv (by linarith only [t1] : (0 : ℝ) ≤ 1 - t)
    have a3 := mul_le_mul_of_nonneg_left hv' t0
    linarith only [a2, a3]
  fin_cases k
  · change ‖v‖ ≤ b + ‖c‖
    linarith only [hv, c0]
  · change ‖v - (e • a + c)‖ ≤ b + ‖c‖
    rw [← sub_sub]
    exact (norm_sub_le _ _).trans (add_le_add (key e e0 e1) le_rfl)
  · change ‖v - ((1 - e) • a - c)‖ ≤ b + ‖c‖
    rw [← sub_add]
    exact (norm_add_le _ _).trans
      (add_le_add (key (1 - e) (by linarith only [e1]) (by linarith only [e0])) le_rfl)
  · change ‖v - a‖ ≤ b + ‖c‖
    linarith only [hv', c0]

/-- The multiple of the wide combination at the distance `t` from the scale. -/
noncomputable def wideRest (t : ℝ) : ℝ := Real.exp t + Real.exp (-t) - 2

/-- The multiple of the thin combination at the distance `t` from the scale. -/
noncomputable def thinRest (t : ℝ) : ℝ := Real.exp t - Real.exp (-t)

theorem abs_exp_pair_le {t : ℝ} (h : |t| ≤ 1) :
    |Real.exp t - 1| ≤ 2 * |t| ∧ |Real.exp (-t) - 1| ≤ 2 * |t| := by
  refine ⟨Real.abs_exp_sub_one_le h, ?_⟩
  have h1 := Real.abs_exp_sub_one_le (x := -t) (by rwa [abs_neg])
  rwa [abs_neg] at h1

/-- The two multiples are small near the scale. -/
theorem abs_rests_le {t : ℝ} (h : |t| ≤ 1) : |wideRest t| ≤ 4 * |t| ∧ |thinRest t| ≤ 4 * |t| := by
  obtain ⟨h1, h2⟩ := abs_exp_pair_le h
  constructor
  · have a1 : wideRest t = (Real.exp t - 1) + (Real.exp (-t) - 1) := by
      unfold wideRest
      ring
    rw [a1]
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, h2]
  · have a1 : thinRest t = (Real.exp t - 1) - (Real.exp (-t) - 1) := by
      unfold thinRest
      ring
    rw [a1]
    refine (abs_sub _ _).trans ?_
    linarith only [h1, h2]

/-- The two multiples vary slowly near the scale. -/
theorem abs_rests_sub_le {t t' : ℝ} (h : |t| ≤ 1) (h' : |t' - t| ≤ 1) :
    |wideRest t' - wideRest t| ≤ 12 * |t' - t| ∧ |thinRest t' - thinRest t| ≤ 12 * |t' - t| := by
  obtain ⟨h1, h2⟩ := abs_exp_pair_le h'
  have e3 : ∀ s : ℝ, |s| ≤ 1 → Real.exp s ≤ 3 := fun s hs ↦ by
    have a1 := (abs_le.mp ((Real.abs_exp_sub_one_le hs).trans
      (mul_le_mul_of_nonneg_left hs zero_le_two))).2
    linarith only [a1]
  have p1 : |Real.exp t' - Real.exp t| ≤ 6 * |t' - t| := by
    have a1 : Real.exp t' - Real.exp t = Real.exp t * (Real.exp (t' - t) - 1) := by
      rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
    rw [a1, abs_mul, abs_of_pos (Real.exp_pos t)]
    have a2 := mul_le_mul (e3 t h) h1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [a2]
  have p2 : |Real.exp (-t') - Real.exp (-t)| ≤ 6 * |t' - t| := by
    have a1 : Real.exp (-t') - Real.exp (-t) =
        Real.exp (-t) * (Real.exp (-(t' - t)) - 1) := by
      rw [mul_sub, ← Real.exp_add, mul_one]
      congr 2
      ring
    rw [a1, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    have a2 := mul_le_mul (e3 (-t) (by rwa [abs_neg])) h2 (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [a2]
  constructor
  · have a1 : wideRest t' - wideRest t =
        (Real.exp t' - Real.exp t) + (Real.exp (-t') - Real.exp (-t)) := by
      unfold wideRest
      ring
    rw [a1]
    refine (abs_add_le _ _).trans ?_
    linarith only [p1, p2]
  · have a1 : thinRest t' - thinRest t =
        (Real.exp t' - Real.exp t) - (Real.exp (-t') - Real.exp (-t)) := by
      unfold thinRest
      ring
    rw [a1]
    refine (abs_sub _ _).trans ?_
    linarith only [p1, p2]

/-- **THE WIDE COMBINATION AT A NEAR SCALE** is nearly twice the difference of the given points
    times the weight, up to the further turn and the cut `e - partOf s`. -/
theorem wide_mixed_eq (s₀ s e : ℝ) (v a c : ℍ) :
    wide (Real.exp s₀) (mixed e v a c) = (2 + wideRest (s - s₀)) • (partMass s • a) +
      (Real.exp (-s₀) - Real.exp s₀) • (c + (e - partOf s) • a) := by
  have h1 : Real.exp (-s₀) * partOf s = partMass s * Real.exp (s - s₀) := by
    unfold partOf
    rw [show s - s₀ = s + -s₀ by ring, Real.exp_add]
    ring
  have h2 : Real.exp s₀ * (1 - partOf s) = partMass s * Real.exp (-(s - s₀)) := by
    rw [one_sub_partOf, show -(s - s₀) = -s + s₀ by ring, Real.exp_add]
    ring
  have h3 : (Real.exp (-s₀) * partOf s + Real.exp s₀ * (1 - partOf s)) • a =
      (2 + wideRest (s - s₀)) • (partMass s • a) := by
    rw [h1, h2, smul_smul]
    congr 1
    unfold wideRest
    ring
  rw [wide_mixed, ← Real.exp_neg, ← h3]
  module

/-- **THE THIN COMBINATION AT A NEAR SCALE** is a small multiple of the difference of the given
    points times the weight, up to the further turn and the cut. -/
theorem thin_mixed_eq (s₀ s e : ℝ) (v a c : ℍ) :
    thin (Real.exp s₀) (mixed e v a c) = thinRest (s - s₀) • (partMass s • a) +
      (Real.exp (-s₀) + Real.exp s₀) • (c + (e - partOf s) • a) := by
  have h1 : Real.exp (-s₀) * partOf s = partMass s * Real.exp (s - s₀) := by
    unfold partOf
    rw [show s - s₀ = s + -s₀ by ring, Real.exp_add]
    ring
  have h2 : Real.exp s₀ * (1 - partOf s) = partMass s * Real.exp (-(s - s₀)) := by
    rw [one_sub_partOf, show -(s - s₀) = -s + s₀ by ring, Real.exp_add]
    ring
  have h3 : (Real.exp (-s₀) * partOf s - Real.exp s₀ * (1 - partOf s)) • a =
      thinRest (s - s₀) • (partMass s • a) := by
    rw [h1, h2, smul_smul]
    congr 1
    unfold thinRest
    ring
  rw [thin_mixed, ← Real.exp_neg, ← h3]
  module

/-- The two numbers of a near scale. -/
theorem scale_le {s₀ s : ℝ} (h : |s - s₀| ≤ 1) :
    Real.exp (-s₀) + Real.exp s₀ ≤ 3 * (Real.exp s + Real.exp (-s)) := by
  have e3 : ∀ s : ℝ, |s| ≤ 1 → Real.exp s ≤ 3 := fun s hs ↦ by
    have a1 := (abs_le.mp ((Real.abs_exp_sub_one_le hs).trans
      (mul_le_mul_of_nonneg_left hs zero_le_two))).2
    linarith only [a1]
  have h1 : Real.exp (-s₀) = Real.exp (s - s₀) * Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp s₀ = Real.exp (-(s - s₀)) * Real.exp s := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 := mul_le_mul_of_nonneg_right (e3 _ h) (Real.exp_pos (-s)).le
  have h4 := mul_le_mul_of_nonneg_right (e3 (-(s - s₀)) (by rwa [abs_neg])) (Real.exp_pos s).le
  rw [h1, h2]
  linarith only [h3, h4]

/-- The further field of either combination at a near scale. -/
theorem norm_far_le {s₀ s e t δ : ℝ} (h : |s - s₀| ≤ 1)
    (ht : |t| ≤ Real.exp (-s₀) + Real.exp s₀)
    (he : |e - partOf s| * (Real.exp s + Real.exp (-s)) ≤ δ) (a c : ℍ) :
    ‖t • (c + (e - partOf s) • a)‖ ≤ 3 * ((Real.exp s + Real.exp (-s)) * ‖c‖ + δ * ‖a‖) := by
  have h1 := ht.trans (scale_le h)
  have p0 := partSum_pos s
  rw [norm_smul, Real.norm_eq_abs]
  have h2 : ‖c + (e - partOf s) • a‖ ≤ ‖c‖ + |e - partOf s| * ‖a‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
  have h3 := mul_le_mul h1 h2 (norm_nonneg _) (by linarith only [p0])
  have h4 := mul_le_mul_of_nonneg_right he (norm_nonneg a)
  refine h3.trans ?_
  linarith only [h4]

end Mixed

/-! ## Section 3. Four pairs with logistic parts -/

section Slow

variable {Nf Nc : Fin 4 → ℕ} {L : ℕ}

/-- The four exponents of the links: the parts are read at the first site of a link. -/
def mixedLinks (e : Site4D Nf → ℝ) (v a c : Link4D Nf → ℍ) : Fin 4 → Link4D Nf → ℍ :=
  fun k l ↦ mixed (e l.1) (v l) (a l) (c l) k

/-- The four exponents of the frames: the parts are read at the fine site of a frame, and there is
    no further turn. -/
def mixedFrames (e : Site4D Nf → ℝ) (v a : Site4D Nc × Site4D Nf → ℍ) :
    Fin 4 → Site4D Nc × Site4D Nf → ℍ :=
  fun k p ↦ mixed (e p.2) (v p) (a p) 0 k

/-- The bound of the further fields on the links, as a field of real quaternions. -/
noncomputable def farField (ψ : Site4D Nf → ℝ) (δ : ℝ) (a c : Link4D Nf → ℍ) : Link4D Nf → ℍ :=
  fun l ↦ ((3 * ((Real.exp (ψ l.1) + Real.exp (-ψ l.1)) * ‖c l‖ + δ * ‖a l‖) : ℝ) : ℍ)

/-- **FOUR PAIRS WITH LOGISTIC PARTS ARE SLOW AT EVERY COARSE SITE.** The parts `e` are the logistic
    function of a position `ψ` that varies by at most `ε / L` over a link, up to a cut that is small
    against the two weights. On a set of cells where the position is within `s` of `s₀`, the two
    combinations at the scale `exp s₀` are multiples of the weighted difference of the given points
    (`SlowParts`). -/
theorem slowParts_of_logistic {ψ e : Site4D Nf → ℝ} {ε δ s s₀ θ h₀ : ℝ} (hL : 0 < L)
    (hε : ε / L ≤ 1) (s1 : s ≤ 1) (sθ : 4 * s ≤ θ) (εθ : 12 * ε ≤ θ) (δ0 : 0 ≤ δ)
    {va aa cc : Link4D Nf → ℍ} {vf af : Site4D Nc × Site4D Nf → ℍ} {A : Set (Link4D Nf)}
    {B : Set (Site4D Nc × Site4D Nf)}
    (cut : ∀ x, |e x - partOf (ψ x)| * (Real.exp (ψ x) + Real.exp (-ψ x)) ≤ δ)
    (near : ∀ l ∈ A, |ψ l.1 - s₀| ≤ s) (near' : ∀ p ∈ B, |ψ p.2 - s₀| ≤ s)
    (hψ : ∀ l ∈ A, |ψ (shiftSite4D l.1 l.2) - ψ l.1| ≤ ε / L)
    (ha : ∀ l ∈ A, (aa l).re = 0) (hf : ∀ p ∈ B, (af p).re = 0)
    (hh : ∀ p ∈ B, 3 * (δ * ‖af p‖) ≤ h₀) :
    SlowParts L θ h₀ (mixedLinks e va aa cc) (mixedFrames e vf af)
      (fun l ↦ partMass (ψ l.1) • aa l) (fun p ↦ partMass (ψ p.2) • af p)
        (farField ψ δ aa cc) A B := by
  have L0 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have rest : ∀ t : ℝ, |t| ≤ s → |wideRest t| ≤ θ ∧ |thinRest t| ≤ θ := fun t ht ↦ by
    obtain ⟨h1, h2⟩ := abs_rests_le (ht.trans s1)
    constructor
    · linarith only [h1, ht, sθ]
    · linarith only [h2, ht, sθ]
  have sum0 : 0 ≤ Real.exp (-s₀) + Real.exp s₀ :=
    add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have diff : |Real.exp (-s₀) - Real.exp s₀| ≤ Real.exp (-s₀) + Real.exp s₀ := by
    rw [abs_le]
    constructor
    · linarith only [Real.exp_pos (-s₀)]
    · linarith only [Real.exp_pos s₀]
  have far : ∀ (l : Link4D Nf), ‖farField ψ δ aa cc l‖ =
      3 * ((Real.exp (ψ l.1) + Real.exp (-ψ l.1)) * ‖cc l‖ + δ * ‖aa l‖) := fun l ↦ by
    unfold farField
    rw [Quaternion.norm_coe, Real.norm_of_nonneg]
    exact mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (partSum_pos _).le (norm_nonneg _)) (mul_nonneg δ0 (norm_nonneg _)))
  refine ⟨Real.exp s₀, fun x ↦ wideRest (ψ x - s₀), fun x ↦ thinRest (ψ x - s₀),
    fun l ↦ (Real.exp (-s₀) - Real.exp s₀) • (cc l + (e l.1 - partOf (ψ l.1)) • aa l),
    fun l ↦ (Real.exp (-s₀) + Real.exp s₀) • (cc l + (e l.1 - partOf (ψ l.1)) • aa l),
    fun p ↦ (Real.exp (-s₀) - Real.exp s₀) • (0 + (e p.2 - partOf (ψ p.2)) • af p),
    fun p ↦ (Real.exp (-s₀) + Real.exp s₀) • (0 + (e p.2 - partOf (ψ p.2)) • af p),
    Real.exp_pos _, ?_⟩
  refine ⟨fun l _ ↦ wide_mixed_eq _ _ _ _ _ _, fun p _ ↦ wide_mixed_eq _ _ _ _ _ _,
    fun l _ ↦ thin_mixed_eq _ _ _ _ _ _, fun p _ ↦ thin_mixed_eq _ _ _ _ _ _,
    fun p hp ↦ rest _ (near' p hp), fun l hl ↦ rest _ (near l hl), fun l hl ↦ ?_, fun l hl ↦ ?_,
    fun p hp ↦ ?_, fun l hl ↦ ?_, fun p hp ↦ ?_⟩
  · have a1 : (ψ (shiftSite4D l.1 l.2) - s₀) - (ψ l.1 - s₀) = ψ (shiftSite4D l.1 l.2) - ψ l.1 :=
      sub_sub_sub_cancel_right _ _ _
    have a2 : |(ψ (shiftSite4D l.1 l.2) - s₀) - (ψ l.1 - s₀)| ≤ ε / L := by
      rw [a1]
      exact hψ l hl
    obtain ⟨h1, h2⟩ := abs_rests_sub_le ((near l hl).trans s1) (a2.trans hε)
    have a3 : 12 * (ε / L) ≤ θ / L := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right εθ L0.le
    constructor
    · linarith only [h1, a2, a3]
    · linarith only [h2, a2, a3]
  · rw [far]
    exact ⟨norm_far_le ((near l hl).trans s1) diff (cut l.1) _ _,
      norm_far_le ((near l hl).trans s1) (abs_of_nonneg sum0).le (cut l.1) _ _⟩
  · have a1 := norm_far_le ((near' p hp).trans s1) diff (cut p.2) (af p) 0
    have a2 := norm_far_le ((near' p hp).trans s1) (abs_of_nonneg sum0).le (cut p.2) (af p) 0
    have a3 : 3 * ((Real.exp (ψ p.2) + Real.exp (-ψ p.2)) * ‖(0 : ℍ)‖ + δ * ‖af p‖) ≤ h₀ := by
      rw [norm_zero, mul_zero, zero_add]
      exact hh p hp
    exact ⟨a1.trans a3, a2.trans a3⟩
  · rw [Quaternion.re_smul, ha l hl, smul_zero]
  · rw [Quaternion.re_smul, hf p hp, smul_zero]

/-- **THE FURTHER TURN OF THE MIXTURES IS SMALL AGAINST THE WEIGHTS**: a field that carries the
    change of the parts over a link times a turn at its second site is, against the two weights, at
    most `4 ε / L` times the weighted turn there, and what the cut adds. -/
theorem weighted_turn_le {ψ e : Site4D Nf → ℝ} {ε δ : ℝ} (hε : ε / L ≤ 1) (l : Link4D Nf)
    (cut : ∀ x, |e x - partOf (ψ x)| * (Real.exp (ψ x) + Real.exp (-ψ x)) ≤ δ)
    (hψ : |ψ (shiftSite4D l.1 l.2) - ψ l.1| ≤ ε / L) (q : ℍ) :
    (Real.exp (ψ l.1) + Real.exp (-ψ l.1)) * ‖(e (shiftSite4D l.1 l.2) - e l.1) • q‖ ≤
      4 * (ε / L) * (partMass (ψ (shiftSite4D l.1 l.2)) * ‖q‖) + 4 * δ * ‖q‖ := by
  obtain ⟨x, hx⟩ : ∃ x, x = l.1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = shiftSite4D l.1 l.2 := ⟨_, rfl⟩
  rw [← hy, ← hx] at hψ
  rw [← hy, ← hx, norm_smul, Real.norm_eq_abs, ← mul_assoc]
  have p0 := partSum_pos (ψ x)
  have h1 := abs_partOf_sub_mul_le (hψ.trans hε)
  have h2 := cut x
  have h3 := cut y
  have h4 : Real.exp (ψ x) + Real.exp (-ψ x) ≤ 3 * (Real.exp (ψ y) + Real.exp (-ψ y)) := by
    have a1 := scale_le (s₀ := ψ x) (s := ψ y) (hψ.trans hε)
    linarith only [a1]
  have h5 : |e y - e x| ≤ |partOf (ψ y) - partOf (ψ x)| +
      (|e y - partOf (ψ y)| + |e x - partOf (ψ x)|) := by
    have a1 : e y - e x = (partOf (ψ y) - partOf (ψ x)) +
        ((e y - partOf (ψ y)) - (e x - partOf (ψ x))) := by ring
    rw [a1]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
  have h6 := mul_le_mul_of_nonneg_left h4 (abs_nonneg (e y - partOf (ψ y)))
  have h7 := mul_le_mul_of_nonneg_right h5 p0.le
  have h8 := mul_le_mul_of_nonneg_right hψ (partMass_pos (ψ y)).le
  have h9 : (Real.exp (ψ x) + Real.exp (-ψ x)) * |e y - e x| ≤
      4 * (ε / L) * partMass (ψ y) + 4 * δ := by linarith only [h1, h2, h3, h6, h7, h8]
  have h10 := mul_le_mul_of_nonneg_right h9 (norm_nonneg q)
  linarith only [h10]

end Slow

end

end Aperanton.TheLogisticPartsOfTwoPairsAreSlowAtTheScaleOfEveryCoarseSite4D
