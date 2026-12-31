/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FinestPlaquettesOfTheClassicalFieldOfAFramedStep4D
import Aperanton.ForcesOfTheNoisesOfAFramedStepLaidOnTheLinesOfItsAverages4D

/-!
# The plaquettes of a framed average in weighted squares of the plaquettes below

Namespace `Aperanton.PlaquettesOfAFramedAverageInWeightedSquaresOfThePlaquettesBelow4D`.

## What it binds

The framed block step of the side `L = 2 ^ k` of `LeastFieldOfAFramedStepOfAnySide4D`: a field `U`
of SU(2) on the fine torus, the lowest covariant modes `φ` of its cubes as frames (`Framed`), the
averages `avg U φ y ν`, and any coarse field `W`. `slope W U φ y ν` is the unit part of the average
less the coarse link, so its size is the distance of the coarse link from the direction of the
average. `top U` is the largest distance of a plaquette from the unit, `act U` and `coarse W` are
the sums of the squares of these distances over the fine and the coarse plaquettes, and

    calmness U = min (L² top U) √(act U) .

## What it holds

1. MEANS OF PRODUCTS (`norm_mean_mul_sub_le`, `norm_mean_four_le`): the mean of a product of four
   functions of quaternions with values at most nine differs from the product of their means by at
   most `122` times the sum of their square distances from the means. The first order cancels.
2. ONE COARSE PLAQUETTE (`norm_face_le`): it is at most the weighted mean over the cube of the sums
   of the fine plaquettes on the squares of the side `L`, plus numbers times weighted squares of the
   plaquettes near it, plus the four slopes at its sides.
3. THE LARGEST PLAQUETTE ONE STEP UP (`top_step_le`): if `calmness U ≤ 10 ^ (-9)` and all slopes are
   at most `s`,

       top W ≤ L² top U (1 + 10¹⁷ calmness U) + 4 s .

4. THE ACTION ONE STEP UP (`sqrt_act_step_le`): if `calmness U ≤ 10 ^ (-9)` and the slopes have the
   square norm at most `s`,

       √(coarse W) ≤ √(act U) (1 + 10¹⁸ calmness U) + 16 s .

## From which hypotheses, and what supplies each

The smallness of `calmness U`: either the action of the fine field is small, or `L²` times its
largest plaquette. The slopes are paid by the noises of the step
(`LeastFieldOfAFramedStepOfAnySide4D`).

## The names that this module holds

`mean`; `dev`; `dev_nonneg`; `norm_mean_le`; `sq_sum_wt_le`; `sum_wt_sub_mean`; `dev_le`;
`star_mean`; `dev_star`; `mean_mul_sub`; `norm_mean_mul_sub_le`; `dev_mul_le`; `norm_mean_four_le`;
`norm_mean_sub_real_le`; `direction_algebra`; `norm_direction_sub_one_le`; `avg_eq_mean`;
`norm_term`; `run_ahead`; `flux`; `norm_square_le`; `loop_algebra`; `norm_loop_sub_le`; `unitAvg`;
`unit_loop`; `inv_four_mul_sq`; `dev_le_steps`; `step_algebra`; `norm_term_step_le`; `dev_term_le`;
`sum_wt_size_le`; `four_sub_one_sq_le`; `rim`; `patch`; `patch2`; `rim_nonneg`; `flux_nonneg`;
`patch_nonneg`; `patch2_nonneg`; `sq_patch_le`; `near_le_load`; `bulk`; `sum_wt_bulk_le`;
`loop_numbers`; `norm_unitAvg_loop_le`; `norm_face_le`; `top`; `face_le_top`; `top_nonneg`;
`top_le`; `sqrt_sum_sq_add_le`; `sum_four_comm`; `sum_wt_comp_le`; `sq_flux_le`; `sum_patch2_le`;
`defect_le_top`; `flux_le`; `patch_le`; `patch2_le`; `pay_le_top`; `load_le_top`; `calmness`;
`calmness_nonneg`; `load_le_calmness`; `mass_face_le_act`; `patch2_le_calmness`; `rim_le_calmness`;
`sq_calmness_le`; `calm_of_calmness`; `norm_face_le_calmness`; `top_step_le`; `sum_rim_le`;
`sqrt_act_step_le`.

## The domain of the statement

Every torus of coarse sites of four dimensions, every side `L = 2 ^ k`, every fine field of SU(2)
with a small calmness and every coarse field. No field is asked to be a least one.

## The proof

The product of the four averages round a coarse plaquette is compared with the mean of the products
of the four summands at one place of the cube. There the frames in the middle cancel up to their
sizes, and what is left is the transport round a square of the side `L`, turned by one frame; its
distance from the unit is at most the sum of the plaquettes of the square. The summands are near
their means by the inequality of Poincare on the cube, with the energy of a lowest mode, which is of
the second order in the plaquettes. For the action the squares of the weighted means are summed over
the coarse sites: the weights at one fine place add up to `1 / L⁴`, and a square has `L²`
plaquettes.

## The constants at the values the hypotheses force

AGAINST THE QUANTITY IT STANDS BESIDE: the number in front of `L² top U` and of `√(act U)` is one,
up to a multiple of the calmness. Over the levels of a chain the factors multiply to a bounded
number as soon as the sum of the calmness of the levels is bounded, whatever the number of levels.

## The row

Root 2904 pays the coarsest action of a chain of block averages by the noises and the finest action,
with a number free of the levels. Here one framed step is read in both directions of the size, with
the factor one, for the largest plaquette and for the action.

## The controls

`U` constant one and `W` its average: every term is zero. The forged claim leaves the slopes out of
item 3: for `U` constant one it says that every coarse field is flat. It is refused.

## The field it works towards

Clause (K) of the kernel of a chain of block steps, sections 11.11 and 11.12 of
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`: the
plaquettes of adjacent levels of a chain, for the second hypothesis of the end theorem of SU(2)
(root 2935).
-/

set_option autoImplicit false

namespace Aperanton.PlaquettesOfAFramedAverageInWeightedSquaresOfThePlaquettesBelow4D

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
  (up UnitField defect defect_nonneg run run_zero run_succ norm_run)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D
  (Field4 up_comm up_apply norm_rect_le_sum)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D
open Aperanton.ForcesOfTheNoisesOfAFramedStepLaidOnTheLinesOfItsAverages4D

local notation "G" => SU2Group
local notation "wt" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.wt
local notation "tilt" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.tilt
local notation "sweep" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.sweep

/-! ## Section 1. Weighted means of quaternions, and their square distance from a function -/

section Mean

variable {B : Type*} [Fintype B] {w : B → ℝ}

/-- The weighted mean of a function with values in the quaternions. -/
def mean (w : B → ℝ) (g : B → ℍ) : ℍ := ∑ z, w z • g z

/-- The weighted square distance of a function from its mean. -/
def dev (w : B → ℝ) (g : B → ℍ) : ℝ := ∑ z, w z * ‖g z - mean w g‖ ^ 2

theorem dev_nonneg (h0 : ∀ z, 0 ≤ w z) (g : B → ℍ) : 0 ≤ dev w g :=
  sum_nonneg fun z _ ↦ mul_nonneg (h0 z) (sq_nonneg _)

theorem norm_mean_le (h0 : ∀ z, 0 ≤ w z) (h1 : ∑ z, w z = 1) {g : B → ℍ} {r : ℝ}
    (h : ∀ z, ‖g z‖ ≤ r) : ‖mean w g‖ ≤ r := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ z, ‖w z • g z‖ ≤ ∑ z, w z * r := sum_le_sum fun z _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h0 z)]
        exact mul_le_mul_of_nonneg_left (h z) (h0 z)
    _ = r := by rw [← sum_mul, h1, one_mul]

/-- The square of a weighted mean of real numbers is at most the weighted mean of the squares. -/
theorem sq_sum_wt_le (h0 : ∀ z, 0 ≤ w z) (h1 : ∑ z, w z = 1) (x : B → ℝ) :
    (∑ z, w z * x z) ^ 2 ≤ ∑ z, w z * x z ^ 2 := by
  have h2 : ∑ z, w z * (x z - ∑ z, w z * x z) ^ 2 =
      ∑ z, w z * x z ^ 2 - (∑ z, w z * x z) ^ 2 := by
    set m := ∑ z, w z * x z with hm
    calc ∑ z, w z * (x z - m) ^ 2 =
          ∑ z, (w z * x z ^ 2 - 2 * m * (w z * x z) + m ^ 2 * w z) :=
          sum_congr rfl fun z _ ↦ by ring
      _ = ∑ z, w z * x z ^ 2 - 2 * m * m + m ^ 2 * 1 := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h1, ← hm]
      _ = _ := by ring
  have h3 : 0 ≤ ∑ z, w z * (x z - ∑ z, w z * x z) ^ 2 :=
    sum_nonneg fun z _ ↦ mul_nonneg (h0 z) (sq_nonneg _)
  linarith

theorem sum_wt_sub_mean (h1 : ∑ z, w z = 1) (g : B → ℍ) : ∑ z, w z • (g z - mean w g) = 0 := by
  rw [sum_congr rfl fun z _ ↦ smul_sub (w z) (g z) (mean w g), sum_sub_distrib, ← sum_smul, h1,
    one_smul]
  exact sub_self _

/-- The mean is the constant that is nearest to a function. -/
theorem dev_le (h1 : ∑ z, w z = 1) (g : B → ℍ) (c : ℍ) :
    dev w g ≤ ∑ z, w z * ‖g z - c‖ ^ 2 := by
  have h2 : ∀ z, w z * ‖g z - c‖ ^ 2 = w z * ‖g z - mean w g‖ ^ 2 +
      2 * inner ℝ (w z • (g z - mean w g)) (mean w g - c) + w z * ‖mean w g - c‖ ^ 2 := by
    intro z
    have e : g z - c = g z - mean w g + (mean w g - c) := by abel
    rw [e, norm_add_sq_real, real_inner_smul_left]
    ring
  have h3 : ∑ z, w z * ‖g z - c‖ ^ 2 = dev w g + ‖mean w g - c‖ ^ 2 := by
    rw [sum_congr rfl fun z _ ↦ h2 z, sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_inner,
      sum_wt_sub_mean h1, inner_zero_left, mul_zero, add_zero, ← sum_mul, h1, one_mul]
    rfl
  rw [h3]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem star_mean (g : B → ℍ) : star (mean w g) = mean w fun z ↦ star (g z) := by
  rw [mean, star_sum]
  exact sum_congr rfl fun z _ ↦ Quaternion.star_smul _ _

theorem dev_star (g : B → ℍ) : dev w (fun z ↦ star (g z)) = dev w g := by
  unfold dev
  rw [← star_mean]
  exact sum_congr rfl fun z _ ↦ by rw [← star_sub, norm_star]

/-- **THE MEAN OF A PRODUCT** against the product of the means: no term of the first order. -/
theorem mean_mul_sub (h1 : ∑ z, w z = 1) (a b : B → ℍ) :
    mean w (fun z ↦ a z * b z) - mean w a * mean w b =
      ∑ z, w z • ((a z - mean w a) * (b z - mean w b)) := by
  have k1 : ∑ z, w z • (a z * mean w b) = mean w a * mean w b := by
    calc ∑ z, w z • (a z * mean w b) = ∑ z, w z • a z * mean w b :=
          sum_congr rfl fun z _ ↦ (smul_mul_assoc _ _ _).symm
      _ = mean w a * mean w b := (sum_mul _ _ _).symm
  have k2 : ∑ z, w z • (mean w a * b z) = mean w a * mean w b := by
    calc ∑ z, w z • (mean w a * b z) = ∑ z, mean w a * (w z • b z) :=
          sum_congr rfl fun z _ ↦ (mul_smul_comm _ _ _).symm
      _ = mean w a * mean w b := (mul_sum _ _ _).symm
  have k3 : ∑ z, w z • (mean w a * mean w b) = mean w a * mean w b := by
    rw [← sum_smul, h1, one_smul]
  have k4 : ∀ z, w z • ((a z - mean w a) * (b z - mean w b)) = w z • (a z * b z) -
      w z • (a z * mean w b) - w z • (mean w a * b z) + w z • (mean w a * mean w b) := by
    intro z
    rw [← smul_sub, ← smul_sub, ← smul_add]
    congr 1
    noncomm_ring
  rw [sum_congr rfl fun z _ ↦ k4 z, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, k1, k2, k3]
  change mean w (fun z ↦ a z * b z) - mean w a * mean w b =
    mean w (fun z ↦ a z * b z) - mean w a * mean w b - mean w a * mean w b + mean w a * mean w b
  abel

theorem norm_mean_mul_sub_le (h0 : ∀ z, 0 ≤ w z) (h1 : ∑ z, w z = 1) (a b : B → ℍ) :
    ‖mean w (fun z ↦ a z * b z) - mean w a * mean w b‖ ≤ (dev w a + dev w b) / 2 := by
  have e : (dev w a + dev w b) / 2 =
      ∑ z, w z * ((‖a z - mean w a‖ ^ 2 + ‖b z - mean w b‖ ^ 2) / 2) := by
    rw [dev, dev, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun z _ ↦ by ring
  rw [mean_mul_sub h1, e]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h0 z), norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (h0 z)
  have := sq_nonneg (‖a z - mean w a‖ - ‖b z - mean w b‖)
  linarith

/-- The product of two bounded functions is as near to a constant as its factors. -/
theorem dev_mul_le (h0 : ∀ z, 0 ≤ w z) (h1 : ∑ z, w z = 1) {a b : B → ℍ} {C : ℝ}
    (ha : ∀ z, ‖a z‖ ≤ C) (hb : ∀ z, ‖b z‖ ≤ C) :
    dev w (fun z ↦ a z * b z) ≤ 2 * C ^ 2 * (dev w a + dev w b) := by
  have hA := norm_mean_le h0 h1 ha
  have e : 2 * C ^ 2 * (dev w a + dev w b) =
      ∑ z, w z * (2 * C ^ 2 * (‖a z - mean w a‖ ^ 2 + ‖b z - mean w b‖ ^ 2)) := by
    rw [dev, dev, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun z _ ↦ by ring
  rw [e]
  refine (dev_le h1 _ (mean w a * mean w b)).trans
    (sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ (h0 z))
  have e1 : a z * b z - mean w a * mean w b =
      (a z - mean w a) * b z + mean w a * (b z - mean w b) := by noncomm_ring
  have h2 : ‖a z * b z - mean w a * mean w b‖ ≤
      C * (‖a z - mean w a‖ + ‖b z - mean w b‖) := by
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have t1 := mul_le_mul_of_nonneg_left (hb z) (norm_nonneg (a z - mean w a))
    have t2 := mul_le_mul_of_nonneg_right hA (norm_nonneg (b z - mean w b))
    linarith
  have h3 : (‖a z - mean w a‖ + ‖b z - mean w b‖) ^ 2 ≤
      2 * (‖a z - mean w a‖ ^ 2 + ‖b z - mean w b‖ ^ 2) := by
    have := sq_nonneg (‖a z - mean w a‖ - ‖b z - mean w b‖)
    linarith
  calc ‖a z * b z - mean w a * mean w b‖ ^ 2 ≤
        (C * (‖a z - mean w a‖ + ‖b z - mean w b‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = C ^ 2 * (‖a z - mean w a‖ + ‖b z - mean w b‖) ^ 2 := mul_pow _ _ _
    _ ≤ C ^ 2 * (2 * (‖a z - mean w a‖ ^ 2 + ‖b z - mean w b‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg C)
    _ = _ := by ring

/-- **THE MEAN OF THE PRODUCTS ROUND A PLAQUETTE** against the product of the four means. -/
theorem norm_mean_four_le (h0 : ∀ z, 0 ≤ w z) (h1 : ∑ z, w z = 1) {a b c d : B → ℍ}
    (ha : ∀ z, ‖a z‖ ≤ 9) (hb : ∀ z, ‖b z‖ ≤ 9) (hc : ∀ z, ‖c z‖ ≤ 9) (hd : ∀ z, ‖d z‖ ≤ 9) :
    ‖mean w (fun z ↦ a z * b z * star (c z * d z)) -
      mean w a * mean w b * star (mean w c * mean w d)‖ ≤
        122 * (dev w a + dev w b + dev w c + dev w d) := by
  have a0 := dev_nonneg h0 a
  have b0 := dev_nonneg h0 b
  have c0 := dev_nonneg h0 c
  have d0 := dev_nonneg h0 d
  have k1 := norm_mean_mul_sub_le h0 h1 (fun z ↦ a z * b z) (fun z ↦ star (c z * d z))
  rw [dev_star (fun z ↦ c z * d z), ← star_mean (fun z ↦ c z * d z)] at k1
  have k2 := dev_mul_le h0 h1 ha hb
  have k3 := dev_mul_le h0 h1 hc hd
  have k4 := norm_mean_mul_sub_le h0 h1 a b
  have k5 := norm_mean_mul_sub_le h0 h1 c d
  set P : ℍ := mean w fun z ↦ a z * b z with hP
  set Q : ℍ := mean w fun z ↦ c z * d z with hQ
  have hQ2 : ‖Q‖ ≤ 81 := norm_mean_le h0 h1 fun z ↦ by
    rw [norm_mul]
    have := mul_le_mul (hc z) (hd z) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 9)
    linarith
  have hAB : ‖mean w a * mean w b‖ ≤ 81 := by
    rw [norm_mul]
    have := mul_le_mul (norm_mean_le h0 h1 ha) (norm_mean_le h0 h1 hb) (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 9)
    linarith
  have k6 : ‖P * star Q - mean w a * mean w b * star (mean w c * mean w d)‖ ≤
      81 / 2 * (dev w a + dev w b) + 81 / 2 * (dev w c + dev w d) := by
    have e : P * star Q - mean w a * mean w b * star (mean w c * mean w d) =
        (P - mean w a * mean w b) * star Q +
          mean w a * mean w b * star (Q - mean w c * mean w d) := by
      rw [star_sub]
      noncomm_ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul (mean w a * mean w b), norm_star, norm_star]
    have t1 := mul_le_mul k4 hQ2 (norm_nonneg _) (by linarith)
    have t2 := mul_le_mul hAB k5 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 81)
    linarith
  have t := norm_sub_le_norm_sub_add_norm_sub (mean w fun z ↦ a z * b z * star (c z * d z))
    (P * star Q) (mean w a * mean w b * star (mean w c * mean w d))
  linarith

/-- **THE MEAN OF QUATERNIONS NEAR POSITIVE NUMBERS** `r`, with errors in proportion `s`: it is as
    near to the mean of the numbers as the mean of the proportions says, up to squares. -/
theorem norm_mean_sub_real_le (h0 : ∀ z, 0 ≤ w z) (h1 : ∑ z, w z = 1) {g : B → ℍ} {r s : B → ℝ}
    (h : ∀ z, ‖g z - r z • (1 : ℍ)‖ ≤ r z * s z) :
    ‖mean w g - (∑ z, w z * r z) • (1 : ℍ)‖ ≤ (∑ z, w z * r z) * (∑ z, w z * s z) +
      (∑ z, w z * (r z - 1) ^ 2 + ∑ z, w z * s z ^ 2) / 2 := by
  set R : ℝ := ∑ z, w z * r z with hR
  have e : mean w g - R • (1 : ℍ) = ∑ z, w z • (g z - r z • (1 : ℍ)) := by
    rw [hR, sum_smul, mean, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ ↦ by rw [smul_sub, smul_smul]
  have h2 : ‖mean w g - R • (1 : ℍ)‖ ≤ ∑ z, w z * (r z * s z) := by
    rw [e]
    refine (norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h0 z)]
    exact mul_le_mul_of_nonneg_left (h z) (h0 z)
  have h3 : ∀ z, w z * (r z * s z) ≤ R * (w z * s z) + (w z * (r z - 1) ^ 2 -
      2 * (R - 1) * (w z * r z) + (2 * (R - 1) + (R - 1) ^ 2) * w z + w z * s z ^ 2) / 2 := by
    intro z
    have k := mul_nonneg (h0 z) (sq_nonneg (r z - R - s z))
    linarith
  have h4 : ∑ z, (R * (w z * s z) + (w z * (r z - 1) ^ 2 - 2 * (R - 1) * (w z * r z) +
      (2 * (R - 1) + (R - 1) ^ 2) * w z + w z * s z ^ 2) / 2) = R * (∑ z, w z * s z) +
        (∑ z, w z * (r z - 1) ^ 2 - 2 * (R - 1) * R + (2 * (R - 1) + (R - 1) ^ 2) * 1 +
          ∑ z, w z * s z ^ 2) / 2 := by
    rw [sum_add_distrib, ← mul_sum, ← sum_div, sum_add_distrib, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, h1, ← hR]
  have h5 := sum_le_sum fun z (_ : z ∈ (univ : Finset B)) ↦ h3 z
  rw [h4] at h5
  have h6 := sq_nonneg (R - 1)
  linarith

end Mean

/-! ## Section 2. The direction of a quaternion near a positive number -/

theorem direction_algebra {n R c s : ℝ} (hR : 0 < R) (hn : 0 < n) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    (hc1 : c ≤ 1) (h : n ^ 2 - 2 * (R * (n * c)) + R ^ 2 ≤ R ^ 2 * s ^ 2) :
    2 - 2 * c ≤ (s * (1 + s)) ^ 2 := by
  have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith
  have h1 : R ^ 2 * (1 - c ^ 2) ≤ R ^ 2 * s ^ 2 := by nlinarith [sq_nonneg (n - R * c)]
  have h2 : 1 - c ^ 2 ≤ s ^ 2 := le_of_mul_le_mul_left h1 (by positivity)
  have hc0 : 0 < c := by
    by_contra hc
    have hc' : c ≤ 0 := not_lt.mp hc
    have k1 : R * (n * c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hR.le (mul_nonpos_of_nonneg_of_nonpos hn.le hc')
    have k2 : 0 < R ^ 2 := by positivity
    nlinarith [sq_nonneg n]
  have h3 : 2 - s ^ 2 ≤ 1 + c := by nlinarith
  have h4 : (1 - c) * (2 - s ^ 2) ≤ s ^ 2 :=
    (mul_le_mul_of_nonneg_left h3 (by linarith)).trans (by linarith [h2])
  have h5 : 1 - c ≤ s ^ 2 := by nlinarith
  have h6 : s ^ 2 * (1 - c) ≤ s ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_left h5 (sq_nonneg s)
  have h7 : 0 ≤ s ^ 3 := by positivity
  nlinarith

/-- **THE DIRECTION OF A QUATERNION NEAR A POSITIVE NUMBER.** -/
theorem norm_direction_sub_one_le {X : ℍ} {R s : ℝ} (hR : 0 < R) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    (h : ‖X - R • (1 : ℍ)‖ ≤ R * s) : X ≠ 0 ∧ ‖‖X‖⁻¹ • X - 1‖ ≤ s * (1 + s) := by
  have h11 : ‖(1 : ℍ)‖ = 1 := norm_one
  have hX : X ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_smul, h11, mul_one, Real.norm_eq_abs, abs_of_pos hR] at h
    have := mul_le_mul_of_nonneg_left hs hR.le
    linarith
  have hn : 0 < ‖X‖ := norm_pos_iff.mpr hX
  refine ⟨hX, le_of_sq_le_sq ?_ (by positivity)⟩
  set c : ℝ := ‖X‖⁻¹ * inner ℝ X (1 : ℍ) with hc
  have hcn : inner ℝ X (1 : ℍ) = ‖X‖ * c := by
    rw [hc, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  have hc1 : c ≤ 1 := by
    rw [hc, inv_mul_le_iff₀ hn]
    exact (real_inner_le_norm _ _).trans_eq (by rw [h11])
  have e1 : ‖X - R • (1 : ℍ)‖ ^ 2 = ‖X‖ ^ 2 - 2 * (R * (‖X‖ * c)) + R ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hcn, norm_smul, h11, mul_one, Real.norm_eq_abs,
      sq_abs]
  have e2 : ‖‖X‖⁻¹ • X - 1‖ ^ 2 = 2 - 2 * c := by
    rw [norm_sub_sq_real, real_inner_smul_left, ← hc, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hn.ne', h11]
    ring
  have h2 : ‖X - R • (1 : ℍ)‖ ^ 2 ≤ R ^ 2 * s ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [e1] at h2
  rw [e2]
  exact direction_algebra hR hn hs0 hs hc1 h2

/-! ## Section 3. The product round a coarse plaquette at one place of the cube -/

variable {L : ℕ} {Nc : Fin 4 → ℕ}
local notation "Ω" => (Link4D (fine L Nc) → G)

theorem avg_eq_mean (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) (y : Site4D Nc) (ν : Fin 4) :
    avg U φ y ν = mean (wt L) (term U φ y ν) := rfl

theorem norm_term (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) (y : Site4D Nc) (ν : Fin 4)
    (z : Bx (2 * L)) : ‖term U φ y ν z‖ = ‖φ y z‖ * ‖φ (y + unitStep ν) z‖ := by
  rw [term, norm_mul, norm_mul, norm_star, norm_line, one_mul]

variable [∀ i, NeZero (Nc i)] [NeZero L]

omit [NeZero L] in
theorem run_ahead (U : Ω) (y : Site4D Nc) (ν : Fin 4) (v : Fin 4 → ℤ) (μ : Fin 4) (n : ℕ) :
    run (fld U (y + unitStep ν)) v μ n = run (fld U y) (up v ν L) μ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, run_succ, ih, fld_step, up_comm]

/-- The plaquettes on the square of the side `L` that starts at a place of the cube, added up. -/
def flux (U : Ω) (y : Site4D Nc) (i j : Fin 4) (z : Bx (2 * L)) : ℝ :=
  ∑ t ∈ range L, ∑ s ∈ range L, defect (fld U y) (up (up (pt z) j t) i s) i j

omit [NeZero L] in
/-- **THE SQUARES OF THE SIDE `L`** are as near to the unit as their plaquettes say. -/
theorem norm_square_le (U : Ω) (y : Site4D Nc) (i j : Fin 4) (z : Bx (2 * L)) :
    ‖line U y i z * line U (y + unitStep i) j z - line U y j z * line U (y + unitStep j) i z‖ ≤
      flux U y i j z := by
  have h := norm_rect_le_sum (unit_fld U y) (pt z) j i L L
  rw [line, line, line, line, run_ahead, run_ahead]
  exact h

theorem loop_algebra (p q r t l₁ l₂ l₃ l₄ : ℍ) :
    star p * (l₁ * q) * (star q * (l₂ * t)) * star (star p * (l₃ * r) * (star r * (l₄ * t))) =
      (‖q‖ ^ 2 * ‖r‖ ^ 2 * ‖t‖ ^ 2) • (star p * (l₁ * l₂ * star (l₃ * l₄)) * p) := by
  calc star p * (l₁ * q) * (star q * (l₂ * t)) * star (star p * (l₃ * r) * (star r * (l₄ * t))) =
        star p * l₁ * (q * star q) * l₂ * (t * star t) * star l₄ * (r * star r) * star l₃ * p := by
          simp only [star_mul, star_star, mul_assoc]
    _ = _ := by
        rw [mul_star_self' q, mul_star_self' t, mul_star_self' r]
        simp only [mul_smul_comm, smul_mul_assoc, mul_one, smul_smul, star_mul, mul_assoc]
        congr 1
        ring

/-- The product of the four summands round a coarse plaquette is a positive number up to the square
    of the side `L`, in proportion. -/
theorem norm_loop_sub_le {p q r t l₁ l₂ l₃ l₄ : ℍ} (h₁ : ‖l₃‖ = 1) (h₂ : ‖l₄‖ = 1) {s : ℝ}
    (h : ‖l₁ * l₂ - l₃ * l₄‖ ≤ s) :
    ‖star p * (l₁ * q) * (star q * (l₂ * t)) * star (star p * (l₃ * r) * (star r * (l₄ * t))) -
      (‖q‖ ^ 2 * ‖r‖ ^ 2 * ‖t‖ ^ 2 * ‖p‖ ^ 2) • (1 : ℍ)‖ ≤
        ‖q‖ ^ 2 * ‖r‖ ^ 2 * ‖t‖ ^ 2 * ‖p‖ ^ 2 * s := by
  have h3 : ‖l₃ * l₄‖ = 1 := by rw [norm_mul, h₁, h₂, one_mul]
  have h4 : l₃ * l₄ * star (l₃ * l₄) = 1 := by
    rw [mul_star_self', h3]
    simp
  have e1 : star p * (l₁ * l₂ * star (l₃ * l₄)) * p =
      ‖p‖ ^ 2 • (1 : ℍ) + star p * ((l₁ * l₂ - l₃ * l₄) * star (l₃ * l₄)) * p := by
    rw [sub_mul, h4, mul_sub, sub_mul, mul_one, star_mul_self']
    abel
  rw [loop_algebra, e1, smul_add, smul_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), norm_mul, norm_mul, norm_mul, norm_star, norm_star, h3, mul_one]
  have h5 : 0 ≤ ‖q‖ ^ 2 * ‖r‖ ^ 2 * ‖t‖ ^ 2 * ‖p‖ ^ 2 := by positivity
  calc ‖q‖ ^ 2 * ‖r‖ ^ 2 * ‖t‖ ^ 2 * (‖p‖ * ‖l₁ * l₂ - l₃ * l₄‖ * ‖p‖) =
        ‖q‖ ^ 2 * ‖r‖ ^ 2 * ‖t‖ ^ 2 * ‖p‖ ^ 2 * ‖l₁ * l₂ - l₃ * l₄‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h h5

/-- The unit quaternion of an average. -/
def unitAvg (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) (y : Site4D Nc) (ν : Fin 4) : ℍ :=
  ‖avg U φ y ν‖⁻¹ • avg U φ y ν

theorem unit_loop {A B C D : ℍ} (hC : C ≠ 0) (hD : D ≠ 0) :
    ‖(‖A‖⁻¹ • A) * (‖B‖⁻¹ • B) - (‖C‖⁻¹ • C) * (‖D‖⁻¹ • D)‖ =
      ‖‖A * B * star (C * D)‖⁻¹ • (A * B * star (C * D)) - 1‖ := by
  have h1 : ∀ {X : ℍ}, X ≠ 0 → ‖‖X‖⁻¹ • X‖ = 1 := fun {X} h ↦ by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  set v : ℍ := (‖C‖⁻¹ • C) * (‖D‖⁻¹ • D) with hv
  have hv1 : ‖v‖ = 1 := by rw [hv, norm_mul, h1 hC, h1 hD, one_mul]
  have h2 : v * star v = 1 := by
    rw [mul_star_self', hv1]
    simp
  have e1 : ‖A * B * star (C * D)‖⁻¹ • (A * B * star (C * D)) =
      (‖A‖⁻¹ • A) * (‖B‖⁻¹ • B) * star v := by
    rw [hv, norm_mul, norm_mul, norm_star, norm_mul, star_mul, star_mul, Quaternion.star_smul,
      Quaternion.star_smul]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv, mul_assoc]
    congr 1
    ring
  rw [e1, ← h2, ← sub_mul, norm_mul, norm_star, hv1, mul_one]

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
  (up UnitField defect defect_nonneg run run_zero run_succ norm_run)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D (Field4 up_comm up_apply)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D
open Aperanton.ForcesOfTheNoisesOfAFramedStepLaidOnTheLinesOfItsAverages4D

local notation "G" => SU2Group
local notation "wt" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.wt
local notation "tilt" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.tilt
local notation "sweep" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.sweep

/-! ## Section 4. How far the summands of an average are from their mean -/

variable {L : ℕ} [NeZero L]

theorem inv_four_mul_sq : 1 / (L : ℝ) ^ 4 * (L : ℝ) ^ 2 = 1 / (L : ℝ) ^ 2 := by
  have hL : (L : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast NeZero.ne L)
  rw [show (L : ℝ) ^ 4 = (L : ℝ) ^ 2 * (L : ℝ) ^ 2 by ring, ← one_div_mul_one_div, mul_assoc,
    one_div_mul_cancel hL, mul_one]

/-- The square distance of a function on the cube from its weighted mean, by its steps. -/
theorem dev_le_steps (g : Bx (2 * L) → ℍ) :
    dev (wt L) g ≤ 16 / (L : ℝ) ^ 2 * ∑ p : Bx (2 * L) × Fin 4,
      ‖g ((boxNet (2 * L)).tgt p) - g ((boxNet (2 * L)).src p)‖ ^ 2 := by
  have hL : 0 < L := NeZero.pos L
  have hne : Nonempty (Bx (2 * L)) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hcard : (0 : ℝ) < Fintype.card (Bx (2 * L)) := by exact_mod_cast Fintype.card_pos
  have h3 := sum_sq_pairs_le g
  set S : ℝ := ∑ p : Bx (2 * L) × Fin 4,
    ‖g ((boxNet (2 * L)).tgt p) - g ((boxNet (2 * L)).src p)‖ ^ 2 with hS
  have h1 : (Fintype.card (Bx (2 * L)) : ℝ) * dev (wt L) g ≤
      ∑ c : Bx (2 * L), ∑ z : Bx (2 * L), wt L z * ‖g z - g c‖ ^ 2 := by
    calc (Fintype.card (Bx (2 * L)) : ℝ) * dev (wt L) g = ∑ _c : Bx (2 * L), dev (wt L) g := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun c _ ↦ dev_le (sum_wt hL) g (g c)
  have h2 : ∑ c : Bx (2 * L), ∑ z : Bx (2 * L), wt L z * ‖g z - g c‖ ^ 2 ≤
      1 / (L : ℝ) ^ 4 * ∑ z : Bx (2 * L), ∑ c : Bx (2 * L), ‖g z - g c‖ ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun z _ ↦ ?_
    rw [mul_sum]
    exact sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right (wt_le hL z) (sq_nonneg _)
  have h4 : 1 / (L : ℝ) ^ 4 * ((Fintype.card (Bx (2 * L)) : ℝ) *
      (4 * ((2 * L : ℕ) : ℝ) ^ 2 * S)) =
        (Fintype.card (Bx (2 * L)) : ℝ) * (16 / (L : ℝ) ^ 2 * S) := by
    calc 1 / (L : ℝ) ^ 4 * ((Fintype.card (Bx (2 * L)) : ℝ) * (4 * ((2 * L : ℕ) : ℝ) ^ 2 * S)) =
          (Fintype.card (Bx (2 * L)) : ℝ) * (16 * S) * (1 / (L : ℝ) ^ 4 * (L : ℝ) ^ 2) := by
          push_cast
          ring
      _ = _ := by
          rw [inv_four_mul_sq]
          ring
  refine le_of_mul_le_mul_left (h1.trans (h2.trans ?_)) hcard
  rw [← h4]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

theorem step_algebra {a a' x x' v v' l l' : ℍ} (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (hl : ‖l‖ = 1)
    {C e₁ e₂ s : ℝ} (hx : ‖x‖ ≤ C) (hx' : ‖x'‖ ≤ C) (hv' : ‖v'‖ ≤ C)
    (h1 : ‖a * x' - x‖ ≤ e₁) (h2 : ‖a' * v' - v‖ ≤ e₂) (h3 : ‖l * a' - a * l'‖ ≤ s) :
    ‖star x' * (l' * v') - star x * (l * v)‖ ≤ C * e₁ + C * e₂ + C ^ 2 * s := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hx
  have he : 0 ≤ e₁ := (norm_nonneg _).trans h1
  have hs : 0 ≤ s := (norm_nonneg _).trans h3
  have ha1 : star a * a = 1 := star_mul_self_one ha
  have e1 : star x' * (l' * v') - star x * (l * v) =
      star (a * x' - x) * (l * (a' * v')) + star x * (l * (a' * v' - v)) -
        star (a * x') * ((l * a' - a * l') * v') := by
    have e2 : star x' * (l' * v') = star (a * x') * (a * l' * v') := by
      calc star x' * (l' * v') = star x' * (star a * a) * (l' * v') := by rw [ha1, mul_one]
        _ = _ := by simp only [star_mul, mul_assoc]
    rw [e2, star_sub]
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  rw [e1]
  have t1 : ‖star (a * x' - x) * (l * (a' * v'))‖ ≤ e₁ * C := by
    rw [norm_mul, norm_star, norm_mul, norm_mul, hl, ha', one_mul, one_mul]
    exact mul_le_mul h1 hv' (norm_nonneg _) he
  have t2 : ‖star x * (l * (a' * v' - v))‖ ≤ C * e₂ := by
    rw [norm_mul, norm_star, norm_mul, hl, one_mul]
    exact mul_le_mul hx h2 (norm_nonneg _) hC
  have t3 : ‖star (a * x') * ((l * a' - a * l') * v')‖ ≤ C * (s * C) := by
    rw [norm_mul, norm_star, norm_mul, ha, one_mul, norm_mul]
    exact mul_le_mul hx' (mul_le_mul h3 hv' (norm_nonneg _) hs)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hC
  have t4 := norm_sub_le (star (a * x' - x) * (l * (a' * v')) + star x * (l * (a' * v' - v)))
    (star (a * x') * ((l * a' - a * l') * v'))
  have t5 := norm_add_le (star (a * x' - x) * (l * (a' * v'))) (star x * (l * (a' * v' - v)))
  linarith

variable {Nc : Fin 4 → ℕ} [∀ i, NeZero (Nc i)]
local notation "Λ" => Site4D (fine L Nc)
local notation "Ω" => (Link4D (fine L Nc) → G)
variable {k : ℕ} {U : Link4D (fine L Nc) → G} {φ : Site4D Nc → Bx (2 * L) → ℍ}

omit [NeZero L] in
/-- One step of a summand of an average along the cube. -/
theorem norm_term_step_le (h3 : ∀ y z, ‖φ y z‖ ≤ 3) (y : Site4D Nc) (ν : Fin 4)
    (p : Bx (2 * L) × Fin 4) :
    ‖term U φ y ν ((boxNet (2 * L)).tgt p) - term U φ y ν ((boxNet (2 * L)).src p)‖ ≤
      3 * ‖dl (boxNet (2 * L)) (quats U y) (φ y) p‖ +
        3 * ‖dl (boxNet (2 * L)) (quats U (y + unitStep ν)) (φ (y + unitStep ν)) p‖ +
          9 * sweep U y ν p := by
  obtain ⟨z, μ⟩ := p
  by_cases hz : (z μ).val + 1 < 2 * L
  · have k := step_algebra (norm_quats U y (z, μ)) (norm_quats U (y + unitStep ν) (z, μ))
      (norm_line U y ν z) (h3 y z) (h3 y ((boxNet (2 * L)).tgt (z, μ)))
      (h3 (y + unitStep ν) ((boxNet (2 * L)).tgt (z, μ)))
      (e₁ := ‖dl (boxNet (2 * L)) (quats U y) (φ y) (z, μ)‖)
      (e₂ := ‖dl (boxNet (2 * L)) (quats U (y + unitStep ν)) (φ (y + unitStep ν)) (z, μ)‖)
      (v := φ (y + unitStep ν) z) le_rfl le_rfl (norm_line_sub_le U y ν hz)
    refine le_trans k (le_of_eq ?_)
    ring
  · have e1 : (boxNet (2 * L)).tgt (z, μ) = z := tgt_last hz
    have e2 : (boxNet (2 * L)).src (z, μ) = z := rfl
    have h4 := sweep_nonneg U y ν (z, μ)
    rw [e1, e2, sub_self, norm_zero]
    positivity

/-- **THE SUMMANDS OF AN AVERAGE** are as near to their mean, in weighted squares, as what is near
    the coarse link says. No power of the side enters. -/
theorem dev_term_le (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ) (y : Site4D Nc)
    (ν : Fin 4) : dev (wt L) (term U φ y ν) ≤ 216 * load U y ν := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have ht := fun y ↦ tame_of_low hk hU (hF y)
  have h1 := (ht y).energy
  have h2 := (ht (y + unitStep ν)).energy
  have h3 := sum_sq_sweep_le U y ν
  have h4 := sq_mul_load U y ν
  have h5 : ∑ p, ‖term U φ y ν ((boxNet (2 * L)).tgt p) -
      term U φ y ν ((boxNet (2 * L)).src p)‖ ^ 2 ≤
        27 * en (boxNet (2 * L)) (quats U y) (φ y) +
          27 * en (boxNet (2 * L)) (quats U (y + unitStep ν)) (φ (y + unitStep ν)) +
            243 * ∑ p, sweep U y ν p ^ 2 := by
    rw [en, en, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun p _ ↦ ?_
    have k := norm_term_step_le (U := U) (fun y z ↦ (ht y).three z) y ν p
    set a := ‖dl (boxNet (2 * L)) (quats U y) (φ y) p‖
    set b := ‖dl (boxNet (2 * L)) (quats U (y + unitStep ν)) (φ (y + unitStep ν)) p‖
    set c := sweep U y ν p
    refine (pow_le_pow_left₀ (norm_nonneg _) k 2).trans ?_
    linarith [sq_nonneg (a - b), sq_nonneg (a - 3 * c), sq_nonneg (b - 3 * c)]
  have h6 : ∑ p, ‖term U φ y ν ((boxNet (2 * L)).tgt p) -
      term U φ y ν ((boxNet (2 * L)).src p)‖ ^ 2 ≤ 27 / 2 * ((L : ℝ) ^ 2 * load U y ν) := by
    rw [h4]
    linarith
  calc dev (wt L) (term U φ y ν) ≤ 16 / (L : ℝ) ^ 2 * (27 / 2 * ((L : ℝ) ^ 2 * load U y ν)) :=
        (dev_le_steps _).trans (mul_le_mul_of_nonneg_left h6 (by positivity))
    _ = 216 * load U y ν * (1 / (L : ℝ) ^ 2 * (L : ℝ) ^ 2) := by ring
    _ = 216 * load U y ν := by rw [one_div_mul_cancel (by positivity), mul_one]

omit [∀ i, NeZero (Nc i)] in
/-- **THE SIZE OF A FRAME** in weighted squares: its mean square over the cube is exactly one, so
    its steps alone say how far its square is from one. -/
theorem sum_wt_size_le {y : Site4D Nc} {χ : Bx (2 * L) → ℍ} (h : Tame U y χ) :
    ∑ z, wt L z * (‖χ z‖ ^ 2 - 1) ^ 2 ≤ 96768 * near U y := by
  have hL : 0 < L := NeZero.pos L
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hcard : (Fintype.card (Bx (2 * L)) : ℝ) = 16 * (L : ℝ) ^ 4 := by
    rw [card_box]
    push_cast
    ring
  have hc0 : (0 : ℝ) < Fintype.card (Bx (2 * L)) := by
    rw [hcard]
    positivity
  set ρ : Bx (2 * L) → ℝ := fun z ↦ ‖χ z‖ ^ 2 - 1 with hρ
  set N : ℝ := (Fintype.card (Bx (2 * L)) : ℝ) with hN
  have h0 : ∑ z, ρ z = 0 := by
    have k1 : ∑ z, ‖χ z‖ ^ 2 = 16 * (L : ℝ) ^ 4 := h.size
    rw [hρ, sum_sub_distrib, k1, sum_const, card_univ, nsmul_eq_mul, mul_one, ← hN, hcard, sub_self]
  have h1 : ∑ z, ∑ z', (ρ z - ρ z') ^ 2 = 2 * N * ∑ z, ρ z ^ 2 := by
    have k1 : ∀ z, ∑ z', (ρ z - ρ z') ^ 2 = N * ρ z ^ 2 + ∑ z', ρ z' ^ 2 := by
      intro z
      calc ∑ z', (ρ z - ρ z') ^ 2 = ∑ z', (ρ z ^ 2 - 2 * ρ z * ρ z' + ρ z' ^ 2) :=
            sum_congr rfl fun z' _ ↦ by ring
        _ = N * ρ z ^ 2 - 2 * ρ z * 0 + ∑ z', ρ z' ^ 2 := by
            rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, h0]
        _ = _ := by ring
    rw [sum_congr rfl fun z _ ↦ k1 z, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul]
    ring
  have h2 := sum_sq_pairs_le ρ
  have h3 : ∑ p : Bx (2 * L) × Fin 4,
      ‖ρ ((boxNet (2 * L)).tgt p) - ρ ((boxNet (2 * L)).src p)‖ ^ 2 ≤
        36 * en (boxNet (2 * L)) (quats U y) χ := by
    rw [en, mul_sum]
    refine sum_le_sum fun p _ ↦ ?_
    have k1 := abs_norm_step_le (norm_quats U y) χ p
    have k2 := h.three ((boxNet (2 * L)).tgt p)
    have k3 := h.three ((boxNet (2 * L)).src p)
    have k4 := norm_nonneg (χ ((boxNet (2 * L)).tgt p))
    have k5 := norm_nonneg (χ ((boxNet (2 * L)).src p))
    set a := ‖χ ((boxNet (2 * L)).tgt p)‖
    set b := ‖χ ((boxNet (2 * L)).src p)‖
    have k6 : ρ ((boxNet (2 * L)).tgt p) - ρ ((boxNet (2 * L)).src p) = (a - b) * (a + b) := by
      change a ^ 2 - 1 - (b ^ 2 - 1) = (a - b) * (a + b)
      ring
    have k7 : (a - b) ^ 2 ≤ ‖dl (boxNet (2 * L)) (quats U y) χ p‖ ^ 2 := by
      rw [← sq_abs (a - b)]
      exact pow_le_pow_left₀ (abs_nonneg _) k1 2
    have k8 : (a + b) ^ 2 ≤ 6 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [k6, Real.norm_eq_abs, sq_abs, mul_pow]
    calc (a - b) ^ 2 * (a + b) ^ 2 ≤ ‖dl (boxNet (2 * L)) (quats U y) χ p‖ ^ 2 * 6 ^ 2 :=
          mul_le_mul k7 k8 (sq_nonneg _) (sq_nonneg _)
      _ = 36 * ‖dl (boxNet (2 * L)) (quats U y) χ p‖ ^ 2 := by ring
  have h4 : ∑ z, ρ z ^ 2 ≤ 96768 * (L : ℝ) ^ 4 * near U y := by
    have k1 : ∑ z, ∑ z', ‖ρ z - ρ z'‖ ^ 2 = 2 * N * ∑ z, ρ z ^ 2 := by
      rw [← h1]
      exact sum_congr rfl fun z _ ↦ sum_congr rfl fun z' _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [k1] at h2
    have k2 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h.energy
      (by norm_num : (0 : ℝ) ≤ 36))) (by positivity : 0 ≤ 4 * ((2 * L : ℕ) : ℝ) ^ 2)
    have k3 := h2.trans (mul_le_mul_of_nonneg_left k2 hc0.le)
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * N)
    refine k3.trans (le_of_eq ?_)
    push_cast
    ring
  calc ∑ z, wt L z * (‖χ z‖ ^ 2 - 1) ^ 2 ≤ ∑ z, 1 / (L : ℝ) ^ 4 * ρ z ^ 2 :=
        sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (wt_le hL z) (sq_nonneg _)
    _ = 1 / (L : ℝ) ^ 4 * ∑ z, ρ z ^ 2 := by rw [mul_sum]
    _ ≤ 1 / (L : ℝ) ^ 4 * (96768 * (L : ℝ) ^ 4 * near U y) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 96768 * near U y * (1 / (L : ℝ) ^ 4 * (L : ℝ) ^ 4) := by ring
    _ = 96768 * near U y := by rw [one_div_mul_cancel (by positivity), mul_one]

theorem four_sub_one_sq_le {a b c d : ℝ} (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) (hb : b ≤ 9)
    (hc : c ≤ 9) (hd : d ≤ 9) :
    (a * b * c * d - 1) ^ 2 ≤
      2125764 * ((a - 1) ^ 2 + (b - 1) ^ 2 + (c - 1) ^ 2 + (d - 1) ^ 2) := by
  have k1 : c * d ≤ 81 := by
    have := mul_le_mul hc hd hd0 (by norm_num : (0 : ℝ) ≤ 9)
    linarith
  have k2 : b * (c * d) ≤ 729 := by
    have := mul_le_mul hb k1 (mul_nonneg hc0 hd0) (by norm_num : (0 : ℝ) ≤ 9)
    linarith
  have q1 := pow_le_pow_left₀ (mul_nonneg hb0 (mul_nonneg hc0 hd0)) k2 2
  have q2 := pow_le_pow_left₀ (mul_nonneg hc0 hd0) k1 2
  have q3 := pow_le_pow_left₀ hd0 hd 2
  set u := b * (c * d) with hu
  set v := c * d with hv
  have e : a * b * c * d - 1 = (a - 1) * u + (b - 1) * v + (c - 1) * d + (d - 1) * 1 := by
    rw [hu, hv]
    ring
  have h1 : ((a - 1) * u + (b - 1) * v + (c - 1) * d + (d - 1) * 1) ^ 2 ≤
      ((a - 1) ^ 2 + (b - 1) ^ 2 + (c - 1) ^ 2 + (d - 1) ^ 2) * (u ^ 2 + v ^ 2 + d ^ 2 + 1) := by
    linarith [sq_nonneg ((a - 1) * v - (b - 1) * u), sq_nonneg ((a - 1) * d - (c - 1) * u),
      sq_nonneg ((a - 1) * 1 - (d - 1) * u), sq_nonneg ((b - 1) * d - (c - 1) * v),
      sq_nonneg ((b - 1) * 1 - (d - 1) * v), sq_nonneg ((c - 1) * 1 - (d - 1) * d)]
  have h2 : u ^ 2 + v ^ 2 + d ^ 2 + 1 ≤ 2125764 := by linarith
  rw [e]
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (mul_comm _ _)))

/-! ## Section 5. The plaquettes of the unit quaternions of the averages -/

/-- What is near the four coarse links round a coarse plaquette. -/
def rim (U : Ω) (y : Site4D Nc) (i j : Fin 4) : ℝ :=
  load U y i + load U (y + unitStep i) j + load U y j + load U (y + unitStep j) i

/-- The plaquettes on the squares of the side `L` over the cube, in the mean. -/
def patch (U : Ω) (y : Site4D Nc) (i j : Fin 4) : ℝ := ∑ z : Bx (2 * L), wt L z * flux U y i j z

/-- The squares of the plaquettes on the squares of the side `L` over the cube, in the mean. -/
def patch2 (U : Ω) (y : Site4D Nc) (i j : Fin 4) : ℝ :=
  ∑ z : Bx (2 * L), wt L z * flux U y i j z ^ 2

omit [∀ (i : Fin 4), NeZero (Nc i)] in
omit [NeZero L] in
theorem rim_nonneg (U : Ω) (y : Site4D Nc) (i j : Fin 4) : 0 ≤ rim U y i j :=
  add_nonneg (add_nonneg (add_nonneg (load_nonneg U _ _) (load_nonneg U _ _)) (load_nonneg U _ _))
    (load_nonneg U _ _)

omit [NeZero L] [∀ (i : Fin 4), NeZero (Nc i)] in
theorem flux_nonneg (U : Ω) (y : Site4D Nc) (i j : Fin 4) (z : Bx (2 * L)) :
    0 ≤ flux U y i j z :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ defect_nonneg _ _ _ _

omit [NeZero L] [∀ (i : Fin 4), NeZero (Nc i)] in
theorem patch_nonneg (U : Ω) (y : Site4D Nc) (i j : Fin 4) : 0 ≤ patch U y i j :=
  sum_nonneg fun z _ ↦ mul_nonneg (wt_nonneg z) (flux_nonneg U y i j z)

omit [NeZero L] [∀ (i : Fin 4), NeZero (Nc i)] in
theorem patch2_nonneg (U : Ω) (y : Site4D Nc) (i j : Fin 4) : 0 ≤ patch2 U y i j :=
  sum_nonneg fun z _ ↦ mul_nonneg (wt_nonneg z) (sq_nonneg _)

omit [∀ (i : Fin 4), NeZero (Nc i)] in
theorem sq_patch_le (U : Ω) (y : Site4D Nc) (i j : Fin 4) :
    patch U y i j ^ 2 ≤ patch2 U y i j :=
  sq_sum_wt_le wt_nonneg (sum_wt (NeZero.pos L)) _

omit [NeZero L] [∀ (i : Fin 4), NeZero (Nc i)] in
theorem near_le_load (U : Ω) (y : Site4D Nc) (ν : Fin 4) :
    672 * near U y ≤ load U y ν ∧ 672 * near U (y + unitStep ν) ≤ load U y ν := by
  have h1 := near_nonneg U y
  have h2 := near_nonneg U (y + unitStep ν)
  have h3 := strip_nonneg U y ν
  have h4 : 0 ≤ 18 / (L : ℝ) * strip U y ν := by positivity
  unfold load
  constructor <;> linarith

/-- The number in front of the product of the four summands round a coarse plaquette. -/
def bulk (φ : Site4D Nc → Bx (2 * L) → ℍ) (y : Site4D Nc) (i j : Fin 4) (z : Bx (2 * L)) : ℝ :=
  ‖φ (y + unitStep i) z‖ ^ 2 * ‖φ (y + unitStep j) z‖ ^ 2 *
    ‖φ (y + unitStep i + unitStep j) z‖ ^ 2 * ‖φ y z‖ ^ 2

omit [∀ (i : Fin 4), NeZero (Nc i)] in
theorem sum_wt_bulk_le (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ) (y : Site4D Nc)
    (i j : Fin 4) : ∑ z, wt L z * (bulk φ y i j z - 1) ^ 2 ≤ 620000000 * rim U y i j := by
  have ht := fun y ↦ tame_of_low hk hU (hF y)
  have hn : ∀ y z, ‖φ y z‖ ^ 2 ≤ 9 := fun y z ↦ by
    have := pow_le_pow_left₀ (norm_nonneg _) ((ht y).three z) 2
    linarith
  have h1 : ∑ z, wt L z * (bulk φ y i j z - 1) ^ 2 ≤ 2125764 *
      (∑ z, wt L z * (‖φ (y + unitStep i) z‖ ^ 2 - 1) ^ 2 +
        ∑ z, wt L z * (‖φ (y + unitStep j) z‖ ^ 2 - 1) ^ 2 +
        ∑ z, wt L z * (‖φ (y + unitStep i + unitStep j) z‖ ^ 2 - 1) ^ 2 +
        ∑ z, wt L z * (‖φ y z‖ ^ 2 - 1) ^ 2) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun z _ ↦ ?_
    have := mul_le_mul_of_nonneg_left (four_sub_one_sq_le (a := ‖φ (y + unitStep i) z‖ ^ 2)
      (sq_nonneg ‖φ (y + unitStep j) z‖) (sq_nonneg ‖φ (y + unitStep i + unitStep j) z‖)
      (sq_nonneg ‖φ y z‖) (hn _ z) (hn _ z) (hn _ z)) (wt_nonneg z)
    refine this.trans (le_of_eq ?_)
    ring
  have a1 := sum_wt_size_le (ht (y + unitStep i))
  have a2 := sum_wt_size_le (ht (y + unitStep j))
  have a3 := sum_wt_size_le (ht (y + unitStep i + unitStep j))
  have a4 := sum_wt_size_le (ht y)
  have b1 := (near_le_load U y i).2
  have b2 := (near_le_load U y j).2
  have b3 := (near_le_load U (y + unitStep i) j).2
  have b4 := (near_le_load U y i).1
  have c1 := load_nonneg U y i
  have c2 := load_nonneg U (y + unitStep i) j
  have c3 := load_nonneg U y j
  have c4 := load_nonneg U (y + unitStep j) i
  unfold rim
  linarith

/-- The numbers of the next theorem. -/
theorem loop_numbers {S S2 D R r X : ℝ} (hS0 : 0 ≤ S) (hSS : S ^ 2 ≤ S2) (hr0 : 0 ≤ r)
    (hD : D ≤ 620000000 * r) (hR : (R - 1) ^ 2 ≤ D)
    (hs : 10000000000 * (r + S2) ≤ 1) (hX : X ≤ R * S + (D + S2) / 2 + 26352 * r) :
    0 < R ∧ 0 ≤ S + (S2 + 620100000 * r) ∧ S + (S2 + 620100000 * r) ≤ 1 / 2 ∧
      X ≤ R * (S + (S2 + 620100000 * r)) ∧
      (S + (S2 + 620100000 * r)) * (1 + (S + (S2 + 620100000 * r))) ≤
        S + 1000000000 * r + 5 * S2 := by
  have hS2 : 0 ≤ S2 := (sq_nonneg S).trans hSS
  have h1 : r ≤ 1 / 10000000000 := by linarith
  have h2 : S2 ≤ 1 / 10000000000 := by linarith
  have h3 : S ≤ 1 / 1000 := by
    refine le_of_sq_le_sq (hSS.trans (h2.trans ?_)) (by norm_num)
    norm_num
  have h4 : 1 / 2 ≤ R := by
    by_contra hn
    have k1 : 1 / 2 < 1 - R := by linarith [not_le.mp hn]
    have k2 : (1 / 2) ^ 2 < (1 - R) ^ 2 := pow_lt_pow_left₀ k1 (by norm_num) two_ne_zero
    have k3 : (1 - R) ^ 2 = (R - 1) ^ 2 := by ring
    rw [k3] at k2
    linarith
  set q := S2 + 620100000 * r with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 10 := by linarith
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · have k1 : (D + S2) / 2 + 26352 * r ≤ 1 / 2 * q := by linarith
    have k2 := mul_le_mul_of_nonneg_right h4 hq0
    linarith
  · have k1 : S * q ≤ 1 / 1000 * q := mul_le_mul_of_nonneg_right h3 hq0
    have k2 : q * q ≤ 1 / 10 * q := mul_le_mul_of_nonneg_right hq1 hq0
    linarith

/-- **THE PLAQUETTES OF THE UNIT QUATERNIONS OF THE AVERAGES.** The first order is the mean of the
    plaquettes on the squares of the side `L`, with the factor one; all other terms are squares. -/
theorem norm_unitAvg_loop_le (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ) (y : Site4D Nc)
    (i j : Fin 4) (hs : 10000000000 * (rim U y i j + patch2 U y i j) ≤ 1) :
    ‖unitAvg U φ y i * unitAvg U φ (y + unitStep i) j -
      unitAvg U φ y j * unitAvg U φ (y + unitStep j) i‖ ≤
        patch U y i j + 1000000000 * rim U y i j + 5 * patch2 U y i j := by
  have hL : 0 < L := NeZero.pos L
  have hwn : ∀ z : Bx (2 * L), 0 ≤ wt L z := wt_nonneg
  have hw1 : ∑ z : Bx (2 * L), wt L z = 1 := sum_wt hL
  have ht := fun y ↦ tame_of_low hk hU (hF y)
  have hne : ∀ y ν, avg U φ y ν ≠ 0 := by
    intro y ν h0
    have k := half_le_avg hk hU hF y ν
    rw [h0, norm_zero] at k
    linarith
  have hterm : ∀ y ν z, ‖term U φ y ν z‖ ≤ 9 := by
    intro y ν z
    rw [norm_term]
    have := mul_le_mul ((ht y).three z) ((ht (y + unitStep ν)).three z) (norm_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  -- the four averages round the plaquette
  have k1 := norm_mean_four_le hwn hw1 (hterm y i) (hterm (y + unitStep i) j) (hterm y j)
    (hterm (y + unitStep j) i)
  rw [← avg_eq_mean, ← avg_eq_mean, ← avg_eq_mean, ← avg_eq_mean] at k1
  have v1 := dev_term_le hk hU hF y i
  have v2 := dev_term_le hk hU hF (y + unitStep i) j
  have v3 := dev_term_le hk hU hF y j
  have v4 := dev_term_le hk hU hF (y + unitStep j) i
  -- the mean of the products
  have hcomm : y + unitStep j + unitStep i = y + unitStep i + unitStep j :=
    add_right_comm _ _ _
  have k2 : ∀ z, ‖term U φ y i z * term U φ (y + unitStep i) j z *
      star (term U φ y j z * term U φ (y + unitStep j) i z) - bulk φ y i j z • (1 : ℍ)‖ ≤
        bulk φ y i j z * flux U y i j z := by
    intro z
    have k3 := norm_loop_sub_le (p := φ y z) (q := φ (y + unitStep i) z)
      (r := φ (y + unitStep j) z) (t := φ (y + unitStep i + unitStep j) z)
      (norm_line U y j z) (norm_line U (y + unitStep j) i z) (norm_square_le U y i j z)
    rw [term, term, term, term, hcomm]
    exact k3
  have k4 := norm_mean_sub_real_le hwn hw1 k2
  have k5 := sum_wt_bulk_le hk hU hF y i j
  set R : ℝ := ∑ z : Bx (2 * L), wt L z * bulk φ y i j z with hR
  set D : ℝ := ∑ z : Bx (2 * L), wt L z * (bulk φ y i j z - 1) ^ 2 with hD
  have hR1 : (R - 1) ^ 2 ≤ D := by
    have e : R - 1 = ∑ z : Bx (2 * L), wt L z * (bulk φ y i j z - 1) := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hw1]
      rfl
    rw [e]
    exact sq_sum_wt_le hwn hw1 _
  set X : ℍ := avg U φ y i * avg U φ (y + unitStep i) j *
    star (avg U φ y j * avg U φ (y + unitStep j) i) with hX
  have k6 : ‖X - R • (1 : ℍ)‖ ≤ R * patch U y i j + (D + patch2 U y i j) / 2 +
      26352 * rim U y i j := by
    have t := norm_sub_le_norm_sub_add_norm_sub X (mean (wt L) fun z ↦ term U φ y i z *
      term U φ (y + unitStep i) j z * star (term U φ y j z * term U φ (y + unitStep j) i z))
      (R • (1 : ℍ))
    have t0 := norm_sub_rev X (mean (wt L) fun z ↦ term U φ y i z *
      term U φ (y + unitStep i) j z * star (term U φ y j z * term U φ (y + unitStep j) i z))
    have t1 : dev (wt L) (term U φ y i) + dev (wt L) (term U φ (y + unitStep i) j) +
        dev (wt L) (term U φ y j) + dev (wt L) (term U φ (y + unitStep j) i) ≤
          216 * rim U y i j := by
      unfold rim
      linarith
    have t2 : R * (∑ z : Bx (2 * L), wt L z * flux U y i j z) = R * patch U y i j := rfl
    have t3 : ∑ z : Bx (2 * L), wt L z * flux U y i j z ^ 2 = patch2 U y i j := rfl
    rw [t2, t3] at k4
    linarith
  obtain ⟨hR0, hs0, hs1, hXs, hfin⟩ := loop_numbers (patch_nonneg U y i j) (sq_patch_le U y i j)
    (rim_nonneg U y i j) k5 hR1 hs k6
  have k7 := (norm_direction_sub_one_le hR0 hs0 hs1 hXs).2
  rw [unitAvg, unitAvg, unitAvg, unitAvg, unit_loop (hne _ _) (hne _ _)]
  exact k7.trans hfin

/-- **THE PLAQUETTES OF A COARSE FIELD**, from the plaquettes below and the slopes of the noises at
    its links. -/
theorem norm_face_le (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ) (W : Link4D Nc → G)
    (i j : Fin 4) (y : Site4D Nc) (hs : 10000000000 * (rim U y i j + patch2 U y i j) ≤ 1) :
    ‖face W i j y‖ ≤ patch U y i j + 1000000000 * rim U y i j + 5 * patch2 U y i j +
      (‖slope W U φ y i‖ + ‖slope W U φ (y + unitStep i) j‖ + ‖slope W U φ y j‖ +
        ‖slope W U φ (y + unitStep j) i‖) := by
  have h1 := norm_unitAvg_loop_le hk hU hF y i j hs
  have hq : ∀ y ν, ‖quat (W (y, ν))‖ = 1 := fun y ν ↦ quat_unit _
  have hn : ∀ y ν, ‖unitAvg U φ y ν‖ ≤ 1 := fun y ν ↦ by
    rw [unitAvg, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have h2 : ∀ A B A' B' : ℍ, ‖B‖ ≤ 1 → ‖A'‖ = 1 →
      ‖A * B - A' * B'‖ ≤ ‖A - A'‖ + ‖B - B'‖ := by
    intro A B A' B' hB hA'
    have e1 : A * B - A' * B' = (A - A') * B + A' * (B - B') := by noncomm_ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hA', one_mul]
    have := mul_le_mul_of_nonneg_left hB (norm_nonneg (A - A'))
    linarith
  have h5 := h2 (unitAvg U φ y i) (unitAvg U φ (y + unitStep i) j) (quat (W (y, i)))
    (quat (W (y + unitStep i, j))) (hn _ _) (hq _ _)
  have h6 := h2 (unitAvg U φ y j) (unitAvg U φ (y + unitStep j) i) (quat (W (y, j)))
    (quat (W (y + unitStep j, i))) (hn _ _) (hq _ _)
  have e2 : face W i j y = (unitAvg U φ y i * unitAvg U φ (y + unitStep i) j -
      unitAvg U φ y j * unitAvg U φ (y + unitStep j) i) -
        (unitAvg U φ y i * unitAvg U φ (y + unitStep i) j -
          quat (W (y, i)) * quat (W (y + unitStep i, j))) +
        (unitAvg U φ y j * unitAvg U φ (y + unitStep j) i -
          quat (W (y, j)) * quat (W (y + unitStep j, i))) := by
    change quat (W (y, i)) * quat (W (y + unitStep i, j)) -
      quat (W (y, j)) * quat (W (y + unitStep j, i)) = _
    abel
  have h7 := (norm_add_le (unitAvg U φ y i * unitAvg U φ (y + unitStep i) j -
      unitAvg U φ y j * unitAvg U φ (y + unitStep j) i -
        (unitAvg U φ y i * unitAvg U φ (y + unitStep i) j -
          quat (W (y, i)) * quat (W (y + unitStep i, j))))
        (unitAvg U φ y j * unitAvg U φ (y + unitStep j) i -
          quat (W (y, j)) * quat (W (y + unitStep j, i)))).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  rw [← e2] at h7
  have s1 : ∀ y ν, ‖slope W U φ y ν‖ = ‖unitAvg U φ y ν - quat (W (y, ν))‖ := fun _ _ ↦ rfl
  rw [s1, s1, s1, s1]
  linarith

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face)
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D (Plane)
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D (sum_faces)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D (up defect defect_nonneg)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D (up_apply)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D
open Aperanton.FinestPlaquettesOfTheClassicalFieldOfAFramedStep4D (coarse)
open Aperanton.ForcesOfTheNoisesOfAFramedStepLaidOnTheLinesOfItsAverages4D

local notation "G" => SU2Group
local notation "wt" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.wt
local notation "tilt" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.tilt
local notation "sweep" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.sweep

/-! ## Section 6. The largest plaquette and the action, one step up -/

section Top

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

/-- The largest plaquette of a field. -/
def top (U : Link4D N → G) : ℝ := ⨆ p : Fin 4 × Fin 4 × Site4D N, ‖face U p.1 p.2.1 p.2.2‖

theorem face_le_top (U : Link4D N → G) (i j : Fin 4) (x : Site4D N) : ‖face U i j x‖ ≤ top U :=
  le_ciSup (f := fun p : Fin 4 × Fin 4 × Site4D N ↦ ‖face U p.1 p.2.1 p.2.2‖)
    (Set.finite_range _).bddAbove (i, j, x)

theorem top_nonneg (U : Link4D N → G) : 0 ≤ top U :=
  (norm_nonneg _).trans (face_le_top U 0 0 0)

omit [∀ (i : Fin 4), NeZero (N i)] in
theorem top_le {U : Link4D N → G} {c : ℝ} (h : ∀ i j x, ‖face U i j x‖ ≤ c) : top U ≤ c := by
  have : Nonempty (Fin 4 × Fin 4 × Site4D N) := ⟨(0, 0, 0)⟩
  exact ciSup_le fun p ↦ h p.1 p.2.1 p.2.2

end Top

theorem sqrt_sum_sq_add_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    √(∑ i ∈ s, (a i + b i) ^ 2) ≤ √(∑ i ∈ s, a i ^ 2) + √(∑ i ∈ s, b i ^ 2) := by
  have ha : 0 ≤ ∑ i ∈ s, a i ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ ∑ i ∈ s, b i ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have h1 : ∑ i ∈ s, a i * b i ≤ √(∑ i ∈ s, a i ^ 2) * √(∑ i ∈ s, b i ^ 2) := by
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq s a b)
  have h2 : ∑ i ∈ s, (a i + b i) ^ 2 =
      ∑ i ∈ s, a i ^ 2 + 2 * ∑ i ∈ s, a i * b i + ∑ i ∈ s, b i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [h2, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith

/-- Two sums over a cube of sites before two sums over steps, or after them. -/
theorem sum_four_comm {α β : Type*} [Fintype α] [Fintype β] (r : Finset ℕ)
    (A : α → β → ℕ → ℕ → ℝ) : ∑ y, ∑ z, ∑ t ∈ r, ∑ s ∈ r, A y z t s =
      ∑ t ∈ r, ∑ s ∈ r, ∑ y, ∑ z, A y z t s := by
  calc ∑ y, ∑ z, ∑ t ∈ r, ∑ s ∈ r, A y z t s = ∑ y, ∑ t ∈ r, ∑ z, ∑ s ∈ r, A y z t s :=
        sum_congr rfl fun y _ ↦ sum_comm
    _ = ∑ y, ∑ t ∈ r, ∑ s ∈ r, ∑ z, A y z t s :=
        sum_congr rfl fun y _ ↦ sum_congr rfl fun t _ ↦ sum_comm
    _ = ∑ t ∈ r, ∑ y, ∑ s ∈ r, ∑ z, A y z t s := sum_comm
    _ = ∑ t ∈ r, ∑ s ∈ r, ∑ y, ∑ z, A y z t s := sum_congr rfl fun t _ ↦ sum_comm

variable {L : ℕ} [NeZero L] {Nc : Fin 4 → ℕ} [∀ i, NeZero (Nc i)]
local notation "Λ" => Site4D (fine L Nc)
local notation "Ω" => (Link4D (fine L Nc) → G)

/-- Numbers of the fine torus, read with the weights of all averages. -/
theorem sum_wt_comp_le (t : Fin 4 → ℤ) {F : Λ → ℝ} (hF : ∀ x, 0 ≤ F x) :
    ∑ y : Site4D Nc, ∑ z : Bx (2 * L), wt L z * F (place y fun i ↦ pt z i + t i) ≤
      1 / (L : ℝ) ^ 4 * ∑ x, F x := by
  have e : ∀ (y : Site4D Nc) (z : Bx (2 * L)), wt L z * F (place y fun i ↦ pt z i + t i) =
      ∑ x, F x * (if place y (fun i ↦ pt z i + t i) = x then wt L z else 0) := by
    intro y z
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    exact mul_comm _ _
  rw [sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ e y z,
    (sum_congr rfl fun y _ ↦ sum_comm).trans sum_comm, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  simp only [← mul_sum]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (sum_wt_place_le t x) (hF x)

omit [∀ i, NeZero (Nc i)] in
omit [NeZero L] in
theorem sq_flux_le (U : Ω) (y : Site4D Nc) (i j : Fin 4) (z : Bx (2 * L)) :
    flux U y i j z ^ 2 ≤ (L : ℝ) ^ 2 * ∑ t ∈ range L, ∑ s ∈ range L,
      defect (fld U y) (up (up (pt z) j t) i s) i j ^ 2 := by
  have h1 : ∀ t, (∑ s ∈ range L, defect (fld U y) (up (up (pt z) j t) i s) i j) ^ 2 ≤
      L * ∑ s ∈ range L, defect (fld U y) (up (up (pt z) j t) i s) i j ^ 2 := by
    intro t
    have := sq_sum_le_card_mul_sum_sq (s := range L)
      (f := fun s ↦ defect (fld U y) (up (up (pt z) j t) i s) i j)
    rwa [card_range] at this
  have h2 := sq_sum_le_card_mul_sum_sq (s := range L)
    (f := fun t ↦ ∑ s ∈ range L, defect (fld U y) (up (up (pt z) j t) i s) i j)
  rw [card_range] at h2
  refine h2.trans ?_
  calc (L : ℝ) * ∑ t ∈ range L, (∑ s ∈ range L,
        defect (fld U y) (up (up (pt z) j t) i s) i j) ^ 2 ≤
        L * ∑ t ∈ range L, L * ∑ s ∈ range L,
          defect (fld U y) (up (up (pt z) j t) i s) i j ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun t _ ↦ h1 t) (Nat.cast_nonneg _)
    _ = _ := by
        rw [← mul_sum]
        ring

/-- **THE SQUARES OF THE MEANS OF THE PLAQUETTES** over all coarse sites add up to at most the
    squares of all plaquettes of the plane, with the factor one. -/
theorem sum_patch2_le (U : Ω) (i j : Fin 4) : ∑ y, patch2 U y i j ≤ mass (face U i j) := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have h1 : ∀ t s : ℕ, ∑ y : Site4D Nc, ∑ z : Bx (2 * L),
      wt L z * defect (fld U y) (up (up (pt z) j t) i s) i j ^ 2 ≤
        1 / (L : ℝ) ^ 4 * mass (face U i j) := by
    intro t s
    have k := sum_wt_comp_le (L := L) (Nc := Nc)
      (fun l ↦ (if l = j then (t : ℤ) else 0) + if l = i then (s : ℤ) else 0)
      (F := fun x ↦ ‖face U i j x‖ ^ 2) fun x ↦ sq_nonneg _
    refine le_trans (le_of_eq ?_) k
    refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
    have e : up (up (pt z) j t) i s =
        fun l ↦ pt z l + ((if l = j then (t : ℤ) else 0) + if l = i then (s : ℤ) else 0) := by
      funext l
      rw [up_apply, up_apply, add_assoc]
    rw [defect_fld, e]
  calc ∑ y, patch2 U y i j ≤ ∑ y : Site4D Nc, ∑ z : Bx (2 * L), wt L z * ((L : ℝ) ^ 2 *
        ∑ t ∈ range L, ∑ s ∈ range L, defect (fld U y) (up (up (pt z) j t) i s) i j ^ 2) :=
        sum_le_sum fun y _ ↦ sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left (sq_flux_le U y i j z) (wt_nonneg z)
    _ = (L : ℝ) ^ 2 * ∑ t ∈ range L, ∑ s ∈ range L, ∑ y : Site4D Nc, ∑ z : Bx (2 * L),
          wt L z * defect (fld U y) (up (up (pt z) j t) i s) i j ^ 2 := by
        have k1 : ∀ (y : Site4D Nc) (z : Bx (2 * L)), wt L z * ((L : ℝ) ^ 2 *
            ∑ t ∈ range L, ∑ s ∈ range L, defect (fld U y) (up (up (pt z) j t) i s) i j ^ 2) =
            (L : ℝ) ^ 2 * ∑ t ∈ range L, ∑ s ∈ range L,
              wt L z * defect (fld U y) (up (up (pt z) j t) i s) i j ^ 2 := by
          intro y z
          simp only [mul_sum]
          exact sum_congr rfl fun t _ ↦ sum_congr rfl fun s _ ↦ by ring
        rw [← sum_four_comm (range L) fun (y : Site4D Nc) (z : Bx (2 * L)) t s ↦
          wt L z * defect (fld U y) (up (up (pt z) j t) i s) i j ^ 2, mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun z _ ↦ k1 y z
    _ ≤ (L : ℝ) ^ 2 * ∑ _t ∈ range L, ∑ _s ∈ range L, 1 / (L : ℝ) ^ 4 * mass (face U i j) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun t _ ↦ sum_le_sum fun s _ ↦ h1 t s)
          (sq_nonneg _)
    _ = mass (face U i j) * (1 / (L : ℝ) ^ 4 * (L : ℝ) ^ 4) := by
        rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
        ring
    _ = mass (face U i j) := by rw [one_div_mul_cancel (pow_ne_zero 4 hL), mul_one]

variable {U : Link4D (fine L Nc) → G} {f : ℝ}

theorem defect_le_top (y : Site4D Nc) (v : Fin 4 → ℤ) (i j : Fin 4) :
    defect (fld U y) v i j ≤ top U := by
  rw [defect_fld]
  exact face_le_top U i j _

theorem flux_le (y : Site4D Nc) (i j : Fin 4) (z : Bx (2 * L)) :
    flux U y i j z ≤ (L : ℝ) ^ 2 * top U := by
  calc flux U y i j z ≤ ∑ _t ∈ range L, ∑ _s ∈ range L, top U :=
        sum_le_sum fun t _ ↦ sum_le_sum fun s _ ↦ defect_le_top y _ i j
    _ = (L : ℝ) ^ 2 * top U := by
        rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
        ring

theorem patch_le (y : Site4D Nc) (i j : Fin 4) : patch U y i j ≤ (L : ℝ) ^ 2 * top U := by
  calc patch U y i j ≤ ∑ z : Bx (2 * L), wt L z * ((L : ℝ) ^ 2 * top U) :=
        sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (flux_le y i j z) (wt_nonneg z)
    _ = (L : ℝ) ^ 2 * top U := by rw [← sum_mul, sum_wt (NeZero.pos L), one_mul]

theorem patch2_le (y : Site4D Nc) (i j : Fin 4) :
    patch2 U y i j ≤ ((L : ℝ) ^ 2 * top U) ^ 2 := by
  calc patch2 U y i j ≤ ∑ z : Bx (2 * L), wt L z * ((L : ℝ) ^ 2 * top U) ^ 2 :=
        sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (flux_nonneg U y i j z) (flux_le y i j z) 2) (wt_nonneg z)
    _ = ((L : ℝ) ^ 2 * top U) ^ 2 := by rw [← sum_mul, sum_wt (NeZero.pos L), one_mul]

theorem pay_le_top (y : Site4D Nc) (v : Fin 4 → ℤ) : pay (fld U y) v ≤ 16 * top U ^ 2 := by
  calc pay (fld U y) v ≤ ∑ _k : Fin 4, ∑ _μ : Fin 4, top U ^ 2 :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (defect_nonneg _ _ _ _) (defect_le_top y v i j) 2
    _ = 16 * top U ^ 2 := by
        rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        ring

/-- What is near a coarse link, by the largest plaquette. -/
theorem load_le_top (y : Site4D Nc) (ν : Fin 4) :
    load U y ν ≤ 5600000 * ((L : ℝ) ^ 2 * top U) ^ 2 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h1 : ∀ y, near U y ≤ 4096 * (L : ℝ) ^ 4 * top U ^ 2 := by
    intro y
    calc near U y ≤ ∑ _w : Bx (2 * (2 * L)), 16 * top U ^ 2 := sum_le_sum fun w _ ↦ pay_le_top y _
      _ = 4096 * (L : ℝ) ^ 4 * top U ^ 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul, card_box]
          push_cast
          ring
  have h2 : strip U y ν ≤ 256 * (L : ℝ) ^ 4 * L * top U ^ 2 := by
    calc strip U y ν ≤ ∑ _z : Bx (2 * L), ∑ _s ∈ range L, 16 * top U ^ 2 :=
          sum_le_sum fun z _ ↦ sum_le_sum fun s _ ↦ pay_le_top y _
      _ = 256 * (L : ℝ) ^ 4 * L * top U ^ 2 := by
          rw [sum_const, sum_const, card_univ, card_range, nsmul_eq_mul, nsmul_eq_mul, card_box]
          push_cast
          ring
  have h3 : 18 / (L : ℝ) * strip U y ν ≤ 4608 * (L : ℝ) ^ 4 * top U ^ 2 := by
    calc 18 / (L : ℝ) * strip U y ν ≤ 18 / L * (256 * (L : ℝ) ^ 4 * L * top U ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4608 * (L : ℝ) ^ 4 * top U ^ 2 * (1 / L * L) := by ring
      _ = _ := by rw [one_div_mul_cancel hL.ne', mul_one]
  have h4 := h1 y
  have h5 := h1 (y + unitStep ν)
  have h6 : 0 ≤ (L : ℝ) ^ 4 * top U ^ 2 := by positivity
  have h7 : ((L : ℝ) ^ 2 * top U) ^ 2 = (L : ℝ) ^ 4 * top U ^ 2 := by ring
  unfold load
  rw [h7]
  linarith

/-- **THE CALMNESS OF A FIELD**: the smaller one of `L²` times its largest plaquette and of the
    square root of its action. -/
def calmness (U : Ω) : ℝ := min ((L : ℝ) ^ 2 * top U) √(act U)

theorem calmness_nonneg (U : Ω) : 0 ≤ calmness U :=
  le_min (mul_nonneg (sq_nonneg _) (top_nonneg U)) (Real.sqrt_nonneg _)

theorem load_le_calmness (y : Site4D Nc) (ν : Fin 4) :
    load U y ν ≤ 23000000 * calmness U ^ 2 := by
  rcases min_choice ((L : ℝ) ^ 2 * top U) √(act U) with h | h
  · have h1 := load_le_top (U := U) y ν
    have h2 := sq_nonneg ((L : ℝ) ^ 2 * top U)
    rw [calmness, h]
    linarith
  · rw [calmness, h, Real.sq_sqrt (act_nonneg U)]
    exact load_le U y ν

theorem mass_face_le_act (U : Ω) (i j : Fin 4) : mass (face U i j) ≤ 16 * act U := by
  refine le_trans (sum_le_sum fun x _ ↦ ?_) (sum_cost_le U)
  refine le_trans ?_ (single_le_sum (f := fun i ↦ ∑ j, ‖face U i j x‖ ^ 2)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ i))
  exact single_le_sum (f := fun j ↦ ‖face U i j x‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ j)

theorem patch2_le_calmness (y : Site4D Nc) (i j : Fin 4) :
    patch2 U y i j ≤ 16 * calmness U ^ 2 := by
  rcases min_choice ((L : ℝ) ^ 2 * top U) √(act U) with h | h
  · have h1 := patch2_le (U := U) y i j
    have h2 := sq_nonneg ((L : ℝ) ^ 2 * top U)
    rw [calmness, h]
    linarith
  · rw [calmness, h, Real.sq_sqrt (act_nonneg U)]
    exact (single_le_sum (f := fun y ↦ patch2 U y i j) (fun y _ ↦ patch2_nonneg U y i j)
      (mem_univ y)).trans ((sum_patch2_le U i j).trans (mass_face_le_act U i j))

theorem rim_le_calmness (y : Site4D Nc) (i j : Fin 4) :
    rim U y i j ≤ 92000000 * calmness U ^ 2 := by
  have h1 := load_le_calmness (U := U) y i
  have h2 := load_le_calmness (U := U) (y + unitStep i) j
  have h3 := load_le_calmness (U := U) y j
  have h4 := load_le_calmness (U := U) (y + unitStep j) i
  unfold rim
  linarith

theorem sq_calmness_le (hc : calmness U ≤ 1 / 1000000000) :
    calmness U ^ 2 ≤ 1 / 1000000000000000000 := by
  have := pow_le_pow_left₀ (calmness_nonneg U) hc 2
  norm_num at this ⊢
  exact this

/-- A field whose calmness is small is calm at every coarse site and at every coarse link. -/
theorem calm_of_calmness (hc : calmness U ≤ 1 / 1000000000) : Calm U := by
  have h := sq_calmness_le hc
  refine ⟨fun y ↦ ?_, fun y ν ↦ ?_⟩
  · have h1 := (near_le_load U y 0).1
    have h2 := load_le_calmness (U := U) y 0
    linarith
  · have h2 := load_le_calmness (U := U) y ν
    linarith

variable {k : ℕ} {φ : Site4D Nc → Bx (2 * L) → ℍ}

/-- The plaquettes of a coarse field over a field of small calmness. -/
theorem norm_face_le_calmness (hk : L = 2 ^ k) (hF : Framed U φ)
    (hc : calmness U ≤ 1 / 1000000000) (W : Link4D Nc → G) (i j : Fin 4) (y : Site4D Nc) :
    ‖face W i j y‖ ≤ patch U y i j + (1000000000 * rim U y i j + 5 * patch2 U y i j) +
      (‖slope W U φ y i‖ + ‖slope W U φ (y + unitStep i) j‖ + ‖slope W U φ y j‖ +
        ‖slope W U φ (y + unitStep j) i‖) := by
  have h := sq_calmness_le hc
  have h1 := rim_le_calmness (U := U) y i j
  have h2 := patch2_le_calmness (U := U) y i j
  have h3 := norm_face_le hk (calm_of_calmness hc) hF W i j y (by linarith)
  linarith

/-- **THE LARGEST PLAQUETTE, ONE STEP UP.** -/
theorem top_step_le (hk : L = 2 ^ k) (hF : Framed U φ) (hc : calmness U ≤ 1 / 1000000000)
    (W : Link4D Nc → G) {s : ℝ} (hs : ∀ y ν, ‖slope W U φ y ν‖ ≤ s) :
    top W ≤ (L : ℝ) ^ 2 * top U * (1 + 100000000000000000 * calmness U) + 4 * s := by
  refine top_le fun i j y ↦ (norm_face_le_calmness hk hF hc W i j y).trans ?_
  have h1 := rim_le_calmness (U := U) y i j
  have h2 := patch2_le_calmness (U := U) y i j
  have h3 := patch_le (U := U) y i j
  have h4 : calmness U ^ 2 ≤ (L : ℝ) ^ 2 * top U * calmness U := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (calmness_nonneg U)
  have h5 := sq_nonneg (calmness U)
  have s1 := hs y i
  have s2 := hs (y + unitStep i) j
  have s3 := hs y j
  have s4 := hs (y + unitStep j) i
  linarith

theorem sum_rim_le (U : Ω) (i j : Fin 4) : ∑ y, rim U y i j ≤ 92000000 * act U := by
  have h0 := sum_load_le U
  have h1 : ∀ i : Fin 4, ∑ y, load U y i ≤ 23000000 * act U := fun i ↦ by
    refine le_trans (sum_le_sum fun y _ ↦ ?_) h0
    exact single_le_sum (f := fun ν ↦ load U y ν) (fun ν _ ↦ load_nonneg U y ν) (mem_univ i)
  have h2 : ∀ i j : Fin 4, ∑ y, load U (y + unitStep i) j = ∑ y, load U y j := fun i j ↦
    Equiv.sum_comp (Equiv.addRight (unitStep i)) fun y ↦ load U y j
  unfold rim
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, h2, h2]
  linarith [h1 i, h1 j]

/-- **THE SQUARE ROOT OF THE ACTION, ONE STEP UP.** -/
theorem sqrt_act_step_le (hk : L = 2 ^ k) (hF : Framed U φ) (hc : calmness U ≤ 1 / 1000000000)
    (W : Link4D Nc → G) {s : ℝ} (hs0 : 0 ≤ s) (hs : ∑ y, ∑ ν, ‖slope W U φ y ν‖ ^ 2 ≤ s ^ 2) :
    √(coarse W) ≤ √(act U) * (1 + 1000000000000000000 * calmness U) + 16 * s := by
  have hA := act_nonneg U
  have hq0 := calmness_nonneg U
  have hcard : (Fintype.card Plane : ℝ) ≤ 16 := by
    have : Fintype.card Plane ≤ 16 := (Fintype.card_subtype_le _).trans (by simp)
    exact_mod_cast this
  set a : Plane × Site4D Nc → ℝ := fun p ↦ patch U p.2 p.1.val.1 p.1.val.2 with ha
  set b : Plane × Site4D Nc → ℝ := fun p ↦ 1000000000 * rim U p.2 p.1.val.1 p.1.val.2 +
    5 * patch2 U p.2 p.1.val.1 p.1.val.2 with hb
  set c : Plane × Site4D Nc → ℝ := fun p ↦ ‖slope W U φ p.2 p.1.val.1‖ +
    ‖slope W U φ (p.2 + unitStep p.1.val.1) p.1.val.2‖ + ‖slope W U φ p.2 p.1.val.2‖ +
      ‖slope W U φ (p.2 + unitStep p.1.val.2) p.1.val.1‖ with hcdef
  have hactW : coarse W = ∑ p : Plane × Site4D Nc, ‖face W p.1.val.1 p.1.val.2 p.2‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact (sum_faces W).symm
  have hactU : act U = ∑ p : Plane, mass (face U p.val.1 p.val.2) := (sum_faces U).symm
  have hb0 : ∀ p, 0 ≤ b p := fun p ↦ by
    have k1 := rim_nonneg U p.2 p.1.val.1 p.1.val.2
    have k2 := patch2_nonneg U p.2 p.1.val.1 p.1.val.2
    rw [hb]
    dsimp only
    linarith
  -- the means of the plaquettes
  have h1 : √(∑ p, a p ^ 2) ≤ √(act U) := by
    refine Real.sqrt_le_sqrt ?_
    rw [Fintype.sum_prod_type, hactU]
    exact sum_le_sum fun p _ ↦ (sum_le_sum fun y _ ↦ sq_patch_le U y _ _).trans
      (sum_patch2_le U p.val.1 p.val.2)
  -- the squares
  have h2 : √(∑ p, b p ^ 2) ≤ 1000000000000000000 * calmness U * √(act U) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have k1 : ∀ p, b p ≤ 100000000000000000 * calmness U ^ 2 := fun p ↦ by
      have r1 := rim_le_calmness (U := U) p.2 p.1.val.1 p.1.val.2
      have r2 := patch2_le_calmness (U := U) p.2 p.1.val.1 p.1.val.2
      have r3 := sq_nonneg (calmness U)
      rw [hb]
      dsimp only
      linarith
    have k2 : ∑ p, b p ≤ 2000000000000000000 * act U := by
      rw [Fintype.sum_prod_type]
      calc ∑ p : Plane, ∑ y, b (p, y) ≤ ∑ _p : Plane, 100000000000000000 * act U := by
            refine sum_le_sum fun p _ ↦ ?_
            have r1 := sum_rim_le U p.val.1 p.val.2
            have r2 := (sum_patch2_le U p.val.1 p.val.2).trans (mass_face_le_act U _ _)
            change ∑ y, (1000000000 * rim U y p.val.1 p.val.2 + 5 * patch2 U y p.val.1 p.val.2) ≤ _
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
            linarith
        _ = Fintype.card Plane * (100000000000000000 * act U) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ 16 * (100000000000000000 * act U) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ 2000000000000000000 * act U := by linarith
    calc ∑ p, b p ^ 2 ≤ ∑ p, 100000000000000000 * calmness U ^ 2 * b p :=
          sum_le_sum fun p _ ↦ by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (k1 p) (hb0 p)
      _ = 100000000000000000 * calmness U ^ 2 * ∑ p, b p := by rw [mul_sum]
      _ ≤ 100000000000000000 * calmness U ^ 2 * (2000000000000000000 * act U) :=
          mul_le_mul_of_nonneg_left k2 (by positivity)
      _ ≤ 1000000000000000000 ^ 2 * (calmness U ^ 2 * act U) := by
          have : 0 ≤ calmness U ^ 2 * act U := by positivity
          linarith
      _ = (1000000000000000000 * calmness U * √(act U)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hA]
          ring
  -- the slopes
  have h3 : √(∑ p, c p ^ 2) ≤ 16 * s := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have k0 : ∀ ν : Fin 4, ∑ y, ‖slope W U φ y ν‖ ^ 2 ≤ s ^ 2 := fun ν ↦
      (sum_le_sum fun y _ ↦ single_le_sum (f := fun ν ↦ ‖slope W U φ y ν‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ ν)).trans hs
    have k1 : ∀ μ ν : Fin 4, ∑ y, ‖slope W U φ (y + unitStep μ) ν‖ ^ 2 ≤ s ^ 2 := fun μ ν ↦
      (Equiv.sum_comp (Equiv.addRight (unitStep μ)) fun y ↦ ‖slope W U φ y ν‖ ^ 2).trans_le (k0 ν)
    have k2 : ∀ p : Plane, ∑ y, c (p, y) ^ 2 ≤ 16 * s ^ 2 := by
      intro p
      have r : ∀ y, c (p, y) ^ 2 ≤ 4 * (‖slope W U φ y p.val.1‖ ^ 2 +
          ‖slope W U φ (y + unitStep p.val.1) p.val.2‖ ^ 2 + ‖slope W U φ y p.val.2‖ ^ 2 +
            ‖slope W U φ (y + unitStep p.val.2) p.val.1‖ ^ 2) := by
        intro y
        change (‖slope W U φ y p.val.1‖ + ‖slope W U φ (y + unitStep p.val.1) p.val.2‖ +
          ‖slope W U φ y p.val.2‖ + ‖slope W U φ (y + unitStep p.val.2) p.val.1‖) ^ 2 ≤ _
        set r1 := ‖slope W U φ y p.val.1‖
        set r2 := ‖slope W U φ (y + unitStep p.val.1) p.val.2‖
        set r3 := ‖slope W U φ y p.val.2‖
        set r4 := ‖slope W U φ (y + unitStep p.val.2) p.val.1‖
        linarith [sq_nonneg (r1 - r2), sq_nonneg (r1 - r3), sq_nonneg (r1 - r4),
          sq_nonneg (r2 - r3), sq_nonneg (r2 - r4), sq_nonneg (r3 - r4)]
      refine (sum_le_sum fun y _ ↦ r y).trans ?_
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib]
      linarith [k0 p.val.1, k1 p.val.1 p.val.2, k0 p.val.2, k1 p.val.2 p.val.1]
    rw [Fintype.sum_prod_type]
    calc ∑ p : Plane, ∑ y, c (p, y) ^ 2 ≤ ∑ _p : Plane, 16 * s ^ 2 := sum_le_sum fun p _ ↦ k2 p
      _ = Fintype.card Plane * (16 * s ^ 2) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ 16 * (16 * s ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (16 * s) ^ 2 := by ring
  -- the three together
  have h4 : √(coarse W) ≤ √(∑ p, (a p + b p + c p) ^ 2) := by
    rw [hactW]
    exact Real.sqrt_le_sqrt (sum_le_sum fun p _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_face_le_calmness hk hF hc W p.1.val.1 p.1.val.2 p.2) 2)
  have h5 := sqrt_sum_sq_add_le (univ : Finset (Plane × Site4D Nc)) (fun p ↦ a p + b p) c
  have h6 := sqrt_sum_sq_add_le (univ : Finset (Plane × Site4D Nc)) a b
  linarith

end

end Aperanton.PlaquettesOfAFramedAverageInWeightedSquaresOfThePlaquettesBelow4D
