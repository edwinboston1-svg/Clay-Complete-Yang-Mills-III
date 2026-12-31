/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
import Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
/-!
# Second differences over three elements of SU(2), and the inequality of Gibbs with a shift

Namespace `Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D`.

## What it binds

`second f = f 0 + f 2 - 2 f 1` for three numbers. `Mid g e`: three elements of SU(2), as unit
quaternions, whose outer two are within `e` of the middle one and whose second difference is at most
`e ^ 2`. `ends g` is the distance of the two outer ones. `gibbsMean ν E f` is the mean of `f` under
the probability `ν` with the weight `exp (-E)`, on a compact space.

## What it proves

1. `mid_mul`, `mid_inv`, `mid_const_mul`, `mid_mul_const`: products, inverses and translates of
   triples are triples, and the numbers add up.
2. `ends_mul_le`, `ends_conj_le`: the change of a product, and of a loop carried along a path that
   changes too: the path enters with the distance of the loop from the unit only.
3. `second_sq_dist_ge`, `second_sq_dist_le`: THE SECOND DIFFERENCE OF THE SQUARE OF A DISTANCE is
   half the square of `ends g`, up to twice the distance of the middle times `e ^ 2`.
4. `log_weight_ge`, `second_log_weight_ge`: THE INEQUALITY OF GIBBS WITH A SHIFT. The logarithm of
   the integral of `exp (-E i)` over three energies has a second difference of at least minus the
   mean, under the middle weight, of the second difference of the energies read at shifted places.
5. `gibbsMean_self_le`: the mean of an energy under its own weight is at most minus the logarithm of
   any lower bound of the integral of the weight.

## The proof

Unit quaternions have the norm one, so the inner product of the middle one with the second
difference is a sum of two squares; the rest is the triangle inequality. Gibbs' inequality is
`1 + x ≤ exp x` under the integral, and the shift keeps the measure.

## The row

The potential of a block step holds the logarithms of the normalisers of the frames and of the
coarse links. A Hessian of these needs derivatives under the integral; a second difference needs the
mean under the middle weight alone, and the shift is free to be chosen.

## The constants at the values the hypotheses force

None is hidden: the errors are the defect of the middle times `e ^ 2` and `e ^ 4 / 2`. AGAINST THE
QUANTITY THEY STAND BESIDE: `ends g ^ 2` is of the order `e ^ 2`, so the defect has to be small.

## The controls

Three equal elements: all sides are zero. The forged claim leaves the defect out: with the middle at
the element opposite to `c` the square of the distance has a maximum there.

## The field it works towards

The convexity of the potential of one block step over the weight of Wilson in all links and frames,
which the exchange of outsides at every level asks (roots 2982, 3002) in the second hypothesis of
the end theorem of SU(2) (root 2935).

## The names it supplies

`second`; `second_add`; `second_sub`; `second_const_mul`; `second_const`; `second_sum`;
`part_le_of_le`; `Mid`; `ends`; `mid_nonneg`; `mid_mono`; `mid_const`; `mid_mul`; `mid_inv`;
`mid_const_mul`; `mid_mul_const`; `ends_nonneg`; `ends_le_two`; `ends_le_of_mid`; `ends_const`;
`ends_mul_le`; `ends_inv`; `ends_const_mul`; `ends_mul_const`; `ends_le_mul_right`;
`ends_le_mul_left`; `ends_conj_le`; `four_inner_middle`; `second_sq_dist`; `second_sq_dist_ge`;
`second_sq_dist_le`; `gibbsMean`; `continuous_weight`; `weight_pos`; `gibbsMean_mono`;
`gibbsMean_add`; `gibbsMean_const_mul`; `gibbsMean_const`; `gibbsMean_sum`; `sq_gibbsMean_le`;
`log_weight_ge`; `second_log_weight_ge`; `gibbsMean_self_le`.

## The domain of the statements

Every three elements of SU(2); every compact space with a probability on its open sets; continuous
energies.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D



noncomputable section

open MeasureTheory
open scoped Quaternion RealInnerProductSpace
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (quat_inv_star)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (integrable_cont
  integral_pos_cont)

/-! ## 1. The second difference of three numbers -/

section Numbers

/-- THE SECOND DIFFERENCE OF THREE NUMBERS, the middle one at the place `1`. -/
def second (f : Fin 3 → ℝ) : ℝ := f 0 + f 2 - (f 1 + f 1)

theorem second_add (f g : Fin 3 → ℝ) : second (fun i ↦ f i + g i) = second f + second g := by
  simp only [second]
  ring

theorem second_sub (f g : Fin 3 → ℝ) : second (fun i ↦ f i - g i) = second f - second g := by
  simp only [second]
  ring

theorem second_const_mul (c : ℝ) (f : Fin 3 → ℝ) : second (fun i ↦ c * f i) = c * second f := by
  simp only [second]
  ring

theorem second_const (c : ℝ) : second (fun _ ↦ c) = 0 := sub_self (c + c)

theorem second_sum {ι : Type*} (s : Finset ι) (f : Fin 3 → ι → ℝ) :
    second (fun i ↦ ∑ a ∈ s, f i a) = ∑ a ∈ s, second fun i ↦ f i a := by
  simp only [second, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- A number that is at least `A` and at least zero, both up to `r`, is at least every part of `A`
up to `r`. -/
theorem part_le_of_le {x A r θ : ℝ} (h1 : A - r ≤ x) (h2 : -r ≤ x) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * A - r ≤ x := by
  have h3 := mul_le_mul_of_nonneg_left h1 hθ
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hθ1)
  have h5 : θ * (A - r) + (1 - θ) * -r = θ * A - r := by ring
  have h6 : θ * x + (1 - θ) * x = x := by ring
  linarith

end Numbers

/-! ## 2. Three elements of SU(2) with one of them in the middle -/

section Middle

/-- **THREE ELEMENTS OF SU(2) WITH THE SECOND ONE IN THE MIDDLE.** As unit quaternions the two outer
ones are within `e` of the middle one, and the second difference is at most `e ^ 2`. -/
structure Mid (g : Fin 3 → SU2Group) (e : ℝ) : Prop where
  fst : ‖quat (g 0) - quat (g 1)‖ ≤ e
  snd : ‖quat (g 2) - quat (g 1)‖ ≤ e
  sec : ‖quat (g 0) + quat (g 2) - (quat (g 1) + quat (g 1))‖ ≤ e ^ 2

/-- The distance of the two outer elements. -/
def ends (g : Fin 3 → SU2Group) : ℝ := ‖quat (g 0) - quat (g 2)‖

variable {g h t : Fin 3 → SU2Group} {a b e : ℝ}

theorem mid_nonneg (hg : Mid g e) : 0 ≤ e := (norm_nonneg _).trans hg.fst

theorem mid_mono (hg : Mid g a) (hab : a ≤ b) : Mid g b :=
  ⟨hg.fst.trans hab, hg.snd.trans hab, hg.sec.trans (pow_le_pow_left₀ (mid_nonneg hg) hab 2)⟩

theorem mid_const (c : SU2Group) : Mid (fun _ ↦ c) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_self, norm_zero]
  · rw [sub_self, norm_zero]
  · rw [sub_self, norm_zero]
    exact sq_nonneg _

/-- THE PRODUCT OF TWO TRIPLES is a triple, and the numbers add up. -/
theorem mid_mul (hg : Mid g a) (hh : Mid h b) : Mid (fun i ↦ g i * h i) (a + b) := by
  have ha := mid_nonneg hg
  have hb := mid_nonneg hh
  have h1 : ∀ i, quat (g i * h i) = quat (g i) * quat (h i) := fun i ↦ quat_mul _ _
  have h2 : ∀ i, ‖quat (g i * h i) - quat (g 1 * h 1)‖ ≤
      ‖quat (g i) - quat (g 1)‖ + ‖quat (h i) - quat (h 1)‖ := fun i ↦ by
    have e1 : quat (g i) * quat (h i) - quat (g 1) * quat (h 1) =
        (quat (g i) - quat (g 1)) * quat (h i) + quat (g 1) * (quat (h i) - quat (h 1)) := by
      noncomm_ring
    rw [h1, h1, e1]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_quat, norm_quat, mul_one, one_mul]
  refine ⟨(h2 0).trans (add_le_add hg.fst hh.fst), (h2 2).trans (add_le_add hg.snd hh.snd), ?_⟩
  have e1 : quat (g 0) * quat (h 0) + quat (g 2) * quat (h 2) -
      (quat (g 1) * quat (h 1) + quat (g 1) * quat (h 1)) =
      (quat (g 0) + quat (g 2) - (quat (g 1) + quat (g 1))) * quat (h 1) +
        quat (g 1) * (quat (h 0) + quat (h 2) - (quat (h 1) + quat (h 1))) +
          ((quat (g 0) - quat (g 1)) * (quat (h 0) - quat (h 1)) +
            (quat (g 2) - quat (g 1)) * (quat (h 2) - quat (h 1))) := by
    noncomm_ring
  rw [h1, h1, h1, e1]
  have h3 := norm_add_le ((quat (g 0) + quat (g 2) - (quat (g 1) + quat (g 1))) * quat (h 1) +
    quat (g 1) * (quat (h 0) + quat (h 2) - (quat (h 1) + quat (h 1))))
      ((quat (g 0) - quat (g 1)) * (quat (h 0) - quat (h 1)) +
        (quat (g 2) - quat (g 1)) * (quat (h 2) - quat (h 1)))
  have h4 := norm_add_le ((quat (g 0) + quat (g 2) - (quat (g 1) + quat (g 1))) * quat (h 1))
    (quat (g 1) * (quat (h 0) + quat (h 2) - (quat (h 1) + quat (h 1))))
  have h5 := norm_add_le ((quat (g 0) - quat (g 1)) * (quat (h 0) - quat (h 1)))
    ((quat (g 2) - quat (g 1)) * (quat (h 2) - quat (h 1)))
  rw [norm_mul, norm_mul, norm_quat, norm_quat, mul_one, one_mul] at h4
  rw [norm_mul (quat (g 0) - quat (g 1)), norm_mul (quat (g 2) - quat (g 1))] at h5
  have h6 := mul_le_mul hg.fst hh.fst (norm_nonneg _) ha
  have h7 := mul_le_mul hg.snd hh.snd (norm_nonneg _) ha
  have h8 := hg.sec
  have h9 := hh.sec
  have h10 : (a + b) ^ 2 = a ^ 2 + b ^ 2 + (a * b + a * b) := by ring
  rw [h10]
  linarith

theorem mid_inv (hg : Mid g e) : Mid (fun i ↦ (g i)⁻¹) e := by
  have h1 : ∀ i, quat (g i)⁻¹ = star (quat (g i)) := fun i ↦ quat_inv_star _
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h1, ← star_sub, norm_star]
    exact hg.fst
  · rw [h1, h1, ← star_sub, norm_star]
    exact hg.snd
  · rw [h1, h1, h1, ← star_add, ← star_add, ← star_sub, norm_star]
    exact hg.sec

/-- A constant factor on the left keeps the number. -/
theorem mid_const_mul (c : SU2Group) (hg : Mid g e) : Mid (fun i ↦ c * g i) e := by
  have h1 := mid_mul (mid_const c) hg
  rwa [zero_add] at h1

/-- A constant factor on the right keeps the number. -/
theorem mid_mul_const (hg : Mid g e) (c : SU2Group) : Mid (fun i ↦ g i * c) e := by
  have h1 := mid_mul hg (mid_const c)
  rwa [add_zero] at h1

theorem ends_nonneg (g : Fin 3 → SU2Group) : 0 ≤ ends g := norm_nonneg _

theorem ends_le_two (g : Fin 3 → SU2Group) : ends g ≤ 2 := by
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_quat, norm_quat]
  norm_num

theorem ends_le_of_mid (hg : Mid g e) : ends g ≤ 2 * e := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub (quat (g 0)) (quat (g 1)) (quat (g 2))
  have h2 := hg.fst
  have h3 := hg.snd
  rw [norm_sub_rev (quat (g 1)) (quat (g 2))] at h1
  unfold ends
  linarith

theorem ends_const (c : SU2Group) : ends (fun _ ↦ c) = 0 := by
  unfold ends
  rw [sub_self, norm_zero]

theorem ends_mul_le (g h : Fin 3 → SU2Group) : ends (fun i ↦ g i * h i) ≤ ends g + ends h := by
  have e1 : quat (g 0) * quat (h 0) - quat (g 2) * quat (h 2) =
      (quat (g 0) - quat (g 2)) * quat (h 0) + quat (g 2) * (quat (h 0) - quat (h 2)) := by
    noncomm_ring
  unfold ends
  rw [quat_mul, quat_mul, e1]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_quat, norm_quat, mul_one, one_mul]

theorem ends_inv (g : Fin 3 → SU2Group) : ends (fun i ↦ (g i)⁻¹) = ends g := by
  unfold ends
  rw [quat_inv_star, quat_inv_star, ← star_sub, norm_star]

theorem ends_const_mul (c : SU2Group) (g : Fin 3 → SU2Group) :
    ends (fun i ↦ c * g i) = ends g := by
  unfold ends
  rw [quat_mul, quat_mul, ← mul_sub, norm_mul, norm_quat, one_mul]

theorem ends_mul_const (g : Fin 3 → SU2Group) (c : SU2Group) :
    ends (fun i ↦ g i * c) = ends g := by
  unfold ends
  rw [quat_mul, quat_mul, ← sub_mul, norm_mul, norm_quat, mul_one]

/-- A factor is within the product and the other factor. -/
theorem ends_le_mul_right (g h : Fin 3 → SU2Group) :
    ends g ≤ ends (fun i ↦ g i * h i) + ends h := by
  have h1 : ends (fun i ↦ g i * h i * (h i)⁻¹) ≤
      ends (fun i ↦ g i * h i) + ends fun i ↦ (h i)⁻¹ :=
    ends_mul_le (fun i ↦ g i * h i) fun i ↦ (h i)⁻¹
  rw [ends_inv h] at h1
  have h2 : (fun i ↦ g i * h i * (h i)⁻¹) = g := funext fun i ↦ mul_inv_cancel_right _ _
  rwa [h2] at h1

theorem ends_le_mul_left (g h : Fin 3 → SU2Group) :
    ends h ≤ ends (fun i ↦ g i * h i) + ends g := by
  have h1 : ends (fun i ↦ (g i)⁻¹ * (g i * h i)) ≤
      ends (fun i ↦ (g i)⁻¹) + ends fun i ↦ g i * h i :=
    ends_mul_le (fun i ↦ (g i)⁻¹) fun i ↦ g i * h i
  rw [ends_inv g] at h1
  have h2 : (fun i ↦ (g i)⁻¹ * (g i * h i)) = h := funext fun i ↦ inv_mul_cancel_left _ _
  rw [h2] at h1
  linarith

/-- **A LOOP CARRIED ALONG A PATH THAT CHANGES TOO.** The change of a conjugate of a loop is the
change of the loop, and the change of the path costs only the distance of the loop from the unit. -/
theorem ends_conj_le (t g : Fin 3 → SU2Group) :
    ends (fun i ↦ t i * g i * (t i)⁻¹) ≤ ends g + 2 * ‖quat (g 2) - 1‖ * ends t := by
  have h1 : ∀ i, quat (t i * g i * (t i)⁻¹) = quat (t i) * quat (g i) * star (quat (t i)) :=
    fun i ↦ by rw [quat_mul, quat_mul, quat_inv_star]
  have h2 : ∀ i, quat (t i) * star (quat (t i)) = 1 := fun i ↦ by
    rw [← quat_inv_star, ← quat_mul, mul_inv_cancel, quat_one]
  have e1 : quat (t 0) * quat (g 0) * star (quat (t 0)) -
      quat (t 2) * quat (g 2) * star (quat (t 2)) =
      quat (t 0) * (quat (g 0) - quat (g 2)) * star (quat (t 0)) +
        ((quat (t 0) - quat (t 2)) * (quat (g 2) - 1) * star (quat (t 0)) +
          quat (t 2) * (quat (g 2) - 1) * star (quat (t 0) - quat (t 2))) +
        (quat (t 0) * star (quat (t 0)) - quat (t 2) * star (quat (t 2))) := by
    rw [star_sub]
    noncomm_ring
  rw [h2, h2, sub_self, add_zero] at e1
  unfold ends
  rw [h1, h1, e1]
  have h3 := norm_add_le (quat (t 0) * (quat (g 0) - quat (g 2)) * star (quat (t 0)))
    ((quat (t 0) - quat (t 2)) * (quat (g 2) - 1) * star (quat (t 0)) +
      quat (t 2) * (quat (g 2) - 1) * star (quat (t 0) - quat (t 2)))
  have h4 := norm_add_le ((quat (t 0) - quat (t 2)) * (quat (g 2) - 1) * star (quat (t 0)))
    (quat (t 2) * (quat (g 2) - 1) * star (quat (t 0) - quat (t 2)))
  rw [norm_mul, norm_mul, norm_star, norm_quat, one_mul, mul_one] at h3
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star, norm_quat, norm_quat, one_mul,
    mul_one] at h4
  have h5 : ‖quat (t 0) - quat (t 2)‖ * ‖quat (g 2) - 1‖ +
      ‖quat (g 2) - 1‖ * ‖quat (t 0) - quat (t 2)‖ =
        2 * ‖quat (g 2) - 1‖ * ‖quat (t 0) - quat (t 2)‖ := by ring
  linarith

end Middle

/-! ## 3. The second difference of the square of a distance -/

section Squares

variable {g : Fin 3 → SU2Group} {e : ℝ}

/-- FOR THREE UNIT QUATERNIONS the second difference against the middle one is a sum of two
squares. -/
theorem four_inner_middle (g : Fin 3 → SU2Group) :
    4 * ⟪quat (g 1), quat (g 1) + quat (g 1) - (quat (g 0) + quat (g 2))⟫ =
      ends g ^ 2 + ‖quat (g 0) + quat (g 2) - (quat (g 1) + quat (g 1))‖ ^ 2 := by
  obtain ⟨p, hp⟩ : ∃ p, p = quat (g 0) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = quat (g 1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = quat (g 2) := ⟨_, rfl⟩
  have np : ‖p‖ = 1 := by rw [hp, norm_quat]
  have nz : ‖z‖ = 1 := by rw [hz, norm_quat]
  have nm : ‖m‖ = 1 := by rw [hm, norm_quat]
  unfold ends
  rw [← hp, ← hz, ← hm]
  have h1 := norm_sub_sq_real p m
  have h2 := norm_add_sq_real p m
  have h3 := norm_sub_sq_real (p + m) (z + z)
  have h4 := norm_add_sq_real z z
  have h5 : ⟪z, z + z - (p + m)⟫ = 2 - ⟪p + m, z⟫ := by
    rw [inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq, nz,
      real_inner_comm (p + m) z]
    norm_num
  have h6 : ⟪p + m, z + z⟫ = 2 * ⟪p + m, z⟫ := by
    rw [inner_add_right]
    ring
  rw [real_inner_self_eq_norm_sq, nz] at h4
  rw [h6, h4, h2] at h3
  rw [h5, h1, h3, np, nm]
  ring

theorem second_sq_dist (c : SU2Group) (g : Fin 3 → SU2Group) :
    second (fun i ↦ ‖quat c - quat (g i)‖ ^ 2) =
      2 * ⟪quat c, quat (g 1) + quat (g 1) - (quat (g 0) + quat (g 2))⟫ := by
  have h1 : ∀ i, ‖quat c - quat (g i)‖ ^ 2 = 2 - 2 * ⟪quat c, quat (g i)⟫ := fun i ↦ by
    rw [norm_sub_sq_real, norm_quat, norm_quat]
    ring
  have h2 : ⟪quat c, quat (g 1) + quat (g 1) - (quat (g 0) + quat (g 2))⟫ =
      ⟪quat c, quat (g 1)⟫ + ⟪quat c, quat (g 1)⟫ -
        (⟪quat c, quat (g 0)⟫ + ⟪quat c, quat (g 2)⟫) := by
    rw [inner_sub_right, inner_add_right, inner_add_right]
  simp only [second, h1, h2]
  ring

/-- **THE SECOND DIFFERENCE OF AN ENERGY IS POSITIVE UP TO ITS DEFECT.** The square of the distance
from `c` has a second difference of at least half the square of the distance of the two ends, less
twice the distance of the middle from `c` times the number of the triple squared. -/
theorem second_sq_dist_ge (hg : Mid g e) (c : SU2Group) :
    ends g ^ 2 / 2 - 2 * ‖quat c - quat (g 1)‖ * e ^ 2 ≤
      second fun i ↦ ‖quat c - quat (g i)‖ ^ 2 := by
  have h1 := four_inner_middle g
  obtain ⟨D, hD⟩ : ∃ D, D = quat (g 1) + quat (g 1) - (quat (g 0) + quat (g 2)) := ⟨_, rfl⟩
  have h2 : ⟪quat c, D⟫ = ⟪quat (g 1), D⟫ + ⟪quat c - quat (g 1), D⟫ := by
    rw [inner_sub_left]
    ring
  have h3 := abs_le.1 (abs_real_inner_le_norm (quat c - quat (g 1)) D)
  have h4 : ‖D‖ ≤ e ^ 2 := by
    rw [hD, norm_sub_rev]
    exact hg.sec
  have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg (quat c - quat (g 1)))
  have h6 := sq_nonneg ‖quat (g 0) + quat (g 2) - (quat (g 1) + quat (g 1))‖
  rw [← hD] at h1
  rw [second_sq_dist, ← hD, h2]
  linarith [h3.1]

/-- The same second difference from above. -/
theorem second_sq_dist_le (hg : Mid g e) (c : SU2Group) :
    second (fun i ↦ ‖quat c - quat (g i)‖ ^ 2) ≤
      ends g ^ 2 / 2 + e ^ 4 / 2 + 2 * ‖quat c - quat (g 1)‖ * e ^ 2 := by
  have h1 := four_inner_middle g
  obtain ⟨D, hD⟩ : ∃ D, D = quat (g 1) + quat (g 1) - (quat (g 0) + quat (g 2)) := ⟨_, rfl⟩
  have h2 : ⟪quat c, D⟫ = ⟪quat (g 1), D⟫ + ⟪quat c - quat (g 1), D⟫ := by
    rw [inner_sub_left]
    ring
  have h3 := abs_le.1 (abs_real_inner_le_norm (quat c - quat (g 1)) D)
  have h4 : ‖D‖ ≤ e ^ 2 := by
    rw [hD, norm_sub_rev]
    exact hg.sec
  have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg (quat c - quat (g 1)))
  have h6 : ‖quat (g 0) + quat (g 2) - (quat (g 1) + quat (g 1))‖ ^ 2 ≤ e ^ 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) hg.sec 2).trans (le_of_eq (by ring))
  rw [← hD] at h1
  rw [second_sq_dist, ← hD, h2]
  linarith [h3.2]

end Squares

/-! ## 4. The mean under a weight, and Gibbs' inequality with a shift -/

section Gibbs

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [OpensMeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]

/-- THE MEAN of `f` under the measure `ν` with the weight `exp (-E)`, divided by its integral. -/
def gibbsMean (ν : Measure S) (E f : S → ℝ) : ℝ :=
  (∫ y, f y * Real.exp (-E y) ∂ν) / ∫ y, Real.exp (-E y) ∂ν

variable {E F f f' : S → ℝ}

omit [CompactSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] in
theorem continuous_weight (hE : Continuous E) : Continuous fun y ↦ Real.exp (-E y) :=
  Real.continuous_exp.comp hE.neg

theorem weight_pos (hE : Continuous E) : 0 < ∫ y, Real.exp (-E y) ∂ν :=
  integral_pos_cont (continuous_weight hE) fun _ ↦ Real.exp_pos _

theorem gibbsMean_mono (hE : Continuous E) (hf : Continuous f) (hf' : Continuous f')
    (h : ∀ y, f y ≤ f' y) : gibbsMean ν E f ≤ gibbsMean ν E f' := by
  have h1 : ∫ y, f y * Real.exp (-E y) ∂ν ≤ ∫ y, f' y * Real.exp (-E y) ∂ν :=
    integral_mono (integrable_cont (hf.mul (continuous_weight hE)))
      (integrable_cont (hf'.mul (continuous_weight hE))) fun y ↦
        mul_le_mul_of_nonneg_right (h y) (Real.exp_pos _).le
  exact div_le_div_of_nonneg_right h1 (weight_pos hE).le

theorem gibbsMean_add (hE : Continuous E) (hf : Continuous f) (hf' : Continuous f') :
    gibbsMean ν E (fun y ↦ f y + f' y) = gibbsMean ν E f + gibbsMean ν E f' := by
  have i1 : Integrable (fun y ↦ f y * Real.exp (-E y)) ν :=
    integrable_cont (hf.mul (continuous_weight hE))
  have i2 : Integrable (fun y ↦ f' y * Real.exp (-E y)) ν :=
    integrable_cont (hf'.mul (continuous_weight hE))
  unfold gibbsMean
  rw [← add_div, ← integral_add i1 i2]
  simp only [add_mul]

omit [TopologicalSpace S] [CompactSpace S] [OpensMeasurableSpace S] [IsProbabilityMeasure ν] in
theorem gibbsMean_const_mul (c : ℝ) (E f : S → ℝ) :
    gibbsMean ν E (fun y ↦ c * f y) = c * gibbsMean ν E f := by
  unfold gibbsMean
  rw [← mul_div_assoc, ← integral_const_mul]
  simp only [mul_assoc]

theorem gibbsMean_const (hE : Continuous E) (c : ℝ) : gibbsMean ν E (fun _ ↦ c) = c := by
  have h1 : gibbsMean ν E (fun _ ↦ c) =
      (∫ y, c * Real.exp (-E y) ∂ν) / ∫ y, Real.exp (-E y) ∂ν := rfl
  rw [h1, integral_const_mul, mul_div_assoc, div_self (weight_pos hE).ne', mul_one]

theorem gibbsMean_sum (hE : Continuous E) {ι : Type*} (s : Finset ι) {u : ι → S → ℝ}
    (hu : ∀ a, Continuous (u a)) :
    gibbsMean ν E (fun y ↦ ∑ a ∈ s, u a y) = ∑ a ∈ s, gibbsMean ν E (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact gibbsMean_const hE 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [gibbsMean_add hE (hu a) (continuous_finsetSum s fun b _ ↦ hu b), ih]

/-- The square of a mean is at most the mean of the square. -/
theorem sq_gibbsMean_le (hE : Continuous E) (hf : Continuous f) :
    gibbsMean ν E f ^ 2 ≤ gibbsMean ν E fun y ↦ f y ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c, c = gibbsMean ν E f := ⟨_, rfl⟩
  have h1 : gibbsMean ν E (fun y ↦ f y ^ 2 + (-(2 * c) * f y + c ^ 2)) =
      gibbsMean ν E (fun y ↦ f y ^ 2) + (-(2 * c) * c + c ^ 2) := by
    have c1 : Continuous fun y ↦ f y ^ 2 := hf.pow 2
    have c2 : Continuous fun y ↦ -(2 * c) * f y := continuous_const.mul hf
    have c3 : Continuous fun _ : S ↦ c ^ 2 := continuous_const
    have c4 : Continuous fun y ↦ -(2 * c) * f y + c ^ 2 := c2.add c3
    rw [gibbsMean_add hE c1 c4, gibbsMean_add hE c2 c3, gibbsMean_const_mul,
      gibbsMean_const hE, ← hc]
  have h2 : gibbsMean ν E (fun _ ↦ 0) ≤
      gibbsMean ν E fun y ↦ f y ^ 2 + (-(2 * c) * f y + c ^ 2) := by
    refine gibbsMean_mono hE continuous_const
      ((hf.pow 2).add ((continuous_const.mul hf).add continuous_const)) fun y ↦ ?_
    have h3 : f y ^ 2 + (-(2 * c) * f y + c ^ 2) = (f y - c) ^ 2 := by ring
    rw [h3]
    exact sq_nonneg _
  rw [gibbsMean_const hE, h1] at h2
  rw [← hc]
  linarith

/-- **GIBBS' INEQUALITY.** The logarithm of the integral of `exp (-F)` is at least that of
`exp (-E)` less the mean of `F - E` under the weight `exp (-E)`. -/
theorem log_weight_ge (hE : Continuous E) (hF : Continuous F) :
    Real.log (∫ y, Real.exp (-E y) ∂ν) - gibbsMean ν E (fun y ↦ F y - E y) ≤
      Real.log (∫ y, Real.exp (-F y) ∂ν) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∫ y, Real.exp (-E y) ∂ν := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = gibbsMean ν E fun y ↦ F y - E y := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by
    rw [hZ]
    exact weight_pos hE
  have hw := continuous_weight hE
  have h1 : ∀ y, Real.exp (-A) * ((1 + A) * Real.exp (-E y) - (F y - E y) * Real.exp (-E y)) ≤
      Real.exp (-F y) := fun y ↦ by
    have h3 : Real.exp (-F y) =
        Real.exp (-A) * (Real.exp (A - (F y - E y)) * Real.exp (-E y)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [h3]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h4 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (A - (F y - E y)))
      (Real.exp_pos (-E y)).le
    linarith
  have h5 : ∫ y, Real.exp (-A) *
      ((1 + A) * Real.exp (-E y) - (F y - E y) * Real.exp (-E y)) ∂ν = Real.exp (-A) * Z := by
    have h6 : ∫ y, (F y - E y) * Real.exp (-E y) ∂ν = A * Z := by
      rw [hA]
      unfold gibbsMean
      rw [← hZ, div_mul_cancel₀ _ hZ0.ne']
    have i1 : Integrable (fun y ↦ (1 + A) * Real.exp (-E y)) ν :=
      integrable_cont (continuous_const.mul hw)
    have i2 : Integrable (fun y ↦ (F y - E y) * Real.exp (-E y)) ν :=
      integrable_cont ((hF.sub hE).mul hw)
    rw [integral_const_mul, integral_sub i1 i2, integral_const_mul, h6, ← hZ]
    ring
  have h7 : Real.exp (-A) * Z ≤ ∫ y, Real.exp (-F y) ∂ν := by
    rw [← h5]
    exact integral_mono (integrable_cont (continuous_const.mul
      ((continuous_const.mul hw).sub ((hF.sub hE).mul hw))))
      (integrable_cont (continuous_weight hF)) h1
  have h8 := Real.log_le_log (mul_pos (Real.exp_pos _) hZ0) h7
  rw [Real.log_mul (Real.exp_pos _).ne' hZ0.ne', Real.log_exp] at h8
  rw [← hZ, ← hA]
  linarith

/-- **THE SECOND DIFFERENCE OF THE LOGARITHM OF AN INTEGRAL, FROM BELOW.** For three energies `E 0`,
`E 1`, `E 2` and shifts `σ 0`, `σ 2` of the variable that keep the measure, it is at least minus the
mean, under the middle weight, of the second difference of the energies at the shifted places. -/
theorem second_log_weight_ge {E : Fin 3 → S → ℝ} (hE : ∀ i, Continuous (E i))
    {σ : Fin 3 → S → S} (hσ : ∀ i, Continuous (σ i)) (hm : ∀ i, MeasurePreserving (σ i) ν ν)
    (h1 : ∀ y, σ 1 y = y) :
    -gibbsMean ν (E 1) (fun y ↦ second fun i ↦ E i (σ i y)) ≤
      second fun i ↦ Real.log (∫ y, Real.exp (-E i y) ∂ν) := by
  have hc : ∀ i, Continuous fun y ↦ E i (σ i y) := fun i ↦ (hE i).comp (hσ i)
  have h2 : ∀ i, ∫ y, Real.exp (-E i y) ∂ν = ∫ y, Real.exp (-E i (σ i y)) ∂ν := fun i ↦ by
    have h3 := integral_map (μ := ν) (hm i).measurable.aemeasurable
      (f := fun y ↦ Real.exp (-E i y))
      (continuous_weight (hE i)).aestronglyMeasurable
    rw [(hm i).map_eq] at h3
    exact h3
  have h3 : Real.log (∫ y, Real.exp (-E 1 y) ∂ν) -
      gibbsMean ν (E 1) (fun y ↦ E 0 (σ 0 y) - E 1 y) ≤
        Real.log (∫ y, Real.exp (-E 0 (σ 0 y)) ∂ν) := log_weight_ge (hE 1) (hc 0)
  have h4 : Real.log (∫ y, Real.exp (-E 1 y) ∂ν) -
      gibbsMean ν (E 1) (fun y ↦ E 2 (σ 2 y) - E 1 y) ≤
        Real.log (∫ y, Real.exp (-E 2 (σ 2 y)) ∂ν) := log_weight_ge (hE 1) (hc 2)
  rw [← h2 0] at h3
  rw [← h2 2] at h4
  have h5 : (fun y ↦ second fun i ↦ E i (σ i y)) =
      fun y ↦ (E 0 (σ 0 y) - E 1 y) + (E 2 (σ 2 y) - E 1 y) := funext fun y ↦ by
    simp only [second, h1]
    ring
  have h6 : gibbsMean ν (E 1) (fun y ↦ (E 0 (σ 0 y) - E 1 y) + (E 2 (σ 2 y) - E 1 y)) =
      gibbsMean ν (E 1) (fun y ↦ E 0 (σ 0 y) - E 1 y) +
        gibbsMean ν (E 1) (fun y ↦ E 2 (σ 2 y) - E 1 y) :=
    gibbsMean_add (hE 1) ((hc 0).sub (hE 1)) ((hc 2).sub (hE 1))
  rw [h5, h6]
  simp only [second]
  linarith

/-- THE MEAN OF AN ENERGY under its own weight is at most minus the logarithm of any lower bound of
the integral of the weight. -/
theorem gibbsMean_self_le (hE : Continuous E) {v : ℝ} (hv : 0 < v)
    (h : v ≤ ∫ y, Real.exp (-E y) ∂ν) : gibbsMean ν E E ≤ -Real.log v := by
  have h1 : Real.log (∫ y, Real.exp (-E y) ∂ν) - gibbsMean ν E (fun y ↦ 0 - E y) ≤
      Real.log (∫ _ : S, Real.exp (-0) ∂ν) := log_weight_ge hE continuous_const
  have h2 : ∫ _ : S, Real.exp (-0) ∂ν = 1 := by
    rw [neg_zero, Real.exp_zero, integral_const, probReal_univ, one_smul]
  have h3 : gibbsMean ν E (fun y ↦ 0 - E y) = -gibbsMean ν E E := by
    have h4 : (fun y ↦ 0 - E y) = fun y ↦ -1 * E y := funext fun y ↦ by ring
    rw [h4, gibbsMean_const_mul, neg_one_mul]
  have h5 := Real.log_le_log hv h
  rw [h2, Real.log_one, h3] at h1
  linarith

end Gibbs

end

end Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D
