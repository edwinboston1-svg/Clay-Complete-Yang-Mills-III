/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersInSecondDifferences4D
/-!
# The frames and the link law of a block step with their normalisers from above

Namespace `Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersFromAbove4D`.

## What it binds

One block step in SU(2) with frames over a held coarse field, read over three fields and families of
frames: the energy `m * siteEnergy` of the frames of one coarse site with the logarithm of its
normaliser, and minus the logarithm of the law of one coarse link (roots 3002, 2964). `second`,
`Mid` and `gibbsMean` are those of `SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D`,
`defects` is the sum of the squares of the distances of a family from the unit.

## What it proves

1. `log_weight_le`, `second_log_weight_le`: THE LOGARITHM OF AN INTEGRAL FROM ABOVE. If two energies
   differ by at most one, the logarithm of the integral of `exp (-F)` is at most that of `exp (-E)`
   less the mean of `F - E`, plus the mean of its square, both under the weight `exp (-E)`.
2. `sq_defects_sub_le`: the square of the change of a sum of squares is at most eight times the sum
   itself times the square of the changes of its members, up to a term of the fourth order.
3. `second_log_defects_le`: the logarithm of the integral of the weight of such a sum, from above.
4. `second_frames_le`: THE FRAMES OF ONE COARSE SITE WITH THEIR NORMALISER, FROM ABOVE: the
   sharpness times the number of the links times `c ^ 2`, times a number that holds the sharpness
   only next to the mean energy and next to `c ^ 2`.
5. `second_linkLaw_le`: THE LAW OF ONE COARSE LINK WITH ITS NORMALISER, FROM ABOVE.

## The proof

`exp (-x) ≤ 1 - x + x ^ 2` for `|x| ≤ 1`, under the integral. The change of a square is a product of
the change and of the size, so its square holds the energy once, and the mean of the energy under
its own weight is small.

## The row

The entries of the Hessian of the potential of a block step need both signs. From below they are
the statements of the module below; from above the second difference of a normaliser is a variance,
which is paid by the mean energy.

## The constants at the values the hypotheses force

`18`, `16 m b ^ 2`, `41`. AGAINST THE QUANTITY THEY STAND BESIDE: the mean energy times the
sharpness is of the order of the number of the frames times the logarithm of the sharpness, so an
entry is at most the sharpness times a power of `L` and a logarithm at a regular site.

## The controls

Three equal configurations: both sides are zero. The forged claim leaves the mean energy out: at a
rough field, where the frames have an energy of the order one at the best, the variance of the
change is of the order of the square of the sharpness.

## The field it works towards

The fall of the Hessian of the potential of one block step with the distance, which the exchange of
outsides at every level asks (roots 2982, 3002) in the second hypothesis of the end theorem of
SU(2) (root 2935).

## The names it supplies

`log_weight_le`; `second_log_weight_le`; `dev_le_two`; `abs_sq_dev_sub_le`; `abs_defects_sub_le`;
`defects_sub_le_one`; `sq_defects_sub_le`; `second_log_defects_le`; `second_sum_dev_le`;
`continuous_siteEnergy`; `second_frames_le`; `second_linkLaw_le`.

## The domain of the statements

Every compact space with a probability on its open sets; every torus; every finite set of links;
steps with `c (4 + c)` times the total weight at most one.
-/

set_option autoImplicit false

namespace Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersFromAbove4D



noncomputable section

open MeasureTheory
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_one
  norm_quat)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  linkLaw)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (framedLink)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (continuous_quat)
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D (siteEnergy siteNorm)
open Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D
open Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersInSecondDifferences4D

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## 1. The logarithm of an integral from above -/

section Upper

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [OpensMeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]

/-- **THE LOGARITHM OF AN INTEGRAL FROM ABOVE.** If two energies differ by at most one, then the
logarithm of the integral of `exp (-F)` is at most that of `exp (-E)` less the mean of `F - E` under
the weight `exp (-E)`, plus the mean of its square. -/
theorem log_weight_le {E F : S → ℝ} (hE : Continuous E) (hF : Continuous F)
    (h : ∀ y, |F y - E y| ≤ 1) : Real.log (∫ y, Real.exp (-F y) ∂ν) ≤
      Real.log (∫ y, Real.exp (-E y) ∂ν) - gibbsMean ν E (fun y ↦ F y - E y) +
        gibbsMean ν E fun y ↦ (F y - E y) ^ 2 := by
  have hX : Continuous fun y ↦ F y - E y := hF.sub hE
  have hZ : 0 < ∫ y, Real.exp (-E y) ∂ν := weight_pos hE
  have hZ' : 0 < ∫ y, Real.exp (-F y) ∂ν := weight_pos hF
  have h1 : gibbsMean ν E (fun y ↦ Real.exp (-(F y - E y))) =
      (∫ y, Real.exp (-F y) ∂ν) / ∫ y, Real.exp (-E y) ∂ν := by
    have h2 : ∀ y, Real.exp (-(F y - E y)) * Real.exp (-E y) = Real.exp (-F y) := fun y ↦ by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold gibbsMean
    simp only [h2]
  have h3 : gibbsMean ν E (fun y ↦ Real.exp (-(F y - E y))) ≤
      gibbsMean ν E fun y ↦ 1 + -1 * (F y - E y) + (F y - E y) ^ 2 := by
    refine gibbsMean_mono hE (Real.continuous_exp.comp hX.neg)
      ((continuous_const.add (continuous_const.mul hX)).add (hX.pow 2)) fun y ↦ ?_
    have h4 : |(-(F y - E y))| ≤ 1 := by
      rw [abs_neg]
      exact h y
    have h5 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h4)).2
    linarith only [h5]
  have h6 : gibbsMean ν E (fun y ↦ 1 + -1 * (F y - E y) + (F y - E y) ^ 2) =
      1 + -1 * gibbsMean ν E (fun y ↦ F y - E y) + gibbsMean ν E fun y ↦ (F y - E y) ^ 2 := by
    have c1 : Continuous fun _ : S ↦ (1 : ℝ) := continuous_const
    have c2 : Continuous fun y ↦ -1 * (F y - E y) := continuous_const.mul hX
    have c3 : Continuous fun y ↦ 1 + -1 * (F y - E y) := c1.add c2
    have c4 : Continuous fun y ↦ (F y - E y) ^ 2 := hX.pow 2
    rw [gibbsMean_add hE c3 c4, gibbsMean_add hE c1 c2, gibbsMean_const hE,
      gibbsMean_const_mul]
  rw [h1, h6] at h3
  have h7 := Real.log_le_sub_one_of_pos (div_pos hZ' hZ)
  rw [Real.log_div hZ'.ne' hZ.ne'] at h7
  linarith only [h3, h7]

/-- **THE SECOND DIFFERENCE OF THE LOGARITHM OF AN INTEGRAL, FROM ABOVE.** -/
theorem second_log_weight_le {E : Fin 3 → S → ℝ} (hE : ∀ i, Continuous (E i))
    (h0 : ∀ y, |E 0 y - E 1 y| ≤ 1) (h2 : ∀ y, |E 2 y - E 1 y| ≤ 1) :
    (second fun i ↦ Real.log (∫ y, Real.exp (-E i y) ∂ν)) ≤
      -gibbsMean ν (E 1) (fun y ↦ second fun i ↦ E i y) +
        (gibbsMean ν (E 1) (fun y ↦ (E 0 y - E 1 y) ^ 2) +
          gibbsMean ν (E 1) fun y ↦ (E 2 y - E 1 y) ^ 2) := by
  have k0 := log_weight_le (ν := ν) (hE 1) (hE 0) h0
  have k2 := log_weight_le (ν := ν) (hE 1) (hE 2) h2
  have k1 : gibbsMean ν (E 1) (fun y ↦ second fun i ↦ E i y) =
      gibbsMean ν (E 1) (fun y ↦ E 0 y - E 1 y) + gibbsMean ν (E 1) fun y ↦ E 2 y - E 1 y := by
    have e : (fun y ↦ second fun i ↦ E i y) = fun y ↦ E 0 y - E 1 y + (E 2 y - E 1 y) :=
      funext fun y ↦ by
        simp only [second]
        ring
    rw [e]
    exact gibbsMean_add (hE 1) ((hE 0).sub (hE 1)) ((hE 2).sub (hE 1))
  rw [k1]
  simp only [second]
  linarith only [k0, k2]

end Upper

/-! ## 2. Energies that are sums of squares of distances from the unit -/

section Defects

theorem dev_le_two (g : SU2Group) : ‖quat g - 1‖ ≤ 2 := by
  have h := norm_sub_le (quat g) 1
  rw [norm_quat, norm_one] at h
  linarith only [h]

theorem abs_sq_dev_sub_le {g g' : SU2Group} {c : ℝ} (h : ‖quat g' - quat g‖ ≤ c) :
    |‖quat g' - 1‖ ^ 2 - ‖quat g - 1‖ ^ 2| ≤ c * (2 * ‖quat g - 1‖ + c) := by
  have h1 := abs_norm_sub_norm_le (quat g' - 1) (quat g - 1)
  rw [sub_sub_sub_cancel_right] at h1
  have h2 := (abs_le.mp (h1.trans h)).2
  have h3 : ‖quat g' - 1‖ ^ 2 - ‖quat g - 1‖ ^ 2 =
      (‖quat g' - 1‖ - ‖quat g - 1‖) * (‖quat g' - 1‖ + ‖quat g - 1‖) := by ring
  rw [h3, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg (quat g' - 1)) (norm_nonneg _))]
  exact mul_le_mul (h1.trans h) (by linarith only [h2])
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans h)

variable {ι S : Type*} {A : Finset ι} {w : ι → ℝ}

theorem abs_defects_sub_le (hw : ∀ a ∈ A, 0 ≤ w a) {g g' : ι → S → SU2Group} {c : ℝ} {y : S}
    (h : ∀ a ∈ A, ‖quat (g' a y) - quat (g a y)‖ ≤ c) :
    |defects A w g' y - defects A w g y| ≤
      ∑ a ∈ A, w a * (c * (2 * ‖quat (g a y) - 1‖ + c)) := by
  unfold defects
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw a ha)]
  exact mul_le_mul_of_nonneg_left (abs_sq_dev_sub_le (h a ha)) (hw a ha)

theorem defects_sub_le_one (hw : ∀ a ∈ A, 0 ≤ w a) {g g' : ι → S → SU2Group} {c : ℝ}
    (c0 : 0 ≤ c) {y : S} (h : ∀ a ∈ A, ‖quat (g' a y) - quat (g a y)‖ ≤ c)
    (hW : c * (4 + c) * ∑ a ∈ A, w a ≤ 1) : |defects A w g' y - defects A w g y| ≤ 1 := by
  refine (abs_defects_sub_le hw h).trans (le_trans ?_ hW)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have h1 : c * (2 * ‖quat (g a y) - 1‖ + c) ≤ c * (4 + c) :=
    mul_le_mul_of_nonneg_left (by linarith only [dev_le_two (g a y)]) c0
  rw [mul_comm (c * (4 + c))]
  exact mul_le_mul_of_nonneg_left h1 (hw a ha)

/-- THE SQUARE OF THE CHANGE OF AN ENERGY is at most the energy times the square of the changes of
its members, up to a term of the fourth order. -/
theorem sq_defects_sub_le (hw : ∀ a ∈ A, 0 ≤ w a) {g g' : ι → S → SU2Group} {c : ℝ} {y : S}
    (h : ∀ a ∈ A, ‖quat (g' a y) - quat (g a y)‖ ≤ c) :
    (defects A w g' y - defects A w g y) ^ 2 ≤
      c ^ 2 * (∑ a ∈ A, w a) * (8 * defects A w g y + 2 * c ^ 2 * ∑ a ∈ A, w a) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_defects_sub_le hw h) 2
  rw [sq_abs] at h1
  refine h1.trans ?_
  have ht : ∀ a ∈ A, (w a * (c * (2 * ‖quat (g a y) - 1‖ + c))) ^ 2 =
      w a * (w a * (c * (2 * ‖quat (g a y) - 1‖ + c)) ^ 2) := fun a _ ↦ by ring
  have h2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul A hw (fun a ha ↦
    mul_nonneg (hw a ha) (sq_nonneg (c * (2 * ‖quat (g a y) - 1‖ + c)))) fun a ha ↦ (ht a ha).le
  refine h2.trans ?_
  have h3 : ∑ a ∈ A, w a * (c * (2 * ‖quat (g a y) - 1‖ + c)) ^ 2 ≤
      c ^ 2 * (8 * defects A w g y + 2 * c ^ 2 * ∑ a ∈ A, w a) := by
    have h4 : c ^ 2 * (8 * defects A w g y + 2 * c ^ 2 * ∑ a ∈ A, w a) =
        ∑ a ∈ A, w a * (c ^ 2 * (8 * ‖quat (g a y) - 1‖ ^ 2 + 2 * c ^ 2)) := by
      unfold defects
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h4]
    refine Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ (hw a ha)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
    linarith only [sq_nonneg (2 * ‖quat (g a y) - 1‖ - c)]
  refine (mul_le_mul_of_nonneg_left h3 (Finset.sum_nonneg hw)).trans (le_of_eq ?_)
  ring

variable [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {ν : Measure S} [IsProbabilityMeasure ν]

/-- **THE LOGARITHM OF THE INTEGRAL OF THE WEIGHT OF SUCH AN ENERGY, FROM ABOVE.** Every member is a
triple with the small number `c` at every place. The bound is the square of `c` times the sum of
the weights times the mean distance of a member from the unit and the mean energy. -/
theorem second_log_defects_le (hw : ∀ a ∈ A, 0 ≤ w a) {g : Fin 3 → ι → S → SU2Group}
    (hg : ∀ i a, Continuous (g i a)) {c b B : ℝ} (c0 : 0 ≤ c)
    (hc : ∀ a ∈ A, ∀ y, Mid (fun i ↦ g i a y) c) (hW : c * (4 + c) * ∑ a ∈ A, w a ≤ 1)
    (hb : ∀ a ∈ A, gibbsMean ν (defects A w (g 1)) (fun y ↦ ‖quat (g 1 a y) - 1‖) ≤ b)
    (hB : gibbsMean ν (defects A w (g 1)) (defects A w (g 1)) ≤ B) :
    (second fun i ↦ Real.log (∫ y, Real.exp (-defects A w (g i) y) ∂ν)) ≤
      (∑ a ∈ A, w a) * ((2 * b + 16 * B + 4 * c ^ 2 * ∑ a ∈ A, w a) * c ^ 2) := by
  obtain ⟨W, hWe⟩ : ∃ W, W = ∑ a ∈ A, w a := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by
    rw [hWe]
    exact Finset.sum_nonneg hw
  have hE : ∀ i, Continuous (defects A w (g i)) := fun i ↦ continuous_defects (hg i)
  have hn : ∀ a, Continuous fun y ↦ ‖quat (g 1 a y) - 1‖ := fun a ↦
    ((continuous_quat.comp (hg 1 a)).sub continuous_const).norm
  refine (second_log_weight_le (ν := ν) hE
    (fun y ↦ defects_sub_le_one hw c0 (fun a ha ↦ (hc a ha y).fst) hW)
    fun y ↦ defects_sub_le_one hw c0 (fun a ha ↦ (hc a ha y).snd) hW).trans ?_
  -- the two squares
  have hsq : ∀ i, (∀ y, ∀ a ∈ A, ‖quat (g i a y) - quat (g 1 a y)‖ ≤ c) →
      gibbsMean ν (defects A w (g 1)) (fun y ↦ (defects A w (g i) y - defects A w (g 1) y) ^ 2) ≤
        c ^ 2 * W * (8 * B + 2 * c ^ 2 * W) := fun i hi ↦ by
    have h1 : gibbsMean ν (defects A w (g 1))
        (fun y ↦ (defects A w (g i) y - defects A w (g 1) y) ^ 2) ≤
          gibbsMean ν (defects A w (g 1)) fun y ↦
            c ^ 2 * W * 8 * defects A w (g 1) y + c ^ 2 * W * (2 * c ^ 2 * W) := by
      refine gibbsMean_mono (hE 1) (((hE i).sub (hE 1)).pow 2)
        ((continuous_const.mul (hE 1)).add continuous_const) fun y ↦ ?_
      refine (sq_defects_sub_le hw (hi y)).trans (le_of_eq ?_)
      rw [← hWe]
      ring
    have h2 : gibbsMean ν (defects A w (g 1)) (fun y ↦
        c ^ 2 * W * 8 * defects A w (g 1) y + c ^ 2 * W * (2 * c ^ 2 * W)) =
          c ^ 2 * W * 8 * gibbsMean ν (defects A w (g 1)) (defects A w (g 1)) +
            c ^ 2 * W * (2 * c ^ 2 * W) := by
      have c1 : Continuous fun y ↦ c ^ 2 * W * 8 * defects A w (g 1) y :=
        continuous_const.mul (hE 1)
      have c2 : Continuous fun _ : S ↦ c ^ 2 * W * (2 * c ^ 2 * W) := continuous_const
      rw [gibbsMean_add (hE 1) c1 c2, gibbsMean_const (hE 1), gibbsMean_const_mul]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ c ^ 2 * W * 8)
    linarith only [h1, h3]
  have k0 := hsq 0 fun y a ha ↦ (hc a ha y).fst
  have k2 := hsq 2 fun y a ha ↦ (hc a ha y).snd
  -- the mean of the second difference
  have k1 : -(2 * b * c ^ 2 * W) ≤
      gibbsMean ν (defects A w (g 1)) fun y ↦ second fun i ↦ defects A w (g i) y := by
    have h3 : Continuous fun y ↦ second fun i ↦ defects A w (g i) y :=
      ((hE 0).add (hE 2)).sub ((hE 1).add (hE 1))
    have h4 : ∀ a, Continuous fun y ↦ w a * (-2 * c ^ 2) * ‖quat (g 1 a y) - 1‖ := fun a ↦
      continuous_const.mul (hn a)
    refine le_trans ?_ (gibbsMean_mono (ν := ν) (hE 1) (continuous_finsetSum A fun a _ ↦ h4 a) h3
      fun y ↦ ?_)
    · rw [gibbsMean_sum (ν := ν) (hE 1) A h4]
      have h5 : ∀ a ∈ A, w a * (-2 * c ^ 2) * b ≤ gibbsMean ν (defects A w (g 1))
          fun y ↦ w a * (-2 * c ^ 2) * ‖quat (g 1 a y) - 1‖ := fun a ha ↦ by
        rw [gibbsMean_const_mul]
        have h6 : 0 ≤ w a * (2 * c ^ 2) := mul_nonneg (hw a ha) (by positivity)
        have h7 := mul_le_mul_of_nonneg_left (hb a ha) h6
        linarith only [h7]
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h5)
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← hWe]
      ring
    · have h5 : (second fun i ↦ defects A w (g i) y) =
          ∑ a ∈ A, w a * second fun i ↦ ‖quat (g i a y) - 1‖ ^ 2 := by
        have h6 : (fun i ↦ defects A w (g i) y) =
            fun i ↦ ∑ a ∈ A, w a * ‖quat (g i a y) - 1‖ ^ 2 := rfl
        rw [h6, second_sum A fun i a ↦ w a * ‖quat (g i a y) - 1‖ ^ 2]
        exact Finset.sum_congr rfl fun a _ ↦ second_const_mul (w a) _
      rw [h5]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have h6 := mul_le_mul_of_nonneg_left (second_dev_ge (hc a ha y)) (hw a ha)
      refine le_trans ?_ h6
      have h7 := mul_nonneg (hw a ha) (sq_nonneg (ends fun i ↦ g i a y))
      linarith only [h7]
  rw [← hWe]
  linarith only [k0, k1, k2]

end Defects

/-! ## 3. The frames of one coarse site with their normaliser, from above -/

section Frames

variable {Nf : Fin 4 → ℕ}

/-- The energy of a family of triples near the unit, from above. -/
theorem second_sum_dev_le {ι : Type*} (A : Finset ι) {w : ι → ℝ} (hw : ∀ a ∈ A, 0 ≤ w a)
    {p : Fin 3 → ι → SU2Group} {c η : ℝ} (hp : ∀ a ∈ A, Mid (fun i ↦ p i a) c)
    (hη : ∀ a ∈ A, ‖quat (p 1 a) - 1‖ ≤ η) :
    (second fun i ↦ ∑ a ∈ A, w a * ‖quat (p i a) - 1‖ ^ 2) ≤
      (∑ a ∈ A, w a) * ((2 + 2 * η + c ^ 2 / 2) * c ^ 2) := by
  rw [second_sum A fun i a ↦ w a * ‖quat (p i a) - 1‖ ^ 2, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  rw [second_const_mul (w a) fun i ↦ ‖quat (p i a) - 1‖ ^ 2]
  refine mul_le_mul_of_nonneg_left ?_ (hw a ha)
  have h1 := second_dev_le (hp a ha)
  have h2 := pow_le_pow_left₀ (ends_nonneg _) (ends_le_of_mid (hp a ha)) 2
  have h3 := mul_le_mul_of_nonneg_right (hη a ha) (sq_nonneg c)
  linarith only [h1, h2, h3]

variable [∀ μ, NeZero (Nf μ)]

omit [∀ μ, NeZero (Nf μ)] in
theorem continuous_siteEnergy (D : Finset (Link4D Nf)) (U : Link4D Nf → SU2Group) :
    Continuous fun q : Site4D Nf → SU2Group ↦ siteEnergy χ D U q := by
  simp only [siteEnergy_eq_sum]
  exact continuous_finsetSum _ fun e _ ↦
    ((continuous_quat.comp (continuous_framedLink_right U e)).sub continuous_const).norm.pow 2

/-- **THE FRAMES OF ONE COARSE SITE WITH THEIR NORMALISER, FROM ABOVE.** The links are triples with
the small number `c`, the framed links triples with the number `3 c`, at the distance `η` from the
unit in the middle, and the mean energy of the frames under their own weight is at most `b ^ 2`. The
second difference is at most the sharpness times the number of the links times `c ^ 2`, times a
number that holds the sharpness only next to `b ^ 2` and `c ^ 2`. -/
theorem second_frames_le {m : ℝ} (hm : 0 ≤ m) {D : Finset (Link4D Nf)}
    {U : Fin 3 → Link4D Nf → SU2Group} {q : Fin 3 → Site4D Nf → SU2Group} {c η b : ℝ}
    (c0 : 0 ≤ c) (hU : ∀ e ∈ D, Mid (fun i ↦ U i e) c)
    (hq : ∀ e ∈ D, Mid (fun i ↦ framedLink (U i) (q i) e) (3 * c))
    (hη : ∀ e ∈ D, ‖quat (framedLink (U 1) (q 1) e) - 1‖ ≤ η) (hb : 0 ≤ b)
    (hmean : gibbsMean (siteHaar Nf) (fun q ↦ m * siteEnergy χ D (U 1) q)
      (siteEnergy χ D (U 1)) ≤ b ^ 2) (hs : c * (4 + c) * (D.card * m) ≤ 1) :
    (second fun i ↦ m * siteEnergy χ D (U i) (q i) + Real.log (siteNorm χ m D (U i))) ≤
      D.card * m * ((18 + 18 * η + 2 * b + 16 * (m * b ^ 2) + (41 + 4 * (D.card * m)) * c ^ 2) *
        c ^ 2) := by
  have hW : ∑ _e ∈ D, m = D.card * m := by rw [Finset.sum_const, nsmul_eq_mul]
  have h1 : (fun i ↦ m * siteEnergy χ D (U i) (q i)) =
      fun i ↦ ∑ e ∈ D, m * ‖quat (framedLink (U i) (q i) e) - 1‖ ^ 2 := funext fun i ↦ by
    rw [siteEnergy_eq_sum, Finset.mul_sum]
  have h2 := second_sum_dev_le D (w := fun _ ↦ m) (fun _ _ ↦ hm)
    (p := fun i e ↦ framedLink (U i) (q i) e) hq hη
  have h3 : (fun q ↦ m * siteEnergy χ D (U 1) q) = defects D (fun _ ↦ m)
      (fun e (q : Site4D Nf → SU2Group) ↦ framedLink (U 1) q e) :=
    funext fun q ↦ siteEnergy_eq_defects m D (U 1) q
  have h4 := second_log_defects_le (ν := siteHaar Nf) (A := D) (w := fun _ ↦ m) (fun _ _ ↦ hm)
    (g := fun i e q ↦ framedLink (U i) q e) (c := c) (b := b) (B := m * b ^ 2)
    (fun i e ↦ continuous_framedLink_right (U i) e) c0
    (fun e he q ↦ by
      unfold framedLink
      exact mid_mul_const (mid_const_mul _ (hU e he)) _)
    (by
      rw [hW]
      exact hs)
    (fun e he ↦ by
      rw [← h3]
      exact gibbsMean_framedLink_le hb hmean he)
    (by
      rw [← h3, gibbsMean_const_mul]
      exact mul_le_mul_of_nonneg_left hmean hm)
  rw [hW] at h2 h4
  rw [second_add (fun i ↦ m * siteEnergy χ D (U i) (q i))
    fun i ↦ Real.log (siteNorm χ m D (U i)), h1]
  simp only [siteNorm_eq]
  have h5 : 0 ≤ (D.card : ℝ) * m * c ^ 4 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hm) (by positivity)
  have h6 : (second fun i ↦ ∑ e ∈ D, m * ‖quat (framedLink (U i) (q i) e) - 1‖ ^ 2) ≤
      D.card * m * ((2 + 2 * η + (3 * c) ^ 2 / 2) * (3 * c) ^ 2) := h2
  have h7 : (second fun i ↦ Real.log (∫ q, Real.exp (-defects D (fun _ ↦ m)
      (fun e (q : Site4D Nf → SU2Group) ↦ framedLink (U i) q e) q) ∂siteHaar Nf)) ≤
        D.card * m * ((2 * b + 16 * (m * b ^ 2) + 4 * c ^ 2 * (D.card * m)) * c ^ 2) := h4
  linarith only [h5, h6, h7]

end Frames

/-! ## 4. The law of one coarse link with its normaliser, from above -/

section LinkLaw

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]

/-- **THE LAW OF ONE COARSE LINK WITH ITS NORMALISER, FROM ABOVE.** The lines are triples with the
small number `C`, at the distance `η` from the held value; `b` bounds the mean distance of a line
from the value under the law, `B` the mean energy of the value. -/
theorem second_linkLaw_le {a : ℝ} (ha : 0 ≤ a) {L : ℕ} {w : Link4D Nc → Site4D Nf → ℝ}
    {ℓ : Link4D Nc} (hw : ∀ z, 0 ≤ w ℓ z) (hw1 : ∑ z ∈ starts w ℓ, w ℓ z = 1)
    {U : Fin 3 → Link4D Nf → SU2Group} {r : Fin 3 → Site4D Nc × Site4D Nf → SU2Group}
    {V : SU2Group} {C η b B : ℝ} (C0 : 0 ≤ C)
    (hW : ∀ z ∈ starts w ℓ, Mid (fun i ↦ framedLine L (U i) (r i) ℓ z) C)
    (hη : ∀ z ∈ starts w ℓ, ‖quat (framedLine L (U 1) (r 1) ℓ z) - quat V‖ ≤ η)
    (hb : ∀ z ∈ starts w ℓ, gibbsMean (probHaar SU2Group) (valueEnergy a L w (U 1) (r 1) ℓ)
      (fun u ↦ ‖quat (framedLine L (U 1) (r 1) ℓ z) - quat u‖) ≤ b)
    (hB : gibbsMean (probHaar SU2Group) (valueEnergy a L w (U 1) (r 1) ℓ)
      (valueEnergy a L w (U 1) (r 1) ℓ) ≤ B) (hs : C * (4 + C) * a ≤ 1) :
    (second fun i ↦ -Real.log (linkLaw χ a L w (U i) (r i) ℓ V)) ≤
      a * ((2 + 2 * η + 2 * b + 16 * B + (1 + 4 * a) * C ^ 2) * C ^ 2) := by
  have hw' : ∀ z ∈ starts w ℓ, 0 ≤ a * w ℓ z := fun z _ ↦ mul_nonneg ha (hw z)
  have hS : ∑ z ∈ starts w ℓ, a * w ℓ z = a := by rw [← Finset.mul_sum, hw1, mul_one]
  have h2 := second_sum_dev_le (starts w ℓ) (w := fun z ↦ a * w ℓ z) hw'
    (p := fun i z ↦ V⁻¹ * framedLine L (U i) (r i) ℓ z) (c := C) (η := η)
    (fun z hz ↦ mid_const_mul _ (hW z hz)) fun z hz ↦ by
      rw [norm_quat_inv_mul_sub_one]
      exact hη z hz
  have h4 := second_log_defects_le (ν := probHaar SU2Group) (A := starts w ℓ)
    (w := fun z ↦ a * w ℓ z) hw' (g := fun i z u ↦ u⁻¹ * framedLine L (U i) (r i) ℓ z) (c := C)
    (b := b) (B := B) (fun _ _ ↦ continuous_id.inv.mul continuous_const) C0
    (fun z hz u ↦ mid_const_mul _ (hW z hz))
    (by
      rw [hS]
      exact hs)
    (fun z hz ↦ by
      simp only [norm_quat_inv_mul_sub_one]
      exact hb z hz) hB
  rw [hS] at h2 h4
  simp only [neg_log_linkLaw]
  rw [second_add (fun i ↦ valueEnergy a L w (U i) (r i) ℓ V) fun i ↦
    Real.log (∫ u, Real.exp (-valueEnergy a L w (U i) (r i) ℓ u) ∂probHaar SU2Group)]
  have h5 : (second fun i ↦ valueEnergy a L w (U i) (r i) ℓ V) ≤
      a * ((2 + 2 * η + C ^ 2 / 2) * C ^ 2) := h2
  have h6 : (second fun i ↦ Real.log (∫ u, Real.exp (-valueEnergy a L w (U i) (r i) ℓ u)
      ∂probHaar SU2Group)) ≤ a * ((2 * b + 16 * B + 4 * C ^ 2 * a) * C ^ 2) := h4
  have h7 : 0 ≤ a * C ^ 4 := mul_nonneg ha (by positivity)
  linarith only [h5, h6, h7]

end LinkLaw

end

end Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersFromAbove4D
