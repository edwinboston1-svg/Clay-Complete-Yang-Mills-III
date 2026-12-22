/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D
import Aperanton.BoxMarginalFirstAndSecondVariation4D
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The mean on a chart box, expanded in a bounded term with a remainder free of the dimension

Namespace `Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D`.

## What it binds

The box mean `boxProbExpect D lo hi W φ` of the library (the ratio of two iterated box
integrals, root 639), the box as a set `boxSet` with the Lebesgue integral over it (root 870),
and the local expansion of root 1975 (`tiltedMean_sub_coeffs_le`).

## What it proves

* `boxLaw D lo hi Q`: the Lebesgue measure of the box `[lo, hi]^D` tilted by `-Q`; for
  `lo < hi` and a continuous `Q` it is a probability measure (`isProbabilityMeasure_boxLaw`).
* `integral_boxLaw`: the integral under `boxLaw` of a function that equals a continuous `g` on
  the box is `boxIterIntegral (g exp (-Q)) / boxIterIntegral (exp (-Q))`.
* `tiltedMean_boxLaw_eq`: the mean of `φ` under the law `exp V d(boxLaw Q)` normalised is
  `boxProbExpect D lo hi (Q - V) φ`.
* `boxProbExpect_sub_coeffs_le`: THE EXPANSION ON A BOX. For continuous `Q`, `V`, `φ` with
  `|φ| ≤ a` and `|V| ≤ b` on the box, `2 ≤ R`, `R b ≤ 1/4` and every `K`:
  `|boxProbExpect D lo hi (Q - V) φ − ∑ k < K, boxCoeff D lo hi Q φ V k| ≤ 6 a / R ^ K`.
  The right side holds neither the dimension `D` nor the side of the box.
* `boxCoeff_zero`, `boxCoeff_one`: the coefficient of the order `0` is
  `boxProbExpect D lo hi Q φ`; the one of the order `1` is the covariance of `φ` and `V`
  under the box law of `Q`,
  `boxProbExpect Q (φ V) − boxProbExpect Q φ · boxProbExpect Q V`.
* `shielded_box_expansion`: if the box mean of `φ` under a potential `W` is within `δ` of
  its box mean under `Q - V`, then
  `|boxProbExpect D lo hi W φ − ∑ k < K, boxCoeff D lo hi Q φ V k| ≤ δ + 6 a / R ^ K`.

## How it is used

`Q` is the quadratic part of a chart potential on a box and `V` minus its non-quadratic part
inside a ball; `b` is the number of the local terms of the ball times the size of one term on
the box. The hypothesis of `shielded_box_expansion` is the fading of the exterior on chart
boxes (root 940, `puncturedBlockAnnulus_boxProbExpect_fading_and_ratio`).

## Its strength

Every dimension `D`, every box with `lo < hi`, continuous `Q`, `V`, `φ`; the bounds are asked
on the box alone.
-/

namespace Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D

open MeasureTheory Set
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxMarginalFirstAndSecondVariation4D (isCompact_boxSet)
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
  (boxIterIntegral_pos_of_continuous_pos)
open Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D

set_option autoImplicit false

noncomputable section

variable {D : ℕ} {lo hi : ℝ}

theorem measurableSet_boxSet (D : ℕ) (lo hi : ℝ) : MeasurableSet (boxSet D lo hi) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

theorem corner_mem_boxSet (D : ℕ) (h : lo ≤ hi) : (fun _ : Fin D ↦ lo) ∈ boxSet D lo hi := by
  unfold boxSet
  exact Set.mem_univ_pi.mpr fun _ ↦ ⟨le_rfl, h⟩

theorem volume_boxSet_ne_zero (D : ℕ) (h : lo < hi) :
    (volume : Measure (Fin D → ℝ)) (boxSet D lo hi) ≠ 0 := by
  unfold boxSet
  rw [volume_pi_pi]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  rw [Real.volume_Icc]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne'

/-- The law of the box with the potential `Q`: the Lebesgue measure of the box tilted by
    `-Q`. -/
def boxLaw (D : ℕ) (lo hi : ℝ) (Q : (Fin D → ℝ) → ℝ) : Measure (Fin D → ℝ) :=
  (volume.restrict (boxSet D lo hi)).tilted (fun x ↦ -Q x)

theorem isProbabilityMeasure_boxLaw (h : lo < hi) {Q : (Fin D → ℝ) → ℝ} (hQ : Continuous Q) :
    IsProbabilityMeasure (boxLaw D lo hi Q) := by
  have : NeZero ((volume : Measure (Fin D → ℝ)).restrict (boxSet D lo hi)) :=
    ⟨by rw [Ne, Measure.restrict_eq_zero]; exact volume_boxSet_ne_zero D h⟩
  exact isProbabilityMeasure_tilted
    ((Real.continuous_exp.comp hQ.neg).continuousOn.integrableOn_compact
      (isCompact_boxSet D lo hi))

/-- The integral under the box law of a function that is continuous on the box. -/
theorem integral_boxLaw (h : lo ≤ hi) {Q g : (Fin D → ℝ) → ℝ} (hQ : Continuous Q)
    (hg : Continuous g) {G : (Fin D → ℝ) → ℝ} (hG : ∀ x ∈ boxSet D lo hi, G x = g x) :
    ∫ x, G x ∂(boxLaw D lo hi Q) =
      boxIterIntegral D lo hi (fun x ↦ g x * Real.exp (-Q x)) /
        boxIterIntegral D lo hi (fun x ↦ Real.exp (-Q x)) := by
  have hZ : ∫ y in boxSet D lo hi, Real.exp (-Q y) =
      boxIterIntegral D lo hi (fun x ↦ Real.exp (-Q x)) :=
    (boxIterIntegral_eq_setIntegral h D (Real.continuous_exp.comp hQ.neg)).symm
  have hN : ∫ x in boxSet D lo hi, g x * Real.exp (-Q x) =
      boxIterIntegral D lo hi (fun x ↦ g x * Real.exp (-Q x)) :=
    (boxIterIntegral_eq_setIntegral h D (hg.mul (Real.continuous_exp.comp hQ.neg))).symm
  calc ∫ x, G x ∂(boxLaw D lo hi Q)
      = ∫ x in boxSet D lo hi,
          (Real.exp (-Q x) / ∫ y in boxSet D lo hi, Real.exp (-Q y)) • G x :=
        integral_tilted _ _
    _ = ∫ x in boxSet D lo hi, g x * Real.exp (-Q x) /
          boxIterIntegral D lo hi (fun x ↦ Real.exp (-Q x)) := by
        refine setIntegral_congr_fun (measurableSet_boxSet D lo hi) fun x hx ↦ ?_
        rw [hZ, smul_eq_mul, hG x hx]
        ring
    _ = boxIterIntegral D lo hi (fun x ↦ g x * Real.exp (-Q x)) /
          boxIterIntegral D lo hi (fun x ↦ Real.exp (-Q x)) := by
        rw [integral_div, hN]

/-- The mean under the box law of `Q` tilted by `V` is the box mean of the potential
    `Q - V`. -/
theorem tiltedMean_boxLaw_eq (h : lo < hi) {Q V φ : (Fin D → ℝ) → ℝ} (hQ : Continuous Q)
    (hV : Continuous V) (hφ : Continuous φ) :
    tiltedMean (boxLaw D lo hi Q) ((boxSet D lo hi).indicator φ)
        ((boxSet D lo hi).indicator V) =
      boxProbExpect D lo hi (fun x ↦ Q x - V x) φ := by
  have h1 := integral_boxLaw h.le hQ (g := fun x ↦ φ x * Real.exp (V x))
    (hφ.mul (Real.continuous_exp.comp hV))
    (G := fun x ↦ (boxSet D lo hi).indicator φ x *
      Real.exp ((boxSet D lo hi).indicator V x))
    (fun x hx ↦ by simp only [indicator_of_mem hx])
  have h2 := integral_boxLaw h.le hQ (g := fun x ↦ Real.exp (V x))
    (Real.continuous_exp.comp hV)
    (G := fun x ↦ Real.exp ((boxSet D lo hi).indicator V x))
    (fun x hx ↦ by simp only [indicator_of_mem hx])
  have hZ : 0 < boxIterIntegral D lo hi (fun x ↦ Real.exp (-Q x)) :=
    boxIterIntegral_pos_of_continuous_pos h D (Real.continuous_exp.comp hQ.neg)
      (fun x _ ↦ Real.exp_pos _)
  have e1 : (fun x ↦ φ x * Real.exp (V x) * Real.exp (-Q x)) =
      fun x ↦ φ x * Real.exp (-(Q x - V x)) := by
    funext x
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : (fun x ↦ Real.exp (V x) * Real.exp (-Q x)) =
      fun x ↦ Real.exp (-(Q x - V x)) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  beta_reduce at h1 h2
  rw [e1] at h1
  rw [e2] at h2
  unfold tiltedMean boxProbExpect
  rw [h1, h2]
  exact div_div_div_cancel_right₀ hZ.ne' _ _

/-- The Taylor coefficient of the order `k` of the box mean in the term `V`. -/
def boxCoeff (D : ℕ) (lo hi : ℝ) (Q φ V : (Fin D → ℝ) → ℝ) (k : ℕ) : ℝ :=
  tiltCoeff (boxLaw D lo hi Q) ((boxSet D lo hi).indicator φ)
    ((boxSet D lo hi).indicator V) k

theorem abs_indicator_le {f : (Fin D → ℝ) → ℝ} {c : ℝ} (h : lo ≤ hi)
    (hf : ∀ x ∈ boxSet D lo hi, |f x| ≤ c) (x : Fin D → ℝ) :
    |(boxSet D lo hi).indicator f x| ≤ c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hf _ (corner_mem_boxSet D h))
  by_cases hx : x ∈ boxSet D lo hi
  · rw [indicator_of_mem hx]
    exact hf x hx
  · rw [indicator_of_notMem hx, abs_zero]
    exact hc

/-- **The expansion on a box.** The box mean of the potential `Q - V` is its Taylor
    polynomial in `V` up to `6 a / R ^ K`; the bound holds neither the dimension nor the side
    of the box. -/
theorem boxProbExpect_sub_coeffs_le (h : lo < hi) {Q V φ : (Fin D → ℝ) → ℝ}
    (hQ : Continuous Q) (hV : Continuous V) (hφ : Continuous φ) {a b R : ℝ}
    (ha : ∀ x ∈ boxSet D lo hi, |φ x| ≤ a) (hb : ∀ x ∈ boxSet D lo hi, |V x| ≤ b)
    (hR : 2 ≤ R) (hRb : R * b ≤ 1 / 4) (K : ℕ) :
    |boxProbExpect D lo hi (fun x ↦ Q x - V x) φ -
        ∑ k ∈ Finset.range K, boxCoeff D lo hi Q φ V k| ≤ 6 * a / R ^ K := by
  have := isProbabilityMeasure_boxLaw (D := D) h hQ
  have hmain := tiltedMean_sub_coeffs_le (boxLaw D lo hi Q)
    (hφ.measurable.indicator (measurableSet_boxSet D lo hi))
    (hV.measurable.indicator (measurableSet_boxSet D lo hi))
    (abs_indicator_le h.le ha) (abs_indicator_le h.le hb) hR hRb K
  rw [tiltedMean_boxLaw_eq h hQ hV hφ] at hmain
  exact hmain

/-- The coefficient of the order `0` is the box mean of the potential `Q`. -/
theorem boxCoeff_zero (h : lo < hi) {Q V φ : (Fin D → ℝ) → ℝ} (hQ : Continuous Q)
    (hφ : Continuous φ) : boxCoeff D lo hi Q φ V 0 = boxProbExpect D lo hi Q φ := by
  have := isProbabilityMeasure_boxLaw (D := D) h hQ
  unfold boxCoeff
  rw [tiltCoeff_zero, integral_boxLaw h.le hQ hφ (G := (boxSet D lo hi).indicator φ)
    (fun x hx ↦ indicator_of_mem hx φ)]
  rfl

/-- The coefficient of the order `1` is the covariance of `φ` and `V` under the box law of
    `Q`. -/
theorem boxCoeff_one (h : lo < hi) {Q V φ : (Fin D → ℝ) → ℝ} (hQ : Continuous Q)
    (hV : Continuous V) (hφ : Continuous φ) {a b : ℝ}
    (ha : ∀ x ∈ boxSet D lo hi, |φ x| ≤ a) (hb : ∀ x ∈ boxSet D lo hi, |V x| ≤ b) :
    boxCoeff D lo hi Q φ V 1 =
      boxProbExpect D lo hi Q (fun x ↦ φ x * V x) -
        boxProbExpect D lo hi Q φ * boxProbExpect D lo hi Q V := by
  have := isProbabilityMeasure_boxLaw (D := D) h hQ
  unfold boxCoeff
  rw [tiltCoeff_one (boxLaw D lo hi Q)
    (hφ.measurable.indicator (measurableSet_boxSet D lo hi))
    (hV.measurable.indicator (measurableSet_boxSet D lo hi))
    (abs_indicator_le h.le ha) (abs_indicator_le h.le hb)]
  rw [integral_boxLaw h.le hQ (g := fun x ↦ φ x * V x) (hφ.mul hV)
      (G := fun x ↦ (boxSet D lo hi).indicator φ x * (boxSet D lo hi).indicator V x)
      (fun x hx ↦ by simp only [indicator_of_mem hx]),
    integral_boxLaw h.le hQ hφ (G := (boxSet D lo hi).indicator φ)
      (fun x hx ↦ indicator_of_mem hx φ),
    integral_boxLaw h.le hQ hV (G := (boxSet D lo hi).indicator V)
      (fun x hx ↦ indicator_of_mem hx V)]
  rfl

/-- **The expansion on a box under a second potential.** If the box mean of `φ` under `W` is
    within `δ` of its box mean under `Q - V`, the expansion in `V` holds for `W` up to
    `δ + 6 a / R ^ K`. -/
theorem shielded_box_expansion (h : lo < hi) {Q V φ W : (Fin D → ℝ) → ℝ}
    (hQ : Continuous Q) (hV : Continuous V) (hφ : Continuous φ) {a b R δ : ℝ}
    (ha : ∀ x ∈ boxSet D lo hi, |φ x| ≤ a) (hb : ∀ x ∈ boxSet D lo hi, |V x| ≤ b)
    (hR : 2 ≤ R) (hRb : R * b ≤ 1 / 4) (K : ℕ)
    (hshield : |boxProbExpect D lo hi W φ -
      boxProbExpect D lo hi (fun x ↦ Q x - V x) φ| ≤ δ) :
    |boxProbExpect D lo hi W φ - ∑ k ∈ Finset.range K, boxCoeff D lo hi Q φ V k| ≤
      δ + 6 * a / R ^ K := by
  have hm := boxProbExpect_sub_coeffs_le h hQ hV hφ ha hb hR hRb K
  calc |boxProbExpect D lo hi W φ - ∑ k ∈ Finset.range K, boxCoeff D lo hi Q φ V k|
      = |(boxProbExpect D lo hi W φ - boxProbExpect D lo hi (fun x ↦ Q x - V x) φ) +
          (boxProbExpect D lo hi (fun x ↦ Q x - V x) φ -
            ∑ k ∈ Finset.range K, boxCoeff D lo hi Q φ V k)| := by ring_nf
    _ ≤ |boxProbExpect D lo hi W φ - boxProbExpect D lo hi (fun x ↦ Q x - V x) φ| +
          |boxProbExpect D lo hi (fun x ↦ Q x - V x) φ -
            ∑ k ∈ Finset.range K, boxCoeff D lo hi Q φ V k| := abs_add_le _ _
    _ ≤ δ + 6 * a / R ^ K := add_le_add hshield hm

end

end Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
