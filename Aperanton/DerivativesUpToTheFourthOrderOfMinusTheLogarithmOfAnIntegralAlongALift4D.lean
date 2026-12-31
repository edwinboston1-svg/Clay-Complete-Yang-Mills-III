/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
/-!
# The derivatives up to the fourth order of minus the logarithm of an integral along a lift

Namespace `Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`haarFreeEnergy`, `haarFibreMean`, `configRightMul`, `configRightMul_one`, `configRightMul_add`,
`measurePreserving_configRightMul_linkHaar4D`, `hasDerivAt_of_translate` (root 995);
`linkHaar4D`, `Link4D` (the frame of the library).

## What it proves

On a probability space with the measure `μ`; `Φ τ` a potential that depends on a real
parameter; `T k` maps that keep the measure, `T 0` the identity; a joint derivative along the
moves is the derivative in `h` of `A (τ + h) (T h ω)`.

1. `BddMeas`, `BddFam` (bounded measurable functions and families) with their rules;
   `potMean μ Φ A`, the mean of `A` under the weight `exp (-Φ)`; `potFree μ Φ`, minus the
   logarithm of the integral of `exp (-Φ)`; `potCov`, `potCum3`, `potCum4`, the covariance and
   the third and fourth cumulants; the rules of the mean; the mean and the free energy are
   unchanged by a map that keeps the measure.
2. `hasDerivAt_potMean_param`; `AlongLift` with `alongLift_of_flow`, `alongLift_add`,
   `alongLift_mul`; `hasDerivAt_potMean_alongLift`: THE DERIVATIVE OF THE MEAN OF ANY
   OBSERVABLE ALONG A LIFT is the mean of its joint derivative less its covariance with the
   joint derivative of the potential.
3. With `J₁, …, J₄` the joint derivatives of the potential of the orders one to four, the free
   energy along the parameter has the derivatives

       first   E J₁                                             (hasDerivAt_potFree_alongLift)
       second  E J₂ - Var J₁                                    (hasDerivAt_potFree_second)
       third   E J₃ - 3 Cov (J₂, J₁) + κ₃ (J₁)                  (hasDerivAt_potFree_third)
       fourth  E J₄ - 4 Cov (J₃, J₁) - 3 Var J₂ + 6 κ₃ (J₂, J₁, J₁) - κ₄ (J₁)
                                                                (hasDerivAt_potFree_fourth).

   THE LIFT IS FREE: every choice of the moves gives the same derivatives. THE DERIVATIVE OF THE
   ORDER `k` OF THE FREE ENERGY READS THE JOINT DERIVATIVES UP TO THE ORDER `k`.
4. `potMean_mul_sq_le`, `abs_potMean_mul_le` (Cauchy and Schwarz); `potCov_eq_centred`,
   `potCum3_eq_centred`, `potCum4_eq_centred` (the cumulants by the centred functions);
   `abs_potCov_le`, `abs_potCum3_le`, `abs_potCum4_le`; and

       |third - E J₃| ≤ 3 √(Var J₂) √(Var J₁) + √(Var J₁) √M₄,
       |fourth - E J₄| ≤ 4 √(Var J₃) √(Var J₁) + 3 Var J₂ + 6 √(Var J₂) √M₄ + 3 M₄,

   `M₄` the fourth centred moment of `J₁` (`abs_potThird_sub_mean_le`,
   `abs_potFourth_sub_mean_le`); `potSecond_le`: the second derivative is at most `E J₂` along
   every lift.
5. `haarFreeEnergy_eq_potFree`, `bddMeas_of_continuous_config`,
   `hasDerivAt_haarFreeEnergy_four_orders`: the four derivatives for the links of a lattice under
   the Haar measure along a one-parameter right move.

## The row

On file before this module, read on 2026-12-25. Root 995 (with its proofs): the first and the
second derivative along a lift for the configurations of one lattice under the Haar measure,
the observable being the joint derivative of the potential. Root 1252 (with its proof): the
first two derivatives of the logarithm of an integral of exponentials on a compact space, the
points at rest. Root 987 (its two statements): under a weight of Wilson's measure and with the
points at rest, the derivative of the mean of a moving observable, and the derivative of the
covariance of a fixed observable with the derivative of the exponent, a covariance plus a
mixed third cumulant. Root 1061 (its first statement): the derivative of a fibre mean in a
dial. Here the space is any probability space (a trajectory of several lattices is one), the
observable is any bounded family, the lift is any family of maps that keep the measure, and
the free energy has its derivatives up to the fourth order, with the bounds of their
cumulants.

## The constants at the values the hypotheses force

The constants of the bounds are the numbers 3, 4, 6 of the cumulants and 3 of
`|κ₄| ≤ 3 M₄` (from `κ₄ = M₄ - 3 (Var)²` and `(Var)² ≤ M₄`). At a fair sign (`J₁ = ±1` with the
weights one half): `Var = 1`, `M₄ = 1`, `κ₄ = -2`: the bound reads `2 ≤ 3`. WHAT THE BOUNDS ARE
FOR: with a lift that solves the linearised equation of the fibre, `J₁` has no term of the
first order in the fluctuation `x`; at a stiffness `κ` its fluctuation is `κ |x|²`, of the
order one, that of `J₂` and `J₃` is `κ |x|`, of the order `√κ`: the rest of the third
derivative is of the order `√κ` and that of the fourth of the order `κ`, against means of the
order `κ`.

## The controls

`Φ τ = τ A` with the points at rest: `J₁ = A`, `J₂ = J₃ = J₄ = 0`, and the derivatives of
`-log E exp (-τ A)` are `E A`, `-Var A`, `κ₃ (A)`, `-κ₄ (A)`. `J₁` a constant: `Var = M₄ = 0`,
and the third and fourth derivatives are `E J₃` and `E J₄ - 3 Var J₂`. `A` constant in
`hasDerivAt_potMean_alongLift`: the covariance is zero and so is the derivative.

## The field it works towards

The induction over the levels in the form of the plan page of the wall, section 24.76, item 3:
minus the logarithm of the weight of the next level is the free energy of a trajectory whose
potential is minus the logarithm of the weight of the level plus the kernels; its derivative of
the order `k` along a coarse direction reads, along any lift, the derivatives up to the order `k`
at the level, so that a class of weights with bounds of the orders two to four in units of the
stiffness loses no order in a step. For the chart modulus of the weight of every level (the
ingredient (iii-a) of root 845; parts (d1), (d2) of the rung theorem, the plan of the seven
statements, section 3), the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the
second premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`BddMeas`; `BddFam`; `AlongLift`; `potMean`; `potFree`; `potCov`; `potCum3`; `potCum4`;
`potSecond`; `potThird`; `potFourth`; `potFourthMoment`; the rules `bddMeas_*`, `bddFam_*`,
`alongLift_*`, `potMean_*`; `integrable_of_bddMeas`; `hasDerivAt_potMean_param`;
`hasDerivAt_potMean_alongLift`; `hasDerivAt_potFree_alongLift`; `hasDerivAt_potFree_second`;
`hasDerivAt_potFree_third`; `hasDerivAt_potFree_fourth`; `abs_potCov_le`; `abs_potCum3_le`;
`abs_potCum4_le`; `potSecond_le`; `abs_potThird_sub_mean_le`; `abs_potFourth_sub_mean_le`;
`hasDerivAt_haarFreeEnergy_four_orders`.

## The domain of the statements

Every measurable space with a probability measure; families bounded uniformly in the
parameter and the point, measurable at each parameter; every family of maps that keep the
measure with `T 0` the identity. Statement 5: every compact second countable Hausdorff group,
every box with positive sides, every one-parameter curve of configurations.
-/

set_option autoImplicit false

namespace Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.FineFibreGaussianShift4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D

noncomputable section

open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D

/-! ## Section 1. The joint derivative of a family along moves -/

section Lift

variable {Ω : Type*}

/-- **The function `A₁` is the joint derivative of the function `A` along the moves `T`**: at
    every base time `τ` the function `h ↦ A (τ + h) (T h ω)` has at `k` the derivative
    `A₁ (τ + k) (T k ω)`. -/
def AlongLift (T : ℝ → Ω → Ω) (A A₁ : ℝ → Ω → ℝ) : Prop :=
  ∀ (τ k : ℝ) (ω : Ω), HasDerivAt (fun h : ℝ ↦ A (τ + h) (T h ω)) (A₁ (τ + k) (T k ω)) k

/-- For moves with `T (k + r) = T r ∘ T k` the joint derivative at `0` gives it at every
    time. -/
theorem alongLift_of_flow {T : ℝ → Ω → Ω} (hT : ∀ (k r : ℝ) (ω : Ω), T (k + r) ω = T r (T k ω))
    {A A₁ : ℝ → Ω → ℝ}
    (hd : ∀ (τ : ℝ) (ω : Ω), HasDerivAt (fun h : ℝ ↦ A (τ + h) (T h ω)) (A₁ τ ω) 0) :
    AlongLift T A A₁ := by
  intro τ k ω
  have hsub : HasDerivAt (fun h : ℝ ↦ h - k) 1 k := (hasDerivAt_id k).sub_const k
  have h0 : HasDerivAt (fun h : ℝ ↦ A (τ + k + h) (T h (T k ω))) (A₁ (τ + k) (T k ω))
      ((fun h : ℝ ↦ h - k) k) := by
    change HasDerivAt (fun h : ℝ ↦ A (τ + k + h) (T h (T k ω))) (A₁ (τ + k) (T k ω)) (k - k)
    rw [sub_self]
    exact hd (τ + k) (T k ω)
  have h1 : HasDerivAt ((fun r : ℝ ↦ A (τ + k + r) (T r (T k ω))) ∘ fun h : ℝ ↦ h - k)
      (A₁ (τ + k) (T k ω) * 1) k := HasDerivAt.comp k h0 hsub
  refine (h1.congr_deriv (mul_one _)).congr_of_eventuallyEq (Eventually.of_forall fun h ↦ ?_)
  change A (τ + h) (T h ω) = A (τ + k + (h - k)) (T (h - k) (T k ω))
  rw [← hT, (by ring : τ + k + (h - k) = τ + h), (by ring : k + (h - k) = h)]

theorem alongLift_add {T : ℝ → Ω → Ω} {A A₁ B B₁ : ℝ → Ω → ℝ} (hA : AlongLift T A A₁)
    (hB : AlongLift T B B₁) :
    AlongLift T (fun τ ω ↦ A τ ω + B τ ω) (fun τ ω ↦ A₁ τ ω + B₁ τ ω) :=
  fun τ k ω ↦ (hA τ k ω).add (hB τ k ω)

theorem alongLift_mul {T : ℝ → Ω → Ω} {A A₁ B B₁ : ℝ → Ω → ℝ} (hA : AlongLift T A A₁)
    (hB : AlongLift T B B₁) :
    AlongLift T (fun τ ω ↦ A τ ω * B τ ω)
      (fun τ ω ↦ A₁ τ ω * B τ ω + A τ ω * B₁ τ ω) :=
  fun τ k ω ↦ (hA τ k ω).mul (hB τ k ω)

end Lift

/-! ## Section 2. Bounded measurable functions and families, and the mean under a potential -/

section Potential

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A measurable function with a bound. -/
def BddMeas (A : Ω → ℝ) : Prop := Measurable A ∧ ∃ C : ℝ, ∀ ω, |A ω| ≤ C

/-- A family of measurable functions in a real parameter with one bound. -/
def BddFam (A : ℝ → Ω → ℝ) : Prop := (∀ τ, Measurable (A τ)) ∧ ∃ C : ℝ, ∀ τ ω, |A τ ω| ≤ C

theorem bddMeas_const (c : ℝ) : BddMeas (fun _ : Ω ↦ c) :=
  ⟨measurable_const, |c|, fun _ ↦ le_refl _⟩

theorem bddMeas_add {A B : Ω → ℝ} (hA : BddMeas A) (hB : BddMeas B) :
    BddMeas (fun ω ↦ A ω + B ω) := by
  obtain ⟨hAm, a, ha⟩ := hA
  obtain ⟨hBm, b, hb⟩ := hB
  exact ⟨hAm.add hBm, a + b, fun ω ↦ (abs_add_le _ _).trans (add_le_add (ha ω) (hb ω))⟩

theorem bddMeas_mul {A B : Ω → ℝ} (hA : BddMeas A) (hB : BddMeas B) :
    BddMeas (fun ω ↦ A ω * B ω) := by
  obtain ⟨hAm, a, ha⟩ := hA
  obtain ⟨hBm, b, hb⟩ := hB
  refine ⟨hAm.mul hBm, a * b, fun ω ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha ω) (hb ω) (abs_nonneg _) ((abs_nonneg _).trans (ha ω))

theorem bddMeas_const_mul (c : ℝ) {A : Ω → ℝ} (hA : BddMeas A) :
    BddMeas (fun ω ↦ c * A ω) := bddMeas_mul (bddMeas_const c) hA

theorem bddMeas_sub_const {A : Ω → ℝ} (hA : BddMeas A) (c : ℝ) :
    BddMeas (fun ω ↦ A ω - c) := by
  have h := bddMeas_add hA (bddMeas_const (Ω := Ω) (-c))
  have e : (fun ω ↦ A ω - c) = fun ω ↦ A ω + -c := funext fun ω ↦ sub_eq_add_neg _ _
  rw [e]
  exact h

theorem bddMeas_exp_neg {Φ : Ω → ℝ} (hΦ : BddMeas Φ) :
    BddMeas (fun ω ↦ Real.exp (-Φ ω)) := by
  obtain ⟨hm, c, hc⟩ := hΦ
  refine ⟨Real.measurable_exp.comp hm.neg, Real.exp c, fun ω ↦ ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hc ω))

/-- A bounded measurable function is integrable under a finite measure. -/
theorem integrable_of_bddMeas (μ : Measure Ω) [IsFiniteMeasure μ] {A : Ω → ℝ}
    (hA : BddMeas A) : Integrable A μ := by
  obtain ⟨hm, c, hc⟩ := hA
  refine Integrable.of_bound hm.aestronglyMeasurable c (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hc ω

theorem bddMeas_of_bddFam {A : ℝ → Ω → ℝ} (hA : BddFam A) (τ : ℝ) : BddMeas (A τ) :=
  ⟨hA.1 τ, hA.2.choose, fun ω ↦ hA.2.choose_spec τ ω⟩

theorem bddFam_const (c : ℝ) : BddFam (fun (_ : ℝ) (_ : Ω) ↦ c) :=
  ⟨fun _ ↦ measurable_const, |c|, fun _ _ ↦ le_refl _⟩

theorem bddFam_add {A B : ℝ → Ω → ℝ} (hA : BddFam A) (hB : BddFam B) :
    BddFam (fun τ ω ↦ A τ ω + B τ ω) := by
  obtain ⟨hAm, a, ha⟩ := hA
  obtain ⟨hBm, b, hb⟩ := hB
  exact ⟨fun τ ↦ (hAm τ).add (hBm τ), a + b, fun τ ω ↦
    (abs_add_le _ _).trans (add_le_add (ha τ ω) (hb τ ω))⟩

theorem bddFam_mul {A B : ℝ → Ω → ℝ} (hA : BddFam A) (hB : BddFam B) :
    BddFam (fun τ ω ↦ A τ ω * B τ ω) := by
  obtain ⟨hAm, a, ha⟩ := hA
  obtain ⟨hBm, b, hb⟩ := hB
  refine ⟨fun τ ↦ (hAm τ).mul (hBm τ), a * b, fun τ ω ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha τ ω) (hb τ ω) (abs_nonneg _) ((abs_nonneg _).trans (ha τ ω))

theorem bddFam_neg {A : ℝ → Ω → ℝ} (hA : BddFam A) : BddFam (fun τ ω ↦ -A τ ω) := by
  obtain ⟨hAm, a, ha⟩ := hA
  refine ⟨fun τ ↦ (hAm τ).neg, a, fun τ ω ↦ ?_⟩
  rw [abs_neg]
  exact ha τ ω

theorem bddFam_exp_neg {Φ : ℝ → Ω → ℝ} (hΦ : BddFam Φ) :
    BddFam (fun τ ω ↦ Real.exp (-Φ τ ω)) := by
  obtain ⟨hm, c, hc⟩ := hΦ
  refine ⟨fun τ ↦ Real.measurable_exp.comp (hm τ).neg, Real.exp c, fun τ ω ↦ ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hc τ ω))

/-- A family read at the time `t + h` at the point moved by `T h`. -/
theorem bddFam_moved {T : ℝ → Ω → Ω} (hT : ∀ k, Measurable (T k)) {A : ℝ → Ω → ℝ}
    (hA : BddFam A) (t : ℝ) : BddFam (fun h ω ↦ A (t + h) (T h ω)) := by
  obtain ⟨hm, c, hc⟩ := hA
  exact ⟨fun h ↦ (hm (t + h)).comp (hT h), c, fun h ω ↦ hc _ _⟩

/-- **The mean of `A` under the weight `exp (-Φ)`** against a measure. -/
def potMean (μ : Measure Ω) (Φ A : Ω → ℝ) : ℝ :=
  (∫ ω, Real.exp (-Φ ω) * A ω ∂μ) / ∫ ω, Real.exp (-Φ ω) ∂μ

/-- **The free energy**: minus the logarithm of the integral of `exp (-Φ)`. -/
def potFree (μ : Measure Ω) (Φ : Ω → ℝ) : ℝ := -Real.log (∫ ω, Real.exp (-Φ ω) ∂μ)

/-- The covariance of two functions under the weight `exp (-Φ)`. -/
def potCov (μ : Measure Ω) (Φ A B : Ω → ℝ) : ℝ :=
  potMean μ Φ (fun ω ↦ A ω * B ω) - potMean μ Φ A * potMean μ Φ B

/-- The third cumulant of three functions under the weight `exp (-Φ)`. -/
def potCum3 (μ : Measure Ω) (Φ A B C : Ω → ℝ) : ℝ :=
  potMean μ Φ (fun ω ↦ A ω * B ω * C ω) - potMean μ Φ (fun ω ↦ A ω * B ω) * potMean μ Φ C -
    potMean μ Φ (fun ω ↦ A ω * C ω) * potMean μ Φ B -
    potMean μ Φ (fun ω ↦ B ω * C ω) * potMean μ Φ A +
    2 * potMean μ Φ A * potMean μ Φ B * potMean μ Φ C

/-- The fourth cumulant of a function under the weight `exp (-Φ)`. -/
def potCum4 (μ : Measure Ω) (Φ A : Ω → ℝ) : ℝ :=
  potMean μ Φ (fun ω ↦ A ω * A ω * A ω * A ω) -
    4 * potMean μ Φ (fun ω ↦ A ω * A ω * A ω) * potMean μ Φ A -
    3 * potMean μ Φ (fun ω ↦ A ω * A ω) * potMean μ Φ (fun ω ↦ A ω * A ω) +
    12 * potMean μ Φ (fun ω ↦ A ω * A ω) * potMean μ Φ A * potMean μ Φ A -
    6 * potMean μ Φ A * potMean μ Φ A * potMean μ Φ A * potMean μ Φ A

/-- The integral of `exp (-Φ)` is positive for a bounded measurable potential. -/
theorem potInt_pos (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ : Ω → ℝ} (hΦ : BddMeas Φ) :
    0 < ∫ ω, Real.exp (-Φ ω) ∂μ :=
  integral_exp_pos (integrable_of_bddMeas μ (bddMeas_exp_neg hΦ))

theorem potMean_const (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ : Ω → ℝ} (hΦ : BddMeas Φ)
    (c : ℝ) : potMean μ Φ (fun _ ↦ c) = c := by
  unfold potMean
  rw [integral_mul_const, div_eq_iff (potInt_pos μ hΦ).ne']
  exact mul_comm _ _

theorem potMean_add (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ A B : Ω → ℝ}
    (hΦ : BddMeas Φ) (hA : BddMeas A) (hB : BddMeas B) :
    potMean μ Φ (fun ω ↦ A ω + B ω) = potMean μ Φ A + potMean μ Φ B := by
  have e : (fun ω ↦ Real.exp (-Φ ω) * (A ω + B ω)) =
      fun ω ↦ Real.exp (-Φ ω) * A ω + Real.exp (-Φ ω) * B ω := funext fun ω ↦ mul_add _ _ _
  unfold potMean
  rw [e, integral_add (integrable_of_bddMeas μ (bddMeas_mul (bddMeas_exp_neg hΦ) hA))
    (integrable_of_bddMeas μ (bddMeas_mul (bddMeas_exp_neg hΦ) hB)), add_div]

theorem potMean_const_mul (μ : Measure Ω) (Φ A : Ω → ℝ) (c : ℝ) :
    potMean μ Φ (fun ω ↦ c * A ω) = c * potMean μ Φ A := by
  have e : (fun ω ↦ Real.exp (-Φ ω) * (c * A ω)) =
      fun ω ↦ c * (Real.exp (-Φ ω) * A ω) := funext fun ω ↦ mul_left_comm _ _ _
  unfold potMean
  rw [e, integral_const_mul, mul_div_assoc]

/-- A multiple of one function plus another: the form in which the expansions below are read. -/
theorem potMean_mul_add (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ A B : Ω → ℝ}
    (hΦ : BddMeas Φ) (hA : BddMeas A) (hB : BddMeas B) (c : ℝ) :
    potMean μ Φ (fun ω ↦ c * A ω + B ω) = c * potMean μ Φ A + potMean μ Φ B := by
  rw [potMean_add μ hΦ (bddMeas_const_mul c hA) hB, potMean_const_mul]

theorem potMean_nonneg (μ : Measure Ω) (Φ : Ω → ℝ) {A : Ω → ℝ} (hA : ∀ ω, 0 ≤ A ω) :
    0 ≤ potMean μ Φ A :=
  div_nonneg (integral_nonneg fun ω ↦ mul_nonneg (Real.exp_pos _).le (hA ω))
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- **The mean is unchanged by a map that keeps the measure**, applied to the potential and to
    the function. -/
theorem potMean_comp_of_measurePreserving (μ : Measure Ω) {T₀ : Ω → Ω}
    (hT : MeasurePreserving T₀ μ μ) {Φ A : Ω → ℝ} (hΦ : Measurable Φ) (hA : Measurable A) :
    potMean μ (fun ω ↦ Φ (T₀ ω)) (fun ω ↦ A (T₀ ω)) = potMean μ Φ A := by
  have key : ∀ {F : Ω → ℝ}, Measurable F → ∫ ω, F (T₀ ω) ∂μ = ∫ ω, F ω ∂μ := fun {F} hF ↦ by
    have h := integral_map (μ := μ) hT.measurable.aemeasurable (f := F)
      hF.aestronglyMeasurable
    rw [hT.map_eq] at h
    exact h.symm
  have h1 := key ((Real.measurable_exp.comp hΦ.neg).mul hA)
  have h2 := key (Real.measurable_exp.comp hΦ.neg)
  change (∫ ω, Real.exp (-Φ (T₀ ω)) * A (T₀ ω) ∂μ) / (∫ ω, Real.exp (-Φ (T₀ ω)) ∂μ) =
    (∫ ω, Real.exp (-Φ ω) * A ω ∂μ) / ∫ ω, Real.exp (-Φ ω) ∂μ
  exact congrArg₂ (fun x y : ℝ ↦ x / y) h1 h2

/-- The free energy is unchanged by a map that keeps the measure. -/
theorem potFree_comp_of_measurePreserving (μ : Measure Ω) {T₀ : Ω → Ω}
    (hT : MeasurePreserving T₀ μ μ) {Φ : Ω → ℝ} (hΦ : Measurable Φ) :
    potFree μ (fun ω ↦ Φ (T₀ ω)) = potFree μ Φ := by
  have hF : Measurable (fun ω ↦ Real.exp (-Φ ω)) := Real.measurable_exp.comp hΦ.neg
  have h := integral_map (μ := μ) hT.measurable.aemeasurable
    (f := fun ω ↦ Real.exp (-Φ ω)) hF.aestronglyMeasurable
  rw [hT.map_eq] at h
  unfold potFree
  rw [h]

/-! ## Section 3. The derivative of a mean in a parameter, and along a lift -/

/-- The derivative of the integral of a function against the weight of a potential. -/
theorem hasDerivAt_potInt_param (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Ψ Ψ₁ D D₁ : ℝ → Ω → ℝ} (hΨ : BddFam Ψ) (hΨ₁ : BddFam Ψ₁) (hD : BddFam D)
    (hD₁ : BddFam D₁) (dΨ : ∀ h ω, HasDerivAt (fun r : ℝ ↦ Ψ r ω) (Ψ₁ h ω) h)
    (dD : ∀ h ω, HasDerivAt (fun r : ℝ ↦ D r ω) (D₁ h ω) h) (h₀ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∫ ω, Real.exp (-Ψ r ω) * D r ω ∂μ)
      ((∫ ω, Real.exp (-Ψ h₀ ω) * D₁ h₀ ω ∂μ) -
        ∫ ω, Real.exp (-Ψ h₀ ω) * (D h₀ ω * Ψ₁ h₀ ω) ∂μ) h₀ := by
  have hE := bddFam_exp_neg hΨ
  have hF := bddFam_mul hE hD
  have hP := bddFam_mul hE hD₁
  have hQ := bddFam_mul hE (bddFam_mul hD hΨ₁)
  have hF' := bddFam_add hP (bddFam_neg hQ)
  obtain ⟨hF'm, c, hc⟩ := hF'
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun (r : ℝ) (ω : Ω) ↦ Real.exp (-Ψ r ω) * D r ω)
    (F' := fun (r : ℝ) (ω : Ω) ↦ Real.exp (-Ψ r ω) * D₁ r ω +
      -(Real.exp (-Ψ r ω) * (D r ω * Ψ₁ r ω)))
    (x₀ := h₀) (bound := fun _ ↦ c) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun r ↦ (hF.1 r).aestronglyMeasurable)
    (integrable_of_bddMeas μ (bddMeas_of_bddFam hF h₀))
    (hF'm h₀).aestronglyMeasurable
    (Eventually.of_forall fun ω r _ ↦ by
      rw [Real.norm_eq_abs]
      exact hc r ω)
    (integrable_const c)
    (Eventually.of_forall fun ω r _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-Ψ r ω)) (Real.exp (-Ψ r ω) * -Ψ₁ r ω) r :=
        (dΨ r ω).neg.exp
      exact (h1.mul (dD r ω)).congr_deriv (by ring))).2
  refine h.congr_deriv ?_
  rw [integral_add (integrable_of_bddMeas μ (bddMeas_of_bddFam hP h₀))
    (integrable_of_bddMeas μ (bddMeas_of_bddFam (bddFam_neg hQ) h₀)), integral_neg,
    ← sub_eq_add_neg]

/-- The derivative of the integral of the weight of a potential. -/
theorem hasDerivAt_potWeight_param (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Ψ Ψ₁ : ℝ → Ω → ℝ} (hΨ : BddFam Ψ) (hΨ₁ : BddFam Ψ₁)
    (dΨ : ∀ h ω, HasDerivAt (fun r : ℝ ↦ Ψ r ω) (Ψ₁ h ω) h) (h₀ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∫ ω, Real.exp (-Ψ r ω) ∂μ)
      (-∫ ω, Real.exp (-Ψ h₀ ω) * Ψ₁ h₀ ω ∂μ) h₀ := by
  have h := hasDerivAt_potInt_param μ hΨ hΨ₁ (bddFam_const (Ω := Ω) 1)
    (bddFam_const (Ω := Ω) 0) dΨ (fun h _ ↦ hasDerivAt_const h (1 : ℝ)) h₀
  have e : ∀ r : ℝ, (∫ ω, Real.exp (-Ψ r ω) ∂μ) = ∫ ω, Real.exp (-Ψ r ω) * (1 : ℝ) ∂μ :=
    fun r ↦ by simp only [mul_one]
  refine (h.congr_of_eventuallyEq (Eventually.of_forall e)).congr_deriv ?_
  simp only [mul_zero, integral_zero, one_mul, zero_sub]

/-- **THE DERIVATIVE OF A MEAN IN A PARAMETER**: the mean of the derivative of the function
    less the covariance of the function with the derivative of the potential. -/
theorem hasDerivAt_potMean_param (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Ψ Ψ₁ B B₁ : ℝ → Ω → ℝ} (hΨ : BddFam Ψ) (hΨ₁ : BddFam Ψ₁) (hB : BddFam B)
    (hB₁ : BddFam B₁) (dΨ : ∀ h ω, HasDerivAt (fun r : ℝ ↦ Ψ r ω) (Ψ₁ h ω) h)
    (dB : ∀ h ω, HasDerivAt (fun r : ℝ ↦ B r ω) (B₁ h ω) h) (h₀ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ potMean μ (Ψ r) (B r))
      (potMean μ (Ψ h₀) (B₁ h₀) - potCov μ (Ψ h₀) (B h₀) (Ψ₁ h₀)) h₀ := by
  have hZ : (∫ ω, Real.exp (-Ψ h₀ ω) ∂μ) ≠ 0 :=
    (potInt_pos μ (bddMeas_of_bddFam hΨ h₀)).ne'
  have hN := hasDerivAt_potInt_param μ hΨ hΨ₁ hB hB₁ dΨ dB h₀
  have hD := hasDerivAt_potWeight_param μ hΨ hΨ₁ dΨ h₀
  refine (hN.div hD hZ).congr_deriv ?_
  unfold potCov potMean
  field_simp
  ring

/-- **THE DERIVATIVE OF THE MEAN OF ANY OBSERVABLE ALONG A LIFT.** For moves `T k` that keep
    the measure, `T 0` the identity: the mean of `A τ` under the potential `Φ τ` has at `t` the
    derivative

        mean of A₁ - Cov (A, J),

    `A₁` and `J` the joint derivatives of `A` and of `Φ` along the moves. The moves are free:
    every choice gives the same derivative. -/
theorem hasDerivAt_potMean_alongLift (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ → Ω → Ω} (hT : ∀ k, MeasurePreserving (T k) μ μ) (hT0 : ∀ ω, T 0 ω = ω)
    {Φ J A A₁ : ℝ → Ω → ℝ} (hΦ : BddFam Φ) (hJ : BddFam J) (hA : BddFam A) (hA₁ : BddFam A₁)
    (dΦ : AlongLift T Φ J) (dA : AlongLift T A A₁) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ potMean μ (Φ τ) (A τ))
      (potMean μ (Φ t) (A₁ t) - potCov μ (Φ t) (A t) (J t)) t := by
  have hTm : ∀ k, Measurable (T k) := fun k ↦ (hT k).measurable
  have h := hasDerivAt_potMean_param μ (bddFam_moved hTm hΦ t) (bddFam_moved hTm hJ t)
    (bddFam_moved hTm hA t) (bddFam_moved hTm hA₁ t) (dΦ t) (dA t) 0
  have e : ∀ B : ℝ → Ω → ℝ, (fun ω ↦ B (t + 0) (T 0 ω)) = B t := fun B ↦
    funext fun ω ↦ by rw [add_zero, hT0]
  have hfun : ∀ k : ℝ, potMean μ (Φ (t + k)) (A (t + k)) =
      potMean μ (fun ω ↦ Φ (t + k) (T k ω)) (fun ω ↦ A (t + k) (T k ω)) := fun k ↦
    (potMean_comp_of_measurePreserving μ (hT k) (hΦ.1 (t + k)) (hA.1 (t + k))).symm
  refine hasDerivAt_of_translate (f := fun τ : ℝ ↦ potMean μ (Φ τ) (A τ)) ?_
  refine (h.congr_of_eventuallyEq (Eventually.of_forall hfun)).congr_deriv ?_
  rw [e Φ, e A₁, e A, e J]

/-- **THE FIRST DERIVATIVE OF THE FREE ENERGY ALONG A LIFT** is the mean of the joint
    derivative of the potential. -/
theorem hasDerivAt_potFree_alongLift (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ → Ω → Ω} (hT : ∀ k, MeasurePreserving (T k) μ μ) (hT0 : ∀ ω, T 0 ω = ω)
    {Φ J : ℝ → Ω → ℝ} (hΦ : BddFam Φ) (hJ : BddFam J) (dΦ : AlongLift T Φ J) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ potFree μ (Φ τ)) (potMean μ (Φ t) (J t)) t := by
  have hTm : ∀ k, Measurable (T k) := fun k ↦ (hT k).measurable
  have hmv := bddFam_moved hTm hΦ t
  have h := hasDerivAt_potWeight_param μ hmv (bddFam_moved hTm hJ t) (dΦ t) 0
  have hZ := (potInt_pos μ (bddMeas_of_bddFam hmv 0)).ne'
  have hlog := (h.log hZ).neg
  have e : ∀ B : ℝ → Ω → ℝ, (fun ω ↦ B (t + 0) (T 0 ω)) = B t := fun B ↦
    funext fun ω ↦ by rw [add_zero, hT0]
  have hfun : ∀ k : ℝ, potFree μ (Φ (t + k)) =
      -Real.log (∫ ω, Real.exp (-Φ (t + k) (T k ω)) ∂μ) := fun k ↦
    (potFree_comp_of_measurePreserving μ (hT k) (hΦ.1 (t + k))).symm
  refine hasDerivAt_of_translate (f := fun τ : ℝ ↦ potFree μ (Φ τ)) ?_
  refine (hlog.congr_of_eventuallyEq (Eventually.of_forall hfun)).congr_deriv ?_
  rw [neg_div, neg_neg]
  change potMean μ (fun ω ↦ Φ (t + 0) (T 0 ω)) (fun ω ↦ J (t + 0) (T 0 ω)) = _
  rw [e Φ, e J]

/-! ## Section 4. The derivatives of the second, the third and the fourth order -/

/-- The second derivative of a free energy along a lift. -/
def potSecond (μ : Measure Ω) (Φ J₁ J₂ : Ω → ℝ) : ℝ := potMean μ Φ J₂ - potCov μ Φ J₁ J₁

/-- The third derivative of a free energy along a lift. -/
def potThird (μ : Measure Ω) (Φ J₁ J₂ J₃ : Ω → ℝ) : ℝ :=
  potMean μ Φ J₃ - 3 * potCov μ Φ J₂ J₁ + potCum3 μ Φ J₁ J₁ J₁

/-- The fourth derivative of a free energy along a lift. -/
def potFourth (μ : Measure Ω) (Φ J₁ J₂ J₃ J₄ : Ω → ℝ) : ℝ :=
  potMean μ Φ J₄ - 4 * potCov μ Φ J₃ J₁ - 3 * potCov μ Φ J₂ J₂ +
    6 * potCum3 μ Φ J₂ J₁ J₁ - potCum4 μ Φ J₁

/-- **THE SECOND DERIVATIVE OF THE FREE ENERGY ALONG A LIFT**: the mean of the second joint
    derivative less the variance of the first. -/
theorem hasDerivAt_potFree_second (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ → Ω → Ω} (hT : ∀ k, MeasurePreserving (T k) μ μ) (hT0 : ∀ ω, T 0 ω = ω)
    {Φ J₁ J₂ : ℝ → Ω → ℝ} (hΦ : BddFam Φ) (h₁ : BddFam J₁) (h₂ : BddFam J₂)
    (dΦ : AlongLift T Φ J₁) (d₁ : AlongLift T J₁ J₂) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ potMean μ (Φ τ) (J₁ τ)) (potSecond μ (Φ t) (J₁ t) (J₂ t)) t :=
  hasDerivAt_potMean_alongLift μ hT hT0 hΦ h₁ h₁ h₂ dΦ d₁ t

/-- **THE THIRD DERIVATIVE OF THE FREE ENERGY ALONG A LIFT**: the mean of the third joint
    derivative, less three times the covariance of the second with the first, plus the third
    cumulant of the first. -/
theorem hasDerivAt_potFree_third (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ → Ω → Ω} (hT : ∀ k, MeasurePreserving (T k) μ μ) (hT0 : ∀ ω, T 0 ω = ω)
    {Φ J₁ J₂ J₃ : ℝ → Ω → ℝ} (hΦ : BddFam Φ) (h₁ : BddFam J₁) (h₂ : BddFam J₂)
    (h₃ : BddFam J₃) (dΦ : AlongLift T Φ J₁) (d₁ : AlongLift T J₁ J₂)
    (d₂ : AlongLift T J₂ J₃) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ potSecond μ (Φ τ) (J₁ τ) (J₂ τ))
      (potThird μ (Φ t) (J₁ t) (J₂ t) (J₃ t)) t := by
  have hΦt := bddMeas_of_bddFam hΦ t
  have h21 := bddMeas_mul (bddMeas_of_bddFam h₂ t) (bddMeas_of_bddFam h₁ t)
  have e2 := hasDerivAt_potMean_alongLift μ hT hT0 hΦ h₁ h₂ h₃ dΦ d₂ t
  have e1 := hasDerivAt_potMean_alongLift μ hT hT0 hΦ h₁ h₁ h₂ dΦ d₁ t
  have e11 := hasDerivAt_potMean_alongLift μ hT hT0 hΦ h₁ (bddFam_mul h₁ h₁)
    (bddFam_add (bddFam_mul h₂ h₁) (bddFam_mul h₁ h₂)) dΦ (alongLift_mul d₁ d₁) t
  have r2 : potMean μ (Φ t) (fun ω ↦ J₂ t ω * J₁ t ω + J₁ t ω * J₂ t ω) =
      2 * potMean μ (Φ t) (fun ω ↦ J₂ t ω * J₁ t ω) := by
    have e : (fun ω ↦ J₂ t ω * J₁ t ω + J₁ t ω * J₂ t ω) =
        fun ω ↦ 1 * (J₂ t ω * J₁ t ω) + J₂ t ω * J₁ t ω := funext fun ω ↦ by ring
    rw [e, potMean_mul_add μ hΦt h21 h21]
    ring
  refine (e2.sub (e11.sub (e1.mul e1))).congr_deriv ?_
  unfold potThird potCum3 potCov
  rw [r2]
  ring

set_option maxHeartbeats 800000 in
-- Six derivatives of means are combined and thirteen means compared.
/-- **THE FOURTH DERIVATIVE OF THE FREE ENERGY ALONG A LIFT**: the mean of the fourth joint
    derivative, less four times the covariance of the third with the first, less three times
    the variance of the second, plus six times the third cumulant of the second with the first
    twice, less the fourth cumulant of the first. -/
theorem hasDerivAt_potFree_fourth (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ → Ω → Ω} (hT : ∀ k, MeasurePreserving (T k) μ μ) (hT0 : ∀ ω, T 0 ω = ω)
    {Φ J₁ J₂ J₃ J₄ : ℝ → Ω → ℝ} (hΦ : BddFam Φ) (h₁ : BddFam J₁) (h₂ : BddFam J₂)
    (h₃ : BddFam J₃) (h₄ : BddFam J₄) (dΦ : AlongLift T Φ J₁) (d₁ : AlongLift T J₁ J₂)
    (d₂ : AlongLift T J₂ J₃) (d₃ : AlongLift T J₃ J₄) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ potThird μ (Φ τ) (J₁ τ) (J₂ τ) (J₃ τ))
      (potFourth μ (Φ t) (J₁ t) (J₂ t) (J₃ t) (J₄ t)) t := by
  have hΦt := bddMeas_of_bddFam hΦ t
  have b1 := bddMeas_of_bddFam h₁ t
  have b2 := bddMeas_of_bddFam h₂ t
  have b3 := bddMeas_of_bddFam h₃ t
  have b21 := bddMeas_mul b2 b1
  have b211 := bddMeas_mul b21 b1
  have h11 := bddFam_mul h₁ h₁
  have h11' := bddFam_add (bddFam_mul h₂ h₁) (bddFam_mul h₁ h₂)
  have e3 := hasDerivAt_potMean_alongLift μ hT hT0 hΦ h₁ h₃ h₄ dΦ d₃ t
  have e2 := hasDerivAt_potMean_alongLift μ hT hT0 hΦ h₁ h₂ h₃ dΦ d₂ t
  have e1 := hasDerivAt_potMean_alongLift μ hT hT0 hΦ h₁ h₁ h₂ dΦ d₁ t
  have e21 := hasDerivAt_potMean_alongLift μ hT hT0 hΦ h₁ (bddFam_mul h₂ h₁)
    (bddFam_add (bddFam_mul h₃ h₁) (bddFam_mul h₂ h₂)) dΦ (alongLift_mul d₂ d₁) t
  have e11 := hasDerivAt_potMean_alongLift μ hT hT0 hΦ h₁ h11 h11' dΦ (alongLift_mul d₁ d₁) t
  have e111 := hasDerivAt_potMean_alongLift μ hT hT0 hΦ h₁ (bddFam_mul h11 h₁)
    (bddFam_add (bddFam_mul h11' h₁) (bddFam_mul h11 h₂)) dΦ
    (alongLift_mul (alongLift_mul d₁ d₁) d₁) t
  have r1 : potMean μ (Φ t) (fun ω ↦ J₃ t ω * J₁ t ω + J₂ t ω * J₂ t ω) =
      potMean μ (Φ t) (fun ω ↦ J₃ t ω * J₁ t ω) +
        potMean μ (Φ t) (fun ω ↦ J₂ t ω * J₂ t ω) :=
    potMean_add μ hΦt (bddMeas_mul b3 b1) (bddMeas_mul b2 b2)
  have r2 : potMean μ (Φ t) (fun ω ↦ J₂ t ω * J₁ t ω + J₁ t ω * J₂ t ω) =
      2 * potMean μ (Φ t) (fun ω ↦ J₂ t ω * J₁ t ω) := by
    have e : (fun ω ↦ J₂ t ω * J₁ t ω + J₁ t ω * J₂ t ω) =
        fun ω ↦ 1 * (J₂ t ω * J₁ t ω) + J₂ t ω * J₁ t ω := funext fun ω ↦ by ring
    rw [e, potMean_mul_add μ hΦt b21 b21]
    ring
  have r3 : potMean μ (Φ t) (fun ω ↦ (J₂ t ω * J₁ t ω + J₁ t ω * J₂ t ω) * J₁ t ω +
        J₁ t ω * J₁ t ω * J₂ t ω) =
      3 * potMean μ (Φ t) (fun ω ↦ J₂ t ω * J₁ t ω * J₁ t ω) := by
    have e : (fun ω ↦ (J₂ t ω * J₁ t ω + J₁ t ω * J₂ t ω) * J₁ t ω +
          J₁ t ω * J₁ t ω * J₂ t ω) =
        fun ω ↦ 2 * (J₂ t ω * J₁ t ω * J₁ t ω) + J₂ t ω * J₁ t ω * J₁ t ω :=
      funext fun ω ↦ by ring
    rw [e, potMean_mul_add μ hΦt b211 b211]
    ring
  have hc3 := ((((e111.sub (e11.mul e1)).sub (e11.mul e1)).sub (e11.mul e1)).add
    (((e1.const_mul 2).mul e1).mul e1))
  refine ((e3.sub ((e21.sub (e2.mul e1)).const_mul 3)).add hc3).congr_deriv ?_
  unfold potFourth potCum3 potCum4 potCov
  rw [r1, r2, r3]
  simp only [Pi.mul_apply]
  ring

/-! ## Section 5. The cumulants by the centred moments -/

/-- **The inequality of Cauchy and Schwarz** under the weight of a potential. -/
theorem potMean_mul_sq_le (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ A B : Ω → ℝ}
    (hΦ : BddMeas Φ) (hA : BddMeas A) (hB : BddMeas B) :
    potMean μ Φ (fun ω ↦ A ω * B ω) ^ 2 ≤
      potMean μ Φ (fun ω ↦ A ω * A ω) * potMean μ Φ (fun ω ↦ B ω * B ω) := by
  have hAA := bddMeas_mul hA hA
  have hAB := bddMeas_mul hA hB
  have hBB := bddMeas_mul hB hB
  have h : ∀ x : ℝ, 0 ≤ potMean μ Φ (fun ω ↦ A ω * A ω) * (x * x) +
      2 * potMean μ Φ (fun ω ↦ A ω * B ω) * x + potMean μ Φ (fun ω ↦ B ω * B ω) := fun x ↦ by
    have h0 : 0 ≤ potMean μ Φ (fun ω ↦ (x * A ω + B ω) * (x * A ω + B ω)) :=
      potMean_nonneg μ Φ fun ω ↦ mul_self_nonneg _
    have e : (fun ω ↦ (x * A ω + B ω) * (x * A ω + B ω)) = fun ω ↦ x * x * (A ω * A ω) +
        (2 * x * (A ω * B ω) + B ω * B ω) := funext fun ω ↦ by ring
    rw [e, potMean_mul_add μ hΦ hAA (bddMeas_add (bddMeas_const_mul _ hAB) hBB),
      potMean_mul_add μ hΦ hAB hBB] at h0
    linarith only [h0]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

theorem abs_potMean_mul_le (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ A B : Ω → ℝ}
    (hΦ : BddMeas Φ) (hA : BddMeas A) (hB : BddMeas B) :
    |potMean μ Φ (fun ω ↦ A ω * B ω)| ≤ Real.sqrt (potMean μ Φ (fun ω ↦ A ω * A ω)) *
      Real.sqrt (potMean μ Φ (fun ω ↦ B ω * B ω)) := by
  rw [← Real.sqrt_mul (potMean_nonneg μ Φ fun ω ↦ mul_self_nonneg _)]
  exact Real.abs_le_sqrt (potMean_mul_sq_le μ hΦ hA hB)

/-- The covariance is the mean of the product of the centred functions. -/
theorem potCov_eq_centred (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ A B : Ω → ℝ}
    (hΦ : BddMeas Φ) (hA : BddMeas A) (hB : BddMeas B) :
    potCov μ Φ A B =
      potMean μ Φ (fun ω ↦ (A ω - potMean μ Φ A) * (B ω - potMean μ Φ B)) := by
  have e : ∀ a b : ℝ, (fun ω ↦ (A ω - a) * (B ω - b)) =
      fun ω ↦ 1 * (A ω * B ω) + (-b * A ω + (-a * B ω + a * b)) := fun a b ↦
    funext fun ω ↦ by ring
  have hc := bddMeas_const (Ω := Ω) (potMean μ Φ A * potMean μ Φ B)
  rw [e, potMean_mul_add μ hΦ (bddMeas_mul hA hB) (bddMeas_add (bddMeas_const_mul _ hA)
      (bddMeas_add (bddMeas_const_mul _ hB) hc)),
    potMean_mul_add μ hΦ hA (bddMeas_add (bddMeas_const_mul _ hB) hc),
    potMean_mul_add μ hΦ hB hc, potMean_const μ hΦ]
  unfold potCov
  ring

/-- The variance is not negative. -/
theorem potCov_self_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ A : Ω → ℝ}
    (hΦ : BddMeas Φ) (hA : BddMeas A) : 0 ≤ potCov μ Φ A A := by
  rw [potCov_eq_centred μ hΦ hA hA]
  exact potMean_nonneg μ Φ fun ω ↦ mul_self_nonneg _

theorem abs_potCov_le (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ A B : Ω → ℝ}
    (hΦ : BddMeas Φ) (hA : BddMeas A) (hB : BddMeas B) :
    |potCov μ Φ A B| ≤ Real.sqrt (potCov μ Φ A A) * Real.sqrt (potCov μ Φ B B) := by
  rw [potCov_eq_centred μ hΦ hA hB, potCov_eq_centred μ hΦ hA hA,
    potCov_eq_centred μ hΦ hB hB]
  exact abs_potMean_mul_le μ hΦ (bddMeas_sub_const hA _) (bddMeas_sub_const hB _)

/-- The fourth centred moment. -/
def potFourthMoment (μ : Measure Ω) (Φ A : Ω → ℝ) : ℝ :=
  potMean μ Φ (fun ω ↦ (A ω - potMean μ Φ A) * (A ω - potMean μ Φ A) *
    ((A ω - potMean μ Φ A) * (A ω - potMean μ Φ A)))

theorem potFourthMoment_nonneg (μ : Measure Ω) (Φ A : Ω → ℝ) : 0 ≤ potFourthMoment μ Φ A :=
  potMean_nonneg μ Φ fun _ ↦ mul_self_nonneg _

/-- The square of the variance is at most the fourth centred moment. -/
theorem potCov_self_sq_le (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ A : Ω → ℝ}
    (hΦ : BddMeas Φ) (hA : BddMeas A) :
    potCov μ Φ A A * potCov μ Φ A A ≤ potFourthMoment μ Φ A := by
  have hc := bddMeas_sub_const hA (potMean μ Φ A)
  have h := potMean_mul_sq_le μ hΦ (bddMeas_mul hc hc) (bddMeas_const (Ω := Ω) 1)
  have e1 : (fun ω ↦ (A ω - potMean μ Φ A) * (A ω - potMean μ Φ A) * (1 : ℝ)) =
      fun ω ↦ (A ω - potMean μ Φ A) * (A ω - potMean μ Φ A) := funext fun ω ↦ mul_one _
  have e2 : (fun _ : Ω ↦ (1 : ℝ) * 1) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ mul_one _
  rw [e1, e2, potMean_const μ hΦ, mul_one, ← potCov_eq_centred μ hΦ hA hA] at h
  rw [← sq]
  exact h

/-- **The third cumulant is the mean of the product of the three centred functions.** -/
theorem potCum3_eq_centred (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ A B C : Ω → ℝ}
    (hΦ : BddMeas Φ) (hA : BddMeas A) (hB : BddMeas B) (hC : BddMeas C) :
    potCum3 μ Φ A B C = potMean μ Φ (fun ω ↦ (A ω - potMean μ Φ A) *
      ((B ω - potMean μ Φ B) * (C ω - potMean μ Φ C))) := by
  have e : ∀ a b c : ℝ, (fun ω ↦ (A ω - a) * ((B ω - b) * (C ω - c))) =
      fun ω ↦ 1 * (A ω * B ω * C ω) + (-c * (A ω * B ω) + (-b * (A ω * C ω) +
        (-a * (B ω * C ω) + (b * c * A ω + (a * c * B ω + (a * b * C ω + -(a * b * c)))))))
      := fun a b c ↦ funext fun ω ↦ by ring
  have h0 := bddMeas_const (Ω := Ω) (-(potMean μ Φ A * potMean μ Φ B * potMean μ Φ C))
  have h1 := bddMeas_add (bddMeas_const_mul (potMean μ Φ A * potMean μ Φ B) hC) h0
  have h2 := bddMeas_add (bddMeas_const_mul (potMean μ Φ A * potMean μ Φ C) hB) h1
  have h3 := bddMeas_add (bddMeas_const_mul (potMean μ Φ B * potMean μ Φ C) hA) h2
  have h4 := bddMeas_add (bddMeas_const_mul (-potMean μ Φ A) (bddMeas_mul hB hC)) h3
  have h5 := bddMeas_add (bddMeas_const_mul (-potMean μ Φ B) (bddMeas_mul hA hC)) h4
  have h6 := bddMeas_add (bddMeas_const_mul (-potMean μ Φ C) (bddMeas_mul hA hB)) h5
  rw [e, potMean_mul_add μ hΦ (bddMeas_mul (bddMeas_mul hA hB) hC) h6,
    potMean_mul_add μ hΦ (bddMeas_mul hA hB) h5, potMean_mul_add μ hΦ (bddMeas_mul hA hC) h4,
    potMean_mul_add μ hΦ (bddMeas_mul hB hC) h3, potMean_mul_add μ hΦ hA h2,
    potMean_mul_add μ hΦ hB h1, potMean_mul_add μ hΦ hC h0, potMean_const μ hΦ]
  unfold potCum3
  ring

/-- **THE THIRD CUMULANT OF A FUNCTION WITH ANOTHER TWICE** is at most the root of the variance
    of the first times the root of the fourth centred moment of the second. -/
theorem abs_potCum3_le (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ A B : Ω → ℝ}
    (hΦ : BddMeas Φ) (hA : BddMeas A) (hB : BddMeas B) :
    |potCum3 μ Φ B A A| ≤
      Real.sqrt (potCov μ Φ B B) * Real.sqrt (potFourthMoment μ Φ A) := by
  have hc := bddMeas_sub_const hA (potMean μ Φ A)
  rw [potCum3_eq_centred μ hΦ hB hA hA, potCov_eq_centred μ hΦ hB hB]
  exact abs_potMean_mul_le μ hΦ (bddMeas_sub_const hB _) (bddMeas_mul hc hc)

/-- **The fourth cumulant is the fourth centred moment less three times the square of the
    variance.** -/
theorem potCum4_eq_centred (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ A : Ω → ℝ}
    (hΦ : BddMeas Φ) (hA : BddMeas A) :
    potCum4 μ Φ A =
      potFourthMoment μ Φ A - 3 * (potCov μ Φ A A * potCov μ Φ A A) := by
  have e : ∀ a : ℝ, (fun ω ↦ (A ω - a) * (A ω - a) * ((A ω - a) * (A ω - a))) =
      fun ω ↦ 1 * (A ω * A ω * A ω * A ω) + (-(4 * a) * (A ω * A ω * A ω) +
        (6 * a * a * (A ω * A ω) + (-(4 * a * a * a) * A ω + a * a * a * a))) := fun a ↦
    funext fun ω ↦ by ring
  have hAA := bddMeas_mul hA hA
  have hAAA := bddMeas_mul hAA hA
  have h0 := bddMeas_const (Ω := Ω)
    (potMean μ Φ A * potMean μ Φ A * potMean μ Φ A * potMean μ Φ A)
  have h1 := bddMeas_add
    (bddMeas_const_mul (-(4 * potMean μ Φ A * potMean μ Φ A * potMean μ Φ A)) hA) h0
  have h2 := bddMeas_add (bddMeas_const_mul (6 * potMean μ Φ A * potMean μ Φ A) hAA) h1
  have h3 := bddMeas_add (bddMeas_const_mul (-(4 * potMean μ Φ A)) hAAA) h2
  unfold potFourthMoment
  rw [e, potMean_mul_add μ hΦ (bddMeas_mul hAAA hA) h3, potMean_mul_add μ hΦ hAAA h2,
    potMean_mul_add μ hΦ hAA h1, potMean_mul_add μ hΦ hA h0, potMean_const μ hΦ]
  unfold potCum4 potCov
  ring

theorem abs_potCum4_le (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ A : Ω → ℝ}
    (hΦ : BddMeas Φ) (hA : BddMeas A) :
    |potCum4 μ Φ A| ≤ 3 * potFourthMoment μ Φ A := by
  have h1 := potCov_self_sq_le μ hΦ hA
  have h2 := mul_self_nonneg (potCov μ Φ A A)
  have h3 := potFourthMoment_nonneg μ Φ A
  rw [potCum4_eq_centred μ hΦ hA, abs_le]
  constructor
  · linarith only [h1, h3]
  · linarith only [h2, h3]

/-- **THE SECOND DERIVATIVE IS AT MOST THE MEAN OF THE SECOND JOINT DERIVATIVE**, along every
    lift. -/
theorem potSecond_le (μ : Measure Ω) [IsProbabilityMeasure μ] {Φ J₁ J₂ : Ω → ℝ}
    (hΦ : BddMeas Φ) (h₁ : BddMeas J₁) : potSecond μ Φ J₁ J₂ ≤ potMean μ Φ J₂ :=
  sub_le_self _ (potCov_self_nonneg μ hΦ h₁)

/-- **THE THIRD DERIVATIVE AGAINST THE MEAN OF THE THIRD JOINT DERIVATIVE**: the rest holds a
    fluctuation of the first joint derivative in every term. -/
theorem abs_potThird_sub_mean_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Φ J₁ J₂ : Ω → ℝ} (J₃ : Ω → ℝ) (hΦ : BddMeas Φ) (h₁ : BddMeas J₁) (h₂ : BddMeas J₂) :
    |potThird μ Φ J₁ J₂ J₃ - potMean μ Φ J₃| ≤
      3 * (Real.sqrt (potCov μ Φ J₂ J₂) * Real.sqrt (potCov μ Φ J₁ J₁)) +
        Real.sqrt (potCov μ Φ J₁ J₁) * Real.sqrt (potFourthMoment μ Φ J₁) := by
  have e : potThird μ Φ J₁ J₂ J₃ - potMean μ Φ J₃ =
      -(3 * potCov μ Φ J₂ J₁) + potCum3 μ Φ J₁ J₁ J₁ := by
    unfold potThird
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_potCum3_le μ hΦ h₁ h₁))
  rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  exact mul_le_mul_of_nonneg_left (abs_potCov_le μ hΦ h₂ h₁) (by norm_num)

/-- **THE FOURTH DERIVATIVE AGAINST THE MEAN OF THE FOURTH JOINT DERIVATIVE**: the rest is the
    variance of the second joint derivative and terms that hold a fluctuation of the first. -/
theorem abs_potFourth_sub_mean_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Φ J₁ J₂ J₃ : Ω → ℝ} (J₄ : Ω → ℝ) (hΦ : BddMeas Φ) (h₁ : BddMeas J₁) (h₂ : BddMeas J₂)
    (h₃ : BddMeas J₃) :
    |potFourth μ Φ J₁ J₂ J₃ J₄ - potMean μ Φ J₄| ≤
      4 * (Real.sqrt (potCov μ Φ J₃ J₃) * Real.sqrt (potCov μ Φ J₁ J₁)) +
        3 * potCov μ Φ J₂ J₂ +
        6 * (Real.sqrt (potCov μ Φ J₂ J₂) * Real.sqrt (potFourthMoment μ Φ J₁)) +
        3 * potFourthMoment μ Φ J₁ := by
  have h31 := abs_le.mp (abs_potCov_le μ hΦ h₃ h₁)
  have h211 := abs_le.mp (abs_potCum3_le μ hΦ h₁ h₂)
  have h4 := abs_le.mp (abs_potCum4_le μ hΦ h₁)
  have h22 := potCov_self_nonneg μ hΦ h₂
  unfold potFourth
  rw [abs_le]
  constructor
  · linarith only [h31.2, h211.1, h4.2, h22]
  · linarith only [h31.1, h211.2, h4.1, h22]

end Potential

/-! ## Section 6. The links of a lattice under the Haar measure -/

/-- A continuous function of the configuration is bounded and measurable. -/
theorem bddMeas_of_continuous_config {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] {A : (Link4D N → G) → ℝ} (hA : Continuous A) : BddMeas A := by
  obtain ⟨B, hB⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Link4D N → G))).exists_bound_of_continuousOn
      hA.continuousOn
  exact ⟨hA.measurable, B, fun U ↦ by
    have h := hB U (Set.mem_univ U)
    rw [Real.norm_eq_abs] at h
    exact h⟩

section Links

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The free energy and the fibre mean of root 995 are those of this module at the Haar
    measure of the links. -/
theorem haarFreeEnergy_eq_potFree {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (Φ A : (Link4D N → G) → ℝ) :
    haarFreeEnergy Φ = potFree (linkHaar4D G N) Φ ∧
      haarFibreMean Φ A = potMean (linkHaar4D G N) Φ A := ⟨rfl, rfl⟩

/-- **THE FOUR DERIVATIVES OF THE FREE ENERGY OF A FIBRE ALONG A RIGHT MOVE OF THE LINKS.** For
    a one-parameter curve `γ` of configurations with `γ (k + r) = γ k γ r`, `γ 0 = 1`, the moves
    `U ↦ U γ k` keep the Haar measure of the links: for a potential `Φ τ` with the joint
    derivatives `J₁`, `J₂`, `J₃`, `J₄` along `(U γ h, τ + h)`, the free energy has at every `t`
    the four derivatives in the words of the joint derivatives. -/
theorem hasDerivAt_haarFreeEnergy_four_orders {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {γ : ℝ → Link4D N → G} (hγ0 : γ 0 = fun _ ↦ 1)
    (hγadd : ∀ k r : ℝ, γ (k + r) = fun e ↦ γ k e * γ r e)
    {Φ J₁ J₂ J₃ J₄ : ℝ → (Link4D N → G) → ℝ} (hΦ : BddFam Φ) (h₁ : BddFam J₁)
    (h₂ : BddFam J₂) (h₃ : BddFam J₃) (h₄ : BddFam J₄)
    (dΦ : ∀ τ U, HasDerivAt (fun h : ℝ ↦ Φ (τ + h) (configRightMul (γ h) U)) (J₁ τ U) 0)
    (d₁ : ∀ τ U, HasDerivAt (fun h : ℝ ↦ J₁ (τ + h) (configRightMul (γ h) U)) (J₂ τ U) 0)
    (d₂ : ∀ τ U, HasDerivAt (fun h : ℝ ↦ J₂ (τ + h) (configRightMul (γ h) U)) (J₃ τ U) 0)
    (d₃ : ∀ τ U, HasDerivAt (fun h : ℝ ↦ J₃ (τ + h) (configRightMul (γ h) U)) (J₄ τ U) 0)
    (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ haarFreeEnergy (Φ τ)) (haarFibreMean (Φ t) (J₁ t)) t ∧
      HasDerivAt (fun τ : ℝ ↦ haarFibreMean (Φ τ) (J₁ τ))
        (potSecond (linkHaar4D G N) (Φ t) (J₁ t) (J₂ t)) t ∧
      HasDerivAt (fun τ : ℝ ↦ potSecond (linkHaar4D G N) (Φ τ) (J₁ τ) (J₂ τ))
        (potThird (linkHaar4D G N) (Φ t) (J₁ t) (J₂ t) (J₃ t)) t ∧
      HasDerivAt (fun τ : ℝ ↦ potThird (linkHaar4D G N) (Φ τ) (J₁ τ) (J₂ τ) (J₃ τ))
        (potFourth (linkHaar4D G N) (Φ t) (J₁ t) (J₂ t) (J₃ t) (J₄ t)) t := by
  have hT : ∀ k, MeasurePreserving (configRightMul (γ k)) (linkHaar4D G N) (linkHaar4D G N) :=
    fun k ↦ measurePreserving_configRightMul_linkHaar4D (γ k)
  have hT0 : ∀ U : Link4D N → G, configRightMul (γ 0) U = U := fun U ↦ by
    rw [hγ0]
    exact configRightMul_one U
  have hfl : ∀ (k r : ℝ) (U : Link4D N → G),
      configRightMul (γ (k + r)) U = configRightMul (γ r) (configRightMul (γ k) U) :=
    configRightMul_add hγadd
  have a0 := alongLift_of_flow (T := fun k ↦ configRightMul (γ k)) hfl dΦ
  have a1 := alongLift_of_flow (T := fun k ↦ configRightMul (γ k)) hfl d₁
  have a2 := alongLift_of_flow (T := fun k ↦ configRightMul (γ k)) hfl d₂
  have a3 := alongLift_of_flow (T := fun k ↦ configRightMul (γ k)) hfl d₃
  exact ⟨hasDerivAt_potFree_alongLift (linkHaar4D G N) hT hT0 hΦ h₁ a0 t,
    hasDerivAt_potFree_second (linkHaar4D G N) hT hT0 hΦ h₁ h₂ a0 a1 t,
    hasDerivAt_potFree_third (linkHaar4D G N) hT hT0 hΦ h₁ h₂ h₃ a0 a1 a2 t,
    hasDerivAt_potFree_fourth (linkHaar4D G N) hT hT0 hΦ h₁ h₂ h₃ h₄ a0 a1 a2 a3 t⟩

end Links

end

end Aperanton.DerivativesUpToTheFourthOrderOfMinusTheLogarithmOfAnIntegralAlongALift4D
