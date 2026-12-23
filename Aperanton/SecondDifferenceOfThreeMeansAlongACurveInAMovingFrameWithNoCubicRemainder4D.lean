/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D
import Aperanton.SecondDifferenceWithNoRemainderBySubdivisionOfTheStep4D

/-!
# The second difference of three means along a curve in a moving frame, with no cubic remainder

Namespace
`Aperanton.SecondDifferenceOfThreeMeansAlongACurveInAMovingFrameWithNoCubicRemainder4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The box mean `boxProbExpect` and the covariance `boxCov` of a box law; the second difference of
a box mean in a frame that moves with the parameter, from covariances and a bound of the means
of the changes, with its cubic remainder
(`boxProbExpect_second_difference_moving_mean_cubic_le`, root 2048); the constant added to a
potential (`boxProbExpect_add_const_potential`, root 2051); the subdivision of the step
(`abs_second_difference_le_of_local`, root 2002); the second difference of three means under
three laws `meanSecondDiff3` (root 2057), which the hypothesis `hchart` of root 2066 bounds.

## What it proves

1. `MovingStep D lo hi Q φ s τ a₁ b K`: THE DATA OF ONE STEP. For a curve `Q` of potentials and
   a curve `φ` of functions on one box, a base point `s` and a step `τ`: there are continuous
   changes `Up`, `Um` of the potential (`Q (s ± τ) = Q s - τ U±` up to constants), `δp`, `δm`
   of the function (`φ (s ± τ) = φ s + τ δ±`), with `Up + Um = τ U₂` and `δp + δm = τ φ₂`,
   suprema `|U±| ≤ b`, `|δ±| ≤ a₁` on the box, and numbers `e`, `c₁`, `c₂`, `c₃`, `c₄`, `m₂`
   that bound, under the law of `Q s`: the means of `U±` (by `e`), the covariances of `φ s`
   with `U₂` (`c₂`), with `U±` (`c₁`), with the squares of `U±` (`c₃`), the covariances of
   `δ±` with `U±` (`c₄`) and the mean of `φ₂` (`m₂`), with
   `c₂ + c₃ + 2 e c₁ + m₂ + 2 c₄ ≤ K`.
2. `abs_step_le_of_movingStep`: ONE STEP. With `0 < τ`, `0 < b`, `τ b ≤ 1 / 8` and `|φ s| ≤ a`
   on the box, the second difference of the means over `s - τ`, `s`, `s + τ` is at most
   `K τ² + (768 a b³ + 192 a₁ b²) τ³`.
3. `abs_meanSecondDiff3_curve_le`: THE CURVE. If the data of a step exist at every base point
   `s` and every step `τ ≤ τ₀` with `|s| + τ ≤ t`, with one `K`, one `a₁` and one `b`
   (`τ₀ b ≤ 1 / 8`), and `|φ s| ≤ a` on the box along the curve, then
   `|meanSecondDiff3 (Q (-t)) (Q 0) (Q t) (φ (-t)) (φ 0) (φ t)| ≤ K t²`.
   The suprema `a`, `a₁`, `b` are of any size: they leave the bound.

## Its place

The hypothesis `hchart` of root 2066 is a bound of `meanSecondDiff3` over the three laws of a
stencil of coarse fields, of the first order in `μ - 1` with a coefficient that holds no size of
the region. The changes of a chart potential and of its dilation defect between two frames are
sums of local terms over the region, so their suprema grow with the region; the covariances and
the means of statement 1 are bounded through the decay over the shells (root 2151). Statement 3
is the form in which those bounds reach `hchart`: the stencil is read as the points `-t`, `0`,
`t` of a curve of coarse fields with a frame at every point.

## Domain of the theorems

Every dimension and every box with `lo < hi`; curves of continuous potentials and functions.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceOfThreeMeansAlongACurveInAMovingFrameWithNoCubicRemainder4D

open MeasureTheory Set
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.ErrorOfTheShareOfARungInAMovingFrameFromCovariancesOnTheBox4D
open Aperanton.ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D
open Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D
open Aperanton.SecondDifferenceWithNoRemainderBySubdivisionOfTheStep4D

noncomputable section

/-- **The data of one step of a curve in a moving frame.** The changes of the potential and of
    the function over the step `τ` at the base point `s`, their suprema on the box, and the
    bounds of the means and of the covariances under the law of `Q s`, with the coefficient of
    the second order at most `K`. -/
def MovingStep (D : ℕ) (lo hi : ℝ) (Q φ : ℝ → (Fin D → ℝ) → ℝ) (s τ a₁ b K : ℝ) : Prop :=
  ∃ (Up Um U₂ δp δm φ₂ : (Fin D → ℝ) → ℝ) (kp km e c₁ c₂ c₃ c₄ m₂ : ℝ),
    Continuous Up ∧ Continuous Um ∧ Continuous U₂ ∧ Continuous δp ∧ Continuous δm ∧
    Continuous φ₂ ∧
    (∀ x, Q (s + τ) x = Q s x - τ * Up x + kp) ∧
    (∀ x, Q (s - τ) x = Q s x - τ * Um x + km) ∧
    (∀ x, φ (s + τ) x = φ s x + τ * δp x) ∧
    (∀ x, φ (s - τ) x = φ s x + τ * δm x) ∧
    (∀ x, Up x + Um x = τ * U₂ x) ∧ (∀ x, δp x + δm x = τ * φ₂ x) ∧
    (∀ x ∈ boxSet D lo hi, |δp x| ≤ a₁) ∧ (∀ x ∈ boxSet D lo hi, |δm x| ≤ a₁) ∧
    (∀ x ∈ boxSet D lo hi, |Up x| ≤ b) ∧ (∀ x ∈ boxSet D lo hi, |Um x| ≤ b) ∧
    |boxProbExpect D lo hi (Q s) Up| ≤ e ∧ |boxProbExpect D lo hi (Q s) Um| ≤ e ∧
    |boxCov D lo hi (Q s) (φ s) U₂| ≤ c₂ ∧
    |boxCov D lo hi (Q s) (φ s) Up| ≤ c₁ ∧ |boxCov D lo hi (Q s) (φ s) Um| ≤ c₁ ∧
    |boxCov D lo hi (Q s) (φ s) (fun x ↦ Up x * Up x)| ≤ c₃ ∧
    |boxCov D lo hi (Q s) (φ s) (fun x ↦ Um x * Um x)| ≤ c₃ ∧
    |boxCov D lo hi (Q s) δp Up| ≤ c₄ ∧ |boxCov D lo hi (Q s) δm Um| ≤ c₄ ∧
    |boxProbExpect D lo hi (Q s) φ₂| ≤ m₂ ∧
    c₂ + c₃ + 2 * e * c₁ + m₂ + 2 * c₄ ≤ K

variable {D : ℕ} {lo hi : ℝ}

/-- **One step of a curve in a moving frame.** With the data of the step, `0 < τ`, `0 < b`,
    `τ b ≤ 1 / 8` and `|φ s| ≤ a` on the box: the second difference of the means over `s - τ`,
    `s`, `s + τ` is at most `K τ² + (768 a b³ + 192 a₁ b²) τ³`. -/
theorem abs_step_le_of_movingStep (h : lo < hi) {Q φ : ℝ → (Fin D → ℝ) → ℝ}
    (hQ : ∀ s, Continuous (Q s)) (hφ : ∀ s, Continuous (φ s)) {s τ a a₁ b K : ℝ}
    (hτ : 0 < τ) (hb : 0 < b) (hτb : τ * b ≤ 1 / 8)
    (ha : ∀ x ∈ boxSet D lo hi, |φ s x| ≤ a)
    (hstep : MovingStep D lo hi Q φ s τ a₁ b K) :
    |boxProbExpect D lo hi (Q (s + τ)) (φ (s + τ)) +
        boxProbExpect D lo hi (Q (s - τ)) (φ (s - τ)) -
        2 * boxProbExpect D lo hi (Q s) (φ s)| ≤
      K * τ ^ 2 + (768 * a * b ^ 3 + 192 * a₁ * b ^ 2) * τ ^ 3 := by
  obtain ⟨Up, Um, U₂, δp, δm, φ₂, kp, km, e, c₁, c₂, c₃, c₄, m₂, hUp, hUm, hU₂, hδp, hδm,
    hφ₂, hQp, hQm, hφp, hφm, hsum, hδsum, hap, ham, hbp, hbm, hep, hem, h₂, hp₁, hm₁, hp₃,
    hm₃, hp₄, hm₄, hm₂, hK⟩ := hstep
  have hcub := boxProbExpect_second_difference_moving_mean_cubic_le h (hQ s) (hφ s) hδp hδm
    hφ₂ hUp hUm hU₂ hτ hb hτb ha hap ham hbp hbm hsum hδsum hep hem h₂ hp₁ hm₁ hp₃ hm₃ hp₄
    hm₄ hm₂
  have cQp : Continuous fun x ↦ Q s x - τ * Up x := (hQ s).sub (continuous_const.mul hUp)
  have cQm : Continuous fun x ↦ Q s x - τ * Um x := (hQ s).sub (continuous_const.mul hUm)
  have cφp : Continuous fun x ↦ φ s x + τ * δp x := (hφ s).add (continuous_const.mul hδp)
  have cφm : Continuous fun x ↦ φ s x + τ * δm x := (hφ s).add (continuous_const.mul hδm)
  have e1 : boxProbExpect D lo hi (Q (s + τ)) (φ (s + τ)) =
      boxProbExpect D lo hi (fun x ↦ Q s x - τ * Up x) (fun x ↦ φ s x + τ * δp x) := by
    have eQ : Q (s + τ) = fun x ↦ (Q s x - τ * Up x) + kp := funext hQp
    have eφ : φ (s + τ) = fun x ↦ φ s x + τ * δp x := funext hφp
    rw [eQ, eφ]
    exact boxProbExpect_add_const_potential cQp cφp kp
  have e2 : boxProbExpect D lo hi (Q (s - τ)) (φ (s - τ)) =
      boxProbExpect D lo hi (fun x ↦ Q s x - τ * Um x) (fun x ↦ φ s x + τ * δm x) := by
    have eQ : Q (s - τ) = fun x ↦ (Q s x - τ * Um x) + km := funext hQm
    have eφ : φ (s - τ) = fun x ↦ φ s x + τ * δm x := funext hφm
    rw [eQ, eφ]
    exact boxProbExpect_add_const_potential cQm cφm km
  rw [e1, e2]
  have hτ2 : 0 ≤ τ ^ 2 := sq_nonneg τ
  have hKτ := mul_le_mul_of_nonneg_right hK hτ2
  exact hcub.trans (by linarith)

/-- **THE SECOND DIFFERENCE OF THREE MEANS ALONG A CURVE IN A MOVING FRAME.** If the data of a
    step exist at every base point `s` and every step `τ ≤ τ₀` with `|s| + τ ≤ t`, with one
    coefficient `K` and suprema `a₁`, `b` with `τ₀ b ≤ 1 / 8`, and `|φ s| ≤ a` on the box along
    the curve, then the second difference of the means over `-t`, `0`, `t` is at most `K t²`:
    the suprema leave the bound. -/
theorem abs_meanSecondDiff3_curve_le (h : lo < hi) {Q φ : ℝ → (Fin D → ℝ) → ℝ}
    (hQ : ∀ s, Continuous (Q s)) (hφ : ∀ s, Continuous (φ s)) {t τ₀ a a₁ b K : ℝ}
    (ht : 0 ≤ t) (hτ₀ : 0 < τ₀) (hb : 0 < b) (hτb : τ₀ * b ≤ 1 / 8)
    (ha : ∀ s : ℝ, |s| ≤ t → ∀ x ∈ boxSet D lo hi, |φ s x| ≤ a)
    (hstep : ∀ s τ : ℝ, 0 < τ → τ ≤ τ₀ → |s| + τ ≤ t →
      MovingStep D lo hi Q φ s τ a₁ b K) :
    |meanSecondDiff3 D lo hi (Q (-t)) (Q 0) (Q t) (φ (-t)) (φ 0) (φ t)| ≤ K * t ^ 2 := by
  have key := abs_second_difference_le_of_local
    (fun s ↦ boxProbExpect D lo hi (Q s) (φ s)) (K := K)
    (C := 768 * a * b ^ 3 + 192 * a₁ * b ^ 2) ht hτ₀ (fun s τ hτ hττ hst ↦
      abs_step_le_of_movingStep h hQ hφ hτ hb
        ((mul_le_mul_of_nonneg_right hττ hb.le).trans hτb)
        (ha s (by linarith)) (hstep s τ hτ hττ hst))
  unfold meanSecondDiff3
  exact key

end

end Aperanton.SecondDifferenceOfThreeMeansAlongACurveInAMovingFrameWithNoCubicRemainder4D
