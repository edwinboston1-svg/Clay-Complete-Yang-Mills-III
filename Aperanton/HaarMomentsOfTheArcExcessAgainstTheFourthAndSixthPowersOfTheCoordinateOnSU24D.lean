/-
  Aperanton.HaarMomentsOfTheArcExcessAgainstTheFourthAndSixthPowersOfTheCoordinateOnSU24D
  The Haar moments of the excess of the arc over the chord, `fhat t = π/2 - arccos |t/2| - |t/2|`,
  against the fourth and the sixth power of the coordinate `sc = χ/2` of SU(2):
  `∫ fhat (χ g) (sc g ^ 4 - 1/8) = 107 / (2520 π)` and
  `∫ fhat (χ g) (sc g ^ 6 - 5/64) = 233 / (6720 π)`, with `∫ sc⁴ = 1/8`, `∫ sc⁶ = 5/64`.
-/
import Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D

set_option linter.style.header false

/-!
# The Haar moments of the arc excess against the fourth and sixth powers of the coordinate

## What it binds
Root 103's Weyl integration formula of SU(2) (`su2_probHaar_charPlaq_eq_weyl`); `fhat`,
`continuous_fhat` of root 1530; the coordinate `sc` of root 1529.

## The statement it supplies
Root 1530 holds `haar_moment`: `∫ fhat (χ g) (sc g ^ 2 - 1/4) = 1 / (20 π)`. The two moments
of this module and the two moments of the coordinate are the constants of `X_le_exact` in
`Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D`.

## What it proves
* `int_cos4`, `int_cos6`: `∫₀^π cos⁴ θ sin² θ dθ = π/16` and `∫₀^π cos⁶ θ sin² θ dθ = 5π/128`,
  each by an explicit antiderivative.
* `int_half1_4`, `int_half2_4`, `int_half1_6`, `int_half2_6`: the two halves over `[0, π]` of
  the integral of the arc excess against `(cos⁴ θ - 1/8) sin² θ` are `107/10080` each, and
  against `(cos⁶ θ - 5/64) sin² θ` they are `233/26880` each, by explicit antiderivatives.
* `int_weyl4`, `int_weyl6`: the sums `107/5040` and `233/13440`.
* `haar_moment4`: `∫ fhat (χ g) (sc g ^ 4 - 1/8) dg = 107 / (2520 π)`.
* `haar_moment6`: `∫ fhat (χ g) (sc g ^ 6 - 5/64) dg = 233 / (6720 π)`.
* `integral_sc_pow4`, `integral_sc_pow6`: `∫ sc⁴ = 1/8` and `∫ sc⁶ = 5/64`.

## How it is proved
On `[0, π/2]` the arc excess at `2 cos θ` is `π/2 - θ - cos θ`. With `p` the polynomial in
`sin θ` for which `cos θ · p` is an antiderivative of `(cos^{2j} θ - m) sin² θ` (`m` the Haar
moment, so that no term `θ²` occurs), the function `(π/2 - θ) cos θ · p + Q(sin θ)` is an
antiderivative of the integrand, `Q' = p - (cos^{2j} - m) sin²` in the variable `sin θ`. Each
derivative is checked by a multiple of `sin² θ + cos² θ = 1`; the polynomials and the multiples
were computed by a program kept with the working records of the set.

## The domain of the theorems
SU(2) with its fundamental character and probability Haar measure; real integrals over
`[0, π]`.
-/

set_option autoImplicit false

namespace Aperanton.HaarMomentsOfTheArcExcessAgainstTheFourthAndSixthPowersOfTheCoordinateOnSU24D

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.Su2OneLinkSharpRow4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-! ### The fourth and the sixth moment of the coordinate: the integrals over `[0, π]` -/

lemma int_cos4 : ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 4 * Real.sin θ ^ 2 = Real.pi / 16 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt
      (fun θ : ℝ ↦ Real.cos θ * (7 / 24 * Real.sin θ ^ 3 - 1 / 6 * Real.sin θ ^ 5) + 1 / 16 * θ - 1
        / 16 * (Real.sin θ * Real.cos θ))
      (Real.cos θ ^ 4 * Real.sin θ ^ 2) θ := by
    intro θ _
    have hs := Real.hasDerivAt_sin θ
    have hc := Real.hasDerivAt_cos θ
    have h3 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 3) (3 * Real.sin θ ^ 2 * Real.cos θ) θ := by
      have h := hs.pow 3
      norm_num at h
      exact h
    have h5 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 5) (5 * Real.sin θ ^ 4 * Real.cos θ) θ := by
      have h := hs.pow 5
      norm_num at h
      exact h
    have hp : HasDerivAt (fun θ : ℝ ↦ 7 / 24 * Real.sin θ ^ 3 - 1 / 6 * Real.sin θ ^ 5) (7 / 24 * (3
      * Real.sin θ ^ 2 * Real.cos θ) - 1 / 6 * (5 * Real.sin θ ^ 4 * Real.cos θ)) θ :=
      ((h3.const_mul (7 / 24 : ℝ)).sub (h5.const_mul (1 / 6 : ℝ)))
    have hcp : HasDerivAt (fun θ : ℝ ↦ Real.cos θ * (7 / 24 * Real.sin θ ^ 3 - 1 / 6 * Real.sin θ ^
      5)) (-Real.sin θ * (7 / 24 * Real.sin θ ^ 3 - 1 / 6 * Real.sin θ ^ 5) + Real.cos θ * (7 / 24 *
      (3 * Real.sin θ ^ 2 * Real.cos θ) - 1 / 6 * (5 * Real.sin θ ^ 4 * Real.cos θ))) θ := hc.mul hp
    have hG : HasDerivAt (fun θ : ℝ ↦ Real.cos θ * (7 / 24 * Real.sin θ ^ 3 - 1 / 6 * Real.sin θ ^
      5) + 1 / 16 * θ - 1 / 16 * (Real.sin θ * Real.cos θ)) (-Real.sin θ * (7 / 24 * Real.sin θ ^ 3
      - 1 / 6 * Real.sin θ ^ 5) + Real.cos θ * (7 / 24 * (3 * Real.sin θ ^ 2 * Real.cos θ) - 1 / 6 *
      (5 * Real.sin θ ^ 4 * Real.cos θ)) + 1 / 16 * 1 - 1 / 16 * (Real.cos θ * Real.cos θ + Real.sin
      θ * -Real.sin θ)) θ := (hcp.add ((hasDerivAt_id' θ).const_mul (1 / 16 : ℝ))).sub ((hs.mul
      hc).const_mul (1 / 16 : ℝ))
    refine hG.congr_deriv ?_
    have h1 := Real.sin_sq_add_cos_sq θ
    linear_combination (1 / 6 * Real.sin θ ^ 4 - Real.cos θ ^ 2 * Real.sin θ ^ 2 - 1 / 8 * Real.sin
      θ ^ 2 - 1 / 16) * h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [Real.sin_pi, Real.cos_pi]
  ring

lemma int_cos6 : ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 6 * Real.sin θ ^ 2 = 5 * Real.pi / 128 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt
      (fun θ : ℝ ↦ Real.cos θ * (59 / 192 * Real.sin θ ^ 3 - 17 / 48 * Real.sin θ ^ 5 + 1 / 8 *
        Real.sin θ ^ 7) + 5 / 128 * θ - 5 / 128 * (Real.sin θ * Real.cos θ))
      (Real.cos θ ^ 6 * Real.sin θ ^ 2) θ := by
    intro θ _
    have hs := Real.hasDerivAt_sin θ
    have hc := Real.hasDerivAt_cos θ
    have h3 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 3) (3 * Real.sin θ ^ 2 * Real.cos θ) θ := by
      have h := hs.pow 3
      norm_num at h
      exact h
    have h5 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 5) (5 * Real.sin θ ^ 4 * Real.cos θ) θ := by
      have h := hs.pow 5
      norm_num at h
      exact h
    have h7 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 7) (7 * Real.sin θ ^ 6 * Real.cos θ) θ := by
      have h := hs.pow 7
      norm_num at h
      exact h
    have hp : HasDerivAt (fun θ : ℝ ↦ 59 / 192 * Real.sin θ ^ 3 - 17 / 48 * Real.sin θ ^ 5 + 1 / 8 *
      Real.sin θ ^ 7) (59 / 192 * (3 * Real.sin θ ^ 2 * Real.cos θ) - 17 / 48 * (5 * Real.sin θ ^ 4
      * Real.cos θ) + 1 / 8 * (7 * Real.sin θ ^ 6 * Real.cos θ)) θ := (((h3.const_mul (59 / 192 :
      ℝ)).sub (h5.const_mul (17 / 48 : ℝ))).add (h7.const_mul (1 / 8 : ℝ)))
    have hcp : HasDerivAt (fun θ : ℝ ↦ Real.cos θ * (59 / 192 * Real.sin θ ^ 3 - 17 / 48 * Real.sin
      θ ^ 5 + 1 / 8 * Real.sin θ ^ 7)) (-Real.sin θ * (59 / 192 * Real.sin θ ^ 3 - 17 / 48 *
      Real.sin θ ^ 5 + 1 / 8 * Real.sin θ ^ 7) + Real.cos θ * (59 / 192 * (3 * Real.sin θ ^ 2 *
      Real.cos θ) - 17 / 48 * (5 * Real.sin θ ^ 4 * Real.cos θ) + 1 / 8 * (7 * Real.sin θ ^ 6 *
      Real.cos θ))) θ := hc.mul hp
    have hG : HasDerivAt (fun θ : ℝ ↦ Real.cos θ * (59 / 192 * Real.sin θ ^ 3 - 17 / 48 * Real.sin θ
      ^ 5 + 1 / 8 * Real.sin θ ^ 7) + 5 / 128 * θ - 5 / 128 * (Real.sin θ * Real.cos θ)) (-Real.sin
      θ * (59 / 192 * Real.sin θ ^ 3 - 17 / 48 * Real.sin θ ^ 5 + 1 / 8 * Real.sin θ ^ 7) + Real.cos
      θ * (59 / 192 * (3 * Real.sin θ ^ 2 * Real.cos θ) - 17 / 48 * (5 * Real.sin θ ^ 4 * Real.cos
      θ) + 1 / 8 * (7 * Real.sin θ ^ 6 * Real.cos θ)) + 5 / 128 * 1 - 5 / 128 * (Real.cos θ *
      Real.cos θ + Real.sin θ * -Real.sin θ)) θ := (hcp.add ((hasDerivAt_id' θ).const_mul (5 / 128 :
      ℝ))).sub ((hs.mul hc).const_mul (5 / 128 : ℝ))
    refine hG.congr_deriv ?_
    have h1 := Real.sin_sq_add_cos_sq θ
    linear_combination (-1 / 8 * Real.sin θ ^ 6 + Real.cos θ ^ 2 * Real.sin θ ^ 4 + 11 / 48 *
      Real.sin θ ^ 4 - Real.cos θ ^ 4 * Real.sin θ ^ 2 - Real.cos θ ^ 2 * Real.sin θ ^ 2 - 5 / 64 *
      Real.sin θ ^ 2 - 5 / 128) * h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [Real.sin_pi, Real.cos_pi]
  ring

/-! ### The antiderivatives of the two halves -/

lemma int_half1_4 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
    (Real.pi / 2 - θ - Real.cos θ) * (Real.cos θ ^ 4 - 1 / 8) * Real.sin θ ^ 2 = 107 / 10080 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt
      (fun θ : ℝ ↦ (Real.pi / 2 - θ) * (Real.cos θ * (7 / 24 * Real.sin θ ^ 3 - 1 / 6 * Real.sin θ ^
        5)) + (-(7 / 24) * Real.sin θ ^ 3 + 7 / 96 * Real.sin θ ^ 4 + 2 / 5 * Real.sin θ ^ 5 - 1 /
        36 * Real.sin θ ^ 6 - 1 / 7 * Real.sin θ ^ 7))
      ((Real.pi / 2 - θ - Real.cos θ) * (Real.cos θ ^ 4 - 1 / 8) * Real.sin θ ^ 2) θ := by
    intro θ _
    have hs := Real.hasDerivAt_sin θ
    have hc := Real.hasDerivAt_cos θ
    have h3 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 3) (3 * Real.sin θ ^ 2 * Real.cos θ) θ := by
      have h := hs.pow 3
      norm_num at h
      exact h
    have h4 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 4) (4 * Real.sin θ ^ 3 * Real.cos θ) θ := by
      have h := hs.pow 4
      norm_num at h
      exact h
    have h5 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 5) (5 * Real.sin θ ^ 4 * Real.cos θ) θ := by
      have h := hs.pow 5
      norm_num at h
      exact h
    have h6 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 6) (6 * Real.sin θ ^ 5 * Real.cos θ) θ := by
      have h := hs.pow 6
      norm_num at h
      exact h
    have h7 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 7) (7 * Real.sin θ ^ 6 * Real.cos θ) θ := by
      have h := hs.pow 7
      norm_num at h
      exact h
    have hl : HasDerivAt (fun θ : ℝ ↦ Real.pi / 2 - θ) (-1) θ := by
      simpa using (hasDerivAt_id θ).const_sub (Real.pi / 2)
    have hp : HasDerivAt (fun θ : ℝ ↦ 7 / 24 * Real.sin θ ^ 3 - 1 / 6 * Real.sin θ ^ 5) (7 / 24 * (3
      * Real.sin θ ^ 2 * Real.cos θ) - 1 / 6 * (5 * Real.sin θ ^ 4 * Real.cos θ)) θ :=
      ((h3.const_mul (7 / 24 : ℝ)).sub (h5.const_mul (1 / 6 : ℝ)))
    have hcp : HasDerivAt (fun θ : ℝ ↦ Real.cos θ * (7 / 24 * Real.sin θ ^ 3 - 1 / 6 * Real.sin θ ^
      5)) (-Real.sin θ * (7 / 24 * Real.sin θ ^ 3 - 1 / 6 * Real.sin θ ^ 5) + Real.cos θ * (7 / 24 *
      (3 * Real.sin θ ^ 2 * Real.cos θ) - 1 / 6 * (5 * Real.sin θ ^ 4 * Real.cos θ))) θ := hc.mul hp
    have hQ : HasDerivAt (fun θ : ℝ ↦ -(7 / 24) * Real.sin θ ^ 3 + 7 / 96 * Real.sin θ ^ 4 + 2 / 5 *
      Real.sin θ ^ 5 - 1 / 36 * Real.sin θ ^ 6 - 1 / 7 * Real.sin θ ^ 7) (-(7 / 24) * (3 * Real.sin
      θ ^ 2 * Real.cos θ) + 7 / 96 * (4 * Real.sin θ ^ 3 * Real.cos θ) + 2 / 5 * (5 * Real.sin θ ^ 4
      * Real.cos θ) - 1 / 36 * (6 * Real.sin θ ^ 5 * Real.cos θ) - 1 / 7 * (7 * Real.sin θ ^ 6 *
      Real.cos θ)) θ := (((((h3.const_mul (-(7 / 24) : ℝ)).add (h4.const_mul (7 / 96 : ℝ))).add
      (h5.const_mul (2 / 5 : ℝ))).sub (h6.const_mul (1 / 36 : ℝ))).sub (h7.const_mul (1 / 7 : ℝ)))
    have hG : HasDerivAt (fun θ : ℝ ↦ (Real.pi / 2 - θ) * (Real.cos θ * (7 / 24 * Real.sin θ ^ 3 - 1
      / 6 * Real.sin θ ^ 5)) + (-(7 / 24) * Real.sin θ ^ 3 + 7 / 96 * Real.sin θ ^ 4 + 2 / 5 *
      Real.sin θ ^ 5 - 1 / 36 * Real.sin θ ^ 6 - 1 / 7 * Real.sin θ ^ 7)) (-1 * (Real.cos θ * (7 /
      24 * Real.sin θ ^ 3 - 1 / 6 * Real.sin θ ^ 5)) + (Real.pi / 2 - θ) * (-Real.sin θ * (7 / 24 *
      Real.sin θ ^ 3 - 1 / 6 * Real.sin θ ^ 5) + Real.cos θ * (7 / 24 * (3 * Real.sin θ ^ 2 *
      Real.cos θ) - 1 / 6 * (5 * Real.sin θ ^ 4 * Real.cos θ))) + (-(7 / 24) * (3 * Real.sin θ ^ 2 *
      Real.cos θ) + 7 / 96 * (4 * Real.sin θ ^ 3 * Real.cos θ) + 2 / 5 * (5 * Real.sin θ ^ 4 *
      Real.cos θ) - 1 / 36 * (6 * Real.sin θ ^ 5 * Real.cos θ) - 1 / 7 * (7 * Real.sin θ ^ 6 *
      Real.cos θ))) θ := (hl.mul hcp).add hQ
    refine hG.congr_deriv ?_
    have h1 := Real.sin_sq_add_cos_sq θ
    linear_combination (-Real.cos θ * Real.sin θ ^ 4 + 1 / 6 * (Real.pi / 2 - θ) * Real.sin θ ^ 4 +
      Real.cos θ ^ 3 * Real.sin θ ^ 2 - (Real.pi / 2 - θ) * Real.cos θ ^ 2 * Real.sin θ ^ 2 +
      Real.cos θ * Real.sin θ ^ 2 - 1 / 8 * (Real.pi / 2 - θ) * Real.sin θ ^ 2) * h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [Real.sin_pi_div_two, Real.cos_pi_div_two]

lemma int_half2_4 : ∫ θ in (Real.pi / 2)..Real.pi,
    (θ - Real.pi / 2 + Real.cos θ) * (Real.cos θ ^ 4 - 1 / 8) * Real.sin θ ^ 2 = 107 / 10080 := by
  have hderiv : ∀ θ ∈ Set.uIcc (Real.pi / 2) Real.pi, HasDerivAt
      (fun θ : ℝ ↦ (θ - Real.pi / 2) * (Real.cos θ * (7 / 24 * Real.sin θ ^ 3 - 1 / 6 * Real.sin θ ^
        5)) - (-(7 / 24) * Real.sin θ ^ 3 + 7 / 96 * Real.sin θ ^ 4 + 2 / 5 * Real.sin θ ^ 5 - 1 /
        36 * Real.sin θ ^ 6 - 1 / 7 * Real.sin θ ^ 7))
      ((θ - Real.pi / 2 + Real.cos θ) * (Real.cos θ ^ 4 - 1 / 8) * Real.sin θ ^ 2) θ := by
    intro θ _
    have hs := Real.hasDerivAt_sin θ
    have hc := Real.hasDerivAt_cos θ
    have h3 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 3) (3 * Real.sin θ ^ 2 * Real.cos θ) θ := by
      have h := hs.pow 3
      norm_num at h
      exact h
    have h4 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 4) (4 * Real.sin θ ^ 3 * Real.cos θ) θ := by
      have h := hs.pow 4
      norm_num at h
      exact h
    have h5 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 5) (5 * Real.sin θ ^ 4 * Real.cos θ) θ := by
      have h := hs.pow 5
      norm_num at h
      exact h
    have h6 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 6) (6 * Real.sin θ ^ 5 * Real.cos θ) θ := by
      have h := hs.pow 6
      norm_num at h
      exact h
    have h7 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 7) (7 * Real.sin θ ^ 6 * Real.cos θ) θ := by
      have h := hs.pow 7
      norm_num at h
      exact h
    have hl : HasDerivAt (fun θ : ℝ ↦ θ - Real.pi / 2) 1 θ := by
      simpa using (hasDerivAt_id θ).sub_const (Real.pi / 2)
    have hp : HasDerivAt (fun θ : ℝ ↦ 7 / 24 * Real.sin θ ^ 3 - 1 / 6 * Real.sin θ ^ 5) (7 / 24 * (3
      * Real.sin θ ^ 2 * Real.cos θ) - 1 / 6 * (5 * Real.sin θ ^ 4 * Real.cos θ)) θ :=
      ((h3.const_mul (7 / 24 : ℝ)).sub (h5.const_mul (1 / 6 : ℝ)))
    have hcp : HasDerivAt (fun θ : ℝ ↦ Real.cos θ * (7 / 24 * Real.sin θ ^ 3 - 1 / 6 * Real.sin θ ^
      5)) (-Real.sin θ * (7 / 24 * Real.sin θ ^ 3 - 1 / 6 * Real.sin θ ^ 5) + Real.cos θ * (7 / 24 *
      (3 * Real.sin θ ^ 2 * Real.cos θ) - 1 / 6 * (5 * Real.sin θ ^ 4 * Real.cos θ))) θ := hc.mul hp
    have hQ : HasDerivAt (fun θ : ℝ ↦ -(7 / 24) * Real.sin θ ^ 3 + 7 / 96 * Real.sin θ ^ 4 + 2 / 5 *
      Real.sin θ ^ 5 - 1 / 36 * Real.sin θ ^ 6 - 1 / 7 * Real.sin θ ^ 7) (-(7 / 24) * (3 * Real.sin
      θ ^ 2 * Real.cos θ) + 7 / 96 * (4 * Real.sin θ ^ 3 * Real.cos θ) + 2 / 5 * (5 * Real.sin θ ^ 4
      * Real.cos θ) - 1 / 36 * (6 * Real.sin θ ^ 5 * Real.cos θ) - 1 / 7 * (7 * Real.sin θ ^ 6 *
      Real.cos θ)) θ := (((((h3.const_mul (-(7 / 24) : ℝ)).add (h4.const_mul (7 / 96 : ℝ))).add
      (h5.const_mul (2 / 5 : ℝ))).sub (h6.const_mul (1 / 36 : ℝ))).sub (h7.const_mul (1 / 7 : ℝ)))
    have hG : HasDerivAt (fun θ : ℝ ↦ (θ - Real.pi / 2) * (Real.cos θ * (7 / 24 * Real.sin θ ^ 3 - 1
      / 6 * Real.sin θ ^ 5)) - (-(7 / 24) * Real.sin θ ^ 3 + 7 / 96 * Real.sin θ ^ 4 + 2 / 5 *
      Real.sin θ ^ 5 - 1 / 36 * Real.sin θ ^ 6 - 1 / 7 * Real.sin θ ^ 7)) (1 * (Real.cos θ * (7 / 24
      * Real.sin θ ^ 3 - 1 / 6 * Real.sin θ ^ 5)) + (θ - Real.pi / 2) * (-Real.sin θ * (7 / 24 *
      Real.sin θ ^ 3 - 1 / 6 * Real.sin θ ^ 5) + Real.cos θ * (7 / 24 * (3 * Real.sin θ ^ 2 *
      Real.cos θ) - 1 / 6 * (5 * Real.sin θ ^ 4 * Real.cos θ))) - (-(7 / 24) * (3 * Real.sin θ ^ 2 *
      Real.cos θ) + 7 / 96 * (4 * Real.sin θ ^ 3 * Real.cos θ) + 2 / 5 * (5 * Real.sin θ ^ 4 *
      Real.cos θ) - 1 / 36 * (6 * Real.sin θ ^ 5 * Real.cos θ) - 1 / 7 * (7 * Real.sin θ ^ 6 *
      Real.cos θ))) θ := (hl.mul hcp).sub hQ
    refine hG.congr_deriv ?_
    have h1 := Real.sin_sq_add_cos_sq θ
    linear_combination (Real.cos θ * Real.sin θ ^ 4 + 1 / 6 * (θ - Real.pi / 2) * Real.sin θ ^ 4 -
      Real.cos θ ^ 3 * Real.sin θ ^ 2 - (θ - Real.pi / 2) * Real.cos θ ^ 2 * Real.sin θ ^ 2 -
      Real.cos θ * Real.sin θ ^ 2 - 1 / 8 * (θ - Real.pi / 2) * Real.sin θ ^ 2) * h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [Real.sin_pi_div_two, Real.cos_pi_div_two]

lemma int_half1_6 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
    (Real.pi / 2 - θ - Real.cos θ) * (Real.cos θ ^ 6 - 5 / 64) * Real.sin θ ^ 2 = 233 / 26880 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt
      (fun θ : ℝ ↦ (Real.pi / 2 - θ) * (Real.cos θ * (59 / 192 * Real.sin θ ^ 3 - 17 / 48 * Real.sin
        θ ^ 5 + 1 / 8 * Real.sin θ ^ 7)) + (-(59 / 192) * Real.sin θ ^ 3 + 59 / 768 * Real.sin θ ^ 4
        + 3 / 5 * Real.sin θ ^ 5 - 17 / 288 * Real.sin θ ^ 6 - 3 / 7 * Real.sin θ ^ 7 + 1 / 64 *
        Real.sin θ ^ 8 + 1 / 9 * Real.sin θ ^ 9))
      ((Real.pi / 2 - θ - Real.cos θ) * (Real.cos θ ^ 6 - 5 / 64) * Real.sin θ ^ 2) θ := by
    intro θ _
    have hs := Real.hasDerivAt_sin θ
    have hc := Real.hasDerivAt_cos θ
    have h3 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 3) (3 * Real.sin θ ^ 2 * Real.cos θ) θ := by
      have h := hs.pow 3
      norm_num at h
      exact h
    have h4 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 4) (4 * Real.sin θ ^ 3 * Real.cos θ) θ := by
      have h := hs.pow 4
      norm_num at h
      exact h
    have h5 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 5) (5 * Real.sin θ ^ 4 * Real.cos θ) θ := by
      have h := hs.pow 5
      norm_num at h
      exact h
    have h6 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 6) (6 * Real.sin θ ^ 5 * Real.cos θ) θ := by
      have h := hs.pow 6
      norm_num at h
      exact h
    have h7 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 7) (7 * Real.sin θ ^ 6 * Real.cos θ) θ := by
      have h := hs.pow 7
      norm_num at h
      exact h
    have h8 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 8) (8 * Real.sin θ ^ 7 * Real.cos θ) θ := by
      have h := hs.pow 8
      norm_num at h
      exact h
    have h9 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 9) (9 * Real.sin θ ^ 8 * Real.cos θ) θ := by
      have h := hs.pow 9
      norm_num at h
      exact h
    have hl : HasDerivAt (fun θ : ℝ ↦ Real.pi / 2 - θ) (-1) θ := by
      simpa using (hasDerivAt_id θ).const_sub (Real.pi / 2)
    have hp : HasDerivAt (fun θ : ℝ ↦ 59 / 192 * Real.sin θ ^ 3 - 17 / 48 * Real.sin θ ^ 5 + 1 / 8 *
      Real.sin θ ^ 7) (59 / 192 * (3 * Real.sin θ ^ 2 * Real.cos θ) - 17 / 48 * (5 * Real.sin θ ^ 4
      * Real.cos θ) + 1 / 8 * (7 * Real.sin θ ^ 6 * Real.cos θ)) θ := (((h3.const_mul (59 / 192 :
      ℝ)).sub (h5.const_mul (17 / 48 : ℝ))).add (h7.const_mul (1 / 8 : ℝ)))
    have hcp : HasDerivAt (fun θ : ℝ ↦ Real.cos θ * (59 / 192 * Real.sin θ ^ 3 - 17 / 48 * Real.sin
      θ ^ 5 + 1 / 8 * Real.sin θ ^ 7)) (-Real.sin θ * (59 / 192 * Real.sin θ ^ 3 - 17 / 48 *
      Real.sin θ ^ 5 + 1 / 8 * Real.sin θ ^ 7) + Real.cos θ * (59 / 192 * (3 * Real.sin θ ^ 2 *
      Real.cos θ) - 17 / 48 * (5 * Real.sin θ ^ 4 * Real.cos θ) + 1 / 8 * (7 * Real.sin θ ^ 6 *
      Real.cos θ))) θ := hc.mul hp
    have hQ : HasDerivAt (fun θ : ℝ ↦ -(59 / 192) * Real.sin θ ^ 3 + 59 / 768 * Real.sin θ ^ 4 + 3 /
      5 * Real.sin θ ^ 5 - 17 / 288 * Real.sin θ ^ 6 - 3 / 7 * Real.sin θ ^ 7 + 1 / 64 * Real.sin θ
      ^ 8 + 1 / 9 * Real.sin θ ^ 9) (-(59 / 192) * (3 * Real.sin θ ^ 2 * Real.cos θ) + 59 / 768 * (4
      * Real.sin θ ^ 3 * Real.cos θ) + 3 / 5 * (5 * Real.sin θ ^ 4 * Real.cos θ) - 17 / 288 * (6 *
      Real.sin θ ^ 5 * Real.cos θ) - 3 / 7 * (7 * Real.sin θ ^ 6 * Real.cos θ) + 1 / 64 * (8 *
      Real.sin θ ^ 7 * Real.cos θ) + 1 / 9 * (9 * Real.sin θ ^ 8 * Real.cos θ)) θ :=
      (((((((h3.const_mul (-(59 / 192) : ℝ)).add (h4.const_mul (59 / 768 : ℝ))).add (h5.const_mul (3
      / 5 : ℝ))).sub (h6.const_mul (17 / 288 : ℝ))).sub (h7.const_mul (3 / 7 : ℝ))).add
      (h8.const_mul (1 / 64 : ℝ))).add (h9.const_mul (1 / 9 : ℝ)))
    have hG : HasDerivAt (fun θ : ℝ ↦ (Real.pi / 2 - θ) * (Real.cos θ * (59 / 192 * Real.sin θ ^ 3 -
      17 / 48 * Real.sin θ ^ 5 + 1 / 8 * Real.sin θ ^ 7)) + (-(59 / 192) * Real.sin θ ^ 3 + 59 / 768
      * Real.sin θ ^ 4 + 3 / 5 * Real.sin θ ^ 5 - 17 / 288 * Real.sin θ ^ 6 - 3 / 7 * Real.sin θ ^ 7
      + 1 / 64 * Real.sin θ ^ 8 + 1 / 9 * Real.sin θ ^ 9)) (-1 * (Real.cos θ * (59 / 192 * Real.sin
      θ ^ 3 - 17 / 48 * Real.sin θ ^ 5 + 1 / 8 * Real.sin θ ^ 7)) + (Real.pi / 2 - θ) * (-Real.sin θ
      * (59 / 192 * Real.sin θ ^ 3 - 17 / 48 * Real.sin θ ^ 5 + 1 / 8 * Real.sin θ ^ 7) + Real.cos θ
      * (59 / 192 * (3 * Real.sin θ ^ 2 * Real.cos θ) - 17 / 48 * (5 * Real.sin θ ^ 4 * Real.cos θ)
      + 1 / 8 * (7 * Real.sin θ ^ 6 * Real.cos θ))) + (-(59 / 192) * (3 * Real.sin θ ^ 2 * Real.cos
      θ) + 59 / 768 * (4 * Real.sin θ ^ 3 * Real.cos θ) + 3 / 5 * (5 * Real.sin θ ^ 4 * Real.cos θ)
      - 17 / 288 * (6 * Real.sin θ ^ 5 * Real.cos θ) - 3 / 7 * (7 * Real.sin θ ^ 6 * Real.cos θ) + 1
      / 64 * (8 * Real.sin θ ^ 7 * Real.cos θ) + 1 / 9 * (9 * Real.sin θ ^ 8 * Real.cos θ))) θ :=
      (hl.mul hcp).add hQ
    refine hG.congr_deriv ?_
    have h1 := Real.sin_sq_add_cos_sq θ
    linear_combination (Real.cos θ * Real.sin θ ^ 6 - 1 / 8 * (Real.pi / 2 - θ) * Real.sin θ ^ 6 -
      Real.cos θ ^ 3 * Real.sin θ ^ 4 + (Real.pi / 2 - θ) * Real.cos θ ^ 2 * Real.sin θ ^ 4 - 2 *
      Real.cos θ * Real.sin θ ^ 4 + 11 / 48 * (Real.pi / 2 - θ) * Real.sin θ ^ 4 + Real.cos θ ^ 5 *
      Real.sin θ ^ 2 - (Real.pi / 2 - θ) * Real.cos θ ^ 4 * Real.sin θ ^ 2 + Real.cos θ ^ 3 *
      Real.sin θ ^ 2 - (Real.pi / 2 - θ) * Real.cos θ ^ 2 * Real.sin θ ^ 2 + Real.cos θ * Real.sin θ
      ^ 2 - 5 / 64 * (Real.pi / 2 - θ) * Real.sin θ ^ 2) * h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [Real.sin_pi_div_two, Real.cos_pi_div_two]

lemma int_half2_6 : ∫ θ in (Real.pi / 2)..Real.pi,
    (θ - Real.pi / 2 + Real.cos θ) * (Real.cos θ ^ 6 - 5 / 64) * Real.sin θ ^ 2 = 233 / 26880 := by
  have hderiv : ∀ θ ∈ Set.uIcc (Real.pi / 2) Real.pi, HasDerivAt
      (fun θ : ℝ ↦ (θ - Real.pi / 2) * (Real.cos θ * (59 / 192 * Real.sin θ ^ 3 - 17 / 48 * Real.sin
        θ ^ 5 + 1 / 8 * Real.sin θ ^ 7)) - (-(59 / 192) * Real.sin θ ^ 3 + 59 / 768 * Real.sin θ ^ 4
        + 3 / 5 * Real.sin θ ^ 5 - 17 / 288 * Real.sin θ ^ 6 - 3 / 7 * Real.sin θ ^ 7 + 1 / 64 *
        Real.sin θ ^ 8 + 1 / 9 * Real.sin θ ^ 9))
      ((θ - Real.pi / 2 + Real.cos θ) * (Real.cos θ ^ 6 - 5 / 64) * Real.sin θ ^ 2) θ := by
    intro θ _
    have hs := Real.hasDerivAt_sin θ
    have hc := Real.hasDerivAt_cos θ
    have h3 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 3) (3 * Real.sin θ ^ 2 * Real.cos θ) θ := by
      have h := hs.pow 3
      norm_num at h
      exact h
    have h4 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 4) (4 * Real.sin θ ^ 3 * Real.cos θ) θ := by
      have h := hs.pow 4
      norm_num at h
      exact h
    have h5 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 5) (5 * Real.sin θ ^ 4 * Real.cos θ) θ := by
      have h := hs.pow 5
      norm_num at h
      exact h
    have h6 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 6) (6 * Real.sin θ ^ 5 * Real.cos θ) θ := by
      have h := hs.pow 6
      norm_num at h
      exact h
    have h7 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 7) (7 * Real.sin θ ^ 6 * Real.cos θ) θ := by
      have h := hs.pow 7
      norm_num at h
      exact h
    have h8 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 8) (8 * Real.sin θ ^ 7 * Real.cos θ) θ := by
      have h := hs.pow 8
      norm_num at h
      exact h
    have h9 : HasDerivAt (fun θ : ℝ ↦ Real.sin θ ^ 9) (9 * Real.sin θ ^ 8 * Real.cos θ) θ := by
      have h := hs.pow 9
      norm_num at h
      exact h
    have hl : HasDerivAt (fun θ : ℝ ↦ θ - Real.pi / 2) 1 θ := by
      simpa using (hasDerivAt_id θ).sub_const (Real.pi / 2)
    have hp : HasDerivAt (fun θ : ℝ ↦ 59 / 192 * Real.sin θ ^ 3 - 17 / 48 * Real.sin θ ^ 5 + 1 / 8 *
      Real.sin θ ^ 7) (59 / 192 * (3 * Real.sin θ ^ 2 * Real.cos θ) - 17 / 48 * (5 * Real.sin θ ^ 4
      * Real.cos θ) + 1 / 8 * (7 * Real.sin θ ^ 6 * Real.cos θ)) θ := (((h3.const_mul (59 / 192 :
      ℝ)).sub (h5.const_mul (17 / 48 : ℝ))).add (h7.const_mul (1 / 8 : ℝ)))
    have hcp : HasDerivAt (fun θ : ℝ ↦ Real.cos θ * (59 / 192 * Real.sin θ ^ 3 - 17 / 48 * Real.sin
      θ ^ 5 + 1 / 8 * Real.sin θ ^ 7)) (-Real.sin θ * (59 / 192 * Real.sin θ ^ 3 - 17 / 48 *
      Real.sin θ ^ 5 + 1 / 8 * Real.sin θ ^ 7) + Real.cos θ * (59 / 192 * (3 * Real.sin θ ^ 2 *
      Real.cos θ) - 17 / 48 * (5 * Real.sin θ ^ 4 * Real.cos θ) + 1 / 8 * (7 * Real.sin θ ^ 6 *
      Real.cos θ))) θ := hc.mul hp
    have hQ : HasDerivAt (fun θ : ℝ ↦ -(59 / 192) * Real.sin θ ^ 3 + 59 / 768 * Real.sin θ ^ 4 + 3 /
      5 * Real.sin θ ^ 5 - 17 / 288 * Real.sin θ ^ 6 - 3 / 7 * Real.sin θ ^ 7 + 1 / 64 * Real.sin θ
      ^ 8 + 1 / 9 * Real.sin θ ^ 9) (-(59 / 192) * (3 * Real.sin θ ^ 2 * Real.cos θ) + 59 / 768 * (4
      * Real.sin θ ^ 3 * Real.cos θ) + 3 / 5 * (5 * Real.sin θ ^ 4 * Real.cos θ) - 17 / 288 * (6 *
      Real.sin θ ^ 5 * Real.cos θ) - 3 / 7 * (7 * Real.sin θ ^ 6 * Real.cos θ) + 1 / 64 * (8 *
      Real.sin θ ^ 7 * Real.cos θ) + 1 / 9 * (9 * Real.sin θ ^ 8 * Real.cos θ)) θ :=
      (((((((h3.const_mul (-(59 / 192) : ℝ)).add (h4.const_mul (59 / 768 : ℝ))).add (h5.const_mul (3
      / 5 : ℝ))).sub (h6.const_mul (17 / 288 : ℝ))).sub (h7.const_mul (3 / 7 : ℝ))).add
      (h8.const_mul (1 / 64 : ℝ))).add (h9.const_mul (1 / 9 : ℝ)))
    have hG : HasDerivAt (fun θ : ℝ ↦ (θ - Real.pi / 2) * (Real.cos θ * (59 / 192 * Real.sin θ ^ 3 -
      17 / 48 * Real.sin θ ^ 5 + 1 / 8 * Real.sin θ ^ 7)) - (-(59 / 192) * Real.sin θ ^ 3 + 59 / 768
      * Real.sin θ ^ 4 + 3 / 5 * Real.sin θ ^ 5 - 17 / 288 * Real.sin θ ^ 6 - 3 / 7 * Real.sin θ ^ 7
      + 1 / 64 * Real.sin θ ^ 8 + 1 / 9 * Real.sin θ ^ 9)) (1 * (Real.cos θ * (59 / 192 * Real.sin θ
      ^ 3 - 17 / 48 * Real.sin θ ^ 5 + 1 / 8 * Real.sin θ ^ 7)) + (θ - Real.pi / 2) * (-Real.sin θ *
      (59 / 192 * Real.sin θ ^ 3 - 17 / 48 * Real.sin θ ^ 5 + 1 / 8 * Real.sin θ ^ 7) + Real.cos θ *
      (59 / 192 * (3 * Real.sin θ ^ 2 * Real.cos θ) - 17 / 48 * (5 * Real.sin θ ^ 4 * Real.cos θ) +
      1 / 8 * (7 * Real.sin θ ^ 6 * Real.cos θ))) - (-(59 / 192) * (3 * Real.sin θ ^ 2 * Real.cos θ)
      + 59 / 768 * (4 * Real.sin θ ^ 3 * Real.cos θ) + 3 / 5 * (5 * Real.sin θ ^ 4 * Real.cos θ) -
      17 / 288 * (6 * Real.sin θ ^ 5 * Real.cos θ) - 3 / 7 * (7 * Real.sin θ ^ 6 * Real.cos θ) + 1 /
      64 * (8 * Real.sin θ ^ 7 * Real.cos θ) + 1 / 9 * (9 * Real.sin θ ^ 8 * Real.cos θ))) θ :=
      (hl.mul hcp).sub hQ
    refine hG.congr_deriv ?_
    have h1 := Real.sin_sq_add_cos_sq θ
    linear_combination (-Real.cos θ * Real.sin θ ^ 6 - 1 / 8 * (θ - Real.pi / 2) * Real.sin θ ^ 6 +
      Real.cos θ ^ 3 * Real.sin θ ^ 4 + (θ - Real.pi / 2) * Real.cos θ ^ 2 * Real.sin θ ^ 4 + 2 *
      Real.cos θ * Real.sin θ ^ 4 + 11 / 48 * (θ - Real.pi / 2) * Real.sin θ ^ 4 - Real.cos θ ^ 5 *
      Real.sin θ ^ 2 - (θ - Real.pi / 2) * Real.cos θ ^ 4 * Real.sin θ ^ 2 - Real.cos θ ^ 3 *
      Real.sin θ ^ 2 - (θ - Real.pi / 2) * Real.cos θ ^ 2 * Real.sin θ ^ 2 - Real.cos θ * Real.sin θ
      ^ 2 - 5 / 64 * (θ - Real.pi / 2) * Real.sin θ ^ 2) * h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [Real.sin_pi_div_two, Real.cos_pi_div_two]

/-! ### The moments -/

lemma int_weyl4 : ∫ θ in (0 : ℝ)..Real.pi,
    (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 4 - 1 / 8)) * Real.sin θ ^ 2 = 107 / 5040 := by
  have hcf := continuous_fhat
  have hc : Continuous fun θ : ℝ ↦
      (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 4 - 1 / 8)) * Real.sin θ ^ 2 := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (Real.pi / 2)) (hc.intervalIntegrable (Real.pi / 2) Real.pi)]
  have e1 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 4 - 1 / 8)) * Real.sin θ ^ 2 = 107 / 10080 :=
        by
    rw [← int_half1_4]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have h2 : 2 * Real.cos θ / 2 = Real.cos θ := by ring
    change (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 4 - 1 / 8)) * Real.sin θ ^ 2 =
      (Real.pi / 2 - θ - Real.cos θ) * (Real.cos θ ^ 4 - 1 / 8) * Real.sin θ ^ 2
    unfold fhat
    rw [h2, abs_of_nonneg hcos, Real.arccos_cos hθ.1 (by linarith [hθ.2, Real.pi_pos])]
  have e2 : ∫ θ in (Real.pi / 2)..Real.pi,
      (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 4 - 1 / 8)) * Real.sin θ ^ 2 = 107 / 10080 :=
        by
    rw [← int_half2_4]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos : Real.cos θ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have h2 : 2 * Real.cos θ / 2 = Real.cos θ := by ring
    change (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 4 - 1 / 8)) * Real.sin θ ^ 2 =
      (θ - Real.pi / 2 + Real.cos θ) * (Real.cos θ ^ 4 - 1 / 8) * Real.sin θ ^ 2
    unfold fhat
    rw [h2, abs_of_nonpos hcos, Real.arccos_neg,
      Real.arccos_cos (by linarith [hθ.1, Real.pi_pos]) hθ.2]
    ring
  rw [e1, e2]
  norm_num

/-- **The Haar moment against the fourth power of the coordinate.** -/
theorem haar_moment4 : ∫ g, fhat (χ g) * (sc g ^ 4 - 1 / 8) ∂μH = 107 / (2520 * Real.pi) := by
  have hcf := continuous_fhat
  have hf : Continuous fun x : ℝ ↦ fhat x * ((x / 2) ^ 4 - 1 / 8) := by fun_prop
  have h := Aperanton.Ekpyrosis.su2_probHaar_charPlaq_eq_weyl
    (fun x : ℝ ↦ fhat x * ((x / 2) ^ 4 - 1 / 8)) hf
  have h' : ∫ g, fhat (χ g) * (sc g ^ 4 - 1 / 8) ∂μH = 2 / Real.pi *
      ∫ θ in (0 : ℝ)..Real.pi,
        (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 4 - 1 / 8)) * Real.sin θ ^ 2 := h
  rw [h', int_weyl4]
  have hpi := Real.pi_pos
  field_simp
  ring

/-- The fourth moment of the coordinate under Haar measure. -/
lemma integral_sc_pow4 : ∫ g, sc g ^ 4 ∂μH = 1 / 8 := by
  have hf : Continuous fun x : ℝ ↦ (x / 2) ^ 4 := by fun_prop
  have h := Aperanton.Ekpyrosis.su2_probHaar_charPlaq_eq_weyl (fun x : ℝ ↦ (x / 2) ^ 4) hf
  have h' : ∫ g, sc g ^ 4 ∂μH = 2 / Real.pi *
      ∫ θ in (0 : ℝ)..Real.pi, (2 * Real.cos θ / 2) ^ 4 * Real.sin θ ^ 2 := h
  have e : (fun θ : ℝ ↦ (2 * Real.cos θ / 2) ^ 4 * Real.sin θ ^ 2) = fun θ ↦
      Real.cos θ ^ 4 * Real.sin θ ^ 2 := by
    funext θ
    ring
  rw [h', e, int_cos4]
  have hpi := Real.pi_pos
  field_simp
  ring

lemma int_weyl6 : ∫ θ in (0 : ℝ)..Real.pi,
    (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 6 - 5 / 64)) * Real.sin θ ^ 2 = 233 / 13440 :=
      by
  have hcf := continuous_fhat
  have hc : Continuous fun θ : ℝ ↦
      (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 6 - 5 / 64)) * Real.sin θ ^ 2 := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (Real.pi / 2)) (hc.intervalIntegrable (Real.pi / 2) Real.pi)]
  have e1 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 6 - 5 / 64)) * Real.sin θ ^ 2 = 233 / 26880
        := by
    rw [← int_half1_6]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have h2 : 2 * Real.cos θ / 2 = Real.cos θ := by ring
    change (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 6 - 5 / 64)) * Real.sin θ ^ 2 =
      (Real.pi / 2 - θ - Real.cos θ) * (Real.cos θ ^ 6 - 5 / 64) * Real.sin θ ^ 2
    unfold fhat
    rw [h2, abs_of_nonneg hcos, Real.arccos_cos hθ.1 (by linarith [hθ.2, Real.pi_pos])]
  have e2 : ∫ θ in (Real.pi / 2)..Real.pi,
      (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 6 - 5 / 64)) * Real.sin θ ^ 2 = 233 / 26880
        := by
    rw [← int_half2_6]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos : Real.cos θ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have h2 : 2 * Real.cos θ / 2 = Real.cos θ := by ring
    change (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 6 - 5 / 64)) * Real.sin θ ^ 2 =
      (θ - Real.pi / 2 + Real.cos θ) * (Real.cos θ ^ 6 - 5 / 64) * Real.sin θ ^ 2
    unfold fhat
    rw [h2, abs_of_nonpos hcos, Real.arccos_neg,
      Real.arccos_cos (by linarith [hθ.1, Real.pi_pos]) hθ.2]
    ring
  rw [e1, e2]
  norm_num

/-- **The Haar moment against the sixth power of the coordinate.** -/
theorem haar_moment6 : ∫ g, fhat (χ g) * (sc g ^ 6 - 5 / 64) ∂μH = 233 / (6720 * Real.pi) := by
  have hcf := continuous_fhat
  have hf : Continuous fun x : ℝ ↦ fhat x * ((x / 2) ^ 6 - 5 / 64) := by fun_prop
  have h := Aperanton.Ekpyrosis.su2_probHaar_charPlaq_eq_weyl
    (fun x : ℝ ↦ fhat x * ((x / 2) ^ 6 - 5 / 64)) hf
  have h' : ∫ g, fhat (χ g) * (sc g ^ 6 - 5 / 64) ∂μH = 2 / Real.pi *
      ∫ θ in (0 : ℝ)..Real.pi,
        (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 6 - 5 / 64)) * Real.sin θ ^ 2 := h
  rw [h', int_weyl6]
  have hpi := Real.pi_pos
  field_simp
  ring

/-- The sixth moment of the coordinate under Haar measure. -/
lemma integral_sc_pow6 : ∫ g, sc g ^ 6 ∂μH = 5 / 64 := by
  have hf : Continuous fun x : ℝ ↦ (x / 2) ^ 6 := by fun_prop
  have h := Aperanton.Ekpyrosis.su2_probHaar_charPlaq_eq_weyl (fun x : ℝ ↦ (x / 2) ^ 6) hf
  have h' : ∫ g, sc g ^ 6 ∂μH = 2 / Real.pi *
      ∫ θ in (0 : ℝ)..Real.pi, (2 * Real.cos θ / 2) ^ 6 * Real.sin θ ^ 2 := h
  have e : (fun θ : ℝ ↦ (2 * Real.cos θ / 2) ^ 6 * Real.sin θ ^ 2) = fun θ ↦
      Real.cos θ ^ 6 * Real.sin θ ^ 2 := by
    funext θ
    ring
  rw [h', e, int_cos6]
  have hpi := Real.pi_pos
  field_simp
  ring

end Aperanton.HaarMomentsOfTheArcExcessAgainstTheFourthAndSixthPowersOfTheCoordinateOnSU24D
