/-
  Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D
  The excess of the arc over the chord as a function of the trace,
  `fhat t = π/2 - arccos |t/2| - |t/2|`, and its covariance with the squared coordinate under
  Haar measure of SU(2): `∫ fhat (χ g) (sc g ^ 2 - 1/4) = 1 / (20 π)`.
-/
import Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D

set_option linter.style.header false

/-!
# The Haar moment of the excess of the arc over the chord on SU(2)

## What it binds
Root 103's Weyl integration formula of SU(2) (`su2_probHaar_charPlaq_eq_weyl`: the Haar mean
of a continuous function of the character `χ` is `(2/π)` times the integral over `[0, π]` of
its value at `2 cos θ` times `sin² θ`); the coordinate `sc` of
`Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D`.

## The statement it supplies
`haar_moment` is the constant `1 / (20 π)` of `X_le` in
`Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D`, and
`fhat_mono`, `fhat_comon` are the monotonicity that its two-point comparison uses.

## What it proves
* `fhat`, `continuous_fhat`, `abs_fhat_le`: `fhat t = π/2 - arccos |t/2| - |t/2|`, the excess
  `arcsin |s| - |s|` at `s = t/2`, is continuous and at most `π/2 + 1` in absolute value for
  `|t/2| ≤ 1`.
* `fhat_mono`, `fhat_comon`: for `|t/2| ≤ 1` it is monotone in `|t|`, and
  `(fhat t - fhat t') ((t/2)² - (t'/2)²) ≥ 0`.
* `int_half1`, `int_half2`, `int_weyl`: the two halves of the integral over `[0, π]`, each
  `1/80` by an explicit antiderivative, and their sum `1/40`.
* `haar_moment`: `∫ fhat (χ g) (sc g ^ 2 - 1/4) dg = 1 / (20 π)`.
* `integral_sc_sq`: `∫ sc g ^ 2 dg = 1/4`.

## The domain of the theorems
SU(2) with its fundamental character and probability Haar measure; real integrals over
`[0, π]`.
-/

set_option autoImplicit false

namespace Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.Su2OneLinkSharpRow4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-- The excess of the arc over the chord, as a function of the trace. -/
noncomputable def fhat (t : ℝ) : ℝ := Real.pi / 2 - Real.arccos |t / 2| - |t / 2|

lemma continuous_fhat : Continuous fhat := by
  unfold fhat
  exact (continuous_const.sub
    (Real.continuous_arccos.comp (continuous_id.div_const 2).abs)).sub
    (continuous_id.div_const 2).abs

lemma fhat_mono {t t' : ℝ} (h : |t' / 2| ≤ |t / 2|) (ht : |t / 2| ≤ 1) : fhat t' ≤ fhat t := by
  unfold fhat
  have h0 : 0 ≤ |t' / 2| := abs_nonneg _
  have hc := abs_cos_sub_cos_le (Real.arccos |t / 2|) (Real.arccos |t' / 2|)
  rw [Real.cos_arccos (by linarith [abs_nonneg (t / 2)]) ht,
    Real.cos_arccos (by linarith) (h.trans ht)] at hc
  have ha : Real.arccos |t / 2| ≤ Real.arccos |t' / 2| := Real.arccos_le_arccos h
  rw [abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonpos (by linarith : Real.arccos |t / 2| - Real.arccos |t' / 2| ≤ 0)] at hc
  linarith

lemma abs_fhat_le {t : ℝ} (ht : |t / 2| ≤ 1) : |fhat t| ≤ Real.pi / 2 + 1 := by
  unfold fhat
  have h1 : 0 ≤ Real.arccos |t / 2| := Real.arccos_nonneg _
  have h2 : Real.arccos |t / 2| ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [abs_nonneg (t / 2), Real.pi_pos]

/-- `fhat` and the squared half-trace are comonotone. -/
lemma fhat_comon {t t' : ℝ} (ht : |t / 2| ≤ 1) (ht' : |t' / 2| ≤ 1) :
    0 ≤ (fhat t - fhat t') * ((t / 2) ^ 2 - (t' / 2) ^ 2) := by
  rcases le_total (|t' / 2|) (|t / 2|) with h | h
  · exact mul_nonneg (sub_nonneg.mpr (fhat_mono h ht)) (sub_nonneg.mpr (sq_le_sq.mpr h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (fhat_mono h ht'))
      (sub_nonpos.mpr (sq_le_sq.mpr h))

/-! ### The two antiderivatives -/

lemma int_half1 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
    (Real.pi / 2 - θ - Real.cos θ) * (Real.cos θ ^ 2 - 1 / 4) * Real.sin θ ^ 2 = 1 / 80 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt
      (fun θ : ℝ ↦ 1 / 4 * ((Real.pi / 2 - θ) * (Real.cos θ * Real.sin θ ^ 3)) +
        Real.sin θ ^ 4 / 16 - Real.sin θ ^ 3 / 4 + Real.sin θ ^ 5 / 5)
      ((Real.pi / 2 - θ - Real.cos θ) * (Real.cos θ ^ 2 - 1 / 4) * Real.sin θ ^ 2) θ := by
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
    have hl : HasDerivAt (fun θ : ℝ ↦ Real.pi / 2 - θ) (-1) θ := by
      simpa using (hasDerivAt_id θ).const_sub (Real.pi / 2)
    have hG := ((((hl.mul (hc.mul h3)).const_mul (1 / 4 : ℝ)).add (h4.div_const 16)).sub
      (h3.div_const 4)).add (h5.div_const 5)
    refine hG.congr_deriv ?_
    simp only [Pi.mul_apply]
    have h1 := Real.sin_sq_add_cos_sq θ
    linear_combination
      (Real.sin θ ^ 2 * Real.cos θ - (Real.pi / 2 - θ) * Real.sin θ ^ 2 / 4) * h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [Real.sin_pi_div_two, Real.cos_pi_div_two]

lemma int_half2 : ∫ θ in (Real.pi / 2)..Real.pi,
    (θ - Real.pi / 2 + Real.cos θ) * (Real.cos θ ^ 2 - 1 / 4) * Real.sin θ ^ 2 = 1 / 80 := by
  have hderiv : ∀ θ ∈ Set.uIcc (Real.pi / 2) Real.pi, HasDerivAt
      (fun θ : ℝ ↦ 1 / 4 * ((θ - Real.pi / 2) * (Real.cos θ * Real.sin θ ^ 3)) -
        Real.sin θ ^ 4 / 16 + Real.sin θ ^ 3 / 4 - Real.sin θ ^ 5 / 5)
      ((θ - Real.pi / 2 + Real.cos θ) * (Real.cos θ ^ 2 - 1 / 4) * Real.sin θ ^ 2) θ := by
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
    have hl : HasDerivAt (fun θ : ℝ ↦ θ - Real.pi / 2) 1 θ := by
      simpa using (hasDerivAt_id θ).sub_const (Real.pi / 2)
    have hG := ((((hl.mul (hc.mul h3)).const_mul (1 / 4 : ℝ)).sub (h4.div_const 16)).add
      (h3.div_const 4)).sub (h5.div_const 5)
    refine hG.congr_deriv ?_
    simp only [Pi.mul_apply]
    have h1 := Real.sin_sq_add_cos_sq θ
    linear_combination
      (-((θ - Real.pi / 2) * Real.sin θ ^ 2 / 4) - Real.sin θ ^ 2 * Real.cos θ) * h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [Real.sin_pi_div_two, Real.cos_pi_div_two]

lemma int_weyl : ∫ θ in (0 : ℝ)..Real.pi,
    (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 2 - 1 / 4)) * Real.sin θ ^ 2 = 1 / 40 := by
  have hcf := continuous_fhat
  have hc : Continuous fun θ : ℝ ↦
      (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 2 - 1 / 4)) * Real.sin θ ^ 2 := by
    fun_prop
  have hpi := Real.pi_pos
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (Real.pi / 2)) (hc.intervalIntegrable (Real.pi / 2) Real.pi)]
  have e1 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 2 - 1 / 4)) * Real.sin θ ^ 2 = 1 / 80 := by
    rw [← int_half1]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hθ
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
    have h2 : 2 * Real.cos θ / 2 = Real.cos θ := by ring
    change (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 2 - 1 / 4)) * Real.sin θ ^ 2 =
      (Real.pi / 2 - θ - Real.cos θ) * (Real.cos θ ^ 2 - 1 / 4) * Real.sin θ ^ 2
    unfold fhat
    rw [h2, abs_of_nonneg hcos, Real.arccos_cos hθ.1 (by linarith [hθ.2])]
  have e2 : ∫ θ in (Real.pi / 2)..Real.pi,
      (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 2 - 1 / 4)) * Real.sin θ ^ 2 = 1 / 80 := by
    rw [← int_half2]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hθ
    have hcos : Real.cos θ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])
    have h2 : 2 * Real.cos θ / 2 = Real.cos θ := by ring
    change (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 2 - 1 / 4)) * Real.sin θ ^ 2 =
      (θ - Real.pi / 2 + Real.cos θ) * (Real.cos θ ^ 2 - 1 / 4) * Real.sin θ ^ 2
    unfold fhat
    rw [h2, abs_of_nonpos hcos, Real.arccos_neg,
      Real.arccos_cos (by linarith [hθ.1]) hθ.2]
    ring
  rw [e1, e2]
  norm_num

/-- **The Haar moment.** -/
theorem haar_moment : ∫ g, fhat (χ g) * (sc g ^ 2 - 1 / 4) ∂μH = 1 / (20 * Real.pi) := by
  have hcf := continuous_fhat
  have hf : Continuous fun x : ℝ ↦ fhat x * ((x / 2) ^ 2 - 1 / 4) := by fun_prop
  have h := Aperanton.Ekpyrosis.su2_probHaar_charPlaq_eq_weyl
    (fun x : ℝ ↦ fhat x * ((x / 2) ^ 2 - 1 / 4)) hf
  have h' : ∫ g, fhat (χ g) * (sc g ^ 2 - 1 / 4) ∂μH = 2 / Real.pi *
      ∫ θ in (0 : ℝ)..Real.pi,
        (fhat (2 * Real.cos θ) * ((2 * Real.cos θ / 2) ^ 2 - 1 / 4)) * Real.sin θ ^ 2 := h
  rw [h', int_weyl]
  ring

/-- The second moment of the coordinate under Haar measure. -/
lemma integral_sc_sq : ∫ g, sc g ^ 2 ∂μH = 1 / 4 := by
  have h := Aperanton.CrossoverColdWindowKantorovichEngine4D.integral_su2AxisCoord_sq 1
  simpa [Aperanton.CrossoverColdWindowKantorovichEngine4D.su2AxisCoord, sc] using h

end Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D
