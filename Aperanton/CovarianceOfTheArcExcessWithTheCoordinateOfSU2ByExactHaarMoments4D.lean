/-
  Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D
  The covariance of the excess of the arc over the chord with the coordinate under a tilted
  law of SU(2), by exact Haar moments. With `dens B₀ kp g = exp (kp · sc g + pr B₀ g)`,
  `pr B₀ 1 = 0`, `kp ≥ 0`, `F g = fhat (χ g)`, `ω = shc (2 √qn B₀) - 1` and
  `l = (shc (2 kp) - 1) / 4`:
  `∫ dens · ∫ F sc dens - ∫ F dens · ∫ sc dens ≤
  kp ((1/20 + 29/504 ω + 1/84 ω²) + l (107/2520 + 185/4032 ω + 11/1344 ω²)) / π`.
-/
import Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D
import Aperanton.HaarMomentsOfTheArcExcessAgainstTheFourthAndSixthPowersOfTheCoordinateOnSU24D

set_option linter.style.header false

/-!
# The covariance of the arc excess with the coordinate, by exact Haar moments

## What it binds
Root 482's `shc`, `shc_mono`, `one_le_shc`, `pair_law`, `Psi`; `weighted_two_point_le` and
`integral_lin4` of root 1526; `fhat`, `fhat_mono`, `haar_moment`, `integral_sc_sq` of root 1530;
the symmetrisation `integral_dens_even`, `integral_dens_odd` of root 1531; the moments of
`Aperanton.HaarMomentsOfTheArcExcessAgainstTheFourthAndSixthPowersOfTheCoordinateOnSU24D`.

## The statement it supplies
Root 1531 holds `X_le`: the same covariance is at most
`kp (shc (2 kp) + shc kp) / 2 · shc (2 √qn B₀)² / (20 π)`, with the kernel and the transverse
weight each taken at its maximum. `X_le_exact` is the second term of the right side of
`frame_bound_exact` in
`Aperanton.OneLinkCovarianceBoundOfSU2WithTheArcExcessByExactMoments4D`.
At `kp = 1.0565`, `2 √qn B₀ = 1.3370` (the tilt of norm `1.704` at the cosine `0.62`), in double
arithmetic, the covariance is `0.02730`, the bound of root 1531 reads `0.04618` and the bound of
this module `0.02809`.

## What it proves
* `sinh_eq_mul_shc`, `cosh_sub_one_eq`: `sinh u = u shc u` and
  `cosh x - 1 = (x²/2) shc (x/2)²`.
* `shc_sub_one_chord`: `(shc z - 1) Z² ≤ (shc Z - 1) z²` for `0 ≤ z ≤ Z`.
* `lamK`, `lamK_nonneg`, `shc_le_chord`: with `lamK κ = (shc (2 κ) - 1) / 4`,
  `shc (κ p) ≤ 1 + lamK κ · p²` for `κ ≥ 0`, `0 ≤ p ≤ 2`.
* `kernel_le_chord`: for `κ ≥ 0`, `|t| ≤ |u| ≤ 1`,
  `u sinh (κ u) cosh (κ t) - t sinh (κ t) cosh (κ u) ≤
  κ ((u² + lamK κ · u⁴) - (t² + lamK κ · t⁴))`.
* `class_weight_le_chord`: for `H` continuous and nonnegative on `[-2, 2]`,
  `∫ H (χ g) exp (pr B₀ g) ≤ ∫ H (χ g) (1 + (shc (2 √qn B₀) - 1) (1 - sc g ^ 2))`.
* `weight_transfer_two_point_fn`: on a probability space, the two-point form
  `∫ F S e · ∫ e - ∫ F e · ∫ S e` under a weight `e ≥ 0` is at most the same form under a weight
  `ê`, when `e` is at most `ê` against the two nonnegative functions that occur.
* `xpoly`, `bm_p4`, `bm_p6`: the polynomial
  `(1/20 + 29/504 ω + 1/84 ω²) + l (107/2520 + 185/4032 ω + 11/1344 ω²)`; boundedness and
  measurability of `sc⁴`, `sc⁶`.
* `X_le_exact`: for `B₀` of the shape with `pr B₀ 1 = 0` and `kp ≥ 0`, with `e = dens B₀ kp` and
  `F g = fhat (χ g)`:
  `∫ e · ∫ F sc e - ∫ F e · ∫ sc e ≤ kp · xpoly (shc (2 √qn B₀) - 1) (lamK kp) / π`.

## How it is proved
After the symmetrisation of root 1531 the covariance is a two-point form with the kernel
`u sinh (kp u) cosh (kp t) - t sinh (kp t) cosh (kp u) =
kp (u² - t²) (shc (kp (u + t)) + shc (kp (u - t))) / 2`. As a function of `z²`, `shc z - 1` lies
below its chord, which gives the kernel bound with `S = sc² + l sc⁴` in the place of `sc²`. The
class average of the transverse weight on the class of `g` is `shc (2 √qn B₀ · √(1 - sc g ²))`
(root 482's pair law), at most `1 + ω (1 - sc g ²)` by the same chord. What remains is the
two-point form of `F` and `S` under the class function `1 + ω (1 - sc²)`: a combination of the
Haar moments of `F` against `sc²`, `sc⁴`, `sc⁶` and of the moments `1/4`, `1/8`, `5/64`, in which
the Haar mean of `F` cancels.

## The domain of the theorems
SU(2) with its fundamental character and probability Haar measure.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D
open Aperanton.HaarMomentsOfTheArcExcessAgainstTheFourthAndSixthPowersOfTheCoordinateOnSU24D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D (abs_pr_le)

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-! ### The chord bound of `shc` -/

lemma sinh_eq_mul_shc (u : ℝ) : Real.sinh u = u * shc u := by
  rcases eq_or_ne u 0 with h | h
  · rw [h, Real.sinh_zero, zero_mul]
  · rw [shc_eq h]
    field_simp

lemma cosh_sub_one_eq (x : ℝ) : Real.cosh x - 1 = x ^ 2 / 2 * shc (x / 2) ^ 2 := by
  have h2 : Real.cosh x = Real.cosh (2 * (x / 2)) := by
    congr 1
    ring
  have h3 := Real.cosh_two_mul (x / 2)
  have h4 := Real.cosh_sq (x / 2)
  have h5 := sinh_eq_mul_shc (x / 2)
  rw [h2, h3, h4, h5]
  ring

/-- The chord bound: `(shc z - 1) Z² ≤ (shc Z - 1) z²` for `0 ≤ z ≤ Z`. -/
lemma shc_sub_one_chord {z Z : ℝ} (hz : 0 ≤ z) (hzZ : z ≤ Z) :
    (shc z - 1) * Z ^ 2 ≤ (shc Z - 1) * z ^ 2 := by
  have e : ∀ w : ℝ, shc w - 1 = ∫ r in (0 : ℝ)..1, (Real.cosh (w * r) - 1) := by
    intro w
    unfold shc
    rw [intervalIntegral.integral_sub (shc_ii w) intervalIntegrable_const]
    simp
  have hi : ∀ w : ℝ, IntervalIntegrable (fun r : ℝ ↦ Real.cosh (w * r) - 1) volume 0 1 :=
    fun w ↦ (shc_ii w).sub intervalIntegrable_const
  rw [e z, e Z, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on zero_le_one ((hi z).mul_const _) ((hi Z).mul_const _)
    fun r hr ↦ ?_
  have hr0 : 0 ≤ r := hr.1
  have hzr : 0 ≤ z * r := mul_nonneg hz hr0
  have hzZr : z * r ≤ Z * r := mul_le_mul_of_nonneg_right hzZ hr0
  rw [cosh_sub_one_eq, cosh_sub_one_eq]
  have h1 : shc (z * r / 2) ≤ shc (Z * r / 2) := shc_mono (by linarith) (by linarith)
  have h2 : shc (z * r / 2) ^ 2 ≤ shc (Z * r / 2) ^ 2 := pow_le_pow_left₀ (shc_pos _).le h1 2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (z * r) ^ 2 / 2 * Z ^ 2)
  calc (z * r) ^ 2 / 2 * shc (z * r / 2) ^ 2 * Z ^ 2
      = (z * r) ^ 2 / 2 * Z ^ 2 * shc (z * r / 2) ^ 2 := by ring
    _ ≤ (z * r) ^ 2 / 2 * Z ^ 2 * shc (Z * r / 2) ^ 2 := h3
    _ = (Z * r) ^ 2 / 2 * shc (Z * r / 2) ^ 2 * z ^ 2 := by ring

/-- The chord slope of `shc` on `[0, 2 κ]` in the variable `(z / κ)²`. -/
noncomputable def lamK (κ : ℝ) : ℝ := (shc (2 * κ) - 1) / 4

lemma lamK_nonneg (κ : ℝ) : 0 ≤ lamK κ := by
  unfold lamK
  linarith [one_le_shc (2 * κ)]

lemma shc_le_chord {κ p : ℝ} (hκ : 0 ≤ κ) (hp0 : 0 ≤ p) (hp2 : p ≤ 2) :
    shc (κ * p) ≤ 1 + lamK κ * p ^ 2 := by
  rcases hκ.eq_or_lt with h | h
  · rw [← h, zero_mul, shc_zero]
    have h1 := mul_nonneg (lamK_nonneg 0) (sq_nonneg p)
    linarith
  · have hκp : κ * p ≤ 2 * κ := by
      have h1 := mul_le_mul_of_nonneg_left hp2 hκ
      linarith
    have hc := shc_sub_one_chord (z := κ * p) (Z := 2 * κ) (mul_nonneg hκ hp0) hκp
    have h4 : (shc (κ * p) - 1) * (4 * κ ^ 2) ≤ lamK κ * p ^ 2 * (4 * κ ^ 2) := by
      have e1 : (shc (κ * p) - 1) * (2 * κ) ^ 2 = (shc (κ * p) - 1) * (4 * κ ^ 2) := by ring
      have e2 : (shc (2 * κ) - 1) * (κ * p) ^ 2 = lamK κ * p ^ 2 * (4 * κ ^ 2) := by
        unfold lamK
        ring
      rw [e1, e2] at hc
      exact hc
    have h5 := le_of_mul_le_mul_right h4 (by positivity : (0 : ℝ) < 4 * κ ^ 2)
    linarith

/-! ### The kernel -/

/-- The two-point kernel is at most `κ` times the difference of `s² + lamK κ · s⁴`. -/
lemma kernel_le_chord {κ u t : ℝ} (hκ : 0 ≤ κ) (h : |t| ≤ |u|) (hu : |u| ≤ 1) :
    u * Real.sinh (κ * u) * Real.cosh (κ * t) - t * Real.sinh (κ * t) * Real.cosh (κ * u) ≤
      κ * ((u ^ 2 + lamK κ * (u ^ 2) ^ 2) - (t ^ 2 + lamK κ * (t ^ 2) ^ 2)) := by
  have ev : ∀ z : ℝ, z * Real.sinh (κ * z) = |z| * Real.sinh (κ * |z|) := by
    intro z
    rcases abs_cases z with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
    · rw [h1, mul_neg, Real.sinh_neg]
      ring
  have evc : ∀ z : ℝ, Real.cosh (κ * z) = Real.cosh (κ * |z|) := by
    intro z
    rcases abs_cases z with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
    · rw [h1, mul_neg, Real.cosh_neg]
  rw [ev u, ev t, evc u, evc t, ← sq_abs u, ← sq_abs t]
  have hU := abs_nonneg u
  have hV := abs_nonneg t
  have h1 := Real.sinh_add (κ * |u|) (κ * |t|)
  have h2 := Real.sinh_sub (κ * |u|) (κ * |t|)
  have key : |u| * Real.sinh (κ * |u|) * Real.cosh (κ * |t|) -
      |t| * Real.sinh (κ * |t|) * Real.cosh (κ * |u|) =
      (|u| - |t|) / 2 * Real.sinh (κ * |u| + κ * |t|) +
        (|u| + |t|) / 2 * Real.sinh (κ * |u| - κ * |t|) := by
    rw [h1, h2]
    ring
  rw [key]
  have b1 : Real.sinh (κ * |u| + κ * |t|) ≤
      κ * (|u| + |t|) * (1 + lamK κ * (|u| + |t|) ^ 2) := by
    have e : κ * |u| + κ * |t| = κ * (|u| + |t|) := by ring
    rw [e, sinh_eq_mul_shc]
    exact mul_le_mul_of_nonneg_left (shc_le_chord hκ (by linarith) (by linarith))
      (mul_nonneg hκ (by linarith))
  have b2 : Real.sinh (κ * |u| - κ * |t|) ≤
      κ * (|u| - |t|) * (1 + lamK κ * (|u| - |t|) ^ 2) := by
    have e : κ * |u| - κ * |t| = κ * (|u| - |t|) := by ring
    rw [e, sinh_eq_mul_shc]
    exact mul_le_mul_of_nonneg_left (shc_le_chord hκ (by linarith) (by linarith))
      (mul_nonneg hκ (by linarith))
  have c1 := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ (|u| - |t|) / 2)
  have c2 := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ (|u| + |t|) / 2)
  calc (|u| - |t|) / 2 * Real.sinh (κ * |u| + κ * |t|) +
        (|u| + |t|) / 2 * Real.sinh (κ * |u| - κ * |t|)
      ≤ (|u| - |t|) / 2 * (κ * (|u| + |t|) * (1 + lamK κ * (|u| + |t|) ^ 2)) +
        (|u| + |t|) / 2 * (κ * (|u| - |t|) * (1 + lamK κ * (|u| - |t|) ^ 2)) :=
        add_le_add c1 c2
    _ = κ * ((|u| ^ 2 + lamK κ * (|u| ^ 2) ^ 2) - (|t| ^ 2 + lamK κ * (|t| ^ 2) ^ 2)) := by
        ring

variable {B₀ : Matrix (Fin 2) (Fin 2) ℂ}

/-! ### The transverse weight against a class function -/

/-- Against a nonnegative class function the transverse weight is at most the class function
`1 + (shc (2 √(qn B₀)) - 1) (1 - sc²)`. -/
lemma class_weight_le_chord (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {H : ℝ → ℝ}
    (hH : Continuous H) (hH0 : ∀ t ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ H t) :
    ∫ g, H (χ g) * Real.exp (pr B₀ g) ∂μH ≤
      ∫ g, H (χ g) * (1 + (shc (2 * Real.sqrt (qn B₀)) - 1) * (1 - sc g ^ 2)) ∂μH := by
  obtain ⟨r, u, hr0, hr2, hBu⟩ := exists_polar hB
  have hr : Real.sqrt (qn B₀) = r := by
    rw [← hr2]
    exact Real.sqrt_sq hr0
  have hpr : ∀ g, pr B₀ g = r * χ (u * g) := fun g ↦ by rw [hBu, pr_smul, pr_rho]
  rw [hr]
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = shc (2 * r) - 1 := ⟨_, rfl⟩
  rw [← hω]
  rcases hr0.eq_or_lt with h0 | hpos
  · have he : ∀ g, Real.exp (pr B₀ g) = 1 := fun g ↦ by
      rw [hpr, ← h0, zero_mul, Real.exp_zero]
    have hω0 : ω = 0 := by rw [hω, ← h0, mul_zero, shc_zero, sub_self]
    refine le_of_eq ?_
    congr 1
    funext g
    rw [he, hω0]
    ring
  · have hχu : χ u = 0 := by
      have h1 := hpr 1
      rw [hB1, mul_one] at h1
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact absurd h2 hpos.ne'
      · exact h2
    have hH' : Continuous fun t : ℝ ↦ H t * (1 + ω * (1 - (t / 2) ^ 2)) :=
      hH.mul (by fun_prop)
    have hp : ∫ g, H (χ g) * Real.exp (r * χ (u * g)) ∂μH =
        1 / Real.pi * ∫ t in (-1 : ℝ)..1, H (2 * t) * Psi (2 * r) (1 - t ^ 2) :=
      pair_law hχu r hH
    have hp0 : ∫ g, H (χ g) * (1 + ω * (1 - (χ g / 2) ^ 2)) ∂μH =
        1 / Real.pi * ∫ t in (-1 : ℝ)..1,
          H (2 * t) * (1 + ω * (1 - (2 * t / 2) ^ 2)) * Psi 0 (1 - t ^ 2) := by
      have h := pair_law hχu 0 hH'
      simp only [zero_mul, Real.exp_zero, mul_one, mul_zero] at h
      exact h
    have e1 : ∫ g, H (χ g) * Real.exp (pr B₀ g) ∂μH =
        ∫ g, H (χ g) * Real.exp (r * χ (u * g)) ∂μH := by
      congr 1
      funext g
      rw [hpr]
    have e2 : ∫ g, H (χ g) * (1 + ω * (1 - sc g ^ 2)) ∂μH =
        ∫ g, H (χ g) * (1 + ω * (1 - (χ g / 2) ^ 2)) ∂μH := rfl
    rw [e1, hp, e2, hp0]
    have hcΨ : Continuous fun t : ℝ ↦ H (2 * t) * Psi (2 * r) (1 - t ^ 2) :=
      (hH.comp (continuous_const.mul continuous_id)).mul
        ((continuous_Psi _).comp (continuous_const.sub (continuous_id.pow 2)))
    have hcΨ0 : Continuous fun t : ℝ ↦
        H (2 * t) * (1 + ω * (1 - (2 * t / 2) ^ 2)) * Psi 0 (1 - t ^ 2) :=
      ((hH.comp (continuous_const.mul continuous_id)).mul (by fun_prop)).mul
        ((continuous_Psi 0).comp (continuous_const.sub (continuous_id.pow 2)))
    have hmono : ∫ t in (-1 : ℝ)..1, H (2 * t) * Psi (2 * r) (1 - t ^ 2) ≤
        ∫ t in (-1 : ℝ)..1,
          H (2 * t) * (1 + ω * (1 - (2 * t / 2) ^ 2)) * Psi 0 (1 - t ^ 2) := by
      refine intervalIntegral.integral_mono_on (by norm_num) (hcΨ.intervalIntegrable _ _)
        (hcΨ0.intervalIntegrable _ _) fun t ht ↦ ?_
      have hv0 : 0 ≤ 1 - t ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (by linarith [ht.1] : (0 : ℝ) ≤ 1 + t)]
      have hv1 : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
      have hs1 : Real.sqrt (1 - t ^ 2) ≤ 1 := Real.sqrt_le_one.mpr hv1
      have hs0 : 0 ≤ Real.sqrt (1 - t ^ 2) := Real.sqrt_nonneg _
      have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hv0
      have hH2 : 0 ≤ H (2 * t) := hH0 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2r : 0 ≤ 2 * r := by linarith
      have hzZ : 2 * r * Real.sqrt (1 - t ^ 2) ≤ 2 * r := by
        have h1 := mul_le_mul_of_nonneg_left hs1 h2r
        linarith
      have hch := shc_sub_one_chord (z := 2 * r * Real.sqrt (1 - t ^ 2)) (Z := 2 * r)
        (mul_nonneg h2r hs0) hzZ
      have hsh : shc (2 * r * Real.sqrt (1 - t ^ 2)) ≤ 1 + ω * (1 - t ^ 2) := by
        have h4 : (shc (2 * r * Real.sqrt (1 - t ^ 2)) - 1) * (2 * r) ^ 2 ≤
            ω * (1 - t ^ 2) * (2 * r) ^ 2 := by
          have e : (shc (2 * r) - 1) * (2 * r * Real.sqrt (1 - t ^ 2)) ^ 2 =
              ω * (1 - t ^ 2) * (2 * r) ^ 2 := by
            rw [mul_pow, hsq, hω]
            ring
          rw [e] at hch
          exact hch
        have h5 := le_of_mul_le_mul_right h4 (by positivity : (0 : ℝ) < (2 * r) ^ 2)
        linarith
      unfold Psi
      rw [zero_mul, shc_zero, mul_one]
      have e3 : (2 * t / 2) ^ 2 = t ^ 2 := by ring
      rw [e3]
      have h3 := mul_le_mul_of_nonneg_left hsh
        (mul_nonneg hH2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs0))
      linarith
    exact mul_le_mul_of_nonneg_left hmono (by positivity)

/-! ### The transfer of the weight in a two-point form -/

/-- The weighted two-point form of a pair `F`, `S` under a weight `e` is at most the one under
a weight `ê`, when `e` is at most `ê` against the two nonnegative functions that occur. -/
theorem weight_transfer_two_point_fn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F S e ê : Ω → ℝ} (hF : BM F) (hS : BM S) (he : BM e) (hê : BM ê)
    (he0 : ∀ x, 0 ≤ e x)
    (hT1 : ∀ x, ∫ y, (F x - F y) * (S x - S y) * e y ∂μ ≤
      ∫ y, (F x - F y) * (S x - S y) * ê y ∂μ)
    (hT2 : ∫ x, (F x * S x * (∫ y, ê y ∂μ) - F x * (∫ y, S y * ê y ∂μ) -
        S x * (∫ y, F y * ê y ∂μ) + ∫ y, F y * S y * ê y ∂μ) * e x ∂μ ≤
      ∫ x, (F x * S x * (∫ y, ê y ∂μ) - F x * (∫ y, S y * ê y ∂μ) -
        S x * (∫ y, F y * ê y ∂μ) + ∫ y, F y * S y * ê y ∂μ) * ê x ∂μ) :
    (∫ x, F x * S x * e x ∂μ) * (∫ x, e x ∂μ) - (∫ x, F x * e x ∂μ) * (∫ x, S x * e x ∂μ) ≤
      (∫ x, F x * S x * ê x ∂μ) * (∫ x, ê x ∂μ) -
        (∫ x, F x * ê x ∂μ) * (∫ x, S x * ê x ∂μ) := by
  have ie : Integrable e μ := he.integrable
  have iSe : Integrable (fun x ↦ S x * e x) μ := (hS.mul he).integrable
  have iFe : Integrable (fun x ↦ F x * e x) μ := (hF.mul he).integrable
  have iFSe : Integrable (fun x ↦ F x * S x * e x) μ := ((hF.mul hS).mul he).integrable
  have ig : Integrable ê μ := hê.integrable
  have iSg : Integrable (fun x ↦ S x * ê x) μ := (hS.mul hê).integrable
  have iFg : Integrable (fun x ↦ F x * ê x) μ := (hF.mul hê).integrable
  have iFSg : Integrable (fun x ↦ F x * S x * ê x) μ := ((hF.mul hS).mul hê).integrable
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ, E0 = ∫ x, e x ∂μ := ⟨_, rfl⟩
  obtain ⟨ES, hES⟩ : ∃ ES : ℝ, ES = ∫ x, S x * e x ∂μ := ⟨_, rfl⟩
  obtain ⟨EF, hEF⟩ : ∃ EF : ℝ, EF = ∫ x, F x * e x ∂μ := ⟨_, rfl⟩
  obtain ⟨EFS, hEFS⟩ : ∃ EFS : ℝ, EFS = ∫ x, F x * S x * e x ∂μ := ⟨_, rfl⟩
  obtain ⟨G0, hG0⟩ : ∃ G0 : ℝ, G0 = ∫ x, ê x ∂μ := ⟨_, rfl⟩
  obtain ⟨GS, hGS⟩ : ∃ GS : ℝ, GS = ∫ x, S x * ê x ∂μ := ⟨_, rfl⟩
  obtain ⟨GF, hGF⟩ : ∃ GF : ℝ, GF = ∫ x, F x * ê x ∂μ := ⟨_, rfl⟩
  obtain ⟨GFS, hGFS⟩ : ∃ GFS : ℝ, GFS = ∫ x, F x * S x * ê x ∂μ := ⟨_, rfl⟩
  rw [← hE0, ← hES, ← hEF, ← hEFS, ← hG0, ← hGS, ← hGF, ← hGFS]
  rw [← hG0, ← hGS, ← hGF, ← hGFS] at hT2
  have hin : ∀ x, (F x * S x) * E0 + (-(F x)) * ES + (-(S x)) * EF + 1 * EFS ≤
      (F x * S x) * G0 + (-(F x)) * GS + (-(S x)) * GF + 1 * GFS := by
    intro x
    have h := hT1 x
    have e1 : (fun y ↦ (F x - F y) * (S x - S y) * e y) = fun y ↦
        (F x * S x) * e y + (-(F x)) * (S y * e y) + (-(S x)) * (F y * e y) +
          1 * (F y * S y * e y) := by
      funext y
      ring
    have e2 : (fun y ↦ (F x - F y) * (S x - S y) * ê y) = fun y ↦
        (F x * S x) * ê y + (-(F x)) * (S y * ê y) + (-(S x)) * (F y * ê y) +
          1 * (F y * S y * ê y) := by
      funext y
      ring
    rw [e1, e2, integral_lin4 ie iSe iFe iFSe, integral_lin4 ig iSg iFg iFSg, ← hE0, ← hES,
      ← hEF, ← hEFS, ← hG0, ← hGS, ← hGF, ← hGFS] at h
    exact h
  have iI3 : Integrable (fun x ↦ (F x * S x * G0 - F x * GS - S x * GF + GFS) * e x) μ :=
    (((((hF.mul hS).mul (BM.const G0)).sub (hF.mul (BM.const GS))).sub
      (hS.mul (BM.const GF))).add (BM.const GFS)).mul he |>.integrable
  have iL : Integrable (fun x ↦ E0 * (F x * S x * e x) + (-ES) * (F x * e x) +
      (-EF) * (S x * e x) + EFS * e x) μ :=
    (((iFSe.const_mul E0).add (iFe.const_mul (-ES))).add (iSe.const_mul (-EF))).add
      (ie.const_mul EFS)
  have hout : ∫ x, E0 * (F x * S x * e x) + (-ES) * (F x * e x) + (-EF) * (S x * e x) +
      EFS * e x ∂μ ≤ ∫ x, (F x * S x * G0 - F x * GS - S x * GF + GFS) * e x ∂μ := by
    refine integral_mono iL iI3 fun x ↦ ?_
    change E0 * (F x * S x * e x) + (-ES) * (F x * e x) + (-EF) * (S x * e x) + EFS * e x ≤
      (F x * S x * G0 - F x * GS - S x * GF + GFS) * e x
    have h := mul_le_mul_of_nonneg_right (hin x) (he0 x)
    linarith
  rw [integral_lin4 iFSe iFe iSe ie, ← hE0, ← hES, ← hEF, ← hEFS] at hout
  have e3 : (fun x ↦ (F x * S x * G0 - F x * GS - S x * GF + GFS) * ê x) = fun x ↦
      G0 * (F x * S x * ê x) + (-GS) * (F x * ê x) + (-GF) * (S x * ê x) + GFS * ê x := by
    funext x
    ring
  rw [e3, integral_lin4 iFSg iFg iSg ig, ← hG0, ← hGS, ← hGF, ← hGFS] at hT2
  linarith

/-! ### The bound -/

/-- The polynomial of the bound, in the excess `ω` of the transverse weight and the chord
slope `l` of the kernel. -/
noncomputable def xpoly (ω l : ℝ) : ℝ :=
  (1 / 20 + 29 / 504 * ω + 1 / 84 * ω ^ 2) +
    l * (107 / 2520 + 185 / 4032 * ω + 11 / 1344 * ω ^ 2)

lemma bm_p4 : BM (fun g : SU2Group ↦ sc g ^ 4) :=
  bm_congr (bm_sq.mul bm_sq) (fun g ↦ by
    ring)

lemma bm_p6 : BM (fun g : SU2Group ↦ sc g ^ 6) :=
  bm_congr (bm_p4.mul bm_sq) (fun g ↦ by
    ring)

/-- **The covariance of the arc excess with the coordinate, by exact Haar moments.** -/
theorem X_le_exact (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {kp : ℝ} (hkp : 0 ≤ kp) :
    (∫ g, dens B₀ kp g ∂μH) * (∫ g, fhat (χ g) * sc g * dens B₀ kp g ∂μH) -
        (∫ g, fhat (χ g) * dens B₀ kp g ∂μH) * (∫ g, sc g * dens B₀ kp g ∂μH) ≤
      kp * xpoly (shc (2 * Real.sqrt (qn B₀)) - 1) (lamK kp) / Real.pi := by
  have hcf := continuous_fhat
  have he0 : ∀ g : SU2Group, 0 ≤ Real.exp (pr B₀ g) := fun g ↦ (Real.exp_pos _).le
  have hA : BM (fun g : SU2Group ↦ sc g * Real.sinh (kp * sc g)) := bm_sc.mul (bm_sinh kp)
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = lamK kp := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by
    rw [hl]
    exact lamK_nonneg kp
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = shc (2 * Real.sqrt (qn B₀)) - 1 := ⟨_, rfl⟩
  have hω0 : 0 ≤ ω := by
    rw [hω]
    linarith [one_le_shc (2 * Real.sqrt (qn B₀))]
  rw [← hl, ← hω]
  have hS : BM (fun g : SU2Group ↦ sc g ^ 2 + l * (sc g ^ 2) ^ 2) :=
    bm_congr (bm_sq.add ((bm_sq.mul bm_sq).const_mul l)) (fun g ↦ by
      ring)
  have hw : BM (fun g : SU2Group ↦ 1 + ω * (1 - sc g ^ 2)) :=
    (BM.const 1).add (((BM.const 1).sub bm_sq).const_mul ω)
  have hw0 : ∀ g : SU2Group, 0 ≤ 1 + ω * (1 - sc g ^ 2) := fun g ↦ by
    have h1 : sc g ^ 2 ≤ 1 := by
      have h2 := abs_sc_le g
      have h3 : sc g ^ 2 ≤ 1 ^ 2 := sq_le_sq'  (by linarith [(abs_le.mp h2).1])
        (by linarith [(abs_le.mp h2).2])
      linarith
    have h4 := mul_nonneg hω0 (sub_nonneg.mpr h1)
    linarith
  -- symmetrisation
  have s0 : ∫ g, dens B₀ kp g ∂μH =
      ∫ g, Real.cosh (kp * sc g) * Real.exp (pr B₀ g) ∂μH := by
    have h := integral_dens_even hB hB1 kp (Φ := fun _ ↦ (1 : ℝ)) (BM.const 1) (fun _ ↦ rfl)
    simp only [one_mul] at h
    exact h
  have s1 : ∫ g, fhat (χ g) * sc g * dens B₀ kp g ∂μH =
      ∫ g, fhat (χ g) * (sc g * Real.sinh (kp * sc g)) * Real.exp (pr B₀ g) ∂μH := by
    have h : ∫ g, fhat (χ g) * sc g * dens B₀ kp g ∂μH =
        ∫ g, fhat (χ g) * sc g * Real.sinh (kp * sc g) * Real.exp (pr B₀ g) ∂μH :=
      integral_dens_odd hB hB1 kp (Φ := fun g ↦ fhat (χ g) * sc g) (bm_F.mul bm_sc)
        (fun g ↦ by
          rw [chi_refl', fhat_neg, sc_refl]
          ring)
    rw [h]
    congr 1
    funext g
    ring
  have s2 : ∫ g, fhat (χ g) * dens B₀ kp g ∂μH =
      ∫ g, fhat (χ g) * Real.cosh (kp * sc g) * Real.exp (pr B₀ g) ∂μH :=
    integral_dens_even hB hB1 kp (Φ := fun g ↦ fhat (χ g)) bm_F (fun g ↦ by
      rw [chi_refl', fhat_neg])
  have s3 : ∫ g, sc g * dens B₀ kp g ∂μH =
      ∫ g, sc g * Real.sinh (kp * sc g) * Real.exp (pr B₀ g) ∂μH :=
    integral_dens_odd hB hB1 kp (Φ := sc) bm_sc sc_refl
  -- the monotone function of the coordinate
  have hmonoS : ∀ {p q : ℝ}, |q| ≤ |p| →
      q ^ 2 + l * (q ^ 2) ^ 2 ≤ p ^ 2 + l * (p ^ 2) ^ 2 := by
    intro p q hpq
    have h1 : q ^ 2 ≤ p ^ 2 := sq_le_sq.mpr hpq
    have h2 : (q ^ 2) ^ 2 ≤ (p ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg q) h1 2
    have h3 := mul_le_mul_of_nonneg_left h2 hl0
    linarith
  have hcomon : ∀ {t t' : ℝ}, |t / 2| ≤ 1 → |t' / 2| ≤ 1 →
      0 ≤ (fhat t - fhat t') *
        (((t / 2) ^ 2 + l * ((t / 2) ^ 2) ^ 2) - ((t' / 2) ^ 2 + l * ((t' / 2) ^ 2) ^ 2)) := by
    intro t t' ht ht'
    rcases le_total (|t' / 2|) (|t / 2|) with h | h
    · exact mul_nonneg (sub_nonneg.mpr (fhat_mono h ht)) (sub_nonneg.mpr (hmonoS h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (fhat_mono h ht'))
        (sub_nonpos.mpr (hmonoS h))
  -- the weighted two-point comparison with the kernel bound
  have hpt : ∀ x y : SU2Group, (fhat (χ x) - fhat (χ y)) *
      (sc x * Real.sinh (kp * sc x) * Real.cosh (kp * sc y) -
        sc y * Real.sinh (kp * sc y) * Real.cosh (kp * sc x)) ≤
      kp * ((fhat (χ x) - fhat (χ y)) *
        ((sc x ^ 2 + l * (sc x ^ 2) ^ 2) - (sc y ^ 2 + l * (sc y ^ 2) ^ 2))) := by
    intro x y
    rcases le_total (|sc y|) (|sc x|) with h | h
    · have hF : fhat (χ y) ≤ fhat (χ x) :=
        fhat_mono (show |χ y / 2| ≤ |χ x / 2| from h) (show |χ x / 2| ≤ 1 from abs_sc_le x)
      have hk := kernel_le_chord hkp h (abs_sc_le x)
      rw [← hl] at hk
      calc (fhat (χ x) - fhat (χ y)) *
            (sc x * Real.sinh (kp * sc x) * Real.cosh (kp * sc y) -
              sc y * Real.sinh (kp * sc y) * Real.cosh (kp * sc x))
          ≤ (fhat (χ x) - fhat (χ y)) *
            (kp * ((sc x ^ 2 + l * (sc x ^ 2) ^ 2) - (sc y ^ 2 + l * (sc y ^ 2) ^ 2))) :=
            mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hF)
        _ = kp * ((fhat (χ x) - fhat (χ y)) *
            ((sc x ^ 2 + l * (sc x ^ 2) ^ 2) - (sc y ^ 2 + l * (sc y ^ 2) ^ 2))) := by ring
    · have hF : fhat (χ x) ≤ fhat (χ y) :=
        fhat_mono (show |χ x / 2| ≤ |χ y / 2| from h) (show |χ y / 2| ≤ 1 from abs_sc_le y)
      have hk := kernel_le_chord hkp h (abs_sc_le y)
      rw [← hl] at hk
      have hk' : kp * ((sc x ^ 2 + l * (sc x ^ 2) ^ 2) - (sc y ^ 2 + l * (sc y ^ 2) ^ 2)) ≤
          sc x * Real.sinh (kp * sc x) * Real.cosh (kp * sc y) -
            sc y * Real.sinh (kp * sc y) * Real.cosh (kp * sc x) := by linarith
      calc (fhat (χ x) - fhat (χ y)) *
            (sc x * Real.sinh (kp * sc x) * Real.cosh (kp * sc y) -
              sc y * Real.sinh (kp * sc y) * Real.cosh (kp * sc x))
          ≤ (fhat (χ x) - fhat (χ y)) *
            (kp * ((sc x ^ 2 + l * (sc x ^ 2) ^ 2) - (sc y ^ 2 + l * (sc y ^ 2) ^ 2))) :=
            mul_le_mul_of_nonpos_left hk' (sub_nonpos.mpr hF)
        _ = kp * ((fhat (χ x) - fhat (χ y)) *
            ((sc x ^ 2 + l * (sc x ^ 2) ^ 2) - (sc y ^ 2 + l * (sc y ^ 2) ^ 2))) := by ring
  have h2 := weighted_two_point_le (μ := μH) bm_F hA (bm_cosh kp) hS (bm_exp_pr hB) he0 hpt
  -- the transverse weight against the class function
  have hT1 : ∀ x : SU2Group,
      ∫ y, (fhat (χ x) - fhat (χ y)) *
          ((sc x ^ 2 + l * (sc x ^ 2) ^ 2) - (sc y ^ 2 + l * (sc y ^ 2) ^ 2)) *
            Real.exp (pr B₀ y) ∂μH ≤
        ∫ y, (fhat (χ x) - fhat (χ y)) *
          ((sc x ^ 2 + l * (sc x ^ 2) ^ 2) - (sc y ^ 2 + l * (sc y ^ 2) ^ 2)) *
            (1 + ω * (1 - sc y ^ 2)) ∂μH := fun x ↦ by
    have h := class_weight_le_chord hB hB1
      (H := fun t ↦ (fhat (χ x) - fhat t) *
        ((sc x ^ 2 + l * (sc x ^ 2) ^ 2) - ((t / 2) ^ 2 + l * ((t / 2) ^ 2) ^ 2)))
      (by fun_prop) (fun t ht ↦
        hcomon (show |χ x / 2| ≤ 1 from abs_sc_le x)
          (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    rw [← hω] at h
    exact h
  obtain ⟨G0, hG0⟩ : ∃ G0 : ℝ, G0 = ∫ y, (1 + ω * (1 - sc y ^ 2)) ∂μH := ⟨_, rfl⟩
  obtain ⟨GS, hGS⟩ : ∃ GS : ℝ,
      GS = ∫ y, (sc y ^ 2 + l * (sc y ^ 2) ^ 2) * (1 + ω * (1 - sc y ^ 2)) ∂μH := ⟨_, rfl⟩
  obtain ⟨GF, hGF⟩ : ∃ GF : ℝ,
      GF = ∫ y, fhat (χ y) * (1 + ω * (1 - sc y ^ 2)) ∂μH := ⟨_, rfl⟩
  obtain ⟨GFS, hGFS⟩ : ∃ GFS : ℝ,
      GFS = ∫ y, fhat (χ y) * (sc y ^ 2 + l * (sc y ^ 2) ^ 2) *
        (1 + ω * (1 - sc y ^ 2)) ∂μH := ⟨_, rfl⟩
  have hT2 : ∫ x, (fhat (χ x) * (sc x ^ 2 + l * (sc x ^ 2) ^ 2) * G0 - fhat (χ x) * GS -
        (sc x ^ 2 + l * (sc x ^ 2) ^ 2) * GF + GFS) * Real.exp (pr B₀ x) ∂μH ≤
      ∫ x, (fhat (χ x) * (sc x ^ 2 + l * (sc x ^ 2) ^ 2) * G0 - fhat (χ x) * GS -
        (sc x ^ 2 + l * (sc x ^ 2) ^ 2) * GF + GFS) * (1 + ω * (1 - sc x ^ 2)) ∂μH := by
    have h := class_weight_le_chord hB hB1
      (H := fun t ↦ fhat t * ((t / 2) ^ 2 + l * ((t / 2) ^ 2) ^ 2) * G0 - fhat t * GS -
        ((t / 2) ^ 2 + l * ((t / 2) ^ 2) ^ 2) * GF + GFS)
      (by fun_prop) (fun t ht ↦ by
        have ht' : |t / 2| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have e : fhat t * ((t / 2) ^ 2 + l * ((t / 2) ^ 2) ^ 2) * G0 - fhat t * GS -
            ((t / 2) ^ 2 + l * ((t / 2) ^ 2) ^ 2) * GF + GFS =
            ∫ y, (fhat t - fhat (χ y)) * (((t / 2) ^ 2 + l * ((t / 2) ^ 2) ^ 2) -
              (sc y ^ 2 + l * (sc y ^ 2) ^ 2)) * (1 + ω * (1 - sc y ^ 2)) ∂μH := by
          have e2 : (fun y : SU2Group ↦ (fhat t - fhat (χ y)) *
              (((t / 2) ^ 2 + l * ((t / 2) ^ 2) ^ 2) - (sc y ^ 2 + l * (sc y ^ 2) ^ 2)) *
                (1 + ω * (1 - sc y ^ 2))) = fun y ↦
              (fhat t * ((t / 2) ^ 2 + l * ((t / 2) ^ 2) ^ 2)) * (1 + ω * (1 - sc y ^ 2)) +
                (-(fhat t)) * ((sc y ^ 2 + l * (sc y ^ 2) ^ 2) * (1 + ω * (1 - sc y ^ 2))) +
                (-((t / 2) ^ 2 + l * ((t / 2) ^ 2) ^ 2)) *
                  (fhat (χ y) * (1 + ω * (1 - sc y ^ 2))) +
                1 * (fhat (χ y) * (sc y ^ 2 + l * (sc y ^ 2) ^ 2) *
                  (1 + ω * (1 - sc y ^ 2))) := by
            funext y
            ring
          rw [e2, integral_lin4 hw.integrable (hS.mul hw).integrable (bm_F.mul hw).integrable
            ((bm_F.mul hS).mul hw).integrable, ← hG0, ← hGS, ← hGF, ← hGFS]
          ring
        rw [e]
        exact integral_nonneg fun y ↦
          mul_nonneg (hcomon ht' (show |χ y / 2| ≤ 1 from abs_sc_le y)) (hw0 y))
    rw [← hω] at h
    exact h
  rw [hG0, hGS, hGF, hGFS] at hT2
  have h3 := weight_transfer_two_point_fn (μ := μH) bm_F hS (bm_exp_pr hB) hw he0 hT1 hT2
  rw [← hGFS, ← hG0, ← hGF, ← hGS] at h3
  -- the Haar moments
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, M0 = ∫ g, fhat (χ g) ∂μH := ⟨_, rfl⟩
  have i0 : Integrable (fun g : SU2Group ↦ fhat (χ g)) μH := bm_F.integrable
  have i1 : Integrable (fun g : SU2Group ↦ fhat (χ g) * sc g ^ 2) μH :=
    (bm_F.mul bm_sq).integrable
  have i2 : Integrable (fun g : SU2Group ↦ fhat (χ g) * sc g ^ 4) μH :=
    (bm_F.mul bm_p4).integrable
  have i3 : Integrable (fun g : SU2Group ↦ fhat (χ g) * sc g ^ 6) μH :=
    (bm_F.mul bm_p6).integrable
  have hM1 : ∫ g, fhat (χ g) * sc g ^ 2 ∂μH = 1 / (20 * Real.pi) + 1 / 4 * M0 := by
    have hm := haar_moment
    have e : (fun g : SU2Group ↦ fhat (χ g) * (sc g ^ 2 - 1 / 4)) = fun g ↦
        1 * (fhat (χ g) * sc g ^ 2) + (-(1 / 4)) * fhat (χ g) + 0 * fhat (χ g) +
          0 * fhat (χ g) := by
      funext g
      ring
    rw [e, integral_lin4 i1 i0 i0 i0, ← hM0] at hm
    linarith
  have hM2 : ∫ g, fhat (χ g) * sc g ^ 4 ∂μH = 107 / (2520 * Real.pi) + 1 / 8 * M0 := by
    have hm := haar_moment4
    have e : (fun g : SU2Group ↦ fhat (χ g) * (sc g ^ 4 - 1 / 8)) = fun g ↦
        1 * (fhat (χ g) * sc g ^ 4) + (-(1 / 8)) * fhat (χ g) + 0 * fhat (χ g) +
          0 * fhat (χ g) := by
      funext g
      ring
    rw [e, integral_lin4 i2 i0 i0 i0, ← hM0] at hm
    linarith
  have hM3 : ∫ g, fhat (χ g) * sc g ^ 6 ∂μH = 233 / (6720 * Real.pi) + 5 / 64 * M0 := by
    have hm := haar_moment6
    have e : (fun g : SU2Group ↦ fhat (χ g) * (sc g ^ 6 - 5 / 64)) = fun g ↦
        1 * (fhat (χ g) * sc g ^ 6) + (-(5 / 64)) * fhat (χ g) + 0 * fhat (χ g) +
          0 * fhat (χ g) := by
      funext g
      ring
    rw [e, integral_lin4 i3 i0 i0 i0, ← hM0] at hm
    linarith
  have h1c : ∫ _g : SU2Group, (1 : ℝ) ∂μH = 1 := by simp
  have hG0v : G0 = 1 + ω * (3 / 4) := by
    rw [hG0]
    have e : (fun y : SU2Group ↦ 1 + ω * (1 - sc y ^ 2)) = fun y ↦
        (1 + ω) * (1 : ℝ) + (-ω) * sc y ^ 2 + 0 * sc y ^ 2 + 0 * sc y ^ 2 := by
      funext y
      ring
    rw [e, integral_lin4 (integrable_const 1) bm_sq.integrable bm_sq.integrable
      bm_sq.integrable, h1c, integral_sc_sq]
    ring
  have hGSv : GS = (1 + ω) * (1 / 4) + (l * (1 + ω) - ω) * (1 / 8) - l * ω * (5 / 64) := by
    rw [hGS]
    have e : (fun y : SU2Group ↦ (sc y ^ 2 + l * (sc y ^ 2) ^ 2) *
        (1 + ω * (1 - sc y ^ 2))) = fun y ↦
        (1 + ω) * sc y ^ 2 + (l * (1 + ω) - ω) * sc y ^ 4 + (-(l * ω)) * sc y ^ 6 +
          0 * sc y ^ 2 := by
      funext y
      ring
    rw [e, integral_lin4 bm_sq.integrable bm_p4.integrable bm_p6.integrable bm_sq.integrable,
      integral_sc_sq, integral_sc_pow4, integral_sc_pow6]
    ring
  have hGFv : GF = (1 + ω) * M0 - ω * (1 / (20 * Real.pi) + 1 / 4 * M0) := by
    rw [hGF]
    have e : (fun y : SU2Group ↦ fhat (χ y) * (1 + ω * (1 - sc y ^ 2))) = fun y ↦
        (1 + ω) * fhat (χ y) + (-ω) * (fhat (χ y) * sc y ^ 2) + 0 * fhat (χ y) +
          0 * fhat (χ y) := by
      funext y
      ring
    rw [e, integral_lin4 i0 i1 i0 i0, ← hM0, hM1]
    ring
  have hGFSv : GFS = (1 + ω) * (1 / (20 * Real.pi) + 1 / 4 * M0) +
      (l * (1 + ω) - ω) * (107 / (2520 * Real.pi) + 1 / 8 * M0) -
        l * ω * (233 / (6720 * Real.pi) + 5 / 64 * M0) := by
    rw [hGFS]
    have e : (fun y : SU2Group ↦ fhat (χ y) * (sc y ^ 2 + l * (sc y ^ 2) ^ 2) *
        (1 + ω * (1 - sc y ^ 2))) = fun y ↦
        (1 + ω) * (fhat (χ y) * sc y ^ 2) + (l * (1 + ω) - ω) * (fhat (χ y) * sc y ^ 4) +
          (-(l * ω)) * (fhat (χ y) * sc y ^ 6) + 0 * fhat (χ y) := by
      funext y
      ring
    rw [e, integral_lin4 i1 i2 i3 i0, hM1, hM2, hM3]
    ring
  have hval : GFS * G0 - GF * GS = xpoly ω l / Real.pi := by
    rw [hGFSv, hG0v, hGFv, hGSv]
    unfold xpoly
    have hpi := Real.pi_pos
    field_simp
    ring
  rw [hval] at h3
  have h5 := mul_le_mul_of_nonneg_left h3 hkp
  rw [s0, s1, s2, s3]
  have e9 : kp * xpoly ω l / Real.pi = kp * (xpoly ω l / Real.pi) := by ring
  rw [e9]
  linarith [h2, h5]

end Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D
