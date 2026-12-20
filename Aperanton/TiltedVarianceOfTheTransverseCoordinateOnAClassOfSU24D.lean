/-
  Aperanton.TiltedVarianceOfTheTransverseCoordinateOnAClassOfSU24D
  The tilted variance of the transverse coordinate on the class of trace zero of SU(2). For
  `h k = χ (u · k t k⁻¹)` with `χ u = 0` and every real tilt `x`, in integrals with no division:
  `∫ e · ∫ h² e - (∫ h e)² ≤ (4/3) (∫ e)²`, `e = exp (x h)`. The scalar inequality behind it is
  `shc y ² (3 - y²) ≤ 3` for every real `y`.
-/
import Aperanton.LawOfTheTransverseCoordinateOnTheClassOfTraceZeroOfSU24D

set_option linter.style.header false

/-!
# The tilted variance of the transverse coordinate on a class of SU(2)

## What it binds
`class_law`, `abs_chi_le` of
`Aperanton.LawOfTheTransverseCoordinateOnTheClassOfTraceZeroOfSU24D`;
root 482's `shc`, `shc_eq`, `shc_zero`, `shc_neg`, `shc_pos`; root 1526's
`hasDerivAt_integral_tilt`; root 1528's `tracelessRef`, `measurable_conj`.

## The statement it supplies
`class_var_le` is the variance bound of the tilting function that `tilt_change_le_var` of
`Aperanton.TiltedMeansUnderAVarianceBoundOfTheTiltingFunction`
asks for; `class_tilt_var_le` of
`Aperanton.ClassAverageOnSU2WithTheClassWeightsComparedByTheirVariance4D`
carries it to the class coordinate `k ↦ pr B₀ (k t k⁻¹)` of a tilt. The coordinate `h` ranges
in `[-2, 2]`, and `4/3` is its variance at no tilt, where the bound is attained.

## What it proves
* `nonneg_of_deriv_nonneg`: a differentiable function that vanishes at `0` and has a
  nonnegative derivative on the positive axis is nonnegative on `x ≥ 0`.
* `sinh_le_mul_cosh`: `sinh x ≤ x cosh x` for `x ≥ 0`.
* `hasDerivAt_six_sub_sq`, `six_sub_sq_mul_cosh_le`, `six_sub_sq_mul_sinh_le`: for `x ≥ 0`,
  `(6 - x²) cosh x ≤ 6 + 2 x sinh x` and `(6 - x²) sinh x ≤ 6 x`.
* `sinh_eq_self_mul_shc`: `sinh z = z · shc z`.
* `shc_mul_le`: `shc y · (6 - y²) ≤ 6` for every real `y`.
* `shc_sq_mul_le`: `shc y ² (3 - y²) ≤ 3` for every real `y`.
* `tco`, `measurable_tco`, `abs_tco_le`, `integral_exp_tco`: the transverse coordinate
  `tco u k = χ (u · k t k⁻¹)`, measurable, of absolute value at most `2`, with
  `∫ exp (s · tco u) = shc (2 s)` for `χ u = 0`.
* `hasDerivAt_tiltInt`: the derivative in `τ` of `∫ ψ exp (τ h)` over SU(2) is `∫ ψ h exp (τ h)`,
  for bounded measurable `ψ`, `h`.
* `class_var_le`: for `χ u = 0` and every real `x`, with `h = tco u`, `e = exp (x h)`:
  `∫ e · ∫ h² e - (∫ h e)² ≤ (4/3) (∫ e)²`.

## How it is proved
With `Z₀`, `Z₁`, `Z₂` the integrals of `e`, `h e`, `h² e` as functions of the tilt: `class_law`
gives `2 τ Z₀ = sinh (2 τ)` for every `τ`; two derivatives of this identity, each compared by
the uniqueness of a derivative, give `Z₀ + τ Z₁ = cosh (2 τ)` and `2 Z₁ + τ Z₂ = 4 τ Z₀`. With
`cosh² = sinh² + 1` they give `x² (Z₀ Z₂ - Z₁²) = Z₀² - 1`, and `Z₀ = shc (2 x)` with the scalar
inequality at `y = 2 x` gives the bound for `x ≠ 0`. At `x = 0` a third derivative gives
`3 Z₂ = 4`, with `Z₀ = 1`, `Z₁ = 0`. The scalar inequality follows from `shc y (6 - y²) ≤ 6`,
which is `(6 - y²) sinh y ≤ 6 y` for `y ≥ 0`: three functions that vanish at `0`, each with a
nonnegative derivative given by the one before.

## From which hypotheses
`χ u = 0` for the statements on the class; none for the scalar inequalities.

## The domain of the theorems
SU(2) with its fundamental character and probability Haar measure; real `x`, `y`.
-/

set_option autoImplicit false

namespace Aperanton.TiltedVarianceOfTheTransverseCoordinateOnAClassOfSU24D

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.LawOfTheTransverseCoordinateOnTheClassOfTraceZeroOfSU24D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-! ### A function that vanishes at zero and has a nonnegative derivative on the positive axis -/

lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hd : ∀ y, HasDerivAt f (f' y) y) (h0 : f 0 = 0)
    (hpos : ∀ y, 0 < y → 0 ≤ f' y) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    rw [interior_Ici] at hy
    rw [(hd y).deriv]
    exact hpos y hy
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rwa [h0] at h

/-! ### The scalar inequality `shc y ² (3 - y²) ≤ 3` -/

lemma sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ ↦ y * Real.cosh y - Real.sinh y)
      (y * Real.sinh y) y := fun y ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y * Real.cosh y)
        (1 * Real.cosh y + y * Real.sinh y) y := (hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)
    have h2 : HasDerivAt (fun y : ℝ ↦ y * Real.cosh y - Real.sinh y)
        (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y := h1.sub (Real.hasDerivAt_sinh y)
    convert h2 using 1
    ring
  have h : 0 ≤ x * Real.cosh x - Real.sinh x := nonneg_of_deriv_nonneg hd (by simp)
    (fun y hy ↦ mul_nonneg hy.le (Real.sinh_nonneg_iff.mpr hy.le)) hx
  linarith only [h]

lemma hasDerivAt_six_sub_sq (y : ℝ) : HasDerivAt (fun y : ℝ ↦ 6 - y ^ 2) (-(2 * y)) y := by
  have h := ((hasDerivAt_id' y).pow 2).const_sub (6 : ℝ)
  simpa using h

lemma six_sub_sq_mul_cosh_le {x : ℝ} (hx : 0 ≤ x) :
    (6 - x ^ 2) * Real.cosh x ≤ 6 + 2 * x * Real.sinh x := by
  have hd : ∀ y : ℝ,
      HasDerivAt (fun y : ℝ ↦ 6 + 2 * y * Real.sinh y - (6 - y ^ 2) * Real.cosh y)
        ((y ^ 2 - 4) * Real.sinh y + 4 * y * Real.cosh y) y := fun y ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 y := by
      simpa using (hasDerivAt_id' y).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y * Real.sinh y)
        (2 * Real.sinh y + 2 * y * Real.cosh y) y := h1.mul (Real.hasDerivAt_sinh y)
    have h4 : HasDerivAt (fun y : ℝ ↦ (6 - y ^ 2) * Real.cosh y)
        (-(2 * y) * Real.cosh y + (6 - y ^ 2) * Real.sinh y) y :=
      (hasDerivAt_six_sub_sq y).mul (Real.hasDerivAt_cosh y)
    have h5 : HasDerivAt (fun y : ℝ ↦ 6 + 2 * y * Real.sinh y - (6 - y ^ 2) * Real.cosh y)
        (2 * Real.sinh y + 2 * y * Real.cosh y -
          (-(2 * y) * Real.cosh y + (6 - y ^ 2) * Real.sinh y)) y := (h2.const_add 6).sub h4
    convert h5 using 1
    ring
  have h : 0 ≤ 6 + 2 * x * Real.sinh x - (6 - x ^ 2) * Real.cosh x :=
    nonneg_of_deriv_nonneg hd (by simp) (fun y hy ↦ by
      have h1 := sinh_le_mul_cosh hy.le
      have h2 : 0 ≤ y ^ 2 * Real.sinh y :=
        mul_nonneg (sq_nonneg y) (Real.sinh_nonneg_iff.mpr hy.le)
      linarith only [h1, h2]) hx
  linarith only [h]

lemma six_sub_sq_mul_sinh_le {x : ℝ} (hx : 0 ≤ x) : (6 - x ^ 2) * Real.sinh x ≤ 6 * x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ ↦ 6 * y - (6 - y ^ 2) * Real.sinh y)
      (6 + 2 * y * Real.sinh y - (6 - y ^ 2) * Real.cosh y) y := fun y ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ 6 * y) 6 y := by
      simpa using (hasDerivAt_id' y).const_mul (6 : ℝ)
    have h4 : HasDerivAt (fun y : ℝ ↦ (6 - y ^ 2) * Real.sinh y)
        (-(2 * y) * Real.sinh y + (6 - y ^ 2) * Real.cosh y) y :=
      (hasDerivAt_six_sub_sq y).mul (Real.hasDerivAt_sinh y)
    have h5 : HasDerivAt (fun y : ℝ ↦ 6 * y - (6 - y ^ 2) * Real.sinh y)
        (6 - (-(2 * y) * Real.sinh y + (6 - y ^ 2) * Real.cosh y)) y := h1.sub h4
    convert h5 using 1
    ring
  have h : 0 ≤ 6 * x - (6 - x ^ 2) * Real.sinh x :=
    nonneg_of_deriv_nonneg hd (by simp) (fun y hy ↦ by
      have h1 := six_sub_sq_mul_cosh_le hy.le
      linarith only [h1]) hx
  linarith only [h]

lemma sinh_eq_self_mul_shc (z : ℝ) : Real.sinh z = z * shc z := by
  rcases eq_or_ne z 0 with h | h
  · rw [h, Real.sinh_zero, zero_mul]
  · rw [shc_eq h]
    field_simp

/-- `shc y · (6 - y²) ≤ 6`: the Padé bound of the hyperbolic sine cardinal. -/
lemma shc_mul_le (y : ℝ) : shc y * (6 - y ^ 2) ≤ 6 := by
  have key : ∀ z : ℝ, 0 ≤ z → shc z * (6 - z ^ 2) ≤ 6 := by
    intro z hz
    rcases hz.eq_or_lt with h0 | hpos
    · rw [← h0, shc_zero]
      norm_num
    · have h := six_sub_sq_mul_sinh_le hz
      rw [sinh_eq_self_mul_shc z] at h
      have h2 : z * (shc z * (6 - z ^ 2)) ≤ z * 6 := by linarith only [h]
      exact le_of_mul_le_mul_left h2 hpos
  rcases le_total 0 y with hy | hy
  · exact key y hy
  · have h := key (-y) (by linarith only [hy])
    rwa [shc_neg, neg_sq] at h

/-- **The scalar inequality.** `shc y ² (3 - y²) ≤ 3` for every real `y`: the variance of a
uniform variable on `[-1, 1]` under an exponential tilt is at most its value `1/3` at no tilt. -/
theorem shc_sq_mul_le (y : ℝ) : shc y ^ 2 * (3 - y ^ 2) ≤ 3 := by
  have ha := shc_pos y
  have h6 := shc_mul_le y
  rcases le_or_gt 3 (y ^ 2) with h3 | h3
  · have h : shc y ^ 2 * (3 - y ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith only [h3])
    linarith only [h]
  · have hd : 0 < 6 - y ^ 2 := by linarith only [h3]
    have h1 : (shc y * (6 - y ^ 2)) ^ 2 ≤ 6 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg ha.le hd.le) h6 2
    have h4 := mul_le_mul_of_nonneg_right h1 (by linarith only [h3] : (0 : ℝ) ≤ 3 - y ^ 2)
    have h5 := sq_nonneg (y ^ 2)
    have h2 : shc y ^ 2 * (3 - y ^ 2) * (6 - y ^ 2) ^ 2 ≤ 3 * (6 - y ^ 2) ^ 2 := by
      linarith only [h4, h5]
    exact le_of_mul_le_mul_right h2 (pow_pos hd 2)

/-! ### The transverse coordinate on the class of trace zero and its tilted variance -/

/-- The transverse coordinate on the class of trace zero: `k ↦ χ (u · k t k⁻¹)`, `t` the
diagonal member of trace zero. -/
noncomputable def tco (u k : SU2Group) : ℝ := χ (u * (k * tracelessRef * k⁻¹))

lemma measurable_tco (u : SU2Group) : Measurable (tco u) :=
  continuous_chi.measurable.comp ((measurable_const_mul u).comp (measurable_conj _))

lemma abs_tco_le (u k : SU2Group) : |tco u k| ≤ 2 := abs_chi_le _

lemma integral_exp_tco {u : SU2Group} (hu : χ u = 0) (s : ℝ) :
    ∫ k, Real.exp (s * tco u k) ∂μH = shc (2 * s) := class_law hu s

/-- The derivative in the tilt of a tilted integral over SU(2). -/
lemma hasDerivAt_tiltInt {h ψ : SU2Group → ℝ} (hh : Measurable h) (hψ : Measurable ψ)
    {Ch Cψ : ℝ} (hhb : ∀ k, |h k| ≤ Ch) (hψb : ∀ k, |ψ k| ≤ Cψ) (x : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ∫ k, ψ k * Real.exp (τ * h k) ∂μH)
      (∫ k, ψ k * h k * Real.exp (x * h k) ∂μH) x := by
  have hd := hasDerivAt_integral_tilt (μ := μH) (f := fun _ : SU2Group ↦ (0 : ℝ)) (h := h)
    (ψ := ψ) measurable_const hh hψ (Cf := 0) (fun _ ↦ by norm_num) hhb hψb x
  simpa only [zero_add] using hd

/-- **The tilted variance of the transverse coordinate on the class of trace zero.** For a
member `u` of trace zero and every tilt `x`, in integrals with no division:
`∫ e · ∫ h² e - (∫ h e)² ≤ (4/3) (∫ e)²`, `h = tco u`, `e = exp (x h)`. -/
theorem class_var_le {u : SU2Group} (hu : χ u = 0) (x : ℝ) :
    (∫ k, Real.exp (x * tco u k) ∂μH) *
          (∫ k, tco u k * tco u k * Real.exp (x * tco u k) ∂μH) -
        (∫ k, tco u k * Real.exp (x * tco u k) ∂μH) ^ 2 ≤
      4 / 3 * (∫ k, Real.exp (x * tco u k) ∂μH) ^ 2 := by
  have hZ : ∀ τ : ℝ, ∫ k, Real.exp (τ * tco u k) ∂μH = shc (2 * τ) := integral_exp_tco hu
  have hm := measurable_tco u
  have hb := abs_tco_le u
  have hd0 : ∀ τ : ℝ, HasDerivAt (fun y : ℝ ↦ ∫ k, Real.exp (y * tco u k) ∂μH)
      (∫ k, tco u k * Real.exp (τ * tco u k) ∂μH) τ := fun τ ↦ by
    have h := hasDerivAt_tiltInt (h := tco u) (ψ := fun _ ↦ (1 : ℝ)) hm measurable_const
      (Cψ := 1) hb (fun _ ↦ by norm_num) τ
    simpa only [one_mul] using h
  have hd1 : ∀ τ : ℝ, HasDerivAt (fun y : ℝ ↦ ∫ k, tco u k * Real.exp (y * tco u k) ∂μH)
      (∫ k, tco u k * tco u k * Real.exp (τ * tco u k) ∂μH) τ := fun τ ↦
    hasDerivAt_tiltInt (h := tco u) (ψ := tco u) hm hm hb hb τ
  have hm2 : Measurable fun k ↦ tco u k * tco u k := hm.mul hm
  have hb2 : ∀ k, |tco u k * tco u k| ≤ 4 := fun k ↦ by
    rw [abs_mul]
    have h1 := hb k
    nlinarith [abs_nonneg (tco u k)]
  have hd2 : ∀ τ : ℝ,
      HasDerivAt (fun y : ℝ ↦ ∫ k, tco u k * tco u k * Real.exp (y * tco u k) ∂μH)
        (∫ k, tco u k * tco u k * tco u k * Real.exp (τ * tco u k) ∂μH) τ := fun τ ↦
    hasDerivAt_tiltInt (h := tco u) (ψ := fun k ↦ tco u k * tco u k) hm hm2 hb hb2 τ
  have ha : ∀ τ : ℝ, HasDerivAt (fun y : ℝ ↦ 2 * y) 2 τ := fun τ ↦ by
    simpa using (hasDerivAt_id' τ).const_mul (2 : ℝ)
  -- the first relation: `Z₀ + τ Z₁ = cosh (2 τ)`
  have hI : ∀ τ : ℝ, (∫ k, Real.exp (τ * tco u k) ∂μH) +
      τ * (∫ k, tco u k * Real.exp (τ * tco u k) ∂μH) = Real.cosh (2 * τ) := fun τ ↦ by
    have e : (fun y : ℝ ↦ 2 * y * ∫ k, Real.exp (y * tco u k) ∂μH) =
        fun y ↦ Real.sinh (2 * y) := by
      funext y
      rw [hZ y, sinh_eq_self_mul_shc (2 * y)]
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y * ∫ k, Real.exp (y * tco u k) ∂μH)
        (2 * (∫ k, Real.exp (τ * tco u k) ∂μH) +
          2 * τ * ∫ k, tco u k * Real.exp (τ * tco u k) ∂μH) τ := (ha τ).mul (hd0 τ)
    rw [e] at h1
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.sinh (2 * y)) (Real.cosh (2 * τ) * 2) τ :=
      (Real.hasDerivAt_sinh (2 * τ)).comp τ (ha τ)
    have h3 := h1.unique h2
    linarith only [h3]
  -- the second relation: `2 Z₁ + τ Z₂ = 4 τ Z₀`
  have hII : ∀ τ : ℝ, 2 * (∫ k, tco u k * Real.exp (τ * tco u k) ∂μH) +
      τ * (∫ k, tco u k * tco u k * Real.exp (τ * tco u k) ∂μH) =
      4 * τ * ∫ k, Real.exp (τ * tco u k) ∂μH := fun τ ↦ by
    have e : (fun y : ℝ ↦ (∫ k, Real.exp (y * tco u k) ∂μH) +
        y * (∫ k, tco u k * Real.exp (y * tco u k) ∂μH)) = fun y ↦ Real.cosh (2 * y) :=
      funext hI
    have h1 : HasDerivAt (fun y : ℝ ↦ (∫ k, Real.exp (y * tco u k) ∂μH) +
          y * (∫ k, tco u k * Real.exp (y * tco u k) ∂μH))
        ((∫ k, tco u k * Real.exp (τ * tco u k) ∂μH) +
          (1 * (∫ k, tco u k * Real.exp (τ * tco u k) ∂μH) +
            τ * ∫ k, tco u k * tco u k * Real.exp (τ * tco u k) ∂μH)) τ :=
      (hd0 τ).add ((hasDerivAt_id' τ).mul (hd1 τ))
    rw [e] at h1
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.cosh (2 * y)) (Real.sinh (2 * τ) * 2) τ :=
      (Real.hasDerivAt_cosh (2 * τ)).comp τ (ha τ)
    have h3 := h1.unique h2
    have h4 := sinh_eq_self_mul_shc (2 * τ)
    rw [← hZ τ] at h4
    linarith only [h3, h4]
  obtain ⟨Z0, hZ0⟩ : ∃ Z0 : ℝ, Z0 = ∫ k, Real.exp (x * tco u k) ∂μH := ⟨_, rfl⟩
  obtain ⟨Z1, hZ1⟩ : ∃ Z1 : ℝ, Z1 = ∫ k, tco u k * Real.exp (x * tco u k) ∂μH := ⟨_, rfl⟩
  obtain ⟨Z2, hZ2⟩ : ∃ Z2 : ℝ,
      Z2 = ∫ k, tco u k * tco u k * Real.exp (x * tco u k) ∂μH := ⟨_, rfl⟩
  have hIx := hI x
  have hIIx := hII x
  have hZx := hZ x
  rw [← hZ0, ← hZ1] at hIx
  rw [← hZ0, ← hZ1, ← hZ2] at hIIx
  rw [← hZ0] at hZx
  rw [← hZ0, ← hZ1, ← hZ2]
  rcases eq_or_ne x 0 with hx | hx
  · -- at no tilt: `Z₀ = 1`, `Z₁ = 0`, `3 Z₂ = 4`
    have e : (fun y : ℝ ↦ 2 * (∫ k, tco u k * Real.exp (y * tco u k) ∂μH) +
        y * (∫ k, tco u k * tco u k * Real.exp (y * tco u k) ∂μH)) =
        fun y ↦ 4 * y * ∫ k, Real.exp (y * tco u k) ∂μH := funext hII
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * (∫ k, tco u k * Real.exp (y * tco u k) ∂μH) +
          y * (∫ k, tco u k * tco u k * Real.exp (y * tco u k) ∂μH))
        (2 * (∫ k, tco u k * tco u k * Real.exp (x * tco u k) ∂μH) +
          (1 * (∫ k, tco u k * tco u k * Real.exp (x * tco u k) ∂μH) +
            x * ∫ k, tco u k * tco u k * tco u k * Real.exp (x * tco u k) ∂μH)) x :=
      ((hd1 x).const_mul 2).add ((hasDerivAt_id' x).mul (hd2 x))
    rw [e] at h1
    have hb4 : HasDerivAt (fun y : ℝ ↦ 4 * y) 4 x := by
      simpa using (hasDerivAt_id' x).const_mul (4 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ ↦ 4 * y * ∫ k, Real.exp (y * tco u k) ∂μH)
        (4 * (∫ k, Real.exp (x * tco u k) ∂μH) +
          4 * x * ∫ k, tco u k * Real.exp (x * tco u k) ∂μH) x := hb4.mul (hd0 x)
    have h3 := h1.unique h2
    rw [← hZ0, ← hZ1, ← hZ2, hx] at h3
    rw [hx, mul_zero, shc_zero] at hZx
    rw [hx] at hIIx
    have hz1 : Z1 = 0 := by linarith only [hIIx]
    have hz2 : 3 * Z2 = 4 := by
      rw [hZx] at h3
      linarith only [h3]
    rw [hZx, hz1]
    linarith only [hz2]
  · -- at a tilt `x ≠ 0`: `x² (Z₀ Z₂ - Z₁²) = Z₀² - 1`
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Real.cosh (2 * x) := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Real.sinh (2 * x) := ⟨_, rfl⟩
    have hCS : C ^ 2 = S ^ 2 + 1 := by
      rw [hC, hS]
      exact Real.cosh_sq (2 * x)
    have hSZ : S = 2 * x * Z0 := by
      rw [hS, hZx]
      exact sinh_eq_self_mul_shc (2 * x)
    rw [← hC] at hIx
    have hxV : x ^ 2 * (Z0 * Z2 - Z1 ^ 2) = Z0 ^ 2 - 1 := by
      linear_combination (x * Z0) * hIIx - (Z0 + x * Z1 + C) * hIx -
        (S + 2 * x * Z0) * hSZ - hCS
    have hsc : Z0 ^ 2 * (3 - (2 * x) ^ 2) ≤ 3 := by
      rw [hZx]
      exact shc_sq_mul_le (2 * x)
    have h5 : x ^ 2 * (3 * (Z0 * Z2 - Z1 ^ 2)) ≤ x ^ 2 * (4 * Z0 ^ 2) := by
      linarith only [hxV, hsc]
    have h6 := le_of_mul_le_mul_left h5 (by positivity : (0 : ℝ) < x ^ 2)
    linarith only [h6]

end Aperanton.TiltedVarianceOfTheTransverseCoordinateOnAClassOfSU24D
