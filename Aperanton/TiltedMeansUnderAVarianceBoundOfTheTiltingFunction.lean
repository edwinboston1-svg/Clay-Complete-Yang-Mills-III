/-
  Aperanton.TiltedMeansUnderAVarianceBoundOfTheTiltingFunction
  The change of a tilted mean under a variance bound of the tilting function. For a
  probability measure, a function `F` within `D` of a constant, and a bounded `β` whose variance
  under every weight `exp (r β)` is at most `s²`: the tilted means `∫ F exp (r β) / ∫ exp (r β)`
  at `r₁` and at `r₂` differ by at most `|r₁ - r₂| D s`.
-/
import Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds

set_option linter.style.header false

/-!
# Tilted means under a variance bound of the tilting function

## What it binds
`BM`, `integral_lin4`, `weight_integral_pos`, `tilt_mean_sub_le` (the segment lemma) of root
1526.

## The statement it supplies
Root 1526 holds `tilt_change_le`: the same change of a tilted mean is at most `|r₁ - r₂| D B`
for `|β| ≤ B`. Here the supremum `B` of `|β|` is replaced by a bound `s` of the standard
deviation of `β` under the tilted weights. `tilt_change_le_var` is the comparison of the
weights of two classes in `meridianA_var` of
`Aperanton.ClassAverageOnSU2WithTheClassWeightsComparedByTheirVariance4D`,
where the variance bound is that of
`Aperanton.TiltedVarianceOfTheTransverseCoordinateOnAClassOfSU24D`.

## What it proves
* `cov_le_of_midrange_var`: for a weight `e ≥ 0` of integral `N > 0`, `|F - c| ≤ D`, `s > 0` and
  `N ∫ β² e - (∫ β e)² ≤ s² N²`: `N ∫ F β e - ∫ F e · ∫ β e ≤ D s N²`.
* `tilt_change_le_var`: for `|F - c| ≤ D`, `s > 0`, and for every real `r`
  `∫ e_r · ∫ β² e_r - (∫ β e_r)² ≤ s² (∫ e_r)²` with `e_r = exp (r β)`: the tilted means of `F`
  at `r₁` and at `r₂` differ by at most `|r₁ - r₂| D s`.

## How it is proved
With `Y = N β - ∫ β e`: `N ∫ F β e - ∫ F e ∫ β e = ∫ (F - c) Y e`, and pointwise
`2 s N (F - c) Y ≤ D (Y² + s² N²)`; the integral of `Y² e` is `N (N ∫ β² e - (∫ β e)²)`. The
second statement is the segment lemma of root 1526 along `r₂ + τ (r₁ - r₂)`.

## From which hypotheses
As named in each statement. The functions are bounded and measurable; a weight is nonnegative.

## The domain of the theorems
Every probability measure on a nonempty measurable space.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.TiltedMeansUnderAVarianceBoundOfTheTiltingFunction

open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A covariance with a positive weight, in integrals with no division, bounded through the
variance of the second function: if `F` is within `D` of a constant and the variance of `β`
under the weight `e` is at most `s²`, in the form `N ∫ β² e − (∫ β e)² ≤ s² N²`, `N = ∫ e`,
then `N ∫ F β e − ∫ F e ∫ β e ≤ D s N²`. -/
theorem cov_le_of_midrange_var [Nonempty Ω] {F β e : Ω → ℝ} (hF : BM F) (hβ : BM β) (he : BM e)
    {D s c : ℝ} (hs : 0 < s) (he0 : ∀ x, 0 ≤ e x) (hNpos : 0 < ∫ x, e x ∂μ)
    (hmid : ∀ x, |F x - c| ≤ D)
    (hvar : (∫ x, e x ∂μ) * (∫ x, β x * β x * e x ∂μ) - (∫ x, β x * e x ∂μ) ^ 2 ≤
      s ^ 2 * (∫ x, e x ∂μ) ^ 2) :
    (∫ x, e x ∂μ) * (∫ x, F x * β x * e x ∂μ) - (∫ x, F x * e x ∂μ) * (∫ x, β x * e x ∂μ) ≤
      D * s * (∫ x, e x ∂μ) ^ 2 := by
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hmid (Classical.arbitrary Ω))
  have ie : Integrable e μ := he.integrable
  have iβe : Integrable (fun x ↦ β x * e x) μ := (hβ.mul he).integrable
  have iFe : Integrable (fun x ↦ F x * e x) μ := (hF.mul he).integrable
  have iFβe : Integrable (fun x ↦ F x * β x * e x) μ := ((hF.mul hβ).mul he).integrable
  have iββe : Integrable (fun x ↦ β x * β x * e x) μ := ((hβ.mul hβ).mul he).integrable
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∫ x, e x ∂μ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ∫ x, β x * e x ∂μ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∫ x, β x * β x * e x ∂μ := ⟨_, rfl⟩
  rw [← hN, ← hb, ← hQ] at hvar
  rw [← hN] at hNpos
  rw [← hN, ← hb]
  have i1 : Integrable (fun x ↦ (F x - c) * ((N * β x - b) * e x)) μ :=
    ((hF.sub (BM.const c)).mul (((hβ.const_mul N).sub (BM.const b)).mul he)).integrable
  have iy2 : Integrable (fun x ↦ (N * β x - b) ^ 2 * e x) μ := by
    have h := ((((hβ.const_mul N).sub (BM.const b)).mul ((hβ.const_mul N).sub (BM.const b))).mul
      he).integrable (μ := μ)
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [pow_two]
  have hrew : N * (∫ x, F x * β x * e x ∂μ) - (∫ x, F x * e x ∂μ) * b =
      ∫ x, (F x - c) * ((N * β x - b) * e x) ∂μ := by
    have h1 : (fun x ↦ (F x - c) * ((N * β x - b) * e x)) = fun x ↦
        N * (F x * β x * e x) + (-b) * (F x * e x) + (-(c * N)) * (β x * e x) +
          (c * b) * e x := by
      funext x
      ring
    rw [h1, integral_lin4 iFβe iFe iβe ie, ← hN, ← hb]
    ring
  have hpt : ∀ x, 2 * s * N * ((F x - c) * ((N * β x - b) * e x)) ≤
      D * ((N * β x - b) ^ 2 * e x) + D * s ^ 2 * N ^ 2 * e x := by
    intro x
    have hsN : 0 ≤ s * N := mul_nonneg hs.le hNpos.le
    have hy : 2 * (s * N) * |N * β x - b| ≤ (N * β x - b) ^ 2 + (s * N) ^ 2 := by
      have h1 := sq_nonneg (|N * β x - b| - s * N)
      have h2 := sq_abs (N * β x - b)
      nlinarith
    have hFy : (F x - c) * (N * β x - b) ≤ D * |N * β x - b| := by
      calc (F x - c) * (N * β x - b) ≤ |(F x - c) * (N * β x - b)| := le_abs_self _
        _ = |F x - c| * |N * β x - b| := abs_mul _ _
        _ ≤ D * |N * β x - b| := mul_le_mul_of_nonneg_right (hmid x) (abs_nonneg _)
    have h3 : 2 * (s * N) * ((F x - c) * (N * β x - b)) ≤
        D * ((N * β x - b) ^ 2 + (s * N) ^ 2) := by
      calc 2 * (s * N) * ((F x - c) * (N * β x - b)) ≤ 2 * (s * N) * (D * |N * β x - b|) :=
            mul_le_mul_of_nonneg_left hFy (mul_nonneg (by norm_num) hsN)
        _ = D * (2 * (s * N) * |N * β x - b|) := by ring
        _ ≤ D * ((N * β x - b) ^ 2 + (s * N) ^ 2) := mul_le_mul_of_nonneg_left hy hD0
    have h4 := mul_le_mul_of_nonneg_right h3 (he0 x)
    have h5 : 2 * s * N * ((F x - c) * ((N * β x - b) * e x)) =
        2 * (s * N) * ((F x - c) * (N * β x - b)) * e x := by ring
    have h6 : D * ((N * β x - b) ^ 2 * e x) + D * s ^ 2 * N ^ 2 * e x =
        D * ((N * β x - b) ^ 2 + (s * N) ^ 2) * e x := by ring
    rw [h5, h6]
    exact h4
  have i2 : Integrable (fun x ↦ D * ((N * β x - b) ^ 2 * e x) + D * s ^ 2 * N ^ 2 * e x) μ :=
    (iy2.const_mul D).add (ie.const_mul _)
  have hint : ∫ x, 2 * s * N * ((F x - c) * ((N * β x - b) * e x)) ∂μ ≤
      ∫ x, D * ((N * β x - b) ^ 2 * e x) + D * s ^ 2 * N ^ 2 * e x ∂μ :=
    integral_mono (i1.const_mul _) i2 hpt
  rw [integral_const_mul, integral_add (iy2.const_mul D) (ie.const_mul _), integral_const_mul,
    integral_const_mul, ← hN] at hint
  have hy2 : ∫ x, (N * β x - b) ^ 2 * e x ∂μ ≤ s ^ 2 * N ^ 3 := by
    have h1 : (fun x ↦ (N * β x - b) ^ 2 * e x) = fun x ↦
        N ^ 2 * (β x * β x * e x) + (-(2 * N * b)) * (β x * e x) + b ^ 2 * e x + 0 * e x := by
      funext x
      ring
    rw [h1, integral_lin4 iββe iβe ie ie, ← hN, ← hb, ← hQ]
    have h2 := mul_le_mul_of_nonneg_left hvar hNpos.le
    linarith only [h2]
  have hfin : 2 * s * N * (∫ x, (F x - c) * ((N * β x - b) * e x) ∂μ) ≤
      2 * s * N * (D * s * N ^ 2) := by
    have h7 := mul_le_mul_of_nonneg_left hy2 hD0
    calc 2 * s * N * (∫ x, (F x - c) * ((N * β x - b) * e x) ∂μ)
        ≤ D * (∫ x, (N * β x - b) ^ 2 * e x ∂μ) + D * s ^ 2 * N ^ 2 * N := hint
      _ ≤ D * (s ^ 2 * N ^ 3) + D * s ^ 2 * N ^ 2 * N := by linarith only [h7]
      _ = 2 * s * N * (D * s * N ^ 2) := by ring
  rw [hrew]
  exact le_of_mul_le_mul_left hfin (mul_pos (mul_pos (by norm_num) hs) hNpos)

/-- **The change of a tilted mean under a variance bound of the tilting function.** If `F` is
within `D` of a constant, and for every tilt `r` the variance of `β` under the weight
`exp (r β)` is at most `s²`, then the tilted means `∫ F exp (r β) / ∫ exp (r β)` at `r₁` and at
`r₂` differ by at most `|r₁ - r₂| D s`. -/
theorem tilt_change_le_var [Nonempty Ω] {F β : Ω → ℝ} (hF : BM F) (hβ : BM β) {D s c : ℝ}
    (hs : 0 < s) (hmid : ∀ x, |F x - c| ≤ D)
    (hvar : ∀ r : ℝ,
      (∫ x, Real.exp (r * β x) ∂μ) * (∫ x, β x * β x * Real.exp (r * β x) ∂μ) -
          (∫ x, β x * Real.exp (r * β x) ∂μ) ^ 2 ≤
        s ^ 2 * (∫ x, Real.exp (r * β x) ∂μ) ^ 2)
    (r₁ r₂ : ℝ) :
    (∫ x, F x * Real.exp (r₁ * β x) ∂μ) / (∫ x, Real.exp (r₁ * β x) ∂μ) -
        (∫ x, F x * Real.exp (r₂ * β x) ∂μ) / (∫ x, Real.exp (r₂ * β x) ∂μ) ≤
      |r₁ - r₂| * D * s := by
  obtain ⟨hFm, CF, hFb⟩ := hF
  have hFbm : BM F := ⟨hFm, CF, hFb⟩
  obtain ⟨hβm, B, hβb⟩ := hβ
  have hβbm : BM β := ⟨hβm, B, hβb⟩
  have hfm : Measurable fun x ↦ r₂ * β x := hβm.const_mul r₂
  have hhm : Measurable fun x ↦ (r₁ - r₂) * β x := hβm.const_mul (r₁ - r₂)
  have hfb : ∀ x, |r₂ * β x| ≤ |r₂| * B := fun x ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hβb x) (abs_nonneg _)
  have hhb : ∀ x, |(r₁ - r₂) * β x| ≤ |r₁ - r₂| * B := fun x ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hβb x) (abs_nonneg _)
  have hcov : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (∫ x, F x * ((r₁ - r₂) * β x) * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ) *
          (∫ x, Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ) -
        (∫ x, F x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ) *
          (∫ x, (r₁ - r₂) * β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ) ≤
      |r₁ - r₂| * D * s * (∫ x, Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ) ^ 2 := by
    intro τ _
    have hebm : BM (fun x ↦ Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x))) :=
      ((hβbm.const_mul r₂).add ((hβbm.const_mul (r₁ - r₂)).const_mul τ)).exp
    have he0 : ∀ x, 0 ≤ Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) := fun x ↦
      (Real.exp_pos _).le
    have hNpos : 0 < ∫ x, Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ :=
      weight_integral_pos (μ := μ) hfm hhm hfb hhb τ
    have hexp : (fun x ↦ Real.exp ((r₂ + τ * (r₁ - r₂)) * β x)) =
        fun x ↦ Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) := by
      funext x
      congr 1
      ring
    have hexp1 : (fun x ↦ β x * Real.exp ((r₂ + τ * (r₁ - r₂)) * β x)) =
        fun x ↦ β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) := by
      funext x
      congr 2
      ring
    have hexp2 : (fun x ↦ β x * β x * Real.exp ((r₂ + τ * (r₁ - r₂)) * β x)) =
        fun x ↦ β x * β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) := by
      funext x
      congr 2
      ring
    have hv := hvar (r₂ + τ * (r₁ - r₂))
    rw [hexp, hexp1, hexp2] at hv
    have hC1 := cov_le_of_midrange_var (μ := μ) hFbm hβbm hebm hs he0 hNpos hmid hv
    have hmid' : ∀ x, |(-F x) - (-c)| ≤ D := fun x ↦ by
      rw [neg_sub_neg, abs_sub_comm]
      exact hmid x
    have hC2 := cov_le_of_midrange_var (μ := μ) hFbm.neg hβbm hebm hs he0 hNpos hmid' hv
    have i1 : ∫ x, -F x * β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ =
        -∫ x, F x * β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ := by
      rw [← integral_neg]
      congr 1
      funext x
      ring
    have i2 : ∫ x, -F x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ =
        -∫ x, F x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ := by
      rw [← integral_neg]
      congr 1
      funext x
      ring
    rw [i1, i2] at hC2
    have j1 : ∫ x, F x * ((r₁ - r₂) * β x) *
          Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ =
        (r₁ - r₂) * ∫ x, F x * β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ := by
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    have j2 : ∫ x, (r₁ - r₂) * β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ =
        (r₁ - r₂) * ∫ x, β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ := by
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    rw [j1, j2]
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∫ x, Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ :=
      ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A : ℝ,
        A = ∫ x, F x * β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ := ⟨_, rfl⟩
    obtain ⟨Fe, hFe⟩ : ∃ Fe : ℝ,
        Fe = ∫ x, F x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ,
        b = ∫ x, β x * Real.exp (r₂ * β x + τ * ((r₁ - r₂) * β x)) ∂μ := ⟨_, rfl⟩
    rw [← hN, ← hA, ← hFe, ← hb] at hC1 hC2
    rw [← hN, ← hA, ← hFe, ← hb]
    have hC : |N * A - Fe * b| ≤ D * s * N ^ 2 :=
      abs_le.mpr ⟨by linarith only [hC2], hC1⟩
    calc (r₁ - r₂) * A * N - Fe * ((r₁ - r₂) * b) = (r₁ - r₂) * (N * A - Fe * b) := by ring
      _ ≤ |(r₁ - r₂) * (N * A - Fe * b)| := le_abs_self _
      _ = |r₁ - r₂| * |N * A - Fe * b| := abs_mul _ _
      _ ≤ |r₁ - r₂| * (D * s * N ^ 2) := mul_le_mul_of_nonneg_left hC (abs_nonneg _)
      _ = |r₁ - r₂| * D * s * N ^ 2 := by ring
  have hT := tilt_mean_sub_le (μ := μ) hfm hhm hFm hfb hhb hFb hcov
  have e1 : ∀ x, r₂ * β x + (r₁ - r₂) * β x = r₁ * β x := fun x ↦ by ring
  simp only [e1] at hT
  exact hT

end Aperanton.TiltedMeansUnderAVarianceBoundOfTheTiltingFunction
