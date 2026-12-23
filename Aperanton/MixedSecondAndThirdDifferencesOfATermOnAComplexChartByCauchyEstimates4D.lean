/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D
/-!
# Mixed second and third differences of a term on a complex chart, by Cauchy estimates

Namespace
`Aperanton.MixedSecondAndThirdDifferencesOfATermOnAComplexChartByCauchyEstimates4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

The Taylor coefficients of a function analytic on a disc (`taylorCoeff`,
`norm_taylorCoeff_le`, `hasSum_taylorCoeff`, root 2069); `norm_sub_zero_le_of_analytic` (the
first difference on a disc, root 2063); the words of constant matrices and exponentials on a
complex chart with their gauge (`chartWordTrace`, `chartWordGauge`, `chartWordBound`,
`norm_chartWordTrace_le`, root 2064).

## What it proves

1. `norm_secondDiff_le_of_analytic`: for `g` differentiable on the closed disc of the radius
   `ρ ≥ 2` and at most `B` on its circle, `‖g 1 + g (-1) - 2 g 0‖ ≤ 4 B / ρ ^ 2`.
2. `gauge_nonneg`, `differentiable_line`, `norm_le_on_two_discs`, `norm_mixedSecondDiff_le`,
   `norm_mixedThirdDiff_le`: for a term `W` differentiable on a complex chart and at most `M`
   where a homogeneous subadditive gauge `N` is at most `r₀`, `ρ₁, ρ₂ ≥ 2` and
   `N u + ρ₁ N h + ρ₂ N e ≤ r₀`: the mixed second difference
   `(W (u + h + e) - W (u + e)) - (W (u + h) - W u)` is at most `4 M / (ρ₁ ρ₂)`, and the mixed
   third difference (the first difference in `e` of the second difference in `h`) is at most
   `8 M / (ρ₁ ^ 2 ρ₂)`: Cauchy estimates on two complex lines, one after the other.
3. `le_of_forall_pos_le_shift`, `norm_mixedSecondDiff_le_gauge`,
   `norm_mixedThirdDiff_le_gauge`: the same with bounds `a ≥ N h`, `b ≥ N e`
   (`a, b ≤ r₀ / 12`, `N u ≤ r₀ / 3`) in the place of the radii: `36 M a b / r₀ ^ 2` and
   `216 M a ^ 2 b / r₀ ^ 3`. The bounds `a`, `b` may be zero.
4. `norm_mixedSecondDiff_chartWordTrace_le`, `norm_mixedThirdDiff_chartWordTrace_le`: for the
   trace of a word, with the gauge of the word at most `1 / 6` at `u`, `a ≤ 1 / 24` at `h` and
   `b ≤ 1 / 24` at `e`: `144 M a b` and `1728 M a ^ 2 b`,
   `M = traceNorm d * (‖1‖ * chartWordBound w)`.

## The field it works towards

The hypothesis `hT3` of `layerForceOn_secondDiff` and of
`second_difference_of_chain_growth_points` (root 2162) for the classical part of the chart of
a ring group, a sum of traces of words of the lattice: its mixed third difference is the sum
over the words of statement 4. Through root 2162 it works towards the second differences of
the frames of three coarse fields and the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

1: functions of a complex variable differentiable on a closed disc about zero. 2, 3: every
normed space over the complex numbers as the chart, every gauge that is homogeneous and
subadditive. 4: square complex matrices of every size, every finite list of letters.
-/

set_option autoImplicit false

namespace Aperanton.MixedSecondAndThirdDifferencesOfATermOnAComplexChartByCauchyEstimates4D

open MeasureTheory Metric Filter Topology
open scoped Nat
open Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D
open Aperanton.DilationDefectOfAFunctionAnalyticOnADiscByCauchyEstimates4D
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D

noncomputable section

open scoped Matrix.Norms.Frobenius

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ## Section 1. The second difference of a function analytic on a disc -/

/-- **The second difference of a function analytic on a disc.** For `g` differentiable on the
    closed disc of the radius `ρ ≥ 2` and at most `B` on its circle:
    `‖g 1 + g (-1) - 2 g 0‖ ≤ 4 B / ρ ^ 2`. -/
theorem norm_secondDiff_le_of_analytic {g : ℂ → ℂ} {ρ B : ℝ}
    (hd : DifferentiableOn ℂ g (closedBall 0 ρ)) (hB : ∀ z ∈ sphere (0 : ℂ) ρ, ‖g z‖ ≤ B)
    (hρ : 2 ≤ ρ) : ‖g 1 + g (-1) - 2 * g 0‖ ≤ 4 * B / ρ ^ 2 := by
  have hρ0 : 0 < ρ := by linarith
  have hρmem : (ρ : ℂ) ∈ sphere (0 : ℂ) ρ := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (ρ : ℂ) hρmem)
  have h1ρ : ‖(1 : ℂ)‖ < ρ := by
    rw [norm_one]
    linarith
  have hm1ρ : ‖(-1 : ℂ)‖ < ρ := by
    rw [norm_neg, norm_one]
    linarith
  have hs := (hasSum_taylorCoeff hd h1ρ).add (hasSum_taylorCoeff hd hm1ρ)
  have htail : HasSum (fun k : ℕ ↦ taylorCoeff g (k + 2) * (1 : ℂ) ^ (k + 2) +
      taylorCoeff g (k + 2) * (-1 : ℂ) ^ (k + 2)) (g 1 + g (-1) - 2 * g 0) := by
    have h := (hasSum_nat_add_iff' 2).mpr hs
    have hval : g 1 + g (-1) - ∑ i ∈ Finset.range 2,
        (taylorCoeff g i * (1 : ℂ) ^ i + taylorCoeff g i * (-1 : ℂ) ^ i) =
        g 1 + g (-1) - 2 * g 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_zero, pow_one, pow_one,
        taylorCoeff_zero]
      ring
    rw [← hval]
    exact h
  have hterm : ∀ k : ℕ, ‖taylorCoeff g (k + 2) * (1 : ℂ) ^ (k + 2) +
      taylorCoeff g (k + 2) * (-1 : ℂ) ^ (k + 2)‖ ≤ 2 * B / ρ ^ 2 * (1 / 2 : ℝ) ^ k := by
    intro k
    have hc := norm_taylorCoeff_le hρ0 hd hB (k + 2)
    have hk : (1 / ρ) ^ k ≤ (1 / 2 : ℝ) ^ k := by
      refine pow_le_pow_left₀ (div_nonneg zero_le_one hρ0.le) ?_ k
      rw [div_le_iff₀ hρ0]
      linarith
    have e : B / ρ ^ (k + 2) = B / ρ ^ 2 * (1 / ρ) ^ k := by
      rw [pow_add, div_pow, one_pow]
      ring
    have hn1 : ‖taylorCoeff g (k + 2) * (1 : ℂ) ^ (k + 2)‖ = ‖taylorCoeff g (k + 2)‖ := by
      rw [one_pow, mul_one]
    have hn2 : ‖taylorCoeff g (k + 2) * (-1 : ℂ) ^ (k + 2)‖ = ‖taylorCoeff g (k + 2)‖ := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    have h2B : 0 ≤ 2 * B / ρ ^ 2 := div_nonneg (by linarith) (pow_pos hρ0 2).le
    calc ‖taylorCoeff g (k + 2) * (1 : ℂ) ^ (k + 2) +
          taylorCoeff g (k + 2) * (-1 : ℂ) ^ (k + 2)‖
        ≤ ‖taylorCoeff g (k + 2) * (1 : ℂ) ^ (k + 2)‖ +
          ‖taylorCoeff g (k + 2) * (-1 : ℂ) ^ (k + 2)‖ := norm_add_le _ _
      _ = 2 * ‖taylorCoeff g (k + 2)‖ := by
          rw [hn1, hn2]
          ring
      _ ≤ 2 * (B / ρ ^ (k + 2)) := by linarith
      _ = 2 * B / ρ ^ 2 * (1 / ρ) ^ k := by
          rw [e]
          ring
      _ ≤ 2 * B / ρ ^ 2 * (1 / 2) ^ k := mul_le_mul_of_nonneg_left hk h2B
  have hgeoSum : HasSum (fun k : ℕ ↦ 2 * B / ρ ^ 2 * (1 / 2 : ℝ) ^ k)
      (2 * B / ρ ^ 2 * 2) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (2 * B / ρ ^ 2)
    have e : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [e] at h
    exact h
  have hle := htail.norm_le_of_bounded hgeoSum hterm
  have e : 2 * B / ρ ^ 2 * 2 = 4 * B / ρ ^ 2 := by ring
  rw [e] at hle
  exact hle

/-! ## Section 2. Mixed differences of a term on a complex chart -/

/-- A gauge that is homogeneous and subadditive is not negative. -/
theorem gauge_nonneg {N : E → ℝ} (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') (y : E) : 0 ≤ N y := by
  have h1 := hNadd y ((-1 : ℂ) • y)
  have e : y + (-1 : ℂ) • y = (0 : ℂ) • y := by
    rw [neg_one_smul, add_neg_cancel, zero_smul]
  rw [e, hN, hN, norm_zero, zero_mul, norm_neg, norm_one, one_mul] at h1
  linarith

/-- A term on a complex chart is differentiable along every complex line. -/
theorem differentiable_line {W : E → ℂ} (hW : Differentiable ℂ W) (x v : E) :
    Differentiable ℂ fun s : ℂ ↦ W (x + s • v) :=
  hW.comp ((differentiable_const x).add (differentiable_id.smul_const v))

/-- The bound of a term on the points `u + s h + t e` of two discs. -/
theorem norm_le_on_two_discs {W : E → ℂ} {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ M : ℝ}
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) {ρ₁ ρ₂ : ℝ} (u h e : E)
    (hu : N u + ρ₁ * N h + ρ₂ * N e ≤ r₀) (s t : ℂ) (hs : ‖s‖ ≤ ρ₁) (ht : ‖t‖ ≤ ρ₂) :
    ‖W (u + s • h + t • e)‖ ≤ M := by
  refine hM _ ?_
  have h1 := hNadd (u + s • h) (t • e)
  have h2 := hNadd u (s • h)
  rw [hN] at h1 h2
  have h3 : ‖s‖ * N h ≤ ρ₁ * N h := mul_le_mul_of_nonneg_right hs (gauge_nonneg hN hNadd h)
  have h4 : ‖t‖ * N e ≤ ρ₂ * N e := mul_le_mul_of_nonneg_right ht (gauge_nonneg hN hNadd e)
  linarith

/-- **THE MIXED SECOND DIFFERENCE OF A TERM ON A COMPLEX CHART.** For `W` differentiable on
    `E` and at most `M` where the gauge `N` is at most `r₀`, `ρ₁, ρ₂ ≥ 2` and
    `N u + ρ₁ N h + ρ₂ N e ≤ r₀`:
    `‖(W (u + h + e) - W (u + e)) - (W (u + h) - W u)‖ ≤ 4 M / (ρ₁ ρ₂)`. -/
theorem norm_mixedSecondDiff_le {W : E → ℂ} (hW : Differentiable ℂ W) {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ M : ℝ}
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) {ρ₁ ρ₂ : ℝ} (hρ₁ : 2 ≤ ρ₁) (hρ₂ : 2 ≤ ρ₂)
    (u h e : E) (hu : N u + ρ₁ * N h + ρ₂ * N e ≤ r₀) :
    ‖(W (u + h + e) - W (u + e)) - (W (u + h) - W u)‖ ≤ 4 * M / (ρ₁ * ρ₂) := by
  have hG : ∀ t : ℂ, ‖t‖ ≤ ρ₂ → ‖W (u + h + t • e) - W (u + t • e)‖ ≤ 2 * M / ρ₁ := by
    intro t ht
    have hd : DifferentiableOn ℂ (fun s : ℂ ↦ W (u + t • e + s • h)) (closedBall 0 ρ₁) :=
      (differentiable_line hW (u + t • e) h).differentiableOn
    have hB : ∀ s ∈ sphere (0 : ℂ) ρ₁, ‖(fun s : ℂ ↦ W (u + t • e + s • h)) s‖ ≤ M := by
      intro s hs
      have e1 : u + t • e + s • h = u + s • h + t • e := by abel
      change ‖W (u + t • e + s • h)‖ ≤ M
      rw [e1]
      exact norm_le_on_two_discs hN hNadd hM u h e hu s t
        (le_of_eq (mem_sphere_zero_iff_norm.mp hs)) ht
    have key := norm_sub_zero_le_of_analytic hd hB hρ₁
    simp only [one_smul, zero_smul, add_zero] at key
    have e2 : u + t • e + h = u + h + t • e := by abel
    rw [e2] at key
    exact key
  have hd2 : DifferentiableOn ℂ (fun t : ℂ ↦ W (u + h + t • e) - W (u + t • e))
      (closedBall 0 ρ₂) :=
    ((differentiable_line hW (u + h) e).sub (differentiable_line hW u e)).differentiableOn
  have hB2 : ∀ t ∈ sphere (0 : ℂ) ρ₂,
      ‖(fun t : ℂ ↦ W (u + h + t • e) - W (u + t • e)) t‖ ≤ 2 * M / ρ₁ := fun t ht ↦
    hG t (le_of_eq (mem_sphere_zero_iff_norm.mp ht))
  have key := norm_sub_zero_le_of_analytic hd2 hB2 hρ₂
  simp only [one_smul, zero_smul, add_zero] at key
  have e : 2 * (2 * M / ρ₁) / ρ₂ = 4 * M / (ρ₁ * ρ₂) := by ring
  rw [e] at key
  exact key

/-- **THE MIXED THIRD DIFFERENCE OF A TERM ON A COMPLEX CHART.** Under the same hypotheses the
    first difference in `e` of the second difference in `h` is at most
    `8 M / (ρ₁ ^ 2 ρ₂)`. -/
theorem norm_mixedThirdDiff_le {W : E → ℂ} (hW : Differentiable ℂ W) {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ M : ℝ}
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) {ρ₁ ρ₂ : ℝ} (hρ₁ : 2 ≤ ρ₁) (hρ₂ : 2 ≤ ρ₂)
    (u h e : E) (hu : N u + ρ₁ * N h + ρ₂ * N e ≤ r₀) :
    ‖(W (u + h + e) + W (u - h + e) - 2 * W (u + e)) -
        (W (u + h) + W (u - h) - 2 * W u)‖ ≤ 8 * M / (ρ₁ ^ 2 * ρ₂) := by
  have hG : ∀ t : ℂ, ‖t‖ ≤ ρ₂ →
      ‖W (u + h + t • e) + W (u - h + t • e) - 2 * W (u + t • e)‖ ≤ 4 * M / ρ₁ ^ 2 := by
    intro t ht
    have hd : DifferentiableOn ℂ (fun s : ℂ ↦ W (u + t • e + s • h)) (closedBall 0 ρ₁) :=
      (differentiable_line hW (u + t • e) h).differentiableOn
    have hB : ∀ s ∈ sphere (0 : ℂ) ρ₁, ‖(fun s : ℂ ↦ W (u + t • e + s • h)) s‖ ≤ M := by
      intro s hs
      have e1 : u + t • e + s • h = u + s • h + t • e := by abel
      change ‖W (u + t • e + s • h)‖ ≤ M
      rw [e1]
      exact norm_le_on_two_discs hN hNadd hM u h e hu s t
        (le_of_eq (mem_sphere_zero_iff_norm.mp hs)) ht
    have key := norm_secondDiff_le_of_analytic hd hB hρ₁
    simp only [one_smul, zero_smul, add_zero, neg_smul] at key
    have e2 : u + t • e + h = u + h + t • e := by abel
    have e3 : u + t • e + -h = u - h + t • e := by abel
    rw [e2, e3] at key
    exact key
  have hd2 : DifferentiableOn ℂ
      (fun t : ℂ ↦ W (u + h + t • e) + W (u - h + t • e) - 2 * W (u + t • e))
      (closedBall 0 ρ₂) :=
    (((differentiable_line hW (u + h) e).add (differentiable_line hW (u - h) e)).sub
      ((differentiable_line hW u e).const_mul 2)).differentiableOn
  have hB2 : ∀ t ∈ sphere (0 : ℂ) ρ₂,
      ‖(fun t : ℂ ↦ W (u + h + t • e) + W (u - h + t • e) - 2 * W (u + t • e)) t‖ ≤
        4 * M / ρ₁ ^ 2 := fun t ht ↦
    hG t (le_of_eq (mem_sphere_zero_iff_norm.mp ht))
  have key := norm_sub_zero_le_of_analytic hd2 hB2 hρ₂
  simp only [one_smul, zero_smul, add_zero] at key
  have e : 2 * (4 * M / ρ₁ ^ 2) / ρ₂ = 8 * M / (ρ₁ ^ 2 * ρ₂) := by ring
  rw [e] at key
  exact key

/-! ## Section 3. The same with bounds of the gauges in the place of the radii -/

/-- A bound that holds with every positive `ε ≤ ε₀` added to two numbers holds at the two
    numbers, for a continuous right side. -/
theorem le_of_forall_pos_le_shift {x ε₀ : ℝ} (hε₀ : 0 < ε₀) {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → x ≤ f ε) : x ≤ f 0 := by
  have ht : Filter.Tendsto (fun n : ℕ ↦ ε₀ * (1 / ((n : ℝ) + 1))) Filter.atTop
      (nhds (ε₀ * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε₀
  have hlim := (hf.tendsto (ε₀ * 0)).comp ht
  rw [mul_zero] at hlim
  refine ge_of_tendsto' hlim fun n ↦ ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have h1 : 0 < ε₀ * (1 / ((n : ℝ) + 1)) := mul_pos hε₀ (one_div_pos.mpr hn)
  have h2 : ε₀ * (1 / ((n : ℝ) + 1)) ≤ ε₀ := by
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hn]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    calc ε₀ * (1 / ((n : ℝ) + 1)) ≤ ε₀ * 1 := mul_le_mul_of_nonneg_left h3 hε₀.le
      _ = ε₀ := mul_one _
  exact h _ h1 h2

/-- **THE MIXED SECOND DIFFERENCE WITH BOUNDS OF THE GAUGES.** For `W` differentiable on `E`
    and at most `M` where the gauge is at most `r₀ > 0`: if `N u ≤ r₀ / 3`, `N h ≤ a`,
    `N e ≤ b` and `a, b ≤ r₀ / 12`, then
    `‖(W (u + h + e) - W (u + e)) - (W (u + h) - W u)‖ ≤ 36 M a b / r₀ ^ 2`. -/
theorem norm_mixedSecondDiff_le_gauge {W : E → ℂ} (hW : Differentiable ℂ W) {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ M : ℝ} (hr₀ : 0 < r₀)
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) (u h e : E) {a b : ℝ}
    (hu : N u ≤ r₀ / 3) (ha : N h ≤ a) (ha' : a ≤ r₀ / 12) (hb : N e ≤ b)
    (hb' : b ≤ r₀ / 12) :
    ‖(W (u + h + e) - W (u + e)) - (W (u + h) - W u)‖ ≤ 36 * M * a * b / r₀ ^ 2 := by
  have hNh := gauge_nonneg hN hNadd h
  have hNe := gauge_nonneg hN hNadd e
  have hstep : ∀ ε : ℝ, 0 < ε → ε ≤ r₀ / 12 →
      ‖(W (u + h + e) - W (u + e)) - (W (u + h) - W u)‖ ≤
        36 * M * (a + ε) * (b + ε) / r₀ ^ 2 := by
    intro ε hε hε'
    have ha0 : 0 < a + ε := by linarith
    have hb0 : 0 < b + ε := by linarith
    have hρ₁ : 2 ≤ r₀ / (3 * (a + ε)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hρ₂ : 2 ≤ r₀ / (3 * (b + ε)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have e1 : r₀ / (3 * (a + ε)) * (a + ε) = r₀ / 3 := by
      field_simp
    have e2 : r₀ / (3 * (b + ε)) * (b + ε) = r₀ / 3 := by
      field_simp
    have h1 : r₀ / (3 * (a + ε)) * N h ≤ r₀ / 3 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : r₀ / (3 * (b + ε)) * N e ≤ r₀ / 3 := by
      rw [← e2]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have key := norm_mixedSecondDiff_le hW hN hNadd hM hρ₁ hρ₂ u h e (by linarith)
    have e3 : 4 * M / (r₀ / (3 * (a + ε)) * (r₀ / (3 * (b + ε)))) =
        36 * M * (a + ε) * (b + ε) / r₀ ^ 2 := by
      field_simp
      ring
    rw [e3] at key
    exact key
  have hfin := le_of_forall_pos_le_shift (div_pos hr₀ (by norm_num : (0 : ℝ) < 12))
    (f := fun ε : ℝ ↦ 36 * M * (a + ε) * (b + ε) / r₀ ^ 2) (by fun_prop) hstep
  simp only [add_zero] at hfin
  exact hfin

/-- **THE MIXED THIRD DIFFERENCE WITH BOUNDS OF THE GAUGES.** Under the same hypotheses
    `‖(W (u + h + e) + W (u - h + e) - 2 W (u + e)) - (W (u + h) + W (u - h) - 2 W u)‖ ≤
    216 M a ^ 2 b / r₀ ^ 3`. -/
theorem norm_mixedThirdDiff_le_gauge {W : E → ℂ} (hW : Differentiable ℂ W) {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ M : ℝ} (hr₀ : 0 < r₀)
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) (u h e : E) {a b : ℝ}
    (hu : N u ≤ r₀ / 3) (ha : N h ≤ a) (ha' : a ≤ r₀ / 12) (hb : N e ≤ b)
    (hb' : b ≤ r₀ / 12) :
    ‖(W (u + h + e) + W (u - h + e) - 2 * W (u + e)) -
        (W (u + h) + W (u - h) - 2 * W u)‖ ≤ 216 * M * a ^ 2 * b / r₀ ^ 3 := by
  have hNh := gauge_nonneg hN hNadd h
  have hNe := gauge_nonneg hN hNadd e
  have hstep : ∀ ε : ℝ, 0 < ε → ε ≤ r₀ / 12 →
      ‖(W (u + h + e) + W (u - h + e) - 2 * W (u + e)) -
          (W (u + h) + W (u - h) - 2 * W u)‖ ≤
        216 * M * (a + ε) ^ 2 * (b + ε) / r₀ ^ 3 := by
    intro ε hε hε'
    have ha0 : 0 < a + ε := by linarith
    have hb0 : 0 < b + ε := by linarith
    have hρ₁ : 2 ≤ r₀ / (3 * (a + ε)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hρ₂ : 2 ≤ r₀ / (3 * (b + ε)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have e1 : r₀ / (3 * (a + ε)) * (a + ε) = r₀ / 3 := by
      field_simp
    have e2 : r₀ / (3 * (b + ε)) * (b + ε) = r₀ / 3 := by
      field_simp
    have h1 : r₀ / (3 * (a + ε)) * N h ≤ r₀ / 3 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : r₀ / (3 * (b + ε)) * N e ≤ r₀ / 3 := by
      rw [← e2]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have key := norm_mixedThirdDiff_le hW hN hNadd hM hρ₁ hρ₂ u h e (by linarith)
    have e3 : 8 * M / ((r₀ / (3 * (a + ε))) ^ 2 * (r₀ / (3 * (b + ε)))) =
        216 * M * (a + ε) ^ 2 * (b + ε) / r₀ ^ 3 := by
      field_simp
      ring
    rw [e3] at key
    exact key
  have hfin := le_of_forall_pos_le_shift (div_pos hr₀ (by norm_num : (0 : ℝ) < 12))
    (f := fun ε : ℝ ↦ 216 * M * (a + ε) ^ 2 * (b + ε) / r₀ ^ 3) (by fun_prop) hstep
  simp only [add_zero] at hfin
  exact hfin

/-! ## Section 4. The mixed differences of the trace of a word -/

/-- **THE MIXED SECOND DIFFERENCE OF THE TRACE OF A WORD.** If the gauge of the word is at
    most `1 / 6` at `u`, at most `a ≤ 1 / 24` at `h` and at most `b ≤ 1 / 24` at `e`, then
    the mixed second difference of the trace is at most `144 M a b`,
    `M = traceNorm d * (‖1‖ * chartWordBound w)`. -/
theorem norm_mixedSecondDiff_chartWordTrace_le (w : List (ChartLetter d E)) (u h e : E)
    {a b : ℝ} (hu : chartWordGauge w u ≤ 1 / 6) (ha : chartWordGauge w h ≤ a)
    (ha' : a ≤ 1 / 24) (hb : chartWordGauge w e ≤ b) (hb' : b ≤ 1 / 24) :
    ‖(chartWordTrace w (u + h + e) - chartWordTrace w (u + e)) -
        (chartWordTrace w (u + h) - chartWordTrace w u)‖ ≤
      144 * (traceNorm d * (‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ * chartWordBound w)) * a * b := by
  have key := norm_mixedSecondDiff_le_gauge (differentiable_chartWordTrace w)
    (chartWordGauge_smul w) (chartWordGauge_add_le w) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun y' hy' ↦ norm_chartWordTrace_le w y' (norm_le_of_chartWordGauge_le w y' hy')) u h e
    (a := a) (b := b) (by linarith) ha (by linarith) hb (by linarith)
  have e : 36 * (traceNorm d * (‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ * chartWordBound w)) * a * b /
      (1 / 2 : ℝ) ^ 2 =
      144 * (traceNorm d * (‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ * chartWordBound w)) * a * b := by
    ring
  rw [e] at key
  exact key

/-- **THE MIXED THIRD DIFFERENCE OF THE TRACE OF A WORD.** Under the same hypotheses the first
    difference in `e` of the second difference in `h` of the trace is at most
    `1728 M a ^ 2 b`. -/
theorem norm_mixedThirdDiff_chartWordTrace_le (w : List (ChartLetter d E)) (u h e : E)
    {a b : ℝ} (hu : chartWordGauge w u ≤ 1 / 6) (ha : chartWordGauge w h ≤ a)
    (ha' : a ≤ 1 / 24) (hb : chartWordGauge w e ≤ b) (hb' : b ≤ 1 / 24) :
    ‖(chartWordTrace w (u + h + e) + chartWordTrace w (u - h + e) -
          2 * chartWordTrace w (u + e)) -
        (chartWordTrace w (u + h) + chartWordTrace w (u - h) - 2 * chartWordTrace w u)‖ ≤
      1728 * (traceNorm d * (‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ * chartWordBound w)) *
        a ^ 2 * b := by
  have key := norm_mixedThirdDiff_le_gauge (differentiable_chartWordTrace w)
    (chartWordGauge_smul w) (chartWordGauge_add_le w) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun y' hy' ↦ norm_chartWordTrace_le w y' (norm_le_of_chartWordGauge_le w y' hy')) u h e
    (a := a) (b := b) (by linarith) ha (by linarith) hb (by linarith)
  have e : 216 * (traceNorm d * (‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ * chartWordBound w)) *
      a ^ 2 * b / (1 / 2 : ℝ) ^ 3 =
      1728 * (traceNorm d * (‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ * chartWordBound w)) *
        a ^ 2 * b := by
    ring
  rw [e] at key
  exact key

end

end Aperanton.MixedSecondAndThirdDifferencesOfATermOnAComplexChartByCauchyEstimates4D
