/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D
import Aperanton.LieExpHaarJacobian4D
import Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
/-!
# Words of constant matrices and exponentials on a complex chart, and their dilation defect

Namespace
`Aperanton.WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D`.

## What it binds

The exponential of a matrix (`NormedSpace.exp`, in the Frobenius norm of the matrices), the
trace, and the dilation defect `chartDefect` of a differentiable function on a normed space
over the complex numbers (root 2078).

## What it proves

1. `ChartLetter`, `chartLetterVal`, `chartWordVal`, `chartWordTrace`: a letter is
   `A * exp (X y) * B`, with
   constant matrices `A`, `B` and a continuous linear function `X` of the point `y` of the
   chart; a word is the product of the letters of a list, and `chartWordTrace` is its trace.
2. `differentiable_chartLetterVal`, `differentiable_chartWordVal`,
   `differentiable_chartWordTrace`: every
   word, and its trace, is differentiable on the whole complex chart.
3. `norm_exp_le_of_norm_le_half`, `chartLetterBound`, `chartWordBound`, `norm_chartLetterVal_le`,
   `norm_chartWordVal_le`, `traceNorm`, `norm_trace_le_traceNorm`, `norm_chartWordTrace_le`:
   the norm of a trace is at most `traceNorm d` (twice the norm of the unit matrix) times the
   Frobenius norm (from `abs_re_trace_mul_le_frobNorm`, root 1016); where the matrices `X y` of the
   letters
   are at most `1 / 2` in the Frobenius norm, the trace of the word is at most
   `traceNorm d * (‖1‖ * chartWordBound w)`, a number that reads the constant matrices alone.
4. `chartWordGauge`, `chartWordGauge_smul`, `chartWordGauge_add_le`,
   `norm_le_of_chartWordGauge_le`: the gauge of a
   word, the sum over its letters of the norms of `X y`, is absolutely homogeneous and
   subadditive and bounds each of them.
5. `norm_chartDefect_chartWordTrace_le`, `norm_chartDefect_chartWordTrace_sub_le`: THE DILATION
   DEFECT OF
   THE TRACE OF A WORD. For `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R` and `R (gauge y) ≤ 1 / 2` the dilation
   defect of `chartWordTrace w` at `y`, with its linear part taken out, is at most
   `(μ - 1) (2 M μ₀ ^ 2 / R ^ 3)`, `M` the number of statement 3; and for `ρ ≥ 2` and
   `R (gauge x + ρ gauge v) ≤ 1 / 2` its change from `x` to `x + v` is at most
   `2 ((μ - 1) (2 M μ₀ ^ 2 / R ^ 3)) / ρ`.

## Its place

A plaquette term of the chart field is the real part of the trace of a word of four letters:
two of the form `W * exp (X y)` and two of the form `exp (- X y) * Wᴴ`, `W` a matrix of the
background and `X y` the chart vector of the link, a linear function of the chart
coordinates. A path of the kernel is a word of ten letters. On the complexified chart these
words are differentiable, and they are bounded where the chart vectors of their own links are
small, by a number that holds the dimension of the matrices and the number of the letters
and no size of a box. Statement 5 is then the supremum and the Lipschitz constant of the
dilation defect of such a term: of the third order and of the second order in the chart
vectors of the links of the term, and of the first order in `μ - 1`. It works towards the
hypotheses `hchart` and `hsup` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (the law in
the dial for three families) and, through them, the premises `hlin` and `hε` of
`multiRung_dialShare_product_invSq_bounds` (root 1010) and the rung terms of
`RungMomentSignProductsUVWindowHyp` (root 1180).

## Domain of the theorems

Square complex matrices of every size; every normed space over the complex numbers as the
chart; every finite list of letters.
-/

set_option autoImplicit false

namespace Aperanton.WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D

open MeasureTheory Metric Filter Topology
open scoped Nat
open Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D
open Aperanton.DilationDefectOfAFunctionAnalyticOnADiscByCauchyEstimates4D
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D

noncomputable section

open scoped Matrix.Norms.Frobenius

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ## Section 1. Letters and words -/

/-- A letter of a word on a complex chart: the matrix `A * exp (X y) * B` at the point `y`. -/
structure ChartLetter (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  /-- The constant matrix on the left. -/
  A : Matrix (Fin d) (Fin d) ℂ
  /-- The linear function of the point of the chart in the exponent. -/
  X : E →L[ℂ] Matrix (Fin d) (Fin d) ℂ
  /-- The constant matrix on the right. -/
  B : Matrix (Fin d) (Fin d) ℂ

/-- The matrix of a letter at a point of the chart. -/
def chartLetterVal (l : ChartLetter d E) (y : E) : Matrix (Fin d) (Fin d) ℂ :=
  l.A * NormedSpace.exp (l.X y) * l.B

/-- The matrix of a word at a point of the chart: the product of its letters. -/
def chartWordVal (w : List (ChartLetter d E)) (y : E) : Matrix (Fin d) (Fin d) ℂ :=
  (w.map fun l ↦ chartLetterVal l y).prod

/-- The trace of a word at a point of the chart. -/
def chartWordTrace (w : List (ChartLetter d E)) (y : E) : ℂ := Matrix.trace (chartWordVal w y)

theorem chartWordVal_nil (y : E) : chartWordVal ([] : List (ChartLetter d E)) y = 1 := rfl

theorem chartWordVal_cons (l : ChartLetter d E) (w : List (ChartLetter d E)) (y : E) :
    chartWordVal (l :: w) y = chartLetterVal l y * chartWordVal w y := by
  unfold chartWordVal
  rw [List.map_cons, List.prod_cons]

/-! ## Section 2. Words are differentiable on the complex chart -/

/-- A letter is differentiable on the complex chart. -/
theorem differentiable_chartLetterVal (l : ChartLetter d E) :
    Differentiable ℂ (chartLetterVal l) := by
  have he : Differentiable ℂ fun y : E ↦ NormedSpace.exp (l.X y) := fun y ↦
    ((NormedSpace.exp_analytic (𝕂 := ℂ) (l.X y)).differentiableAt).comp y
      (l.X.differentiable y)
  change Differentiable ℂ fun y : E ↦ l.A * NormedSpace.exp (l.X y) * l.B
  exact ((differentiable_const l.A).mul he).mul (differentiable_const l.B)

/-- A word is differentiable on the complex chart. -/
theorem differentiable_chartWordVal (w : List (ChartLetter d E)) :
    Differentiable ℂ (chartWordVal w) := by
  induction w with
  | nil =>
    change Differentiable ℂ fun _ : E ↦ (1 : Matrix (Fin d) (Fin d) ℂ)
    exact differentiable_const _
  | cons l w ih =>
    have e : chartWordVal (l :: w) = fun y ↦ chartLetterVal l y * chartWordVal w y := by
      funext y
      exact chartWordVal_cons l w y
    rw [e]
    exact (differentiable_chartLetterVal l).mul ih

/-- The trace, as a continuous linear function of the matrix. -/
def traceCLM (d : ℕ) : Matrix (Fin d) (Fin d) ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin d) ℂ ℂ)

theorem traceCLM_apply (M : Matrix (Fin d) (Fin d) ℂ) : traceCLM d M = Matrix.trace M := rfl

/-- The trace of a word is differentiable on the complex chart. -/
theorem differentiable_chartWordTrace (w : List (ChartLetter d E)) :
    Differentiable ℂ (chartWordTrace w) := by
  change Differentiable ℂ fun y : E ↦ traceCLM d (chartWordVal w y)
  exact (traceCLM d).differentiable.comp (differentiable_chartWordVal w)

/-! ## Section 3. The bound of a word where its exponents are small -/

/-- The exponential of a matrix of norm at most `1 / 2` is at most `‖1‖ + 1`. -/
theorem norm_exp_le_of_norm_le_half {A : Matrix (Fin d) (Fin d) ℂ} (hA : ‖A‖ ≤ 1 / 2) :
    ‖NormedSpace.exp A‖ ≤ ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ + 1 := by
  have hA' : frobNorm A ≤ 1 / 2 := by
    rw [frobNorm_eq_frob]
    exact hA
  have h1 := frobNorm_exp_sub_one_le hA'
  rw [frobNorm_eq_frob, frobNorm_eq_frob] at h1
  have e : NormedSpace.exp A = 1 + (NormedSpace.exp A - 1) := by abel
  calc ‖NormedSpace.exp A‖ = ‖1 + (NormedSpace.exp A - 1)‖ := by rw [← e]
    _ ≤ ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ + ‖NormedSpace.exp A - 1‖ := norm_add_le _ _
    _ ≤ ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ + 1 := by linarith

/-- The bound of a letter. -/
def chartLetterBound (l : ChartLetter d E) : ℝ :=
  ‖l.A‖ * (‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ + 1) * ‖l.B‖

theorem chartLetterBound_nonneg (l : ChartLetter d E) : 0 ≤ chartLetterBound l :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) zero_le_one))
    (norm_nonneg _)

/-- The bound of a word: the product of the bounds of its letters. -/
def chartWordBound (w : List (ChartLetter d E)) : ℝ := (w.map chartLetterBound).prod

theorem chartWordBound_nil : chartWordBound ([] : List (ChartLetter d E)) = 1 := rfl

theorem chartWordBound_cons (l : ChartLetter d E) (w : List (ChartLetter d E)) :
    chartWordBound (l :: w) = chartLetterBound l * chartWordBound w := by
  unfold chartWordBound
  rw [List.map_cons, List.prod_cons]

theorem chartWordBound_nonneg (w : List (ChartLetter d E)) : 0 ≤ chartWordBound w := by
  induction w with
  | nil =>
    rw [chartWordBound_nil]
    exact zero_le_one
  | cons l w ih =>
    rw [chartWordBound_cons]
    exact mul_nonneg (chartLetterBound_nonneg l) ih

/-- A letter is at most its bound where its exponent is at most `1 / 2`. -/
theorem norm_chartLetterVal_le (l : ChartLetter d E) (y : E) (hy : ‖l.X y‖ ≤ 1 / 2) :
    ‖chartLetterVal l y‖ ≤ chartLetterBound l := by
  unfold chartLetterVal chartLetterBound
  have h1 := norm_exp_le_of_norm_le_half hy
  calc ‖l.A * NormedSpace.exp (l.X y) * l.B‖
      ≤ ‖l.A * NormedSpace.exp (l.X y)‖ * ‖l.B‖ := norm_mul_le _ _
    _ ≤ ‖l.A‖ * ‖NormedSpace.exp (l.X y)‖ * ‖l.B‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ‖l.A‖ * (‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ + 1) * ‖l.B‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
          (norm_nonneg _)

/-- A word is at most `‖1‖` times its bound where the exponents of its letters are at most
    `1 / 2`. -/
theorem norm_chartWordVal_le (w : List (ChartLetter d E)) (y : E)
    (hy : ∀ l ∈ w, ‖l.X y‖ ≤ 1 / 2) :
    ‖chartWordVal w y‖ ≤ ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ * chartWordBound w := by
  induction w with
  | nil =>
    rw [chartWordVal_nil, chartWordBound_nil]
    exact (mul_one _).ge
  | cons l w ih =>
    have hl := norm_chartLetterVal_le l y (hy l (by simp))
    have hw := ih fun l' hl' ↦ hy l' (List.mem_cons_of_mem _ hl')
    rw [chartWordVal_cons, chartWordBound_cons]
    calc ‖chartLetterVal l y * chartWordVal w y‖
        ≤ ‖chartLetterVal l y‖ * ‖chartWordVal w y‖ := norm_mul_le _ _
      _ ≤ chartLetterBound l * (‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ * chartWordBound w) :=
          mul_le_mul hl hw (norm_nonneg _) (chartLetterBound_nonneg l)
      _ = ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ * (chartLetterBound l * chartWordBound w) := by ring

/-- The constant of the trace against the Frobenius norm: twice the norm of the unit matrix. -/
def traceNorm (d : ℕ) : ℝ := 2 * ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖

theorem traceNorm_nonneg (d : ℕ) : 0 ≤ traceNorm d := mul_nonneg zero_le_two (norm_nonneg _)

/-- The norm of the trace of a matrix is at most `traceNorm d` times its Frobenius norm. -/
theorem norm_trace_le_traceNorm (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖Matrix.trace M‖ ≤ traceNorm d * ‖M‖ := by
  have h1 := abs_re_trace_mul_le_frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) M
  have h2 := abs_re_trace_mul_le_frobNorm ((-Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)) M
  have e1 : (1 : Matrix (Fin d) (Fin d) ℂ) * M = M := Matrix.one_mul M
  have e2 : ((-Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)) * M = (-Complex.I) • M := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  have e3 : Matrix.trace ((-Complex.I) • M) = (-Complex.I) • Matrix.trace M :=
    Matrix.trace_smul _ _
  have e4 : ((-Complex.I) • Matrix.trace M).re = (Matrix.trace M).im := by
    rw [smul_eq_mul, Complex.mul_re]
    simp
  have e5 : frobNorm ((-Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ := by
    rw [frobNorm_eq_frob, norm_smul, norm_neg, Complex.norm_I, one_mul]
  rw [e1, frobNorm_eq_frob, frobNorm_eq_frob] at h1
  rw [e2, e3, e4, e5, frobNorm_eq_frob] at h2
  have h3 := Complex.norm_le_abs_re_add_abs_im (Matrix.trace M)
  unfold traceNorm
  linarith

/-- The trace of a word is at most `traceNorm d * (‖1‖ * chartWordBound w)` where the exponents of
    its letters are at most `1 / 2`. -/
theorem norm_chartWordTrace_le (w : List (ChartLetter d E)) (y : E)
    (hy : ∀ l ∈ w, ‖l.X y‖ ≤ 1 / 2) :
    ‖chartWordTrace w y‖ ≤ traceNorm d * (‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ * chartWordBound w) := by
  have h1 : ‖chartWordTrace w y‖ ≤ traceNorm d * ‖chartWordVal w y‖ :=
    norm_trace_le_traceNorm (chartWordVal w y)
  have h2 := norm_chartWordVal_le w y hy
  have h3 : traceNorm d * ‖chartWordVal w y‖ ≤
      traceNorm d * (‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ * chartWordBound w) :=
    mul_le_mul_of_nonneg_left h2 (traceNorm_nonneg d)
  exact h1.trans h3

/-! ## Section 4. The gauge of a word -/

/-- The gauge of a word at a point of the chart: the sum over its letters of the norms of
    their exponents. -/
def chartWordGauge (w : List (ChartLetter d E)) (y : E) : ℝ := (w.map fun l ↦ ‖l.X y‖).sum

theorem chartWordGauge_nil (y : E) : chartWordGauge ([] : List (ChartLetter d E)) y = 0 := rfl

theorem chartWordGauge_cons (l : ChartLetter d E) (w : List (ChartLetter d E)) (y : E) :
    chartWordGauge (l :: w) y = ‖l.X y‖ + chartWordGauge w y := by
  unfold chartWordGauge
  rw [List.map_cons, List.sum_cons]

theorem chartWordGauge_nonneg (w : List (ChartLetter d E)) (y : E) : 0 ≤ chartWordGauge w y := by
  induction w with
  | nil =>
    rw [chartWordGauge_nil]
  | cons l w ih =>
    rw [chartWordGauge_cons]
    exact add_nonneg (norm_nonneg _) ih

/-- The gauge is absolutely homogeneous. -/
theorem chartWordGauge_smul (w : List (ChartLetter d E)) (z : ℂ) (y : E) :
    chartWordGauge w (z • y) = ‖z‖ * chartWordGauge w y := by
  induction w with
  | nil =>
    rw [chartWordGauge_nil, chartWordGauge_nil, mul_zero]
  | cons l w ih =>
    rw [chartWordGauge_cons, chartWordGauge_cons, ih, map_smul, norm_smul]
    ring

/-- The gauge is subadditive. -/
theorem chartWordGauge_add_le (w : List (ChartLetter d E)) (y y' : E) :
    chartWordGauge w (y + y') ≤ chartWordGauge w y + chartWordGauge w y' := by
  induction w with
  | nil =>
    rw [chartWordGauge_nil, chartWordGauge_nil, chartWordGauge_nil, add_zero]
  | cons l w ih =>
    rw [chartWordGauge_cons, chartWordGauge_cons, chartWordGauge_cons, map_add]
    have h := norm_add_le (l.X y) (l.X y')
    linarith

/-- The exponent of every letter is at most the gauge. -/
theorem norm_le_of_chartWordGauge_le (w : List (ChartLetter d E)) (y : E) {r : ℝ}
    (hy : chartWordGauge w y ≤ r) : ∀ l ∈ w, ‖l.X y‖ ≤ r := by
  induction w with
  | nil =>
    intro l hl
    exact absurd hl (by simp)
  | cons l₀ w ih =>
    intro l hl
    rw [chartWordGauge_cons] at hy
    rcases List.mem_cons.mp hl with h | h
    · rw [h]
      linarith [chartWordGauge_nonneg w y]
    · exact ih (by linarith [norm_nonneg (l₀.X y)]) l h

/-! ## Section 5. The dilation defect of the trace of a word -/

/-- **THE DILATION DEFECT OF THE TRACE OF A WORD.** For `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R` and
    `R (chartWordGauge w y) ≤ 1 / 2`: the dilation defect of the trace of the word at `y`, with its
    linear part taken out, is at most `(μ - 1) (2 M μ₀ ^ 2 / R ^ 3)`,
    `M = traceNorm d * (‖1‖ * chartWordBound w)`. -/
theorem norm_chartDefect_chartWordTrace_le (w : List (ChartLetter d E)) {μ μ₀ R : ℝ}
    (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (y : E)
    (hy : R * chartWordGauge w y ≤ 1 / 2) :
    ‖chartDefect (chartWordTrace w) μ y‖ ≤
      (μ - 1) * (2 * (traceNorm d * (‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ * chartWordBound w)) *
        μ₀ ^ 2 / R ^ 3) :=
  norm_chartDefect_le (differentiable_chartWordTrace w) (chartWordGauge_smul w)
    (fun y' hy' ↦ norm_chartWordTrace_le w y' (norm_le_of_chartWordGauge_le w y' hy')) hμ hμ₀
    hR y hy

/-- **THE CHANGE OF THE DILATION DEFECT OF THE TRACE OF A WORD ALONG A LINE.** For
    `1 ≤ μ ≤ μ₀`, `4 μ₀ ≤ R`, `ρ ≥ 2` and
    `R (chartWordGauge w x + ρ chartWordGauge w v) ≤ 1 / 2`. -/
theorem norm_chartDefect_chartWordTrace_sub_le (w : List (ChartLetter d E)) {μ μ₀ R ρ : ℝ}
    (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hρ : 2 ≤ ρ) (x v : E)
    (hxv : R * (chartWordGauge w x + ρ * chartWordGauge w v) ≤ 1 / 2) :
    ‖chartDefect (chartWordTrace w) μ (x + v) - chartDefect (chartWordTrace w) μ x‖ ≤
      2 * ((μ - 1) * (2 * (traceNorm d * (‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ * chartWordBound w)) *
        μ₀ ^ 2 / R ^ 3)) / ρ :=
  norm_chartDefect_sub_le (differentiable_chartWordTrace w) (chartWordGauge_smul w)
    (chartWordGauge_add_le w)
    (fun y' hy' ↦ norm_chartWordTrace_le w y' (norm_le_of_chartWordGauge_le w y' hy')) hμ hμ₀
    hR hρ x v hxv

end

end Aperanton.WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D
