/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RelaxedBarOfAColdCouplingByOneSideEnlargementsOfTheSliceAndLongerTimes4D

/-!
# The centred totals of a slice are a sum of squares over an expansion of the layer

Namespace
`Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D`.

The first rung of SU(2) stands on one inequality of the slice `4³`
(`su2_first_rung_from_tenth_of_centred_fiftieth`, root 1994):
`kernelSq w q² - 2 halfImageSq w q + t² < (1 / 50) (vacLevel w q²)²`, with `q` the total of the
slice and `t` the total of two slices joined by one layer. This module writes the left side as
the square of a seminorm of the layer, so that an expansion of the layer into kernels of rank
one turns it into a sum of squares of covariances under the law of the slice.

On a compact space `X` with a finite measure `μ`, a continuous weight `ρ ≥ 0` and continuous
kernels `ℓ(x, y)`:

* `wint μ ρ f = ∫ ρ f`, `dblInt μ ρ f = ∫∫ ρ(x) ρ(y) f(x, y)`, `rowMean μ ρ ℓ x = ∫ ℓ(x, y) ρ(y)`;
* `cenForm μ ρ ℓ₁ ℓ₂ = q² ∫∫ ρ ρ ℓ₁ ℓ₂ - 2 q ∫ ρ a₁ a₂ + b₁ b₂`, with `q = ∫ ρ`, `a_i` the row
  means and `b_i = ∫ ρ a_i`. For a symmetric kernel `cenForm μ ρ ℓ ℓ` is `q²` times the double
  integral of the square of `ℓ(x, y) - a(x) / q - a(y) / q + b / q²`.

The statements:

* `wint_sq_le`: THE CAUCHY–SCHWARZ INEQUALITY UNDER A WEIGHT. `(∫ ρ f)² ≤ (∫ ρ) (∫ ρ f²)`.
* `cenForm_comm`, `cenForm_add_left`, `cenForm_const_mul_left`, `cenForm_const_mul_self`,
  `cenForm_add_const_mul_self`, `cenForm_sum_left`, `cenForm_sum_sum`: the centred form is
  symmetric and linear in each kernel.
* `cenForm_self_nonneg`: THE CENTRED FORM OF A SYMMETRIC KERNEL WITH ITSELF IS NOT NEGATIVE.
* `cenForm_self_le`: it is at most `q² ∫∫ ρ ρ ℓ²`.
* `cenForm_add_self_le`: THE TRIANGLE INEQUALITY. For symmetric kernels the centred form of
  `ℓ₁ + ℓ₂` is at most `(sqrt (cenForm ℓ₁ ℓ₁) + sqrt (cenForm ℓ₂ ℓ₂))²`.
* `cenForm_rankOne`, `cenForm_rankOne_sum`: KERNELS OF RANK ONE. The centred form of
  `F₁(x) F₁(y)` and `F₂(x) F₂(y)` is `(q ∫ ρ F₁ F₂ - ∫ ρ F₁ ∫ ρ F₂)²`, and the centred form of
  `∑ a_i F_i(x) F_i(y)` with itself is `∑ a_i a_j (q G_ij - g_i g_j)²`.
* `centred_eq_cenForm`: THE CENTRED TOTALS OF A SLICE. For every compact group, every slice
  and every weight `w ≥ 0` of the planes, `kernelSq w q² - 2 halfImageSq w q + t²` is the
  centred form of the layer `layerOf w` with itself under the weight of the slice `spatW w`.
* `centred_eq_of_expansion`, `centred_le_of_expansion`: THE WELD. If
  `layerOf w V W = C (∑ a_i F_i(V) F_i(W) + Δ(V, W))` with `F_i` continuous and `Δ` continuous
  and symmetric, then `kernelSq w q² - 2 halfImageSq w q + t²` is at most
  `C² (sqrt (∑ a_i a_j (q G_ij - g_i g_j)²) + q sqrt (∫∫ spatW spatW Δ²))²`,
  with `G_ij = ∫ F_i F_j spatW` and `g_i = ∫ F_i spatW`; with no `Δ` it is equal to
  `C² ∑ a_i a_j (q G_ij - g_i g_j)²`.

The proof that the centred form is not negative: for each `y` the Cauchy–Schwarz inequality in
`x` for `q ℓ(x, y) - a(x)`, whose mean is `q a(y) - b` by the symmetry of `ℓ`; its integral in
`y` reads `q² B - q b² ≤ q (q² A - q B)`, with `A = ∫∫ ρ ρ ℓ²` and `B = ∫ ρ a²`, after one
exchange of the order of integration.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwo4D
open Aperanton.BondMoveDecimation4D (Plane4 tempW spatW continuous_spatW)

noncomputable section

/-! ## Section 1. Real lemmas -/

private lemma sq_le_mul_of_forall_nonneg {a b c : ℝ}
    (h : ∀ s : ℝ, 0 ≤ a + 2 * s * b + s ^ 2 * c) : b ^ 2 ≤ a * c := by
  have hd : discrim c (2 * b) a ≤ 0 :=
    discrim_le_zero fun s ↦ by
      have h1 := h s
      have e : c * (s * s) + 2 * b * s + a = a + 2 * s * b + s ^ 2 * c := by ring
      rw [e]
      exact h1
  unfold discrim at hd
  nlinarith [hd]

private lemma add_two_mul_add_le {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : b ^ 2 ≤ a * c) : a + 2 * b + c ≤ (Real.sqrt a + Real.sqrt c) ^ 2 := by
  have h1 : b ≤ Real.sqrt a * Real.sqrt c := by
    rw [← Real.sqrt_mul ha]
    exact (le_abs_self b).trans (Real.abs_le_sqrt hb)
  have e : (Real.sqrt a + Real.sqrt c) ^ 2 = a + 2 * (Real.sqrt a * Real.sqrt c) + c := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hc]
    ring
  rw [e]
  linarith

private lemma cInt {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] {f : Y → ℝ} (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ## Section 2. The centred form of two kernels under a weight -/

section Abstract

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The integral of a function under the weight `ρ`. -/
def wint (ρ f : X → ℝ) : ℝ := ∫ x, ρ x * f x ∂μ

/-- The double integral of a kernel under the weight `ρ` in both arguments. -/
def dblInt (ρ : X → ℝ) (f : X → X → ℝ) : ℝ := ∫ x, ρ x * ∫ y, ρ y * f x y ∂μ ∂μ

/-- The mean of a kernel over its second argument under the weight `ρ`. -/
def rowMean (ρ : X → ℝ) (ℓ : X → X → ℝ) (x : X) : ℝ := ∫ y, ℓ x y * ρ y ∂μ

/-- The centred form of two kernels under the weight `ρ`: with `q = ∫ ρ`, `a_i` the row means
and `b_i = ∫ ρ a_i`, it is `q² ∫∫ ρ ρ ℓ₁ ℓ₂ - 2 q ∫ ρ a₁ a₂ + b₁ b₂`. -/
def cenForm (ρ : X → ℝ) (ℓ₁ ℓ₂ : X → X → ℝ) : ℝ :=
  (∫ x, ρ x ∂μ) ^ 2 * dblInt μ ρ (fun x y ↦ ℓ₁ x y * ℓ₂ x y) -
    2 * (∫ x, ρ x ∂μ) * wint μ ρ (fun x ↦ rowMean μ ρ ℓ₁ x * rowMean μ ρ ℓ₂ x) +
    wint μ ρ (rowMean μ ρ ℓ₁) * wint μ ρ (rowMean μ ρ ℓ₂)

variable {ρ : X → ℝ}

omit [SecondCountableTopology X] in
theorem wint_add (hρ : Continuous ρ) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    wint μ ρ (fun x ↦ f x + g x) = wint μ ρ f + wint μ ρ g := by
  unfold wint
  have e : ∀ x, ρ x * (f x + g x) = ρ x * f x + ρ x * g x := fun x ↦ mul_add _ _ _
  simp_rw [e]
  exact integral_add (cInt μ (hρ.mul hf)) (cInt μ (hρ.mul hg))

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [IsFiniteMeasure μ] in
theorem wint_const_mul (ρ : X → ℝ) (c : ℝ) (f : X → ℝ) :
    wint μ ρ (fun x ↦ c * f x) = c * wint μ ρ f := by
  unfold wint
  have e : ∀ x, ρ x * (c * f x) = c * (ρ x * f x) := fun x ↦ by ring
  simp_rw [e]
  exact integral_const_mul c _

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [IsFiniteMeasure μ] in
theorem wint_one (ρ : X → ℝ) : wint μ ρ (fun _ ↦ (1 : ℝ)) = ∫ x, ρ x ∂μ := by
  unfold wint
  simp

omit [SecondCountableTopology X] in
theorem wint_mono (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x) {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x, f x ≤ g x) : wint μ ρ f ≤ wint μ ρ g :=
  integral_mono (cInt μ (hρ.mul hf)) (cInt μ (hρ.mul hg))
    fun x ↦ mul_le_mul_of_nonneg_left (h x) (hρ0 x)

omit [SecondCountableTopology X] in
/-- The Cauchy–Schwarz inequality under a weight. -/
theorem wint_sq_le (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x) {f : X → ℝ} (hf : Continuous f) :
    wint μ ρ f ^ 2 ≤ (∫ x, ρ x ∂μ) * wint μ ρ (fun x ↦ f x * f x) := by
  have key : ∀ s : ℝ,
      0 ≤ wint μ ρ (fun x ↦ f x * f x) + 2 * s * wint μ ρ f + s ^ 2 * ∫ x, ρ x ∂μ := by
    intro s
    have h0 : 0 ≤ wint μ ρ (fun x ↦ (f x + s) * (f x + s)) :=
      integral_nonneg fun x ↦ mul_nonneg (hρ0 x) (mul_self_nonneg _)
    have e : (fun x ↦ (f x + s) * (f x + s)) =
        fun x ↦ f x * f x + (2 * s * f x + s ^ 2 * 1) := by
      funext x
      ring
    have cff : Continuous fun x ↦ f x * f x := hf.mul hf
    have c1 : Continuous fun x ↦ 2 * s * f x := continuous_const.mul hf
    have c2 : Continuous fun _ : X ↦ s ^ 2 * (1 : ℝ) := continuous_const
    have c3 : Continuous fun x ↦ 2 * s * f x + s ^ 2 * 1 := c1.add c2
    rw [e, wint_add μ hρ cff c3, wint_add μ hρ c1 c2, wint_const_mul,
      wint_const_mul, wint_one] at h0
    linarith
  have h2 := sq_le_mul_of_forall_nonneg key
  rw [mul_comm]
  exact h2

theorem continuous_rowMean (hρ : Continuous ρ) (ℓ : X → X → ℝ)
    (hℓ : Continuous fun p : X × X ↦ ℓ p.1 p.2) : Continuous (rowMean μ ρ ℓ) :=
  continuous_integral_compact μ (fun x y ↦ ℓ x y * ρ y) (hℓ.mul (hρ.comp continuous_snd))

private lemma cont_inner (hρ : Continuous ρ) (f : X → X → ℝ)
    (hf : Continuous fun p : X × X ↦ f p.1 p.2) :
    Continuous fun x ↦ ∫ y, ρ y * f x y ∂μ :=
  continuous_integral_compact μ (fun x y ↦ ρ y * f x y) ((hρ.comp continuous_snd).mul hf)

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
private lemma cont_right (f : X → X → ℝ) (hf : Continuous fun p : X × X ↦ f p.1 p.2) (x : X) :
    Continuous fun y ↦ f x y :=
  hf.comp (continuous_const.prodMk continuous_id)

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [IsFiniteMeasure μ] in
theorem dblInt_eq_wint (ρ : X → ℝ) (f : X → X → ℝ) :
    dblInt μ ρ f = wint μ ρ (fun x ↦ wint μ ρ (fun y ↦ f x y)) := rfl

theorem dblInt_add (hρ : Continuous ρ) (f g : X → X → ℝ)
    (hf : Continuous fun p : X × X ↦ f p.1 p.2) (hg : Continuous fun p : X × X ↦ g p.1 p.2) :
    dblInt μ ρ (fun x y ↦ f x y + g x y) = dblInt μ ρ f + dblInt μ ρ g := by
  rw [dblInt_eq_wint, dblInt_eq_wint, dblInt_eq_wint]
  have e : (fun x ↦ wint μ ρ (fun y ↦ f x y + g x y)) =
      fun x ↦ wint μ ρ (fun y ↦ f x y) + wint μ ρ (fun y ↦ g x y) := by
    funext x
    exact wint_add μ hρ (cont_right f hf x) (cont_right g hg x)
  rw [e]
  exact wint_add μ hρ (cont_inner μ hρ f hf) (cont_inner μ hρ g hg)

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [IsFiniteMeasure μ] in
theorem dblInt_const_mul (ρ : X → ℝ) (c : ℝ) (f : X → X → ℝ) :
    dblInt μ ρ (fun x y ↦ c * f x y) = c * dblInt μ ρ f := by
  rw [dblInt_eq_wint, dblInt_eq_wint]
  have e : (fun x ↦ wint μ ρ (fun y ↦ c * f x y)) =
      fun x ↦ c * wint μ ρ (fun y ↦ f x y) := by
    funext x
    exact wint_const_mul μ ρ c _
  rw [e]
  exact wint_const_mul μ ρ c _

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [IsFiniteMeasure μ] in
theorem rowMean_eq_wint (ρ : X → ℝ) (ℓ : X → X → ℝ) (x : X) :
    rowMean μ ρ ℓ x = wint μ ρ (fun y ↦ ℓ x y) := by
  unfold rowMean wint
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)

omit [SecondCountableTopology X] in
theorem rowMean_add (hρ : Continuous ρ) (ℓ₁ ℓ₂ : X → X → ℝ)
    (h₁ : Continuous fun p : X × X ↦ ℓ₁ p.1 p.2) (h₂ : Continuous fun p : X × X ↦ ℓ₂ p.1 p.2)
    (x : X) :
    rowMean μ ρ (fun x y ↦ ℓ₁ x y + ℓ₂ x y) x = rowMean μ ρ ℓ₁ x + rowMean μ ρ ℓ₂ x := by
  rw [rowMean_eq_wint, rowMean_eq_wint, rowMean_eq_wint]
  exact wint_add μ hρ (cont_right ℓ₁ h₁ x) (cont_right ℓ₂ h₂ x)

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [IsFiniteMeasure μ] in
theorem rowMean_const_mul (ρ : X → ℝ) (c : ℝ) (ℓ : X → X → ℝ) (x : X) :
    rowMean μ ρ (fun x y ↦ c * ℓ x y) x = c * rowMean μ ρ ℓ x := by
  rw [rowMean_eq_wint, rowMean_eq_wint]
  exact wint_const_mul μ ρ c _

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [IsFiniteMeasure μ] in
theorem cenForm_comm (ρ : X → ℝ) (ℓ₁ ℓ₂ : X → X → ℝ) :
    cenForm μ ρ ℓ₁ ℓ₂ = cenForm μ ρ ℓ₂ ℓ₁ := by
  unfold cenForm
  have e1 : (fun x y ↦ ℓ₁ x y * ℓ₂ x y) = fun x y ↦ ℓ₂ x y * ℓ₁ x y := by
    funext x y
    exact mul_comm _ _
  have e2 : (fun x ↦ rowMean μ ρ ℓ₁ x * rowMean μ ρ ℓ₂ x) =
      fun x ↦ rowMean μ ρ ℓ₂ x * rowMean μ ρ ℓ₁ x := by
    funext x
    exact mul_comm _ _
  rw [e1, e2, mul_comm (wint μ ρ (rowMean μ ρ ℓ₁))]

theorem cenForm_add_left (hρ : Continuous ρ) (ℓ₁ ℓ₂ ℓ₃ : X → X → ℝ)
    (h₁ : Continuous fun p : X × X ↦ ℓ₁ p.1 p.2) (h₂ : Continuous fun p : X × X ↦ ℓ₂ p.1 p.2)
    (h₃ : Continuous fun p : X × X ↦ ℓ₃ p.1 p.2) :
    cenForm μ ρ (fun x y ↦ ℓ₁ x y + ℓ₂ x y) ℓ₃ = cenForm μ ρ ℓ₁ ℓ₃ + cenForm μ ρ ℓ₂ ℓ₃ := by
  have ha₁ := continuous_rowMean μ hρ ℓ₁ h₁
  have ha₂ := continuous_rowMean μ hρ ℓ₂ h₂
  have ha₃ := continuous_rowMean μ hρ ℓ₃ h₃
  have eP : dblInt μ ρ (fun x y ↦ (ℓ₁ x y + ℓ₂ x y) * ℓ₃ x y) =
      dblInt μ ρ (fun x y ↦ ℓ₁ x y * ℓ₃ x y) + dblInt μ ρ (fun x y ↦ ℓ₂ x y * ℓ₃ x y) := by
    have e : (fun x y ↦ (ℓ₁ x y + ℓ₂ x y) * ℓ₃ x y) =
        fun x y ↦ ℓ₁ x y * ℓ₃ x y + ℓ₂ x y * ℓ₃ x y := by
      funext x y
      ring
    rw [e]
    exact dblInt_add μ hρ (fun x y ↦ ℓ₁ x y * ℓ₃ x y) (fun x y ↦ ℓ₂ x y * ℓ₃ x y) (h₁.mul h₃)
      (h₂.mul h₃)
  have eR : rowMean μ ρ (fun x y ↦ ℓ₁ x y + ℓ₂ x y) =
      fun x ↦ rowMean μ ρ ℓ₁ x + rowMean μ ρ ℓ₂ x := by
    funext x
    exact rowMean_add μ hρ ℓ₁ ℓ₂ h₁ h₂ x
  have eB : wint μ ρ (fun x ↦ (rowMean μ ρ ℓ₁ x + rowMean μ ρ ℓ₂ x) * rowMean μ ρ ℓ₃ x) =
      wint μ ρ (fun x ↦ rowMean μ ρ ℓ₁ x * rowMean μ ρ ℓ₃ x) +
        wint μ ρ (fun x ↦ rowMean μ ρ ℓ₂ x * rowMean μ ρ ℓ₃ x) := by
    have e : (fun x ↦ (rowMean μ ρ ℓ₁ x + rowMean μ ρ ℓ₂ x) * rowMean μ ρ ℓ₃ x) =
        fun x ↦ rowMean μ ρ ℓ₁ x * rowMean μ ρ ℓ₃ x + rowMean μ ρ ℓ₂ x * rowMean μ ρ ℓ₃ x := by
      funext x
      ring
    rw [e]
    exact wint_add μ hρ (ha₁.mul ha₃) (ha₂.mul ha₃)
  have eb : wint μ ρ (fun x ↦ rowMean μ ρ ℓ₁ x + rowMean μ ρ ℓ₂ x) =
      wint μ ρ (rowMean μ ρ ℓ₁) + wint μ ρ (rowMean μ ρ ℓ₂) :=
    wint_add μ hρ ha₁ ha₂
  unfold cenForm
  rw [eR, eP, eB, eb]
  ring

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [IsFiniteMeasure μ] in
theorem cenForm_const_mul_left (ρ : X → ℝ) (c : ℝ) (ℓ ℓ₃ : X → X → ℝ) :
    cenForm μ ρ (fun x y ↦ c * ℓ x y) ℓ₃ = c * cenForm μ ρ ℓ ℓ₃ := by
  have eP : dblInt μ ρ (fun x y ↦ c * ℓ x y * ℓ₃ x y) =
      c * dblInt μ ρ (fun x y ↦ ℓ x y * ℓ₃ x y) := by
    have e : (fun x y ↦ c * ℓ x y * ℓ₃ x y) = fun x y ↦ c * (ℓ x y * ℓ₃ x y) := by
      funext x y
      ring
    rw [e]
    exact dblInt_const_mul μ ρ c _
  have eR : rowMean μ ρ (fun x y ↦ c * ℓ x y) = fun x ↦ c * rowMean μ ρ ℓ x := by
    funext x
    exact rowMean_const_mul μ ρ c ℓ x
  have eB : wint μ ρ (fun x ↦ c * rowMean μ ρ ℓ x * rowMean μ ρ ℓ₃ x) =
      c * wint μ ρ (fun x ↦ rowMean μ ρ ℓ x * rowMean μ ρ ℓ₃ x) := by
    have e : (fun x ↦ c * rowMean μ ρ ℓ x * rowMean μ ρ ℓ₃ x) =
        fun x ↦ c * (rowMean μ ρ ℓ x * rowMean μ ρ ℓ₃ x) := by
      funext x
      ring
    rw [e]
    exact wint_const_mul μ ρ c _
  have eb : wint μ ρ (fun x ↦ c * rowMean μ ρ ℓ x) = c * wint μ ρ (rowMean μ ρ ℓ) :=
    wint_const_mul μ ρ c _
  unfold cenForm
  rw [eR, eP, eB, eb]
  ring

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [IsFiniteMeasure μ] in
theorem cenForm_const_mul_self (ρ : X → ℝ) (c : ℝ) (ℓ : X → X → ℝ) :
    cenForm μ ρ (fun x y ↦ c * ℓ x y) (fun x y ↦ c * ℓ x y) = c ^ 2 * cenForm μ ρ ℓ ℓ := by
  rw [cenForm_const_mul_left μ ρ c ℓ (fun x y ↦ c * ℓ x y),
    cenForm_comm μ ρ ℓ (fun x y ↦ c * ℓ x y), cenForm_const_mul_left μ ρ c ℓ ℓ]
  ring

/-- The centred form of a kernel plus a multiple of a second kernel, as a quadratic in the
multiple. -/
theorem cenForm_add_const_mul_self (hρ : Continuous ρ) (ℓ₁ ℓ₂ : X → X → ℝ)
    (h₁ : Continuous fun p : X × X ↦ ℓ₁ p.1 p.2) (h₂ : Continuous fun p : X × X ↦ ℓ₂ p.1 p.2)
    (s : ℝ) :
    cenForm μ ρ (fun x y ↦ ℓ₁ x y + s * ℓ₂ x y) (fun x y ↦ ℓ₁ x y + s * ℓ₂ x y) =
      cenForm μ ρ ℓ₁ ℓ₁ + 2 * s * cenForm μ ρ ℓ₁ ℓ₂ + s ^ 2 * cenForm μ ρ ℓ₂ ℓ₂ := by
  have hs : Continuous fun p : X × X ↦ s * ℓ₂ p.1 p.2 := continuous_const.mul h₂
  have hsum : Continuous fun p : X × X ↦ ℓ₁ p.1 p.2 + s * ℓ₂ p.1 p.2 := h₁.add hs
  have e1 : cenForm μ ρ (fun x y ↦ ℓ₁ x y + s * ℓ₂ x y) (fun x y ↦ ℓ₁ x y + s * ℓ₂ x y) =
      cenForm μ ρ ℓ₁ (fun x y ↦ ℓ₁ x y + s * ℓ₂ x y) +
        cenForm μ ρ (fun x y ↦ s * ℓ₂ x y) (fun x y ↦ ℓ₁ x y + s * ℓ₂ x y) :=
    cenForm_add_left μ hρ ℓ₁ (fun x y ↦ s * ℓ₂ x y) (fun x y ↦ ℓ₁ x y + s * ℓ₂ x y) h₁ hs hsum
  have e2 : cenForm μ ρ (fun x y ↦ ℓ₁ x y + s * ℓ₂ x y) ℓ₁ =
      cenForm μ ρ ℓ₁ ℓ₁ + cenForm μ ρ (fun x y ↦ s * ℓ₂ x y) ℓ₁ :=
    cenForm_add_left μ hρ ℓ₁ (fun x y ↦ s * ℓ₂ x y) ℓ₁ h₁ hs h₁
  have e3 : cenForm μ ρ (fun x y ↦ ℓ₁ x y + s * ℓ₂ x y) ℓ₂ =
      cenForm μ ρ ℓ₁ ℓ₂ + cenForm μ ρ (fun x y ↦ s * ℓ₂ x y) ℓ₂ :=
    cenForm_add_left μ hρ ℓ₁ (fun x y ↦ s * ℓ₂ x y) ℓ₂ h₁ hs h₂
  have e4 : cenForm μ ρ (fun x y ↦ s * ℓ₂ x y) (fun x y ↦ ℓ₁ x y + s * ℓ₂ x y) =
      s * cenForm μ ρ ℓ₂ (fun x y ↦ ℓ₁ x y + s * ℓ₂ x y) :=
    cenForm_const_mul_left μ ρ s ℓ₂ (fun x y ↦ ℓ₁ x y + s * ℓ₂ x y)
  have e5 : cenForm μ ρ (fun x y ↦ s * ℓ₂ x y) ℓ₁ = s * cenForm μ ρ ℓ₂ ℓ₁ :=
    cenForm_const_mul_left μ ρ s ℓ₂ ℓ₁
  have e6 : cenForm μ ρ (fun x y ↦ s * ℓ₂ x y) ℓ₂ = s * cenForm μ ρ ℓ₂ ℓ₂ :=
    cenForm_const_mul_left μ ρ s ℓ₂ ℓ₂
  have c1 : cenForm μ ρ ℓ₁ (fun x y ↦ ℓ₁ x y + s * ℓ₂ x y) =
      cenForm μ ρ (fun x y ↦ ℓ₁ x y + s * ℓ₂ x y) ℓ₁ := cenForm_comm μ ρ _ _
  have c2 : cenForm μ ρ ℓ₂ (fun x y ↦ ℓ₁ x y + s * ℓ₂ x y) =
      cenForm μ ρ (fun x y ↦ ℓ₁ x y + s * ℓ₂ x y) ℓ₂ := cenForm_comm μ ρ _ _
  have c3 : cenForm μ ρ ℓ₂ ℓ₁ = cenForm μ ρ ℓ₁ ℓ₂ := cenForm_comm μ ρ _ _
  linear_combination e1 + e4 + c1 + s * c2 + e2 + s * e3 + e5 + s * e6 + s * c3

/-- **The centred form of a symmetric continuous kernel with itself is not negative.** -/
theorem cenForm_self_nonneg (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (ℓ : X → X → ℝ)
    (hℓ : Continuous fun p : X × X ↦ ℓ p.1 p.2) (hsym : ∀ x y, ℓ x y = ℓ y x) :
    0 ≤ cenForm μ ρ ℓ ℓ := by
  have hq0 : 0 ≤ ∫ x, ρ x ∂μ := integral_nonneg hρ0
  have ha : Continuous (rowMean μ ρ ℓ) := continuous_rowMean μ hρ ℓ hℓ
  have hℓs : Continuous fun p : X × X ↦ ℓ p.2 p.1 := hℓ.comp continuous_swap
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ∫ x, ρ x ∂μ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = dblInt μ ρ (fun x y ↦ ℓ x y * ℓ x y) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = wint μ ρ (fun x ↦ rowMean μ ρ ℓ x * rowMean μ ρ ℓ x) :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = wint μ ρ (rowMean μ ρ ℓ) := ⟨_, rfl⟩
  have hcen : cenForm μ ρ ℓ ℓ = q ^ 2 * A - 2 * q * B + b * b := by
    unfold cenForm
    rw [← hq, ← hA, ← hB, ← hb]
  rw [← hq] at hq0
  have hcol : ∀ y, wint μ ρ (fun x ↦ ℓ x y) = rowMean μ ρ ℓ y := by
    intro y
    rw [rowMean_eq_wint]
    unfold wint
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      change ρ x * ℓ x y = ρ x * ℓ y x
      rw [hsym x y])
  have hpt : ∀ y, (q * rowMean μ ρ ℓ y - b) ^ 2 ≤
      q * (q ^ 2 * wint μ ρ (fun x ↦ ℓ x y * ℓ x y) +
        (-(2 * q) * wint μ ρ (fun x ↦ ℓ x y * rowMean μ ρ ℓ x) + B)) := by
    intro y
    have cy : Continuous fun x ↦ ℓ x y := hℓ.comp (continuous_id.prodMk continuous_const)
    have cq : Continuous fun x ↦ q * ℓ x y := continuous_const.mul cy
    have cm : Continuous fun x ↦ -1 * rowMean μ ρ ℓ x := continuous_const.mul ha
    have cφ : Continuous fun x ↦ q * ℓ x y + -1 * rowMean μ ρ ℓ x := cq.add cm
    have hcs := wint_sq_le μ hρ hρ0 cφ
    have e1 : wint μ ρ (fun x ↦ q * ℓ x y + -1 * rowMean μ ρ ℓ x) =
        q * rowMean μ ρ ℓ y - b := by
      rw [wint_add μ hρ cq cm, wint_const_mul, wint_const_mul, hcol y, ← hb]
      ring
    have e2 : wint μ ρ (fun x ↦ (q * ℓ x y + -1 * rowMean μ ρ ℓ x) *
          (q * ℓ x y + -1 * rowMean μ ρ ℓ x)) =
        q ^ 2 * wint μ ρ (fun x ↦ ℓ x y * ℓ x y) +
          (-(2 * q) * wint μ ρ (fun x ↦ ℓ x y * rowMean μ ρ ℓ x) + B) := by
      have e : (fun x ↦ (q * ℓ x y + -1 * rowMean μ ρ ℓ x) *
            (q * ℓ x y + -1 * rowMean μ ρ ℓ x)) =
          fun x ↦ q ^ 2 * (ℓ x y * ℓ x y) +
            (-(2 * q) * (ℓ x y * rowMean μ ρ ℓ x) +
              rowMean μ ρ ℓ x * rowMean μ ρ ℓ x) := by
        funext x
        ring
      have k1 : Continuous fun x ↦ q ^ 2 * (ℓ x y * ℓ x y) := continuous_const.mul (cy.mul cy)
      have k2 : Continuous fun x ↦ -(2 * q) * (ℓ x y * rowMean μ ρ ℓ x) :=
        continuous_const.mul (cy.mul ha)
      have k3 : Continuous fun x ↦ rowMean μ ρ ℓ x * rowMean μ ρ ℓ x := ha.mul ha
      have k23 : Continuous fun x ↦ -(2 * q) * (ℓ x y * rowMean μ ρ ℓ x) +
          rowMean μ ρ ℓ x * rowMean μ ρ ℓ x := k2.add k3
      rw [e, wint_add μ hρ k1 k23, wint_add μ hρ k2 k3, wint_const_mul, wint_const_mul, ← hB]
    rw [e1, e2, ← hq] at hcs
    exact hcs
  have cr : Continuous fun y ↦ wint μ ρ (fun x ↦ ℓ x y * ℓ x y) :=
    continuous_integral_compact μ (fun y x ↦ ρ x * (ℓ x y * ℓ x y))
      ((hρ.comp continuous_snd).mul (hℓs.mul hℓs))
  have cc : Continuous fun y ↦ wint μ ρ (fun x ↦ ℓ x y * rowMean μ ρ ℓ x) :=
    continuous_integral_compact μ (fun y x ↦ ρ x * (ℓ x y * rowMean μ ρ ℓ x))
      ((hρ.comp continuous_snd).mul (hℓs.mul (ha.comp continuous_snd)))
  have cL : Continuous fun y ↦ (q * rowMean μ ρ ℓ y - b) ^ 2 :=
    ((continuous_const.mul ha).sub continuous_const).pow 2
  have cR : Continuous fun y ↦ q * (q ^ 2 * wint μ ρ (fun x ↦ ℓ x y * ℓ x y) +
      (-(2 * q) * wint μ ρ (fun x ↦ ℓ x y * rowMean μ ρ ℓ x) + B)) :=
    continuous_const.mul ((continuous_const.mul cr).add
      ((continuous_const.mul cc).add continuous_const))
  have hint := wint_mono μ hρ hρ0 cL cR hpt
  have eL : wint μ ρ (fun y ↦ (q * rowMean μ ρ ℓ y - b) ^ 2) = q ^ 2 * B - q * b ^ 2 := by
    have e : (fun y ↦ (q * rowMean μ ρ ℓ y - b) ^ 2) =
        fun y ↦ q ^ 2 * (rowMean μ ρ ℓ y * rowMean μ ρ ℓ y) +
          (-(2 * q * b) * rowMean μ ρ ℓ y + b ^ 2 * 1) := by
      funext y
      ring
    have k1 : Continuous fun y ↦ q ^ 2 * (rowMean μ ρ ℓ y * rowMean μ ρ ℓ y) :=
      continuous_const.mul (ha.mul ha)
    have k2 : Continuous fun y ↦ -(2 * q * b) * rowMean μ ρ ℓ y := continuous_const.mul ha
    have k3 : Continuous fun _ : X ↦ b ^ 2 * (1 : ℝ) := continuous_const
    have k23 : Continuous fun y ↦ -(2 * q * b) * rowMean μ ρ ℓ y + b ^ 2 * 1 := k2.add k3
    rw [e, wint_add μ hρ k1 k23, wint_add μ hρ k2 k3, wint_const_mul, wint_const_mul,
      wint_const_mul, wint_one, ← hB, ← hb, ← hq]
    ring
  have eA : wint μ ρ (fun y ↦ wint μ ρ (fun x ↦ ℓ x y * ℓ x y)) = A := by
    rw [hA, dblInt_eq_wint]
    have e : (fun y ↦ wint μ ρ (fun x ↦ ℓ x y * ℓ x y)) =
        fun x ↦ wint μ ρ (fun y ↦ ℓ x y * ℓ x y) := by
      funext y
      have e' : (fun x ↦ ℓ x y * ℓ x y) = fun x ↦ ℓ y x * ℓ y x := by
        funext x
        rw [hsym x y]
      rw [e']
    rw [e]
  have eC : wint μ ρ (fun y ↦ wint μ ρ (fun x ↦ ℓ x y * rowMean μ ρ ℓ x)) = B := by
    have hF : Continuous fun p : X × X ↦
        ρ p.1 * (ρ p.2 * (ℓ p.2 p.1 * rowMean μ ρ ℓ p.2)) :=
      (hρ.comp continuous_fst).mul
        ((hρ.comp continuous_snd).mul (hℓs.mul (ha.comp continuous_snd)))
    have hsw : ∫ y, ∫ x, ρ y * (ρ x * (ℓ x y * rowMean μ ρ ℓ x)) ∂μ ∂μ =
        ∫ x, ∫ y, ρ y * (ρ x * (ℓ x y * rowMean μ ρ ℓ x)) ∂μ ∂μ :=
      integral_integral_swap
        (f := fun y x : X ↦ ρ y * (ρ x * (ℓ x y * rowMean μ ρ ℓ x))) (cInt (μ.prod μ) hF)
    have eL' : wint μ ρ (fun y ↦ wint μ ρ (fun x ↦ ℓ x y * rowMean μ ρ ℓ x)) =
        ∫ y, ∫ x, ρ y * (ρ x * (ℓ x y * rowMean μ ρ ℓ x)) ∂μ ∂μ := by
      unfold wint
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
        (integral_const_mul (ρ y) _).symm)
    have eR' : ∫ x, ∫ y, ρ y * (ρ x * (ℓ x y * rowMean μ ρ ℓ x)) ∂μ ∂μ = B := by
      rw [hB]
      unfold wint
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      change ∫ y, ρ y * (ρ x * (ℓ x y * rowMean μ ρ ℓ x)) ∂μ =
        ρ x * (rowMean μ ρ ℓ x * rowMean μ ρ ℓ x)
      have e : ∀ y, ρ y * (ρ x * (ℓ x y * rowMean μ ρ ℓ x)) =
          ρ x * rowMean μ ρ ℓ x * (ℓ x y * ρ y) := fun y ↦ by ring
      simp_rw [e]
      rw [integral_const_mul]
      change ρ x * rowMean μ ρ ℓ x * rowMean μ ρ ℓ x = _
      ring
    rw [eL', hsw, eR']
  have eRint : wint μ ρ (fun y ↦ q * (q ^ 2 * wint μ ρ (fun x ↦ ℓ x y * ℓ x y) +
        (-(2 * q) * wint μ ρ (fun x ↦ ℓ x y * rowMean μ ρ ℓ x) + B))) =
      q * (q ^ 2 * A + (-(2 * q) * B + B * q)) := by
    have e : (fun y ↦ q * (q ^ 2 * wint μ ρ (fun x ↦ ℓ x y * ℓ x y) +
          (-(2 * q) * wint μ ρ (fun x ↦ ℓ x y * rowMean μ ρ ℓ x) + B))) =
        fun y ↦ q * q ^ 2 * wint μ ρ (fun x ↦ ℓ x y * ℓ x y) +
          (q * -(2 * q) * wint μ ρ (fun x ↦ ℓ x y * rowMean μ ρ ℓ x) + q * B * 1) := by
      funext y
      ring
    have k1 : Continuous fun y ↦ q * q ^ 2 * wint μ ρ (fun x ↦ ℓ x y * ℓ x y) :=
      continuous_const.mul cr
    have k2 : Continuous fun y ↦
        q * -(2 * q) * wint μ ρ (fun x ↦ ℓ x y * rowMean μ ρ ℓ x) := continuous_const.mul cc
    have k3 : Continuous fun _ : X ↦ q * B * (1 : ℝ) := continuous_const
    have k23 : Continuous fun y ↦
        q * -(2 * q) * wint μ ρ (fun x ↦ ℓ x y * rowMean μ ρ ℓ x) + q * B * 1 := k2.add k3
    rw [e, wint_add μ hρ k1 k23, wint_add μ hρ k2 k3, wint_const_mul, wint_const_mul,
      wint_const_mul, wint_one, eA, eC, ← hq]
    ring
  rw [eL, eRint] at hint
  have hkey : 0 ≤ q * (q ^ 2 * A - 2 * q * B + b * b) := by nlinarith [hint]
  rw [hcen]
  rcases hq0.eq_or_lt with h0 | hpos
  · rw [← h0]
    have e0 : (0 : ℝ) ^ 2 * A - 2 * 0 * B + b * b = b * b := by ring
    rw [e0]
    exact mul_self_nonneg b
  · exact (mul_nonneg_iff_of_pos_left hpos).mp hkey

/-- The centred form of a kernel with itself is at most `q²` times the double integral of its
square. -/
theorem cenForm_self_le (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (ℓ : X → X → ℝ)
    (hℓ : Continuous fun p : X × X ↦ ℓ p.1 p.2) :
    cenForm μ ρ ℓ ℓ ≤ (∫ x, ρ x ∂μ) ^ 2 * dblInt μ ρ (fun x y ↦ ℓ x y * ℓ x y) := by
  have ha : Continuous (rowMean μ ρ ℓ) := continuous_rowMean μ hρ ℓ hℓ
  have hq0 : 0 ≤ ∫ x, ρ x ∂μ := integral_nonneg hρ0
  have hcs := wint_sq_le μ hρ hρ0 ha
  have hB0 : 0 ≤ wint μ ρ (fun x ↦ rowMean μ ρ ℓ x * rowMean μ ρ ℓ x) :=
    integral_nonneg fun x ↦ mul_nonneg (hρ0 x) (mul_self_nonneg _)
  unfold cenForm
  nlinarith [mul_nonneg hq0 hB0, hcs]

/-- **The triangle inequality of the centred form.** -/
theorem cenForm_add_self_le (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x) (ℓ₁ ℓ₂ : X → X → ℝ)
    (h₁ : Continuous fun p : X × X ↦ ℓ₁ p.1 p.2) (h₂ : Continuous fun p : X × X ↦ ℓ₂ p.1 p.2)
    (hs₁ : ∀ x y, ℓ₁ x y = ℓ₁ y x) (hs₂ : ∀ x y, ℓ₂ x y = ℓ₂ y x) :
    cenForm μ ρ (fun x y ↦ ℓ₁ x y + ℓ₂ x y) (fun x y ↦ ℓ₁ x y + ℓ₂ x y) ≤
      (Real.sqrt (cenForm μ ρ ℓ₁ ℓ₁) + Real.sqrt (cenForm μ ρ ℓ₂ ℓ₂)) ^ 2 := by
  have n1 := cenForm_self_nonneg μ hρ hρ0 ℓ₁ h₁ hs₁
  have n2 := cenForm_self_nonneg μ hρ hρ0 ℓ₂ h₂ hs₂
  have hquad : ∀ s : ℝ, 0 ≤ cenForm μ ρ ℓ₁ ℓ₁ + 2 * s * cenForm μ ρ ℓ₁ ℓ₂ +
      s ^ 2 * cenForm μ ρ ℓ₂ ℓ₂ := by
    intro s
    rw [← cenForm_add_const_mul_self μ hρ ℓ₁ ℓ₂ h₁ h₂ s]
    exact cenForm_self_nonneg μ hρ hρ0 (fun x y ↦ ℓ₁ x y + s * ℓ₂ x y)
      (h₁.add (continuous_const.mul h₂)) (fun x y ↦ by
        rw [hs₁ x y, hs₂ x y])
  have hcs := sq_le_mul_of_forall_nonneg hquad
  have e := cenForm_add_const_mul_self μ hρ ℓ₁ ℓ₂ h₁ h₂ 1
  have e0 : (fun x y ↦ ℓ₁ x y + ℓ₂ x y) = fun x y ↦ ℓ₁ x y + 1 * ℓ₂ x y := by
    funext x y
    rw [one_mul]
  have e' : cenForm μ ρ (fun x y ↦ ℓ₁ x y + ℓ₂ x y) (fun x y ↦ ℓ₁ x y + ℓ₂ x y) =
      cenForm μ ρ ℓ₁ ℓ₁ + 2 * cenForm μ ρ ℓ₁ ℓ₂ + cenForm μ ρ ℓ₂ ℓ₂ := by
    rw [e0, e]
    ring
  rw [e']
  exact add_two_mul_add_le n1 n2 hcs

theorem cenForm_sum_left (hρ : Continuous ρ) {ι : Type*} (s : Finset ι)
    (k : ι → X → X → ℝ) (hk : ∀ i, Continuous fun p : X × X ↦ k i p.1 p.2)
    (ℓ : X → X → ℝ) (hℓ : Continuous fun p : X × X ↦ ℓ p.1 p.2) :
    cenForm μ ρ (fun x y ↦ ∑ i ∈ s, k i x y) ℓ = ∑ i ∈ s, cenForm μ ρ (k i) ℓ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := cenForm_const_mul_left μ ρ 0 (fun _ _ ↦ (0 : ℝ)) ℓ
    simpa using h0
  | insert i s hi ih =>
    have e : (fun x y ↦ ∑ j ∈ insert i s, k j x y) =
        fun x y ↦ k i x y + ∑ j ∈ s, k j x y := by
      funext x y
      rw [Finset.sum_insert hi]
    have hsum : Continuous fun p : X × X ↦ ∑ j ∈ s, k j p.1 p.2 :=
      continuous_finsetSum s fun j _ ↦ hk j
    rw [e, cenForm_add_left μ hρ (k i) (fun x y ↦ ∑ j ∈ s, k j x y) ℓ (hk i) hsum hℓ, ih,
      Finset.sum_insert hi]

theorem cenForm_sum_sum (hρ : Continuous ρ) {ι : Type*} [Fintype ι]
    (k : ι → X → X → ℝ) (hk : ∀ i, Continuous fun p : X × X ↦ k i p.1 p.2) :
    cenForm μ ρ (fun x y ↦ ∑ i, k i x y) (fun x y ↦ ∑ i, k i x y) =
      ∑ i, ∑ j, cenForm μ ρ (k i) (k j) := by
  have hsum : Continuous fun p : X × X ↦ ∑ i, k i p.1 p.2 :=
    continuous_finsetSum _ fun i _ ↦ hk i
  rw [cenForm_sum_left μ hρ Finset.univ k hk (fun x y ↦ ∑ i, k i x y) hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cenForm_comm μ ρ (k i) (fun x y ↦ ∑ i, k i x y),
    cenForm_sum_left μ hρ Finset.univ k hk (k i) (hk i)]
  exact Finset.sum_congr rfl fun j _ ↦ cenForm_comm μ ρ (k j) (k i)

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [IsFiniteMeasure μ] in
/-- The centred form of two kernels of rank one. -/
theorem cenForm_rankOne (ρ : X → ℝ) (F₁ F₂ : X → ℝ) :
    cenForm μ ρ (fun x y ↦ F₁ x * F₁ y) (fun x y ↦ F₂ x * F₂ y) =
      ((∫ x, ρ x ∂μ) * wint μ ρ (fun x ↦ F₁ x * F₂ x) - wint μ ρ F₁ * wint μ ρ F₂) ^ 2 := by
  have r : ∀ F : X → ℝ, rowMean μ ρ (fun x y ↦ F x * F y) = fun x ↦ wint μ ρ F * F x := by
    intro F
    funext x
    rw [rowMean_eq_wint, wint_const_mul]
    ring
  have eP : dblInt μ ρ (fun x y ↦ F₁ x * F₁ y * (F₂ x * F₂ y)) =
      wint μ ρ (fun x ↦ F₁ x * F₂ x) * wint μ ρ (fun x ↦ F₁ x * F₂ x) := by
    rw [dblInt_eq_wint]
    have e : (fun x ↦ wint μ ρ (fun y ↦ F₁ x * F₁ y * (F₂ x * F₂ y))) =
        fun x ↦ wint μ ρ (fun y ↦ F₁ y * F₂ y) * (F₁ x * F₂ x) := by
      funext x
      have e' : (fun y ↦ F₁ x * F₁ y * (F₂ x * F₂ y)) =
          fun y ↦ F₁ x * F₂ x * (F₁ y * F₂ y) := by
        funext y
        ring
      rw [e', wint_const_mul]
      ring
    rw [e, wint_const_mul]
  have eB : wint μ ρ (fun x ↦ wint μ ρ F₁ * F₁ x * (wint μ ρ F₂ * F₂ x)) =
      wint μ ρ F₁ * wint μ ρ F₂ * wint μ ρ (fun x ↦ F₁ x * F₂ x) := by
    have e : (fun x ↦ wint μ ρ F₁ * F₁ x * (wint μ ρ F₂ * F₂ x)) =
        fun x ↦ wint μ ρ F₁ * wint μ ρ F₂ * (F₁ x * F₂ x) := by
      funext x
      ring
    rw [e, wint_const_mul]
  have eb : ∀ F : X → ℝ, wint μ ρ (fun x ↦ wint μ ρ F * F x) = wint μ ρ F * wint μ ρ F :=
    fun F ↦ wint_const_mul μ ρ _ F
  unfold cenForm
  rw [r F₁, r F₂, eP, eB, eb F₁, eb F₂]
  ring

/-- **The centred form of a finite sum of kernels of rank one is a sum of squares.** -/
theorem cenForm_rankOne_sum (hρ : Continuous ρ) {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (F : ι → X → ℝ) (hF : ∀ i, Continuous (F i)) :
    cenForm μ ρ (fun x y ↦ ∑ i, a i * (F i x * F i y))
        (fun x y ↦ ∑ i, a i * (F i x * F i y)) =
      ∑ i, ∑ j, a i * a j *
        ((∫ x, ρ x ∂μ) * wint μ ρ (fun x ↦ F i x * F j x) -
          wint μ ρ (F i) * wint μ ρ (F j)) ^ 2 := by
  have hk : ∀ i, Continuous fun p : X × X ↦ a i * (F i p.1 * F i p.2) := fun i ↦
    continuous_const.mul (((hF i).comp continuous_fst).mul ((hF i).comp continuous_snd))
  rw [cenForm_sum_sum μ hρ (fun i x y ↦ a i * (F i x * F i y)) hk]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have e1 : cenForm μ ρ (fun x y ↦ a i * (F i x * F i y)) (fun x y ↦ a j * (F j x * F j y)) =
      a i * cenForm μ ρ (fun x y ↦ F i x * F i y) (fun x y ↦ a j * (F j x * F j y)) :=
    cenForm_const_mul_left μ ρ (a i) (fun x y ↦ F i x * F i y) _
  have e2 : cenForm μ ρ (fun x y ↦ F i x * F i y) (fun x y ↦ a j * (F j x * F j y)) =
      cenForm μ ρ (fun x y ↦ a j * (F j x * F j y)) (fun x y ↦ F i x * F i y) :=
    cenForm_comm μ ρ _ _
  have e3 : cenForm μ ρ (fun x y ↦ a j * (F j x * F j y)) (fun x y ↦ F i x * F i y) =
      a j * cenForm μ ρ (fun x y ↦ F j x * F j y) (fun x y ↦ F i x * F i y) :=
    cenForm_const_mul_left μ ρ (a j) (fun x y ↦ F j x * F j y) _
  have e4 : cenForm μ ρ (fun x y ↦ F j x * F j y) (fun x y ↦ F i x * F i y) =
      cenForm μ ρ (fun x y ↦ F i x * F i y) (fun x y ↦ F j x * F j y) :=
    cenForm_comm μ ρ _ _
  have e5 := cenForm_rankOne μ ρ (F i) (F j)
  rw [e1, e2, e3, e4, e5]
  ring

end Abstract

/-! ## Section 3. The centred totals of a slice -/

section Slice

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

local notation "μS" => sliceHaar3D G M

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem spatW_nonneg {w : Plane4 → G → ℝ} (hw0 : ∀ p g, 0 ≤ w p g) (V : Link3D M → G) :
    0 ≤ spatW G w V := by
  unfold spatW
  exact Finset.prod_nonneg fun p _ ↦ hw0 _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem halfOf_mul_self {w : Plane4 → G → ℝ} (hw0 : ∀ p g, 0 ≤ w p g) (V : Link3D M → G) :
    halfOf G w V * halfOf G w V = spatW G w V :=
  Real.mul_self_sqrt (spatW_nonneg G hw0 V)

omit [T2Space G] [SecondCountableTopology G] in
theorem halfTotal_eq_integral_spatW {w : Plane4 → G → ℝ} (hw0 : ∀ p g, 0 ≤ w p g) :
    halfTotal G M w = ∫ V, spatW G w V ∂μS := by
  unfold halfTotal
  simp_rw [halfOf_mul_self G hw0]

omit [T2Space G] [SecondCountableTopology G] in
/-- **The centred totals of a slice are the centred form of its layer.** For a weight of the
planes that is not negative, `kernelSq q² - 2 halfImageSq q + t²` is the centred form of the
layer with itself under the weight of the slice. -/
theorem centred_eq_cenForm {w : Plane4 → G → ℝ} (hw0 : ∀ p g, 0 ≤ w p g) :
    kernelSq G M w * halfTotal G M w ^ 2 - 2 * (halfImageSq G M w * halfTotal G M w) +
        kernelForm G M w (halfOf G w) ^ 2 =
      cenForm μS (spatW G w) (layerOf G M w) (layerOf G M w) := by
  have hh : ∀ V : Link3D M → G, halfOf G w V * halfOf G w V = spatW G w V :=
    fun V ↦ halfOf_mul_self G hw0 V
  have erow : ∀ V : Link3D M → G, ∫ W, kernelOf G M w V W * halfOf G w W ∂μS =
      halfOf G w V * rowMean μS (spatW G w) (layerOf G M w) V := by
    intro V
    unfold rowMean
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    change kernelOf G M w V W * halfOf G w W =
      halfOf G w V * (layerOf G M w V W * spatW G w W)
    unfold kernelOf
    rw [← hh W]
    ring
  have eS : kernelSq G M w =
      dblInt μS (spatW G w) (fun V W ↦ layerOf G M w V W * layerOf G M w V W) := by
    unfold kernelSq dblInt
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change ∫ W, kernelOf G M w V W ^ 2 ∂μS =
      spatW G w V * ∫ W, spatW G w W * (layerOf G M w V W * layerOf G M w V W) ∂μS
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    change kernelOf G M w V W ^ 2 =
      spatW G w V * (spatW G w W * (layerOf G M w V W * layerOf G M w V W))
    unfold kernelOf
    rw [← hh V, ← hh W]
    ring
  have eI : halfImageSq G M w = wint μS (spatW G w)
      (fun V ↦ rowMean μS (spatW G w) (layerOf G M w) V *
        rowMean μS (spatW G w) (layerOf G M w) V) := by
    unfold halfImageSq wint
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change (∫ W, kernelOf G M w V W * halfOf G w W ∂μS) ^ 2 =
      spatW G w V * (rowMean μS (spatW G w) (layerOf G M w) V *
        rowMean μS (spatW G w) (layerOf G M w) V)
    rw [erow V, ← hh V]
    ring
  have eT : kernelForm G M w (halfOf G w) =
      wint μS (spatW G w) (rowMean μS (spatW G w) (layerOf G M w)) := by
    unfold kernelForm wint
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change halfOf G w V * ∫ W, kernelOf G M w V W * halfOf G w W ∂μS =
      spatW G w V * rowMean μS (spatW G w) (layerOf G M w) V
    rw [erow V, ← hh V]
    ring
  unfold cenForm
  rw [eS, eI, eT, halfTotal_eq_integral_spatW G hw0]
  ring

omit [T2Space G] in
/-- **The centred totals of a slice from an expansion of its layer.** If the layer of a weight
that is continuous and not negative is `C` times a finite sum of kernels of rank one
`a_i F_i(V) F_i(W)` plus a continuous symmetric kernel `Δ`, then, with `q` the total of the
slice, `G_ij = ∫ F_i F_j spatW` and `g_i = ∫ F_i spatW`,
`kernelSq q² - 2 halfImageSq q + t²` is at most
`C² (sqrt (∑ a_i a_j (q G_ij - g_i g_j)²) + q sqrt (∫∫ spatW spatW Δ²))²`. -/
theorem centred_le_of_expansion {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hw0 : ∀ p g, 0 ≤ w p g) {ι : Type*} [Fintype ι] (C : ℝ) (a : ι → ℝ)
    (F : ι → (Link3D M → G) → ℝ) (hF : ∀ i, Continuous (F i))
    (Δ : (Link3D M → G) → (Link3D M → G) → ℝ)
    (hΔ : Continuous fun p : (Link3D M → G) × (Link3D M → G) ↦ Δ p.1 p.2)
    (hΔs : ∀ V W, Δ V W = Δ W V)
    (hexp : ∀ V W, layerOf G M w V W = C * (∑ i, a i * (F i V * F i W) + Δ V W)) :
    kernelSq G M w * halfTotal G M w ^ 2 - 2 * (halfImageSq G M w * halfTotal G M w) +
        kernelForm G M w (halfOf G w) ^ 2 ≤
      C ^ 2 * (Real.sqrt (∑ i, ∑ j, a i * a j *
            (halfTotal G M w * wint μS (spatW G w) (fun V ↦ F i V * F j V) -
              wint μS (spatW G w) (F i) * wint μS (spatW G w) (F j)) ^ 2) +
          halfTotal G M w *
            Real.sqrt (dblInt μS (spatW G w) (fun V W ↦ Δ V W * Δ V W))) ^ 2 := by
  have hρ : Continuous (spatW G w : (Link3D M → G) → ℝ) := continuous_spatW G hw
  have hρ0 : ∀ V : Link3D M → G, 0 ≤ spatW G w V := fun V ↦ spatW_nonneg G hw0 V
  have hq : halfTotal G M w = ∫ V, spatW G w V ∂μS := halfTotal_eq_integral_spatW G hw0
  have hq0 : 0 ≤ halfTotal G M w := by
    rw [hq]
    exact integral_nonneg hρ0
  have hE : Continuous fun p : (Link3D M → G) × (Link3D M → G) ↦
      ∑ i, a i * (F i p.1 * F i p.2) :=
    continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (((hF i).comp continuous_fst).mul ((hF i).comp continuous_snd))
  have hEs : ∀ V W : Link3D M → G,
      ∑ i, a i * (F i V * F i W) = ∑ i, a i * (F i W * F i V) :=
    fun V W ↦ Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (F i V)]
  have hL : (layerOf G M w : (Link3D M → G) → (Link3D M → G) → ℝ) =
      fun V W ↦ C * (∑ i, a i * (F i V * F i W) + Δ V W) := by
    funext V W
    exact hexp V W
  rw [centred_eq_cenForm G hw0, hL,
    cenForm_const_mul_self μS (spatW G w) C (fun V W ↦ ∑ i, a i * (F i V * F i W) + Δ V W)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
  have htri := cenForm_add_self_le μS hρ hρ0 (fun V W ↦ ∑ i, a i * (F i V * F i W)) Δ hE hΔ
    hEs hΔs
  have eE := cenForm_rankOne_sum μS hρ a F hF
  have lΔ := cenForm_self_le μS hρ hρ0 Δ hΔ
  rw [← hq] at eE lΔ
  have hsq : Real.sqrt (cenForm μS (spatW G w) Δ Δ) ≤
      halfTotal G M w * Real.sqrt (dblInt μS (spatW G w) (fun V W ↦ Δ V W * Δ V W)) := by
    calc Real.sqrt (cenForm μS (spatW G w) Δ Δ)
        ≤ Real.sqrt (halfTotal G M w ^ 2 *
            dblInt μS (spatW G w) (fun V W ↦ Δ V W * Δ V W)) := Real.sqrt_le_sqrt lΔ
      _ = halfTotal G M w * Real.sqrt (dblInt μS (spatW G w) (fun V W ↦ Δ V W * Δ V W)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq0]
  rw [eE] at htri
  refine htri.trans ?_
  exact pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (add_le_add le_rfl hsq) 2

omit [T2Space G] in
/-- The same with no remainder: an exact expansion of the layer gives the centred totals as a
sum of squares. -/
theorem centred_eq_of_expansion {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hw0 : ∀ p g, 0 ≤ w p g) {ι : Type*} [Fintype ι] (C : ℝ) (a : ι → ℝ)
    (F : ι → (Link3D M → G) → ℝ) (hF : ∀ i, Continuous (F i))
    (hexp : ∀ V W, layerOf G M w V W = C * ∑ i, a i * (F i V * F i W)) :
    kernelSq G M w * halfTotal G M w ^ 2 - 2 * (halfImageSq G M w * halfTotal G M w) +
        kernelForm G M w (halfOf G w) ^ 2 =
      C ^ 2 * ∑ i, ∑ j, a i * a j *
        (halfTotal G M w * wint μS (spatW G w) (fun V ↦ F i V * F j V) -
          wint μS (spatW G w) (F i) * wint μS (spatW G w) (F j)) ^ 2 := by
  have hρ : Continuous (spatW G w : (Link3D M → G) → ℝ) := continuous_spatW G hw
  have hL : (layerOf G M w : (Link3D M → G) → (Link3D M → G) → ℝ) =
      fun V W ↦ C * ∑ i, a i * (F i V * F i W) := by
    funext V W
    exact hexp V W
  rw [centred_eq_cenForm G hw0, hL,
    cenForm_const_mul_self μS (spatW G w) C (fun V W ↦ ∑ i, a i * (F i V * F i W)),
    cenForm_rankOne_sum μS hρ a F hF, ← halfTotal_eq_integral_spatW G hw0]

end Slice

end

end Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
