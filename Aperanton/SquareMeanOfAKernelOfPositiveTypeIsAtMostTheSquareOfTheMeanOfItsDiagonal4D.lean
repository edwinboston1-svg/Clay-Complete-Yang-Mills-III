/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D

/-!
# The square mean of a kernel of positive type is at most the square of the mean of its diagonal

Namespace `Aperanton.KernelOfPositiveTypeAndTheMeanOfItsDiagonal4D`.

`X` is a compact space with a second countable topology and its Borel sets, `μ` a finite
measure on it that is positive on the nonempty open sets, and `D : X → X → ℝ` a kernel that is
continuous on `X × X`, symmetric, and of positive type in the integrated sense:
`0 ≤ ∫ f(x) (∫ D(x, y) f(y) dμ(y)) dμ(x)` for every continuous `f`.

* `posType_form_nonneg`: for all points `p`, `q` and every real `s`,
  `0 ≤ D p p + 2 s D p q + s² D q q`.
* `posType_diag_nonneg`, `posType_sq_le`: `0 ≤ D p p` and `D p q ^ 2 ≤ D p p * D q q`.
* `dblInt_sq_le_wint_diag_sq`, `sqrt_dblInt_sq_le_wint_diag`: for a continuous weight `ρ ≥ 0`,
  `∫∫ ρ ρ D² ≤ (∫ ρ(x) D(x, x))²`, in the objects `dblInt` and `wint` of the module of the
  centred totals.
* `centred_le_of_expansion_posType`: on the slice, if the layer of a continuous weight that is
  not negative is `C` times a finite sum `∑ a_i F_i(V) F_i(W)` plus a remainder `Δ` that is
  continuous, symmetric and of positive type under the Haar measure of the slice, then
  `kernelSq q² - 2 halfImageSq q + t²` is at most
  `C² (sqrt (∑ a_i a_j (q G_ij - g_i g_j)²) + q ∫ spatW(V) Δ(V, V))²`: the remainder enters by
  the mean of its diagonal.

The proof of the first statement takes no separation axiom. For a base point `x₀` the function
`rowDist D x₀ x = sup_z |D x z - D x₀ z|` is continuous, by the compactness of `X`, and zero at
`x₀`; `rowBump D x₀ ε x = max (ε - rowDist D x₀ x) 0` is continuous, not negative, equal to `ε`
at `x₀`, and zero where a row of `D` differs from the row at `x₀` by `ε` or more. Divided by
its integral, which is positive, it has the integral one. For two such functions `g` about `p`
and `h` about `q` the four forms of `D` at `g` and `h` are within `2 ε` of `D p p`, `D p q`,
`D q p`, `D q q`, and the form at `g + s h` is not negative.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.KernelOfPositiveTypeAndTheMeanOfItsDiagonal4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwo4D
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open Aperanton.BondMoveDecimation4D (Plane4 tempW spatW continuous_spatW)

noncomputable section

/-! ## Section 1. A real lemma -/

/-- A quadratic polynomial that is not negative has a discriminant that is not positive. -/
theorem sq_le_mul_of_quadratic_nonneg {a b c : ℝ}
    (h : ∀ s : ℝ, 0 ≤ a + 2 * s * b + s ^ 2 * c) : b ^ 2 ≤ a * c := by
  have hd : discrim c (2 * b) a ≤ 0 :=
    discrim_le_zero fun s ↦ by
      have h1 := h s
      have e : c * (s * s) + 2 * b * s + a = a + 2 * s * b + s ^ 2 * c := by ring
      rw [e]
      exact h1
  unfold discrim at hd
  nlinarith [hd]

/-! ## Section 2. The form of a kernel at two functions -/

/-- A continuous function on a compact space is integrable for a finite measure. -/
theorem integrable_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A row of a continuous kernel is continuous. -/
theorem continuous_kernel_row {X : Type*} [TopologicalSpace X] {D : X → X → ℝ}
    (hD : Continuous fun p : X × X ↦ D p.1 p.2) (x : X) : Continuous fun y ↦ D x y :=
  hD.comp (continuous_const.prodMk continuous_id)

/-- The diagonal of a continuous kernel is continuous. -/
theorem continuous_kernel_diag {X : Type*} [TopologicalSpace X] {D : X → X → ℝ}
    (hD : Continuous fun p : X × X ↦ D p.1 p.2) : Continuous fun x ↦ D x x :=
  hD.comp (continuous_id.prodMk continuous_id)

/-- The integral of a continuous kernel against a continuous function is continuous in the
free argument. -/
theorem continuous_kernel_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {D : X → X → ℝ} (hD : Continuous fun p : X × X ↦ D p.1 p.2)
    {v : X → ℝ} (hv : Continuous v) : Continuous fun x ↦ ∫ y, D x y * v y ∂μ :=
  continuous_integral_compact μ (fun x y ↦ D x y * v y) (hD.mul (hv.comp continuous_snd))

/-- The form of a kernel at two functions. -/
def kform {X : Type*} [MeasurableSpace X] (μ : Measure X) (D : X → X → ℝ) (u v : X → ℝ) : ℝ :=
  ∫ x, u x * ∫ y, D x y * v y ∂μ ∂μ

/-- The form of a kernel at a combination of two continuous functions. -/
theorem kform_lin {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {D : X → X → ℝ} (hD : Continuous fun p : X × X ↦ D p.1 p.2)
    {g h : X → ℝ} (hg : Continuous g) (hh : Continuous h) (a b : ℝ) :
    kform μ D (fun x ↦ a * g x + b * h x) (fun x ↦ a * g x + b * h x) =
      a ^ 2 * kform μ D g g + a * b * (kform μ D g h + kform μ D h g) +
        b ^ 2 * kform μ D h h := by
  have cIg := continuous_kernel_apply μ hD hg
  have cIh := continuous_kernel_apply μ hD hh
  have inner : ∀ x, ∫ y, D x y * (a * g y + b * h y) ∂μ =
      a * ∫ y, D x y * g y ∂μ + b * ∫ y, D x y * h y ∂μ := by
    intro x
    have cx := continuous_kernel_row hD x
    have e : (fun y ↦ D x y * (a * g y + b * h y)) =
        fun y ↦ a * (D x y * g y) + b * (D x y * h y) := by
      funext y
      ring
    have i1 : Integrable (fun y ↦ a * (D x y * g y)) μ :=
      integrable_of_continuous_compact μ (continuous_const.mul (cx.mul hg))
    have i2 : Integrable (fun y ↦ b * (D x y * h y)) μ :=
      integrable_of_continuous_compact μ (continuous_const.mul (cx.mul hh))
    rw [e, integral_add i1 i2, integral_const_mul, integral_const_mul]
  have e1 : (fun x ↦ (a * g x + b * h x) * ∫ y, D x y * (a * g y + b * h y) ∂μ) =
      fun x ↦ a ^ 2 * (g x * ∫ y, D x y * g y ∂μ) +
        (a * b * (g x * ∫ y, D x y * h y ∂μ) +
          (a * b * (h x * ∫ y, D x y * g y ∂μ) +
            b ^ 2 * (h x * ∫ y, D x y * h y ∂μ))) := by
    funext x
    rw [inner x]
    ring
  have c1 : Continuous fun x ↦ a ^ 2 * (g x * ∫ y, D x y * g y ∂μ) :=
    continuous_const.mul (hg.mul cIg)
  have c2 : Continuous fun x ↦ a * b * (g x * ∫ y, D x y * h y ∂μ) :=
    continuous_const.mul (hg.mul cIh)
  have c3 : Continuous fun x ↦ a * b * (h x * ∫ y, D x y * g y ∂μ) :=
    continuous_const.mul (hh.mul cIg)
  have c4 : Continuous fun x ↦ b ^ 2 * (h x * ∫ y, D x y * h y ∂μ) :=
    continuous_const.mul (hh.mul cIh)
  change (∫ x, (a * g x + b * h x) * ∫ y, D x y * (a * g y + b * h y) ∂μ ∂μ) =
    a ^ 2 * (∫ x, g x * ∫ y, D x y * g y ∂μ ∂μ) +
      a * b * ((∫ x, g x * ∫ y, D x y * h y ∂μ ∂μ) + ∫ x, h x * ∫ y, D x y * g y ∂μ ∂μ) +
        b ^ 2 * ∫ x, h x * ∫ y, D x y * h y ∂μ ∂μ
  have j1 := integrable_of_continuous_compact μ c1
  have j2 := integrable_of_continuous_compact μ c2
  have j3 := integrable_of_continuous_compact μ c3
  have j4 := integrable_of_continuous_compact μ c4
  have j34 : Integrable (fun x ↦ a * b * (h x * ∫ y, D x y * g y ∂μ) +
      b ^ 2 * (h x * ∫ y, D x y * h y ∂μ)) μ := j3.add j4
  have j234 : Integrable (fun x ↦ a * b * (g x * ∫ y, D x y * h y ∂μ) +
      (a * b * (h x * ∫ y, D x y * g y ∂μ) +
        b ^ 2 * (h x * ∫ y, D x y * h y ∂μ))) μ := j2.add j34
  rw [e1, integral_add j1 j234, integral_add j2 j34, integral_add j3 j4,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  ring

/-- The form at two functions that are not negative, where the kernel is within `η` of a number
`d` on the pairs of points at which neither function is zero. -/
theorem abs_kform_sub_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {D : X → X → ℝ} (hD : Continuous fun p : X × X ↦ D p.1 p.2)
    {g h : X → ℝ} (hg : Continuous g) (hh : Continuous h) (hg0 : ∀ x, 0 ≤ g x)
    (hh0 : ∀ x, 0 ≤ h x) {d η : ℝ}
    (hloc : ∀ x y, g x ≠ 0 → h y ≠ 0 → |D x y - d| ≤ η) :
    |kform μ D g h - d * ((∫ x, g x ∂μ) * ∫ y, h y ∂μ)| ≤
      η * ((∫ x, g x ∂μ) * ∫ y, h y ∂μ) := by
  have cIh := continuous_kernel_apply μ hD hh
  have inner : ∀ x, ∫ y, (D x y - d) * h y ∂μ =
      (∫ y, D x y * h y ∂μ) - d * ∫ y, h y ∂μ := by
    intro x
    have cx := continuous_kernel_row hD x
    have e : (fun y ↦ (D x y - d) * h y) = fun y ↦ D x y * h y - d * h y := by
      funext y
      ring
    have i1 : Integrable (fun y ↦ D x y * h y) μ :=
      integrable_of_continuous_compact μ (cx.mul hh)
    have i2 : Integrable (fun y ↦ d * h y) μ :=
      integrable_of_continuous_compact μ (continuous_const.mul hh)
    rw [e, integral_sub i1 i2, integral_const_mul]
  have key : kform μ D g h - d * ((∫ x, g x ∂μ) * ∫ y, h y ∂μ) =
      ∫ x, g x * ∫ y, (D x y - d) * h y ∂μ ∂μ := by
    have e : (fun x ↦ g x * ∫ y, (D x y - d) * h y ∂μ) =
        fun x ↦ g x * (∫ y, D x y * h y ∂μ) - (d * ∫ y, h y ∂μ) * g x := by
      funext x
      rw [inner x]
      ring
    have i1 : Integrable (fun x ↦ g x * ∫ y, D x y * h y ∂μ) μ :=
      integrable_of_continuous_compact μ (hg.mul cIh)
    have i2 : Integrable (fun x ↦ (d * ∫ y, h y ∂μ) * g x) μ :=
      integrable_of_continuous_compact μ (continuous_const.mul hg)
    rw [e, integral_sub i1 i2, integral_const_mul]
    unfold kform
    ring
  rw [key]
  have hJ : ∀ x, g x ≠ 0 → |∫ y, (D x y - d) * h y ∂μ| ≤ η * ∫ y, h y ∂μ := by
    intro x hx
    have hb : ∀ y, ‖(D x y - d) * h y‖ ≤ η * h y := by
      intro y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh0 y)]
      by_cases hy : h y = 0
      · rw [hy, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hloc x y hx hy) (hh0 y)
    have ih : Integrable (fun y ↦ η * h y) μ :=
      integrable_of_continuous_compact μ (continuous_const.mul hh)
    have h1 := norm_integral_le_of_norm_le ih (Filter.Eventually.of_forall hb)
    rw [Real.norm_eq_abs, integral_const_mul] at h1
    exact h1
  have hb2 : ∀ x, ‖g x * ∫ y, (D x y - d) * h y ∂μ‖ ≤ (η * ∫ y, h y ∂μ) * g x := by
    intro x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 x)]
    by_cases hx : g x = 0
    · rw [hx, zero_mul, mul_zero]
    · rw [mul_comm (g x)]
      exact mul_le_mul_of_nonneg_right (hJ x hx) (hg0 x)
  have ig : Integrable (fun x ↦ (η * ∫ y, h y ∂μ) * g x) μ :=
    integrable_of_continuous_compact μ (continuous_const.mul hg)
  have h2 := norm_integral_le_of_norm_le ig (Filter.Eventually.of_forall hb2)
  rw [Real.norm_eq_abs, integral_const_mul] at h2
  calc |∫ x, g x * ∫ y, (D x y - d) * h y ∂μ ∂μ|
      ≤ (η * ∫ y, h y ∂μ) * ∫ x, g x ∂μ := h2
    _ = η * ((∫ x, g x ∂μ) * ∫ y, h y ∂μ) := by ring

/-- The same for two functions of the integral one. -/
theorem abs_kform_sub_le_of_unit {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {D : X → X → ℝ} (hD : Continuous fun p : X × X ↦ D p.1 p.2)
    {g h : X → ℝ} (hg : Continuous g) (hh : Continuous h) (hg0 : ∀ x, 0 ≤ g x)
    (hh0 : ∀ x, 0 ≤ h x) (hgI : ∫ x, g x ∂μ = 1) (hhI : ∫ x, h x ∂μ = 1) {d η : ℝ}
    (hloc : ∀ x y, g x ≠ 0 → h y ≠ 0 → |D x y - d| ≤ η) :
    |kform μ D g h - d| ≤ η := by
  have key := abs_kform_sub_le μ hD hg hh hg0 hh0 hloc
  simp only [hgI, hhI, mul_one] at key
  exact key

/-! ## Section 3. A bump about a point, made from the kernel -/

/-- The largest difference between the row of a kernel at `x` and its row at `x₀`. -/
def rowDist {X : Type*} (D : X → X → ℝ) (x₀ x : X) : ℝ :=
  sSup ((fun z ↦ |D x z - D x₀ z|) '' Set.univ)

/-- The largest difference of the rows is continuous in the point. -/
theorem continuous_rowDist {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {D : X → X → ℝ} (hD : Continuous fun p : X × X ↦ D p.1 p.2) (x₀ : X) :
    Continuous (rowDist D x₀) := by
  have hφ : Continuous fun p : X × X ↦ |D p.1 p.2 - D x₀ p.2| :=
    (hD.sub ((continuous_kernel_row hD x₀).comp continuous_snd)).abs
  have h2 : Continuous ↿(fun (x z : X) ↦ |D x z - D x₀ z|) := hφ
  exact isCompact_univ.continuous_sSup h2

/-- A difference of the rows is at most the largest. -/
theorem le_rowDist {X : Type*} [TopologicalSpace X] [CompactSpace X] {D : X → X → ℝ}
    (hD : Continuous fun p : X × X ↦ D p.1 p.2) (x₀ x z : X) :
    |D x z - D x₀ z| ≤ rowDist D x₀ x := by
  have hc : Continuous fun z ↦ |D x z - D x₀ z| :=
    ((continuous_kernel_row hD x).sub (continuous_kernel_row hD x₀)).abs
  have hb : BddAbove ((fun z ↦ |D x z - D x₀ z|) '' Set.univ) :=
    (isCompact_univ.image hc).bddAbove
  exact le_csSup hb (Set.mem_image_of_mem _ (Set.mem_univ z))

/-- The largest difference of the rows is zero at the base point. -/
theorem rowDist_self {X : Type*} (D : X → X → ℝ) (x₀ : X) : rowDist D x₀ x₀ = 0 := by
  unfold rowDist
  have e : (fun z : X ↦ |D x₀ z - D x₀ z|) = fun _ ↦ (0 : ℝ) := by
    funext z
    rw [sub_self, abs_zero]
  rw [e, Set.Nonempty.image_const ⟨x₀, Set.mem_univ x₀⟩, csSup_singleton]

/-- A bump about `x₀`: `ε` less the largest difference of the rows, where that is positive. -/
def rowBump {X : Type*} (D : X → X → ℝ) (x₀ : X) (ε : ℝ) (x : X) : ℝ :=
  max (ε - rowDist D x₀ x) 0

/-- The bump is continuous. -/
theorem continuous_rowBump {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {D : X → X → ℝ} (hD : Continuous fun p : X × X ↦ D p.1 p.2) (x₀ : X) (ε : ℝ) :
    Continuous (rowBump D x₀ ε) :=
  (continuous_const.sub (continuous_rowDist hD x₀)).max continuous_const

/-- The bump is not negative. -/
theorem rowBump_nonneg {X : Type*} (D : X → X → ℝ) (x₀ : X) (ε : ℝ) (x : X) :
    0 ≤ rowBump D x₀ ε x :=
  le_max_right _ _

/-- The bump is `ε` at its base point. -/
theorem rowBump_self {X : Type*} (D : X → X → ℝ) (x₀ : X) {ε : ℝ} (hε : 0 ≤ ε) :
    rowBump D x₀ ε x₀ = ε := by
  unfold rowBump
  rw [rowDist_self, sub_zero]
  exact max_eq_left hε

/-- Where the bump is not zero, the row of the kernel is within `ε` of the row at the base
point. -/
theorem lt_of_rowBump_ne_zero {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {D : X → X → ℝ} (hD : Continuous fun p : X × X ↦ D p.1 p.2) {x₀ x : X} {ε : ℝ}
    (hx : rowBump D x₀ ε x ≠ 0) (z : X) : |D x z - D x₀ z| < ε := by
  have hlt : rowDist D x₀ x < ε := by
    by_contra hc
    exact hx (max_eq_right (sub_nonpos.mpr (not_lt.mp hc)))
  exact (le_rowDist hD x₀ x z).trans_lt hlt

/-- A continuous function that is not negative, has the integral one, and is zero where the row
of the kernel differs from the row at `x₀` by `ε` or more. -/
theorem exists_unit_bump {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {D : X → X → ℝ} (hD : Continuous fun p : X × X ↦ D p.1 p.2)
    (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧ ∫ x, g x ∂μ = 1 ∧
      ∀ x, g x ≠ 0 → ∀ z, |D x z - D x₀ z| < ε := by
  have hc := continuous_rowBump hD x₀ ε
  have hx₀ : rowBump D x₀ ε x₀ ≠ 0 := by
    rw [rowBump_self D x₀ hε.le]
    exact hε.ne'
  have hI : 0 < ∫ x, rowBump D x₀ ε x ∂μ :=
    hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
      (fun x ↦ rowBump_nonneg D x₀ ε x) hx₀
  refine ⟨fun x ↦ (∫ x, rowBump D x₀ ε x ∂μ)⁻¹ * rowBump D x₀ ε x, continuous_const.mul hc,
    fun x ↦ mul_nonneg (inv_nonneg.mpr hI.le) (rowBump_nonneg D x₀ ε x), ?_, ?_⟩
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hI.ne'
  · intro x hx z
    exact lt_of_rowBump_ne_zero hD (fun h0 ↦ hx (mul_eq_zero_of_right _ h0)) z

/-- Two points whose rows are within `ε` of the rows at `p` and at `q`: the kernel at them is
within `2 ε` of the kernel at `(p, q)`. -/
theorem abs_sub_le_of_rows {X : Type*} {D : X → X → ℝ} (hsym : ∀ x y, D x y = D y x)
    {p q x y : X} {ε : ℝ} (h1 : ∀ z, |D x z - D p z| < ε) (h2 : ∀ z, |D y z - D q z| < ε) :
    |D x y - D p q| ≤ 2 * ε := by
  have a1 := h1 y
  have a2 := h2 p
  rw [hsym y p, hsym q p] at a2
  have a3 := abs_sub_le (D x y) (D p y) (D p q)
  linarith

/-! ## Section 4. The kernel at a pair of points -/

/-- **A kernel of positive type at two points.** For a continuous symmetric kernel whose form is
not negative at every continuous function, under a finite measure that is positive on the
nonempty open sets: `0 ≤ D p p + 2 s D p q + s² D q q`. -/
theorem posType_form_nonneg {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {D : X → X → ℝ}
    (hD : Continuous fun p : X × X ↦ D p.1 p.2) (hsym : ∀ x y, D x y = D y x)
    (hpos : ∀ f : X → ℝ, Continuous f → 0 ≤ ∫ x, f x * ∫ y, D x y * f y ∂μ ∂μ)
    (p q : X) (s : ℝ) : 0 ≤ D p p + 2 * s * D p q + s ^ 2 * D q q := by
  by_contra hneg0
  have hneg : D p p + 2 * s * D p q + s ^ 2 * D q q < 0 := not_le.mp hneg0
  have hden : 0 < 4 * (1 + |s|) ^ 2 := by positivity
  obtain ⟨ε, hε, hεE⟩ : ∃ ε : ℝ, 0 < ε ∧
      ε * (4 * (1 + |s|) ^ 2) = -(D p p + 2 * s * D p q + s ^ 2 * D q q) := by
    refine ⟨-(D p p + 2 * s * D p q + s ^ 2 * D q q) / (4 * (1 + |s|) ^ 2),
      div_pos (by linarith) hden, ?_⟩
    have hne : (4 * (1 + |s|) ^ 2 : ℝ) ≠ 0 := hden.ne'
    field_simp
  obtain ⟨g, hgc, hg0, hgI, hgl⟩ := exists_unit_bump μ hD p hε
  obtain ⟨h, hhc, hh0, hhI, hhl⟩ := exists_unit_bump μ hD q hε
  have B11 : |kform μ D g g - D p p| ≤ 2 * ε :=
    abs_kform_sub_le_of_unit μ hD hgc hgc hg0 hg0 hgI hgI
      fun x y hx hy ↦ abs_sub_le_of_rows hsym (hgl x hx) (hgl y hy)
  have B12 : |kform μ D g h - D p q| ≤ 2 * ε :=
    abs_kform_sub_le_of_unit μ hD hgc hhc hg0 hh0 hgI hhI
      fun x y hx hy ↦ abs_sub_le_of_rows hsym (hgl x hx) (hhl y hy)
  have B21 : |kform μ D h g - D q p| ≤ 2 * ε :=
    abs_kform_sub_le_of_unit μ hD hhc hgc hh0 hg0 hhI hgI
      fun x y hx hy ↦ abs_sub_le_of_rows hsym (hhl x hx) (hgl y hy)
  have B22 : |kform μ D h h - D q q| ≤ 2 * ε :=
    abs_kform_sub_le_of_unit μ hD hhc hhc hh0 hh0 hhI hhI
      fun x y hx hy ↦ abs_sub_le_of_rows hsym (hhl x hx) (hhl y hy)
  rw [hsym q p] at B21
  have h0 : 0 ≤ kform μ D (fun x ↦ 1 * g x + s * h x) (fun x ↦ 1 * g x + s * h x) :=
    hpos (fun x ↦ 1 * g x + s * h x) ((continuous_const.mul hgc).add (continuous_const.mul hhc))
  rw [kform_lin μ hD hgc hhc 1 s] at h0
  have c11 : kform μ D g g - D p p ≤ 2 * ε := (abs_le.mp B11).2
  have c12 : s * (kform μ D g h - D p q) ≤ |s| * (2 * ε) :=
    calc s * (kform μ D g h - D p q) ≤ |s * (kform μ D g h - D p q)| := le_abs_self _
      _ = |s| * |kform μ D g h - D p q| := abs_mul _ _
      _ ≤ |s| * (2 * ε) := mul_le_mul_of_nonneg_left B12 (abs_nonneg s)
  have c21 : s * (kform μ D h g - D p q) ≤ |s| * (2 * ε) :=
    calc s * (kform μ D h g - D p q) ≤ |s * (kform μ D h g - D p q)| := le_abs_self _
      _ = |s| * |kform μ D h g - D p q| := abs_mul _ _
      _ ≤ |s| * (2 * ε) := mul_le_mul_of_nonneg_left B21 (abs_nonneg s)
  have c22 : s ^ 2 * (kform μ D h h - D q q) ≤ |s| ^ 2 * (2 * ε) := by
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_left (abs_le.mp B22).2 (sq_nonneg s)
  have hE : (1 : ℝ) ^ 2 * kform μ D g g + 1 * s * (kform μ D g h + kform μ D h g) +
      s ^ 2 * kform μ D h h =
      (D p p + 2 * s * D p q + s ^ 2 * D q q) + (kform μ D g g - D p p) +
        s * (kform μ D g h - D p q) + s * (kform μ D h g - D p q) +
        s ^ 2 * (kform μ D h h - D q q) := by
    ring
  rw [hE] at h0
  have hsum : 2 * ε + |s| * (2 * ε) + |s| * (2 * ε) + |s| ^ 2 * (2 * ε) =
      ε * (4 * (1 + |s|) ^ 2) / 2 := by
    ring
  linarith

/-- The diagonal of a kernel of positive type is not negative. -/
theorem posType_diag_nonneg {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {D : X → X → ℝ}
    (hD : Continuous fun p : X × X ↦ D p.1 p.2) (hsym : ∀ x y, D x y = D y x)
    (hpos : ∀ f : X → ℝ, Continuous f → 0 ≤ ∫ x, f x * ∫ y, D x y * f y ∂μ ∂μ)
    (p : X) : 0 ≤ D p p := by
  have h := posType_form_nonneg μ hD hsym hpos p p 0
  norm_num at h
  exact h

/-- **The square of a kernel of positive type at a pair of points is at most the product of its
diagonal at the two points.** -/
theorem posType_sq_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {D : X → X → ℝ}
    (hD : Continuous fun p : X × X ↦ D p.1 p.2) (hsym : ∀ x y, D x y = D y x)
    (hpos : ∀ f : X → ℝ, Continuous f → 0 ≤ ∫ x, f x * ∫ y, D x y * f y ∂μ ∂μ)
    (p q : X) : D p q ^ 2 ≤ D p p * D q q :=
  sq_le_mul_of_quadratic_nonneg fun s ↦ posType_form_nonneg μ hD hsym hpos p q s

/-! ## Section 5. The square mean and the mean of the diagonal -/

/-- **The double integral of the square of a kernel of positive type under a weight is at most
the square of the integral of its diagonal under the weight.** -/
theorem dblInt_sq_le_wint_diag_sq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {ρ : X → ℝ} (hρ : Continuous ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) {D : X → X → ℝ} (hD : Continuous fun p : X × X ↦ D p.1 p.2)
    (hsym : ∀ x y, D x y = D y x)
    (hpos : ∀ f : X → ℝ, Continuous f → 0 ≤ ∫ x, f x * ∫ y, D x y * f y ∂μ ∂μ) :
    dblInt μ ρ (fun x y ↦ D x y * D x y) ≤ wint μ ρ (fun x ↦ D x x) ^ 2 := by
  have hdiag := continuous_kernel_diag hD
  have inner : ∀ x, ∫ y, ρ y * (D x y * D x y) ∂μ ≤ D x x * ∫ y, ρ y * D y y ∂μ := by
    intro x
    have cx := continuous_kernel_row hD x
    have e : D x x * ∫ y, ρ y * D y y ∂μ = ∫ y, ρ y * (D x x * D y y) ∂μ := by
      have e1 : (fun y ↦ ρ y * (D x x * D y y)) = fun y ↦ D x x * (ρ y * D y y) := by
        funext y
        ring
      rw [e1, integral_const_mul]
    rw [e]
    refine integral_mono (integrable_of_continuous_compact μ (hρ.mul (cx.mul cx)))
      (integrable_of_continuous_compact μ (hρ.mul (continuous_const.mul hdiag))) fun y ↦ ?_
    have h2 := posType_sq_le μ hD hsym hpos x y
    have h3 : D x y * D x y ≤ D x x * D y y := by
      rw [← sq]
      exact h2
    exact mul_le_mul_of_nonneg_left h3 (hρ0 y)
  have hc1 : Continuous fun x ↦ ρ x * ∫ y, ρ y * (D x y * D x y) ∂μ :=
    hρ.mul (continuous_integral_compact μ (fun x y ↦ ρ y * (D x y * D x y))
      ((hρ.comp continuous_snd).mul (hD.mul hD)))
  have hc2 : Continuous fun x ↦ ρ x * (D x x * ∫ y, ρ y * D y y ∂μ) :=
    hρ.mul (hdiag.mul continuous_const)
  have h1 : (∫ x, ρ x * ∫ y, ρ y * (D x y * D x y) ∂μ ∂μ) ≤
      ∫ x, ρ x * (D x x * ∫ y, ρ y * D y y ∂μ) ∂μ :=
    integral_mono (integrable_of_continuous_compact μ hc1)
      (integrable_of_continuous_compact μ hc2)
      fun x ↦ mul_le_mul_of_nonneg_left (inner x) (hρ0 x)
  have e2 : (∫ x, ρ x * (D x x * ∫ y, ρ y * D y y ∂μ) ∂μ) = (∫ x, ρ x * D x x ∂μ) ^ 2 := by
    have e3 : (fun x ↦ ρ x * (D x x * ∫ y, ρ y * D y y ∂μ)) =
        fun x ↦ (∫ y, ρ y * D y y ∂μ) * (ρ x * D x x) := by
      funext x
      ring
    rw [e3, integral_const_mul]
    ring
  rw [e2] at h1
  exact h1

/-- The same with the square root on the left side. -/
theorem sqrt_dblInt_sq_le_wint_diag {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {ρ : X → ℝ} (hρ : Continuous ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) {D : X → X → ℝ} (hD : Continuous fun p : X × X ↦ D p.1 p.2)
    (hsym : ∀ x y, D x y = D y x)
    (hpos : ∀ f : X → ℝ, Continuous f → 0 ≤ ∫ x, f x * ∫ y, D x y * f y ∂μ ∂μ) :
    Real.sqrt (dblInt μ ρ (fun x y ↦ D x y * D x y)) ≤ wint μ ρ (fun x ↦ D x x) := by
  have hW0 : 0 ≤ wint μ ρ (fun x ↦ D x x) :=
    integral_nonneg fun x ↦ mul_nonneg (hρ0 x) (posType_diag_nonneg μ hD hsym hpos x)
  calc Real.sqrt (dblInt μ ρ (fun x y ↦ D x y * D x y))
      ≤ Real.sqrt (wint μ ρ (fun x ↦ D x x) ^ 2) :=
        Real.sqrt_le_sqrt (dblInt_sq_le_wint_diag_sq μ hρ hρ0 hD hsym hpos)
    _ = wint μ ρ (fun x ↦ D x x) := Real.sqrt_sq hW0

/-! ## Section 6. The centred totals of a slice with a remainder of positive type -/

/-- **The centred totals of a slice from an expansion of its layer with a remainder of positive
type.** If the layer of a weight that is continuous and not negative is `C` times a finite sum
of kernels of rank one `a_i F_i(V) F_i(W)` plus a continuous symmetric kernel `Δ` whose form
under the Haar measure of the slice is not negative at every continuous function, then, with
`q` the total of the slice, `G_ij = ∫ F_i F_j spatW` and `g_i = ∫ F_i spatW`,
`kernelSq q² - 2 halfImageSq q + t²` is at most
`C² (sqrt (∑ a_i a_j (q G_ij - g_i g_j)²) + q ∫ spatW(V) Δ(V, V))²`. -/
theorem centred_le_of_expansion_posType (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hw0 : ∀ p g, 0 ≤ w p g) {ι : Type*} [Fintype ι] (C : ℝ) (a : ι → ℝ)
    (F : ι → (Link3D M → G) → ℝ) (hF : ∀ i, Continuous (F i))
    (Δ : (Link3D M → G) → (Link3D M → G) → ℝ)
    (hΔ : Continuous fun p : (Link3D M → G) × (Link3D M → G) ↦ Δ p.1 p.2)
    (hΔs : ∀ V W, Δ V W = Δ W V)
    (hΔp : ∀ f : (Link3D M → G) → ℝ, Continuous f →
      0 ≤ ∫ V, f V * ∫ W, Δ V W * f W ∂(sliceHaar3D G M) ∂(sliceHaar3D G M))
    (hexp : ∀ V W, layerOf G M w V W = C * (∑ i, a i * (F i V * F i W) + Δ V W)) :
    kernelSq G M w * halfTotal G M w ^ 2 - 2 * (halfImageSq G M w * halfTotal G M w) +
        kernelForm G M w (halfOf G w) ^ 2 ≤
      C ^ 2 * (Real.sqrt (∑ i, ∑ j, a i * a j *
            (halfTotal G M w * wint (sliceHaar3D G M) (spatW G w) (fun V ↦ F i V * F j V) -
              wint (sliceHaar3D G M) (spatW G w) (F i) *
                wint (sliceHaar3D G M) (spatW G w) (F j)) ^ 2) +
          halfTotal G M w * wint (sliceHaar3D G M) (spatW G w) (fun V ↦ Δ V V)) ^ 2 := by
  have hρ : Continuous (spatW G w : (Link3D M → G) → ℝ) := continuous_spatW G hw
  have hρ0 : ∀ V : Link3D M → G, 0 ≤ spatW G w V := fun V ↦ spatW_nonneg G hw0 V
  have hq : halfTotal G M w = ∫ V, spatW G w V ∂(sliceHaar3D G M) :=
    halfTotal_eq_integral_spatW G hw0
  have hq0 : 0 ≤ halfTotal G M w := by
    rw [hq]
    exact integral_nonneg hρ0
  have : (sliceHaar3D G M).IsOpenPosMeasure := by
    unfold sliceHaar3D
    infer_instance
  have h1 := centred_le_of_expansion G hw hw0 C a F hF Δ hΔ hΔs hexp
  have h3 := sqrt_dblInt_sq_le_wint_diag (sliceHaar3D G M) hρ hρ0 hΔ hΔs hΔp
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C))
  exact pow_le_pow_left₀
    (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hq0 (Real.sqrt_nonneg _)))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 hq0)) 2

end

end Aperanton.KernelOfPositiveTypeAndTheMeanOfItsDiagonal4D
