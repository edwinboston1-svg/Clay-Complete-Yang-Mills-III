/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SquareMeanOfAKernelOfPositiveTypeIsAtMostTheSquareOfTheMeanOfItsDiagonal4D

/-!
# The centred forms of two expansions over the same functions with compared coefficients

WHAT IT BINDS. `cenForm μ ρ ℓ₁ ℓ₂`, the centred form of two kernels under a weight `ρ` (the
module of the centred totals): for the layer of a slice it is the centred quantity
`kernelSq q² - 2 halfImageSq q + t²` (`centred_eq_cenForm`), the square of the Hilbert-Schmidt
norm of the layer with the constants removed, in the units `q⁴`. `cenForm_rankOne_sum`: for a
kernel `∑ a_i F_i(x) F_i(y)` the centred form is `∑ a_i a_j (q G_ij - g_i g_j)²`.

WHAT IT PROVES, on a compact space with a finite measure and a continuous weight `ρ ≥ 0`:
* `cenForm_rankOne_sum_le`: THE COMPARISON. For two kernels `∑ a_i F_i ⊗ F_i` and
  `∑ b_i F_i ⊗ F_i` over the same continuous functions, with `a_i ≥ 0` and, for every `i`,
  `a_i ≤ c b_i` or `F_i` constant: the centred form of the first is at most `c²` times the
  centred form of the second. No order of operators is used: the centred form of such a kernel is
  a sum of squares with the coefficients outside.
* `cenForm_self_le_of_abs_le`: a kernel of size at most `δ` has centred form at most
  `(q² δ)²`, `q = ∫ ρ`.
* `sqrt_cenForm_add_le`: the root of the centred form is subadditive on continuous symmetric
  kernels.
* `cenForm_le_of_approx`: THE COMPARISON CARRIED TO A LIMIT. If `ℓ` is the uniform limit of
  kernels `k N`, `ℓ'` the uniform limit of kernels `k' N` (all continuous and symmetric), and
  `cenForm (k N) ≤ c² cenForm (k' N)` for every `N`, then `cenForm ℓ ≤ c² cenForm ℓ'`.

THE FIELD IT WORKS TOWARDS. The second rung of the cold schedule of SU(2) on the route of the
raised time coupling: the layer at the time coupling `x` and the layer at a time coupling
`y ≥ x` over the same slice are sums over the choices of a spin on every link of the same
kernels, with weights that compare link by link (the ratio inequality of the spin levels); the
statement asked is that the centred quantity at `x`, less its finite part, is at most a power of
`spinLevel 1 x / spinLevel 1 y` times the centred quantity at `y`.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Aperanton.CentredFormsOfTwoExpansionsOverTheSameFunctions4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open Aperanton.KernelOfPositiveTypeAndTheMeanOfItsDiagonal4D

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- **The comparison.** Two kernels `∑ a_i F_i ⊗ F_i` and `∑ b_i F_i ⊗ F_i` over the same
continuous functions: if `a_i ≥ 0` and, for every `i`, `a_i ≤ c b_i` or `F_i` is constant, the
centred form of the first is at most `c²` times the centred form of the second. -/
theorem cenForm_rankOne_sum_le {ρ : X → ℝ} (hρ : Continuous ρ) {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (F : ι → X → ℝ) (hF : ∀ i, Continuous (F i)) {c : ℝ}
    (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, a i ≤ c * b i ∨ ∃ c₀ : ℝ, ∀ x, F i x = c₀) :
    cenForm μ ρ (fun x y ↦ ∑ i, a i * (F i x * F i y))
        (fun x y ↦ ∑ i, a i * (F i x * F i y)) ≤
      c ^ 2 * cenForm μ ρ (fun x y ↦ ∑ i, b i * (F i x * F i y))
        (fun x y ↦ ∑ i, b i * (F i x * F i y)) := by
  -- the entries of a constant function are zero
  have hz : ∀ i j : ι, (∃ c₀ : ℝ, ∀ x, F i x = c₀) →
      (∫ x, ρ x ∂μ) * wint μ ρ (fun x ↦ F i x * F j x) -
        wint μ ρ (F i) * wint μ ρ (F j) = 0 := by
    rintro i j ⟨c₀, hc₀⟩
    have e1 : wint μ ρ (fun x ↦ F i x * F j x) = c₀ * wint μ ρ (F j) := by
      have e : (fun x ↦ F i x * F j x) = fun x ↦ c₀ * F j x := by
        funext x
        rw [hc₀ x]
      rw [e]
      exact wint_const_mul μ ρ c₀ (F j)
    have e2 : wint μ ρ (F i) = c₀ * ∫ x, ρ x ∂μ := by
      unfold wint
      have e : (fun x ↦ ρ x * F i x) = fun x ↦ c₀ * ρ x := by
        funext x
        rw [hc₀ x, mul_comm]
      rw [e, integral_const_mul]
    rw [e1, e2]
    ring
  have hsym : ∀ i j : ι, wint μ ρ (fun x ↦ F i x * F j x) = wint μ ρ (fun x ↦ F j x * F i x) :=
    fun i j ↦ by
      have e : (fun x ↦ F i x * F j x) = fun x ↦ F j x * F i x := by
        funext x
        exact mul_comm _ _
      rw [e]
  rw [cenForm_rankOne_sum μ hρ a F hF, cenForm_rankOne_sum μ hρ b F hF, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rcases h i with hi | hi
  · rcases h j with hj | hj
    · have h1 : a i * a j ≤ c * b i * (c * b j) := mul_le_mul hi hj (ha j) ((ha i).trans hi)
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ((∫ x, ρ x ∂μ) *
        wint μ ρ (fun x ↦ F i x * F j x) - wint μ ρ (F i) * wint μ ρ (F j)))
      refine h2.trans (le_of_eq ?_)
      ring
    · have hs0 : (∫ x, ρ x ∂μ) * wint μ ρ (fun x ↦ F i x * F j x) -
          wint μ ρ (F i) * wint μ ρ (F j) = 0 := by
        have := hz j i hj
        rw [hsym i j]
        linarith
      rw [hs0]
      exact le_of_eq (by ring)
  · rw [hz i j hi]
    exact le_of_eq (by ring)

/-- A kernel of size at most `δ` has centred form at most `(q² δ)²`, with `q = ∫ ρ`. -/
theorem cenForm_self_le_of_abs_le {ρ : X → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (ℓ : X → X → ℝ) (hℓ : Continuous fun p : X × X ↦ ℓ p.1 p.2) {δ : ℝ}
    (hδ : ∀ x y, |ℓ x y| ≤ δ) :
    cenForm μ ρ ℓ ℓ ≤ ((∫ x, ρ x ∂μ) ^ 2 * δ) ^ 2 := by
  have hin : ∀ x, ∫ y, ρ y * (ℓ x y * ℓ x y) ∂μ ≤ δ ^ 2 * ∫ y, ρ y ∂μ := by
    intro x
    have cx : Continuous fun y ↦ ℓ x y := continuous_kernel_row hℓ x
    rw [← integral_const_mul]
    refine integral_mono (integrable_of_continuous_compact μ (hρ.mul (cx.mul cx)))
      (integrable_of_continuous_compact μ (continuous_const.mul hρ)) fun y ↦ ?_
    have h1 : ℓ x y * ℓ x y ≤ δ ^ 2 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg (ℓ x y)) (hδ x y) 2
      rwa [sq_abs, sq] at h2
    calc ρ y * (ℓ x y * ℓ x y) ≤ ρ y * δ ^ 2 := mul_le_mul_of_nonneg_left h1 (hρ0 y)
      _ = δ ^ 2 * ρ y := mul_comm _ _
  have hd : dblInt μ ρ (fun x y ↦ ℓ x y * ℓ x y) ≤ δ ^ 2 * (∫ y, ρ y ∂μ) ^ 2 := by
    unfold dblInt
    have hc1 : Continuous fun x ↦ ρ x * ∫ y, ρ y * (ℓ x y * ℓ x y) ∂μ :=
      hρ.mul (continuous_integral_compact μ (fun x y ↦ ρ y * (ℓ x y * ℓ x y))
        ((hρ.comp continuous_snd).mul (hℓ.mul hℓ)))
    calc ∫ x, ρ x * ∫ y, ρ y * (ℓ x y * ℓ x y) ∂μ ∂μ
        ≤ ∫ x, ρ x * (δ ^ 2 * ∫ y, ρ y ∂μ) ∂μ :=
          integral_mono (integrable_of_continuous_compact μ hc1)
            (integrable_of_continuous_compact μ (hρ.mul continuous_const))
            fun x ↦ mul_le_mul_of_nonneg_left (hin x) (hρ0 x)
      _ = δ ^ 2 * (∫ y, ρ y ∂μ) ^ 2 := by
          rw [integral_mul_const]
          ring
  calc cenForm μ ρ ℓ ℓ ≤ (∫ x, ρ x ∂μ) ^ 2 * dblInt μ ρ (fun x y ↦ ℓ x y * ℓ x y) :=
        cenForm_self_le μ hρ hρ0 ℓ hℓ
    _ ≤ (∫ x, ρ x ∂μ) ^ 2 * (δ ^ 2 * (∫ y, ρ y ∂μ) ^ 2) :=
        mul_le_mul_of_nonneg_left hd (sq_nonneg _)
    _ = ((∫ x, ρ x ∂μ) ^ 2 * δ) ^ 2 := by ring

/-- The root of the centred form is subadditive on continuous symmetric kernels. -/
theorem sqrt_cenForm_add_le {ρ : X → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (ℓ₁ ℓ₂ : X → X → ℝ)
    (h₁ : Continuous fun p : X × X ↦ ℓ₁ p.1 p.2) (h₂ : Continuous fun p : X × X ↦ ℓ₂ p.1 p.2)
    (hs₁ : ∀ x y, ℓ₁ x y = ℓ₁ y x) (hs₂ : ∀ x y, ℓ₂ x y = ℓ₂ y x) :
    Real.sqrt (cenForm μ ρ (fun x y ↦ ℓ₁ x y + ℓ₂ x y) (fun x y ↦ ℓ₁ x y + ℓ₂ x y)) ≤
      Real.sqrt (cenForm μ ρ ℓ₁ ℓ₁) + Real.sqrt (cenForm μ ρ ℓ₂ ℓ₂) := by
  have h := cenForm_add_self_le μ hρ hρ0 ℓ₁ ℓ₂ h₁ h₂ hs₁ hs₂
  calc Real.sqrt (cenForm μ ρ (fun x y ↦ ℓ₁ x y + ℓ₂ x y) (fun x y ↦ ℓ₁ x y + ℓ₂ x y))
      ≤ Real.sqrt ((Real.sqrt (cenForm μ ρ ℓ₁ ℓ₁) + Real.sqrt (cenForm μ ρ ℓ₂ ℓ₂)) ^ 2) :=
        Real.sqrt_le_sqrt h
    _ = Real.sqrt (cenForm μ ρ ℓ₁ ℓ₁) + Real.sqrt (cenForm μ ρ ℓ₂ ℓ₂) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- The root of the centred form of a kernel of size at most `δ` is at most `q² |δ|`. -/
theorem sqrt_cenForm_le_of_abs_le {ρ : X → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x)
    (ℓ : X → X → ℝ) (hℓ : Continuous fun p : X × X ↦ ℓ p.1 p.2) {δ : ℝ}
    (hδ : ∀ x y, |ℓ x y| ≤ δ) :
    Real.sqrt (cenForm μ ρ ℓ ℓ) ≤ (∫ x, ρ x ∂μ) ^ 2 * |δ| := by
  have h := Real.sqrt_le_sqrt (cenForm_self_le_of_abs_le μ hρ hρ0 ℓ hℓ hδ)
  rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)] at h
  exact h

/-- **The comparison carried to a limit.** If `ℓ` is the uniform limit of the kernels `k N`,
`ℓ'` the uniform limit of the kernels `k' N`, all continuous and symmetric, and the centred form
of `k N` is at most `c²` times the centred form of `k' N` for every `N`, then the centred form
of `ℓ` is at most `c²` times the centred form of `ℓ'`. -/
theorem cenForm_le_of_approx {ρ : X → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ x, 0 ≤ ρ x) {c : ℝ}
    (hc : 0 ≤ c) (ℓ ℓ' : X → X → ℝ)
    (hℓ : Continuous fun p : X × X ↦ ℓ p.1 p.2) (hℓs : ∀ x y, ℓ x y = ℓ y x)
    (hℓ' : Continuous fun p : X × X ↦ ℓ' p.1 p.2) (hℓ's : ∀ x y, ℓ' x y = ℓ' y x)
    (k k' : ℕ → X → X → ℝ)
    (hk : ∀ N, Continuous fun p : X × X ↦ k N p.1 p.2) (hks : ∀ N x y, k N x y = k N y x)
    (hk' : ∀ N, Continuous fun p : X × X ↦ k' N p.1 p.2)
    (hk's : ∀ N x y, k' N x y = k' N y x)
    (δ δ' : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hδ' : Tendsto δ' atTop (𝓝 0))
    (hd : ∀ᶠ N in atTop, ∀ x y, |ℓ x y - k N x y| ≤ δ N)
    (hd' : ∀ᶠ N in atTop, ∀ x y, |k' N x y - ℓ' x y| ≤ δ' N)
    (hcmp : ∀ N, cenForm μ ρ (k N) (k N) ≤ c ^ 2 * cenForm μ ρ (k' N) (k' N)) :
    cenForm μ ρ ℓ ℓ ≤ c ^ 2 * cenForm μ ρ ℓ' ℓ' := by
  have hev : ∀ᶠ N in atTop, Real.sqrt (cenForm μ ρ ℓ ℓ) ≤
      c * (Real.sqrt (cenForm μ ρ ℓ' ℓ') + (∫ x, ρ x ∂μ) ^ 2 * |δ' N|) +
        (∫ x, ρ x ∂μ) ^ 2 * |δ N| := by
    filter_upwards [hd, hd'] with N hN hN'
    -- the kernel at `x` from its approximation
    have e1 : (fun x y ↦ k N x y + (ℓ x y - k N x y)) = ℓ := by
      funext x y
      ring
    have a1 := sqrt_cenForm_add_le μ hρ hρ0 (k N) (fun x y ↦ ℓ x y - k N x y) (hk N)
      (hℓ.sub (hk N)) (hks N) (fun x y ↦ by rw [hℓs x y, hks N x y])
    rw [e1] at a1
    have a2 := sqrt_cenForm_le_of_abs_le μ hρ hρ0 (fun x y ↦ ℓ x y - k N x y)
      (hℓ.sub (hk N)) hN
    -- the comparison of the approximations
    have a3 : Real.sqrt (cenForm μ ρ (k N) (k N)) ≤
        c * Real.sqrt (cenForm μ ρ (k' N) (k' N)) := by
      have h := Real.sqrt_le_sqrt (hcmp N)
      rwa [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc] at h
    -- the approximation at `y` from its kernel
    have e2 : (fun x y ↦ ℓ' x y + (k' N x y - ℓ' x y)) = k' N := by
      funext x y
      ring
    have a4 := sqrt_cenForm_add_le μ hρ hρ0 ℓ' (fun x y ↦ k' N x y - ℓ' x y) hℓ'
      ((hk' N).sub hℓ') hℓ's (fun x y ↦ by rw [hk's N x y, hℓ's x y])
    rw [e2] at a4
    have a5 := sqrt_cenForm_le_of_abs_le μ hρ hρ0 (fun x y ↦ k' N x y - ℓ' x y)
      ((hk' N).sub hℓ') hN'
    have a6 : c * Real.sqrt (cenForm μ ρ (k' N) (k' N)) ≤
        c * (Real.sqrt (cenForm μ ρ ℓ' ℓ') + (∫ x, ρ x ∂μ) ^ 2 * |δ' N|) :=
      mul_le_mul_of_nonneg_left (a4.trans (add_le_add le_rfl a5)) hc
    linarith
  have h1 : Tendsto (fun N ↦ |δ N|) atTop (𝓝 0) := by
    have h := hδ.abs
    rwa [abs_zero] at h
  have h1' : Tendsto (fun N ↦ |δ' N|) atTop (𝓝 0) := by
    have h := hδ'.abs
    rwa [abs_zero] at h
  have hlim : Tendsto (fun N ↦ c * (Real.sqrt (cenForm μ ρ ℓ' ℓ') +
      (∫ x, ρ x ∂μ) ^ 2 * |δ' N|) + (∫ x, ρ x ∂μ) ^ 2 * |δ N|) atTop
      (𝓝 (c * (Real.sqrt (cenForm μ ρ ℓ' ℓ') + (∫ x, ρ x ∂μ) ^ 2 * 0) +
        (∫ x, ρ x ∂μ) ^ 2 * 0)) :=
    (((h1'.const_mul _).const_add _).const_mul c).add (h1.const_mul _)
  have e : c * (Real.sqrt (cenForm μ ρ ℓ' ℓ') + (∫ x, ρ x ∂μ) ^ 2 * 0) +
      (∫ x, ρ x ∂μ) ^ 2 * 0 = c * Real.sqrt (cenForm μ ρ ℓ' ℓ') := by ring
  rw [e] at hlim
  have hfin : Real.sqrt (cenForm μ ρ ℓ ℓ) ≤ c * Real.sqrt (cenForm μ ρ ℓ' ℓ') :=
    ge_of_tendsto hlim hev
  have n0 : 0 ≤ cenForm μ ρ ℓ ℓ := cenForm_self_nonneg μ hρ hρ0 ℓ hℓ hℓs
  have n0' : 0 ≤ cenForm μ ρ ℓ' ℓ' := cenForm_self_nonneg μ hρ hρ0 ℓ' hℓ' hℓ's
  calc cenForm μ ρ ℓ ℓ = Real.sqrt (cenForm μ ρ ℓ ℓ) ^ 2 := (Real.sq_sqrt n0).symm
    _ ≤ (c * Real.sqrt (cenForm μ ρ ℓ' ℓ')) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hfin 2
    _ = c ^ 2 * cenForm μ ρ ℓ' ℓ' := by
        rw [mul_pow, Real.sq_sqrt n0']

end

end Aperanton.CentredFormsOfTwoExpansionsOverTheSameFunctions4D
