/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LastColdCouplingShadowsTheInverseFlowOfTheEntryBox4D
import Aperanton.SlopeChainRuleUnderAMatchingAlongTheCouplingFlow4D

/-!
# An inverse step with one derivative gives the flow bounds of the shadowing
(`Aperanton.InverseStepWithOneDerivativeGivesTheFlowBoundsOfTheShadowing4D`, `ISD1` to `ISD6`)

The shadowing (root 1146) asks of the iterates of the inverse step `R` that they be bi-Lipschitz
on the half-line above the threshold with constants free of the depth, and onto. Here those are
derived from a one-step law with one derivative: above a threshold `X > 0` the step raises every
coupling by at least `c > 0` and its derivative is within `C / y ^ 2` of `1`. The orbit of a
coupling then rises linearly, the sum of `1 / y_j ^ 2` along it telescopes below
`1 / X ^ 2 + 1 / (c X)` at every depth, and the derivative of the `k`-fold step is a product of
factors whose distances from `1` add up to at most `Σ₀ = C (1 / X ^ 2 + 1 / (c X))`.

## What it binds

`hasDerivAt_iterate_prod`, `abs_prod_le_exp_sum`, `one_sub_sum_le_prod` of root 1134;
`iterate_ge_of_step`, `unboundedCold_of_entry_box_and_matching`,
`slope_and_window_at_every_rung_of_entry_box` of root 1146.

## What it proves

1. **`ISD1` (`sum_inv_sq_le_of_steps`).** For a sequence with `a ≤ y 0`, `a > 0` and steps
   `y j + c ≤ y (j + 1)`, `c > 0`: `∑ j < k, 1 / y j ^ 2 ≤ 1 / a ^ 2 + 1 / (c a)` at every `k`.
2. **`ISD2` (`iterate_deriv_bounds_of_step`).** The `k`-fold step has at every `ξ ≥ X` a
   derivative between `1 - Σ₀` and `exp Σ₀`.
3. **`ISD3` (`iterate_biLipschitz_of_step`).** For `X ≤ x' ≤ x` and every `k`:
   `(1 - Σ₀) (x - x') ≤ R^[k] x - R^[k] x' ≤ exp Σ₀ (x - x')`.
4. **`ISD4` (`iterate_surj_of_step`).** Every `β ≥ R^[k] X` is `R^[k] x` for some `x ≥ X`.
5. **`ISD5` (`unboundedCold_of_entry_box_and_step_with_one_derivative`).** Unbounded cold from
   the entry box, the matching above the threshold, and the one-step law.
6. **`ISD6` (`slope_and_window_at_every_rung_of_entry_box_and_step`).** The slope clause and the
   window clause at every rung with the constants `(κ₀ - E) / exp Σ₀`, `(1 - Σ₀)(w₀ - t)` and
   `2 exp Σ₀ t`.

## Its strength

`ISD1` to `ISD4` are statements on real functions with no hypothesis beyond the ones named.
`ISD5`, `ISD6` take the entry box, the matching and the one-step law as hypotheses; none of the
three is derived here. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.InverseStepWithOneDerivativeGivesTheFlowBoundsOfTheShadowing4D

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.LastColdCouplingShadowsTheInverseFlowOfTheEntryBox4D
open Aperanton.SlopeChainRuleUnderAMatchingAlongTheCouplingFlow4D

noncomputable section

/-! ## Section 1. The telescoping sum -/

/-- **`ISD1` (`sum_inv_sq_le_of_steps`).** Along a sequence that starts at or above `a > 0` and
    rises by at least `c > 0` at every step, the sum of the inverse squares is at most
    `1 / a ^ 2 + 1 / (c a)` at every length. -/
theorem sum_inv_sq_le_of_steps {y : ℕ → ℝ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h0 : a ≤ y 0) (hstep : ∀ j, y j + c ≤ y (j + 1)) :
    ∀ k, ∑ j ∈ Finset.range k, 1 / y j ^ 2 ≤ 1 / a ^ 2 + 1 / (c * a) := by
  have hy : ∀ j, a ≤ y j := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih => linarith [hstep j]
  have hypos : ∀ j, 0 < y j := fun j ↦ lt_of_lt_of_le ha (hy j)
  have hone : ∀ j, c / y (j + 1) ^ 2 ≤ 1 / y j - 1 / y (j + 1) := by
    intro j
    have hu := hypos j
    have hv := hypos (j + 1)
    have hs := hstep j
    rw [div_sub_div _ _ hu.ne' hv.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hc.le hv.le) (by linarith : (0 : ℝ) ≤ y (j + 1) - y j),
      mul_nonneg (by linarith : (0 : ℝ) ≤ y (j + 1) - y j - c) (pow_nonneg hv.le 2)]
  have hinv : ∀ k, c * ∑ j ∈ Finset.range (k + 1), 1 / y j ^ 2 ≤
      c / y 0 ^ 2 + (1 / y 0 - 1 / y k) := by
    intro k
    induction k with
    | zero => simp only [zero_add, Finset.sum_range_one, mul_one_div, sub_self, add_zero, le_refl]
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, mul_one_div]
      linarith [hone k]
  have hbase : c / y 0 ^ 2 + 1 / y 0 ≤ c * (1 / a ^ 2 + 1 / (c * a)) := by
    have h1 : c / y 0 ^ 2 ≤ c / a ^ 2 :=
      div_le_div_of_nonneg_left hc.le (by positivity) (pow_le_pow_left₀ ha.le h0 2)
    have h2 : 1 / y 0 ≤ 1 / a := one_div_le_one_div_of_le ha h0
    have h3 : c * (1 / a ^ 2 + 1 / (c * a)) = c / a ^ 2 + 1 / a := by
      field_simp
    rw [h3]
    linarith
  intro k
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have h1 := hinv n
    have h2 : 0 < 1 / y n := one_div_pos.mpr (hypos n)
    exact le_of_mul_le_mul_left (by linarith) hc

/-! ## Section 2. The iterates of the step -/

/-- **`ISD2` (`iterate_deriv_bounds_of_step`).** The derivative of the `k`-fold step at every
    point above the threshold lies between `1 - Σ₀` and `exp Σ₀`,
    `Σ₀ = C (1 / X ^ 2 + 1 / (c X))`. -/
theorem iterate_deriv_bounds_of_step {R R' : ℝ → ℝ} {X c C : ℝ}
    (hX : 0 < X) (hc : 0 < c) (hC : 0 ≤ C)
    (hstep : ∀ y, X ≤ y → y + c ≤ R y)
    (hderiv : ∀ y, X ≤ y → HasDerivAt R (R' y) y)
    (hR' : ∀ y, X ≤ y → |R' y - 1| ≤ C / y ^ 2)
    (hsmall : C / X ^ 2 ≤ 1) (k : ℕ) {ξ : ℝ} (hξ : X ≤ ξ) :
    ∃ D : ℝ, HasDerivAt (R^[k]) D ξ ∧ 1 - C * (1 / X ^ 2 + 1 / (c * X)) ≤ D ∧
      D ≤ Real.exp (C * (1 / X ^ 2 + 1 / (c * X))) := by
  have horb : ∀ j : ℕ, X ≤ R^[j] ξ := fun j ↦ by
    have h := iterate_ge_of_step hc.le hstep j ξ hξ
    have : 0 ≤ c * (j : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg j)
    linarith
  have hstep' : ∀ j : ℕ, R^[j] ξ + c ≤ R^[j + 1] ξ := fun j ↦ by
    rw [Function.iterate_succ_apply']
    exact hstep _ (horb j)
  have hsum := sum_inv_sq_le_of_steps (y := fun j ↦ R^[j] ξ) hX hc (by simpa using hξ) hstep' k
  have hε : ∀ j ∈ Finset.range k, |R' (R^[j] ξ) - 1| ≤ C / (R^[j] ξ) ^ 2 :=
    fun j _ ↦ hR' _ (horb j)
  have hε0 : ∀ j ∈ Finset.range k, 0 ≤ C / (R^[j] ξ) ^ 2 := fun j _ ↦ by positivity
  have hε1 : ∀ j ∈ Finset.range k, C / (R^[j] ξ) ^ 2 ≤ 1 := fun j _ ↦
    (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ hX.le (horb j) 2)).trans
      hsmall
  have hSig : ∑ j ∈ Finset.range k, C / (R^[j] ξ) ^ 2 ≤ C * (1 / X ^ 2 + 1 / (c * X)) := by
    have h1 : ∑ j ∈ Finset.range k, C / (R^[j] ξ) ^ 2 =
        C * ∑ j ∈ Finset.range k, 1 / (R^[j] ξ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_one_div]
    rw [h1]
    exact mul_le_mul_of_nonneg_left hsum hC
  refine ⟨∏ j ∈ Finset.range k, R' (R^[j] ξ),
    hasDerivAt_iterate_prod ξ k (fun j _ ↦ hderiv _ (horb j)), ?_, ?_⟩
  · exact le_trans (by linarith) (one_sub_sum_le_prod _ _ _ hε0 hε1 hε)
  · exact (le_abs_self _).trans ((abs_prod_le_exp_sum _ _ _ hε).trans (Real.exp_le_exp.mpr hSig))

/-- **`ISD3` (`iterate_biLipschitz_of_step`).** The iterates of the step are bi-Lipschitz above
    the threshold with constants free of the depth. -/
theorem iterate_biLipschitz_of_step {R R' : ℝ → ℝ} {X c C : ℝ}
    (hX : 0 < X) (hc : 0 < c) (hC : 0 ≤ C)
    (hstep : ∀ y, X ≤ y → y + c ≤ R y)
    (hderiv : ∀ y, X ≤ y → HasDerivAt R (R' y) y)
    (hR' : ∀ y, X ≤ y → |R' y - 1| ≤ C / y ^ 2)
    (hsmall : C / X ^ 2 ≤ 1) :
    ∀ (k : ℕ) (x' x : ℝ), X ≤ x' → x' ≤ x →
      (1 - C * (1 / X ^ 2 + 1 / (c * X))) * (x - x') ≤ R^[k] x - R^[k] x' ∧
        R^[k] x - R^[k] x' ≤ Real.exp (C * (1 / X ^ 2 + 1 / (c * X))) * (x - x') := by
  intro k x' x hx' hxx
  have hmem : ∀ ξ ∈ Set.Icc x' x, X ≤ ξ := fun ξ hξ ↦ hx'.trans hξ.1
  have hD : ∀ ξ ∈ Set.Icc x' x, ∃ D : ℝ, HasDerivAt (R^[k]) D ξ ∧
      1 - C * (1 / X ^ 2 + 1 / (c * X)) ≤ D ∧
        D ≤ Real.exp (C * (1 / X ^ 2 + 1 / (c * X))) := fun ξ hξ ↦
    iterate_deriv_bounds_of_step hX hc hC hstep hderiv hR' hsmall k (hmem ξ hξ)
  have hcont : ContinuousOn (R^[k]) (Set.Icc x' x) := fun ξ hξ ↦ by
    obtain ⟨D, hD1, -, -⟩ := hD ξ hξ
    exact hD1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (R^[k]) (interior (Set.Icc x' x)) := fun ξ hξ ↦ by
    obtain ⟨D, hD1, -, -⟩ := hD ξ (interior_subset hξ)
    exact hD1.differentiableAt.differentiableWithinAt
  constructor
  · refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc x' x) hcont hdiff
      (fun ξ hξ ↦ ?_) x' (Set.left_mem_Icc.mpr hxx) x (Set.right_mem_Icc.mpr hxx) hxx
    obtain ⟨D, hD1, hD2, -⟩ := hD ξ (interior_subset hξ)
    rw [hD1.deriv]
    exact hD2
  · refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc x' x) hcont hdiff
      (fun ξ hξ ↦ ?_) x' (Set.left_mem_Icc.mpr hxx) x (Set.right_mem_Icc.mpr hxx) hxx
    obtain ⟨D, hD1, -, hD3⟩ := hD ξ (interior_subset hξ)
    rw [hD1.deriv]
    exact hD3

/-- **`ISD4` (`iterate_surj_of_step`).** Every coupling at or above `R^[k] X` is the `k`-fold
    step of a coupling at or above `X`. -/
theorem iterate_surj_of_step {R R' : ℝ → ℝ} {X c : ℝ} (hc : 0 < c)
    (hstep : ∀ y, X ≤ y → y + c ≤ R y)
    (hderiv : ∀ y, X ≤ y → HasDerivAt R (R' y) y) :
    ∀ (k : ℕ) (β : ℝ), R^[k] X ≤ β → ∃ x, X ≤ x ∧ R^[k] x = β := by
  intro k β hβ
  have horb : ∀ (ξ : ℝ), X ≤ ξ → ∀ j : ℕ, X ≤ R^[j] ξ := fun ξ hξ j ↦ by
    have h := iterate_ge_of_step hc.le hstep j ξ hξ
    have : 0 ≤ c * (j : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg j)
    linarith
  have hcont : ContinuousOn (R^[k]) (Set.Icc X (max X β)) := fun ξ hξ ↦
    (hasDerivAt_iterate_prod (S := R) (S' := R') ξ k
      (fun j _ ↦ hderiv _ (horb ξ hξ.1 j))).continuousAt.continuousWithinAt
  have htop : β ≤ R^[k] (max X β) := by
    have h := iterate_ge_of_step hc.le hstep k (max X β) (le_max_left X β)
    have : 0 ≤ c * (k : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg k)
    linarith [le_max_right X β]
  obtain ⟨x, hx, hxβ⟩ := intermediate_value_Icc (le_max_left X β) hcont ⟨hβ, htop⟩
  exact ⟨x, hx.1, hxβ⟩

/-! ## Section 3. The swap defect -/

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`ISD5` (`unboundedCold_of_entry_box_and_step_with_one_derivative`).** UNBOUNDED COLD FROM THE
    ENTRY BOX, THE MATCHING ABOVE THE THRESHOLD AND THE ONE-STEP LAW. -/
theorem unboundedCold_of_entry_box_and_step_with_one_derivative
    (L : IsCompactConnectedSimpleLieGroup G) {M₁ : ℕ} (hM₁ : 0 < M₁) {R R' : ℝ → ℝ}
    {X w₀ κ₀ η₀ t Δ c C : ℝ} {δ : ℕ → ℝ}
    (hXpos : 0 < X) (hc : 0 < c) (hC : 0 ≤ C)
    (hstep : ∀ y, X ≤ y → y + c ≤ R y)
    (hderiv : ∀ y, X ≤ y → HasDerivAt R (R' y) y)
    (hR' : ∀ y, X ≤ y → |R' y - 1| ≤ C / y ^ 2)
    (hsmall : C / X ^ 2 ≤ 1) (hSig : C * (1 / X ^ 2 + 1 / (c * X)) < 1)
    (hX : X ≤ lastColdOf G L M₁ - w₀) (ht0 : 0 ≤ t) (ht : t ≤ w₀) (hκ₀ : 0 < κ₀)
    (hslope0 : ∀ x' x, lastColdOf G L M₁ - w₀ ≤ x' → x' ≤ x → x ≤ lastColdOf G L M₁ + w₀ →
      κ₀ * (x - x') ≤ swapDefect4D G L.carrier.wilsonPlaq x M₁ -
        swapDefect4D G L.carrier.wilsonPlaq x' M₁)
    (hmargin0 : ∀ x, lastColdOf G L M₁ + w₀ ≤ x →
      1 / 80 + η₀ ≤ swapDefect4D G L.carrier.wilsonPlaq x M₁)
    (hmatch : ∀ k x, X ≤ x →
      |swapDefect4D G L.carrier.wilsonPlaq (R^[k + 1] x) (2 ^ (k + 1) * M₁) -
        swapDefect4D G L.carrier.wilsonPlaq (R^[k] x) (2 ^ k * M₁)| ≤ δ k)
    (hΔ : ∀ k, ∑ j ∈ Finset.range k, δ j ≤ Δ) (hΔκ : Δ < κ₀ * t) (hΔη : Δ < η₀) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hbi := iterate_biLipschitz_of_step hXpos hc hC hstep hderiv hR' hsmall
  have hstrict : ∀ k x' x, X ≤ x' → x' < x → R^[k] x' < R^[k] x := fun k x' x hx' hlt ↦ by
    have h := (hbi k x' x hx' hlt.le).1
    have hpos : 0 < (1 - C * (1 / X ^ 2 + 1 / (c * X))) * (x - x') :=
      mul_pos (by linarith) (sub_pos.mpr hlt)
    linarith
  exact unboundedCold_of_entry_box_and_matching G L hM₁ hc hstep hstrict
    (iterate_surj_of_step hc hstep hderiv) hX ht0 ht hκ₀ hslope0 hmargin0 hmatch hΔ hΔκ hΔη

/-- **`ISD6` (`slope_and_window_at_every_rung_of_entry_box_and_step`).** THE SLOPE CLAUSE AND THE
    WINDOW CLAUSE AT EVERY RUNG, with constants read from the one-step law. -/
theorem slope_and_window_at_every_rung_of_entry_box_and_step
    (L : IsCompactConnectedSimpleLieGroup G) {M₁ : ℕ} (hM₁ : 0 < M₁) {R R' S : ℝ → ℝ}
    {X w₀ κ₀ η₀ t Δ E c C : ℝ} {δ ε : ℕ → ℝ}
    (hXpos : 0 < X) (hc : 0 < c) (hC : 0 ≤ C)
    (hstep : ∀ y, X ≤ y → y + c ≤ R y)
    (hderiv : ∀ y, X ≤ y → HasDerivAt R (R' y) y)
    (hR' : ∀ y, X ≤ y → |R' y - 1| ≤ C / y ^ 2)
    (hsmall : C / X ^ 2 ≤ 1) (hSig : C * (1 / X ^ 2 + 1 / (c * X)) < 1)
    (hSR : ∀ k x, X ≤ x → S (R^[k + 1] x) = R^[k] x)
    (hX : X ≤ lastColdOf G L M₁ - w₀) (ht0 : 0 ≤ t) (ht : t ≤ w₀) (hκ₀ : 0 < κ₀)
    (hslope0 : ∀ x' x, lastColdOf G L M₁ - w₀ ≤ x' → x' ≤ x → x ≤ lastColdOf G L M₁ + w₀ →
      κ₀ * (x - x') ≤ swapDefect4D G L.carrier.wilsonPlaq x M₁ -
        swapDefect4D G L.carrier.wilsonPlaq x' M₁)
    (hmargin0 : ∀ x, lastColdOf G L M₁ + w₀ ≤ x →
      1 / 80 + η₀ ≤ swapDefect4D G L.carrier.wilsonPlaq x M₁)
    (hmatch : ∀ k x, X ≤ x →
      |swapDefect4D G L.carrier.wilsonPlaq (R^[k + 1] x) (2 ^ (k + 1) * M₁) -
        swapDefect4D G L.carrier.wilsonPlaq (R^[k] x) (2 ^ k * M₁)| ≤ δ k)
    (hΔ : ∀ k, ∑ j ∈ Finset.range k, δ j ≤ Δ) (hΔκ : Δ < κ₀ * t) (hΔη : Δ < η₀)
    (hlip : ∀ k x' x, X ≤ x' → x' ≤ x →
      |(swapDefect4D G L.carrier.wilsonPlaq (R^[k + 1] x) (2 ^ (k + 1) * M₁) -
          swapDefect4D G L.carrier.wilsonPlaq (R^[k] x) (2 ^ k * M₁)) -
        (swapDefect4D G L.carrier.wilsonPlaq (R^[k + 1] x') (2 ^ (k + 1) * M₁) -
          swapDefect4D G L.carrier.wilsonPlaq (R^[k] x') (2 ^ k * M₁))| ≤ ε k * (x - x'))
    (hE : ∀ k, ∑ j ∈ Finset.range k, ε j ≤ E) (hEκ : E ≤ κ₀) :
    (∀ (k : ℕ) (β β' : ℝ),
      |β - lastColdOf G L (2 ^ k * M₁)| ≤ (1 - C * (1 / X ^ 2 + 1 / (c * X))) * (w₀ - t) →
      |β' - lastColdOf G L (2 ^ k * M₁)| ≤ (1 - C * (1 / X ^ 2 + 1 / (c * X))) * (w₀ - t) →
      (κ₀ - E) / Real.exp (C * (1 / X ^ 2 + 1 / (c * X))) * |β - β'| ≤
        |swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M₁) -
          swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ k * M₁)|) ∧
    (∀ k : ℕ, |S (lastColdOf G L (2 ^ (k + 1) * M₁)) - lastColdOf G L (2 ^ k * M₁)| ≤
      Real.exp (C * (1 / X ^ 2 + 1 / (c * X))) * (2 * t)) := by
  have hbi := iterate_biLipschitz_of_step hXpos hc hC hstep hderiv hR' hsmall
  exact slope_and_window_at_every_rung_of_entry_box G L hM₁ (by linarith) (Real.exp_pos _)
    (fun k x' x hx' hxx ↦ (hbi k x' x hx' hxx).1) (fun k x' x hx' hxx ↦ (hbi k x' x hx' hxx).2)
    (iterate_surj_of_step hc hstep hderiv) hSR hX ht0 ht hκ₀ hslope0 hmargin0 hmatch hΔ hΔκ hΔη
    hlip hE hEκ

end

end Aperanton.InverseStepWithOneDerivativeGivesTheFlowBoundsOfTheShadowing4D
