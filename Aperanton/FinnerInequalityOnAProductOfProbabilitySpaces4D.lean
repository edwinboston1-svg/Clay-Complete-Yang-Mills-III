/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib

/-!
# Finner's inequality on a product of probability spaces

Namespace `Aperanton.FinnerInequalityOnAProductOfProbabilitySpaces4D`.

One probability measure `ν` on `E` at every coordinate of a finite set `ι`, a finite set `C` of
indices `q`, each with a finite set `S q` of coordinates, a measurable function `h q` of the
coordinates of `S q`, and an exponent `p q > 0`.

* `lintegral_prod_rpow_le_of_sum_le_one`: for a probability measure and exponents `r q ≥ 0`
  of sum at most `1`, the integral of the product of `G q ^ r q` is at most the product of
  the `(∫ G q) ^ r q` (Hölder's inequality with the constant `1` as one more factor).
* `lintegral_prod_rpow_le_of_const_off`: the same when the sum of the exponents is at most `1`
  over the indices of a class `A` and `G q` is constant for every index outside `A`.
* `lmarginal_eq_of_agree`: the marginal integral, over the coordinates of `s`, of a function of
  the coordinates of `S` takes one value at two points that agree on `S`.
* `lmarginal_prod_le`: if at every coordinate `i` the sum of `1 / p q` over the indices `q`
  with `i ∈ S q` is at most `1`, then for every set `s` of coordinates the marginal integral
  over `s` of the product of the `h q` is at most the product of the marginal integrals of
  `h q ^ p q` to the powers `1 / p q` (induction on `s`, one coordinate at a time).
* `lintegral_prod_le` (Finner's inequality):
  `∫ ∏ q, h q ≤ ∏ q, (∫ h q ^ p q) ^ (1 / p q)`.
* `abs_integral_prod_le`: for real measurable functions `f q` of the coordinates of `S q`, a
  whole number `m > 0` such that every coordinate lies in at most `m` of the sets `S q`, and
  integrable `|f q| ^ m`:
  `|∫ ∏ q, f q| ≤ ∏ q, (∫ |f q| ^ m) ^ (1 / m)`.
-/

set_option autoImplicit false

namespace Aperanton.FinnerInequalityOnAProductOfProbabilitySpaces4D

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/-! ## Section 1. Hölder's inequality with exponents of sum at most one -/

section Holder

variable {α : Type*} [MeasurableSpace α]

/-- **Hölder's inequality with exponents of sum at most one**, against a probability measure. -/
theorem lintegral_prod_rpow_le_of_sum_le_one (μ : Measure α) [IsProbabilityMeasure μ]
    {Q : Type*} (C : Finset Q) {G : Q → α → ℝ≥0∞} (hG : ∀ q ∈ C, Measurable (G q))
    {r : Q → ℝ} (hr : ∀ q ∈ C, 0 ≤ r q) (hsum : ∑ q ∈ C, r q ≤ 1) :
    ∫⁻ a, ∏ q ∈ C, G q a ^ r q ∂μ ≤ ∏ q ∈ C, (∫⁻ a, G q a ∂μ) ^ r q := by
  have h := ENNReal.lintegral_mul_prod_norm_pow_le C (μ := μ) (g := fun _ ↦ (1 : ℝ≥0∞))
    (f := G) aemeasurable_const (fun q hq ↦ (hG q hq).aemeasurable) (1 - ∑ q ∈ C, r q)
    (by ring) (by linarith) hr
  simpa using h

/-- **Hölder's inequality when the factors outside a class are constant.** The exponents of
    the indices of the class `A` have a sum at most `1`, and `G q` is constant for every index
    outside `A`. -/
theorem lintegral_prod_rpow_le_of_const_off (μ : Measure α) [IsProbabilityMeasure μ]
    {Q : Type*} (C : Finset Q) (A : Q → Prop) [DecidablePred A] {G : Q → α → ℝ≥0∞}
    (hG : ∀ q ∈ C, Measurable (G q)) {r : Q → ℝ} (hr : ∀ q ∈ C, 0 ≤ r q)
    (hsum : ∑ q ∈ C.filter A, r q ≤ 1)
    (hconst : ∀ q ∈ C, ¬ A q → ∀ a b, G q a = G q b) :
    ∫⁻ a, ∏ q ∈ C, G q a ^ r q ∂μ ≤ ∏ q ∈ C, (∫⁻ a, G q a ∂μ) ^ r q := by
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hB : ∀ q ∈ C.filter (fun q ↦ ¬ A q), ∫⁻ a, G q a ∂μ = G q a₀ := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have e : (fun a ↦ G q a) = fun _ ↦ G q a₀ := funext fun a ↦ hconst q hq.1 hq.2 a a₀
    rw [e, lintegral_const, measure_univ, mul_one]
  have hfun : (fun a ↦ ∏ q ∈ C, G q a ^ r q) = fun a ↦
      (∏ q ∈ C.filter A, G q a ^ r q) * ∏ q ∈ C.filter (fun q ↦ ¬ A q), G q a₀ ^ r q := by
    funext a
    rw [← Finset.prod_filter_mul_prod_filter_not C A (fun q ↦ G q a ^ r q)]
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun q hq ↦ ?_)
    rw [Finset.mem_filter] at hq
    rw [hconst q hq.1 hq.2 a a₀]
  have hmeasA : Measurable fun a ↦ ∏ q ∈ C.filter A, G q a ^ r q :=
    Finset.measurable_prod _ fun q hq ↦ (hG q (Finset.mem_filter.mp hq).1).pow_const _
  have hprodB : ∏ q ∈ C.filter (fun q ↦ ¬ A q), (∫⁻ a, G q a ∂μ) ^ r q =
      ∏ q ∈ C.filter (fun q ↦ ¬ A q), G q a₀ ^ r q :=
    Finset.prod_congr rfl fun q hq ↦ by rw [hB q hq]
  rw [hfun, lintegral_mul_const _ hmeasA,
    ← Finset.prod_filter_mul_prod_filter_not C A (fun q ↦ (∫⁻ a, G q a ∂μ) ^ r q), hprodB]
  gcongr
  exact lintegral_prod_rpow_le_of_sum_le_one μ (C.filter A)
    (fun q hq ↦ hG q (Finset.mem_filter.mp hq).1)
    (fun q hq ↦ hr q (Finset.mem_filter.mp hq).1) hsum

end Holder

/-! ## Section 2. Finner's inequality -/

section Finner

variable {ι : Type*} [DecidableEq ι] {E : Type*} [MeasurableSpace E]

/-- The marginal integral over the coordinates of `s` of a function of the coordinates of `S`
    takes one value at two points that agree on `S`. -/
theorem lmarginal_eq_of_agree (ν : Measure E) (s S : Finset ι) {f : (ι → E) → ℝ≥0∞}
    (hf : ∀ x y : ι → E, (∀ i ∈ S, x i = y i) → f x = f y) {x y : ι → E}
    (hxy : ∀ i ∈ S, x i = y i) :
    lmarginal (fun _ : ι ↦ ν) s f x = lmarginal (fun _ : ι ↦ ν) s f y := by
  unfold lmarginal
  refine lintegral_congr fun z ↦ hf _ _ fun i hi ↦ ?_
  by_cases h : i ∈ s
  · simp [Function.updateFinset, h]
  · simp [Function.updateFinset, h, hxy i hi]

/-- **FINNER'S INEQUALITY FOR THE MARGINAL INTEGRALS.** If at every coordinate `i` the sum of
    `1 / p q` over the indices `q` with `i ∈ S q` is at most `1`, then for every set `s` of
    coordinates the marginal integral over `s` of the product of the `h q` is at most the
    product of the marginal integrals of `h q ^ p q` to the powers `1 / p q`. -/
theorem lmarginal_prod_le (ν : Measure E) [IsProbabilityMeasure ν] {Q : Type*}
    (C : Finset Q) (S : Q → Finset ι) {h : Q → (ι → E) → ℝ≥0∞}
    (hmeas : ∀ q ∈ C, Measurable (h q))
    (hdep : ∀ q ∈ C, ∀ x y : ι → E, (∀ i ∈ S q, x i = y i) → h q x = h q y)
    {p : Q → ℝ} (hp : ∀ q ∈ C, 0 < p q)
    (hcov : ∀ i : ι, ∑ q ∈ C.filter (fun q ↦ i ∈ S q), 1 / p q ≤ 1)
    (s : Finset ι) (x : ι → E) :
    lmarginal (fun _ : ι ↦ ν) s (fun y ↦ ∏ q ∈ C, h q y) x ≤
      ∏ q ∈ C, (lmarginal (fun _ : ι ↦ ν) s (fun y ↦ h q y ^ p q) x) ^ (1 / p q) := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [lmarginal_empty]
    refine le_of_eq (Finset.prod_congr rfl fun q hq ↦ ?_)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (hp q hq).ne', ENNReal.rpow_one]
  | insert i s hi ih =>
    have hF : Measurable fun y : ι → E ↦ ∏ q ∈ C, h q y := Finset.measurable_prod C hmeas
    have hHq : ∀ q ∈ C, Measurable fun y : ι → E ↦ h q y ^ p q := fun q hq ↦
      (hmeas q hq).pow_const _
    rw [lmarginal_insert _ hF hi]
    calc ∫⁻ xᵢ, lmarginal (fun _ : ι ↦ ν) s (fun y ↦ ∏ q ∈ C, h q y)
            (Function.update x i xᵢ) ∂ν
        ≤ ∫⁻ xᵢ, ∏ q ∈ C, (lmarginal (fun _ : ι ↦ ν) s (fun y ↦ h q y ^ p q)
            (Function.update x i xᵢ)) ^ (1 / p q) ∂ν :=
          lintegral_mono fun xᵢ ↦ ih (Function.update x i xᵢ)
      _ ≤ ∏ q ∈ C, (∫⁻ xᵢ, lmarginal (fun _ : ι ↦ ν) s (fun y ↦ h q y ^ p q)
            (Function.update x i xᵢ) ∂ν) ^ (1 / p q) := by
          refine lintegral_prod_rpow_le_of_const_off ν C (fun q ↦ i ∈ S q)
            (G := fun q xᵢ ↦ lmarginal (fun _ : ι ↦ ν) s (fun y ↦ h q y ^ p q)
              (Function.update x i xᵢ)) (r := fun q ↦ 1 / p q)
            (fun q hq ↦ ?_) (fun q hq ↦ ?_) (hcov i) fun q hq hiq a b ↦ ?_
          · exact ((hHq q hq).lmarginal (fun _ : ι ↦ ν)).comp (measurable_update x)
          · exact one_div_nonneg.mpr (hp q hq).le
          · refine lmarginal_eq_of_agree ν s (S q)
              (fun y z hyz ↦ congrArg (· ^ p q) (hdep q hq y z hyz)) fun j hj ↦ ?_
            have hji : j ≠ i := fun e ↦ hiq (e ▸ hj)
            rw [Function.update_of_ne hji, Function.update_of_ne hji]
      _ = ∏ q ∈ C, (lmarginal (fun _ : ι ↦ ν) (insert i s) (fun y ↦ h q y ^ p q) x) ^
            (1 / p q) :=
          Finset.prod_congr rfl fun q hq ↦ by rw [lmarginal_insert _ (hHq q hq) hi]

/-- **FINNER'S INEQUALITY.** One probability measure at every coordinate of a finite set,
    measurable functions `h q` of the coordinates of `S q`, exponents `p q > 0` such that at
    every coordinate `i` the sum of `1 / p q` over the indices with `i ∈ S q` is at most `1`:
    `∫ ∏ q, h q ≤ ∏ q, (∫ h q ^ p q) ^ (1 / p q)`. -/
theorem lintegral_prod_le [Fintype ι] (ν : Measure E) [IsProbabilityMeasure ν] {Q : Type*}
    (C : Finset Q) (S : Q → Finset ι) {h : Q → (ι → E) → ℝ≥0∞}
    (hmeas : ∀ q ∈ C, Measurable (h q))
    (hdep : ∀ q ∈ C, ∀ x y : ι → E, (∀ i ∈ S q, x i = y i) → h q x = h q y)
    {p : Q → ℝ} (hp : ∀ q ∈ C, 0 < p q)
    (hcov : ∀ i : ι, ∑ q ∈ C.filter (fun q ↦ i ∈ S q), 1 / p q ≤ 1) :
    ∫⁻ x, ∏ q ∈ C, h q x ∂(Measure.pi fun _ : ι ↦ ν) ≤
      ∏ q ∈ C, (∫⁻ x, h q x ^ p q ∂(Measure.pi fun _ : ι ↦ ν)) ^ (1 / p q) := by
  obtain ⟨e₀⟩ := nonempty_of_isProbabilityMeasure ν
  have key := lmarginal_prod_le ν C S hmeas hdep hp hcov Finset.univ (fun _ ↦ e₀)
  simp only [lmarginal_univ] at key
  exact key

/-- **FINNER'S INEQUALITY FOR REAL FUNCTIONS, WITH ONE EXPONENT.** Real measurable functions
    `f q` of the coordinates of `S q`, a whole number `m > 0` such that every coordinate lies
    in at most `m` of the sets `S q`, and integrable `|f q| ^ m`:
    `|∫ ∏ q, f q| ≤ ∏ q, (∫ |f q| ^ m) ^ (1 / m)`. -/
theorem abs_integral_prod_le [Fintype ι] (ν : Measure E) [IsProbabilityMeasure ν] {Q : Type*}
    (C : Finset Q) (S : Q → Finset ι) {f : Q → (ι → E) → ℝ}
    (hmeas : ∀ q ∈ C, Measurable (f q))
    (hdep : ∀ q ∈ C, ∀ x y : ι → E, (∀ i ∈ S q, x i = y i) → f q x = f q y)
    {m : ℕ} (hm : 0 < m) (hcov : ∀ i : ι, (C.filter (fun q ↦ i ∈ S q)).card ≤ m)
    (hint : ∀ q ∈ C, Integrable (fun x ↦ |f q x| ^ m) (Measure.pi fun _ : ι ↦ ν)) :
    |∫ x, ∏ q ∈ C, f q x ∂(Measure.pi fun _ : ι ↦ ν)| ≤
      ∏ q ∈ C, (∫ x, |f q x| ^ m ∂(Measure.pi fun _ : ι ↦ ν)) ^ ((1 : ℝ) / m) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcov' : ∀ i : ι, ∑ _q ∈ C.filter (fun q ↦ i ∈ S q), 1 / (m : ℝ) ≤ 1 := by
    intro i
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_one hmR]
    exact_mod_cast hcov i
  have hfinner := lintegral_prod_le ν C S (h := fun q x ↦ ENNReal.ofReal |f q x|)
    (fun q hq ↦ (continuous_abs.measurable.comp (hmeas q hq)).ennreal_ofReal)
    (fun q hq x y hxy ↦ by rw [hdep q hq x y hxy])
    (p := fun _ ↦ (m : ℝ)) (fun _ _ ↦ hmR) hcov'
  have hI0 : ∀ q, 0 ≤ ∫ x, |f q x| ^ m ∂(Measure.pi fun _ : ι ↦ ν) := fun q ↦
    integral_nonneg fun x ↦ pow_nonneg (abs_nonneg _) m
  have hconv : ∀ q ∈ C,
      ∫⁻ x, ENNReal.ofReal |f q x| ^ (m : ℝ) ∂(Measure.pi fun _ : ι ↦ ν) =
        ENNReal.ofReal (∫ x, |f q x| ^ m ∂(Measure.pi fun _ : ι ↦ ν)) := by
    intro q hq
    rw [ofReal_integral_eq_lintegral_ofReal (hint q hq)
      (Filter.Eventually.of_forall fun x ↦ pow_nonneg (abs_nonneg _) m)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hmR.le, Real.rpow_natCast]
  have hstep1 : |∫ x, ∏ q ∈ C, f q x ∂(Measure.pi fun _ : ι ↦ ν)| ≤
      (∫⁻ x, ∏ q ∈ C, ENNReal.ofReal |f q x| ∂(Measure.pi fun _ : ι ↦ ν)).toReal := by
    have h1 := norm_integral_le_lintegral_norm (μ := Measure.pi fun _ : ι ↦ ν)
      (fun x ↦ ∏ q ∈ C, f q x)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans (le_of_eq (congrArg ENNReal.toReal (lintegral_congr fun x ↦ ?_)))
    simp only [Real.norm_eq_abs, Finset.abs_prod]
    exact ENNReal.ofReal_prod_of_nonneg fun q _ ↦ abs_nonneg _
  have hne : ∏ q ∈ C, (∫⁻ x, ENNReal.ofReal |f q x| ^ (m : ℝ)
      ∂(Measure.pi fun _ : ι ↦ ν)) ^ (1 / (m : ℝ)) ≠ ⊤ := by
    refine WithTop.prod_ne_top fun q hq ↦ ?_
    rw [hconv q hq]
    exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hmR.le) ENNReal.ofReal_ne_top
  refine hstep1.trans ((ENNReal.toReal_mono hne hfinner).trans (le_of_eq ?_))
  rw [ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  rw [hconv q hq, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (hI0 q)]

end Finner

end

end Aperanton.FinnerInequalityOnAProductOfProbabilitySpaces4D
