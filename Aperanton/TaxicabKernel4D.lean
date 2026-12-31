/-
  Aperanton/TaxicabKernel4D.lean -- THE KERNEL `exp (-(|x 0| + |x 1| + |x 2| + |x 3|))` ON `ℝ⁴`
  (lane B5 of 2026-11-15, statements 1 and 2 of its list of seven).

  `K x y = Real.exp (-(∑ μ, |x μ - y μ|))` on `Fin 4 → ℝ`.

  PROVED, with no hypothesis:
   1. `K_posDef`: `K` is a positive definite kernel: for every finite family of points and real
      coefficients the quadratic form `∑ i, ∑ j, c i * c j * K (x i) (x j)` is nonnegative.
   2. `K_translate`, `K_signedPerm`: `K` is invariant under every translation and under every
      signed permutation of the axes (`signedPerm π ε`, `π` a permutation of `Fin 4`, `ε` a sign
      on every axis).  Also `K_reflect`: `K` is invariant under the reflection through every
      coordinate hyperplane `x ν = c`.

  NOT IN THIS MODULE, AND NOT PROVED: statements 3 to 7 of the lane's list (reflection positivity
  of the kernel, the Gaussian datum, its symmetries and its gap, the absence of the rotations,
  the energy of the one-particle states).

  The method (W = 0): `exp (-|a - b|) = ∫ u, feat a u * feat b u` with
  `feat a u = exp (u / 2 - a)` on `u ≤ 2 a`; a kernel multiplied by `exp (-|t i - t j|)` stays
  positive semidefinite (`absorb_axis`); one axis is absorbed at a time (`axes_posDef`).

  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.TaxicabKernel4D

open MeasureTheory Set

noncomputable section

/-! ## Part 1. One axis: the feature integral of `exp (-|a - b|)` -/

/-- The feature of the point `a` of the line: `u ↦ exp (u / 2 - a)` on `u ≤ 2 a`, zero
elsewhere. -/
def feat (a u : ℝ) : ℝ := (Iic (2 * a)).indicator (fun v : ℝ ↦ Real.exp (v / 2 - a)) u

lemma feat_mul (a b u : ℝ) :
    feat a u * feat b u =
      (Iic (2 * min a b)).indicator (fun v : ℝ ↦ Real.exp (-(a + b)) * Real.exp v) u := by
  unfold feat
  simp only [Set.indicator_apply, Set.mem_Iic]
  by_cases h : u ≤ 2 * min a b
  · have ha : u ≤ 2 * a := h.trans (by have := min_le_left a b; linarith)
    have hb : u ≤ 2 * b := h.trans (by have := min_le_right a b; linarith)
    simp only [ha, hb, h, ↓reduceIte]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  · simp only [h, ↓reduceIte]
    rcases le_total a b with hab | hab
    · have h' : ¬ u ≤ 2 * a := by rwa [min_eq_left hab] at h
      simp only [h', ↓reduceIte, zero_mul]
    · have h' : ¬ u ≤ 2 * b := by rwa [min_eq_right hab] at h
      simp only [h', ↓reduceIte, mul_zero]

lemma feat_mul_fun (a b : ℝ) :
    (fun u : ℝ ↦ feat a u * feat b u) =
      (Iic (2 * min a b)).indicator (fun v : ℝ ↦ Real.exp (-(a + b)) * Real.exp v) := by
  funext u
  exact feat_mul a b u

lemma integrable_feat_mul (a b : ℝ) : Integrable (fun u : ℝ ↦ feat a u * feat b u) := by
  rw [feat_mul_fun]
  exact IntegrableOn.integrable_indicator
    (Integrable.const_mul (integrableOn_exp_Iic (2 * min a b)) (Real.exp (-(a + b))))
    measurableSet_Iic

/-- **THE FEATURE INTEGRAL**: `exp (-|a - b|)` is the inner product of the features. -/
lemma integral_feat_mul (a b : ℝ) : ∫ u : ℝ, feat a u * feat b u = Real.exp (-|a - b|) := by
  rw [feat_mul_fun, integral_indicator measurableSet_Iic, integral_const_mul, integral_exp_Iic,
    ← Real.exp_add]
  congr 1
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right hab, abs_of_nonneg (by linarith)]
    ring

/-- **ONE AXIS ABSORBED**: if `B` is a positive semidefinite kernel on a family, so is
`exp (-|t i - t j|) * B i j`, for every real function `t` on the family. -/
theorem absorb_axis {ι : Type*} (s : Finset ι) (B : ι → ι → ℝ)
    (hB : ∀ d : ι → ℝ, 0 ≤ ∑ i ∈ s, ∑ j ∈ s, d i * d j * B i j) (t : ι → ℝ) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * (Real.exp (-|t i - t j|) * B i j) := by
  have hfun : ∀ i j, (fun u : ℝ ↦ (c i * feat (t i) u) * (c j * feat (t j) u) * B i j) =
      fun u : ℝ ↦ (c i * c j * B i j) * (feat (t i) u * feat (t j) u) := by
    intro i j
    funext u
    ring
  have hint : ∀ i j,
      Integrable (fun u : ℝ ↦ (c i * feat (t i) u) * (c j * feat (t j) u) * B i j) := by
    intro i j
    rw [hfun]
    exact (integrable_feat_mul _ _).const_mul _
  have key : ∀ i j, ∫ u : ℝ, (c i * feat (t i) u) * (c j * feat (t j) u) * B i j =
      c i * c j * (Real.exp (-|t i - t j|) * B i j) := by
    intro i j
    rw [hfun, integral_const_mul, integral_feat_mul]
    ring
  have hsum : ∑ i ∈ s, ∑ j ∈ s, c i * c j * (Real.exp (-|t i - t j|) * B i j) =
      ∫ u : ℝ, ∑ i ∈ s, ∑ j ∈ s, (c i * feat (t i) u) * (c j * feat (t j) u) * B i j := by
    rw [integral_finsetSum s (fun i _ ↦ integrable_finsetSum s (fun j _ ↦ hint i j))]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [integral_finsetSum s (fun j _ ↦ hint i j)]
    exact Finset.sum_congr rfl (fun j _ ↦ (key i j).symm)
  rw [hsum]
  exact integral_nonneg (fun u ↦ hB (fun i ↦ c i * feat (t i) u))

/-- **THE KERNEL OF A SET OF AXES IS POSITIVE SEMIDEFINITE**, by absorbing one axis at a time. -/
theorem axes_posDef {α ι : Type*} (A : Finset α) (s : Finset ι) (x : ι → α → ℝ) :
    ∀ c : ι → ℝ,
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * Real.exp (-(∑ μ ∈ A, |x i μ - x j μ|)) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro c
    have h : ∑ i ∈ s, ∑ j ∈ s,
        c i * c j * Real.exp (-(∑ μ ∈ (∅ : Finset α), |x i μ - x j μ|)) =
        (∑ i ∈ s, c i) * (∑ j ∈ s, c j) := by
      rw [Finset.sum_mul_sum]
      simp
    rw [h]
    exact mul_self_nonneg _
  | insert ν A hν ih =>
    intro c
    have h : ∀ i j, Real.exp (-(∑ μ ∈ insert ν A, |x i μ - x j μ|)) =
        Real.exp (-|x i ν - x j ν|) * Real.exp (-(∑ μ ∈ A, |x i μ - x j μ|)) := by
      intro i j
      rw [Finset.sum_insert hν, neg_add, Real.exp_add]
    simp only [h]
    exact absorb_axis s (fun i j ↦ Real.exp (-(∑ μ ∈ A, |x i μ - x j μ|))) ih (fun i ↦ x i ν) c

/-! ## Part 2. The kernel on `ℝ⁴` -/

/-- **THE KERNEL** `K x y = exp (-(|x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| + |x 3 - y 3|))`. -/
def K (x y : Fin 4 → ℝ) : ℝ := Real.exp (-(∑ μ, |x μ - y μ|))

theorem K_eq_four (x y : Fin 4 → ℝ) :
    K x y = Real.exp (-(|x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| + |x 3 - y 3|)) := by
  unfold K
  rw [Fin.sum_univ_four]

theorem K_symm (x y : Fin 4 → ℝ) : K x y = K y x := by
  unfold K
  rw [Finset.sum_congr rfl (fun μ _ ↦ abs_sub_comm (x μ) (y μ))]

theorem K_pos (x y : Fin 4 → ℝ) : 0 < K x y := Real.exp_pos _

theorem K_self (x : Fin 4 → ℝ) : K x x = 1 := by
  simp [K]

theorem K_le_one (x y : Fin 4 → ℝ) : K x y ≤ 1 := by
  unfold K
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact Finset.sum_nonneg (fun μ _ ↦ abs_nonneg _)

/-- **STATEMENT 1.  `K` IS A POSITIVE DEFINITE KERNEL ON `ℝ⁴`**: for every finite family of
points and real coefficients the quadratic form is nonnegative. -/
theorem K_posDef {ι : Type*} (s : Finset ι) (x : ι → Fin 4 → ℝ) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * K (x i) (x j) :=
  axes_posDef Finset.univ s x c

/-- **STATEMENT 2, THE TRANSLATIONS.** -/
theorem K_translate (v x y : Fin 4 → ℝ) : K (x + v) (y + v) = K x y := by
  unfold K
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]

/-- The signed permutation of the axes with the permutation `π` and the signs `ε`:
`(signedPerm π ε x) μ = ε μ * x (π μ)`. -/
def signedPerm (π : Equiv.Perm (Fin 4)) (ε : Fin 4 → ℤˣ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun μ ↦ ((ε μ : ℤ) : ℝ) * x (π μ)

theorem signedPerm_apply (π : Equiv.Perm (Fin 4)) (ε : Fin 4 → ℤˣ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    signedPerm π ε x μ = ((ε μ : ℤ) : ℝ) * x (π μ) := rfl

/-- **STATEMENT 2, THE SIGNED PERMUTATIONS OF THE AXES.** -/
theorem K_signedPerm (π : Equiv.Perm (Fin 4)) (ε : Fin 4 → ℤˣ) (x y : Fin 4 → ℝ) :
    K (signedPerm π ε x) (signedPerm π ε y) = K x y := by
  have h : ∑ μ, |x μ - y μ| = ∑ μ, |x (π μ) - y (π μ)| :=
    (Equiv.sum_comp π (fun μ ↦ |x μ - y μ|)).symm
  unfold K
  rw [h]
  congr 2
  refine Finset.sum_congr rfl (fun μ _ ↦ ?_)
  rw [signedPerm_apply, signedPerm_apply, ← mul_sub, abs_mul]
  rcases Int.units_eq_one_or (ε μ) with h1 | h1 <;> simp [h1]

/-- The reflection through the hyperplane `x ν = c`. -/
def reflect (ν : Fin 4) (c : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Function.update x ν (2 * c - x ν)

theorem reflect_apply_self (ν : Fin 4) (c : ℝ) (x : Fin 4 → ℝ) :
    reflect ν c x ν = 2 * c - x ν := by
  simp [reflect]

theorem reflect_apply_ne {ν μ : Fin 4} (h : μ ≠ ν) (c : ℝ) (x : Fin 4 → ℝ) :
    reflect ν c x μ = x μ := by
  simp [reflect, h]

theorem reflect_reflect (ν : Fin 4) (c : ℝ) (x : Fin 4 → ℝ) :
    reflect ν c (reflect ν c x) = x := by
  funext μ
  by_cases h : μ = ν
  · rw [h, reflect_apply_self, reflect_apply_self]
    ring
  · rw [reflect_apply_ne h, reflect_apply_ne h]

/-- The reflection commutes with the shifts along its own axis up to the sign of the shift. -/
theorem reflect_add_single (ν : Fin 4) (c t : ℝ) (x : Fin 4 → ℝ) :
    reflect ν c (x + Pi.single ν t) = reflect ν c x + Pi.single ν (-t) := by
  funext μ
  by_cases h : μ = ν
  · rw [h, reflect_apply_self, Pi.add_apply, Pi.add_apply, reflect_apply_self, Pi.single_eq_same,
      Pi.single_eq_same]
    ring
  · rw [reflect_apply_ne h, Pi.add_apply, Pi.add_apply, reflect_apply_ne h,
      Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]

/-- `K` is invariant under the reflection through every coordinate hyperplane. -/
theorem K_reflect (ν : Fin 4) (c : ℝ) (x y : Fin 4 → ℝ) :
    K (reflect ν c x) (reflect ν c y) = K x y := by
  unfold K
  congr 2
  refine Finset.sum_congr rfl (fun μ _ ↦ ?_)
  by_cases h : μ = ν
  · rw [h, reflect_apply_self, reflect_apply_self]
    have e : 2 * c - x ν - (2 * c - y ν) = y ν - x ν := by ring
    rw [e, abs_sub_comm]
  · rw [reflect_apply_ne h, reflect_apply_ne h]

/-- The reflected kernel is symmetric. -/
theorem K_reflect_comm (ν : Fin 4) (c : ℝ) (x y : Fin 4 → ℝ) :
    K (reflect ν c x) y = K (reflect ν c y) x := by
  rw [← K_reflect ν c (reflect ν c x) y, reflect_reflect, K_symm]

end

end Aperanton.TaxicabKernel4D

#print axioms Aperanton.TaxicabKernel4D.K_posDef
#print axioms Aperanton.TaxicabKernel4D.K_translate
#print axioms Aperanton.TaxicabKernel4D.K_signedPerm
#print axioms Aperanton.TaxicabKernel4D.K_reflect
