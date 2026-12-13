/-
  Aperanton.ExponentialMomentsOfNestedMeansFromIncrementBounds4D
  Exponential moments of a function under nested conditional means, from bounds on the rung
  terms: Hoeffding's form from sup bounds and the variance form from conditional variances.
-/
import Aperanton.NestedMeansHaveOrthogonalIncrements4D

set_option linter.style.header false

/-!
# Exponential moments of nested means from bounds on the increments

`NestedMeansHaveOrthogonalIncrements4D` gives the second moment of a function under nested means
as the sum of the second moments of its rung terms. Here the exponential moment is bounded rung by
rung. The means act on continuous functions and are asked for six properties: positivity, the
unit, pulling out a factor that the mean fixes, the exponential of a fixed function being fixed,
and the two nesting laws.

* `NestedCondMeans`: the structure; `nestedCondMeans_id`: it is inhabited.
* `exp_mul_le_cosh_add_sinh_mul`, `exp_le_one_add_add_sq`: the two scalar inequalities.
* `condHoeffding`: a centred increment with `|D| ≤ c` has
  `E j (exp (t D)) ≤ exp (t² c² / 2)`, for every `t`.
* `condVariance`: a centred increment with `|D| ≤ b` and `E j (D²) ≤ v` has
  `E j (exp (t D)) ≤ exp (t² v)`, for `|t| b ≤ 1`.
* `exp_moment_chain`: bounds `exp (a j)` of the rung terms multiply along the chain.
* `azuma_hoeffding`: `E 0 (exp (t (E n f − E 0 f))) ≤ exp (t² (∑ c j²) / 2)`.
* `exp_moment_of_condVariances`: `E 0 (exp (t (E n f − E 0 f))) ≤ exp (t² ∑ v j)` for `|t| b ≤ 1`.
* `exp_moment_of_geometric_condVariances`: with `v j ≤ C q ^ j`, `0 ≤ q < 1`, the bound
  `exp (t² C / (1 − q))` at every depth.
* `exp_abs_moment_of_geometric_condVariances`: the same for `exp (t |E n f − E 0 f|)`, with the
  factor two.
-/

namespace Aperanton.ExponentialMomentsOfNestedMeansFromIncrementBounds4D

open Finset

variable {Ω : Type*} [TopologicalSpace Ω]

/-- The exponential of `t` times a continuous function. -/
noncomputable def expMul (t : ℝ) (g : C(Ω, ℝ)) : C(Ω, ℝ) :=
  ⟨fun ω => Real.exp (t * g ω), by fun_prop⟩

@[simp] lemma expMul_apply (t : ℝ) (g : C(Ω, ℝ)) (ω : Ω) :
    expMul t g ω = Real.exp (t * g ω) := rfl

/-- The exponential of `t` times the absolute value of a continuous function. -/
noncomputable def expAbsMul (t : ℝ) (g : C(Ω, ℝ)) : C(Ω, ℝ) :=
  ⟨fun ω => Real.exp (t * |g ω|), by fun_prop⟩

@[simp] lemma expAbsMul_apply (t : ℝ) (g : C(Ω, ℝ)) (ω : Ω) :
    expAbsMul t g ω = Real.exp (t * |g ω|) := rfl

lemma expMul_zero (t : ℝ) : expMul t (0 : C(Ω, ℝ)) = 1 := by
  ext ω
  simp

lemma expMul_add (t : ℝ) (g g' : C(Ω, ℝ)) : expMul t (g + g') = expMul t g * expMul t g' := by
  ext ω
  simp [mul_add, Real.exp_add]

/-- A nested family of conditional means on continuous functions; a larger index is a finer
level. -/
structure NestedCondMeans (E : ℕ → C(Ω, ℝ) →ₗ[ℝ] C(Ω, ℝ)) : Prop where
  nonneg : ∀ j (f : C(Ω, ℝ)), (∀ ω, 0 ≤ f ω) → ∀ ω, 0 ≤ E j f ω
  one : ∀ j, E j 1 = 1
  pull : ∀ j (g f : C(Ω, ℝ)), E j g = g → E j (g * f) = g * E j f
  fix_exp : ∀ j (g : C(Ω, ℝ)) (t : ℝ), E j g = g → E j (expMul t g) = expMul t g
  fix_of_le : ∀ {i j : ℕ}, i ≤ j → ∀ f, E j (E i f) = E i f
  tower : ∀ {i j : ℕ}, i ≤ j → ∀ f, E i (E j f) = E i f

/-- The identity at every level is a nested family: the structure is inhabited. -/
theorem nestedCondMeans_id :
    NestedCondMeans (fun _ : ℕ => (LinearMap.id : C(Ω, ℝ) →ₗ[ℝ] C(Ω, ℝ))) where
  nonneg := fun _ _ hf => hf
  one := fun _ => rfl
  pull := fun _ _ _ _ => rfl
  fix_exp := fun _ _ _ _ => rfl
  fix_of_le := fun _ _ => rfl
  tower := fun _ _ => rfl

variable {E : ℕ → C(Ω, ℝ) →ₗ[ℝ] C(Ω, ℝ)}

/-- A conditional mean is monotone. -/
theorem NestedCondMeans.mono (h : NestedCondMeans E) (j : ℕ) {f g : C(Ω, ℝ)}
    (hfg : ∀ ω, f ω ≤ g ω) (ω : Ω) : E j f ω ≤ E j g ω := by
  have h1 := h.nonneg j (g - f) (fun ω' => by
    rw [ContinuousMap.sub_apply]
    linarith [hfg ω']) ω
  rw [map_sub, ContinuousMap.sub_apply] at h1
  linarith

/-- The convexity bound of the exponential on `[-1, 1]`. -/
theorem exp_mul_le_cosh_add_sinh_mul {y s : ℝ} (hs : |s| ≤ 1) :
    Real.exp (y * s) ≤ Real.cosh y + s * Real.sinh y := by
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hconv := convexOn_exp.2 (Set.mem_univ y) (Set.mem_univ (-y))
    (by linarith : (0 : ℝ) ≤ (1 + s) / 2) (by linarith : (0 : ℝ) ≤ (1 - s) / 2) (by ring)
  have e1 : ((1 + s) / 2) • y + ((1 - s) / 2) • (-y) = y * s := by
    simp only [smul_eq_mul]
    ring
  rw [e1] at hconv
  rw [Real.cosh_eq, Real.sinh_eq]
  simp only [smul_eq_mul] at hconv
  linarith

/-- The second-order bound of the exponential on `[-1, 1]`. -/
theorem exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  linarith

/-- **The conditional Hoeffding bound.** -/
theorem condHoeffding (h : NestedCondMeans E) (j : ℕ) (D : C(Ω, ℝ)) (hD : E j D = 0) {c : ℝ}
    (hb : ∀ ω, |D ω| ≤ c) (t : ℝ) (ω : Ω) :
    E j (expMul t D) ω ≤ Real.exp (t ^ 2 * c ^ 2 / 2) := by
  have hc0 : 0 ≤ c := le_trans (abs_nonneg _) (hb ω)
  rcases hc0.eq_or_lt with hc | hc
  · have hD0 : D = 0 := by
      ext ω'
      have := hb ω'
      rw [← hc] at this
      exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    rw [hD0, expMul_zero, h.one, ContinuousMap.one_apply, ← hc]
    have : (0 : ℝ) ≤ t ^ 2 * 0 ^ 2 / 2 := by simp
    exact Real.one_le_exp this
  · have hpt : ∀ ω', expMul t D ω' ≤
        (Real.cosh (t * c) • (1 : C(Ω, ℝ)) + (Real.sinh (t * c) / c) • D) ω' := by
      intro ω'
      have hs : |D ω' / c| ≤ 1 := by
        rw [abs_div, abs_of_pos hc, div_le_one hc]
        exact hb ω'
      have h1 := exp_mul_le_cosh_add_sinh_mul (y := t * c) hs
      have e : t * c * (D ω' / c) = t * D ω' := by
        field_simp
      rw [e] at h1
      simp only [expMul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.one_apply, smul_eq_mul, mul_one]
      calc Real.exp (t * D ω') ≤ Real.cosh (t * c) + D ω' / c * Real.sinh (t * c) := h1
        _ = Real.cosh (t * c) + Real.sinh (t * c) / c * D ω' := by ring
    have h2 := h.mono j hpt ω
    rw [map_add, map_smul, map_smul, h.one, hD] at h2
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      ContinuousMap.zero_apply, smul_eq_mul, mul_one, mul_zero, add_zero] at h2
    have h3 := Real.cosh_le_exp_half_sq (t * c)
    have e2 : (t * c) ^ 2 / 2 = t ^ 2 * c ^ 2 / 2 := by ring
    rw [e2] at h3
    exact h2.trans h3

/-- **The conditional bound from the variance.** -/
theorem condVariance (h : NestedCondMeans E) (j : ℕ) (D : C(Ω, ℝ)) (hD : E j D = 0) {b v : ℝ}
    (hb : ∀ ω, |D ω| ≤ b) (hv : ∀ ω, E j (D * D) ω ≤ v) {t : ℝ} (ht : |t| * b ≤ 1) (ω : Ω) :
    E j (expMul t D) ω ≤ Real.exp (t ^ 2 * v) := by
  have hpt : ∀ ω', expMul t D ω' ≤
      ((1 : C(Ω, ℝ)) + t • D + (t ^ 2) • (D * D)) ω' := by
    intro ω'
    have hx : |t * D ω'| ≤ 1 := by
      rw [abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (hb ω') (abs_nonneg t)) ht
    have h1 := exp_le_one_add_add_sq hx
    simp only [expMul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, ContinuousMap.mul_apply, smul_eq_mul]
    calc Real.exp (t * D ω') ≤ 1 + t * D ω' + (t * D ω') ^ 2 := h1
      _ = 1 + t * D ω' + t ^ 2 * (D ω' * D ω') := by ring
  have h2 := h.mono j hpt ω
  rw [map_add, map_add, map_smul, map_smul, h.one, hD] at h2
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
    ContinuousMap.zero_apply, smul_eq_mul, mul_zero, add_zero] at h2
  have h3 : 1 + t ^ 2 * E j (D * D) ω ≤ 1 + t ^ 2 * v := by
    have := mul_le_mul_of_nonneg_left (hv ω) (sq_nonneg t)
    linarith
  have h4 : 1 + t ^ 2 * v ≤ Real.exp (t ^ 2 * v) := by
    have := Real.add_one_le_exp (t ^ 2 * v)
    linarith
  linarith

/-- A rung term is centred given the coarser level. -/
theorem mean_increment_eq_zero (h : NestedCondMeans E) (j : ℕ) (f : C(Ω, ℝ)) :
    E j (E (j + 1) f - E j f) = 0 := by
  rw [map_sub, h.tower (Nat.le_succ j) f, h.fix_of_le le_rfl f, sub_self]

/-- **The chain.** Bounds `exp (a j)` of the exponential moments of the rung terms multiply. -/
theorem exp_moment_chain (h : NestedCondMeans E) (f : C(Ω, ℝ)) (t : ℝ) (a : ℕ → ℝ) (n : ℕ)
    (hstep : ∀ j, j < n → ∀ ω, E j (expMul t (E (j + 1) f - E j f)) ω ≤ Real.exp (a j)) :
    ∀ ω, E 0 (expMul t (E n f - E 0 f)) ω ≤ Real.exp (∑ j ∈ range n, a j) := by
  induction n with
  | zero =>
    intro ω
    rw [sub_self, expMul_zero, h.one, ContinuousMap.one_apply, Finset.sum_range_zero,
      Real.exp_zero]
  | succ n ih =>
    intro ω
    have ih' := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have hsplit : E (n + 1) f - E 0 f = (E n f - E 0 f) + (E (n + 1) f - E n f) := by
      abel
    have hfix : E n (E n f - E 0 f) = E n f - E 0 f := by
      rw [map_sub, h.fix_of_le le_rfl f, h.fix_of_le (Nat.zero_le n) f]
    have hpull : E n (expMul t (E n f - E 0 f) * expMul t (E (n + 1) f - E n f)) =
        expMul t (E n f - E 0 f) * E n (expMul t (E (n + 1) f - E n f)) :=
      h.pull n _ _ (h.fix_exp n _ t hfix)
    have hpt : ∀ ω', (expMul t (E n f - E 0 f) * E n (expMul t (E (n + 1) f - E n f))) ω' ≤
        (Real.exp (a n) • expMul t (E n f - E 0 f)) ω' := by
      intro ω'
      rw [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hstep n (Nat.lt_succ_self n) ω')
        (by rw [expMul_apply]; exact (Real.exp_pos _).le)
    have h1 := h.mono 0 hpt ω
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul] at h1
    rw [hsplit, expMul_add, ← h.tower (Nat.zero_le n), hpull, Finset.sum_range_succ,
      Real.exp_add]
    calc E 0 (expMul t (E n f - E 0 f) * E n (expMul t (E (n + 1) f - E n f))) ω
        ≤ Real.exp (a n) * E 0 (expMul t (E n f - E 0 f)) ω := h1
      _ ≤ Real.exp (a n) * Real.exp (∑ j ∈ range n, a j) :=
          mul_le_mul_of_nonneg_left (ih' ω) (Real.exp_pos _).le
      _ = Real.exp (∑ j ∈ range n, a j) * Real.exp (a n) := mul_comm _ _

/-- **Azuma and Hoeffding along the chain.** Rung terms bounded by `c j` give the exponential
moment `exp (t² (∑ c j²) / 2)`, for every `t`. -/
theorem azuma_hoeffding (h : NestedCondMeans E) (f : C(Ω, ℝ)) (c : ℕ → ℝ) (n : ℕ)
    (hc : ∀ j, j < n → ∀ ω, |(E (j + 1) f - E j f) ω| ≤ c j) (t : ℝ) (ω : Ω) :
    E 0 (expMul t (E n f - E 0 f)) ω ≤ Real.exp (t ^ 2 * (∑ j ∈ range n, c j ^ 2) / 2) := by
  have h1 := exp_moment_chain h f t (fun j => t ^ 2 * c j ^ 2 / 2) n
    (fun j hj ω' => condHoeffding h j _ (mean_increment_eq_zero h j f) (hc j hj) t ω') ω
  have e : (∑ j ∈ range n, t ^ 2 * c j ^ 2 / 2) = t ^ 2 * (∑ j ∈ range n, c j ^ 2) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
  rw [e] at h1
  exact h1

/-- **Exponential moments from conditional variances.** Rung terms bounded by `b` with
conditional variances at most `v j` give the exponential moment `exp (t² ∑ v j)`, for
`|t| b ≤ 1`. -/
theorem exp_moment_of_condVariances (h : NestedCondMeans E) (f : C(Ω, ℝ)) {b : ℝ} (v : ℕ → ℝ)
    (n : ℕ) (hb : ∀ j, j < n → ∀ ω, |(E (j + 1) f - E j f) ω| ≤ b)
    (hv : ∀ j, j < n → ∀ ω,
      E j ((E (j + 1) f - E j f) * (E (j + 1) f - E j f)) ω ≤ v j)
    {t : ℝ} (ht : |t| * b ≤ 1) (ω : Ω) :
    E 0 (expMul t (E n f - E 0 f)) ω ≤ Real.exp (t ^ 2 * ∑ j ∈ range n, v j) := by
  have h1 := exp_moment_chain h f t (fun j => t ^ 2 * v j) n
    (fun j hj ω' => condVariance h j _ (mean_increment_eq_zero h j f) (hb j hj) (hv j hj) ht ω')
    ω
  rw [← Finset.mul_sum] at h1
  exact h1

/-- A geometric budget sums. -/
theorem sum_range_le_geometric {v : ℕ → ℝ} {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (n : ℕ) (hv : ∀ j, j < n → v j ≤ C * q ^ j) : (∑ j ∈ range n, v j) ≤ C / (1 - q) := by
  have h1 : (∑ j ∈ range n, v j) ≤ ∑ j ∈ range n, C * q ^ j :=
    Finset.sum_le_sum fun j hj => hv j (Finset.mem_range.mp hj)
  have h2 : (∑ j ∈ range n, q ^ j) ≤ (1 - q)⁻¹ :=
    sum_le_hasSum (Finset.range n) (fun j _ => pow_nonneg hq0 j)
      (hasSum_geometric_of_lt_one hq0 hq1)
  rw [← Finset.mul_sum] at h1
  calc (∑ j ∈ range n, v j) ≤ C * ∑ j ∈ range n, q ^ j := h1
    _ ≤ C * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left h2 hC
    _ = C / (1 - q) := (div_eq_mul_inv _ _).symm

/-- **Exponential moments from a geometric budget of conditional variances.** With
`v j ≤ C q ^ j`, `0 ≤ q < 1`: `exp (t² C / (1 − q))` at every depth, for `|t| b ≤ 1`. -/
theorem exp_moment_of_geometric_condVariances (h : NestedCondMeans E) (f : C(Ω, ℝ)) {b C q : ℝ}
    (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ)
    (hb : ∀ j, j < n → ∀ ω, |(E (j + 1) f - E j f) ω| ≤ b)
    (hv : ∀ j, j < n → ∀ ω,
      E j ((E (j + 1) f - E j f) * (E (j + 1) f - E j f)) ω ≤ C * q ^ j)
    {t : ℝ} (ht : |t| * b ≤ 1) (ω : Ω) :
    E 0 (expMul t (E n f - E 0 f)) ω ≤ Real.exp (t ^ 2 * (C / (1 - q))) := by
  have h1 := exp_moment_of_condVariances h f (fun j => C * q ^ j) n hb hv ht ω
  have h2 := sum_range_le_geometric (v := fun j => C * q ^ j) hC hq0 hq1 n (fun j _ => le_rfl)
  exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 (sq_nonneg t)))

/-- **The same for the absolute value**, with the factor two. -/
theorem exp_abs_moment_of_geometric_condVariances (h : NestedCondMeans E) (f : C(Ω, ℝ))
    {b C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ)
    (hb : ∀ j, j < n → ∀ ω, |(E (j + 1) f - E j f) ω| ≤ b)
    (hv : ∀ j, j < n → ∀ ω,
      E j ((E (j + 1) f - E j f) * (E (j + 1) f - E j f)) ω ≤ C * q ^ j)
    {t : ℝ} (ht : |t| * b ≤ 1) (ω : Ω) :
    E 0 (expAbsMul t (E n f - E 0 f)) ω ≤ 2 * Real.exp (t ^ 2 * (C / (1 - q))) := by
  have hpt : ∀ ω', expAbsMul t (E n f - E 0 f) ω' ≤
      (expMul |t| (E n f - E 0 f) + expMul (-|t|) (E n f - E 0 f)) ω' := by
    intro ω'
    simp only [expAbsMul_apply, expMul_apply, ContinuousMap.add_apply]
    have hle : t * |(E n f - E 0 f) ω'| ≤ |t| * |(E n f - E 0 f) ω'| :=
      mul_le_mul_of_nonneg_right (le_abs_self t) (abs_nonneg _)
    rcases le_total 0 ((E n f - E 0 f) ω') with hx | hx
    · rw [abs_of_nonneg hx] at hle
      rw [abs_of_nonneg hx]
      have := Real.exp_le_exp.mpr hle
      have := (Real.exp_pos (-|t| * (E n f - E 0 f) ω')).le
      linarith
    · rw [abs_of_nonpos hx] at hle
      rw [abs_of_nonpos hx]
      have h3 : |t| * -(E n f - E 0 f) ω' = -|t| * (E n f - E 0 f) ω' := by ring
      rw [h3] at hle
      have := Real.exp_le_exp.mpr hle
      have := (Real.exp_pos (|t| * (E n f - E 0 f) ω')).le
      linarith
  have h1 := h.mono 0 hpt ω
  rw [map_add, ContinuousMap.add_apply] at h1
  have ht1 : |(|t|)| * b ≤ 1 := by rwa [abs_abs]
  have ht2 : |(-|t|)| * b ≤ 1 := by rwa [abs_neg, abs_abs]
  have h2 := exp_moment_of_geometric_condVariances h f hC hq0 hq1 n hb hv ht1 ω
  have h3 := exp_moment_of_geometric_condVariances h f hC hq0 hq1 n hb hv ht2 ω
  have e1 : |t| ^ 2 = t ^ 2 := sq_abs t
  have e2 : (-|t|) ^ 2 = t ^ 2 := by rw [neg_sq, sq_abs]
  rw [e1] at h2
  rw [e2] at h3
  linarith

end Aperanton.ExponentialMomentsOfNestedMeansFromIncrementBounds4D
