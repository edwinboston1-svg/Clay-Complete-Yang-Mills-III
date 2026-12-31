import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed tests on disjoint Wilson stars

The measure can be the conditional probability at a frozen complement,
or its restriction to an exterior event. Centered redraws on separate stars
kill all but singleton terms against the additive nonlinear residual.
-/

namespace Aperanton.WilsonSignedShellResponse4D
open MeasureTheory

noncomputable def test {ι : Type*} (s : Finset ι) (u : ι → ℝ) (t : ℝ) : ℂ :=
  ∏ i ∈ s, (1 + Complex.I * (t : ℂ) * u i)

/-- Use the inverse square root of the number of selected stars for t. -/
theorem test_sq {ι : Type*} (s : Finset ι) (u : ι → ℝ) (t : ℝ)
    (hu : ∀ i, |u i| ≤ 1) :
    ‖test s u t‖ ^ 2 ≤ Real.exp (s.card * t ^ 2) := by
  have aux (i : ι) : ‖1 + Complex.I * (t : ℂ) * u i‖ ^ 2 ≤ Real.exp (t ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    have h : (u i)^2 ≤ 1 := by
      nlinarith only [(abs_le.mp (hu i)).1, (abs_le.mp (hu i)).2]
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t), Real.add_one_le_exp (t^2)]
  unfold test
  rw [norm_prod, ← Finset.prod_pow, Real.exp_nat_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) (fun i _ ↦ aux i)

/-- Exact first-order extraction from a product, with the original signs. -/
theorem signed_product {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℂ) (u : ι → Ω → ℝ) (t : ℝ) (s : Finset ι)
    (hi : ∀ a ⊆ s, Integrable (fun x ↦ f x * ∏ j ∈ a, (u j x : ℂ)) μ)
    (hz : ∀ a ⊆ s, 2 ≤ a.card →
      (∫ x, f x * ∏ j ∈ a, (u j x : ℂ) ∂μ) = 0) :
    (∫ x, f x * test s (fun i ↦ u i x) t ∂μ) =
      (∫ x, f x ∂μ) + Complex.I * t * ∑ i ∈ s, ∫ x, f x * u i x ∂μ := by
  classical
  let z : ℂ := Complex.I * t
  let F (a : Finset ι) (x : Ω) := f x * ∏ j ∈ a, (u j x : ℂ)
  have expand (x : Ω) : f x * test s (fun i ↦ u i x) t =
      ∑ a ∈ s.powerset, z ^ a.card * F a x := by
    unfold test
    simp_rw [add_comm (1 : ℂ)]
    rw [Finset.prod_add_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    unfold z F
    ring
  have ha (a : Finset ι) (h : a ∈ s.powerset) :
      Integrable (fun x ↦ z ^ a.card * F a x) μ :=
    (hi a (Finset.mem_powerset.mp h)).const_mul _
  simp_rw [expand]
  rw [integral_finsetSum _ ha]
  let G (a : Finset ι) := z ^ a.card * ∫ x, F a x ∂μ
  simp_rw [integral_const_mul]
  change ∑ a ∈ s.powerset, G a = _
  let small := insert (∅ : Finset ι) (s.image fun i ↦ ({i} : Finset ι))
  have sub : small ⊆ s.powerset := by
    intro a h
    rcases Finset.mem_insert.mp h with rfl | h
    · simp
    · obtain ⟨i, hi1, rfl⟩ := Finset.mem_image.mp h
      simp [hi1]
  rw [← Finset.sum_subset sub]
  · unfold small
    rw [Finset.sum_insert (by simp), Finset.sum_image (by
      intro a ha b hb e
      simpa using e)]
    simp [G, F, z, Finset.mul_sum]
  · intro a h h'
    have two : 2 ≤ a.card := by
      by_contra! hlt
      have hone : a.card = 0 ∨ a.card = 1 := by omega
      rcases hone with h0 | h1
      · exact h' (by simp [small, Finset.card_eq_zero.mp h0])
      · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
        exact h' (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨i, (Finset.mem_powerset.mp h) (by simp), rfl⟩))
    unfold G F
    rw [hz a (Finset.mem_powerset.mp h) two, mul_zero]


/-- A relative likelihood error controls a signed shell event at its
    own mass. B is its conditional likelihood, b0 a comparison mass.
    The integrals are in the original normalized hidden law. -/
theorem small_bias {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X B : Ω → ℝ) {M ε b0 : ℝ}
    (hM : 0 ≤ M)
    (hi : Integrable X μ) (hc : (∫ x, X x ∂μ) = 0)
    (hp : Integrable (fun x ↦ X x * B x) μ)
    (hx : ∀ x, |X x| ≤ M)
    (h : ∀ x, |B x - b0| ≤ ε * b0) :
    |∫ x, X x * B x ∂μ| ≤ M * (ε * b0) := by
  have d : (∫ x, X x * B x ∂μ) = ∫ x, (X x * B x - X x * b0) ∂μ := by
    rw [integral_sub hp (hi.mul_const b0), integral_mul_const, hc, zero_mul, sub_zero]
  rw [d, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hbound (x : Ω) : ‖X x * B x - X x * b0‖ ≤ M * (ε * b0) := by
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hx x) (h x) (abs_nonneg _) hM
  simpa using integral_mono (hp.sub (hi.mul_const b0)).norm
    (integrable_const (M * (ε * b0)) : Integrable _ μ) hbound

/-- Exact telescope for the exterior filtration, with the predictable
    linear term integrated to zero. Use φ(x) = |x|^p and its derivative
    for the nonnegative shell budget. The initial term is retained. -/
theorem shell_budget {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (φ dφ : ℝ → ℝ) (n : ℕ)
    (hi : ∀ k ≤ n, Integrable (fun x ↦ φ (X k x)) μ)
    (hd : ∀ k < n, Integrable (fun x ↦ dφ (X k x) * (X (k+1) x - X k x)) μ)
    (hz : ∀ k < n, (∫ x, dφ (X k x) * (X (k+1) x - X k x) ∂μ) = 0) :
    (∫ x, φ (X n x) ∂μ) = (∫ x, φ (X 0 x) ∂μ) +
      ∑ k ∈ Finset.range n, ∫ x, (φ (X (k+1) x) - φ (X k x) -
        dφ (X k x) * (X (k+1) x - X k x)) ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun k hk ↦ hi k (by omega)) (fun k hk ↦ hd k (by omega))
      (fun k hk ↦ hz k (by omega))
    have hv : Integrable (fun x ↦ φ (X (n+1) x) - φ (X n x)) μ :=
      (hi (n+1) le_rfl).sub (hi n (by omega))
    rw [Finset.sum_range_succ, integral_sub hv
      (hd n (by omega)), integral_sub (hi (n+1) le_rfl) (hi n (by omega)), hz n (by omega)]
    linarith only [h]


/-- Compress the signed response density, keeping the *true* predictive row.
    Approximate by a polynomial v fixed by the finite-rank projection K.
    The operator norm is in the unweighted sup norm on the sphere. -/
theorem projected_row_error {α : Type*} (p d v : α → ℝ)
    (K : (α → ℝ) → (α → ℝ)) {a L η : ℝ}
    (ha : 0 < a) (hp : ∀ x, a ≤ p x) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hK : ∀ f g : α → ℝ, K (f - g) = K f - K g)
    (hbound : ∀ f : α → ℝ, (∀ x, |f x| ≤ η) → ∀ x, |K f x| ≤ L * η)
    (hv : K v = v) (herr : ∀ x, |p x * d x - v x| ≤ η) (x : α) :
    |K (p * d) x / p x - d x| ≤ (1 + L) * η / a := by
  have hpos := ha.trans_le (hp x)
  have h := hbound (p * d - v) herr x
  rw [hK, hv, Pi.sub_apply] at h
  rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos]
  apply div_le_div₀ (by positivity) _ ha (hp x)
  calc
    _ = |(K (p * d) x - v x) - (p x * d x - v x)| := by
      congr 1
      ring
    _ ≤ |K (p * d) x - v x| + |p x * d x - v x| := abs_sub _ _
    _ ≤ L * η + η := add_le_add h (herr x)
    _ = _ := by ring


end Aperanton.WilsonSignedShellResponse4D
