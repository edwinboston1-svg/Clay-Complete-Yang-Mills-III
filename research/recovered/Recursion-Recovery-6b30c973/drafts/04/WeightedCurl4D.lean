import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Scalar bookkeeping for the estimates in (7) and (8) of ProjectedWilson.
The hypotheses on u, v, w are the transported adjoint estimates.
The finite mask and nonlinear lattice argument are outside this file. -/

set_option autoImplicit false
namespace Aperanton.WeightedCurl4D
open Finset

theorem normalized_quadratic_budget (y c z : ℕ → ℝ) (H : ℝ) (N : ℕ)
    (hy : ∀ i, 0 ≤ y i) (hc : ∀ i, 0 ≤ c i) (hz : ∀ i, 0 ≤ z i)
    (hH : y 0 + ∑ i ∈ range N, z i ≤ H)
    (hC : 4 * H * (∑ i ∈ range N, c i) ≤ 1)
    (step : ∀ i < N, y (i+1) ≤ y i + c i * y i ^ 2 + z i) :
    y N ≤ 2 * H := by
  have h0 : 0 ≤ H := le_trans (add_nonneg (hy 0) (sum_nonneg (fun i _ ↦ hz i))) hH
  have strong : ∀ n ≤ N, y n ≤ 2 * H := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hb : (∑ i ∈ range n, (y (i+1) - y i)) ≤
          ∑ i ∈ range n, (c i * (2 * H)^2 + z i) := by
        refine sum_le_sum ?_
        intro i hi
        have hlt := mem_range.mp hi
        have hpow : y i ^ 2 ≤ (2 * H)^2 := by
          nlinarith [hy i, ih i hlt (le_trans (le_of_lt hlt) hn)]
        linarith [step i (lt_of_lt_of_le hlt hn), mul_le_mul_of_nonneg_left hpow (hc i)]
      rw [sum_range_sub, sum_add_distrib, ← sum_mul] at hb
      have hz' : (∑ i ∈ range n, z i) ≤ ∑ i ∈ range N, z i :=
        sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ ↦ hz i)
      have hc' : (∑ i ∈ range n, c i) ≤ ∑ i ∈ range N, c i :=
        sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ ↦ hc i)
      linarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg (2*H)),
        mul_le_mul_of_nonneg_right hC h0]
  exact strong N le_rfl

theorem reciprocal_step {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 ≤ c)
    (step : y ≤ x + c * x^2) : 1/x - c ≤ 1/y := by
  have hp : 0 < x + c * x^2 := by positivity
  apply le_trans _ (one_div_le_one_div_of_le hy step)
  rw [le_div_iff₀ hp, sub_mul, one_div, inv_mul_le_iff₀] -- rewritten below

theorem adjoint_budget (u v w : ℕ → ℝ) (C e : ℝ) (N : ℕ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (hC : 1 ≤ C) (he : 0 ≤ e) (hes : 4*C*e*(1+400*C) ≤ 1)
    (hu0 : u 0 ≤ 1) (hv0 : v 0 ≤ 4) (hw0 : w 0 ≤ 1) (hw1 : w 1 ≤ 19/12)
    (hpair : ∀ i < N, w (i+2) ≤ w i / 2)
    (hgrad : ∀ i < N, v (i+1)^2 ≤ 15/16 * v i^2 + C*e*w i*u i)
    (hnorm : ∀ i < N, u (i+1) ≤ u i + C*v i + C*w i) :
    u N ≤ 1 + 400*C ∧ (∑ i ∈ range N, v i) ≤ 384 ∧
      (∑ i ∈ range N, w i) ≤ 16 := by
  have cp : 0 < C := by linarith
  have h : ∀ n ≤ N,
      w n + 4/3*w (n+1) ≤ 4*(3/4:ℝ)^n ∧
      (∑ i ∈ range n, w i) + 16*(3/4:ℝ)^n ≤ 16 ∧
      (∑ i ∈ range n, v i) + 32*v n + 256*(7/8:ℝ)^n ≤ 384 ∧
      u n ≤ 1+C*(∑ i ∈ range n, v i)+C*(∑ i ∈ range n, w i) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [range_zero, sum_empty, pow_zero]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    | succ n ih =>
      intro hn
      obtain ⟨h1,h2,h3,h4⟩ := ih (Nat.le_of_succ_le hn)
      have lt : n < N := hn
      have f : w n ≤ 4*(3/4:ℝ)^n := by linarith [hw (n+1)]
      have a : 0 ≤ (3/4:ℝ)^n := by positivity
      have b : 0 ≤ (7/8:ℝ)^n := by positivity
      have sv : (∑ i ∈ range n, v i) ≤ 384 := by linarith [hv n]
      have sw : (∑ i ∈ range n, w i) ≤ 16 := by linarith
      have us : u n ≤ 1+400*C := by
        linarith [mul_le_mul_of_nonneg_left sv cp.le, mul_le_mul_of_nonneg_left sw cp.le]
      have t : C*e*w n*u n ≤ (3/4:ℝ)^n := by
        have r := mul_le_mul_of_nonneg_left us (show 0 ≤ C*e*w n from
          mul_nonneg (mul_nonneg cp.le he) (hw n))
        have s := mul_le_mul_of_nonneg_left f (show 0 ≤ C*e*(1+400*C) by positivity)
        linarith [mul_le_mul_of_nonneg_right hes a]
      have g : (3/4:ℝ)^n ≤ ((7/8:ℝ)^n)^2 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have vv : v (n+1) ≤ 31/32*v n+(7/8:ℝ)^n := by
        have d : v (n+1)^2 ≤ (31/32*v n+(7/8:ℝ)^n)^2 := by
          nlinarith [hgrad n lt, sq_nonneg (v n), mul_nonneg (hv n) b]
        nlinarith [hv n]
      simp only [sum_range_succ, pow_succ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith [hpair n lt, hw n]
      · linarith
      · linarith
      · linarith [hnorm n lt]
  obtain ⟨_,h2,h3,h4⟩ := h N le_rfl
  have sw : (∑ i ∈ range N, w i) ≤ 16 := by
    linarith [show 0 ≤ (3/4:ℝ)^N by positivity]
  have sv : (∑ i ∈ range N, v i) ≤ 384 := by
    linarith [hv N, show 0 ≤ (7/8:ℝ)^N by positivity]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left sv cp.le,
    mul_le_mul_of_nonneg_left sw cp.le], sv, sw⟩

end Aperanton.WeightedCurl4D

#print axioms Aperanton.WeightedCurl4D.normalized_quadratic_budget
#print axioms Aperanton.WeightedCurl4D.reciprocal_step
#print axioms Aperanton.WeightedCurl4D.adjoint_budget
