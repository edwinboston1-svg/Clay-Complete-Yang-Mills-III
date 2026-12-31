import Mathlib.Tactic.FieldSimp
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
  rw [le_div_iff₀ hp, sub_mul, div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hx]
  nlinarith [show 0 ≤ c^2 * x^3 by positivity]

/-- Divide by the actual product of linear propagation factors at one step. -/
theorem normalize_step {a b p x y e : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hs : y ≤ a*x+b*x^2+e) :
    y/(p*a) ≤ x/p + (b*p/a)*(x/p)^2 + e/(p*a) := by
  apply le_trans (div_le_div_of_nonneg_right hs (mul_pos hp ha).le)
  apply le_of_eq
  field_simp

/-- Reciprocal telescoping up to the first zero, for a finite physical depth. -/
theorem reciprocal_budget (y c : ℕ → ℝ) (N : ℕ)
    (hy : ∀ i ≤ N, 0 < y i) (hc : ∀ i, 0 ≤ c i)
    (step : ∀ i < N, y (i+1) ≤ y i + c i * y i ^ 2)
    (hd : 0 < 1 - y 0 * (∑ i ∈ range N, c i)) :
    y N ≤ y 0 / (1 - y 0 * (∑ i ∈ range N, c i)) := by
  have h : (∑ i ∈ range N, (1/y (i+1) - 1/y i)) ≥ ∑ i ∈ range N, -c i := by
    refine sum_le_sum ?_
    intro i hi
    have lt := mem_range.mp hi
    linarith [reciprocal_step (hy i lt.le) (hy (i+1) lt) (hc i) (step i lt)]
  have h' := sum_range_sub (fun i ↦ 1 / y i) N
  simp only [sum_neg_distrib] at h
  have hp := hy 0 (Nat.zero_le N)
  have hn := hy N le_rfl
  have hrec : 1/y 0 - (∑ i ∈ range N, c i) ≤ 1/y N := by
    linarith
  rw [le_div_iff₀ hn, sub_mul, div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ hp] at hrec
  rw [le_div_iff₀ hd]
  linarith

/-- Centering the multiplier at the target retains the exact evidence denominator. -/
theorem projected_price_iff {weighted evidence q : ℝ} (he : 0 < evidence) :
    weighted / evidence ≤ q ↔ weighted - q * evidence ≤ 0 := by
  rw [div_le_iff₀ he, sub_nonpos]

/-- The rough union lower bound meets the bare upper bound in (15). -/
theorem price_floor {p p0 loss cost : ℝ} (hp0 : 0 < p0)
    (hl : Real.exp (-(2/3)*cost-loss) ≤ p)
    (hb : p0 ≤ Real.exp (-(15/16)*cost+loss)) :
    Real.exp (13/48*cost-2*loss) ≤ p / p0 := by
  rw [le_div_iff₀ hp0]
  refine le_trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le) ?_
  rw [← Real.exp_add]
  exact le_trans (Real.exp_le_exp.mpr (by linarith)) hl

theorem adjoint_budget (u v w : ℕ → ℝ) (C e : ℝ) (N : ℕ)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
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
#print axioms Aperanton.WeightedCurl4D.normalize_step
#print axioms Aperanton.WeightedCurl4D.reciprocal_budget
#print axioms Aperanton.WeightedCurl4D.projected_price_iff
#print axioms Aperanton.WeightedCurl4D.price_floor
