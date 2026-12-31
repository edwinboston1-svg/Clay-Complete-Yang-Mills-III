import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Algebra used in the Wilson response comparison. The lattice stencil,
   concentration, posterior differentiation and geometry are paper inputs. -/
set_option autoImplicit false
namespace Aperanton.FixedThreshold4D
open Finset

theorem response (r m f w : ℝ) (hr : 0 < r) (hm : r ≤ m)
    (ht : m ≤ 1 / 10^13)
    (hf : f ≤ (435/1000)*(2*r) + (1/2500)*(80*m) + 18*(r/1000 + m/1000) + 10^11*m^2)
    (hw : w ≤ 24*m + 8*(r/1000 + m/1000) + 10^11*m^2) :
    f ≤ 96/100*m ∧ w/32 ≤ 96/100*m := by
  have hp : 0 ≤ m := le_trans hr.le hm
  have h := mul_le_mul_of_nonneg_left ht hp
  constructor <;> nlinarith

theorem iterate (u : ℕ → ℝ) (r t : ℝ) (N : ℕ) (hu : u 0 ≤ t)
    (hs : ∀ i < N, u (i+1) ≤ 96/100 * max r (u i)) (hr : 0 < r)
    (hn : (96/100 : ℝ)^N*t ≤ 96/100*r) :
    u N < r := by
  have aux : ∀ i ≤ N, u i ≤ max (96/100*r) ((96/100 : ℝ)^i*t) := by
    intro i
    induction i with
    | zero => intro _; rw [pow_zero, one_mul]; exact hu.trans (le_max_right _ _)
    | succ i ih =>
      intro h
      have h' : i < N := h
      have hi := ih (Nat.le_of_lt h')
      apply (hs i h').trans
      rw [pow_succ]
      rcases le_total (u i) r with h₁ | h₁
      · rw [max_eq_left h₁]
        exact le_max_left _ _
      · rw [max_eq_right h₁]
        rcases le_max_iff.mp hi with h₂ | h₂
        · linarith
        · apply le_trans _ (le_max_right _ _)
          linarith
  have hb := aux N le_rfl
  rw [max_eq_left hn] at hb
  linarith

theorem collar (x y z d : ℝ)
    (h : x ≤ z + 10^12 * (y-x) + d) (hg : z+d ≤ x/2) :
    (1 + 1/(2*10^12))*x ≤ y := by
  linarith

theorem retained_reset (c d z h : ℝ) (hz : 0 < z) (hh : 0 < h)
    (hc : c ≤ d * z) : c / (z*h) ≤ d / h := by
  rw [div_le_div_iff₀ (by positivity) hh]
  nlinarith [mul_le_mul_of_nonneg_right hc hh.le]

theorem recursion_budget {N p q v g : ℝ}
    (hn : 1 ≤ N) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hv : 0 ≤ v) (hc : v+p ≤ g) (h : q ≤ 2*g)
    (hs : 10*N^2*g ≤ 1) :
    v + (p + N*q*(p+N*q)) + N^2*q^2 ≤ 2*g := by
  have hg := (add_nonneg hv hp).trans hc
  have hn0 : 0 ≤ N := by linarith
  have a := mul_le_mul_of_nonneg_left h hn0
  have b : p ≤ N*g := by nlinarith [mul_le_mul_of_nonneg_right hn hg]
  have c := mul_le_mul a a (mul_nonneg hn0 hq) (by positivity)
  have e := mul_le_mul a b hp (by positivity)
  linarith [mul_le_mul_of_nonneg_right hs hg]

theorem haar_obstruction (w lp lq k : ℝ) (hw : 0 ≤ w)
    (hc : k = w*(lp-lq)) (hp : 1 ≤ lp) (hq : 0 ≤ lq) :
    k + w*lq = w*lp ∧ w ≤ w*lp ∧ k ≤ w*lp := by
  constructor
  · linarith
  constructor
  · nlinarith
  · nlinarith

theorem signed_transfer (p q z w a : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hz : 0 < z) :
    w*(a - Real.log (q / p)) =
      w*(a + Real.log (p/z) - Real.log (q/z)) := by
  rw [Real.log_div hq.ne' hp.ne', Real.log_div hp.ne' hz.ne', Real.log_div hq.ne' hz.ne']
  ring

/-- If each conditional probability of a particular noisy word is within
    eps of the same reference, a bounded site's projected shift is small.
    Variable w is the pre-word mass and q is likelihood / reference. -/
theorem projected_word {ι : Type*} (s : Finset ι) (w q x : ι → ℝ)
    (eps M m : ℝ) (he : 0 ≤ eps) (he' : eps < 1) (hm : 0 ≤ M)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hn : ∑ i ∈ s, w i = 1)
    (hq : ∀ i ∈ s, |q i - 1| ≤ eps)
    (hx : ∀ i ∈ s, |x i - m| ≤ M)
    (hc : ∑ i ∈ s, w i * x i = m) :
    |(∑ i ∈ s, w i * q i * x i) / (∑ i ∈ s, w i * q i) - m| ≤
      eps * M / (1 - eps) := by
  have lower : 1 - eps ≤ ∑ i ∈ s, w i * q i := by
    calc
      _ = ∑ i ∈ s, w i * (1 - eps) := by rw [← sum_mul, hn, one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hq i hi)).1]) (hw i hi)
  have hp : 0 < 1 - eps := sub_pos.mpr he'
  have hpos := hp.trans_le lower
  have identity :
      (∑ i ∈ s, w i * q i * x i) - m * (∑ i ∈ s, w i * q i) =
      ∑ i ∈ s, w i * (q i - 1) * (x i - m) := by
    calc
      _ = ((∑ i ∈ s, w i * q i * x i) - m * (∑ i ∈ s, w i * q i)) -
              ((∑ i ∈ s, w i * x i) - m * (∑ i ∈ s, w i)) := by rw [hn, hc]; ring
      _ = _ := by
        simp only [mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        ring
  rw [div_sub' hpos.ne', mul_comm _ m, abs_div, abs_of_pos hpos]
  apply le_trans _ (div_le_div_of_nonneg_left (mul_nonneg he hm) hp lower)
  apply div_le_div_of_nonneg_right _ hpos.le
  rw [identity]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ i ∈ s, w i * eps * M := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul, abs_mul, abs_of_nonneg (hw i hi)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hq i hi) (hw i hi))
        (hx i hi) (abs_nonneg _) (mul_nonneg (hw i hi) he)
    _ = _ := by rw [← sum_mul, ← sum_mul, hn, one_mul]

/-- Exact finite signed adjoint cancellation in the coarse face array. -/
theorem corrected_gain {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (k g : ι → ℝ) (chi : κ → ℝ) (d : κ → ι → ℝ) :
    (∑ i ∈ s, (k i + ∑ a ∈ t, d a i * chi a) * g i) -
      (∑ a ∈ t, chi a * ∑ i ∈ s, d a i * g i) =
    ∑ i ∈ s, k i * g i := by
  simp only [add_mul, sum_add_distrib, sum_mul, mul_sum]
  apply sub_eq_iff_eq_add.mpr
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  ring

end Aperanton.FixedThreshold4D

#print axioms Aperanton.FixedThreshold4D.response
#print axioms Aperanton.FixedThreshold4D.iterate
#print axioms Aperanton.FixedThreshold4D.collar
#print axioms Aperanton.FixedThreshold4D.retained_reset
#print axioms Aperanton.FixedThreshold4D.recursion_budget
#print axioms Aperanton.FixedThreshold4D.haar_obstruction
#print axioms Aperanton.FixedThreshold4D.signed_transfer
#print axioms Aperanton.FixedThreshold4D.projected_word
#print axioms Aperanton.FixedThreshold4D.corrected_gain
