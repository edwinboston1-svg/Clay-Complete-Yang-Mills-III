/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D

/-!
# Positive powers of the spread of six staples

Let x = 1 - r²/36, where r is the length of their sum. Compare
the logarithmic derivatives of the Haar integrals at radii six
and r. The Riccati equation and its integrating factor t³ J(6t)²
give a positive integral equation for their difference.

Extract one power of x at a time. Each divided difference has a
positive integral representation and lies between its values at
the two endpoints. The upper remainder after n terms is x^(n+1)
times the unused coefficient mass, even at the collapsed star.
Integrating gives the same statement for the effective interaction
and its increments between any two nonnegative couplings.
-/

namespace Aperanton.PositivePowersOfTheSquaredSpreadInTheEffectiveWilsonInteraction4D

open MeasureTheory Set Finset
open Aperanton.TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D
open Aperanton.SU2HaarBesselEnclosure4D

set_option autoImplicit false
noncomputable section

def spread (r : ℝ) := 1 - r ^ 2 / 36

theorem spread_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 6) : spread r ∈ Icc (0 : ℝ) 1 := by
  unfold spread
  exact ⟨by nlinarith [hr.1,hr.2], sub_le_self _ (by positivity)⟩

theorem spread_six : spread 6 = 0 := by norm_num [spread]
theorem spread_zero : spread 0 = 1 := by norm_num [spread]

def dropAt (r t : ℝ) := value t 6 - value t r

theorem v_cont (r : ℝ) : Continuous (fun t ↦ value t r) :=
  continuous_const.mul (response_cont.comp (continuous_id.mul continuous_const))

theorem d_cont (r : ℝ) : Continuous (dropAt r) := (v_cont 6).sub (v_cont r)

theorem v_nn {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) : 0 ≤ value t r :=
  mul_nonneg hr (response_nonneg (mul_nonneg ht hr))

theorem d_nn {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 6) (ht : 0 ≤ t) :
    0 ≤ dropAt r t := by
  exact (mul_nonneg (sub_nonneg.mpr (loss_le_two (mul_nonneg ht hr.1)))
    (sub_nonneg.mpr hr.2)).trans (value_increments ht hr.1 hr.2).1

theorem v_le {t : ℝ} (ht : 0 ≤ t) : value t 6 ≤ 12 := by
  have h := (value_increments ht (le_refl 0) (by norm_num : (0 : ℝ) ≤ 6)).2
  have hz : value t 0 = 0 := zero_mul _
  linarith only [h,hz,loss_nonneg (mul_nonneg ht (by norm_num : (0 : ℝ) ≤ 6))]

def rate (r t : ℝ) := r ^ 2 * acceleration (t * r)

theorem v_deriv (r t : ℝ) : HasDerivAt (fun s ↦ value s r) (rate r t) t := by
  have h := (response_deriv (t * r)).comp t ((hasDerivAt_id' t).mul_const r)
  refine (h.const_mul r).congr_deriv ?_
  rw [rate]
  ring

theorem rate_eq (r t : ℝ) :
    t * rate r t = 4 * r ^ 2 * t - 3 * value t r - t * value t r ^ 2 := by
  unfold rate value
  linear_combination r * riccati (t * r)

def W (t : ℝ) := t ^ 3 * J (t * 6) ^ 2

theorem W_pos {t : ℝ} (ht : 0 < t) : 0 < W t :=
  mul_pos (pow_pos ht _) (pow_pos (J_pos _) _)

theorem W_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ W t := mul_nonneg (pow_nonneg ht _) (sq_nonneg _)

theorem j_cont : Continuous J :=
  continuous_iff_continuousAt.mpr fun t ↦ (J_deriv t).continuousAt

theorem W_cont : Continuous W :=
  (continuous_id.pow 3).mul ((j_cont.comp (continuous_id.mul continuous_const)).pow 2)

theorem j_deriv (r t : ℝ) :
    HasDerivAt (fun s ↦ J (s * r)) (value t r * J (t * r)) t := by
  refine ((J_deriv_response (t * r)).comp t ((hasDerivAt_id' t).mul_const r)).congr_deriv ?_
  rw [value]
  ring

theorem weighted_drop (r t : ℝ) :
    HasDerivAt (fun s ↦ W s * dropAt r s)
      (W t * (144 * spread r + dropAt r t ^ 2)) t := by
  have h := ((hasDerivAt_pow 3 t).mul ((j_deriv 6 t).pow 2)).mul
    ((v_deriv 6 t).sub (v_deriv r t))
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, W, dropAt, spread]
  push_cast
  linear_combination t ^ 2 * J (t * 6) ^ 2 * (rate_eq 6 t - rate_eq r t)

def saving (r t : ℝ) :=
  t ^ 3 * J (t * 6) * (spread r * value t 6 - dropAt r t)

theorem saving_deriv (r t : ℝ) :
    HasDerivAt (saving r) (t ^ 3 * J (t * 6) * (dropAt r t * value t r)) t := by
  have h := ((hasDerivAt_pow 3 t).mul (j_deriv 6 t)).mul
    (((v_deriv 6 t).const_mul (spread r)).sub ((v_deriv 6 t).sub (v_deriv r t)))
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, dropAt, spread]
  push_cast
  linear_combination t ^ 2 * J (t * 6) * (rate_eq r t - r ^ 2 / 36 * rate_eq 6 t)

theorem d_le {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 6) (ht : 0 ≤ t) :
    dropAt r t ≤ spread r * value t 6 := by
  rcases ht.eq_or_lt with h|h
  · subst t
    simp [dropAt,value,response_zero]
  have hm : MonotoneOn (saving r) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun s _ ↦ (saving_deriv r s).continuousAt.continuousWithinAt
    · exact fun s _ ↦ (saving_deriv r s).differentiableAt.differentiableWithinAt
    intro s hs
    rw [interior_Ici] at hs
    have hs' : 0 ≤ s := le_of_lt hs
    rw [(saving_deriv r s).deriv]
    exact mul_nonneg (mul_nonneg (pow_nonneg hs' _) (J_pos _).le)
      (mul_nonneg (d_nn hr hs') (v_nn hr.1 hs'))
  have hn := hm self_mem_Ici h.le h.le
  have hz : saving r 0 = 0 := by simp [saving]
  rw [hz, saving] at hn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (mul_pos (pow_pos h _) (J_pos _)))

def solve (f : ℝ → ℝ) (t : ℝ) := (∫ u in (0 : ℝ)..t, W u * f u) / W t

theorem rescale (f : ℝ → ℝ) (t : ℝ) :
    solve f t = t * (∫ u in (0 : ℝ)..1, u ^ 3 * J (t * u * 6) ^ 2 * f (t * u)) /
      J (t * 6) ^ 2 := by
  by_cases ht : t = 0
  · simp [ht, solve]
  have he := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun u ↦ W u * f u) t
  simp only [mul_zero,mul_one,smul_eq_mul] at he
  rw [solve, ← he]
  simp only [W, mul_pow, mul_assoc (t ^ 3), intervalIntegral.integral_const_mul]
  have hj := J_pos (t * 6)
  field_simp
  apply intervalIntegral.integral_congr
  intro u _
  ring_nf

theorem solve_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (solve f) := by
  rw [funext (rescale f)]
  refine (continuous_id.mul ?_).div
    ((j_cont.comp (continuous_id.mul continuous_const)).pow 2) (fun t ↦ pow_ne_zero _ (J_pos _).ne')
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t u ↦ u ^ 3 * J (t * u * 6) ^ 2 * f (t * u))
    (by
      change Continuous (fun p : ℝ × ℝ ↦ p.2 ^ 3 * J (p.1 * p.2 * 6) ^ 2 * f (p.1 * p.2))
      have hJ := j_cont
      fun_prop) _ _

theorem solve_nn {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hp : ∀ s, 0 ≤ s → 0 ≤ f s) :
    0 ≤ solve f t :=
  div_nonneg (intervalIntegral.integral_nonneg ht fun s hs ↦
    mul_nonneg (W_nn hs.1) (hp s hs.1)) (W_nn ht)

theorem solve_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ s, 0 ≤ s → f s ≤ g s) :
    solve f t ≤ solve g t := by
  refine div_le_div_of_nonneg_right ?_ (W_nn ht)
  exact intervalIntegral.integral_mono_on ht ((W_cont.mul hf).intervalIntegrable _ _)
    ((W_cont.mul hg).intervalIntegrable _ _)
    (fun s hs ↦ mul_le_mul_of_nonneg_left (h s hs.1) (W_nn hs.1))

theorem solve_const (c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    solve (fun s ↦ c * f s) t = c * solve f t := by
  unfold solve
  simp_rw [mul_left_comm (W _) c, intervalIntegral.integral_const_mul,mul_div_assoc]

theorem solve_diff {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {q : ℝ → ℝ} {c : ℝ} (h : ∀ s, f s - g s = c * q s) (t : ℝ) :
    solve f t - solve g t = c * solve q t := by
  rw [← solve_const]
  unfold solve
  rw [← sub_div,← intervalIntegral.integral_sub
    (f := fun u ↦ W u * f u) (g := fun u ↦ W u * g u) ((W_cont.mul hf).intervalIntegrable _ _)
    ((W_cont.mul hg).intervalIntegrable _ _)]
  simp_rw [← mul_sub,h]

theorem solve_drop (r t : ℝ) :
    dropAt r t = solve (fun s ↦ 144 * spread r + dropAt r s ^ 2) t := by
  have hc := W_cont.mul ((continuous_const (y := 144 * spread r)).add ((d_cont r).pow 2))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun s _ ↦ weighted_drop r s) (hc.intervalIntegrable _ _)
  rw [solve,hi,show W 0 = 0 by simp [W],zero_mul,sub_zero]
  by_cases ht : t = 0
  · simp [ht,dropAt,value,response_zero]
  have hn : W t ≠ 0 := mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ (J_pos _).ne')
  rw [mul_div_cancel_left₀ _ hn]

def firstSource (r t : ℝ) := 144 + dropAt r t ^ 2 / spread r

def first (r : ℝ) := solve (firstSource r)

theorem firstSource_cont (r : ℝ) : Continuous (firstSource r) :=
  continuous_const.add (((d_cont r).pow 2).div_const _)

theorem first_cont (r : ℝ) : Continuous (first r) := solve_cont (firstSource_cont r)

theorem d_eq {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 6) (t : ℝ) :
    dropAt r t = spread r * first r t := by
  by_cases hx : spread r = 0
  · have h : r = 6 := by
      unfold spread at hx
      nlinarith [hr.1]
    rw [hx,zero_mul,h,dropAt,sub_self]
  rw [solve_drop,first,← solve_const]
  congr 2
  funext u
  rw [firstSource,mul_add,mul_div_cancel₀ _ hx,mul_comm _ (144 : ℝ)]

theorem first_source_step {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 6) (s : ℝ) :
    firstSource r s = 144 + spread r * (first r s * first r s) := by
  rw [firstSource, d_eq hr]
  by_cases h : spread r = 0
  · simp [h]
  field_simp

theorem first_zero (t : ℝ) : first 0 t = value t 6 := by
  have h := d_eq (r := 0) ⟨le_rfl,by norm_num⟩ t
  simpa [dropAt,spread_zero,value] using h.symm

theorem first_nn {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 6) (ht : 0 ≤ t) : 0 ≤ first r t := by
  refine solve_nn ht fun s _ ↦ ?_
  rw [firstSource]
  exact add_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (spread_mem hr).1)

theorem first_le {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 6) (ht : 0 ≤ t) :
    first r t ≤ first 0 t := by
  refine solve_le (firstSource_cont _) (firstSource_cont _) ht fun s hs ↦ ?_
  have hz : dropAt 0 s = value s 6 := by simp [dropAt,value]
  rw [firstSource,firstSource,spread_zero,div_one,hz]
  refine add_le_add le_rfl ?_
  rcases (spread_mem hr).1.eq_or_lt with h|h
  · rw [← h,div_zero]
    exact sq_nonneg _
  rw [div_le_iff₀ h, sq, sq, mul_assoc, mul_comm (value s 6) (spread r)]
  have he : dropAt r s ≤ value s 6 := sub_le_self _ (v_nn hr.1 hs)
  exact mul_le_mul he (d_le hr hs) (d_nn hr hs) (v_nn (by norm_num) hs)

def row : ℕ → ℝ → ℝ → ℝ
  | 0 => first
  | n + 1 => fun r ↦ solve (fun t ↦
      first r t * row n r t + ∑ i : Fin n, row i.val 6 t * row (n - i.val) r t)
termination_by n => n
decreasing_by all_goals omega

def source (n : ℕ) (r t : ℝ) :=
  first r t * row n r t + ∑ i : Fin n, row i.val 6 t * row (n - i.val) r t

theorem row_zero : row 0 = first := by rw [row]

theorem row_succ (n : ℕ) (r : ℝ) : row (n+1) r = solve (source n r) := by
  rw [row]
  rfl

theorem row_cont (n : ℕ) (r : ℝ) : Continuous (row n r) := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    cases n with
    | zero => rw [row_zero]; exact first_cont r
    | succ n =>
      rw [row_succ]
      refine solve_cont (((first_cont r).mul (ih n (by omega) r)).add
        (continuous_finsetSum _ fun i _ ↦ ?_))
      exact (ih i.val (by omega) 6).mul (ih (n - i.val) (by omega) r)

theorem source_cont (n : ℕ) (r : ℝ) : Continuous (source n r) :=
  ((first_cont r).mul (row_cont n r)).add (continuous_finsetSum _ fun i _ ↦
    (row_cont i.val 6).mul (row_cont (n - i.val) r))

theorem row_nn (n : ℕ) {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 6) (ht : 0 ≤ t) :
    0 ≤ row n r t := by
  induction n using Nat.strong_induction_on generalizing r t with
  | h n ih =>
    cases n with
    | zero => rw [row_zero]; exact first_nn hr ht
    | succ n =>
      rw [row_succ]
      refine solve_nn ht fun s hs ↦ add_nonneg
        (mul_nonneg (first_nn hr hs) (ih n (by omega) hr hs)) (sum_nonneg fun i _ ↦ ?_)
      exact mul_nonneg (ih i.val (by omega) ⟨by norm_num,le_rfl⟩ hs)
        (ih (n - i.val) (by omega) hr hs)

theorem row_le (n : ℕ) {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 6) (ht : 0 ≤ t) :
    row n r t ≤ row n 0 t := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    cases n with
    | zero => rw [row_zero]; exact first_le hr ht
    | succ n =>
      rw [row_succ,row_succ]
      refine solve_le (source_cont _ _) (source_cont _ _) ht fun s hs ↦
        add_le_add (mul_le_mul (first_le hr hs) (ih n (by omega) hs)
          (row_nn _ hr hs) (first_nn ⟨le_rfl,by norm_num⟩ hs)) (sum_le_sum fun i _ ↦ ?_)
      exact mul_le_mul_of_nonneg_left (ih (n - i.val) (by omega) hs)
        (row_nn _ ⟨by norm_num,le_rfl⟩ hs)

theorem first_diff {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 6) (t : ℝ) :
    first r t - first 6 t = spread r * row 1 r t := by
  rw [show (1 : ℕ) = 0 + 1 by rfl,row_succ]
  refine solve_diff (firstSource_cont _) (firstSource_cont _) (fun s ↦ ?_) t
  rw [first_source_step hr,first_source_step (r := 6) ⟨by norm_num,le_rfl⟩,spread_six]
  simp [source,row_zero]

theorem source_diff (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 6)
    (ih : ∀ i ≤ n, ∀ s, row i r s - row i 6 s = spread r * row (i + 1) r s) (s : ℝ) :
    source n r s - source n 6 s = spread r * source (n+1) r s := by
  have he :
      (∑ i : Fin n, row i.val 6 s * row (n - i.val) r s) -
      (∑ i : Fin n, row i.val 6 s * row (n - i.val) 6 s) =
      spread r * ∑ i : Fin n, row i.val 6 s * row (n + 1 - i.val) r s := by
    rw [← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub,ih _ (by omega),show n - i.val + 1 = n + 1 - i.val by omega,mul_left_comm]
  unfold source
  rw [Fin.sum_univ_castSucc (n := n)]
  simp only [Fin.val_castSucc,Fin.val_last,Nat.add_sub_cancel_left]
  linear_combination he + first r s * ih n le_rfl s + row n 6 s * first_diff hr s

theorem row_diff (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 6) (t : ℝ) :
    row n r t - row n 6 t = spread r * row (n + 1) r t := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    cases n with
    | zero => rw [row_zero]; exact first_diff hr t
    | succ n =>
      rw [row_succ (n + 1),row_succ n r,row_succ n 6]
      exact solve_diff (source_cont n r) (source_cont n 6)
        (source_diff n hr fun i hi ↦ ih i (by omega)) t

def low (n : ℕ) (t r : ℝ) :=
  ∑ i ∈ range n, row i 6 t * spread r ^ (i + 1)

def high (n : ℕ) (t r : ℝ) := low n t r + row n 0 t * spread r ^ (n + 1)

theorem low_t (n : ℕ) (r : ℝ) : Continuous (fun t ↦ low n t r) :=
  continuous_finsetSum _ fun i _ ↦ (row_cont i 6).mul continuous_const

theorem low_r (n : ℕ) (t : ℝ) : Continuous (low n t) := by
  unfold low spread
  fun_prop

theorem high_t (n : ℕ) (r : ℝ) : Continuous (fun t ↦ high n t r) :=
  (low_t n r).add ((row_cont n 0).mul continuous_const)

theorem high_r (n : ℕ) (t : ℝ) : Continuous (high n t) := by
  refine (low_r n t).add (continuous_const.mul ?_)
  unfold spread
  fun_prop

theorem expansion (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 6) (t : ℝ) :
    dropAt r t = low n t r + row n r t * spread r ^ (n + 1) := by
  induction n with
  | zero => simp [d_eq hr,low,row_zero,mul_comm]
  | succ n ih =>
    rw [ih,low,low,sum_range_succ]
    rw [pow_succ _ (n + 1)]
    linear_combination spread r ^ (n + 1) * row_diff n hr t

theorem mass (n : ℕ) (t : ℝ) : value t 6 = (∑ i ∈ range n, row i 6 t) + row n 0 t := by
  simpa [dropAt,value,low,spread_zero] using expansion n (r := 0) ⟨le_rfl,by norm_num⟩ t

theorem row_le_twelve (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : row n 0 t ≤ 12 := by
  have h := v_le ht
  rw [mass n t] at h
  exact (le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ row_nn _ ⟨by norm_num,le_rfl⟩ ht)).trans h

theorem sandwich (n : ℕ) {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 6) (ht : 0 ≤ t) :
    low n t r ≤ dropAt r t ∧ dropAt r t ≤ high n t r ∧
      high n t r - low n t r ≤ 12 * spread r ^ (n + 1) := by
  have hp := pow_nonneg (spread_mem hr).1 (n+1)
  rw [expansion n hr,high,add_sub_cancel_left]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (row_nn n hr ht) hp),
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (row_le n hr ht) hp),
    mul_le_mul_of_nonneg_right (row_le_twelve n ht) hp⟩

def action (t r : ℝ) :=
  Real.log (2 / Real.pi * J (t * 6)) - Real.log (2 / Real.pi * J (t * r))

theorem action_zero (r : ℝ) : action 0 r = 0 := by simp [action]

theorem action_cont (t : ℝ) : Continuous (action t) :=
  continuous_const.sub ((continuous_const.mul
    (j_cont.comp (continuous_const.mul continuous_id))).log fun r ↦
      (mul_pos (div_pos (by norm_num) Real.pi_pos) (J_pos (t * r))).ne')

theorem action_deriv (r t : ℝ) : HasDerivAt (fun u ↦ action u r) (dropAt r t) t :=
  (log_factor_deriv t 6).sub (log_factor_deriv t r)

theorem action_step (a b r : ℝ) :
    action b r - action a r = ∫ t in a..b, dropAt r t :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ action_deriv r t)
    ((d_cont r).intervalIntegrable a b)).symm

def coefficient (i : ℕ) (a b : ℝ) := ∫ t in a..b, row i 6 t
def rest (n : ℕ) (a b : ℝ) := ∫ t in a..b, row n 0 t

theorem coefficient_nn (i : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ coefficient i a b :=
  intervalIntegral.integral_nonneg hab fun _ h ↦ row_nn _ ⟨by norm_num,le_rfl⟩ (ha.trans h.1)

theorem rest_nn (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ rest n a b :=
  intervalIntegral.integral_nonneg hab fun _ h ↦ row_nn _ ⟨le_rfl,by norm_num⟩ (ha.trans h.1)

theorem rest_le (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    rest n a b ≤ 12 * (b - a) := by
  have h : rest n a b ≤ ∫ _ in a..b, (12 : ℝ) :=
    intervalIntegral.integral_mono_on hab ((row_cont n 0).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun _ hu ↦ row_le_twelve n (ha.trans hu.1)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

def basePart (n : ℕ) (a b r : ℝ) :=
  ∑ i ∈ range n, coefficient i a b * spread r ^ (i + 1)

def upper (n : ℕ) (a b r : ℝ) := basePart n a b r + rest n a b * spread r ^ (n+1)

theorem basePart_cont (n : ℕ) (a b : ℝ) : Continuous (basePart n a b) := by
  unfold basePart spread
  fun_prop

theorem upper_cont (n : ℕ) (a b : ℝ) : Continuous (upper n a b) := by
  refine (basePart_cont n a b).add (continuous_const.mul ?_)
  unfold spread
  fun_prop

theorem basePart_eq (n : ℕ) (a b r : ℝ) :
    basePart n a b r = ∫ t in a..b, low n t r := by
  unfold low basePart coefficient
  rw [intervalIntegral.integral_finsetSum
    (f := fun i t ↦ row i 6 t * spread r ^ (i + 1))
    (fun i _ ↦ ((row_cont i 6).mul continuous_const).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_mul_const]

theorem upper_eq (n : ℕ) (a b r : ℝ) :
    upper n a b r = ∫ t in a..b, high n t r := by
  unfold upper high rest
  rw [intervalIntegral.integral_add (f := fun t ↦ low n t r)
    (g := fun t ↦ row n 0 t * spread r ^ (n+1)) ((low_t n r).intervalIntegrable _ _)
    (((row_cont n 0).mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,basePart_eq]

theorem interaction_bounds (n : ℕ) {a b r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hr : r ∈ Icc (0 : ℝ) 6) :
    basePart n a b r ≤ action b r - action a r ∧
    action b r - action a r ≤ upper n a b r ∧
    upper n a b r - basePart n a b r ≤ 12 * (b - a) * spread r ^ (n+1) := by
  refine ⟨?_,?_,?_⟩
  · rw [basePart_eq,action_step]
    exact intervalIntegral.integral_mono_on hab ((low_t n r).intervalIntegrable _ _)
      ((d_cont r).intervalIntegrable _ _) fun _ ht ↦ (sandwich n hr (ha.trans ht.1)).1
  · rw [upper_eq,action_step]
    exact intervalIntegral.integral_mono_on hab ((d_cont r).intervalIntegrable _ _)
      ((high_t n r).intervalIntegrable _ _) fun _ ht ↦ (sandwich n hr (ha.trans ht.1)).2.1
  · rw [upper,add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right (rest_le n ha hab) (pow_nonneg (spread_mem hr).1 _)

theorem endpoints (n : ℕ) (a b : ℝ) :
    upper n a b 0 = action b 0 - action a 0 ∧ upper n a b 6 = 0 := by
  constructor
  · rw [upper_eq,action_step]
    exact intervalIntegral.integral_congr fun s _ ↦
      (expansion n (r := 0) ⟨le_rfl,by norm_num⟩ s).symm
  · simp [upper,basePart,spread_six]

end
end Aperanton.PositivePowersOfTheSquaredSpreadInTheEffectiveWilsonInteraction4D
