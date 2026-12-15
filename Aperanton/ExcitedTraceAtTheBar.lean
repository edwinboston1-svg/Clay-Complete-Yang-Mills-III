/-
  Aperanton/ExcitedTraceAtTheBar.lean -- WHAT A FIXED SWAP DEFECT GIVES ABOUT THE EXCITED STATES OF
  A TRANSFER OPERATOR, AND WHAT IT CANNOT GIVE.

  The reading.  For a positive transfer operator with eigenvalues `λ_0 ≥ λ_1 ≥ … ≥ 0` put
  `w_i = (λ_i / λ_0)^(N/4)` for the excited states `i ≥ 1`, so `0 ≤ w_i ≤ 1`.  Then
      `P w 2` is the excited trace at the time `N/2`,
      `P w 4` the excited trace at the time `N`,
      `P w 8` the excited trace at the time `2N`,
  and the swap defect of the side `N` is `defect w = log ((1 + P w 4)² / (1 + P w 8))`.  The
  theorems below are about ANY finite family of reals in `[-1, 1]`; they use nothing else.

  What is proved.
   1. `one_add_P4_le_exp_defect`, `exp_half_defect_le_one_add_P4`: the defect fixes the excited
      trace at the time `N` in a window, `exp(defect/2) − 1 ≤ P w 4 ≤ exp(defect) − 1`.
   2. `exists_top_ratio`: some excited state has `w_i⁴ ≥ P w 8 / P w 4`.
   3. `P4_cube_le`: `(P w 4)³ ≤ (P w 2)² · P w 8` (Cauchy-Schwarz twice: the excited trace is
      log-convex in the time).
   4. `exists_ratio_ge_of_half_trace`: some excited state has
      `(exp(defect/2) − 1)² ≤ w_i⁴ · (P w 2)²`.  A BOUND OF THE EXCITED TRACE AT HALF THE TIME
      GIVES A STATE WHOSE WEIGHT AT THE TIME `N` STAYS AWAY FROM ZERO.
   5. THE CONTROL, `exists_family_small_ratios`: for every `s > 0` and `0 < δ ≤ 1` there is a
      family of equal ratios `w_i⁴ = δ⁴` with `s ≤ P w 4` and
      `exp(defect) ≥ (1 + s)² / (1 + (s + δ⁴) δ⁴)`.  So a defect at any level is compatible with
      every excited weight below any `δ`: the defect alone gives no state.

  What is NOT proved.  No bound of the excited trace at half the time is proved for the Wilson
  transfer operator, at any coupling.  With item 4 that bound is what a nonzero connected
  correlation of a limit along the bar needs first.  Nothing here is about the Wilson measure.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.ExcitedTrace

open Finset

variable {ι : Type*} [Fintype ι]

/-- The power sum of a family. -/
def P (w : ι → ℝ) (k : ℕ) : ℝ := ∑ i, w i ^ k

/-- The swap defect read on the family of the quarter-time ratios. -/
noncomputable def defect (w : ι → ℝ) : ℝ := Real.log ((1 + P w 4) ^ 2 / (1 + P w 8))

lemma P_even_nonneg (w : ι → ℝ) (k : ℕ) : 0 ≤ P w (2 * k) := by
  unfold P
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [pow_mul]
  positivity

lemma P4_nonneg (w : ι → ℝ) : 0 ≤ P w 4 := P_even_nonneg w 2

lemma P8_nonneg (w : ι → ℝ) : 0 ≤ P w 8 := P_even_nonneg w 4

lemma P2_nonneg (w : ι → ℝ) : 0 ≤ P w 2 := P_even_nonneg w 1

lemma P8_le_P4 {w : ι → ℝ} (hw : ∀ i, |w i| ≤ 1) : P w 8 ≤ P w 4 := by
  unfold P
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h4 : w i ^ 4 ≤ 1 := by
    have h := pow_le_one₀ (abs_nonneg (w i)) (hw i) (n := 4)
    have e : |w i| ^ 4 = w i ^ 4 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    rwa [e] at h
  have h0 : 0 ≤ w i ^ 4 := by positivity
  have e8 : w i ^ 8 = w i ^ 4 * w i ^ 4 := by ring
  rw [e8]
  nlinarith

lemma exp_defect (w : ι → ℝ) :
    Real.exp (defect w) = (1 + P w 4) ^ 2 / (1 + P w 8) := by
  unfold defect
  have h4 := P4_nonneg w
  have h8 := P8_nonneg w
  exact Real.exp_log (by positivity)

/-- The defect bounds the excited trace at the time `N` from above. -/
theorem one_add_P4_le_exp_defect {w : ι → ℝ} (hw : ∀ i, |w i| ≤ 1) :
    1 + P w 4 ≤ Real.exp (defect w) := by
  rw [exp_defect]
  have h4 := P4_nonneg w
  have h8 := P8_nonneg w
  have h84 := P8_le_P4 hw
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- The defect bounds the excited trace at the time `N` from below. -/
theorem exp_half_defect_le_one_add_P4 (w : ι → ℝ) :
    Real.exp (defect w / 2) ≤ 1 + P w 4 := by
  have h4 := P4_nonneg w
  have h8 := P8_nonneg w
  have hsq : Real.exp (defect w / 2) ^ 2 ≤ (1 + P w 4) ^ 2 := by
    have e : Real.exp (defect w / 2) ^ 2 = Real.exp (defect w) := by
      rw [sq, ← Real.exp_add, add_halves]
    rw [e, exp_defect]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 + P w 4)]
  exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2

/-- Some member carries at least the mean weight: `P w 8 ≤ w_i⁴ · P w 4`. -/
theorem exists_top_ratio [Nonempty ι] (w : ι → ℝ) : ∃ i, P w 8 ≤ w i ^ 4 * P w 4 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ w j ^ 4)
    Finset.univ_nonempty
  refine ⟨i, ?_⟩
  unfold P
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h0 : 0 ≤ w j ^ 4 := by positivity
  have e8 : w j ^ 8 = w j ^ 4 * w j ^ 4 := by ring
  rw [e8]
  exact mul_le_mul_of_nonneg_right (hi j (Finset.mem_univ j)) h0

/-- **THE EXCITED TRACE IS LOG-CONVEX IN THE TIME**: `(P w 4)³ ≤ (P w 2)² · P w 8`. -/
theorem P4_cube_le (w : ι → ℝ) : P w 4 ^ 3 ≤ P w 2 ^ 2 * P w 8 := by
  have h1 : P w 4 ^ 2 ≤ P w 2 * P w 6 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ w i) (fun i ↦ w i ^ 3)
    have e1 : ∑ i, w i * w i ^ 3 = P w 4 := by
      unfold P
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have e2 : ∑ i, (w i ^ 3) ^ 2 = P w 6 := by
      unfold P
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e1, e2] at h
    exact h
  have h2 : P w 6 ^ 2 ≤ P w 4 * P w 8 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ w i ^ 2) (fun i ↦ w i ^ 4)
    have e1 : ∑ i, w i ^ 2 * w i ^ 4 = P w 6 := by
      unfold P
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have e2 : ∑ i, (w i ^ 2) ^ 2 = P w 4 := by
      unfold P
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have e3 : ∑ i, (w i ^ 4) ^ 2 = P w 8 := by
      unfold P
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e1, e2, e3] at h
    exact h
  have h4 := P4_nonneg w
  have h8 := P8_nonneg w
  have h2n := P2_nonneg w
  have h6 : 0 ≤ P w 6 := P_even_nonneg w 3
  rcases h4.eq_or_lt with h0 | hpos
  · rw [← h0]
    have : (0 : ℝ) ^ 3 = 0 := by norm_num
    rw [this]
    positivity
  · -- `P4⁴ ≤ P2² P6² ≤ P2² P4 P8`, then divide by `P4 > 0`
    have ha : P w 4 ^ 4 ≤ P w 2 ^ 2 * P w 6 ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1 2
      calc P w 4 ^ 4 = (P w 4 ^ 2) ^ 2 := by ring
        _ ≤ (P w 2 * P w 6) ^ 2 := this
        _ = P w 2 ^ 2 * P w 6 ^ 2 := by ring
    have hb : P w 4 ^ 4 ≤ P w 2 ^ 2 * (P w 4 * P w 8) :=
      ha.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hc : P w 4 * P w 4 ^ 3 ≤ P w 4 * (P w 2 ^ 2 * P w 8) := by
      calc P w 4 * P w 4 ^ 3 = P w 4 ^ 4 := by ring
        _ ≤ P w 2 ^ 2 * (P w 4 * P w 8) := hb
        _ = P w 4 * (P w 2 ^ 2 * P w 8) := by ring
    exact le_of_mul_le_mul_left hc hpos

/-- **A BOUND OF THE EXCITED TRACE AT HALF THE TIME GIVES A STATE.**  Some member has
`(exp(defect/2) − 1)² ≤ w_i⁴ · (P w 2)²`. -/
theorem exists_ratio_ge_of_half_trace [Nonempty ι] (w : ι → ℝ) :
    ∃ i, (Real.exp (defect w / 2) - 1) ^ 2 ≤ w i ^ 4 * P w 2 ^ 2 := by
  obtain ⟨i, hi⟩ := exists_top_ratio w
  refine ⟨i, ?_⟩
  have h4 := P4_nonneg w
  have h8 := P8_nonneg w
  have hw0 : 0 ≤ w i ^ 4 := by positivity
  have hlow := exp_half_defect_le_one_add_P4 w
  have hexp : 1 ≤ Real.exp (defect w / 2) ∨ Real.exp (defect w / 2) < 1 := le_or_gt _ _
  -- `(P4)² ≤ w_i⁴ (P2)²`
  have hkey : P w 4 ^ 2 ≤ w i ^ 4 * P w 2 ^ 2 := by
    rcases h4.eq_or_lt with h0 | hpos
    · rw [← h0]
      have : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [this]
      positivity
    · have hcube := P4_cube_le w
      have hc : P w 4 * P w 4 ^ 2 ≤ P w 4 * (w i ^ 4 * P w 2 ^ 2) := by
        calc P w 4 * P w 4 ^ 2 = P w 4 ^ 3 := by ring
          _ ≤ P w 2 ^ 2 * P w 8 := hcube
          _ ≤ P w 2 ^ 2 * (w i ^ 4 * P w 4) := mul_le_mul_of_nonneg_left hi (by positivity)
          _ = P w 4 * (w i ^ 4 * P w 2 ^ 2) := by ring
      exact le_of_mul_le_mul_left hc hpos
  rcases hexp with h1 | h1
  · have hd0 : 0 ≤ Real.exp (defect w / 2) - 1 := by linarith
    have hd1 : Real.exp (defect w / 2) - 1 ≤ P w 4 := by linarith
    exact (pow_le_pow_left₀ hd0 hd1 2).trans hkey
  · -- then `|exp(defect/2) − 1| < 1` and the left side is below `1`... use `0 ≤ exp` instead
    have hpos := Real.exp_pos (defect w / 2)
    have hd : (Real.exp (defect w / 2) - 1) ^ 2 ≤ P w 4 ^ 2 ∨
        P w 4 ^ 2 < (Real.exp (defect w / 2) - 1) ^ 2 := le_or_gt _ _
    rcases hd with hd | hd
    · exact hd.trans hkey
    · -- impossible unless `P4 < 1 − exp`; but `exp(defect) ≥ 1` always
      exfalso
      have hge : 1 ≤ Real.exp (defect w) := by
        rw [exp_defect, le_div_iff₀ (by positivity)]
        have h84 : P w 8 ≤ P w 4 ^ 2 := by
          -- `Σ w⁸ ≤ (Σ w⁴)²` for nonnegative terms
          unfold P
          have hterm : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ w j ^ 4 := fun j _ ↦ by positivity
          have hsq := Finset.sum_sq_le_sq_sum_of_nonneg hterm
          refine le_trans (le_of_eq ?_) hsq
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        nlinarith
      have hhalf : 1 ≤ Real.exp (defect w / 2) := by
        have e : Real.exp (defect w / 2) ^ 2 = Real.exp (defect w) := by
          rw [sq, ← Real.exp_add, add_halves]
        nlinarith
      linarith

/-- **THE CONTROL: A DEFECT AT ANY LEVEL WITH EVERY EXCITED WEIGHT AS SMALL AS ONE LIKES.**  For
`s > 0` and `0 < δ ≤ 1` the family of `n` equal quarter-time ratios `δ` (with `n` the least
integer with `s ≤ n δ⁴`) has every weight `δ⁴`, excited trace at least `s`, and
`exp(defect) ≥ (1 + s)² / (1 + (s + δ⁴) δ⁴)`. -/
theorem exists_family_small_ratios {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ n : ℕ, 0 < n ∧
      (∀ i : Fin n, (fun _ : Fin n ↦ δ) i ^ 4 = δ ^ 4) ∧
      s ≤ P (fun _ : Fin n ↦ δ) 4 ∧
      (1 + s) ^ 2 / (1 + (s + δ ^ 4) * δ ^ 4) ≤ Real.exp (defect (fun _ : Fin n ↦ δ)) := by
  have hδ4 : 0 < δ ^ 4 := by positivity
  set n : ℕ := ⌈s / δ ^ 4⌉₊ with hn
  have hn_pos : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hlow : s ≤ (n : ℝ) * δ ^ 4 := by
    have h := Nat.le_ceil (s / δ ^ 4)
    rw [div_le_iff₀ hδ4] at h
    exact h
  have hup : (n : ℝ) * δ ^ 4 ≤ s + δ ^ 4 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ s / δ ^ 4 by positivity)
    have h2 : (n : ℝ) < s / δ ^ 4 + 1 := h
    have h3 : (n : ℝ) * δ ^ 4 < (s / δ ^ 4 + 1) * δ ^ 4 := mul_lt_mul_of_pos_right h2 hδ4
    have e : (s / δ ^ 4 + 1) * δ ^ 4 = s + δ ^ 4 := by field_simp
    linarith
  have eP4 : P (fun _ : Fin n ↦ δ) 4 = (n : ℝ) * δ ^ 4 := by
    unfold P
    simp
  have eP8 : P (fun _ : Fin n ↦ δ) 8 = (n : ℝ) * δ ^ 4 * δ ^ 4 := by
    unfold P
    simp
    ring
  refine ⟨n, hn_pos, fun _ ↦ rfl, by rw [eP4]; exact hlow, ?_⟩
  rw [exp_defect, eP4, eP8]
  have hx0 : 0 ≤ (n : ℝ) * δ ^ 4 := by positivity
  have hden1 : 0 < 1 + (s + δ ^ 4) * δ ^ 4 := by positivity
  have hden2 : 0 < 1 + (n : ℝ) * δ ^ 4 * δ ^ 4 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hnum : (1 + s) ^ 2 ≤ (1 + (n : ℝ) * δ ^ 4) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hden : 1 + (n : ℝ) * δ ^ 4 * δ ^ 4 ≤ 1 + (s + δ ^ 4) * δ ^ 4 := by
    have := mul_le_mul_of_nonneg_right hup hδ4.le
    linarith
  calc (1 + s) ^ 2 * (1 + (n : ℝ) * δ ^ 4 * δ ^ 4)
      ≤ (1 + (n : ℝ) * δ ^ 4) ^ 2 * (1 + (n : ℝ) * δ ^ 4 * δ ^ 4) :=
        mul_le_mul_of_nonneg_right hnum hden2.le
    _ ≤ (1 + (n : ℝ) * δ ^ 4) ^ 2 * (1 + (s + δ ^ 4) * δ ^ 4) :=
        mul_le_mul_of_nonneg_left hden (by positivity)

end Aperanton.ExcitedTrace

#print axioms Aperanton.ExcitedTrace.one_add_P4_le_exp_defect
#print axioms Aperanton.ExcitedTrace.exp_half_defect_le_one_add_P4
#print axioms Aperanton.ExcitedTrace.P4_cube_le
#print axioms Aperanton.ExcitedTrace.exists_ratio_ge_of_half_trace
#print axioms Aperanton.ExcitedTrace.exists_family_small_ratios
