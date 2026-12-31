/-
  ExpKernelShiftProbe.lean -- the ACCEPTED side of the probe of Aperanton/ExpKernelShift (the slope
  page, sections 73.4, 74.1, 75 and 76).  Seat iii-6f, 2026-11-18.

  K-ES4: `gammaTrunc β b 0 = 1/β`, at every `β > 0`.
  K-ES0: ES0 at `N = 0` on the sequences `a n = [n = 1]`, `c n = [n = 0]`, `p n = [n = 0]`, with
         `b = 1`, `X = 1`.  `kat_es0_instance` is `shift_seq` AT those sequences;
         `kat_es0_sides` says that its two sides are both `1`: on that instance the inequality of
         ES0 is an EQUALITY, at every `β > 0`.  (The shift is not lossy at its first power.)
  ES0 with ES4, used from outside as stated.
-/
import Aperanton.ExpKernelShift

set_option autoImplicit false

open Finset Aperanton.ExpKernelShift

/-- K-ES4: the value of `gammaTrunc` at `N = 0`. -/
theorem kat_gammaTrunc_zero {β : ℝ} (hβ : 0 < β) (b : ℝ) : gammaTrunc β b 0 = 1 / β := by
  change ∑ n ∈ range 1, wt β n ^ 2 * b ^ (2 * n) / wt β (n + 1) = 1 / β
  rw [Finset.sum_range_one, gamma_term hβ b 0]
  simp

/-- K-ES0, bound to the theorem: `shift_seq` at the sequences of the header. -/
theorem kat_es0_instance {β : ℝ} (hβ : 0 < β) :
    (∑ n ∈ range (0 + 1), wt β n * (if n = 0 then (1 : ℝ) else 0)) ^ 2 ≤
      gammaTrunc β 1 0 * 1 *
        ∑ n ∈ range (0 + 1 + 1), wt β n * (if n = 1 then (1 : ℝ) else 0) :=
  shift_seq hβ zero_le_one 0 (fun n ↦ if n = 1 then 1 else 0) (fun n ↦ if n = 0 then 1 else 0)
    (fun n ↦ if n = 0 then 1 else 0)
    (fun n ↦ by split_ifs <;> norm_num)
    (fun n ↦ by split_ifs <;> norm_num)
    (fun n ↦ by by_cases h : n = 0 <;> simp [h])

/-- K-ES0: the two sides of that instance are both `1`. -/
theorem kat_es0_sides {β : ℝ} (hβ : 0 < β) :
    (∑ n ∈ range (0 + 1), wt β n * (if n = 0 then (1 : ℝ) else 0)) ^ 2 = 1 ∧
      gammaTrunc β 1 0 * 1 *
        (∑ n ∈ range (0 + 1 + 1), wt β n * (if n = 1 then (1 : ℝ) else 0)) = 1 := by
  have h0 : wt β 0 = 1 := by simp [wt]
  have h1 : wt β 1 = β := by simp [wt]
  have hβ0 : β ≠ 0 := hβ.ne'
  refine ⟨by simp [h0], ?_⟩
  rw [kat_gammaTrunc_zero hβ 1]
  simp [h1, hβ0]

/-- ES0 with ES4, used from outside as stated. -/
example {β b X : ℝ} (hβ : 0 < β) (hX : 0 ≤ X) (N : ℕ) (a c p : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hc : ∀ n, c n ≤ b ^ (2 * n) * X)
    (hp : ∀ n, p n ^ 2 ≤ a (n + 1) * c n) :
    (∑ n ∈ range (N + 1), wt β n * p n) ^ 2 ≤
      (1 + β * b ^ 2) * Real.exp (β * b ^ 2) / β * X *
        ∑ n ∈ range (N + 1 + 1), wt β n * a n :=
  shift_seq_le hβ hX N a c p ha hc hp

#print axioms kat_gammaTrunc_zero
#print axioms kat_es0_instance
#print axioms kat_es0_sides
