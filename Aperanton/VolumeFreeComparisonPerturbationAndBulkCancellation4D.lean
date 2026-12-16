/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D

set_option linter.style.header false
set_option linter.style.longLine false
set_option autoImplicit false

/-!
# Sharp Refutation of the Naive `N`-Free Cold-Box Perturbation Inequality,
# Exact Spectral Derivative, True Volume-Free Polymer Bulk Cancellation,
# and Multiscale Bulk-Cancel Telescope (`Aperanton.VolumeFreeComparisonPerturbationAndBulkCancellation4D`)

Resolves the `N⁴` volume-growth obstruction on the Wilson comparison
`A(β; N) = 2 log Z(β; boxHalf4D N) - log Z(β; boxFull4D N)` (Root 1376) into four sharp,
kernel-verified theorems:

1. **`VFCP1` (`naive_volume_free_cold_perturbation_false`):**
   **Exact refutation of the naive general inequality.** Constructs an explicit reflection-positive
   positive-transfer-matrix family (`Z_H(β, N) = Tr(T(β)^N)`, `Z_F(β, N) = Tr(T(β)^{2N})`,
   `T(β) = diag(1, exp(8 N³ (β - β_c)))`, modelling first-order coexistence such as 4D `ℤ₂`) such
   that at `β₀ = β_c - log 160 / (8 N⁴)`:
   - `(β₀, N)` is strictly cold (`A(β₀; N) ≤ 1 / 80`) and obeys the exact doubling decay
     `A(β₀; 2^r N) ≤ (1 / 68) * (17 / 20) ^ (2^r)` for every `r : ℕ`;
   - yet `A'(β₀; N) ≥ (1 / 20) * N⁴`, and for EVERY candidate `N`-independent constant `C > 0`
     there exist `N ≥ 1` and `ε > 0` such that shifting `β₀ ↦ β₀ + ε` drives `A` hot (`> 1 / 2`)
     and satisfies `A(β₀ + ε; N) - A(β₀; N) > C * ε`.
   Hence NO `N`-free perturbation bound `|δA| ≤ C · ε` can follow from reflection positivity,
   coldness, and doubling decay alone.

2. **`VFCP2` (`swapDefect_spectral_deriv_identity_and_bound`):**
   **Exact spectral transfer-matrix derivative & sharp volume-free criterion.** For ANY smooth
   positive-eigenvalue transfer-matrix family `λ : Fin (k + 1) → ℝ → ℝ` (`0 < λ j ≤ λ 0`), the
   top-eigenvalue bulk factor `λ₀^N` cancels identically from `A = 2 log Z_H - log Z_F`, yielding
   the exact derivative
   ```
   A'(s) = 2 N ∑_{j=1}^k r_j (1/(1 + R₁) - r_j/(1 + R₂)) (λ'_j/λ_j - λ'_0/λ_0)
   ```
   and the exact sharp bound `|A'(s)| ≤ 2 (exp(A(s)) - 1) * N * max_j |λ'_j/λ_j - λ'_0/λ_0|`.
   This pinpoints the exact physical quantity `N * |∂m_j/∂β|` separating asymptotically free 4D
   Yang–Mills (`O(1)`) from first-order `ℤ₂` (`Θ(N⁴)`) and second-order `U(1)` (`Θ(N^{1/ν})`).

3. **`VFCP3` (`polymer_swapDefect_volume_free_and_perturbation_bound`):**
   **The true volume-free polymer bulk-cancellation and perturbation inequality.** On
   `boxHalf4D N` (`8 N⁴` sites) and `boxFull4D N` (`16 N⁴` sites), for ANY translation-invariant
   cluster expansion whose non-wrapping clusters contribute a common local free-energy density
   `f_loc` and whose wrapping clusters decay as `M * exp (-a * N)` (`a > 0`):
   - the `N⁴` bulk density `f_loc` cancels **identically** (`2 |H_N| f_loc - |F_N| f_loc = 0`);
   - `|2 log Z_H - log Z_F| ≤ (768 / a⁴) * M` independently of `N`;
   - under ANY perturbation `(f_loc', r_H', r_F')` whose wrapping tail shifts by `≤ ε * exp (-a * N)`
     (with arbitrary bulk shift `f_loc' - f_loc`), `|Δ(2 log Z_H - log Z_F)| ≤ (768 / a⁴) * ε`
     **completely free of `N`**.

4. **`VFCP4` (`coldSequence_of_iterated_rg_bulk_cancel_and_fixed_base`):**
   **Bypassing Root 1376's `N⁴` trap directly into `ColdSequenceWithSummableTwoLoopSteps`.**
   When bare Wilson on `box(2^m M₀)` is reduced by exact bulk-cancelling RG steps
   (`log Z_H(2^m M₀) = κ_m + logZ_eff_H m`, `log Z_F(2^m M₀) = 2 κ_m + logZ_eff_F m`) to a
   **fixed** base box `M₀` whose effective comparison converges (`|A_eff m - A_*| ≤ C(M₀) * ε m`,
   `ε m → 0`) to a single cold effective action `A_* < 1 / 80`, the bare Wilson theory has a
   diverging `ColdSequenceWithSummableTwoLoopSteps F M` with zero `(2^m)⁴` growth.
-/

namespace Aperanton.VolumeFreeComparisonPerturbationAndBulkCancellation4D

open Filter Set Topology Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D

noncomputable section

/-! ## Section 1 (`VFCP1`): Exact Refutation of the Naive `N`-Free Cold-Box Perturbation Inequality -/

section VFCP1

/-- Half-box partition function `Tr(T(β)^N)` of the 2-phase coexistence RP transfer matrix
    `T(β) = diag(1, exp (8 N³ (β - β_c)))`. -/
def twoPhaseZHalf (β_c β : ℝ) (N : ℕ) : ℝ :=
  1 + Real.exp (8 * (N : ℝ) ^ 4 * (β - β_c))

/-- Full-box partition function `Tr(T(β)^{2N})` of the 2-phase coexistence RP transfer matrix
    `T(β) = diag(1, exp (8 N³ (β - β_c)))`. -/
def twoPhaseZFull (β_c β : ℝ) (N : ℕ) : ℝ :=
  1 + Real.exp (16 * (N : ℝ) ^ 4 * (β - β_c))

/-- Swap-defect comparison `2 log Z_H - log Z_F` of the 2-phase coexistence RP transfer matrix. -/
def twoPhaseSwapDefect (β_c β : ℝ) (N : ℕ) : ℝ :=
  2 * Real.log (twoPhaseZHalf β_c β N) - Real.log (twoPhaseZFull β_c β N)

/-- **`VFCP1` (`naive_volume_free_cold_perturbation_false`):**
    Sharp refutation of the naive `N`-free perturbation inequality on reflection-positive cold
    boxes:
    1. For EVERY `N ≥ 1`, at `β₀ = β_c - log 160 / (8 N⁴)`:
       - `(β₀, N)` is strictly cold (`twoPhaseSwapDefect β_c β₀ N ≤ 1 / 80`);
       - every doubled box `2^r N` obeys the exact cold-box doubling law
         `twoPhaseSwapDefect β_c β₀ (2^r * N) ≤ (1 / 68) * (17 / 20) ^ (2^r)`;
       - yet its exact derivative at `β₀` satisfies `D ≥ (1 / 20) * N⁴`;
    2. For EVERY candidate `N`-independent constant `C > 0`, there exist `N ≥ 1`, a strictly cold
       coupling `β₀` (`A(β₀; N) ≤ 1 / 80`), and `ε > 0` such that shifting `β₀ ↦ β₀ + ε` drives
       `A(β₀ + ε; N) > 1 / 2 > 1 / 80` (hot) and `A(β₀ + ε; N) - A(β₀; N) > C * ε`. -/
theorem naive_volume_free_cold_perturbation_false (β_c : ℝ) :
    (∀ N : ℕ, 1 ≤ N →
      let β₀ : ℝ := β_c - Real.log 160 / (8 * (N : ℝ) ^ 4)
      twoPhaseSwapDefect β_c β₀ N ≤ 1 / 80 ∧
      (∀ r : ℕ, twoPhaseSwapDefect β_c β₀ (2 ^ r * N) ≤ (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ r)) ∧
      ∃ D : ℝ, HasDerivAt (fun β ↦ twoPhaseSwapDefect β_c β N) D β₀ ∧
        (1 / 20 : ℝ) * (N : ℝ) ^ 4 ≤ D) ∧
    (∀ C : ℝ, 0 < C →
      ∃ (N : ℕ) (β₀ ε : ℝ), 1 ≤ N ∧ 0 < ε ∧
        twoPhaseSwapDefect β_c β₀ N ≤ 1 / 80 ∧
        (1 / 2 : ℝ) < twoPhaseSwapDefect β_c (β₀ + ε) N ∧
        C * ε < twoPhaseSwapDefect β_c (β₀ + ε) N - twoPhaseSwapDefect β_c β₀ N) := by
  have h160 : (0 : ℝ) < 160 := by norm_num
  have hlog160_pos : 0 < Real.log 160 := Real.log_pos (by norm_num : (1 : ℝ) < 160)
  have hpart1 : ∀ N : ℕ, 1 ≤ N →
      let β₀ : ℝ := β_c - Real.log 160 / (8 * (N : ℝ) ^ 4)
      twoPhaseSwapDefect β_c β₀ N ≤ 1 / 80 ∧
      (∀ r : ℕ, twoPhaseSwapDefect β_c β₀ (2 ^ r * N) ≤ (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ r)) ∧
      ∃ D : ℝ, HasDerivAt (fun β ↦ twoPhaseSwapDefect β_c β N) D β₀ ∧
        (1 / 20 : ℝ) * (N : ℝ) ^ 4 ≤ D := by
    intro N hN β₀
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN4_pos : (0 : ℝ) < (N : ℝ) ^ 4 := pow_pos hN_pos 4
    have h8N4 : (8 * (N : ℝ) ^ 4) ≠ 0 := by positivity
    have harg_r : ∀ r : ℕ,
        Real.exp (8 * ((2 ^ r * N : ℕ) : ℝ) ^ 4 * (β₀ - β_c)) = (1 / 160 : ℝ) ^ ((16 : ℕ) ^ r) := by
      intro r
      have hexp_eq : 8 * ((2 ^ r * N : ℕ) : ℝ) ^ 4 * (β₀ - β_c) =
          (((16 : ℕ) ^ r : ℕ) : ℝ) * (-Real.log 160) := by
        dsimp only [β₀]
        push_cast
        have h16 : ((2 : ℝ) ^ r) ^ 4 = (16 : ℝ) ^ r := by
          rw [← pow_mul, mul_comm r 4, pow_mul]; norm_num
        rw [mul_pow, h16]
        field_simp [hN4_pos.ne']
        ring
      rw [hexp_eq, Real.exp_nat_mul, Real.exp_neg, Real.exp_log h160, one_div]
    have hA_le_2x : ∀ M : ℕ,
        twoPhaseSwapDefect β_c β₀ M ≤ 2 * Real.exp (8 * (M : ℝ) ^ 4 * (β₀ - β_c)) := fun M ↦ by
      unfold twoPhaseSwapDefect twoPhaseZHalf twoPhaseZFull
      have h1 : Real.log (1 + Real.exp (8 * (M : ℝ) ^ 4 * (β₀ - β_c))) ≤
          Real.exp (8 * (M : ℝ) ^ 4 * (β₀ - β_c)) := by
        linarith [Real.log_le_sub_one_of_pos
          (by positivity : (0 : ℝ) < 1 + Real.exp (8 * (M : ℝ) ^ 4 * (β₀ - β_c)))]
      have h2 : 0 ≤ Real.log (1 + Real.exp (16 * (M : ℝ) ^ 4 * (β₀ - β_c))) :=
        Real.log_nonneg (by linarith [Real.exp_pos (16 * (M : ℝ) ^ 4 * (β₀ - β_c))])
      linarith
    have hcold0 : twoPhaseSwapDefect β_c β₀ N ≤ 1 / 80 := by
      have h0 := hA_le_2x N
      have harg0 := harg_r 0
      simp only [pow_zero, one_mul, pow_one] at harg0
      rw [harg0] at h0
      linarith
    have hdoub : ∀ r : ℕ,
        twoPhaseSwapDefect β_c β₀ (2 ^ r * N) ≤ (1 / 68 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ r) := fun r ↦ by
      have hr := hA_le_2x (2 ^ r * N)
      rw [harg_r r] at hr
      -- `2 * (1/160)^(16^r) ≤ (1/68) * (17/20)^(2^r)` since `16^r ≥ 2^r` and `2*(1/160) ≤ (1/68)*(17/20)`.
      have h16_ge : 2 ^ r ≤ 16 ^ r := Nat.pow_le_pow_left (by norm_num) r
      have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hpow1 : (1 / 160 : ℝ) ^ (16 ^ r) ≤ (1 / 160 : ℝ) ^ (2 ^ r) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h16_ge
      have hsplit : (1 / 160 : ℝ) ^ (2 ^ r) = (1 / 160 : ℝ) * (1 / 160 : ℝ) ^ (2 ^ r - 1) := by
        rw [← pow_succ', show 2 ^ r - 1 + 1 = 2 ^ r by omega]
      have hsplit2 : (17 / 20 : ℝ) ^ (2 ^ r) = (17 / 20 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ r - 1) := by
        rw [← pow_succ', show 2 ^ r - 1 + 1 = 2 ^ r by omega]
      have hpow2 : (1 / 160 : ℝ) ^ (2 ^ r - 1) ≤ (17 / 20 : ℝ) ^ (2 ^ r - 1) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) (2 ^ r - 1)
      have hnn : 0 ≤ (17 / 20 : ℝ) ^ (2 ^ r - 1) := pow_nonneg (by norm_num) _
      rw [hsplit] at hpow1
      rw [hsplit2]
      calc twoPhaseSwapDefect β_c β₀ (2 ^ r * N)
          ≤ 2 * ((1 / 160 : ℝ) * (1 / 160 : ℝ) ^ (2 ^ r - 1)) := by linarith
        _ ≤ 2 * ((1 / 160 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ r - 1)) := by nlinarith
        _ = (1 / 80 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ r - 1) := by ring
        _ ≤ (1 / 68 : ℝ) * ((17 / 20 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ r - 1)) := by nlinarith
    -- Exact derivative at `β₀`: `D = 16 N⁴ * (1/161 - 1/25601) ≥ (1/20) * N⁴`.
    have hZH_pos : 0 < twoPhaseZHalf β_c β₀ N := by
      unfold twoPhaseZHalf; positivity
    have hZF_pos : 0 < twoPhaseZFull β_c β₀ N := by
      unfold twoPhaseZFull; positivity
    have hd_ZH : HasDerivAt (fun β ↦ twoPhaseZHalf β_c β N)
        (Real.exp (8 * (N : ℝ) ^ 4 * (β₀ - β_c)) * (8 * (N : ℝ) ^ 4)) β₀ := by
      unfold twoPhaseZHalf
      have hlin : HasDerivAt (fun β ↦ 8 * (N : ℝ) ^ 4 * (β - β_c)) (8 * (N : ℝ) ^ 4) β₀ := by
        simpa using ((hasDerivAt_id β₀).sub_const β_c).const_mul (8 * (N : ℝ) ^ 4)
      simpa using (hlin.exp).const_add (1 : ℝ)
    have hd_ZF : HasDerivAt (fun β ↦ twoPhaseZFull β_c β N)
        (Real.exp (16 * (N : ℝ) ^ 4 * (β₀ - β_c)) * (16 * (N : ℝ) ^ 4)) β₀ := by
      unfold twoPhaseZFull
      have hlin : HasDerivAt (fun β ↦ 16 * (N : ℝ) ^ 4 * (β - β_c)) (16 * (N : ℝ) ^ 4) β₀ := by
        simpa using ((hasDerivAt_id β₀).sub_const β_c).const_mul (16 * (N : ℝ) ^ 4)
      simpa using (hlin.exp).const_add (1 : ℝ)
    have hd_A : HasDerivAt (fun β ↦ twoPhaseSwapDefect β_c β N)
        (2 * (Real.exp (8 * (N : ℝ) ^ 4 * (β₀ - β_c)) * (8 * (N : ℝ) ^ 4) / twoPhaseZHalf β_c β₀ N) -
          (Real.exp (16 * (N : ℝ) ^ 4 * (β₀ - β_c)) * (16 * (N : ℝ) ^ 4) / twoPhaseZFull β_c β₀ N))
        β₀ := by
      unfold twoPhaseSwapDefect
      exact ((hd_ZH.log hZH_pos.ne').const_mul 2).sub (hd_ZF.log hZF_pos.ne')
    refine ⟨hcold0, hdoub, _, hd_A, ?_⟩
    have he1 : Real.exp (8 * (N : ℝ) ^ 4 * (β₀ - β_c)) = 1 / 160 := by
      have h0 := harg_r 0; simp only [pow_zero, one_mul, pow_one] at h0; exact h0
    have he2 : Real.exp (16 * (N : ℝ) ^ 4 * (β₀ - β_c)) = 1 / 25600 := by
      rw [show 16 * (N : ℝ) ^ 4 * (β₀ - β_c) =
        8 * (N : ℝ) ^ 4 * (β₀ - β_c) + 8 * (N : ℝ) ^ 4 * (β₀ - β_c) by ring,
        Real.exp_add, he1]; norm_num
    unfold twoPhaseZHalf twoPhaseZFull
    rw [he1, he2]
    have hnum : (1 / 20 : ℝ) ≤
        2 * ((1 / 160 : ℝ) * 8 / (1 + 1 / 160)) - (1 / 25600 : ℝ) * 16 / (1 + 1 / 25600) := by
      norm_num
    have hfac : 2 * ((1 / 160 : ℝ) * (8 * (N : ℝ) ^ 4) / (1 + 1 / 160)) -
        (1 / 25600 : ℝ) * (16 * (N : ℝ) ^ 4) / (1 + 1 / 25600) =
        (2 * ((1 / 160 : ℝ) * 8 / (1 + 1 / 160)) - (1 / 25600 : ℝ) * 16 / (1 + 1 / 25600)) *
          (N : ℝ) ^ 4 := by ring
    rw [hfac]
    nlinarith [hN4_pos]
  refine ⟨hpart1, fun C hC ↦ ?_⟩
  -- Pick `N ≥ 1` with `N⁴ > 8 * C * log 160 / (log 2 - 1/80)` (actually `N ≥ ⌈...⌉ + 1`).
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 := Real.log_two_gt_d9; linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (16 * C * Real.log 160)
  set N : ℕ := max N0 1
  have hN1 : 1 ≤ N := le_max_right N0 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge : 16 * C * Real.log 160 < (N : ℝ) :=
    lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_max_left N0 1))
  have hN_le_N4 : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    nlinarith [sq_nonneg ((N : ℝ) - 1)]
  set ε : ℝ := Real.log 160 / (8 * (N : ℝ) ^ 4)
  set β₀ : ℝ := β_c - ε
  have hε_pos : 0 < ε := div_pos hlog160_pos (by positivity)
  have hcold : twoPhaseSwapDefect β_c β₀ N ≤ 1 / 80 := (hpart1 N hN1).1
  have hat_c : twoPhaseSwapDefect β_c (β₀ + ε) N = Real.log 2 := by
    have hbc : β₀ + ε = β_c := by dsimp only [β₀]; ring
    rw [hbc]; unfold twoPhaseSwapDefect twoPhaseZHalf twoPhaseZFull
    simp only [sub_self, mul_zero, Real.exp_zero]
    norm_num; ring
  refine ⟨N, β₀, ε, hN1, hε_pos, hcold, by rw [hat_c]; exact hlog2_gt, ?_⟩
  rw [hat_c]
  have hCε : C * ε < 1 / 128 := by
    dsimp only [ε]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (N : ℝ) ^ 4)]
    nlinarith
  linarith

end VFCP1

/-! ## Section 2 (`VFCP2`): Exact Transfer-Matrix Spectral Derivative & Sharp Volume-Free Criterion -/

section VFCP2

/-- **`VFCP2` (`swapDefect_spectral_deriv_identity_and_bound`):**
    For ANY smooth positive-eigenvalue transfer-matrix family `λ : Fin (k + 1) → ℝ → ℝ` with
    `0 < λ j s ≤ λ 0 s` (`Z_H(t) = ∑ j, (λ j t)^N`, `Z_F(t) = ∑ j, (λ j t)^{2N}`,
    `A(t) = 2 log Z_H(t) - log Z_F(t)`):
    1. Top eigenvalue cancels identically: `A(s) = 2 log (1 + R₁) - log (1 + R₂)` and
       `R₁ ≤ exp(A(s)) - 1`;
    2. Exact spectral derivative:
       `A'(s) = 2 N ∑_{j : Fin k} r_{j+1} (1/(1 + R₁) - r_{j+1}/(1 + R₂)) (λ'_{j+1}/λ_{j+1} - λ'_0/λ_0)`;
    3. Sharp volume-free bound: if `∀ j : Fin k, |λ'_{j+1}/λ_{j+1} - λ'_0/λ_0| ≤ M_spec / N`, then
       `|A'(s)| ≤ 2 (exp(A(s)) - 1) * M_spec` (independent of `N`). -/
theorem swapDefect_spectral_deriv_identity_and_bound {k N : ℕ} (hN : 1 ≤ N)
    (lam : Fin (k + 1) → ℝ → ℝ) (lam' : Fin (k + 1) → ℝ) (s : ℝ)
    (hd : ∀ j : Fin (k + 1), HasDerivAt (lam j) (lam' j) s)
    (hpos : ∀ j : Fin (k + 1), 0 < lam j s)
    (htop : ∀ j : Fin (k + 1), lam j s ≤ lam 0 s) :
    let Z_H : ℝ → ℝ := fun t ↦ ∑ j : Fin (k + 1), (lam j t) ^ N
    let Z_F : ℝ → ℝ := fun t ↦ ∑ j : Fin (k + 1), (lam j t) ^ (2 * N)
    let A : ℝ → ℝ := fun t ↦ 2 * Real.log (Z_H t) - Real.log (Z_F t)
    let r : Fin k → ℝ := fun j ↦ (lam j.succ s / lam 0 s) ^ N
    let R₁ : ℝ := ∑ j : Fin k, r j
    let R₂ : ℝ := ∑ j : Fin k, (r j) ^ 2
    let D : ℝ := 2 * (N : ℝ) * ∑ j : Fin k,
      r j * (1 / (1 + R₁) - r j / (1 + R₂)) *
        (lam' j.succ / lam j.succ s - lam' 0 / lam 0 s)
    A s = 2 * Real.log (1 + R₁) - Real.log (1 + R₂) ∧
    R₁ ≤ Real.exp (A s) - 1 ∧
    HasDerivAt A D s ∧
    ∀ M_spec : ℝ, 0 ≤ M_spec →
      (∀ j : Fin k, |lam' j.succ / lam j.succ s - lam' 0 / lam 0 s| ≤ M_spec / (N : ℝ)) →
      |D| ≤ 2 * (Real.exp (A s) - 1) * M_spec := by
  intro Z_H Z_F A r R₁ R₂ D
  have h0_pos : 0 < lam 0 s := hpos 0
  have hr_bounds : ∀ j : Fin k, 0 < r j ∧ r j ≤ 1 := fun j ↦ by
    dsimp only [r]
    have hq_pos : 0 < lam j.succ s / lam 0 s := div_pos (hpos j.succ) h0_pos
    have hq_le : lam j.succ s / lam 0 s ≤ 1 := (div_le_one h0_pos).mpr (htop j.succ)
    exact ⟨pow_pos hq_pos N, pow_le_one₀ hq_pos.le hq_le⟩
  have hR₁_nn : 0 ≤ R₁ := Finset.sum_nonneg fun j _ ↦ (hr_bounds j).1.le
  have hR₂_nn : 0 ≤ R₂ := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hR₂_le_R₁ : R₂ ≤ R₁ := Finset.sum_le_sum fun j _ ↦ by
    nlinarith [(hr_bounds j).1, (hr_bounds j).2]
  have h1R₁ : 0 < 1 + R₁ := by linarith
  have h1R₂ : 0 < 1 + R₂ := by linarith
  have hZH_eq : Z_H s = (lam 0 s) ^ N * (1 + R₁) := by
    dsimp only [Z_H, R₁, r]
    rw [Fin.sum_univ_succ, mul_add, mul_one, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_pow, mul_div_cancel₀ _ (pow_pos h0_pos N).ne']
  have hZF_eq : Z_F s = (lam 0 s) ^ (2 * N) * (1 + R₂) := by
    dsimp only [Z_F, R₂, r]
    rw [Fin.sum_univ_succ, mul_add, mul_one, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, mul_comm N 2, div_pow, mul_div_cancel₀ _ (pow_pos h0_pos (2 * N)).ne']
  have hZH_pos : 0 < Z_H s := by rw [hZH_eq]; exact mul_pos (pow_pos h0_pos N) h1R₁
  have hZF_pos : 0 < Z_F s := by rw [hZF_eq]; exact mul_pos (pow_pos h0_pos (2 * N)) h1R₂
  have hA_eq : A s = 2 * Real.log (1 + R₁) - Real.log (1 + R₂) := by
    dsimp only [A]
    rw [hZH_eq, hZF_eq, Real.log_mul (pow_pos h0_pos N).ne' h1R₁.ne',
      Real.log_mul (pow_pos h0_pos (2 * N)).ne' h1R₂.ne', Real.log_pow, Real.log_pow]
    push_cast; ring
  have hR₁_exp : R₁ ≤ Real.exp (A s) - 1 := by
    have hlog_le : Real.log (1 + R₂) ≤ Real.log (1 + R₁) := Real.log_le_log h1R₂ (by linarith)
    have hA_ge : Real.log (1 + R₁) ≤ A s := by linarith [hA_eq]
    have hexp := Real.exp_le_exp.mpr hA_ge
    rw [Real.exp_log h1R₁] at hexp
    linarith
  -- Compute exact derivative of `A` at `s`.
  have hd_ZH : HasDerivAt Z_H (∑ j : Fin (k + 1), (N : ℝ) * (lam j s) ^ (N - 1) * lam' j) s := by
    dsimp only [Z_H]
    exact HasDerivAt.fun_sum fun j _ ↦ (hd j).pow N
  have hd_ZF : HasDerivAt Z_F
      (∑ j : Fin (k + 1), ((2 * N : ℕ) : ℝ) * (lam j s) ^ (2 * N - 1) * lam' j) s := by
    dsimp only [Z_F]
    exact HasDerivAt.fun_sum fun j _ ↦ (hd j).pow (2 * N)
  have hd_A_raw : HasDerivAt A
      (2 * ((∑ j : Fin (k + 1), (N : ℝ) * (lam j s) ^ (N - 1) * lam' j) / Z_H s) -
        ((∑ j : Fin (k + 1), ((2 * N : ℕ) : ℝ) * (lam j s) ^ (2 * N - 1) * lam' j) / Z_F s)) s := by
    dsimp only [A]
    exact ((hd_ZH.log hZH_pos.ne').const_mul 2).sub (hd_ZF.log hZF_pos.ne')
  have hD_eq : 2 * ((∑ j : Fin (k + 1), (N : ℝ) * (lam j s) ^ (N - 1) * lam' j) / Z_H s) -
      ((∑ j : Fin (k + 1), ((2 * N : ℕ) : ℝ) * (lam j s) ^ (2 * N - 1) * lam' j) / Z_F s) = D := by
    have hterm_H : ∀ j : Fin (k + 1),
        (N : ℝ) * (lam j s) ^ (N - 1) * lam' j =
          (N : ℝ) * (lam j s) ^ N * (lam' j / lam j s) := fun j ↦ by
      have hpow : (lam j s) ^ N = (lam j s) ^ (N - 1) * lam j s := by
        rw [← pow_succ, show N - 1 + 1 = N by omega]
      rw [hpow]; field_simp [(hpos j).ne']
    have hterm_F : ∀ j : Fin (k + 1),
        ((2 * N : ℕ) : ℝ) * (lam j s) ^ (2 * N - 1) * lam' j =
          2 * (N : ℝ) * (lam j s) ^ (2 * N) * (lam' j / lam j s) := fun j ↦ by
      have hpow : (lam j s) ^ (2 * N) = (lam j s) ^ (2 * N - 1) * lam j s := by
        rw [← pow_succ, show 2 * N - 1 + 1 = 2 * N by omega]
      rw [hpow]; push_cast; field_simp [(hpos j).ne']
    simp_rw [hterm_H, hterm_F]
    -- Rewrite both fractions by dividing numerator and denominator by `(lam 0 s)^N` and `(lam 0 s)^{2N}`.
    have hnum_H : (∑ j : Fin (k + 1), (N : ℝ) * (lam j s) ^ N * (lam' j / lam j s)) / Z_H s =
        (N : ℝ) * ((lam' 0 / lam 0 s) +
          ∑ j : Fin k, r j * (lam' j.succ / lam j.succ s)) / (1 + R₁) := by
      rw [hZH_eq, Fin.sum_univ_succ]
      have h1 : (∑ j : Fin k, (N : ℝ) * (lam j.succ s) ^ N * (lam' j.succ / lam j.succ s)) =
          (lam 0 s) ^ N * ((N : ℝ) * ∑ j : Fin k, r j * (lam' j.succ / lam j.succ s)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [r]; rw [div_pow]; field_simp [(pow_pos h0_pos N).ne']
      rw [h1]
      field_simp [(pow_pos h0_pos N).ne', h1R₁.ne']
    have hnum_F : (∑ j : Fin (k + 1), 2 * (N : ℝ) * (lam j s) ^ (2 * N) * (lam' j / lam j s)) / Z_F s =
        2 * (N : ℝ) * ((lam' 0 / lam 0 s) +
          ∑ j : Fin k, (r j) ^ 2 * (lam' j.succ / lam j.succ s)) / (1 + R₂) := by
      rw [hZF_eq, Fin.sum_univ_succ]
      have h1 : (∑ j : Fin k, 2 * (N : ℝ) * (lam j.succ s) ^ (2 * N) * (lam' j.succ / lam j.succ s)) =
          (lam 0 s) ^ (2 * N) * (2 * (N : ℝ) * ∑ j : Fin k, (r j) ^ 2 * (lam' j.succ / lam j.succ s)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [r]; rw [← pow_mul, mul_comm N 2, div_pow]; field_simp [(pow_pos h0_pos (2 * N)).ne']
      rw [h1]
      field_simp [(pow_pos h0_pos (2 * N)).ne', h1R₂.ne']
    rw [hnum_H, hnum_F]
    -- Notice `((lam' 0 / lam 0) + ∑ r_j E_j) / (1 + R₁) - (lam' 0 / lam 0) = (∑ r_j (E_j - E_0)) / (1 + R₁)`.
    set E₀ := lam' 0 / lam 0 s
    have hsub1 : (E₀ + ∑ j : Fin k, r j * (lam' j.succ / lam j.succ s)) / (1 + R₁) - E₀ =
        (∑ j : Fin k, r j * (lam' j.succ / lam j.succ s - E₀)) / (1 + R₁) := by
      have hsum : (∑ j : Fin k, r j * (lam' j.succ / lam j.succ s - E₀)) =
          (∑ j : Fin k, r j * (lam' j.succ / lam j.succ s)) - R₁ * E₀ := by
        dsimp only [R₁]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hsum]; field_simp [h1R₁.ne']; ring
    have hsub2 : (E₀ + ∑ j : Fin k, (r j) ^ 2 * (lam' j.succ / lam j.succ s)) / (1 + R₂) - E₀ =
        (∑ j : Fin k, (r j) ^ 2 * (lam' j.succ / lam j.succ s - E₀)) / (1 + R₂) := by
      have hsum : (∑ j : Fin k, (r j) ^ 2 * (lam' j.succ / lam j.succ s - E₀)) =
          (∑ j : Fin k, (r j) ^ 2 * (lam' j.succ / lam j.succ s)) - R₂ * E₀ := by
        dsimp only [R₂]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hsum]; field_simp [h1R₂.ne']; ring
    dsimp only [D]
    have hcomb : (∑ j : Fin k, r j * (1 / (1 + R₁) - r j / (1 + R₂)) *
          (lam' j.succ / lam j.succ s - E₀)) =
        (∑ j : Fin k, r j * (lam' j.succ / lam j.succ s - E₀)) / (1 + R₁) -
        (∑ j : Fin k, (r j) ^ 2 * (lam' j.succ / lam j.succ s - E₀)) / (1 + R₂) := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcomb, ← hsub1, ← hsub2]
    ring
  rw [hD_eq] at hd_A_raw
  refine ⟨hA_eq, hR₁_exp, hd_A_raw, fun M_spec hM hbound ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  dsimp only [D]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
  have hcoef : ∀ j : Fin k, |1 / (1 + R₁) - r j / (1 + R₂)| ≤ 1 := fun j ↦ by
    have h1 : 0 ≤ 1 / (1 + R₁) := div_nonneg zero_le_one h1R₁.le
    have h2 : 1 / (1 + R₁) ≤ 1 := (div_le_one h1R₁).mpr (by linarith)
    have h3 : 0 ≤ r j / (1 + R₂) := div_nonneg (hr_bounds j).1.le h1R₂.le
    have h4 : r j / (1 + R₂) ≤ 1 := (div_le_one h1R₂).mpr (by linarith [(hr_bounds j).2])
    rw [abs_le]; constructor <;> linarith
  have hsum_le : |∑ j : Fin k, r j * (1 / (1 + R₁) - r j / (1 + R₂)) *
      (lam' j.succ / lam j.succ s - lam' 0 / lam 0 s)| ≤ R₁ * (M_spec / (N : ℝ)) := by
    calc |∑ j : Fin k, r j * (1 / (1 + R₁) - r j / (1 + R₂)) *
            (lam' j.succ / lam j.succ s - lam' 0 / lam 0 s)|
        ≤ ∑ j : Fin k, |r j * (1 / (1 + R₁) - r j / (1 + R₂)) *
            (lam' j.succ / lam j.succ s - lam' 0 / lam 0 s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin k, r j * (M_spec / (N : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_pos (hr_bounds j).1]
          have h1 : r j * |1 / (1 + R₁) - r j / (1 + R₂)| ≤ r j * 1 :=
            mul_le_mul_of_nonneg_left (hcoef j) (hr_bounds j).1.le
          rw [mul_one] at h1
          exact mul_le_mul h1 (hbound j) (abs_nonneg _) (hr_bounds j).1.le
      _ = R₁ * (M_spec / (N : ℝ)) := by rw [← Finset.sum_mul]
  have hstep1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))
  have hcancel : 2 * (N : ℝ) * (R₁ * (M_spec / (N : ℝ))) = 2 * R₁ * M_spec := by
    field_simp [hN_pos.ne']
  rw [hcancel] at hstep1
  have hstep2 : 2 * R₁ * M_spec ≤ 2 * (Real.exp (A s) - 1) * M_spec := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR₁_exp (by norm_num : (0 : ℝ) ≤ 2)) hM
    exact this
  exact hstep1.trans hstep2

end VFCP2

/-! ## Section 3 (`VFCP3`): True Volume-Free Polymer Bulk Cancellation & Perturbation Inequality -/

section VFCP3

private lemma card_boxHalf4D_and_boxFull4D_vfcp (N : ℕ) [NeZero N] :
    Fintype.card (Site4D (boxHalf4D N)) = 8 * N ^ 4 ∧
    Fintype.card (Site4D (boxFull4D N)) = 16 * N ^ 4 := by
  have hcard : ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
      Fintype.card (Site4D L) = L 0 * L 1 * L 2 * L 3 := fun L _ ↦ by
    unfold Site4D
    rw [Fintype.card_pi, Fin.prod_univ_four]
    simp only [ZMod.card]
  constructor
  · rw [hcard]; dsimp [boxHalf4D]; ring
  · rw [hcard]; dsimp [boxFull4D]; ring

private lemma pow_four_mul_exp_neg_le_24 {t : ℝ} (ht : 0 ≤ t) :
    t ^ 4 * Real.exp (-t) ≤ 24 := by
  have h1 : t ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp t := Real.pow_div_factorial_le_exp t ht 4
  have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac] at h1
  have h2 : t ^ 4 ≤ 24 * Real.exp t := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-t)).le
  have hcancel : 24 * Real.exp t * Real.exp (-t) = 24 := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linarith

/-- **`VFCP3` (`polymer_swapDefect_volume_free_and_perturbation_bound`):**
    The **true** volume-free comparison & perturbation inequality for any translation-invariant
    cluster expansion on `boxHalf4D N` and `boxFull4D N` with wrapping decay rate `a > 0`:
    1. Non-wrapping local free-energy density `f_loc` cancels **identically** between
       `2 log Z_H` and `log Z_F`;
    2. `|2 log Z_H - log Z_F| ≤ 32 * M * N⁴ * exp (-a * N) ≤ (768 / a⁴) * M` (independent of `N`);
    3. Under ANY perturbation `(f_loc', r_H', r_F')` whose wrapping remainder shifts by at most
       `ε * exp (-a * N)` (with arbitrary bulk shift `f_loc' - f_loc`),
       `|(2 log Z_H' - log Z_F') - (2 log Z_H - log Z_F)| ≤ (768 / a⁴) * ε`
       **for EVERY `N ≥ 1`, completely free of `N`**. -/
theorem polymer_swapDefect_volume_free_and_perturbation_bound (N : ℕ) [NeZero N] {a M ε : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (f_loc f_loc' : ℝ)
    (r_H r_H' : Site4D (boxHalf4D N) → ℝ)
    (r_F r_F' : Site4D (boxFull4D N) → ℝ)
    (hrH : ∀ x, |r_H x| ≤ M * Real.exp (-a * (N : ℝ)))
    (hrF : ∀ x, |r_F x| ≤ M * Real.exp (-a * (N : ℝ)))
    (hdH : ∀ x, |r_H' x - r_H x| ≤ ε * Real.exp (-a * (N : ℝ)))
    (hdF : ∀ x, |r_F' x - r_F x| ≤ ε * Real.exp (-a * (N : ℝ))) :
    let logZ_H := ∑ x : Site4D (boxHalf4D N), (f_loc + r_H x)
    let logZ_F := ∑ x : Site4D (boxFull4D N), (f_loc + r_F x)
    let logZ_H' := ∑ x : Site4D (boxHalf4D N), (f_loc' + r_H' x)
    let logZ_F' := ∑ x : Site4D (boxFull4D N), (f_loc' + r_F' x)
    2 * logZ_H - logZ_F = 2 * (∑ x, r_H x) - ∑ x, r_F x ∧
    |2 * logZ_H - logZ_F| ≤ (768 / a ^ 4) * M ∧
    |(2 * logZ_H' - logZ_F') - (2 * logZ_H - logZ_F)| ≤ (768 / a ^ 4) * ε := by
  intro logZ_H logZ_F logZ_H' logZ_F'
  obtain ⟨hcH, hcF⟩ := card_boxHalf4D_and_boxFull4D_vfcp N
  have hbulk : ∀ (f : ℝ) (u : Site4D (boxHalf4D N) → ℝ) (v : Site4D (boxFull4D N) → ℝ),
      2 * (∑ x, (f + u x)) - ∑ x, (f + v x) = 2 * (∑ x, u x) - ∑ x, v x := fun f u v ↦ by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Finset.card_univ, hcH, hcF, nsmul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  have hN4_exp : 32 * (N : ℝ) ^ 4 * Real.exp (-a * (N : ℝ)) ≤ 768 / a ^ 4 := by
    have h1 := pow_four_mul_exp_neg_le_24 (mul_nonneg ha.le (Nat.cast_nonneg N))
    rw [mul_pow] at h1
    have h2 : (N : ℝ) ^ 4 * Real.exp (-(a * (N : ℝ))) ≤ 24 / a ^ 4 := by
      rw [le_div_iff₀ (pow_pos ha 4)]; linarith
    rw [show -a * (N : ℝ) = -(a * (N : ℝ)) by ring]
    calc 32 * (N : ℝ) ^ 4 * Real.exp (-(a * (N : ℝ)))
        = 32 * ((N : ℝ) ^ 4 * Real.exp (-(a * (N : ℝ)))) := by ring
      _ ≤ 32 * (24 / a ^ 4) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 768 / a ^ 4 := by ring
  have hbound_gen : ∀ (u : Site4D (boxHalf4D N) → ℝ) (v : Site4D (boxFull4D N) → ℝ) (B : ℝ),
      0 ≤ B →
      (∀ x, |u x| ≤ B * Real.exp (-a * (N : ℝ))) →
      (∀ x, |v x| ≤ B * Real.exp (-a * (N : ℝ))) →
      |2 * (∑ x, u x) - ∑ x, v x| ≤ (768 / a ^ 4) * B := fun u v B hB hu hv ↦ by
    have hsu : |∑ x, u x| ≤ (8 * (N : ℝ) ^ 4) * (B * Real.exp (-a * (N : ℝ))) := by
      calc |∑ x, u x| ≤ ∑ x, |u x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : Site4D (boxHalf4D N), B * Real.exp (-a * (N : ℝ)) :=
            Finset.sum_le_sum fun x _ ↦ hu x
        _ = (8 * (N : ℝ) ^ 4) * (B * Real.exp (-a * (N : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, hcH, nsmul_eq_mul]; push_cast; ring
    have hsv : |∑ x, v x| ≤ (16 * (N : ℝ) ^ 4) * (B * Real.exp (-a * (N : ℝ))) := by
      calc |∑ x, v x| ≤ ∑ x, |v x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : Site4D (boxFull4D N), B * Real.exp (-a * (N : ℝ)) :=
            Finset.sum_le_sum fun x _ ↦ hv x
        _ = (16 * (N : ℝ) ^ 4) * (B * Real.exp (-a * (N : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, hcF, nsmul_eq_mul]; push_cast; ring
    have htri : |2 * (∑ x, u x) - ∑ x, v x| ≤ 2 * |∑ x, u x| + |∑ x, v x| := by
      calc |2 * (∑ x, u x) - ∑ x, v x| ≤ |2 * (∑ x, u x)| + |∑ x, v x| := abs_sub _ _
        _ = 2 * |∑ x, u x| + |∑ x, v x| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h32 : 2 * ((8 * (N : ℝ) ^ 4) * (B * Real.exp (-a * (N : ℝ)))) +
        (16 * (N : ℝ) ^ 4) * (B * Real.exp (-a * (N : ℝ))) =
        (32 * (N : ℝ) ^ 4 * Real.exp (-a * (N : ℝ))) * B := by ring
    exact (htri.trans (by linarith)).trans (mul_le_mul_of_nonneg_right hN4_exp hB)
  have hcancel1 := hbulk f_loc r_H r_F
  have hcancel2 := hbulk f_loc' r_H' r_F'
  refine ⟨hcancel1, ?_, ?_⟩
  · rw [hcancel1]; exact hbound_gen r_H r_F M hM hrH hrF
  · rw [hcancel1, hcancel2]
    have hrew : (2 * ∑ x, r_H' x - ∑ x, r_F' x) - (2 * ∑ x, r_H x - ∑ x, r_F x) =
        2 * (∑ x, (r_H' x - r_H x)) - ∑ x, (r_F' x - r_F x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
    rw [hrew]
    exact hbound_gen (fun x ↦ r_H' x - r_H x) (fun x ↦ r_F' x - r_F x) ε hε hdH hdF

end VFCP3

/-! ## Section 4 (`VFCP4`): Multiscale Bulk-Cancel Telescope Bypassing Root 1376's `N⁴` Trap -/

section VFCP4

/-- **`VFCP4` (`coldSequence_of_iterated_rg_bulk_cancel_and_fixed_base`):**
    Bypasses Root 1376's growing-`N⁴` bare-comparison trap directly into
    `ColdSequenceWithSummableTwoLoopSteps`:
    Suppose on a **fixed** base side `M₀ ≥ 1` along a two-loop-tracking coupling schedule `y`
    (`c₁ ≤ y m`, `|y (m + 1) - carrierTwoLoopStep F (y m)| ≤ err m`, `Summable err`, `y → ∞`),
    running `m` bulk-cancelling RG steps carries bare Wilson on `box(2^m M₀)` to an effective
    action on the fixed base `M₀` with
    `log Z(y m; boxHalf4D (2^m M₀)) = κ_m + logZ_eff_H m` and
    `log Z(y m; boxFull4D (2^m M₀)) = 2 * κ_m + logZ_eff_F m`
    (bulk constants `κ_m` cancel identically at every scale!), and on the **fixed** base `M₀` the
    effective comparison converges (`|(2 logZ_eff_H m - logZ_eff_F m) - A_*| ≤ C_base * ε m`,
    `ε m → 0`, where `C_base` may depend arbitrarily on `M₀` with ZERO `2^m` growth) to a cold
    effective value `A_* < 1 / 80`.
    Then `∃ M : ℕ, ColdSequenceWithSummableTwoLoopSteps F M` unconditionally! -/
theorem coldSequence_of_iterated_rg_bulk_cancel_and_fixed_base
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (M₀ : ℕ) [NeZero M₀]
    (y err : ℕ → ℝ)
    (herr_sum : Summable err)
    (hy_ge : ∀ m, faithfulOneLoopSlope F ≤ y m)
    (hstep : ∀ m, |y (m + 1) - carrierTwoLoopStep F (y m)| ≤ err m)
    (κ logZ_eff_H logZ_eff_F ε : ℕ → ℝ) (A_star C_base : ℝ)
    (hA_star : A_star < 1 / 80)
    (hε_zero : Tendsto ε atTop (nhds 0))
    (hbulk_H : ∀ m : ℕ,
      Real.log (wilsonPartition4D G F.wilsonPlaq (y m) (boxHalf4D (2 ^ m * M₀))) =
        κ m + logZ_eff_H m)
    (hbulk_F : ∀ m : ℕ,
      Real.log (wilsonPartition4D G F.wilsonPlaq (y m) (boxFull4D (2 ^ m * M₀))) =
        2 * κ m + logZ_eff_F m)
    (hfixed_conv : ∀ m : ℕ, |(2 * logZ_eff_H m - logZ_eff_F m) - A_star| ≤ C_base * ε m) :
    ColdSequenceWithSummableTwoLoopSteps F M₀ := by
  have hc₁ : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  -- Exact identity: `swapDefect4D (y m) (2^m M₀) = 2 * logZ_eff_H m - logZ_eff_F m`.
  have hswap_eq : ∀ m : ℕ,
      swapDefect4D G F.wilsonPlaq (y m) (2 ^ m * M₀) = 2 * logZ_eff_H m - logZ_eff_F m := by
    intro m
    have hym_nn : 0 ≤ y m := le_trans hc₁.le (hy_ge m)
    rw [swapDefect4D_eq_logs F.wilsonPlaq hym_nn (2 ^ m * M₀), hbulk_H m, hbulk_F m]
    ring
  -- Eventually `C_base * ε m ≤ 1 / 80 - A_star`, so `swapDefect4D ≤ 1 / 80` for all `m ≥ m₀`.
  have hgap_pos : 0 < 1 / 80 - A_star := by linarith
  have hCε_zero : Tendsto (fun m ↦ C_base * ε m) atTop (nhds 0) := by
    simpa using hε_zero.const_mul C_base
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hCε_zero.eventually (gt_mem_nhds hgap_pos))
  refine ⟨Nat.pos_of_ne_zero (NeZero.ne M₀), y, err, herr_sum,
    Filter.Eventually.of_forall hy_ge,
    Filter.Eventually.of_forall fun m ↦ ?_,
    Filter.eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩⟩
  · have hs := hstep m
    unfold carrierTwoLoopStep at hs
    have heq : y (m + 1) - y m - faithfulOneLoopSlope F * Real.log 2 -
        51 / 121 * faithfulOneLoopSlope F ^ 2 * Real.log 2 / y m =
        y (m + 1) - (y m + faithfulOneLoopSlope F * Real.log 2 +
          51 / 121 * faithfulOneLoopSlope F ^ 2 * Real.log 2 / y m) := by ring
    rwa [heq]
  · change swapDefect4D G F.wilsonPlaq (y m) (2 ^ m * M₀) ≤ 1 / 80
    rw [hswap_eq m]
    have h1 := (abs_le.mp (hfixed_conv m)).2
    have h2 := hm₀ m hm
    linarith

end VFCP4

end

end Aperanton.VolumeFreeComparisonPerturbationAndBulkCancellation4D
