/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PerfectDecimation

/-!
# Tree-Cotree `S³` vMF Gibbs–Bogoliubov Partition Bound & `κ = 6 β` Exact Cancellation
(`Aperanton.TreeCotreeGibbsBogoliubovPartitionBound4D`, `TCGB1`–`TCGB4`)

Proves the all-`β`, all-torus (even or odd sides, arbitrary aspect ratio `N`, zero reflection
positivity required!) Gibbs–Bogoliubov variational lower bound on normalized partition functions:
1. **`TCGB1` (`one_sub_pow_le_nat_mul_one_sub`):**
   For all `u ∈ [0, 1]` and `k : ℕ`, `1 - u ^ k ≤ (k : ℝ) * (1 - u)`.
2. **`TCGB2` (`gibbs_bogoliubov_partition_lower_bound`):**
   Elementary `ConvexOn`-free, `withDensity`-free Gibbs–Bogoliubov Jensen theorem on ANY
   measure space `(Ω, μ)` via `Real.add_one_le_exp`: for any normalized trial density `w > 0`
   (`∫ w ∂μ = 1`) and action `E : Ω → ℝ`,
   `Real.exp (-(∫ ω, w ω * (E ω + Real.log (w ω)) ∂μ)) ≤ ∫ ω, Real.exp (-E ω) ∂μ`!
3. **`TCGB3` (`cotree_vmf_six_beta_exact_cancellation`):**
   For `n_cot` cotree links (`3 |V| + 1` after fixing any spanning tree) and plaquette
   cotree-incidence degrees `k_p` satisfying `∑ p, k_p ≤ 6 * n_cot`, choosing vMF
   concentration `κ = 6 * β` cancels `6 * β * u` against `6 * β * (1 - u)` (`u ∈ [0, 1]`):
   `n_cot * (κ * u - log z_κ) + β * ∑ p, (1 - u ^ (k_p p)) ≤ n_cot * (6 * β - log z_{6β})`!
4. **`TCGB4` (`antitone_expect_le_neg_log_partition_div`):**
   Converts any partition bound `Real.exp (-F_up) ≤ Z_tilde` with antitone mean action
   `b ↦ S_mean b` (`∫_{0..β} S_mean = -log Z_tilde`) into `S_mean β ≤ F_up / β`.

## Candor (`Law 51`)
`W = 0` on Gibbs–Bogoliubov variational calculus (`1 + y ≤ exp y`), Bernoulli-type power bounds,
and antitone integral inequalities.
`TCGB2`–`TCGB4` bound single-box free energy / mean action, NOT the two-box difference
`swapDefect4D = 2 log Z_{half} - log Z_{full}`.
`(UNB)`, `52.8(2)`, `52.8(3)` (`52.5`), and `CLAY_STATEMENT_4D` remain `OPEN`.
Pre-code stake: `UNB §118` (`cb88cb2f88`, `Reading Log §§62.62–62.65`).
The four-dimensional continuum Yang–Mills mass gap is not proved.
Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero direct `Mathlib.*` imports.

## What this file does not prove
* `(UNB)` is not proved and `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass
  gap is not proved.
* No statement of this file is about Wilson's measure. The four are inequalities on real numbers,
  on finite sums, and on an arbitrary measure space.
* Each theorem takes the hypotheses named here, and the file discharges none of them:
  `one_sub_pow_le_nat_mul_one_sub` takes `hu0`, `hu1`;
  `gibbs_bogoliubov_partition_lower_bound` takes `hw_pos`, `hw_int`, `hw_norm`, `hF_int`, `hZ_int`;
  `cotree_vmf_six_beta_exact_cancellation` takes `hdeg`, `hβ`, `hu0`, `hu1`, `hz`;
  `antitone_expect_le_neg_log_partition_div` takes `hβ`, `hf0`, `hfβ`, `hderiv`, `hcont`, `hanti`,
  `hpart`.
* That a partition function of the lattice theory satisfies the bound `hpart`, or that its mean
  action is antitone (`hanti`), is proved nowhere in this file.
-/

set_option autoImplicit false

namespace Aperanton.TreeCotreeGibbsBogoliubovPartitionBound4D

open Filter Set Topology MeasureTheory Finset

noncomputable section

/-! ## Section 1 (`TCGB1`): Plaquette Cotree Power Inequality `1 - u ^ k ≤ k * (1 - u)` -/

/-- **`TCGB1` (`one_sub_pow_le_nat_mul_one_sub`):**
    For every `u ∈ [0, 1]` and `k : ℕ`, `1 - u ^ k ≤ (k : ℝ) * (1 - u)`. -/
theorem one_sub_pow_le_nat_mul_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ k : ℕ, 1 - u ^ k ≤ (k : ℝ) * (1 - u)
  | 0 => by simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul, le_refl]
  | k + 1 => by
      have ih := one_sub_pow_le_nat_mul_one_sub hu0 hu1 k
      have hpow_le1 : u ^ k ≤ 1 := pow_le_one₀ hu0 hu1
      have h1u_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu1
      have hstep : u ^ k * (1 - u) ≤ 1 * (1 - u) :=
        mul_le_mul_of_nonneg_right hpow_le1 h1u_nn
      have hsplit : 1 - u ^ (k + 1) = (1 - u ^ k) + u ^ k * (1 - u) := by
        rw [pow_succ]; ring
      push_cast
      rw [add_mul, one_mul]
      linarith

/-! ## Section 2 (`TCGB2`): `withDensity`-Free Gibbs–Bogoliubov Partition Lower Bound -/

/-- **`TCGB2` (`gibbs_bogoliubov_partition_lower_bound`):**
    On any measure space `(Ω, μ)`, if `w : Ω → ℝ` satisfies `∀ ω, 0 < w ω` and
    `∫ w ∂μ = 1`, then for integrable `w * (E + log w)` and integrable `exp(-E)`,
    `Real.exp (-(∫ ω, w ω * (E ω + Real.log (w ω)) ∂μ)) ≤`
    `∫ ω, Real.exp (-E ω) ∂μ`. -/
theorem gibbs_bogoliubov_partition_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {w E : Ω → ℝ}
    (hw_pos : ∀ ω : Ω, 0 < w ω)
    (hw_int : Integrable w μ)
    (hw_norm : ∫ ω, w ω ∂μ = 1)
    (hF_int : Integrable (fun ω ↦ w ω * (E ω + Real.log (w ω))) μ)
    (hZ_int : Integrable (fun ω ↦ Real.exp (-E ω)) μ) :
    let A := ∫ ω, w ω * (E ω + Real.log (w ω)) ∂μ
    Real.exp (-A) ≤ ∫ ω, Real.exp (-E ω) ∂μ := by
  intro A
  have hpt : ∀ ω : Ω,
      w ω * (1 + A - (E ω + Real.log (w ω))) ≤ Real.exp (A - E ω) := fun ω ↦ by
    have hexp_le := Real.add_one_le_exp (A - (E ω + Real.log (w ω)))
    have hmul := mul_le_mul_of_nonneg_left hexp_le (hw_pos ω).le
    have hrhs : w ω * Real.exp (A - (E ω + Real.log (w ω))) = Real.exp (A - E ω) := by
      calc w ω * Real.exp (A - (E ω + Real.log (w ω)))
          = Real.exp (Real.log (w ω)) * Real.exp (A - (E ω + Real.log (w ω))) := by
            rw [Real.exp_log (hw_pos ω)]
        _ = Real.exp (Real.log (w ω) + (A - (E ω + Real.log (w ω)))) :=
            (Real.exp_add _ _).symm
        _ = Real.exp (A - E ω) := by congr 1; ring
    have hlhs : w ω * (A - (E ω + Real.log (w ω)) + 1) =
        w ω * (1 + A - (E ω + Real.log (w ω))) := by ring
    rwa [hlhs, hrhs] at hmul
  have hint_lhs : Integrable (fun ω ↦ w ω * (1 + A - (E ω + Real.log (w ω)))) μ := by
    have heq : (fun ω ↦ w ω * (1 + A - (E ω + Real.log (w ω)))) =
        fun ω ↦ (1 + A) * w ω - w ω * (E ω + Real.log (w ω)) := by
      funext ω; ring
    rw [heq]
    exact (hw_int.const_mul (1 + A)).sub hF_int
  have hint_rhs : Integrable (fun ω ↦ Real.exp (A - E ω)) μ := by
    have heq : (fun ω ↦ Real.exp (A - E ω)) = fun ω ↦ Real.exp A * Real.exp (-E ω) := by
      funext ω; rw [sub_eq_add_neg, Real.exp_add]
    rw [heq]
    exact hZ_int.const_mul (Real.exp A)
  have hmono := integral_mono hint_lhs hint_rhs hpt
  have hlhs_val : (∫ ω, w ω * (1 + A - (E ω + Real.log (w ω))) ∂μ) = 1 := by
    have heq : (fun ω ↦ w ω * (1 + A - (E ω + Real.log (w ω)))) =
        fun ω ↦ (1 + A) * w ω - w ω * (E ω + Real.log (w ω)) := by
      funext ω; ring
    rw [heq, integral_sub (hw_int.const_mul (1 + A)) hF_int,
      integral_const_mul, hw_norm]
    dsimp only [A]; ring
  have hrhs_val : (∫ ω, Real.exp (A - E ω) ∂μ) =
      Real.exp A * ∫ ω, Real.exp (-E ω) ∂μ := by
    have heq : (fun ω ↦ Real.exp (A - E ω)) = fun ω ↦ Real.exp A * Real.exp (-E ω) := by
      funext ω; rw [sub_eq_add_neg, Real.exp_add]
    rw [heq, integral_const_mul]
  rw [hlhs_val, hrhs_val] at hmono
  have hmul_neg := mul_le_mul_of_nonneg_left hmono (Real.exp_pos (-A)).le
  have hcancel : Real.exp (-A) * (Real.exp A * ∫ ω, Real.exp (-E ω) ∂μ) =
      ∫ ω, Real.exp (-E ω) ∂μ := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rwa [mul_one, hcancel] at hmul_neg

/-! ## Section 3 (`TCGB3`): Exact `κ = 6 * β` Cancellation on `3 |V| + 1` Cotree Links -/

/-- **`TCGB3` (`cotree_vmf_six_beta_exact_cancellation`):**
    On any finite plaquette set `P` where each plaquette `p` has `k_p p` cotree links
    with `∑ p, k_p p ≤ 6 * n_cot` (`n_cot = 3 * |V| + 1` after tree gauge fixing; note
    on a lattice 4-torus `N` with `∀ μ, 2 ≤ N μ`, the 4 links of `∂p` are distinct),
    setting `κ = 6 * β` cancels `u ∈ [0, 1]` identically and bounds the variational free
    energy by `(n_cot : ℝ) * (6 * β - Real.log z_6β)` (`= -n_cot * log(e^{-6β} z_6β)`). -/
theorem cotree_vmf_six_beta_exact_cancellation
    {ι : Type*} (P : Finset ι) (k_p : ι → ℕ) (n_cot : ℕ)
    (hdeg : ∑ p ∈ P, k_p p ≤ 6 * n_cot)
    {β u z_6β : ℝ} (hβ : 0 ≤ β) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hz : 0 < z_6β) :
    (n_cot : ℝ) * ((6 * β) * u - Real.log z_6β) +
        β * ∑ p ∈ P, (1 - u ^ (k_p p)) ≤
      (n_cot : ℝ) * (6 * β - Real.log z_6β) ∧
    (n_cot : ℝ) * (6 * β - Real.log z_6β) =
      -(n_cot : ℝ) * Real.log (Real.exp (-(6 * β)) * z_6β) := by
  refine ⟨?_, ?_⟩
  · have hsum_le : (∑ p ∈ P, (1 - u ^ (k_p p))) ≤
        (∑ p ∈ P, (k_p p : ℝ)) * (1 - u) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun p _ ↦ one_sub_pow_le_nat_mul_one_sub hu0 hu1 (k_p p)
    have hdeg_r : (∑ p ∈ P, (k_p p : ℝ)) ≤ 6 * (n_cot : ℝ) := by
      exact_mod_cast hdeg
    have h1u_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have hsum_6n : (∑ p ∈ P, (1 - u ^ (k_p p))) ≤ 6 * (n_cot : ℝ) * (1 - u) :=
      hsum_le.trans (mul_le_mul_of_nonneg_right hdeg_r h1u_nn)
    have hβ_mul := mul_le_mul_of_nonneg_left hsum_6n hβ
    have hring : (n_cot : ℝ) * ((6 * β) * u - Real.log z_6β) +
        β * (6 * (n_cot : ℝ) * (1 - u)) =
      (n_cot : ℝ) * (6 * β - Real.log z_6β) := by ring
    linarith
  · rw [Real.log_mul (Real.exp_pos _).ne' hz.ne', Real.log_exp]
    ring

/-! ## Section 4 (`TCGB4`): Antitone Mean Action Upper Bound from Partition Lower Bound -/

/-- **`TCGB4` (`antitone_expect_le_neg_log_partition_div`):**
    If `f : ℝ → ℝ` (`f b = -log Z_tilde(b)`, `f 0 = 0`) has derivative `S_mean x` on `[0, β]`
    (`0 < β`), `S_mean` is continuous and antitone (`S_mean β ≤ S_mean x` for `x ≤ β`), and
    `Real.exp (-F_up) ≤ Z_tilde`, then `-Real.log Z_tilde ≤ F_up` and
    `S_mean β ≤ F_up / β`! -/
theorem antitone_expect_le_neg_log_partition_div
    {f S_mean : ℝ → ℝ} {β Z_tilde F_up : ℝ}
    (hβ : 0 < β)
    (hf0 : f 0 = 0) (hfβ : f β = -Real.log Z_tilde)
    (hderiv : ∀ x ∈ Set.Icc 0 β, HasDerivAt f (S_mean x) x)
    (hcont : ContinuousOn S_mean (Set.Icc 0 β))
    (hanti : ∀ x ∈ Set.Icc 0 β, S_mean β ≤ S_mean x)
    (hpart : Real.exp (-F_up) ≤ Z_tilde) :
    -Real.log Z_tilde ≤ F_up ∧ S_mean β ≤ F_up / β := by
  have hlog_le : -Real.log Z_tilde ≤ F_up := by
    have h1 : -F_up ≤ Real.log Z_tilde := by
      rw [← Real.log_exp (-F_up)]
      exact Real.log_le_log (Real.exp_pos _) hpart
    linarith
  refine ⟨hlog_le, ?_⟩
  have hd_u : ∀ x ∈ Set.uIcc 0 β, HasDerivAt f (S_mean x) x := by
    rw [Set.uIcc_of_le hβ.le]; exact hderiv
  have hint_s : IntervalIntegrable S_mean volume 0 β := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hβ.le]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_u hint_s
  have hmono : (∫ _ in (0 : ℝ)..β, S_mean β) ≤ ∫ x in (0 : ℝ)..β, S_mean x :=
    intervalIntegral.integral_mono_on hβ.le intervalIntegrable_const hint_s hanti
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm β (S_mean β),
    hftc, hf0, sub_zero, hfβ] at hmono
  exact (le_div_iff₀ hβ).mpr (by linarith)

end

end Aperanton.TreeCotreeGibbsBogoliubovPartitionBound4D
