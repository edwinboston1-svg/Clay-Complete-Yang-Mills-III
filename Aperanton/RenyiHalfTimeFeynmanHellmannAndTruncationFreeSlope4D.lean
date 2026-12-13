/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OptimalFourDimSymBoxContraction4D
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Rényi-`1/2` Half-Time Feynman–Hellmann Law, Truncation-Free Slope, & `7.5x` Two-Loop Stretch

Compiles the truncation-free Rényi-`1/2` entropy and half-time Feynman–Hellmann inequalities
(`§9AY`, `bc186bf696`) together with a doubled-first `1 / 160 → 1 / 80` two-loop coldness stretch
whose step budget is **`7.5x` wider** than `TSB4` (`160` in place of `1200`) and whose left
endpoint unconditionally bounds both `D_full ≤ 1 / 160` and `D_half ≤ 17 / 160`:

1. **`RHFD1` (`renyiHalfDefectFn`, `weighted_log_inv_le_two_log_ratio_and_renyiHalf`,
   `two_log_sum_div_le_count_log`):**
   Proves for every finite family `t : I → ℝ` (`0 < t i`) with `T = ∑ t i` and `S = ∑ (t i)²`
   the **exact truncation-free Rényi-`1/2` entropy bound**
   `∑ (t i)² log(1 / (t i)²) ≤ 2 (1 + S) log((1 + T) / (1 + S)) ≤ (1 + S) renyiHalfDefectFn t`
   with zero `Finset.card` dependence and zero additive constant, plus Cauchy–Schwarz dominance
   `2 log (T / S) ≤ log (card I / S)` recovering `CSFH4a` (`§9AY` Reading 2).
2. **`RHFD2` (`renyiGapExcitedSum`, `renyiGapDefect`, `hasDerivAt_renyiGapDefect_and_slope_le`,
   `renyiGapDefect_interval_step_le`, `gramModeRatio`,
   `gramModeRatio_renyiHalf_entropy_le_polyAxis0Defect`,
   `polyAxis0Defect_twoCoupling_step_le_of_gramModeRatio`,
   `exactAxis0Defect_twoCoupling_step_le_of_gramModeRatio`):**
   Proves the truncation-free Feynman–Hellmann differential inequality (`§9AY` Reading 3), AND binds
   both `RHFD1` and `RHFD2` directly to Wilson's 4D measure via `SwapDefectTraceRung4D`'s `gramEig`
   / `normTrace` / `polyAxis0Defect_eq_normTrace` and `tendsto_polyAxis0Defect` (`§9BB` Reading 1):
   - **Unconditional Rényi-`1/2` Gram spectral entropy bound (`RHFD2c`):** at every truncation `K`,
     `∑ i, (λ_i / λ_0)^(2L) log(1 / (λ_i / λ_0)^(2L)) ≤ normTrace(2L) * polyAxis0Defect(L)` with
     zero `card (SliceMode M d K)` factor;
   - **Derivative-free integrated two-coupling step (`RHFD2d`):** avoids sorted-eigenvalue branch
     derivatives and derivative-limit interchange completely (`le_of_tendsto` as `K → ∞`), proving
     `exactAxis0Defect β₁ (2L) - exactAxis0Defect β₀ (2L) ≤ 2 (c_dn / (1 - c_dn)) *
     exactAxis0Defect β₁ L + c_up * exactAxis0Defect β₀ (2L)` (`(1 + S)` cancels!).
3. **`RHFD3` (`optQ0_4d_le_seventeen_halves`, `doubledFirst_leftEndpoint_full_and_halfTime_le`,
   `hcold_sc_of_doubledFirst_wide_slope`, `clayComplete4D_of_doubledFirst_wide_slope_twoLoop`):**
   Doubles FIRST at `β_sc m` (`N_m → 2 * N_m`) via `OSBC5e'` (`F_4d_opt A ≤ 40 A²`), proving
   **unconditionally at every left endpoint `β_sc m`** BOTH `swapDefect4D (β_sc m) (2 * N_m) ≤
   1 / 160` AND `exactAxis0Defect G F_sc.rep (β_sc m) N_m (slice4 N_m) ≤ 17 / 160`, then stretches
   `2 * N_m` across `[β_sc m, β_sc (m + 1)]` up to `1 / 80` under `160 * K m * Δβ_m ≤ 1` (`7.5x`
   wider than `TSB4`), firing `GroundedYangMills4D ∧ ClayCompleteYangMills4D`!
4. **`RHFD4` (`unconditional_halfTime_defect_optQ0_dyadic_decay_4D`, Rule 15.6):**
   Proves unconditionally on Wilson's 4D measure for every `CompactNonAbelianGaugeCarrier G d`,
   every `0 ≤ β ≤ 1 / (430 * d)`, and every `k : ℕ`:
   `exactAxis0Defect G C.rep β (2 ^ k) (slice4 (2 ^ k)) ≤ (1 / 8) * (17 / 20) ^ (2 ^ k)`.

## What this file does not prove

* Does not prove unconditionally on Wilson's 4D measure that every transfer-matrix gap obeys
  `|E_i'(β)| ≤ C(β) E_i(β)` or that `defectSlope ≤ K m` holds with `160 * K m * Δβ_m ≤ 1` along
  `faithfulTwoLoopBetaSchedule`.
* `(UNB)` is not proved; `hoffB` is not proved; `hlayer3B_cf` is not proved; the 4D continuum
  Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D

open Finset Filter Topology Set MeasureTheory
open SwapDefectSpine SwapDefectChain
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.ContinuumRungBridge4D
open Aperanton.Psychrotes Aperanton.Klitys Aperanton.TraceRung
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

noncomputable section

/-! ## Section 1 (`RHFD1`): Truncation-Free Rényi-`1/2` Entropy Inequality -/

/-- Exact Rényi-`1/2` thermal entropy / half-time defect `2 log(1 + ∑ t_i) - log(1 + ∑ t_i²)` of
    positive half-time Boltzmann ratios `t : I → ℝ`. -/
def renyiHalfDefectFn {I : Type*} [Fintype I] (t : I → ℝ) : ℝ :=
  2 * Real.log (1 + ∑ i : I, t i) - Real.log (1 + ∑ i : I, (t i) ^ 2)

/-- **`RHFD1a` (`weighted_log_inv_le_two_log_ratio_and_renyiHalf`).**
    Truncation-free, constant-free Rényi-`1/2` entropy bound (`§9AY` Reading 3): for every finite
    family `t : I → ℝ` with `0 < t i`, writing `T = ∑ t i` and `S = ∑ (t i)²`,
    `∑ (t i)² log(1 / (t i)²) ≤ 2 (1 + S) log((1 + T) / (1 + S)) ≤ (1 + S) renyiHalfDefectFn t`. -/
theorem weighted_log_inv_le_two_log_ratio_and_renyiHalf {I : Type*} [Fintype I]
    {t : I → ℝ} (ht : ∀ i : I, 0 < t i) :
    (∑ i : I, (t i) ^ 2 * Real.log (1 / (t i) ^ 2) ≤
      2 * (1 + ∑ i : I, (t i) ^ 2) *
        Real.log ((1 + ∑ i : I, t i) / (1 + ∑ i : I, (t i) ^ 2))) ∧
    (2 * (1 + ∑ i : I, (t i) ^ 2) *
        Real.log ((1 + ∑ i : I, t i) / (1 + ∑ i : I, (t i) ^ 2)) ≤
      (1 + ∑ i : I, (t i) ^ 2) * renyiHalfDefectFn t) := by
  set T : ℝ := ∑ i : I, t i
  set S : ℝ := ∑ i : I, (t i) ^ 2
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ (ht i).le
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg (t i)
  have h1T_pos : 0 < 1 + T := by linarith
  have h1S_pos : 0 < 1 + S := by linarith
  have hratio_inv_pos : 0 < (1 + S) / (1 + T) := div_pos h1S_pos h1T_pos
  have h0 : 2 * Real.log ((1 + S) / (1 + T)) ≤ 2 * ((1 + S) / (1 + T)) - 2 := by
    linarith [Real.log_le_sub_one_of_pos hratio_inv_pos]
  have hterm : ∀ i : I,
      2 * (t i) ^ 2 * Real.log ((1 + S) / (1 + T)) +
        (t i) ^ 2 * Real.log (1 / (t i) ^ 2) ≤
        2 * t i * ((1 + S) / (1 + T)) - 2 * (t i) ^ 2 := by
    intro i
    have hti : 0 < t i := ht i
    have hti2 : 0 < (t i) ^ 2 := sq_pos_of_pos hti
    have hu_pos : 0 < (1 + S) / (t i * (1 + T)) := div_pos h1S_pos (mul_pos hti h1T_pos)
    have hlog_u := Real.log_le_sub_one_of_pos hu_pos
    have hmul := mul_le_mul_of_nonneg_left hlog_u (by positivity : (0 : ℝ) ≤ 2 * (t i) ^ 2)
    have hlog_split : 2 * Real.log ((1 + S) / (t i * (1 + T))) =
        2 * Real.log ((1 + S) / (1 + T)) + Real.log (1 / (t i) ^ 2) := by
      have heq1 : (1 + S) / (t i * (1 + T)) = ((1 + S) / (1 + T)) * (1 / t i) := by
        field_simp [h1T_pos.ne', hti.ne']
      rw [heq1, Real.log_mul hratio_inv_pos.ne' (one_div_pos.mpr hti).ne',
        one_div, Real.log_inv, one_div, Real.log_inv, Real.log_pow]
      push_cast; ring
    have hrhs_eq : 2 * (t i) ^ 2 * ((1 + S) / (t i * (1 + T)) - 1) =
        2 * t i * ((1 + S) / (1 + T)) - 2 * (t i) ^ 2 := by
      field_simp [h1T_pos.ne', hti.ne']
    have hlhs_eq : 2 * (t i) ^ 2 * Real.log ((1 + S) / (t i * (1 + T))) =
        2 * (t i) ^ 2 * Real.log ((1 + S) / (1 + T)) +
          (t i) ^ 2 * Real.log (1 / (t i) ^ 2) := by
      calc 2 * (t i) ^ 2 * Real.log ((1 + S) / (t i * (1 + T)))
          = (t i) ^ 2 * (2 * Real.log ((1 + S) / (t i * (1 + T)))) := by ring
        _ = (t i) ^ 2 * (2 * Real.log ((1 + S) / (1 + T)) + Real.log (1 / (t i) ^ 2)) := by
            rw [hlog_split]
        _ = _ := by ring
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hsum_simp :
      2 * S * Real.log ((1 + S) / (1 + T)) + ∑ i : I, (t i) ^ 2 * Real.log (1 / (t i) ^ 2) ≤
        2 * T * ((1 + S) / (1 + T)) - 2 * S := by
    have h1 : (∑ i : I, 2 * (t i) ^ 2) = 2 * S := by rw [← Finset.mul_sum]
    have h2 : (∑ i : I, 2 * t i) = 2 * T := by rw [← Finset.mul_sum]
    dsimp only [T, S] at h1 h2 ⊢
    linarith [hsum]
  have hcancel : 2 * ((1 + S) / (1 + T)) - 2 + (2 * T * ((1 + S) / (1 + T)) - 2 * S) = 0 := by
    have hdist : 2 * ((1 + S) / (1 + T)) + 2 * T * ((1 + S) / (1 + T)) =
        2 * (1 + T) * ((1 + S) / (1 + T)) := by ring
    have hm : 2 * (1 + T) * ((1 + S) / (1 + T)) = 2 * (1 + S) := by
      field_simp [h1T_pos.ne']
    linarith
  have hlog_neg : Real.log ((1 + S) / (1 + T)) = -Real.log ((1 + T) / (1 + S)) := by
    rw [← Real.log_inv, inv_div]
  have hfirst : ∑ i : I, (t i) ^ 2 * Real.log (1 / (t i) ^ 2) ≤
      2 * (1 + S) * Real.log ((1 + T) / (1 + S)) := by
    rw [hlog_neg] at h0 hsum_simp
    linarith
  refine ⟨hfirst, ?_⟩
  have hlog1S_nn : 0 ≤ Real.log (1 + S) := Real.log_nonneg (by linarith)
  have hlog_div : Real.log ((1 + T) / (1 + S)) = Real.log (1 + T) - Real.log (1 + S) :=
    Real.log_div h1T_pos.ne' h1S_pos.ne'
  unfold renyiHalfDefectFn
  dsimp only [T, S] at hlog_div hlog1S_nn h1S_pos ⊢
  rw [hlog_div]
  nlinarith

/-- **`RHFD1b` (`two_log_sum_div_le_count_log`).**
    Cauchy–Schwarz dominance (`§9AY` Reading 2): whenever `0 ≤ t i` and `0 < ∑ (t i)²`,
    `2 * Real.log ((∑ t i) / ∑ (t i)²) ≤ Real.log ((Fintype.card I : ℝ) / ∑ (t i)²)`, showing
    `CSFH4a`'s `log card` bound follows strictly from the truncation-free `√x_i` sum. -/
theorem two_log_sum_div_le_count_log {I : Type*} [Fintype I] {t : I → ℝ}
    (ht : ∀ i : I, 0 ≤ t i) (hS : 0 < ∑ i : I, (t i) ^ 2) :
    2 * Real.log ((∑ i : I, t i) / ∑ i : I, (t i) ^ 2) ≤
      Real.log ((Fintype.card I : ℝ) / ∑ i : I, (t i) ^ 2) := by
  set T : ℝ := ∑ i : I, t i
  set S : ℝ := ∑ i : I, (t i) ^ 2
  have hT_pos : 0 < T := by
    by_contra hle
    have hT0 : T = 0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun i _ ↦ ht i)
    have hall0 : ∀ i ∈ (Finset.univ : Finset I), t i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ ht i).mp hT0
    have hS0 : S = 0 := Finset.sum_eq_zero fun i hi ↦ by rw [hall0 i hi]; ring
    linarith
  have hcs : T ^ 2 ≤ (Fintype.card I : ℝ) * S := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I ↦ (1 : ℝ)) t
    simpa [T, S] using h
  have hTS_pos : 0 < T / S := div_pos hT_pos hS
  have hsq_le : (T / S) ^ 2 ≤ (Fintype.card I : ℝ) / S := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hS)]
    calc T ^ 2 ≤ (Fintype.card I : ℝ) * S := hcs
      _ = ((Fintype.card I : ℝ) / S) * S ^ 2 := by field_simp [hS.ne']
  have hlog := Real.log_le_log (sq_pos_of_pos hTS_pos) hsq_le
  rwa [Real.log_pow, Nat.cast_ofNat] at hlog

/-! ## Section 2 (`RHFD2`): Truncation-Free Half-Time Feynman–Hellmann Differential Law -/

/-- Excited partition sum `∑ i, exp(-L * m_gap i β)` at inverse temperature `L`. -/
def renyiGapExcitedSum {I : Type*} [Fintype I] (m_gap : I → ℝ → ℝ) (L β : ℝ) : ℝ :=
  ∑ i : I, Real.exp (-L * m_gap i β)

/-- Exact defect `2 log(1 + S_L(β)) - log(1 + S_{2L}(β))` of a spectral gap family `m_gap`. -/
def renyiGapDefect {I : Type*} [Fintype I] (m_gap : I → ℝ → ℝ) (L β : ℝ) : ℝ :=
  2 * Real.log (1 + renyiGapExcitedSum m_gap L β) -
    Real.log (1 + renyiGapExcitedSum m_gap (2 * L) β)

/-- **`RHFD2a` (`hasDerivAt_renyiGapDefect_and_slope_le`).**
    Truncation-free half-time Feynman–Hellmann bound (`§9AY` Reading 3): if `0 < L`, `0 ≤ γ_dn`,
    `0 ≤ γ_up`, `0 < m_gap i β`, `HasDerivAt (m_gap i) (m' i) β`, `-m' i ≤ γ_dn * m_gap i β`, and
    `m' i ≤ γ_up * m_gap i β`, then `renyiGapDefect m_gap (2 * L)` is differentiable at `β` with
    derivative bounded by
    `2 * γ_dn * renyiGapDefect m_gap L β + γ_up * renyiGapDefect m_gap (2 * L) β`
    with **zero dependence on `Fintype.card I`**! -/
theorem hasDerivAt_renyiGapDefect_and_slope_le {I : Type*} [Fintype I]
    {m_gap : I → ℝ → ℝ} {m' : I → ℝ} {L β γ_dn γ_up : ℝ}
    (hL : 0 < L) (hγ_dn : 0 ≤ γ_dn) (hγ_up : 0 ≤ γ_up)
    (_hm_pos : ∀ i : I, 0 < m_gap i β)
    (hder : ∀ i : I, HasDerivAt (m_gap i) (m' i) β)
    (hdn : ∀ i : I, -m' i ≤ γ_dn * m_gap i β)
    (hup : ∀ i : I, m' i ≤ γ_up * m_gap i β) :
    ∃ dD : ℝ, HasDerivAt (renyiGapDefect m_gap (2 * L)) dD β ∧
      dD ≤ 2 * γ_dn * renyiGapDefect m_gap L β + γ_up * renyiGapDefect m_gap (2 * L) β := by
  set t : I → ℝ := fun i ↦ Real.exp (-L * m_gap i β)
  set s : I → ℝ := fun i ↦ Real.exp (-(2 * L) * m_gap i β)
  have ht_pos : ∀ i : I, 0 < t i := fun i ↦ Real.exp_pos _
  have hs_pos : ∀ i : I, 0 < s i := fun i ↦ Real.exp_pos _
  have ht_sq : ∀ i : I, (t i) ^ 2 = s i := fun i ↦ by
    dsimp only [t, s]; rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hs_sq : ∀ i : I, (s i) ^ 2 = Real.exp (-(2 * (2 * L)) * m_gap i β) := fun i ↦ by
    dsimp only [s]; rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h1Sf_pos : 0 < 1 + renyiGapExcitedSum m_gap (2 * L) β := by
    unfold renyiGapExcitedSum
    linarith [show ∑ i : I, Real.exp (-(2 * L) * m_gap i β) ≥ 0 from
      Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le]
  have h1Sd_pos : 0 < 1 + renyiGapExcitedSum m_gap (2 * (2 * L)) β := by
    unfold renyiGapExcitedSum
    linarith [show ∑ i : I, Real.exp (-(2 * (2 * L)) * m_gap i β) ≥ 0 from
      Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le]
  have hd_Sf : HasDerivAt (renyiGapExcitedSum m_gap (2 * L))
      (∑ i : I, Real.exp (-(2 * L) * m_gap i β) * (-(2 * L) * m' i)) β := by
    unfold renyiGapExcitedSum
    simpa only [Finset.sum_fn] using
      HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset I)) ↦
        ((hder i).const_mul (-(2 * L))).exp
  have hd_Sd : HasDerivAt (renyiGapExcitedSum m_gap (2 * (2 * L)))
      (∑ i : I, Real.exp (-(2 * (2 * L)) * m_gap i β) * (-(2 * (2 * L)) * m' i)) β := by
    unfold renyiGapExcitedSum
    simpa only [Finset.sum_fn] using
      HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset I)) ↦
        ((hder i).const_mul (-(2 * (2 * L)))).exp
  have hd_D : HasDerivAt (renyiGapDefect m_gap (2 * L))
      (2 * ((∑ i : I, Real.exp (-(2 * L) * m_gap i β) * (-(2 * L) * m' i)) /
          (1 + renyiGapExcitedSum m_gap (2 * L) β)) -
        (∑ i : I, Real.exp (-(2 * (2 * L)) * m_gap i β) * (-(2 * (2 * L)) * m' i)) /
          (1 + renyiGapExcitedSum m_gap (2 * (2 * L)) β)) β := by
    unfold renyiGapDefect
    exact (((hd_Sf.const_add 1).log h1Sf_pos.ne').const_mul 2).sub
      ((hd_Sd.const_add 1).log h1Sd_pos.ne')
  refine ⟨_, hd_D, ?_⟩
  have hbound1 : ∑ i : I, Real.exp (-(2 * L) * m_gap i β) * (-(2 * L) * m' i) ≤
      γ_dn * ∑ i : I, (t i) ^ 2 * Real.log (1 / (t i) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hexp_pos : 0 < Real.exp (-(2 * L) * m_gap i β) := Real.exp_pos _
    have hlog_ti : Real.log (1 / (t i) ^ 2) = 2 * L * m_gap i β := by
      rw [ht_sq i]; dsimp only [s]
      rw [one_div, Real.log_inv, Real.log_exp]; ring
    rw [hlog_ti, ht_sq i]
    dsimp only [s]
    have hm_le : -(2 * L) * m' i ≤ γ_dn * (2 * L * m_gap i β) := by nlinarith [hdn i, hL]
    have hmul := mul_le_mul_of_nonneg_left hm_le hexp_pos.le
    linarith
  have hbound2 : -(∑ i : I, Real.exp (-(2 * (2 * L)) * m_gap i β) * (-(2 * (2 * L)) * m' i)) ≤
      γ_up * ∑ i : I, (s i) ^ 2 * Real.log (1 / (s i) ^ 2) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hexp_pos : 0 < Real.exp (-(2 * (2 * L)) * m_gap i β) := Real.exp_pos _
    have hlog_si : Real.log (1 / (s i) ^ 2) = 2 * (2 * L) * m_gap i β := by
      rw [hs_sq i, one_div, Real.log_inv, Real.log_exp]; ring
    rw [hlog_si, hs_sq i]
    have hm_le : 2 * (2 * L) * m' i ≤ γ_up * (2 * (2 * L) * m_gap i β) := by
      nlinarith [hup i, hL]
    have hmul := mul_le_mul_of_nonneg_left hm_le hexp_pos.le
    linarith
  have hr1 := weighted_log_inv_le_two_log_ratio_and_renyiHalf ht_pos
  have hr2 := weighted_log_inv_le_two_log_ratio_and_renyiHalf hs_pos
  have heq_D1 : renyiHalfDefectFn t = renyiGapDefect m_gap L β := by
    unfold renyiHalfDefectFn renyiGapDefect renyiGapExcitedSum
    simp_rw [ht_sq]; rfl
  have heq_D2 : renyiHalfDefectFn s = renyiGapDefect m_gap (2 * L) β := by
    unfold renyiHalfDefectFn renyiGapDefect renyiGapExcitedSum
    simp_rw [hs_sq]; rfl
  have hS1_eq : (1 + ∑ i : I, (t i) ^ 2) = 1 + renyiGapExcitedSum m_gap (2 * L) β := by
    unfold renyiGapExcitedSum; simp_rw [ht_sq]; rfl
  have hS2_eq : (1 + ∑ i : I, (s i) ^ 2) = 1 + renyiGapExcitedSum m_gap (2 * (2 * L)) β := by
    unfold renyiGapExcitedSum; simp_rw [hs_sq]
  have hdiv1 : (∑ i : I, Real.exp (-(2 * L) * m_gap i β) * (-(2 * L) * m' i)) /
      (1 + renyiGapExcitedSum m_gap (2 * L) β) ≤ γ_dn * renyiGapDefect m_gap L β := by
    rw [div_le_iff₀ h1Sf_pos]
    have hm1 := mul_le_mul_of_nonneg_left (hr1.1.trans hr1.2) hγ_dn
    rw [heq_D1, hS1_eq] at hm1
    linarith
  have hdiv2 : -(∑ i : I, Real.exp (-(2 * (2 * L)) * m_gap i β) * (-(2 * (2 * L)) * m' i)) /
      (1 + renyiGapExcitedSum m_gap (2 * (2 * L)) β) ≤
        γ_up * renyiGapDefect m_gap (2 * L) β := by
    rw [div_le_iff₀ h1Sd_pos]
    have hm2 := mul_le_mul_of_nonneg_left (hr2.1.trans hr2.2) hγ_up
    rw [heq_D2, hS2_eq] at hm2
    linarith
  have hneg_div : -((∑ i : I, Real.exp (-(2 * (2 * L)) * m_gap i β) * (-(2 * (2 * L)) * m' i)) /
      (1 + renyiGapExcitedSum m_gap (2 * (2 * L)) β)) =
      -(∑ i : I, Real.exp (-(2 * (2 * L)) * m_gap i β) * (-(2 * (2 * L)) * m' i)) /
        (1 + renyiGapExcitedSum m_gap (2 * (2 * L)) β) := by ring
  linarith

/-- **`RHFD2b` (`renyiGapDefect_interval_step_le`).**
    Closed-interval integration of `RHFD2a`: if `renyiGapDefect m_gap (2 * L) β₀ ≤ c₀ ≤ c₁` and
    on the sublevel `{b ∈ Icc β₀ β₁ | renyiGapDefect m_gap (2 * L) b ≤ c₁}` the half-time rate
    `2 * γ_dn * renyiGapDefect m_gap L b + γ_up * c₁ ≤ K` satisfies `K * (β₁ - β₀) ≤ c₁ - c₀`,
    then `renyiGapDefect m_gap (2 * L) β₁ ≤ c₁`. -/
theorem renyiGapDefect_interval_step_le {I : Type*} [Fintype I]
    {m_gap : I → ℝ → ℝ} {m' : I → ℝ → ℝ} {L β₀ β₁ c₀ c₁ γ_dn γ_up K : ℝ}
    (hL : 0 < L) (hK : 0 < K) (hβ : β₀ ≤ β₁) (hc : c₀ ≤ c₁)
    (hγ_dn : 0 ≤ γ_dn) (hγ_up : 0 ≤ γ_up)
    (hstep : K * (β₁ - β₀) ≤ c₁ - c₀)
    (hm_pos : ∀ b ∈ Icc β₀ β₁, ∀ i : I, 0 < m_gap i b)
    (hder : ∀ b ∈ Icc β₀ β₁, ∀ i : I, HasDerivAt (m_gap i) (m' i b) b)
    (hdn : ∀ b ∈ Icc β₀ β₁, ∀ i : I, -m' i b ≤ γ_dn * m_gap i b)
    (hup : ∀ b ∈ Icc β₀ β₁, ∀ i : I, m' i b ≤ γ_up * m_gap i b)
    (h0 : renyiGapDefect m_gap (2 * L) β₀ ≤ c₀)
    (hrate : ∀ b ∈ Icc β₀ β₁, renyiGapDefect m_gap (2 * L) b ≤ c₁ →
      2 * γ_dn * renyiGapDefect m_gap L b + γ_up * c₁ ≤ K) :
    renyiGapDefect m_gap (2 * L) β₁ ≤ c₁ := by
  have hex : ∀ b : ℝ, ∃ dD : ℝ,
      (b ∈ Icc β₀ β₁ → HasDerivAt (renyiGapDefect m_gap (2 * L)) dD b ∧
        dD ≤ 2 * γ_dn * renyiGapDefect m_gap L b + γ_up * renyiGapDefect m_gap (2 * L) b) := by
    intro b
    by_cases hb : b ∈ Icc β₀ β₁
    · obtain ⟨dD, hd1, hd2⟩ := hasDerivAt_renyiGapDefect_and_slope_le hL hγ_dn hγ_up
        (hm_pos b hb) (hder b hb) (hdn b hb) (hup b hb)
      exact ⟨dD, fun _ ↦ ⟨hd1, hd2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hb⟩
  choose f' hf' using hex
  exact sublevel_stretch_Icc hK hβ hc hstep
    (fun b hb ↦ (hf' b hb).1) h0
    (fun b hb hle ↦ by
      have hd2 := (hf' b hb).2
      have hr := hrate b hb hle
      have hmul : γ_up * renyiGapDefect m_gap (2 * L) b ≤ γ_up * c₁ :=
        mul_le_mul_of_nonneg_left hle hγ_up
      linarith)
    β₁ ⟨hβ, le_rfl⟩

/-- Normalized Gram slice eigenvalue ratio `λ_i(β) / λ_0(β) ∈ [0, 1]` at truncation `K`. -/
def gramModeRatio (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) (i : SliceMode M d K) : ℝ :=
  gramEig G M R β K i / gramTopEig G M R β K

/-- **`RHFD2c` (`gramModeRatio_renyiHalf_entropy_le_polyAxis0Defect`).**
    **Unconditional Wilson-measure Rényi-`1/2` Gram spectral entropy bound (`§9BB` Reading 1):**
    for **every** compact group `G`, unitary representation `R`, `0 ≤ β`, `0 < L`, spatial slice
    `M`, and truncation degree `K`, the Boltzmann-weighted log-ratio entropy over `SliceMode M d K`
    satisfies `∑ i, (λ_i / λ_0)^(2L) log(1 / (λ_i / λ_0)^(2L)) ≤ normTrace(2L) * polyAxis0Defect(L)`
    with **zero `Fintype.card (SliceMode M d K)` factor**! -/
theorem gramModeRatio_renyiHalf_entropy_le_polyAxis0Defect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    ∑ i : SliceMode M d K,
        (gramModeRatio G M R β K i) ^ (2 * L) *
          Real.log (1 / (gramModeRatio G M R β K i) ^ (2 * L)) ≤
      normTrace G M R β K (2 * L) * polyAxis0Defect G R β K L M := by
  classical
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h2L : 0 < 2 * L := Nat.mul_pos two_pos hL
  have hlam : 0 < gramTopEig G M R β K := gramTopEig_pos G R hβ M K
  obtain ⟨i₀, hi₀⟩ := exists_gramEig_eq_top G M R β K
  set q : SliceMode M d K → ℝ := gramModeRatio G M R β K
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ div_nonneg (gramEig_nonneg G M R β K i) hlam.le
  have hqi₀ : q i₀ = 1 := by
    dsimp [q, gramModeRatio]
    rw [hi₀, div_self hlam.ne']
  set posExc : Finset (SliceMode M d K) := (Finset.univ.erase i₀).filter (fun i ↦ 0 < q i)
  have hzero_out : ∀ i ∈ Finset.univ.erase i₀, i ∉ posExc → q i = 0 := by
    intro i hi hnot
    have hle : q i ≤ 0 := by
      by_contra hlt
      push Not at hlt
      exact hnot (Finset.mem_filter.mpr ⟨hi, hlt⟩)
    exact le_antisymm hle (hq0 i)
  have hT_eq : ∀ (n : ℕ), 0 < n →
      normTrace G M R β K n = 1 + ∑ x : {i // i ∈ posExc}, (q x.1) ^ n := by
    intro n hn
    have hall : normTrace G M R β K n = ∑ i : SliceMode M d K, (q i) ^ n := by
      unfold normTrace
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [q, gramModeRatio]
      rw [div_pow]
    rw [hall, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hqi₀, one_pow]
    congr 1
    rw [Finset.univ_eq_attach, Finset.sum_attach posExc (fun i ↦ (q i) ^ n)]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot ↦ ?_
    rw [hzero_out i hi hnot, zero_pow hn.ne']
  have hsum_ent : (∑ i : SliceMode M d K,
        (q i) ^ (2 * L) * Real.log (1 / (q i) ^ (2 * L))) =
      ∑ x : {i // i ∈ posExc}, ((q x.1) ^ L) ^ 2 * Real.log (1 / ((q x.1) ^ L) ^ 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hqi₀]
    simp only [one_pow, div_one, Real.log_one, mul_zero, zero_add]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach posExc (fun i ↦ ((q i) ^ L) ^ 2 * Real.log (1 / ((q i) ^ L) ^ 2))]
    have hsub : (∑ i ∈ Finset.univ.erase i₀,
          (q i) ^ (2 * L) * Real.log (1 / (q i) ^ (2 * L))) =
        ∑ i ∈ posExc, (q i) ^ (2 * L) * Real.log (1 / (q i) ^ (2 * L)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot ↦ ?_
      rw [hzero_out i hi hnot, zero_pow h2L.ne', zero_mul]
    rw [hsub]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : (q i) ^ (2 * L) = ((q i) ^ L) ^ 2 := by ring
    rw [hpow]
  have ht_pos : ∀ x : {i // i ∈ posExc}, 0 < (q x.1) ^ L := fun x ↦
    pow_pos (Finset.mem_filter.mp x.2).2 L
  have hr := weighted_log_inv_le_two_log_ratio_and_renyiHalf (I := {i // i ∈ posExc}) ht_pos
  have hsq_sum : (∑ x : {i // i ∈ posExc}, ((q x.1) ^ L) ^ 2) =
      ∑ x : {i // i ∈ posExc}, (q x.1) ^ (2 * L) :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  have hdef_eq : renyiHalfDefectFn (fun x : {i // i ∈ posExc} ↦ (q x.1) ^ L) =
      polyAxis0Defect G R β K L M := by
    unfold renyiHalfDefectFn
    dsimp only
    rw [hsq_sum, ← hT_eq L hL, ← hT_eq (2 * L) h2L]
    symm
    exact polyAxis0Defect_eq_normTrace G R (K := K) hβ L hL M
  have hcomb := hr.1.trans hr.2
  rw [hsq_sum, ← hT_eq (2 * L) h2L, hdef_eq] at hcomb
  rwa [hsum_ent]

private lemma log_one_add_sum_sub_le_weighted_log_inv {I : Type*} [Fintype I]
    {a b : I → ℝ} {κ : ℝ} (ha : ∀ i : I, 0 ≤ a i) (hb : ∀ i : I, 0 ≤ b i) (_hκ : 0 ≤ κ)
    (hdom : ∀ i : I, 0 < b i → 0 < a i ∧ Real.log (b i / a i) ≤ κ * Real.log (1 / b i)) :
    Real.log (1 + ∑ i : I, b i) - Real.log (1 + ∑ i : I, a i) ≤
      (κ / (1 + ∑ i : I, b i)) * ∑ i : I, b i * Real.log (1 / b i) := by
  set A : ℝ := ∑ i : I, a i
  set B : ℝ := ∑ i : I, b i
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ ha i
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ hb i
  have h1A : 0 < 1 + A := by linarith
  have h1B : 0 < 1 + B := by linarith
  have hrat_BA : 0 < (1 + B) / (1 + A) := div_pos h1B h1A
  have hg0 : (1 / (1 + B)) * Real.log ((1 + B) / (1 + A)) ≤ 1 / (1 + A) - 1 / (1 + B) := by
    have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hrat_BA)
      (div_nonneg zero_le_one h1B.le)
    have hid : (1 / (1 + B)) * ((1 + B) / (1 + A) - 1) = 1 / (1 + A) - 1 / (1 + B) := by
      field_simp [h1A.ne', h1B.ne']
    linarith
  have hmode : ∀ i : I,
      (b i / (1 + B)) * Real.log ((1 + B) / (1 + A)) -
        (κ / (1 + B)) * (b i * Real.log (1 / b i)) ≤
      a i / (1 + A) - b i / (1 + B) := by
    intro i
    rcases (hb i).eq_or_lt with hb_zero | hb_pos
    · rw [← hb_zero]
      simp only [zero_div, zero_mul, mul_zero, sub_zero]
      exact div_nonneg (ha i) h1A.le
    · obtain ⟨ha_pos, hdom_i⟩ := hdom i hb_pos
      have hu_pos : 0 < (a i / b i) * ((1 + B) / (1 + A)) :=
        mul_pos (div_pos ha_pos hb_pos) hrat_BA
      have hlog_u := Real.log_le_sub_one_of_pos hu_pos
      have hlog_split : Real.log ((a i / b i) * ((1 + B) / (1 + A))) =
          -Real.log (b i / a i) + Real.log ((1 + B) / (1 + A)) := by
        rw [Real.log_mul (div_pos ha_pos hb_pos).ne' hrat_BA.ne', ← inv_div (b i) (a i),
          Real.log_inv]
      rw [hlog_split] at hlog_u
      have hstep : Real.log ((1 + B) / (1 + A)) - κ * Real.log (1 / b i) ≤
          (a i / b i) * ((1 + B) / (1 + A)) - 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hstep (div_nonneg hb_pos.le h1B.le)
      have hid_L : (b i / (1 + B)) * (Real.log ((1 + B) / (1 + A)) - κ * Real.log (1 / b i)) =
          (b i / (1 + B)) * Real.log ((1 + B) / (1 + A)) -
            (κ / (1 + B)) * (b i * Real.log (1 / b i)) := by ring
      have hid_R : (b i / (1 + B)) * ((a i / b i) * ((1 + B) / (1 + A)) - 1) =
          a i / (1 + A) - b i / (1 + B) := by
        field_simp [hb_pos.ne', h1A.ne', h1B.ne']
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hmode i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.sum_div] at hsum
  have htot_R : (1 / (1 + A) - 1 / (1 + B)) + (A / (1 + A) - B / (1 + B)) = 0 := by
    field_simp [h1A.ne', h1B.ne']; ring
  have htot_L : (1 / (1 + B)) * Real.log ((1 + B) / (1 + A)) +
        (B / (1 + B)) * Real.log ((1 + B) / (1 + A)) =
      Real.log (1 + B) - Real.log (1 + A) := by
    have h1 : 1 / (1 + B) + B / (1 + B) = 1 := by field_simp [h1B.ne']
    calc (1 / (1 + B)) * Real.log ((1 + B) / (1 + A)) +
          (B / (1 + B)) * Real.log ((1 + B) / (1 + A))
        = (1 / (1 + B) + B / (1 + B)) * Real.log ((1 + B) / (1 + A)) := by ring
      _ = Real.log ((1 + B) / (1 + A)) := by rw [h1, one_mul]
      _ = Real.log (1 + B) - Real.log (1 + A) := Real.log_div h1B.ne' h1A.ne'
  dsimp [A, B] at hg0 htot_R htot_L ⊢
  linarith

/-- **`RHFD2d` (`polyAxis0Defect_twoCoupling_step_le_of_gramModeRatio`).**
    **Derivative-free integrated two-coupling step at truncation `K` (`§9BB` Reading 1):**
    under a mode bijection `σ` matching vacuum modes (`q₀ i₀ = 1`, `q₁ (σ i₀) = 1`) and elementary
    logarithmic envelope bounds `log(q₁(σ i)) ≤ (1 - c_dn) log(q₀ i)` (`0 ≤ c_dn < 1`) and
    `(1 + c_up) log(q₀ i) ≤ log(q₁(σ i))` (`0 ≤ c_up`), NO eigenvalue `HasDerivAt` is needed and
    the `(1 + S)` prefactor cancels identically:
    `polyAxis0Defect β₁ K (2L) - polyAxis0Defect β₀ K (2L) ≤
      2 (c_dn / (1 - c_dn)) * polyAxis0Defect β₁ K L + c_up * polyAxis0Defect β₀ K (2L)`. -/
theorem polyAxis0Defect_twoCoupling_step_le_of_gramModeRatio
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d K : ℕ} (R : ContUnitaryRep G d) {β₀ β₁ c_dn c_up : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁)
    (hcdn0 : 0 ≤ c_dn) (hcdn1 : c_dn < 1) (hcup0 : 0 ≤ c_up)
    (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (i₀ : SliceMode M d K) (σ : Equiv.Perm (SliceMode M d K))
    (hi₀_0 : gramModeRatio G M R β₀ K i₀ = 1)
    (hi₀_1 : gramModeRatio G M R β₁ K (σ i₀) = 1)
    (hdn : ∀ i : SliceMode M d K, 0 < gramModeRatio G M R β₁ K (σ i) →
      0 < gramModeRatio G M R β₀ K i ∧
        Real.log (gramModeRatio G M R β₁ K (σ i)) ≤
          (1 - c_dn) * Real.log (gramModeRatio G M R β₀ K i))
    (hup : ∀ i : SliceMode M d K, 0 < gramModeRatio G M R β₀ K i →
      0 < gramModeRatio G M R β₁ K (σ i) ∧
        (1 + c_up) * Real.log (gramModeRatio G M R β₀ K i) ≤
          Real.log (gramModeRatio G M R β₁ K (σ i))) :
    polyAxis0Defect G R β₁ K (2 * L) M - polyAxis0Defect G R β₀ K (2 * L) M ≤
      2 * (c_dn / (1 - c_dn)) * polyAxis0Defect G R β₁ K L M +
        c_up * polyAxis0Defect G R β₀ K (2 * L) M := by
  classical
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h2L : 0 < 2 * L := Nat.mul_pos two_pos hL
  have h4L : 0 < 2 * (2 * L) := Nat.mul_pos two_pos h2L
  have : NeZero (2 * L) := ⟨h2L.ne'⟩
  have h1cdn : 0 < 1 - c_dn := sub_pos.mpr hcdn1
  set q₀ : SliceMode M d K → ℝ := gramModeRatio G M R β₀ K
  set q₁ : SliceMode M d K → ℝ := gramModeRatio G M R β₁ K
  have hq₀_nn : ∀ i, 0 ≤ q₀ i := fun i ↦
    div_nonneg (gramEig_nonneg G M R β₀ K i) (gramTopEig_pos G R hβ₀ M K).le
  have hq₁_nn : ∀ i, 0 ≤ q₁ i := fun i ↦
    div_nonneg (gramEig_nonneg G M R β₁ K i) (gramTopEig_pos G R hβ₁ M K).le
  set Exc : Finset (SliceMode M d K) := Finset.univ.erase i₀
  have hT₀ : ∀ n : ℕ, normTrace G M R β₀ K n = 1 + ∑ x : {i // i ∈ Exc}, (q₀ x.1) ^ n := by
    intro n
    have hall : normTrace G M R β₀ K n = ∑ i : SliceMode M d K, (q₀ i) ^ n := by
      unfold normTrace; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [q₀, gramModeRatio]; rw [div_pow]
    rw [hall, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀_0, one_pow,
      Finset.univ_eq_attach, Finset.sum_attach Exc (fun i ↦ (q₀ i) ^ n)]
  have hT₁ : ∀ n : ℕ, normTrace G M R β₁ K n = 1 + ∑ x : {i // i ∈ Exc}, (q₁ (σ x.1)) ^ n := by
    intro n
    have hall : normTrace G M R β₁ K n = ∑ j : SliceMode M d K, (q₁ j) ^ n := by
      unfold normTrace; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [q₁, gramModeRatio]; rw [div_pow]
    have hbij : (∑ j : SliceMode M d K, (q₁ j) ^ n) = ∑ i : SliceMode M d K, (q₁ (σ i)) ^ n :=
      (Equiv.sum_comp σ fun j ↦ (q₁ j) ^ n).symm
    rw [hall, hbij, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀_1, one_pow,
      Finset.univ_eq_attach, Finset.sum_attach Exc (fun i ↦ (q₁ (σ i)) ^ n)]
  have hterm1 : Real.log (normTrace G M R β₁ K (2 * L)) -
      Real.log (normTrace G M R β₀ K (2 * L)) ≤
      (c_dn / (1 - c_dn)) * polyAxis0Defect G R β₁ K L M := by
    have hgibbs := log_one_add_sum_sub_le_weighted_log_inv
      (I := {i // i ∈ Exc})
      (a := fun x ↦ (q₀ x.1) ^ (2 * L))
      (b := fun x ↦ (q₁ (σ x.1)) ^ (2 * L))
      (κ := c_dn / (1 - c_dn))
      (fun x ↦ pow_nonneg (hq₀_nn x.1) _)
      (fun x ↦ pow_nonneg (hq₁_nn (σ x.1)) _)
      (div_nonneg hcdn0 h1cdn.le)
      (fun x hbx ↦ by
        have hq1_pos : 0 < q₁ (σ x.1) := by
          by_contra hle; push Not at hle
          have h0 : q₁ (σ x.1) = 0 := le_antisymm hle (hq₁_nn _)
          rw [h0, zero_pow h2L.ne'] at hbx; exact lt_irrefl 0 hbx
        obtain ⟨hq0_pos, hlog_le⟩ := hdn x.1 hq1_pos
        have ha_pos : 0 < (q₀ x.1) ^ (2 * L) := pow_pos hq0_pos _
        refine ⟨ha_pos, ?_⟩
        have h2L_pos : (0 : ℝ) < (2 * L : ℕ) := Nat.cast_pos.mpr h2L
        have hlog_b : Real.log ((q₁ (σ x.1)) ^ (2 * L)) = (2 * L : ℕ) * Real.log (q₁ (σ x.1)) :=
          Real.log_pow _ _
        have hlog_a : Real.log ((q₀ x.1) ^ (2 * L)) = (2 * L : ℕ) * Real.log (q₀ x.1) :=
          Real.log_pow _ _
        have hba : Real.log ((q₁ (σ x.1)) ^ (2 * L)) ≤
            (1 - c_dn) * Real.log ((q₀ x.1) ^ (2 * L)) := by
          rw [hlog_b, hlog_a]
          have hm := mul_le_mul_of_nonneg_left hlog_le h2L_pos.le
          linarith
        rw [Real.log_div hbx.ne' ha_pos.ne', one_div, Real.log_inv]
        have h1 : (1 - c_dn) * (Real.log ((q₁ (σ x.1)) ^ (2 * L)) -
            Real.log ((q₀ x.1) ^ (2 * L))) ≤
            c_dn * (-Real.log ((q₁ (σ x.1)) ^ (2 * L))) := by nlinarith
        have hdiv := div_le_div_of_nonneg_right h1 h1cdn.le
        have hL_id : (1 - c_dn) * (Real.log ((q₁ (σ x.1)) ^ (2 * L)) -
            Real.log ((q₀ x.1) ^ (2 * L))) / (1 - c_dn) =
            Real.log ((q₁ (σ x.1)) ^ (2 * L)) - Real.log ((q₀ x.1) ^ (2 * L)) := by
          field_simp [h1cdn.ne']
        have hR_id : c_dn * (-Real.log ((q₁ (σ x.1)) ^ (2 * L))) / (1 - c_dn) =
            (c_dn / (1 - c_dn)) * (-Real.log ((q₁ (σ x.1)) ^ (2 * L))) := by ring
        linarith)
    rw [← hT₁ (2 * L), ← hT₀ (2 * L)] at hgibbs
    have hent_eq : (∑ x : {i // i ∈ Exc},
          (q₁ (σ x.1)) ^ (2 * L) * Real.log (1 / (q₁ (σ x.1)) ^ (2 * L))) =
        ∑ j : SliceMode M d K, (q₁ j) ^ (2 * L) * Real.log (1 / (q₁ j) ^ (2 * L)) := by
      have hbij : (∑ j : SliceMode M d K, (q₁ j) ^ (2 * L) * Real.log (1 / (q₁ j) ^ (2 * L))) =
          ∑ i : SliceMode M d K,
            (q₁ (σ i)) ^ (2 * L) * Real.log (1 / (q₁ (σ i)) ^ (2 * L)) :=
        (Equiv.sum_comp σ fun j ↦ (q₁ j) ^ (2 * L) * Real.log (1 / (q₁ j) ^ (2 * L))).symm
      rw [hbij, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀_1]
      simp only [one_pow, div_one, Real.log_one, mul_zero, zero_add]
      rw [Finset.univ_eq_attach,
        Finset.sum_attach Exc (fun i ↦ (q₁ (σ i)) ^ (2 * L) * Real.log (1 / (q₁ (σ i)) ^ (2 * L)))]
    rw [hent_eq] at hgibbs
    have hent_le := gramModeRatio_renyiHalf_entropy_le_polyAxis0Defect G R hβ₁ L M (K := K)
    obtain ⟨_, hQ0, _, _⟩ := normTrace_facts G R hβ₁ M K L
    have hT1_pos : 0 < normTrace G M R β₁ K (2 * L) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hent_le
      (div_nonneg (div_nonneg hcdn0 h1cdn.le) hT1_pos.le)
    have hcancel : (c_dn / (1 - c_dn) / normTrace G M R β₁ K (2 * L)) *
        (normTrace G M R β₁ K (2 * L) * polyAxis0Defect G R β₁ K L M) =
        (c_dn / (1 - c_dn)) * polyAxis0Defect G R β₁ K L M := by
      field_simp [hT1_pos.ne']
    linarith
  have hterm2 : Real.log (normTrace G M R β₀ K (2 * (2 * L))) -
      Real.log (normTrace G M R β₁ K (2 * (2 * L))) ≤
      c_up * polyAxis0Defect G R β₀ K (2 * L) M := by
    have hgibbs := log_one_add_sum_sub_le_weighted_log_inv
      (I := {i // i ∈ Exc})
      (a := fun x ↦ (q₁ (σ x.1)) ^ (2 * (2 * L)))
      (b := fun x ↦ (q₀ x.1) ^ (2 * (2 * L)))
      (κ := c_up)
      (fun x ↦ pow_nonneg (hq₁_nn (σ x.1)) _)
      (fun x ↦ pow_nonneg (hq₀_nn x.1) _)
      hcup0
      (fun x hbx ↦ by
        have hq0_pos : 0 < q₀ x.1 := by
          by_contra hle; push Not at hle
          have h0 : q₀ x.1 = 0 := le_antisymm hle (hq₀_nn _)
          rw [h0, zero_pow h4L.ne'] at hbx; exact lt_irrefl 0 hbx
        obtain ⟨hq1_pos, hlog_le⟩ := hup x.1 hq0_pos
        have ha_pos : 0 < (q₁ (σ x.1)) ^ (2 * (2 * L)) := pow_pos hq1_pos _
        refine ⟨ha_pos, ?_⟩
        have h4L_pos : (0 : ℝ) < (2 * (2 * L) : ℕ) := Nat.cast_pos.mpr h4L
        have hlog_b : Real.log ((q₀ x.1) ^ (2 * (2 * L))) =
            (2 * (2 * L) : ℕ) * Real.log (q₀ x.1) := Real.log_pow _ _
        have hlog_a : Real.log ((q₁ (σ x.1)) ^ (2 * (2 * L))) =
            (2 * (2 * L) : ℕ) * Real.log (q₁ (σ x.1)) := Real.log_pow _ _
        have hba : (1 + c_up) * Real.log ((q₀ x.1) ^ (2 * (2 * L))) ≤
            Real.log ((q₁ (σ x.1)) ^ (2 * (2 * L))) := by
          rw [hlog_b, hlog_a]
          have hm := mul_le_mul_of_nonneg_left hlog_le h4L_pos.le
          linarith
        rw [Real.log_div hbx.ne' ha_pos.ne', one_div, Real.log_inv]
        linarith)
    rw [← hT₀ (2 * (2 * L)), ← hT₁ (2 * (2 * L))] at hgibbs
    have hent_eq : (∑ x : {i // i ∈ Exc},
          (q₀ x.1) ^ (2 * (2 * L)) * Real.log (1 / (q₀ x.1) ^ (2 * (2 * L)))) =
        ∑ i : SliceMode M d K,
          (q₀ i) ^ (2 * (2 * L)) * Real.log (1 / (q₀ i) ^ (2 * (2 * L))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀_0]
      simp only [one_pow, div_one, Real.log_one, mul_zero, zero_add]
      rw [Finset.univ_eq_attach, Finset.sum_attach Exc
        (fun i ↦ (q₀ i) ^ (2 * (2 * L)) * Real.log (1 / (q₀ i) ^ (2 * (2 * L))))]
    rw [hent_eq] at hgibbs
    have hent_le := gramModeRatio_renyiHalf_entropy_le_polyAxis0Defect G R hβ₀ (2 * L) M (K := K)
    obtain ⟨_, hQ0, _, _⟩ := normTrace_facts G R hβ₀ M K (2 * L)
    have hT0_pos : 0 < normTrace G M R β₀ K (2 * (2 * L)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hent_le (div_nonneg hcup0 hT0_pos.le)
    have hcancel : (c_up / normTrace G M R β₀ K (2 * (2 * L))) *
        (normTrace G M R β₀ K (2 * (2 * L)) * polyAxis0Defect G R β₀ K (2 * L) M) =
        c_up * polyAxis0Defect G R β₀ K (2 * L) M := by
      field_simp [hT0_pos.ne']
    linarith
  have hd₁ := polyAxis0Defect_eq_normTrace G R (K := K) hβ₁ (2 * L) h2L M
  have hd₀ := polyAxis0Defect_eq_normTrace G R (K := K) hβ₀ (2 * L) h2L M
  linarith

/-- **`RHFD2e` (`exactAxis0Defect_twoCoupling_step_le_of_gramModeRatio`).**
    **Limit `K → ∞` onto Wilson's exact 4D continuous Haar measure (`§9BB` Reading 1):**
    passes `RHFD2d` directly to `exactAxis0Defect` via `tendsto_polyAxis0Defect` +
    `le_of_tendsto_of_tendsto` with **zero eigenvalue branch differentiability and zero
    derivative-limit interchange**! -/
theorem exactAxis0Defect_twoCoupling_step_le_of_gramModeRatio
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β₀ β₁ c_dn c_up : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβ₁ : 0 ≤ β₁)
    (hcdn0 : 0 ≤ c_dn) (hcdn1 : c_dn < 1) (hcup0 : 0 ≤ c_up)
    (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    (hev : ∀ᶠ K : ℕ in atTop,
      ∃ (i₀ : SliceMode M d K) (σ : Equiv.Perm (SliceMode M d K)),
        gramModeRatio G M R β₀ K i₀ = 1 ∧
        gramModeRatio G M R β₁ K (σ i₀) = 1 ∧
        (∀ i : SliceMode M d K, 0 < gramModeRatio G M R β₁ K (σ i) →
          0 < gramModeRatio G M R β₀ K i ∧
            Real.log (gramModeRatio G M R β₁ K (σ i)) ≤
              (1 - c_dn) * Real.log (gramModeRatio G M R β₀ K i)) ∧
        (∀ i : SliceMode M d K, 0 < gramModeRatio G M R β₀ K i →
          0 < gramModeRatio G M R β₁ K (σ i) ∧
            (1 + c_up) * Real.log (gramModeRatio G M R β₀ K i) ≤
              Real.log (gramModeRatio G M R β₁ K (σ i)))) :
    exactAxis0Defect G R β₁ (2 * L) M - exactAxis0Defect G R β₀ (2 * L) M ≤
      2 * (c_dn / (1 - c_dn)) * exactAxis0Defect G R β₁ L M +
        c_up * exactAxis0Defect G R β₀ (2 * L) M := by
  have h2L : 0 < 2 * L := Nat.mul_pos two_pos (Nat.pos_of_ne_zero (NeZero.ne L))
  have : NeZero (2 * L) := ⟨h2L.ne'⟩
  have ht_L : Tendsto (fun K : ℕ ↦
      polyAxis0Defect G R β₁ K (2 * L) M - polyAxis0Defect G R β₀ K (2 * L) M) atTop
      (𝓝 (exactAxis0Defect G R β₁ (2 * L) M - exactAxis0Defect G R β₀ (2 * L) M)) :=
    (tendsto_polyAxis0Defect G R hβ₁ (2 * L) M).sub (tendsto_polyAxis0Defect G R hβ₀ (2 * L) M)
  have ht_R : Tendsto (fun K : ℕ ↦
      2 * (c_dn / (1 - c_dn)) * polyAxis0Defect G R β₁ K L M +
        c_up * polyAxis0Defect G R β₀ K (2 * L) M) atTop
      (𝓝 (2 * (c_dn / (1 - c_dn)) * exactAxis0Defect G R β₁ L M +
        c_up * exactAxis0Defect G R β₀ (2 * L) M)) :=
    ((tendsto_polyAxis0Defect G R hβ₁ L M).const_mul _).add
      ((tendsto_polyAxis0Defect G R hβ₀ (2 * L) M).const_mul _)
  refine le_of_tendsto_of_tendsto ht_L ht_R ?_
  filter_upwards [hev] with K ⟨i₀, σ, hi0, hi1, hdn, hup⟩
  exact polyAxis0Defect_twoCoupling_step_le_of_gramModeRatio G R hβ₀ hβ₁ hcdn0 hcdn1 hcup0
    L M i₀ σ hi0 hi1 hdn hup

/-! ## Section 3 (`RHFD3`): Doubled-First `1 / 160 → 1 / 80` (`7.5x` Wider) Two-Loop Stretch -/

/-- **`RHFD3a` (`optQ0_4d_le_seventeen_halves`).**
    Linear star-shaped envelope on `[0, 1 / 60]`: `optQ0_4d A ≤ (17 / 2) * A`. -/
theorem optQ0_4d_le_seventeen_halves {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 60) :
    optQ0_4d A ≤ (17 / 2) * A := by
  have hb0_zero : B_sharp 0 = 0 :=
    le_antisymm
      ((B_sharp_le_B_rat_ub (le_refl (0 : ℝ)) (by norm_num)).trans
        (by unfold B_rat_ub; norm_num))
      (B_sharp_nonneg 0)
  rcases hA0.eq_or_lt with hA_eq | hA_pos
  · rw [← hA_eq]
    unfold optQ0_4d optQ1_4d optQ2_4d
    simp [hb0_zero]
  · obtain ⟨ho2_0, ho1_0, _, -⟩ := optQ_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 60)
    have hlog2 := SwapDefectChain.two_fifths_lt_log_two
    have hq2_ub : optQ2_4d (1 / 60 : ℝ) ≤ 67 / 2000 := by
      unfold optQ2_4d
      have hb := B_sharp_le_B_rat_ub (by norm_num : (0 : ℝ) ≤ 1 / 60) (by norm_num)
      have hn : 2 * (1 / 60 : ℝ) + B_rat_ub (1 / 60 : ℝ) ≤ 67 / 2000 := by
        unfold B_rat_ub; norm_num
      linarith
    have hq1_ub : optQ1_4d (1 / 60 : ℝ) ≤ 169 / 2500 := by
      unfold optQ1_4d
      have hb := (B_sharp_mono ho2_0 hq2_ub (by linarith)).trans
        (B_sharp_le_B_rat_ub (by norm_num) (by norm_num))
      have hn : 2 * (67 / 2000 : ℝ) + B_rat_ub (67 / 2000 : ℝ) ≤ 169 / 2500 := by
        unfold B_rat_ub; norm_num
      linarith
    have hq0_ub : optQ0_4d (1 / 60 : ℝ) ≤ 1377 / 10000 := by
      unfold optQ0_4d
      have hb := (B_sharp_mono ho1_0 hq1_ub (by linarith)).trans
        (B_sharp_le_B_rat_ub (by norm_num) (by norm_num))
      have hn : 2 * (169 / 2500 : ℝ) + B_rat_ub (169 / 2500 : ℝ) ≤ 1377 / 10000 := by
        unfold B_rat_ub; norm_num
      linarith
    obtain ⟨hstar, -⟩ := starShaped_optQ0_4d_and_secondOrder_F_4d_opt
      (by norm_num : (0 : ℝ) ≤ 1 / 60) (bar_4d_opt_at_one_sixtieth.2.1)
    have hdiv := hstar.2 A (1 / 60 : ℝ) hA_pos hA le_rfl
    have hrhs : optQ0_4d (1 / 60 : ℝ) / (1 / 60 : ℝ) ≤ 17 / 2 := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 60)]
      linarith
    exact (div_le_iff₀ hA_pos).mp (hdiv.trans hrhs)

/-- **`RHFD3b` (`doubledFirst_leftEndpoint_full_and_halfTime_le`).**
    At any cold box `(β, N)` (`0 ≤ β`, `N > 0`, `swapDefect4D G (charPlaq G R) β N ≤ 1 / 80`),
    the doubled box `2 * N` unconditionally satisfies BOTH `swapDefect4D β (2 * N) ≤ 1 / 160` AND
    its half-time defect bound `exactAxis0Defect G R β N (slice4 N) ≤ 17 / 160`! -/
theorem doubledFirst_leftEndpoint_full_and_halfTime_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N]
    (hcold : swapDefect4D G (charPlaq G R) β N ≤ 1 / 80) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤ 1 / 160 ∧
    exactAxis0Defect G R β N (slice4 N) ≤ 17 / 160 := by
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  have hA60 : swapDefect4D G (charPlaq G R) β N ≤ 1 / 60 := hcold.trans (by norm_num)
  have hdbl := swapDefect4D_double_le_sq_of_le_one_sixtieth G R β N hA60
  have hsq : 40 * (swapDefect4D G (charPlaq G R) β N) ^ 2 ≤ 1 / 160 := by
    have hp := pow_le_pow_left₀ hA0 hcold 2
    linarith
  have hq0_le := (optQ0_4d_le_seventeen_halves hA0 hA60).trans
    (by linarith : (17 / 2 : ℝ) * swapDefect4D G (charPlaq G R) β N ≤ 17 / 160)
  have hq1_nn := (optQ_nonneg hA0).2.1
  have hq1_le_q0 : optQ1_4d (swapDefect4D G (charPlaq G R) β N) ≤
      optQ0_4d (swapDefect4D G (charPlaq G R) β N) := by
    unfold optQ0_4d
    linarith [B_sharp_nonneg (optQ1_4d (swapDefect4D G (charPlaq G R) β N)), hq1_nn]
  have hlog2 := SwapDefectChain.two_fifths_lt_log_two
  have hq1_log : optQ1_4d (swapDefect4D G (charPlaq G R) β N) ≤ Real.log 2 := by linarith
  obtain ⟨-, hhalf, -⟩ := wilson4D_opt_box_facts G R hβ N
  exact ⟨hdbl.trans hsq, (hhalf hq1_log).trans hq0_le⟩

/-- **`RHFD3c` (`hcold_sc_of_doubledFirst_wide_slope`).**
    Doubled-first two-loop coldness propagation with **`7.5x` wider step budget**
    (`160 * K m * faithfulTwoLoopStep m ≤ 1` vs `TSB4`'s `1200 * K m * faithfulTwoLoopStep m ≤ 1`),
    asking the slope bound ONLY on the colder doubled-side sublevel
    `swapDefect4D b (dyadicConfBase M₀ (m + 1)) ≤ 1 / 80`! -/
theorem hcold_sc_of_doubledFirst_wide_slope
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hcold₀ : swapDefect4D G F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc 0) M₀ ≤ 1 / 80)
    (hstep_nn : ∀ m : ℕ, 0 ≤ faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m)
    (K : ℕ → ℝ) (hK : ∀ m : ℕ, 0 < K m)
    (hbudget_wide : ∀ m : ℕ, 160 * K m * faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m ≤ 1)
    (hslope_doubled : ∀ (m : ℕ) (b : ℝ),
      b ∈ Icc (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + 1)) →
      swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ (m + 1)) ≤ 1 / 80 →
      defectSlope F_sc.wilsonPlaq b (dyadicConfBase M₀ (m + 1)) ≤ K m) :
    ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80 := by
  set β_sc := faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc
  have hplaq_char : F_sc.wilsonPlaq = charPlaq G F_sc.rep := rfl
  have hcont : Continuous F_sc.wilsonPlaq := by
    rw [hplaq_char]; exact continuous_charPlaq G F_sc.rep
  have hβ_pos : ∀ m : ℕ, 0 < β_sc m := by
    intro m
    set c₁ := faithfulOneLoopSlope F_sc
    have hc₁ : 0 < c₁ := by unfold c₁ faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have harg : 2 ≤ β_sc₀ / c₁ + (m : ℝ) * Real.log 2 := by
      have hdiv : 2 ≤ β_sc₀ / c₁ := (le_div_iff₀ hc₁).mpr hβ_sc₀
      have hm : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) hlog2.le
      linarith
    have hlog_pos : 0 < Real.log (β_sc₀ / c₁ + (m : ℝ) * Real.log 2) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two harg)
    unfold β_sc faithfulTwoLoopBetaSchedule
    dsimp only
    have hm_nn : 0 ≤ (m : ℝ) * (c₁ * Real.log 2) := by positivity
    have h2_pos : 0 < c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (m : ℝ) * Real.log 2) :=
      mul_pos (mul_pos hc₁ (by norm_num)) hlog_pos
    linarith [hδ_sc_lo m]
  intro m
  induction m with
  | zero => simpa [dyadicConfBase] using hcold₀
  | succ m ih =>
    have hNm : 0 < dyadicConfBase M₀ m := dyadicConfBase_pos hM₀ m
    have hNm1 : 0 < dyadicConfBase M₀ (m + 1) := dyadicConfBase_pos hM₀ (m + 1)
    have : NeZero (dyadicConfBase M₀ m) := ⟨hNm.ne'⟩
    have hdya : dyadicConfBase M₀ (m + 1) = 2 * dyadicConfBase M₀ m := by
      unfold dyadicConfBase; rw [pow_succ']; ring
    have h160 : swapDefect4D G F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₀ (m + 1)) ≤
        1 / 160 := by
      rw [hdya, hplaq_char]
      have ih' : swapDefect4D G (charPlaq G F_sc.rep) (β_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80 := by
        rwa [← hplaq_char]
      exact (doubledFirst_leftEndpoint_full_and_halfTime_le G F_sc.rep (hβ_pos m).le
        (dyadicConfBase M₀ m) ih').1
    have hbm_le : β_sc m ≤ β_sc (m + 1) := by
      have h := hstep_nn m; unfold faithfulTwoLoopStep at h; linarith
    have hstep_le : K m * (β_sc (m + 1) - β_sc m) ≤ (1 / 80 : ℝ) - 1 / 160 := by
      have hb := hbudget_wide m; unfold faithfulTwoLoopStep at hb; linarith
    have hder : ∀ b ∈ Icc (β_sc m) (β_sc (m + 1)),
        HasDerivAt (fun x : ℝ ↦ swapDefect4D G F_sc.wilsonPlaq x (dyadicConfBase M₀ (m + 1)))
          (defectSlope F_sc.wilsonPlaq b (dyadicConfBase M₀ (m + 1))) b :=
      fun b hb ↦ hasDerivAt_swapDefect4D hcont (lt_of_lt_of_le (hβ_pos m) hb.1) hNm1
    exact sublevel_stretch_Icc (hK m) hbm_le (by norm_num : (1 / 160 : ℝ) ≤ 1 / 80) hstep_le
      hder h160 (hslope_doubled m) (β_sc (m + 1)) ⟨hbm_le, le_rfl⟩

/-- **`RHFD3d` (`clayComplete4D_of_doubledFirst_wide_slope_twoLoop`).**
    Direct `IC-C4` Clay-complete weld under the `7.5x` wider doubled-first budget
    `160 * K m * faithfulTwoLoopStep m ≤ 1`. -/
theorem clayComplete4D_of_doubledFirst_wide_slope_twoLoop
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold₀ : swapDefect4D G F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc 0) M₀ ≤ 1 / 80)
    (hstep_nn : ∀ m : ℕ, 0 ≤ faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m)
    (K : ℕ → ℝ) (hK : ∀ m : ℕ, 0 < K m)
    (hbudget_wide : ∀ m : ℕ, 160 * K m * faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m ≤ 1)
    (hslope_doubled : ∀ (m : ℕ) (b : ℝ),
      b ∈ Icc (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + 1)) →
      swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ (m + 1)) ≤ 1 / 80 →
      defectSlope F_sc.wilsonPlaq b (dyadicConfBase M₀ (m + 1)) ≤ K m)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K_cut : ℕ → ℕ), Tendsto K_cut atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K_cut
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_clusterFree L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero
    (hcold_sc_of_doubledFirst_wide_slope F_sc (NeZero.pos M₀) hβ_sc₀ hδ_sc_lo hcold₀ hstep_nn K
      hK hbudget_wide hslope_doubled)
    hlayer2A_span hlayer3B_cf

/-! ## Section 4 (`RHFD4`): Unconditional `Rule 15.6` Verification on Wilson's 4D Measure -/

/-- **`RHFD4` (`unconditional_halfTime_defect_optQ0_dyadic_decay_4D`, Rule 15.6).**
    Unconditionally on Wilson's true 4D measure (zero open hypotheses!) for **every**
    `CompactNonAbelianGaugeCarrier G d`, **every** `0 ≤ β ≤ 1 / (430 * d)`, and **every** `k : ℕ`:
    at `N = 2 ^ k`, the half-time defect over `(4 N)³` satisfies
    `exactAxis0Defect G C.rep β N (slice4 N) ≤ (1 / 8) * (17 / 20) ^ (2 ^ k)`. -/
theorem unconditional_halfTime_defect_optQ0_dyadic_decay_4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβle : β ≤ 1 / (430 * (d : ℝ)))
    (k N : ℕ) [NeZero N] (hN : N = 2 ^ k) :
    exactAxis0Defect G C.rep β N (slice4 N) ≤ (1 / 8 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ k) := by
  have hcold1 : swapDefect4D G C.wilsonPlaq β 1 ≤ 1 / 80 :=
    Psychrotes.carrier_cold_side_one C hβle
  have hdec := Psychrotes.dyadic_decay (interfaceICrit_swapDefect4D_char G C.rep) hcold1 k
  have hside : 2 ^ k * 1 = N := by rw [hN]; ring
  change 68 * swapDefect4D G (charPlaq G C.rep) β (2 ^ k * 1) ≤ (17 / 20 : ℝ) ^ (2 ^ k) at hdec
  rw [hside] at hdec
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G C.rep) β N :=
    (interfaceICrit_swapDefect4D_char G C.rep).hA_nonneg β N
  have hpow_le1 : (17 / 20 : ℝ) ^ (2 ^ k) ≤ 17 / 20 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (pow_ne_zero k two_ne_zero)
  have hA80 : swapDefect4D G (charPlaq G C.rep) β N ≤ 1 / 80 := by linarith
  have hA60 : swapDefect4D G (charPlaq G C.rep) β N ≤ 1 / 60 := hA80.trans (by norm_num)
  have hq0_le := optQ0_4d_le_seventeen_halves hA0 hA60
  have hq1_nn := (optQ_nonneg hA0).2.1
  have hq1_le_q0 : optQ1_4d (swapDefect4D G (charPlaq G C.rep) β N) ≤
      optQ0_4d (swapDefect4D G (charPlaq G C.rep) β N) := by
    unfold optQ0_4d
    linarith [B_sharp_nonneg (optQ1_4d (swapDefect4D G (charPlaq G C.rep) β N)), hq1_nn]
  have hlog2 := SwapDefectChain.two_fifths_lt_log_two
  have hq1_log : optQ1_4d (swapDefect4D G (charPlaq G C.rep) β N) ≤ Real.log 2 := by
    have h1 : (17 / 2 : ℝ) * swapDefect4D G (charPlaq G C.rep) β N ≤ 17 / 160 := by linarith
    linarith
  obtain ⟨-, hhalf, -⟩ := wilson4D_opt_box_facts G C.rep hβ0 N
  have hcomb := (hhalf hq1_log).trans hq0_le
  linarith

end

end Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D
