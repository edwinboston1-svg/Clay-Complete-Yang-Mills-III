/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D
import Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D

/-!
# Low-Entropy Sub-Weibull Collar Bridge & Riccati-Free Quantified Clay Weld
  (`Aperanton.LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D`)

Staked strictly prior to authoring in `STAKES.md` §8 (`2026-12-06`, rows `LEWC1`–`LEWC4`).

`(UNB)` IS NOT PROVED. `(A)` IS NOT PROVED.

## What this file proves

1. **`LEWC1` (`mul_factorial_le_pow_mul_factorial_pow`, `weibull_pow_le_factorial_mul_exp`,
   `probGibbsExpect_weibull_moments_of_fractional_exp_mgf`):**
   - Exact combinatorial power-factorial bound `(L * n)! ≤ (L ^ L) ^ n * (n!) ^ L` for all
     `L, n : ℕ` (elementary `Nat` induction, zero Stirling asymptotics);
   - Pointwise and Gibbs-expectation bridge turning a single fractional sub-Weibull MGF bound
     `E_w[G₀.indicator (exp (lam * |Y| ^ ((L : ℝ)⁻¹)))] ≤ M_mom` (`1 ≤ L`, `0 < lam`)
     into ALL moments `M_mom * (((L : ℝ) * lam⁻¹) ^ L) ^ n * (n!) ^ L`.
2. **`LEWC2` (`probGibbsZ`, `probGibbsExpect`, `probGibbsKL`,
   `probGibbsExpect_exp_le_of_lowEntropy_kl_bound`,
   `ymExpect4D_exp_le_of_lowEntropy_collar_bound`,
   `ballCondExpect_weibull_moments_of_lowEntropy_collar_bound`):**
   - Unified Gibbs Donsker–Varadhan duality + automatic high-entropy (`c_low * R ^ 4 ≤ KL`)
     cutoff on any compact probability space `(Ω, μ)` with positive continuous weight `w`,
     specializing simultaneously to global `ymExpect4D` AND conditional
     `ballCondExpect G s β M (2 * R + 1) 0 (·) W` (for every exterior link configuration `W`);
   - Proves that whenever `p_uv = 4 * L_weib` (covering BOTH `p_uv = 4, L_weib = 1` curvature/EMT
     channels AND `p_uv = 8, L_weib = 2` quartic `F^4` loop channels via `|Y| ^ (1/2)`), ALL
     multi-channel `(R⁻¹ ^ p_uv) ^ n * (n!) ^ L_weib` collar moments in
     `AlgebraicCollarContinuumSO4MasterHyp` follow from ONE `R⁻⁴` low-entropy
     (`KL < c_low * R ^ 4`) linear KL sensitivity bound!
3. **`LEWC3` (`hlfFree_hoffB_of_spanningCutSet_lowEntropy_collar`,
   `RiccatiFreeLowEntropyLayer2AHyp`,
   `clayCompleteCorrelator_of_unboundedCold_lowEntropyCollar_and_algebraicCollar_layer3B`,
   `su2_clayCompleteCorrelator_of_coldPointRates_lowEntropyCollar_and_algebraicCollar_layer3B`):**
   - Combines `LEWC2` with `SCHF3c`
     (`faithful_hann_uv_and_hoffB_hlfFree_of_spanningCutSet_subexp_mgf`, unconditional 4D FILS
     chessboard `hlf`) and `LLC3`
     (`clayCompleteCorrelator_of_coldSchedule_twoLoopWalls_and_latticeLimitTarget`) + `ACSG1` to
     reach `Nonempty (ClayCompleteCorrelatorYangMills4D G L)` with **zero `FarGeometryIncrementHyp`
     Riccati potentials `θ r, κ r`**, **zero `hlf` binder**, and **zero lattice-unit `m_CT`**,
     and specializes to `SU2Group` above the proved cold window `241 / 2000` (`RA3`, root 816).
4. **`LEWC4` (`const_magField_violates_pointwise_satisfies_kl_collar_foil`):**
   - Two-sided analytical foil reconciling `SCHF4` (`#395`): a constant small-field shift
     `y₀ = c_B * θ₀ ^ 2 > 0` beats `C_osc * R⁻¹ ^ 4` eventually as `R → ∞`,
     yet obeys `y₀ ≤ (2 * c_B / β) * R⁻¹ ^ 4 * (1 + (β / 2) * θ₀ ^ 2 * R ^ 4)`
     for every `R ≥ 1`.

## What this file does not prove

- `(UNB)` (`UnboundedCold`) and `ColdPointRatesFromHyp` are NOT proved.
- `(A)` (`hoffB`) and the low-entropy collar bound inside `RiccatiFreeLowEntropyLayer2AHyp` are
  NOT proved unconditionally for 4D curved Wilson Yang–Mills, nor is
  `AlgebraicCollarLayer3BAtLatticeLimitHyp`.

## Entered into the library on 2026-12-06, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the import lines are changed and this section is added, nothing else. GRADE: a conditional weld.
`RiccatiFreeLowEntropyLayer2AHyp` is a hypothesis, not tested on a degenerate instance here and
proved for no group. `LEWC1`, `LEWC2` and `LEWC4` are statements on natural numbers, on a general
probability space and on real numbers. The consumers of `LEWC3` reach the correlator target only
from open hypotheses.
-/

set_option autoImplicit false

namespace Aperanton.LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.LatticeLimitTargetCorrelatorRoutes4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.UnboundedCold
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D

noncomputable section

/-!
## Section 1 (`LEWC1`): Exact Combinatorial Factorial Power Inequality & Sub-Weibull Moment Bridge
-/

private lemma lewc_factorial_step (m L hb : ℕ) (hm : m + L ≤ hb) :
    (m + L).factorial ≤ m.factorial * hb ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 : m + (L + 1) = (m + L) + 1 := by omega
    rw [h1, Nat.factorial_succ, pow_succ']
    calc ((m + L) + 1) * (m + L).factorial
        ≤ hb * (m.factorial * hb ^ L) := Nat.mul_le_mul hm (ih (by omega))
      _ = m.factorial * (hb * hb ^ L) := by ring

/-- **`LEWC1a` (`mul_factorial_le_pow_mul_factorial_pow`):**
    Exact elementary combinatorial inequality `(L * n)! ≤ (L ^ L) ^ n * (n!) ^ L` for all
    `L, n : ℕ`, proved by pure `Nat` induction with zero Stirling asymptotics. -/
theorem mul_factorial_le_pow_mul_factorial_pow (L n : ℕ) :
    (L * n).factorial ≤ (L ^ L) ^ n * (n.factorial) ^ L := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hadd : L * (n + 1) = L * n + L := by ring
    have hst := lewc_factorial_step (L * n) L (L * (n + 1)) (by omega)
    have hpow : (L * (n + 1)) ^ L = L ^ L * (n + 1) ^ L := Nat.mul_pow L (n + 1) L
    calc (L * (n + 1)).factorial
        = (L * n + L).factorial := congrArg Nat.factorial hadd
      _ ≤ (L * n).factorial * (L * (n + 1)) ^ L := hst
      _ ≤ ((L ^ L) ^ n * (n.factorial) ^ L) * (L ^ L * (n + 1) ^ L) :=
          Nat.mul_le_mul ih (by rw [hpow])
      _ = ((L ^ L) ^ n * L ^ L) * ((n + 1) ^ L * (n.factorial) ^ L) := by ring
      _ = (L ^ L) ^ (n + 1) * ((n + 1).factorial) ^ L := by
          rw [← pow_succ, ← Nat.mul_pow, Nat.factorial_succ]

/-- **`LEWC1b` (`weibull_pow_le_factorial_mul_exp`):**
    For every `1 ≤ L`, `n : ℕ`, `0 < lam`, and `0 ≤ x`,
    `x ^ n ≤ (((L : ℝ) * lam⁻¹) ^ L) ^ n * (n!) ^ L * exp (lam * x ^ ((L : ℝ)⁻¹))`. -/
theorem weibull_pow_le_factorial_mul_exp
    {L : ℕ} (hL : 1 ≤ L) (n : ℕ) {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) :
    x ^ n ≤ (((L : ℝ) * lam⁻¹) ^ L) ^ n * (Nat.factorial n : ℝ) ^ L *
      Real.exp (lam * x ^ ((L : ℝ)⁻¹)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hxr_nn : 0 ≤ x ^ ((L : ℝ)⁻¹) := Real.rpow_nonneg hx _
  have hx_pow : (x ^ ((L : ℝ)⁻¹)) ^ (L * n) = x ^ n := by
    rcases hx.eq_or_lt with rfl | hx_pos
    · rcases eq_or_ne n 0 with rfl | hn_ne
      · simp
      · have hLn_ne : L * n ≠ 0 := Nat.mul_ne_zero (by omega) hn_ne
        rw [Real.zero_rpow (inv_ne_zero hL_pos.ne'), zero_pow hLn_ne, zero_pow hn_ne]
    · rw [← Real.rpow_natCast (x ^ ((L : ℝ)⁻¹)) (L * n), ← Real.rpow_mul hx_pos.le]
      have hexp_eq : (L : ℝ)⁻¹ * ((L * n : ℕ) : ℝ) = (n : ℝ) := by
        push_cast; field_simp [hL_pos.ne']
      rw [hexp_eq, Real.rpow_natCast]
  set u : ℝ := lam * x ^ ((L : ℝ)⁻¹)
  have hu_nn : 0 ≤ u := mul_nonneg hlam.le hxr_nn
  have hexp := Real.pow_div_factorial_le_exp u hu_nn (L * n)
  have hfac_pos : (0 : ℝ) < ((L * n).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hu_le : u ^ (L * n) ≤ ((L * n).factorial : ℝ) * Real.exp u := by
    linarith [(div_le_iff₀ hfac_pos).mp hexp]
  have hcomb : ((L * n).factorial : ℝ) ≤
      ((L : ℝ) ^ L) ^ n * (Nat.factorial n : ℝ) ^ L := by
    exact_mod_cast mul_factorial_le_pow_mul_factorial_pow L n
  have hu_eq : u ^ (L * n) = lam ^ (L * n) * x ^ n := by
    dsimp only [u]; rw [mul_pow, hx_pow]
  have hprod_le : lam ^ (L * n) * x ^ n ≤
      ((L : ℝ) ^ L) ^ n * (Nat.factorial n : ℝ) ^ L * Real.exp u := by
    rw [← hu_eq]
    exact hu_le.trans (mul_le_mul_of_nonneg_right hcomb (Real.exp_pos u).le)
  have hinv_nn : 0 ≤ (lam⁻¹) ^ (L * n) := pow_nonneg (inv_nonneg.mpr hlam.le) _
  have hmul := mul_le_mul_of_nonneg_left hprod_le hinv_nn
  have hlhs : (lam⁻¹) ^ (L * n) * (lam ^ (L * n) * x ^ n) = x ^ n := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam.ne', one_pow, one_mul]
  have hrhs : (lam⁻¹) ^ (L * n) *
      (((L : ℝ) ^ L) ^ n * (Nat.factorial n : ℝ) ^ L * Real.exp u) =
      (((L : ℝ) * lam⁻¹) ^ L) ^ n * (Nat.factorial n : ℝ) ^ L * Real.exp u := by
    rw [pow_mul (lam⁻¹) L n, ← mul_assoc, ← mul_assoc,
      ← mul_pow ((lam⁻¹) ^ L) ((L : ℝ) ^ L) n,
      ← mul_pow (lam⁻¹) (L : ℝ) L, mul_comm (lam⁻¹) (L : ℝ)]
  rwa [hlhs, hrhs] at hmul


/-!
## Section 2 (`LEWC2`): Unified Weighted-Gibbs Donsker–Varadhan & Automatic High-Entropy Cutoff
-/

/-- Partition integral of positive continuous weight `w` on probability space `(Ω, μ)`. -/
def probGibbsZ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w : Ω → ℝ) : ℝ :=
  ∫ ω, w ω ∂μ

/-- Weighted Gibbs expectation `(∫ w * f ∂μ) / probGibbsZ μ w`. -/
def probGibbsExpect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w f : Ω → ℝ) : ℝ :=
  (∫ ω, w ω * f ω ∂μ) / probGibbsZ μ w

/-- Weighted Gibbs relative entropy `E_w[q * log q]`. -/
def probGibbsKL {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w q : Ω → ℝ) : ℝ :=
  probGibbsExpect μ w (fun ω ↦ q ω * Real.log (q ω))

private lemma lewc_integrable_bdd {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ ω, |f ω| ≤ B) :
    Integrable f μ :=
  Integrable.mono' (integrable_const (max B 0)) hf_meas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact (hf_bdd ω).trans (le_max_left B 0))

private lemma lewc_integrable_w_mul_bdd {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → ℝ} (hw_cont : Continuous w) (_hw_pos : ∀ ω, 0 < w ω)
    {f : Ω → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ ω, |f ω| ≤ B) :
    Integrable (fun ω ↦ w ω * f ω) μ := by
  obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw_cont.continuousOn
  have hw_le : ∀ ω, |w ω| ≤ max Mw 0 := fun ω ↦ by
    have h1 := hMw ω (Set.mem_univ ω)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left Mw 0)
  exact lewc_integrable_bdd (μ := μ) (hw_cont.measurable.mul hf_meas)
    (B := max Mw 0 * max B 0) (fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (hw_le ω) ((hf_bdd ω).trans (le_max_left B 0))
        (abs_nonneg _) (le_max_right Mw 0))

theorem probGibbsZ_pos {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {w : Ω → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ ω, 0 < w ω) :
    0 < probGibbsZ μ w := by
  obtain ⟨ω₀, _, hω₀⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hw_cont.continuousOn
  obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw_cont.continuousOn
  have hint_w : Integrable w μ :=
    lewc_integrable_bdd (μ := μ) hw_cont.measurable (fun ω ↦ by
      rw [← Real.norm_eq_abs]; exact hMw ω (Set.mem_univ ω))
  have hmono : (∫ _ω : Ω, w ω₀ ∂μ) ≤ probGibbsZ μ w :=
    integral_mono (integrable_const (w ω₀)) hint_w fun ω ↦ hω₀ (Set.mem_univ ω)
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le (hw_pos ω₀) hmono

private lemma lewc_sub_one_le_mul_log {q : ℝ} (hq : 0 ≤ q) :
    q - 1 ≤ q * Real.log q := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp
  · have h1 := Real.add_one_le_exp (-Real.log q)
    have h2 : Real.exp (-Real.log q) = q⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hq_pos]
    rw [h2] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hq_pos.le
    have hrhs : q * q⁻¹ = 1 := mul_inv_cancel₀ hq_pos.ne'
    linarith

private lemma lewc_abs_mul_log_bdd {q Mq : ℝ} (hq_nn : 0 ≤ q) (hq_le : q ≤ Mq) :
    |q * Real.log q| ≤ 1 + max Mq 0 ^ 2 := by
  rcases hq_nn.eq_or_lt with rfl | hq_pos
  · simp only [Real.log_zero, mul_zero, abs_zero]; positivity
  · by_cases hq1 : q ≤ 1
    · have hlog_np : Real.log q ≤ 0 := Real.log_nonpos hq_pos.le hq1
      have hnp : q * Real.log q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq_pos.le hlog_np
      rw [abs_of_nonpos hnp]
      have hge := lewc_sub_one_le_mul_log hq_pos.le
      have hsq : 0 ≤ max Mq 0 ^ 2 := sq_nonneg _
      linarith
    · push Not at hq1
      have hlog_pos : 0 < Real.log q := Real.log_pos hq1
      rw [abs_of_pos (mul_pos hq_pos hlog_pos)]
      have hlog_le : Real.log q ≤ q := by
        have h := Real.log_le_sub_one_of_pos hq_pos
        linarith
      have hmul : q * Real.log q ≤ q ^ 2 := by nlinarith
      have hM : q ≤ max Mq 0 := hq_le.trans (le_max_left Mq 0)
      have hsq : q ^ 2 ≤ max Mq 0 ^ 2 := pow_le_pow_left₀ hq_pos.le hM 2
      linarith

theorem probGibbsKL_nonneg {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ ω, 0 < w ω)
    {q : Ω → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ ω, 0 ≤ q ω)
    {Mq : ℝ} (hq_bdd : ∀ ω, q ω ≤ Mq) (hq_norm : probGibbsExpect μ w q = 1) :
    0 ≤ probGibbsKL μ w q := by
  have hZ := probGibbsZ_pos μ hw_cont hw_pos
  have hq_abs : ∀ ω, |q ω| ≤ max Mq 0 := fun ω ↦ by
    rw [abs_of_nonneg (hq_nn ω)]; exact (hq_bdd ω).trans (le_max_left Mq 0)
  have hint_q := lewc_integrable_w_mul_bdd (μ := μ) hw_cont hw_pos hq_meas hq_abs
  have hint_one := lewc_integrable_w_mul_bdd (μ := μ) hw_cont hw_pos
    (f := fun _ ↦ (1 : ℝ)) measurable_const (B := 1) (fun _ ↦ by norm_num)
  have hint_kl := lewc_integrable_w_mul_bdd (μ := μ) hw_cont hw_pos
    (hq_meas.mul (Real.measurable_log.comp hq_meas))
    (fun ω ↦ lewc_abs_mul_log_bdd (hq_nn ω) (hq_bdd ω))
  have hmono : (∫ ω, (w ω * q ω - w ω * 1) ∂μ) ≤
      ∫ ω, w ω * (q ω * Real.log (q ω)) ∂μ := by
    refine integral_mono (hint_q.sub hint_one) hint_kl fun ω ↦ ?_
    have hpt := mul_le_mul_of_nonneg_left (lewc_sub_one_le_mul_log (hq_nn ω)) (hw_pos ω).le
    linarith
  rw [integral_sub hint_q hint_one] at hmono
  have hq_int : ∫ ω, w ω * q ω ∂μ = probGibbsZ μ w := by
    unfold probGibbsExpect at hq_norm
    exact (div_eq_one_iff_eq hZ.ne').mp hq_norm
  have h1_int : ∫ ω, w ω * (1 : ℝ) ∂μ = probGibbsZ μ w := by
    simp [probGibbsZ]
  rw [hq_int, h1_int, sub_self] at hmono
  unfold probGibbsKL probGibbsExpect
  exact div_nonneg hmono hZ.le

/-- **`LEWC2a` (`probGibbsExpect_exp_le_of_lowEntropy_kl_bound`):**
    Unified Donsker–Varadhan + automatic high-entropy (`c_low * R ^ 4 ≤ KL`) cutoff on any
    compact probability space `(Ω, μ)`: a low-entropy (`KL < c_low * R ^ 4`) linear KL bound
    `E_w[q * G₀.indicator Z] ≤ c_0 * R⁻¹ ^ 4 * (1 + KL(q))` for bounded `0 ≤ Z ≤ B_raw`
    implies `E_w[G₀.indicator (exp ((max c_0 (B_raw / c_low))⁻¹ * R ^ 4 * Z))] ≤ exp 1`. -/
theorem probGibbsExpect_exp_le_of_lowEntropy_kl_bound
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ ω, 0 < w ω)
    {R : ℕ} (hR : 1 ≤ R)
    {G₀ : Set Ω} (hG₀ : MeasurableSet G₀)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ_nn : ∀ ω, 0 ≤ Z ω) {B_raw c_0 c_low : ℝ}
    (hB_nn : 0 ≤ B_raw) (hc_0 : 0 < c_0) (hc_low : 0 < c_low)
    (hZ_bdd : ∀ ω, Z ω ≤ B_raw)
    (hlow : ∀ (q : Ω → ℝ),
      Measurable q → (∀ ω, 0 < q ω) → (∃ Mq : ℝ, ∀ ω, q ω ≤ Mq) →
      probGibbsExpect μ w q = 1 →
      probGibbsKL μ w q < c_low * (R : ℝ) ^ 4 →
      probGibbsExpect μ w (fun ω ↦ q ω * G₀.indicator Z ω) ≤
        c_0 * ((R : ℝ)⁻¹) ^ 4 * (1 + probGibbsKL μ w q)) :
    let c_eff := max c_0 (B_raw / c_low)
    probGibbsExpect μ w
      (G₀.indicator fun ω ↦ Real.exp (c_eff⁻¹ * (R : ℝ) ^ 4 * Z ω)) ≤ Real.exp 1 := by
  intro c_eff
  have hZ_pos := probGibbsZ_pos μ hw_cont hw_pos
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hc_eff_pos : 0 < c_eff := lt_of_lt_of_le hc_0 (le_max_left _ _)
  set lam : ℝ := c_eff⁻¹ * (R : ℝ) ^ 4
  have hlam_pos : 0 < lam := mul_pos (inv_pos.mpr hc_eff_pos) (pow_pos hR_pos 4)
  set a : Ω → ℝ := fun ω ↦ lam * G₀.indicator Z ω
  have ha_meas : Measurable a := measurable_const.mul (hZ_meas.indicator hG₀)
  have ha_nn : ∀ ω, 0 ≤ a ω := fun ω ↦
    mul_nonneg hlam_pos.le (Set.indicator_nonneg (fun u _ ↦ hZ_nn u) ω)
  have ha_bdd : ∀ ω, a ω ≤ lam * B_raw := fun ω ↦ by
    dsimp only [a]
    refine mul_le_mul_of_nonneg_left ?_ hlam_pos.le
    by_cases hω : ω ∈ G₀
    · rw [Set.indicator_of_mem hω]; exact hZ_bdd ω
    · rw [Set.indicator_of_notMem hω]; exact hB_nn
  set ea : Ω → ℝ := fun ω ↦ Real.exp (a ω)
  have hea_meas : Measurable ea := Real.continuous_exp.measurable.comp ha_meas
  have hea_bdd : ∀ ω, |ea ω| ≤ Real.exp (lam * B_raw) := fun ω ↦ by
    dsimp only [ea]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (ha_bdd ω)
  have hint_ea := lewc_integrable_w_mul_bdd (μ := μ) hw_cont hw_pos hea_meas hea_bdd
  have hint_one := lewc_integrable_w_mul_bdd (μ := μ) hw_cont hw_pos
    (f := fun _ ↦ (1 : ℝ)) measurable_const (B := 1) (fun _ ↦ by norm_num)
  set Z_star : ℝ := probGibbsExpect μ w ea
  have hZstar_ge1 : 1 ≤ Z_star := by
    unfold Z_star probGibbsExpect
    rw [one_le_div hZ_pos]
    have hmono : (∫ ω, w ω * 1 ∂μ) ≤ ∫ ω, w ω * ea ω ∂μ :=
      integral_mono hint_one hint_ea fun ω ↦
        mul_le_mul_of_nonneg_left (Real.one_le_exp (ha_nn ω)) (hw_pos ω).le
    simpa [probGibbsZ] using hmono
  have hZstar_pos : 0 < Z_star := lt_of_lt_of_le zero_lt_one hZstar_ge1
  set q_star : Ω → ℝ := fun ω ↦ ea ω / Z_star
  have hq_meas : Measurable q_star := hea_meas.div_const Z_star
  have hq_pos : ∀ ω, 0 < q_star ω := fun ω ↦ div_pos (Real.exp_pos _) hZstar_pos
  set Mq : ℝ := Real.exp (lam * B_raw) / Z_star
  have hq_bdd : ∀ ω, q_star ω ≤ Mq := fun ω ↦
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (ha_bdd ω)) hZstar_pos.le
  have hq_abs : ∀ ω, |q_star ω| ≤ Mq := fun ω ↦ by
    rw [abs_of_pos (hq_pos ω)]; exact hq_bdd ω
  have hint_q := lewc_integrable_w_mul_bdd (μ := μ) hw_cont hw_pos hq_meas hq_abs
  have hq_norm : probGibbsExpect μ w q_star = 1 := by
    unfold probGibbsExpect q_star
    have hpt : (fun ω ↦ w ω * (ea ω / Z_star)) = fun ω ↦ Z_star⁻¹ * (w ω * ea ω) :=
      funext fun _ ↦ by ring
    rw [hpt, integral_const_mul, mul_div_assoc]
    change Z_star⁻¹ * Z_star = 1
    exact inv_mul_cancel₀ hZstar_pos.ne'
  have hkl_nn : 0 ≤ probGibbsKL μ w q_star :=
    probGibbsKL_nonneg hw_cont hw_pos hq_meas (fun ω ↦ (hq_pos ω).le) hq_bdd hq_norm
  have hqz_le : probGibbsExpect μ w (fun ω ↦ q_star ω * G₀.indicator Z ω) ≤
      c_eff * ((R : ℝ)⁻¹) ^ 4 * (1 + probGibbsKL μ w q_star) := by
    by_cases hlt : probGibbsKL μ w q_star < c_low * (R : ℝ) ^ 4
    · have h1 := hlow q_star hq_meas hq_pos ⟨Mq, hq_bdd⟩ hq_norm hlt
      have hc_le : c_0 ≤ c_eff := le_max_left _ _
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc_le (by positivity)) (by linarith))
    · push Not at hlt
      have hint_qz := lewc_integrable_w_mul_bdd (μ := μ) hw_cont hw_pos
        (f := fun ω ↦ q_star ω * G₀.indicator Z ω)
        (hq_meas.mul (hZ_meas.indicator hG₀))
        (B := Mq * B_raw) (fun ω ↦ by
          rw [abs_mul, abs_of_pos (hq_pos ω)]
          refine mul_le_mul (hq_bdd ω) ?_ (abs_nonneg _) (le_trans (hq_pos ω).le (hq_bdd ω))
          by_cases hω : ω ∈ G₀
          · rw [Set.indicator_of_mem hω, abs_of_nonneg (hZ_nn ω)]; exact hZ_bdd ω
          · rw [Set.indicator_of_notMem hω, abs_zero]; exact hB_nn)
      have hraw_le :
          probGibbsExpect μ w (fun ω ↦ q_star ω * G₀.indicator Z ω) ≤ B_raw := by
        have h1 : probGibbsExpect μ w (fun ω ↦ q_star ω * G₀.indicator Z ω) ≤
            B_raw * probGibbsExpect μ w q_star := by
          unfold probGibbsExpect
          rw [← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ hZ_pos.le
          rw [← integral_const_mul]
          refine integral_mono hint_qz (hint_q.const_mul B_raw) fun ω ↦ ?_
          have hz_le : G₀.indicator Z ω ≤ B_raw := by
            by_cases hω : ω ∈ G₀
            · rw [Set.indicator_of_mem hω]; exact hZ_bdd ω
            · rw [Set.indicator_of_notMem hω]; exact hB_nn
          have hm := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hz_le (hq_pos ω).le) (hw_pos ω).le
          linarith
        rwa [hq_norm, mul_one] at h1
      have hkl_ge1 : 1 ≤ (c_low * (R : ℝ) ^ 4)⁻¹ * probGibbsKL μ w q_star := by
        have hp : 0 < c_low * (R : ℝ) ^ 4 := mul_pos hc_low (pow_pos hR_pos 4)
        have hm := mul_le_mul_of_nonneg_left hlt (inv_nonneg.mpr hp.le)
        rwa [inv_mul_cancel₀ hp.ne'] at hm
      have hc_le : B_raw / c_low ≤ c_eff := le_max_right _ _
      calc probGibbsExpect μ w (fun ω ↦ q_star ω * G₀.indicator Z ω)
          ≤ B_raw := hraw_le
        _ ≤ B_raw * ((c_low * (R : ℝ) ^ 4)⁻¹ * probGibbsKL μ w q_star) :=
            le_mul_of_one_le_right hB_nn hkl_ge1
        _ = (B_raw / c_low) * ((R : ℝ)⁻¹) ^ 4 * probGibbsKL μ w q_star := by
            rw [inv_pow]; field_simp [hc_low.ne', hR_pos.ne']
        _ ≤ c_eff * ((R : ℝ)⁻¹) ^ 4 * (1 + probGibbsKL μ w q_star) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hc_le (by positivity))
              (by linarith) hkl_nn (by positivity)
  have hsat : probGibbsKL μ w q_star =
      lam * probGibbsExpect μ w (fun ω ↦ q_star ω * G₀.indicator Z ω) -
        Real.log Z_star := by
    have hint_qa := lewc_integrable_w_mul_bdd (μ := μ) hw_cont hw_pos
      (f := fun ω ↦ q_star ω * a ω) (hq_meas.mul ha_meas)
      (B := Mq * (lam * B_raw)) (fun ω ↦ by
        rw [abs_mul, abs_of_pos (hq_pos ω), abs_of_nonneg (ha_nn ω)]
        exact mul_le_mul (hq_bdd ω) (ha_bdd ω) (ha_nn ω)
          (le_trans (hq_pos ω).le (hq_bdd ω)))
    have hpt : (fun ω ↦ w ω * (q_star ω * Real.log (q_star ω))) =
        fun ω ↦ w ω * (q_star ω * a ω) - Real.log Z_star * (w ω * q_star ω) := by
      funext ω
      have hlog : Real.log (q_star ω) = a ω - Real.log Z_star := by
        dsimp only [q_star, ea]
        rw [Real.log_div (Real.exp_pos _).ne' hZstar_pos.ne', Real.log_exp]
      rw [hlog]; ring
    unfold probGibbsKL probGibbsExpect
    rw [hpt, integral_sub hint_qa (hint_q.const_mul (Real.log Z_star)),
      integral_const_mul, sub_div, mul_div_assoc]
    have hqa : (∫ ω, w ω * (q_star ω * a ω) ∂μ) / probGibbsZ μ w =
        lam * probGibbsExpect μ w (fun ω ↦ q_star ω * G₀.indicator Z ω) := by
      unfold probGibbsExpect
      have hpt2 : (fun ω ↦ w ω * (q_star ω * a ω)) =
          fun ω ↦ lam * (w ω * (q_star ω * G₀.indicator Z ω)) := by
        funext ω; dsimp only [a]; ring
      rw [hpt2, integral_const_mul, mul_div_assoc]
    change (∫ ω, w ω * (q_star ω * a ω) ∂μ) / probGibbsZ μ w -
        Real.log Z_star * probGibbsExpect μ w q_star = _
    rw [hqa, hq_norm, mul_one]
    rfl
  have hmul_qz := mul_le_mul_of_nonneg_left hqz_le hlam_pos.le
  have hcan : lam * (c_eff * ((R : ℝ)⁻¹) ^ 4 * (1 + probGibbsKL μ w q_star)) =
      1 + probGibbsKL μ w q_star := by
    dsimp only [lam]
    rw [inv_pow]; field_simp [hc_eff_pos.ne', hR_pos.ne']
  rw [hcan] at hmul_qz
  have hlog_le1 : Real.log Z_star ≤ 1 := by linarith [hsat, hmul_qz]
  have hZstar_le : Z_star ≤ Real.exp 1 := by
    rw [← Real.exp_log hZstar_pos]
    exact Real.exp_le_exp.mpr hlog_le1
  have hint_ind := lewc_integrable_w_mul_bdd (μ := μ) hw_cont hw_pos
    (f := G₀.indicator fun ω ↦ Real.exp (lam * Z ω))
    ((Real.continuous_exp.measurable.comp
      ((measurable_const (a := lam)).mul hZ_meas)).indicator hG₀)
    (B := Real.exp (lam * B_raw)) (fun ω ↦ by
      by_cases hω : ω ∈ G₀
      · rw [Set.indicator_of_mem hω, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hZ_bdd ω) hlam_pos.le)
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact (Real.exp_pos _).le)
  have hind_le : probGibbsExpect μ w
      (G₀.indicator fun ω ↦ Real.exp (lam * Z ω)) ≤ Z_star := by
    unfold Z_star probGibbsExpect
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    refine integral_mono hint_ind hint_ea fun ω ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hw_pos ω).le
    by_cases hω : ω ∈ G₀
    · simp only [Set.indicator_of_mem hω, ea, a, le_refl]
    · simp only [Set.indicator_of_notMem hω, ea, a, mul_zero, Real.exp_zero, zero_le_one]
  exact hind_le.trans hZstar_le

/-- **`LEWC2b` (`ymExpect4D_exp_le_of_lowEntropy_collar_bound`):**
    Global `ymExpect4D` specialization of `probGibbsExpect_exp_le_of_lowEntropy_kl_bound`. -/
theorem ymExpect4D_exp_le_of_lowEntropy_collar_bound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {G₀ : Set (Link4D (cube4 M) → G)} (hG₀ : MeasurableSet G₀)
    {Y : (Link4D (cube4 M) → G) → ℝ} (hY_cont : Continuous Y)
    {B_raw c_0 c_low : ℝ} (hB_nn : 0 ≤ B_raw) (hc_0 : 0 < c_0) (hc_low : 0 < c_low)
    (hY_bdd : ∀ U, |Y U| ≤ B_raw)
    (hlow : ∀ (q : (Link4D (cube4 M) → G) → ℝ),
      Measurable q → (∀ U, 0 < q U) → (∃ Mq : ℝ, ∀ U, q U ≤ Mq) →
      ymExpect4D G s β (cube4 M) q = 1 →
      ymExpect4D G s β (cube4 M) (fun U ↦ q U * Real.log (q U)) < c_low * (R : ℝ) ^ 4 →
      ymExpect4D G s β (cube4 M) (fun U ↦ q U * G₀.indicator (fun W ↦ |Y W|) U) ≤
        c_0 * ((R : ℝ)⁻¹) ^ 4 *
          (1 + ymExpect4D G s β (cube4 M) (fun U ↦ q U * Real.log (q U)))) :
    let c_eff := max c_0 (B_raw / c_low)
    ymExpect4D G s β (cube4 M)
      (G₀.indicator fun U ↦ Real.exp (c_eff⁻¹ * (R : ℝ) ^ 4 * |Y U|)) ≤ Real.exp 1 := by
  have : IsProbabilityMeasure (linkHaar4D G (cube4 M)) := by
    unfold linkHaar4D; infer_instance
  exact probGibbsExpect_exp_le_of_lowEntropy_kl_bound
    (continuous_wilsonBoltzmann4D G hs β) (fun U ↦ wilsonBoltzmann4D_pos s β U)
    hR hG₀ hY_cont.abs.measurable (fun U ↦ abs_nonneg (Y U)) hB_nn hc_0 hc_low hY_bdd hlow

/-- **`LEWC2c` (`ballCondExpect_weibull_moments_of_lowEntropy_collar_bound`):**
    Conditional `(2 * R + 1)`-ball sub-Weibull moment generator for
    `AlgebraicCollarContinuumSO4MasterHyp`: for EVERY exterior link configuration `W` and EVERY
    Weibull order `1 ≤ L` (`p_uv = 4 * L`: covering `p_uv = 4, L = 1` AND `p_uv = 8, L = 2`!),
    a low-entropy (`KL < c_low * R ^ 4`) linear KL bound on `|Y| ^ ((L : ℝ)⁻¹)` yields all
    conditional sub-Weibull moments
    `ballCondExpect ... (G₀.indicator (|Y| ^ n)) W ≤
      exp 1 * (((L * c_eff) ^ L * R⁻¹ ^ (4 * L)) ^ n) * (n!) ^ L`! -/
theorem ballCondExpect_weibull_moments_of_lowEntropy_collar_bound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R L : ℕ} [NeZero M]
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    (W : Link4D (cube4 M) → G)
    {G₀ : Set (Link4D (cube4 M) → G)} (hG₀ : MeasurableSet G₀)
    {Y : (Link4D (cube4 M) → G) → ℝ} (hY_cont : Continuous Y)
    {B_root c_0 c_low : ℝ} (hB_nn : 0 ≤ B_root) (hc_0 : 0 < c_0) (hc_low : 0 < c_low)
    (hY_bdd : ∀ U, |Y U| ^ ((L : ℝ)⁻¹) ≤ B_root)
    (hlow : ∀ (q : (Subtype (ballLinkPred M (2 * R + 1) 0) → G) → ℝ),
      Measurable q → (∀ u_in, 0 < q u_in) → (∃ Mq : ℝ, ∀ u_in, q u_in ≤ Mq) →
      probGibbsExpect (ballLinkHaar G M (2 * R + 1) 0)
        (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M (2 * R + 1) 0 u_in W)) q = 1 →
      probGibbsKL (ballLinkHaar G M (2 * R + 1) 0)
        (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M (2 * R + 1) 0 u_in W)) q <
          c_low * (R : ℝ) ^ 4 →
      probGibbsExpect (ballLinkHaar G M (2 * R + 1) 0)
        (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M (2 * R + 1) 0 u_in W))
        (fun u_in ↦ q u_in *
          (G₀.indicator (fun U ↦ |Y U| ^ ((L : ℝ)⁻¹))
            (patchBallLinks M (2 * R + 1) 0 u_in W))) ≤
        c_0 * ((R : ℝ)⁻¹) ^ 4 *
          (1 + probGibbsKL (ballLinkHaar G M (2 * R + 1) 0)
            (fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M (2 * R + 1) 0 u_in W)) q)) :
    let c_eff := max c_0 (B_root / c_low)
    ∀ n : ℕ,
      ballCondExpect G s β M (2 * R + 1) 0 (G₀.indicator fun U ↦ |Y U| ^ n) W ≤
        Real.exp 1 * (((L : ℝ) * c_eff) ^ L * ((R : ℝ)⁻¹) ^ (4 * L)) ^ n *
          (Nat.factorial n : ℝ) ^ L := by
  intro c_eff n
  have : IsProbabilityMeasure (ballLinkHaar G M (2 * R + 1) 0) := by
    unfold ballLinkHaar; infer_instance
  have hpatch_cont : Continuous
      (fun u_in : Subtype (ballLinkPred M (2 * R + 1) 0) → G ↦
        patchBallLinks M (2 * R + 1) 0 u_in W) := by
    refine continuous_pi fun e ↦ ?_
    unfold patchBallLinks
    by_cases he : ballLinkPred M (2 * R + 1) 0 e
    · simp only [he, ↓reduceDIte]
      exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M (2 * R + 1) 0))
    · simp only [he, ↓reduceDIte]
      exact continuous_const
  let w : (Subtype (ballLinkPred M (2 * R + 1) 0) → G) → ℝ :=
    fun u_in ↦ wilsonBoltzmann4D s β (patchBallLinks M (2 * R + 1) 0 u_in W)
  have hw_cont : Continuous w := (continuous_wilsonBoltzmann4D G hs β).comp hpatch_cont
  have hw_pos : ∀ u_in, 0 < w u_in := fun _ ↦ Real.exp_pos _
  let E_in : Set (Subtype (ballLinkPred M (2 * R + 1) 0) → G) :=
    (fun u_in ↦ patchBallLinks M (2 * R + 1) 0 u_in W) ⁻¹' G₀
  have hE_meas : MeasurableSet E_in := hG₀.preimage hpatch_cont.measurable
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let Z_in : (Subtype (ballLinkPred M (2 * R + 1) 0) → G) → ℝ :=
    fun u_in ↦ |Y (patchBallLinks M (2 * R + 1) 0 u_in W)| ^ ((L : ℝ)⁻¹)
  have hZ_cont : Continuous Z_in :=
    ((hY_cont.comp hpatch_cont).abs).rpow_const fun _ ↦ Or.inr (inv_nonneg.mpr hL_pos.le)
  have hlow_in : ∀ (q : (Subtype (ballLinkPred M (2 * R + 1) 0) → G) → ℝ),
      Measurable q → (∀ u_in, 0 < q u_in) → (∃ Mq : ℝ, ∀ u_in, q u_in ≤ Mq) →
      probGibbsExpect (ballLinkHaar G M (2 * R + 1) 0) w q = 1 →
      probGibbsKL (ballLinkHaar G M (2 * R + 1) 0) w q < c_low * (R : ℝ) ^ 4 →
      probGibbsExpect (ballLinkHaar G M (2 * R + 1) 0) w
        (fun u_in ↦ q u_in * E_in.indicator Z_in u_in) ≤
        c_0 * ((R : ℝ)⁻¹) ^ 4 *
          (1 + probGibbsKL (ballLinkHaar G M (2 * R + 1) 0) w q) := by
    intro q hqm hqp hqb hqn hqk
    have hind_eq : (fun u_in ↦ q u_in * E_in.indicator Z_in u_in) =
        fun u_in ↦ q u_in *
          (G₀.indicator (fun U ↦ |Y U| ^ ((L : ℝ)⁻¹))
            (patchBallLinks M (2 * R + 1) 0 u_in W)) := by
      funext u_in
      by_cases hu : u_in ∈ E_in
      · have hmem : patchBallLinks M (2 * R + 1) 0 u_in W ∈ G₀ := hu
        simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hmem, Z_in]
      · have hnmem : patchBallLinks M (2 * R + 1) 0 u_in W ∉ G₀ := hu
        simp only [Set.indicator_of_notMem hu, Set.indicator_of_notMem hnmem]
    rw [hind_eq]
    exact hlow q hqm hqp hqb hqn hqk
  have hmgf := probGibbsExpect_exp_le_of_lowEntropy_kl_bound hw_cont hw_pos hR hE_meas
    hZ_cont.measurable (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    hB_nn hc_0 hc_low (fun u_in ↦ hY_bdd _) hlow_in
  have hc_eff_pos : 0 < c_eff := lt_of_lt_of_le hc_0 (le_max_left _ _)
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  set lam : ℝ := c_eff⁻¹ * (R : ℝ) ^ 4
  have hlam_pos : 0 < lam := mul_pos (inv_pos.mpr hc_eff_pos) (pow_pos hR_pos 4)
  set K_n : ℝ := (((L : ℝ) * lam⁻¹) ^ L) ^ n * (Nat.factorial n : ℝ) ^ L
  have hKn_nn : 0 ≤ K_n := by
    dsimp only [K_n]
    have hf_nn : (0 : ℝ) ≤ (Nat.factorial n : ℝ) := Nat.cast_nonneg _
    positivity
  have hZ_pos := probGibbsZ_pos (ballLinkHaar G M (2 * R + 1) 0) hw_cont hw_pos
  let F_pow : (Subtype (ballLinkPred M (2 * R + 1) 0) → G) → ℝ :=
    fun u_in ↦ |Y (patchBallLinks M (2 * R + 1) 0 u_in W)| ^ n
  have hFp_cont : Continuous F_pow := ((hY_cont.comp hpatch_cont).abs).pow n
  obtain ⟨My, hMy⟩ := isCompact_univ.exists_bound_of_continuousOn hFp_cont.continuousOn
  have hint_lhs := lewc_integrable_w_mul_bdd (μ := ballLinkHaar G M (2 * R + 1) 0) hw_cont hw_pos
    (f := fun u_in ↦ (G₀.indicator fun U ↦ |Y U| ^ n) (patchBallLinks M (2 * R + 1) 0 u_in W))
    (((hY_cont.abs.pow n).measurable.indicator hG₀).comp hpatch_cont.measurable)
    (B := max My 0) (fun u_in ↦ by
      by_cases hmem : patchBallLinks M (2 * R + 1) 0 u_in W ∈ G₀
      · simp only [Set.indicator_of_mem hmem]
        rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) n)]
        have h1 := hMy u_in (Set.mem_univ u_in)
        dsimp only [F_pow] at h1
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) n)] at h1
        exact h1.trans (le_max_left My 0)
      · simp only [Set.indicator_of_notMem hmem, abs_zero]
        exact le_max_right My 0)
  have hint_exp := lewc_integrable_w_mul_bdd (μ := ballLinkHaar G M (2 * R + 1) 0) hw_cont hw_pos
    (f := E_in.indicator fun u_in ↦ Real.exp (lam * Z_in u_in))
    ((Real.continuous_exp.comp ((continuous_const (y := lam)).mul hZ_cont)).measurable.indicator
      hE_meas)
    (B := Real.exp (lam * B_root)) (fun u_in ↦ by
      by_cases hu : u_in ∈ E_in
      · rw [Set.indicator_of_mem hu, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hY_bdd _) hlam_pos.le)
      · rw [Set.indicator_of_notMem hu, abs_zero]; exact (Real.exp_pos _).le)
  have hmono : ballCondExpect G s β M (2 * R + 1) 0 (G₀.indicator fun U ↦ |Y U| ^ n) W ≤
      K_n * probGibbsExpect (ballLinkHaar G M (2 * R + 1) 0) w
        (E_in.indicator fun u_in ↦ Real.exp (lam * Z_in u_in)) := by
    unfold ballCondExpect probGibbsExpect
    have hpart_eq : ballCondPartition G s β M (2 * R + 1) 0 W =
        probGibbsZ (ballLinkHaar G M (2 * R + 1) 0) w := rfl
    rw [hpart_eq, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    rw [← integral_const_mul]
    refine integral_mono hint_lhs (hint_exp.const_mul K_n) fun u_in ↦ ?_
    by_cases hu : u_in ∈ E_in
    · have hmem : patchBallLinks M (2 * R + 1) 0 u_in W ∈ G₀ := hu
      simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hmem]
      have hw_le := weibull_pow_le_factorial_mul_exp hL n hlam_pos
        (abs_nonneg (Y (patchBallLinks M (2 * R + 1) 0 u_in W)))
      have hm := mul_le_mul_of_nonneg_left hw_le (hw_pos u_in).le
      dsimp only [K_n, Z_in, w] at hm ⊢
      linarith
    · have hnmem : patchBallLinks M (2 * R + 1) 0 u_in W ∉ G₀ := hu
      simp only [Set.indicator_of_notMem hu, Set.indicator_of_notMem hnmem, mul_zero, le_refl]
  have hcoef :
      ((L : ℝ) * lam⁻¹) ^ L = ((L : ℝ) * c_eff) ^ L * ((R : ℝ)⁻¹) ^ (4 * L) := by
    dsimp only [lam]
    have h1 : (L : ℝ) * (c_eff⁻¹ * (R : ℝ) ^ 4)⁻¹ =
        ((L : ℝ) * c_eff) * ((R : ℝ)⁻¹) ^ 4 := by
      rw [mul_inv, inv_inv, inv_pow]; ring
    rw [h1, mul_pow, ← pow_mul]
  calc ballCondExpect G s β M (2 * R + 1) 0 (G₀.indicator fun U ↦ |Y U| ^ n) W
      ≤ K_n * Real.exp 1 := hmono.trans (mul_le_mul_of_nonneg_left hmgf hKn_nn)
    _ = Real.exp 1 * (((L : ℝ) * c_eff) ^ L * ((R : ℝ)⁻¹) ^ (4 * L)) ^ n *
          (Nat.factorial n : ℝ) ^ L := by
        dsimp only [K_n]; rw [hcoef]; ring


/-!
## Section 3 (`LEWC3`): `hlf`-Free & Riccati-Free Low-Entropy Collar Finish-Line Welds
-/

/-- **`LEWC3a` (`hlfFree_hoffB_of_spanningCutSet_lowEntropy_collar`):**
    Combines `LEWC2b` with `SCHF3c`
    (`faithful_hann_uv_and_hoffB_hlfFree_of_spanningCutSet_subexp_mgf`,
    unconditional 4D FILS chessboard `hlf`) to discharge `hann_uv`, linear-`k!` `hoffB`, and
    `(k!)²` `hoffB` strictly from the low-entropy (`KL < c_low * R ^ 4`) collar bound
    on `spanningCutSetGoodEvent4D`, with ZERO `hlf` premise and ZERO Riccati `θ r, κ r`. -/
theorem hlfFree_hoffB_of_spanningCutSet_lowEntropy_collar
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf C_low c_low δ_uv ε₀ : ℝ}
    (hℓ : 0 < ℓ_conf) (_hC_low : 0 < C_low) (hc_low : 0 < c_low)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1) (hε₀ : 0 < ε₀)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hlow : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ (q : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ),
        Measurable q → (∀ U, 0 < q U) → (∃ Mq : ℝ, ∀ U, q U ≤ Mq) →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) q = 1 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦ q U * Real.log (q U)) < c_low * (R : ℝ) ^ 4 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦ q U * (spanningCutSetGoodEvent4D F_sc ε₀
              (twoLoopTorusSide M₁ K m) R).indicator
            (fun W ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R (plaqCubeCellField F_sc.wilsonPlaq) 0 W|) U) ≤
          F_sc.c_R * C_low * ((R : ℝ)⁻¹) ^ 4 *
            (1 + ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (fun U ↦ q U * Real.log (q U)))) :
    let C_ann₀ := max 1 (max C_low (2 / (F_sc.c_R * c_low)))
    let C_lin := 2 * ((24 : ℝ) ^ 4 * (Real.exp 1 * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ))
    1 ≤ C_lin ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
            (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
          C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  intro C_ann₀ C_lin
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hs1_pos : 0 < F_sc.wilsonPlaq 1 := by
    change 0 < charPlaq G_sc F_sc.rep 1
    rw [CarrierSmallBallRate4D.charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim)
  have habs : ∀ u : G_sc, |F_sc.wilsonPlaq u| ≤ F_sc.wilsonPlaq 1 := fun u ↦ by
    change |charPlaq G_sc F_sc.rep u| ≤ charPlaq G_sc F_sc.rep 1
    rw [CarrierSmallBallRate4D.charPlaq_one_dim]
    exact abs_charPlaq_le_dim G_sc F_sc.rep u
  have hC₀_ge1 : 1 ≤ C_ann₀ := le_max_left 1 _
  have he1 : 1 ≤ Real.exp 1 := (by norm_num : (1 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp 1)
  have hmgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ Real.exp 1 := by
    filter_upwards [hlow] with m hm_low R hR1 hRa
    set M_m := twoLoopTorusSide M₁ K m
    have hG_meas : MeasurableSet (spanningCutSetGoodEvent4D F_sc ε₀ M_m R) :=
      (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀).2.1
    have hY_cont := continuous_annulusCondCentred G_sc hs_cont (β_sc m) (M := M_m) (R := R)
      (fun z ↦ continuous_plaqCubeCellField hs_cont z) 0
    have hY_le2 : ∀ U, |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R
        (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ≤ 2 := fun U ↦
      (abs_annulusCondCentred_le_collar_osc_and_two G_sc hs_cont (β_sc m) M_m R 0 0
        (plaqCubeCellField F_sc.wilsonPlaq) (fun z ↦ continuous_plaqCubeCellField hs_cont z)
        (fun x v W ↦ plaqCubeCellField_shift F_sc.wilsonPlaq x v W) U).2.2.2 habs hs1_pos
    set c_0 := F_sc.c_R * C_ann₀
    have hc_0_pos : 0 < c_0 := mul_pos hcR (by linarith)
    have hlow_c0 : ∀ (q : (Link4D (cube4 M_m) → G_sc) → ℝ),
        Measurable q → (∀ U, 0 < q U) → (∃ Mq : ℝ, ∀ U, q U ≤ Mq) →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) q = 1 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          (fun U ↦ q U * Real.log (q U)) < c_low * (R : ℝ) ^ 4 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          (fun U ↦ q U * (spanningCutSetGoodEvent4D F_sc ε₀ M_m R).indicator
            (fun W ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R
              (plaqCubeCellField F_sc.wilsonPlaq) 0 W|) U) ≤
          c_0 * ((R : ℝ)⁻¹) ^ 4 *
            (1 + ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (fun U ↦ q U * Real.log (q U))) := by
      intro q hqm hqp hqb hqn hqk
      have h1 := hm_low R hR1 hRa q hqm hqp hqb hqn hqk
      have hC_le : C_low ≤ C_ann₀ := (le_max_left _ _).trans (le_max_right 1 _)
      have : IsProbabilityMeasure (linkHaar4D G_sc (cube4 M_m)) := by
        unfold linkHaar4D; infer_instance
      obtain ⟨Mq, hMq⟩ := hqb
      have hkl_nn : 0 ≤ ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
          (fun U ↦ q U * Real.log (q U)) :=
        probGibbsKL_nonneg (continuous_wilsonBoltzmann4D G_sc hs_cont (β_sc m))
          (fun U ↦ wilsonBoltzmann4D_pos F_sc.wilsonPlaq (β_sc m) U)
          hqm (fun U ↦ (hqp U).le) hMq hqn
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le hcR.le) (by positivity))
        (by linarith))
    have hmax_eq : max c_0 (2 / c_low) = c_0 := by
      apply max_eq_left
      have h2_le : 2 / (F_sc.c_R * c_low) ≤ C_ann₀ :=
        (le_max_right _ _).trans (le_max_right 1 _)
      have hm := mul_le_mul_of_nonneg_left h2_le hcR.le
      have hid : F_sc.c_R * (2 / (F_sc.c_R * c_low)) = 2 / c_low := by
        field_simp [hcR.ne', hc_low.ne']
      dsimp only [c_0]; linarith
    have hexp := ymExpect4D_exp_le_of_lowEntropy_collar_bound G_sc hs_cont (β_sc m) hR1
      hG_meas hY_cont (by norm_num : (0 : ℝ) ≤ 2) hc_0_pos hc_low hY_le2 hlow_c0
    dsimp only at hexp
    rwa [hmax_eq] at hexp
  have hschf := faithful_hann_uv_and_hoffB_hlfFree_of_spanningCutSet_subexp_mgf F_sc
    hℓ hC₀_ge1 he1 huv_pos huv_le1 hε₀ hK_top hβ_top hmgf
  exact ⟨hschf.2.1, hschf.2.2.2.1, hschf.2.2.2.2⟩

/-- **`LEWC3b` (`RiccatiFreeLowEntropyLayer2AHyp`, `0` `let`/`have` in `Prop`):**
    Replaces `FarGeometryIncrementHyp` (and its dyadic Riccati sequences `θ r, κ r` + `A_G`) in
    `CoverFarGeometryTwoLoopLayer2AHyp` (`SAF4a`) with the single low-entropy (`KL < c_low * R^4`)
    collar sensitivity bound on `spanningCutSetGoodEvent4D`. -/
def RiccatiFreeLowEntropyLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_low c_low δ_uv ε₀ c_AF Λ_YM : ℝ) (mdl₂ : ℝ → ℝ)
    (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
    0 < C_low ∧ 0 < c_low ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
    0 < c_AF ∧ 0 < Λ_YM ∧ 0 < δ4 ∧
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ (q : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ),
        Measurable q → (∀ U, 0 < q U) → (∃ Mq : ℝ, ∀ U, q U ≤ Mq) →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) q = 1 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦ q U * Real.log (q U)) < c_low * (R : ℝ) ^ 4 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (fun U ↦ q U * (spanningCutSetGoodEvent4D F_sc ε₀
              (twoLoopTorusSide M₁ K m) R).indicator
            (fun W ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R (plaqCubeCellField F_sc.wilsonPlaq) 0 W|) U) ≤
          F_sc.c_R * C_low * ((R : ℝ)⁻¹) ^ 4 *
            (1 + ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (fun U ↦ q U * Real.log (q U)))) ∧
    (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule k),
      IsOffDiagWithSep k δ R_s F_s.1 →
      ∃ (K_iso : ℕ → SpacetimeN k → ℝ) (ε_mid : ℕ → ℝ) (C_reg : ℝ) (p_k : ℕ),
        (∀ m : ℕ, 0 ≤ ε_mid m) ∧
        Tendsto ε_mid atTop (𝓝 0) ∧
        0 ≤ C_reg ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
          K_iso m (o4EquivN k Q x) = K_iso m x) ∧
        (∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
          ContDiff ℝ (2 : ℕ)
            (fun x : SpacetimeN k ↦
              schwartzO4N k Q⁻¹ F_s.1 x * ((K_iso m x : ℝ) : ℂ))) ∧
        ∀ᶠ m : ℕ in atTop,
          (∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN k),
            ‖fderiv ℝ (fderiv ℝ
              (fun z : SpacetimeN k ↦
                schwartzO4N k Q⁻¹ F_s.1 z * ((K_iso m z : ℝ) : ℂ))) x‖ ≤
              C_reg * (1 + |Real.log (twoLoopSpacing ℓ_conf M₁ m)|) ^ p_k) ∧
          (∀ n : Fin k → Fin 4 → ℤ,
            gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n ∈ offDiagShell4D k δ →
            (∀ i : Fin k,
              euclidNormSq4 (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n i) ≤ R_s ^ 2) →
            |siteCorrSites F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (n i)) -
              K_iso m (gridMidpointN (twoLoopSpacing ℓ_conf M₁ m) k n)| ≤
              ε_mid m)) ∧
    ContinuousOn mdl₂ (Set.Ioi 0) ∧
    (∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G_sc L_sc) Λ_YM r) ∧
    LatticeTwoPointMatch L_sc (twoLoopTorusSide M₁ K)
      (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₁ K m)))
      (twoLoopSpacing ℓ_conf M₁) β_sc
      (fun m ↦ rescaledCubeField L_sc.carrier
        (canonicalCubeScale (killingRatio L_sc) (twoLoopSpacing ℓ_conf M₁) m)
        (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)))
      (twoLoopMatchWeight (twoLoopRatio4D G_sc L_sc) Λ_YM) mdl₂ ∧
    (∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
          β_sc (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖)

/-- **`LEWC3c`
    (`clayCompleteCorrelator_of_unboundedCold_lowEntropyCollar_and_algebraicCollar_layer3B`):**
    Riccati-free, `hlf`-free, `m_CT`-free finish-line weld from `UnboundedCold` +
    `RiccatiFreeLowEntropyLayer2AHyp` + `AlgebraicCollarLayer3BAtLatticeLimitHyp`. -/
theorem clayCompleteCorrelator_of_unboundedCold_lowEntropyCollar_and_algebraicCollar_layer3B
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (hUNB : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq))
    (h2A : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      RiccatiFreeLowEntropyLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M₀ K (dyadicLastColdSchedule G L M₀))
    (h3B : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      AlgebraicCollarLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  set β_lat := dyadicLastColdSchedule G L M₀
  have hβ_pos : ∀ m : ℕ, 0 < β_lat m := dyadicLastColdSchedule_pos G L hM₀
  have hβ_top : Tendsto β_lat atTop atTop :=
    (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hUNB
  have hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80 :=
    dyadicLastColdSchedule_cold G L hM₀
  set F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  refine clayCompleteCorrelator_of_coldSchedule_twoLoopWalls_and_latticeLimitTarget L
    hℓ β_lat hβ_pos hcold (fun K hK_top hKm ↦ ?_) (fun K hK_top hKm ↦
      latticeLimitTarget_of_algebraicCollarAtLatticeLimit L F_sc rfl rfl F_faith hℓ
        hβ_pos hβ_top hK_top hKm hcold (h3B K hK_top hKm))
  obtain ⟨C_low, c_low, δ_uv, ε₀, c_AF, Λ_YM, mdl₂, T₀, δ4, hC_low, hc_low, huv_pos,
    huv_le1, hε₀, hc_AF, hΛ_pos, hδ4, hlow, hmid, hmdl₂_cont, hmdl₂_eq, hmatch, hUrs⟩ :=
    h2A K hK_top hKm
  obtain ⟨hClin_ge1, hoff_lin, hoff_sq⟩ :=
    hlfFree_hoffB_of_spanningCutSet_lowEntropy_collar F_sc hℓ hC_low hc_low
      huv_pos huv_le1 hε₀ hK_top hβ_top hlow
  set C_lin := 2 * ((24 : ℝ) ^ 4 *
    (Real.exp 1 * max 1 (max C_low (2 / (F_sc.c_R * c_low))))) * (1 + δ_uv ^ (-7 : ℤ))
  have hoff_shell : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
          |siteCorr F_sc.wilsonPlaq (β_lat m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) (β_lat m)
              (cube4 (twoLoopTorusSide M₀ K m))) k x| ≤ B_shell := by
    intro k _hk δ hδ
    refine ⟨C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))), ?_,
      hoff_lin k hδ⟩
    have h1 : 0 ≤ C_lin ^ k := pow_nonneg (by linarith [hClin_ge1]) k
    have h2 : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.cast_nonneg _
    have h3 : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
      linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]
    positivity
  obtain ⟨_ho4, hrot⟩ := midpoint_siteCorrSites_tendsto_implies_o4Haar_and_hrot
    F_sc hℓ β_lat K hK_top hoff_shell hmid
  exact ⟨C_lin, hClin_ge1, c_AF, hc_AF, Λ_YM, hΛ_pos, mdl₂, T₀, δ4, hδ4,
    hoff_sq, hrot, hmdl₂_cont, hmdl₂_eq, hmatch, hUrs⟩

lemma su2_carrier_rep_injective :
    Function.Injective su2IsCompactConnectedSimpleLieGroup.carrier.rep.ρ :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext h)

/-- **`LEWC3d`
    (`su2_clayCompleteCorrelator_of_coldPointRates_lowEntropyCollar_and_algebraicCollar_layer3B`):**
    Concrete `SU(2)` specialization anchored above the proved cold window `241 / 2000` (`RA3`),
    with faithfulness of `su2GaugeCarrier` discharged unconditionally. -/
theorem su2_clayCompleteCorrelator_of_coldPointRates_lowEntropyCollar_and_algebraicCollar_layer3B :
    ∃ S₀ : ℕ, 0 < S₀ ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier SU2Group d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {c : ℝ}, 0 < c →
        ColdPointRatesFromHyp SU2Group su2GaugeCarrier (241 / 2000) S₀ c →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          RiccatiFreeLowEntropyLayer2AHyp su2IsCompactConnectedSimpleLieGroup
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_rep_injective)
            ℓ_conf M₀ K
            (dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          AlgebraicCollarLayer3BAtLatticeLimitHyp su2IsCompactConnectedSimpleLieGroup
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_rep_injective)
            F_faith hℓ M₀ K
            (dyadicLastColdSchedule SU2Group su2IsCompactConnectedSimpleLieGroup M₀)) →
        Nonempty
          (ClayCompleteCorrelatorYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) := by
  obtain ⟨S₀, hS₀, hRA3⟩ := su2_unboundedCold_of_coldPointRates_above_proved_window
  refine ⟨S₀, hS₀, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {c} hc hrates h2A h3B ↦ ?_⟩
  have hUNB : UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
    hRA3 c hc hrates
  exact clayCompleteCorrelator_of_unboundedCold_lowEntropyCollar_and_algebraicCollar_layer3B
    su2IsCompactConnectedSimpleLieGroup su2_carrier_rep_injective F_faith hℓ hUNB h2A h3B


/-!
## Section 4 (`LEWC4`): Two-Sided Constant-Magnetic-Field Pointwise vs KL Collar Foil
-/

/-- **`LEWC4` (`const_magField_violates_pointwise_satisfies_kl_collar_foil`):**
    Two-sided analytical foil reconciling `SCHF4` (`#395`): for every `0 < c_B`, `0 < θ₀`, and
    `0 < β`, the `R`-independent constant small-field shift `y₀ := c_B * θ₀ ^ 2`
    1. Violates `C_osc * (R : ℝ)⁻¹ ^ 4` eventually as `R → ∞` for EVERY `C_osc : ℝ`;
    2. Obeys `y₀ ≤ (2 * c_B / β) * (R : ℝ)⁻¹ ^ 4 * (1 + (β / 2) * θ₀ ^ 2 * R ^ 4)`
       for EVERY `R ≥ 1` (`R ^ 4` and `β` cancel identically against the collar KL!). -/
theorem const_magField_violates_pointwise_satisfies_kl_collar_foil
    {c_B θ₀ β : ℝ} (hc_B : 0 < c_B) (hθ₀ : 0 < θ₀) (hβ : 0 < β) :
    (∀ C_osc : ℝ, ¬ ∀ᶠ R : ℕ in atTop,
      c_B * θ₀ ^ 2 ≤ C_osc * ((R : ℝ)⁻¹) ^ 4) ∧
    (∀ R : ℕ, 1 ≤ R →
      c_B * θ₀ ^ 2 ≤
        (2 * c_B / β) * ((R : ℝ)⁻¹) ^ 4 *
          (1 + (β / 2) * θ₀ ^ 2 * (R : ℝ) ^ 4)) := by
  refine ⟨fun C_osc hev ↦ ?_, fun R hR1 ↦ ?_⟩
  · have hy_pos : 0 < c_B * θ₀ ^ 2 := mul_pos hc_B (sq_pos_of_pos hθ₀)
    have htend : Tendsto (fun R : ℕ ↦ C_osc * ((R : ℝ)⁻¹) ^ 4) atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℕ ↦ ((R : ℝ)⁻¹) ^ 4) atTop (𝓝 (0 ^ 4)) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow 4
      simpa using h0.const_mul C_osc
    have hlt := htend.eventually (gt_mem_nhds hy_pos)
    obtain ⟨R, hle, hgt⟩ := (hev.and hlt).exists
    linarith
  · have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
    have h1 : (2 * c_B / β) * ((R : ℝ)⁻¹) ^ 4 * ((β / 2) * θ₀ ^ 2 * (R : ℝ) ^ 4) =
        c_B * θ₀ ^ 2 := by
      rw [inv_pow]
      field_simp [hβ.ne', hR_pos.ne']
    have hnn : 0 ≤ (2 * c_B / β) * ((R : ℝ)⁻¹) ^ 4 := by positivity
    nlinarith [h1, hnn]

end

end Aperanton.LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D
