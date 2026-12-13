/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D

/-!
# Sub-Gaussian Dipole Collar Duality & Small-Field Discharge of `hlow`
  (`Aperanton.SubGaussianDipoleCollarAndSmallFieldHlow4D`)

Staked strictly prior to authoring in `STAKES.md` §9 (`2026-12-06`, rows `SGDC1`–`SGDC4`).

`(UNB)` IS NOT PROVED. `(A)` IS NOT PROVED.

## What this file proves

1. **`SGDC1` (`exp_avg_le_avg_exp`,
   `probGibbsExpect_exp_avg_sq_le_of_component_subGaussian`,
   `probGibbsExpect_quadSum_kl_bound_of_component_subGaussian`):**
   - Pure `Real.add_one_le_exp` convexity inequality for `Real.exp` over uniform `Fin m`
     averages;
   - On any compact probability space `(Ω, μ)` with positive continuous weight `w`, if an
     observable `0 ≤ Z` is bounded on `G₀` by `c_rem * R⁻¹ ^ 4 + ∑ a : Fin m, (X a) ^ 2`
     (`1 ≤ m`) and each component `X a` has sub-Gaussian quadratic MGF `≤ M_sg` at inverse
     variance proxy `γ₀ * R ^ 4`, then:
     (i) `E_w[G₀.indicator (exp ((γ₀ / m) * R ^ 4 * Z))] ≤ M_sg * exp (γ₀ * c_rem / m)`,
     (ii) For **every** normalized positive bounded density `q` (with zero `c_low` cutoff!),
          `E_w[q * G₀.indicator Z] ≤ (c_rem + m * M_sg / γ₀) * R⁻¹ ^ 4 * (1 + KL(q))`.
2. **`SGDC2` (`probGibbsExpect_exp_sq_le_two_of_linear_subGaussian`):**
   - 1D Hubbard–Stratonovich Gibbs bridge (`hubbard_stratonovich_one_dim` + Fubini swap
     `MeasureTheory.integral_integral_swap`): if continuous `X : Ω → ℝ` satisfies the linear
     Brascamp–Lieb Laplace bound `E_w[G₀.indicator (exp (t * X))] ≤ exp ((σ_sq / 2) * t ^ 2)`
     for all `t : ℝ` (`0 < σ_sq`), then
     `E_w[G₀.indicator (exp ((4 * σ_sq)⁻¹ * X ^ 2))] ≤ 2`.
3. **`SGDC3` (`SubGaussianDipoleCollarLayer2AHyp`,
   `riccatiFreeLowEntropyLayer2A_of_subGaussianDipoleCollar`,
   `clayCompleteCorrelator_of_unboundedCold_subGaussianDipole_and_algebraicCollar_layer3B`,
   `su2_clayCompleteCorrelator_of_coldPointRates_subGaussianDipole_and_algebraicCollar_layer3B`):**
   - Discharges `hlow` inside `RiccatiFreeLowEntropyLayer2AHyp` from a finite-rank small-field
     linear sub-Gaussian dipole decomposition of `annulusCondCentred` on
     `spanningCutSetGoodEvent4D`, and welds to `ClayCompleteCorrelatorYangMills4D` and `SU(2)`.
4. **`SGDC4` (`dipole_d4_matches_R4_while_d3_diverges_foil`):**
   - Two-sided dimensional scaling foil: for `σ_d(R)^2 = c_dip * β⁻¹ * R⁻¹ ^ d`,
     `d = 4` gives `(4 * σ_4(R)^2)⁻¹ = (β / (4 * c_dip)) * R ^ 4` for all `R ≥ 1`,
     while `d = 3` beats `C * R⁻¹ ^ 4` eventually as `R → ∞` for every `C : ℝ`.

## What this file does not prove

- `(UNB)` (`UnboundedCold`) and `ColdPointRatesFromHyp` are NOT proved.
- `(A)` (`hoffB`), `SubGaussianDipoleCollarLayer2AHyp`, and
  `AlgebraicCollarLayer3BAtLatticeLimitHyp` remain explicit hypotheses in the finish-line welds;
  the curved-background lattice reduction of `annulusCondCentred` to `m` linear Brascamp–Lieb
  dipole functionals on `spanningCutSetGoodEvent4D` is not proved here.

## Entered into the library on 2026-12-06, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the import lines are changed and this section is added, nothing else. GRADE: a conditional weld of
the finish line's second hypothesis. `SubGaussianDipoleCollarLayer2AHyp` is a hypothesis, not
tested on a degenerate instance here and proved for no group. `SGDC1`, `SGDC2` and `SGDC4` are
statements on a general probability space and on real numbers.
-/

set_option autoImplicit false

namespace Aperanton.SubGaussianDipoleCollarAndSmallFieldHlow4D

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
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.LatticeLimitTargetCorrelatorRoutes4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.UnboundedCold
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D
open Aperanton.AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D
open Aperanton.LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D

noncomputable section

/-!
## Section 1 (`SGDC1`): Convex-`exp` Multi-Component Dipole MGF & All-Entropy KL Sensitivity
-/

/-- Uniform finite-average convexity of `Real.exp`, proved directly from `1 + x ≤ exp x`. -/
theorem exp_avg_le_avg_exp {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℝ) :
    Real.exp (((m : ℝ)⁻¹) * ∑ a : Fin m, u a) ≤
      ((m : ℝ)⁻¹) * ∑ a : Fin m, Real.exp (u a) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set c : ℝ := ((m : ℝ)⁻¹) * ∑ a : Fin m, u a
  have hpt : ∀ a : Fin m, 1 + (u a - c) ≤ Real.exp (u a) * Real.exp (-c) := fun a ↦ by
    have h1 := Real.add_one_le_exp (u a - c)
    have h2 : Real.exp (u a - c) = Real.exp (u a) * Real.exp (-c) := by
      rw [sub_eq_add_neg, Real.exp_add]
    rw [h2] at h1
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ hpt a
  have hlhs : (∑ a : Fin m, (1 + (u a - c))) = (m : ℝ) := by
    have h1 : (∑ a : Fin m, (1 + (u a - c))) =
        (∑ _a : Fin m, (1 : ℝ)) + (∑ a : Fin m, u a) - (∑ _a : Fin m, c) := by
      simp only [← add_sub_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, nsmul_eq_mul]
    have hmc : (m : ℝ) * c = ∑ a : Fin m, u a := by
      dsimp only [c]; rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
    linarith
  rw [hlhs, ← Finset.sum_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum
    (mul_pos (inv_pos.mpr hm_pos) (Real.exp_pos c)).le
  have hrhs_eq : ((m : ℝ)⁻¹ * Real.exp c) * ((∑ a : Fin m, Real.exp (u a)) * Real.exp (-c)) =
      ((m : ℝ)⁻¹) * ∑ a : Fin m, Real.exp (u a) := by
    have hexp_can : Real.exp c * Real.exp (-c) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc ((m : ℝ)⁻¹ * Real.exp c) * ((∑ a : Fin m, Real.exp (u a)) * Real.exp (-c))
        = ((m : ℝ)⁻¹ * ∑ a : Fin m, Real.exp (u a)) * (Real.exp c * Real.exp (-c)) := by ring
      _ = ((m : ℝ)⁻¹) * ∑ a : Fin m, Real.exp (u a) := by rw [hexp_can, mul_one]
  have hlhs_eq : ((m : ℝ)⁻¹ * Real.exp c) * (m : ℝ) = Real.exp c := by
    calc ((m : ℝ)⁻¹ * Real.exp c) * (m : ℝ)
        = ((m : ℝ)⁻¹ * (m : ℝ)) * Real.exp c := by ring
      _ = Real.exp c := by rw [inv_mul_cancel₀ hm_pos.ne', one_mul]
  rwa [hlhs_eq, hrhs_eq] at hmul

private lemma sgdc_integrable_bdd {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ ω, |f ω| ≤ B) :
    Integrable f μ :=
  Integrable.mono' (integrable_const (max B 0)) hf_meas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact (hf_bdd ω).trans (le_max_left B 0))

private lemma sgdc_integrable_w_mul_bdd {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → ℝ} (hw_cont : Continuous w)
    {f : Ω → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ ω, |f ω| ≤ B) :
    Integrable (fun ω ↦ w ω * f ω) μ := by
  obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw_cont.continuousOn
  have hw_le : ∀ ω, |w ω| ≤ max Mw 0 := fun ω ↦ by
    have h1 := hMw ω (Set.mem_univ ω)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left Mw 0)
  exact sgdc_integrable_bdd (μ := μ) (hw_cont.measurable.mul hf_meas)
    (B := max Mw 0 * max B 0) (fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (hw_le ω) ((hf_bdd ω).trans (le_max_left B 0))
        (abs_nonneg _) (le_max_right Mw 0))

private lemma sgdc_young_gibbs {q v : ℝ} (hq : 0 ≤ q) :
    q * v ≤ q * Real.log q - q + Real.exp v := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp only [zero_mul, sub_zero, zero_add]
    exact (Real.exp_pos v).le
  · have h1 := Real.add_one_le_exp (v - Real.log q)
    have h2 : Real.exp (v - Real.log q) = Real.exp v * q⁻¹ := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hq_pos]
    rw [h2] at h1
    have hm := mul_le_mul_of_nonneg_left h1 hq_pos.le
    have hcan : q * (Real.exp v * q⁻¹) = Real.exp v := by
      calc q * (Real.exp v * q⁻¹) = Real.exp v * (q * q⁻¹) := by ring
        _ = Real.exp v := by rw [mul_inv_cancel₀ hq_pos.ne', mul_one]
    linarith

private lemma sgdc_abs_mul_log_bdd {q Mq : ℝ} (hq_nn : 0 ≤ q) (hq_le : q ≤ Mq) :
    |q * Real.log q| ≤ 1 + max Mq 0 ^ 2 := by
  rcases hq_nn.eq_or_lt with rfl | hq_pos
  · simp only [Real.log_zero, mul_zero, abs_zero]; positivity
  · by_cases hq1 : q ≤ 1
    · have hlog_np : Real.log q ≤ 0 := Real.log_nonpos hq_pos.le hq1
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hq_pos.le hlog_np)]
      have h1 := Real.add_one_le_exp (-Real.log q)
      have h2 : Real.exp (-Real.log q) = q⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hq_pos]
      rw [h2] at h1
      have hm := mul_le_mul_of_nonneg_left h1 hq_pos.le
      have hcan : q * q⁻¹ = 1 := mul_inv_cancel₀ hq_pos.ne'
      have hsq : 0 ≤ max Mq 0 ^ 2 := sq_nonneg _
      linarith
    · push Not at hq1
      have hlog_pos : 0 < Real.log q := Real.log_pos hq1
      rw [abs_of_pos (mul_pos hq_pos hlog_pos)]
      have hlog_le : Real.log q ≤ q := by linarith [Real.log_le_sub_one_of_pos hq_pos]
      have hmul : q * Real.log q ≤ q ^ 2 := by nlinarith
      have hM : q ≤ max Mq 0 := hq_le.trans (le_max_left Mq 0)
      have hsq : q ^ 2 ≤ max Mq 0 ^ 2 := pow_le_pow_left₀ hq_pos.le hM 2
      linarith

/-- **`SGDC1a` (`probGibbsExpect_exp_avg_sq_le_of_component_subGaussian`):**
    Multi-component sub-Gaussian quadratic MGF bound on `(Ω, μ, w)` via `exp_avg_le_avg_exp`. -/
theorem probGibbsExpect_exp_avg_sq_le_of_component_subGaussian
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ ω, 0 < w ω)
    {m R : ℕ} (hm : 1 ≤ m)
    {G₀ : Set Ω} (hG₀ : MeasurableSet G₀)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) {B_Z : ℝ}
    (_hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_bdd : ∀ ω, Z ω ≤ B_Z)
    (X : Fin m → Ω → ℝ) (hX_cont : ∀ a : Fin m, Continuous (X a))
    {c_rem γ₀ M_sg : ℝ} (_hc_rem : 0 ≤ c_rem) (hγ₀ : 0 < γ₀)
    (hdom : ∀ ω ∈ G₀, Z ω ≤ c_rem * ((R : ℝ)⁻¹) ^ 4 + ∑ a : Fin m, (X a ω) ^ 2)
    (hsg : ∀ a : Fin m,
      probGibbsExpect μ w
        (G₀.indicator fun ω ↦ Real.exp (γ₀ * (R : ℝ) ^ 4 * (X a ω) ^ 2)) ≤ M_sg) :
    probGibbsExpect μ w
        (G₀.indicator fun ω ↦ Real.exp ((γ₀ / (m : ℝ)) * (R : ℝ) ^ 4 *
          ∑ a : Fin m, (X a ω) ^ 2)) ≤ M_sg ∧
    (1 ≤ R →
      probGibbsExpect μ w
        (G₀.indicator fun ω ↦ Real.exp ((γ₀ / (m : ℝ)) * (R : ℝ) ^ 4 * Z ω)) ≤
          M_sg * Real.exp (γ₀ * c_rem / (m : ℝ))) := by
  have hZ_pos := probGibbsZ_pos μ hw_cont hw_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hX_bdd : ∀ a : Fin m, ∃ Mx : ℝ, ∀ ω, (X a ω) ^ 2 ≤ Mx := fun a ↦ by
    obtain ⟨Mx, hMx⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((hX_cont a).pow 2).continuousOn
    refine ⟨max Mx 0, fun ω ↦ ?_⟩
    have h1 := hMx ω (Set.mem_univ ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
    exact h1.trans (le_max_left Mx 0)
  choose Mx hMx_le using hX_bdd
  have hsum_bdd : ∀ ω, ∑ a : Fin m, (X a ω) ^ 2 ≤ ∑ a : Fin m, Mx a := fun ω ↦
    Finset.sum_le_sum fun a _ ↦ hMx_le a ω
  have hint_comp : ∀ a : Fin m, Integrable (fun ω ↦ w ω *
      G₀.indicator (fun ω' ↦ Real.exp (γ₀ * (R : ℝ) ^ 4 * (X a ω') ^ 2)) ω) μ :=
    fun a ↦ by
      have hc : Continuous (fun ω ↦ Real.exp (γ₀ * (R : ℝ) ^ 4 * (X a ω) ^ 2)) :=
        Real.continuous_exp.comp (continuous_const.mul ((hX_cont a).pow 2))
      exact sgdc_integrable_w_mul_bdd (μ := μ) hw_cont
        (f := G₀.indicator fun ω' ↦ Real.exp (γ₀ * (R : ℝ) ^ 4 * (X a ω') ^ 2))
        (hc.measurable.indicator hG₀)
        (B := Real.exp (γ₀ * (R : ℝ) ^ 4 * Mx a)) (fun ω ↦ by
          by_cases hω : ω ∈ G₀
          · rw [Set.indicator_of_mem hω, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (hMx_le a ω) (by positivity))
          · rw [Set.indicator_of_notMem hω, abs_zero]; exact (Real.exp_pos _).le)
  have hc_jnt : Continuous (fun ω ↦
      Real.exp ((γ₀ / (m : ℝ)) * (R : ℝ) ^ 4 * ∑ a : Fin m, (X a ω) ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum Finset.univ fun a _ ↦ (hX_cont a).pow 2))
  have hint_jnt := sgdc_integrable_w_mul_bdd (μ := μ) hw_cont
    (f := G₀.indicator fun ω ↦
      Real.exp ((γ₀ / (m : ℝ)) * (R : ℝ) ^ 4 * ∑ a : Fin m, (X a ω) ^ 2))
    (hc_jnt.measurable.indicator hG₀)
    (B := Real.exp ((γ₀ / (m : ℝ)) * (R : ℝ) ^ 4 * ∑ a : Fin m, Mx a)) (fun ω ↦ by
      by_cases hω : ω ∈ G₀
      · rw [Set.indicator_of_mem hω, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hsum_bdd ω) (by positivity))
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact (Real.exp_pos _).le)
  have hjnt_le : probGibbsExpect μ w
      (G₀.indicator fun ω ↦ Real.exp ((γ₀ / (m : ℝ)) * (R : ℝ) ^ 4 *
        ∑ a : Fin m, (X a ω) ^ 2)) ≤ M_sg := by
    unfold probGibbsExpect
    rw [div_le_iff₀ hZ_pos]
    have hmono : (∫ ω, w ω * G₀.indicator (fun ω' ↦
          Real.exp ((γ₀ / (m : ℝ)) * (R : ℝ) ^ 4 *
            ∑ a : Fin m, (X a ω') ^ 2)) ω ∂μ) ≤
        ∫ ω, ((m : ℝ)⁻¹) * ∑ a : Fin m,
          (w ω * G₀.indicator (fun ω' ↦
            Real.exp (γ₀ * (R : ℝ) ^ 4 * (X a ω') ^ 2)) ω) ∂μ := by
      refine integral_mono hint_jnt
        ((integrable_finsetSum Finset.univ fun a _ ↦ hint_comp a).const_mul _)
        (fun ω ↦ ?_)
      by_cases hω : ω ∈ G₀
      · simp only [Set.indicator_of_mem hω]
        have harg : (γ₀ / (m : ℝ)) * (R : ℝ) ^ 4 * (∑ a : Fin m, (X a ω) ^ 2) =
            ((m : ℝ)⁻¹) * ∑ a : Fin m, (γ₀ * (R : ℝ) ^ 4 * (X a ω) ^ 2) := by
          rw [← Finset.mul_sum]; ring
        have hrhs : ((m : ℝ)⁻¹) * ∑ a : Fin m,
              (w ω * Real.exp (γ₀ * (R : ℝ) ^ 4 * (X a ω) ^ 2)) =
            w ω * (((m : ℝ)⁻¹) * ∑ a : Fin m,
              Real.exp (γ₀ * (R : ℝ) ^ 4 * (X a ω) ^ 2)) := by
          rw [← Finset.mul_sum]; ring
        rw [harg, hrhs]
        exact mul_le_mul_of_nonneg_left
          (exp_avg_le_avg_exp hm fun a ↦ γ₀ * (R : ℝ) ^ 4 * (X a ω) ^ 2) (hw_pos ω).le
      · simp only [Set.indicator_of_notMem hω, mul_zero, Finset.sum_const_zero, le_refl]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun a _ ↦ hint_comp a] at hmono
    have hper : ∀ a : Fin m,
        (∫ ω, w ω * G₀.indicator (fun ω' ↦
            Real.exp (γ₀ * (R : ℝ) ^ 4 * (X a ω') ^ 2)) ω ∂μ) ≤
          M_sg * probGibbsZ μ w := fun a ↦ (div_le_iff₀ hZ_pos).mp (hsg a)
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ hper a
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hm_pos).le
    have hcan :
        ((m : ℝ)⁻¹) * ((m : ℝ) * (M_sg * probGibbsZ μ w)) = M_sg * probGibbsZ μ w := by
      rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
    exact hmono.trans (hcan ▸ hmul)
  refine ⟨hjnt_le, fun hR ↦ ?_⟩
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hm_expZ : Measurable
      (G₀.indicator fun ω ↦ Real.exp ((γ₀ / (m : ℝ)) * (R : ℝ) ^ 4 * Z ω)) :=
    (Real.continuous_exp.measurable.comp
      (hZ_meas.const_mul ((γ₀ / (m : ℝ)) * (R : ℝ) ^ 4))).indicator hG₀
  have hint_Z := sgdc_integrable_w_mul_bdd (μ := μ) hw_cont
    (f := G₀.indicator fun ω ↦ Real.exp ((γ₀ / (m : ℝ)) * (R : ℝ) ^ 4 * Z ω))
    hm_expZ
    (B := Real.exp ((γ₀ / (m : ℝ)) * (R : ℝ) ^ 4 * max B_Z 0)) (fun ω ↦ by
      by_cases hω : ω ∈ G₀
      · rw [Set.indicator_of_mem hω, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((hZ_bdd ω).trans (le_max_left B_Z 0)) (by positivity))
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact (Real.exp_pos _).le)
  set E_rem : ℝ := Real.exp (γ₀ * c_rem / (m : ℝ))
  have hmono_Z : probGibbsExpect μ w
      (G₀.indicator fun ω ↦ Real.exp ((γ₀ / (m : ℝ)) * (R : ℝ) ^ 4 * Z ω)) ≤
        probGibbsExpect μ w
          (G₀.indicator fun ω ↦ Real.exp ((γ₀ / (m : ℝ)) * (R : ℝ) ^ 4 *
            ∑ a : Fin m, (X a ω) ^ 2)) * E_rem := by
    unfold probGibbsExpect
    rw [div_le_iff₀ hZ_pos]
    have hrhs_z : ((∫ ω, w ω * G₀.indicator (fun ω' ↦
          Real.exp ((γ₀ / (m : ℝ)) * (R : ℝ) ^ 4 *
            ∑ a : Fin m, (X a ω') ^ 2)) ω ∂μ) / probGibbsZ μ w * E_rem) *
        probGibbsZ μ w =
        (∫ ω, (w ω * G₀.indicator (fun ω' ↦
          Real.exp ((γ₀ / (m : ℝ)) * (R : ℝ) ^ 4 *
            ∑ a : Fin m, (X a ω') ^ 2)) ω) * E_rem ∂μ) := by
      rw [integral_mul_const]
      field_simp [hZ_pos.ne']
    rw [hrhs_z]
    refine integral_mono hint_Z (hint_jnt.mul_const E_rem) (fun ω ↦ ?_)
    by_cases hω : ω ∈ G₀
    · simp only [Set.indicator_of_mem hω]
      have hd := mul_le_mul_of_nonneg_left (hdom ω hω)
        (div_pos hγ₀ hm_pos |> fun h ↦ (mul_pos h (pow_pos hR_pos 4)).le)
      have hcan : (γ₀ / (m : ℝ)) * (R : ℝ) ^ 4 *
            (c_rem * ((R : ℝ)⁻¹) ^ 4 + ∑ a : Fin m, (X a ω) ^ 2) =
          ((γ₀ / (m : ℝ)) * (R : ℝ) ^ 4 * ∑ a : Fin m, (X a ω) ^ 2) +
            (γ₀ * c_rem / (m : ℝ)) := by
        rw [inv_pow]; field_simp [hm_pos.ne', hR_pos.ne']; ring
      rw [hcan] at hd
      have hex := Real.exp_le_exp.mpr hd
      rw [Real.exp_add] at hex
      have hm_w := mul_le_mul_of_nonneg_left hex (hw_pos ω).le
      dsimp only [E_rem]; linarith
    · simp only [Set.indicator_of_notMem hω, mul_zero, zero_mul, le_refl]
  exact hmono_Z.trans (mul_le_mul_of_nonneg_right hjnt_le (Real.exp_pos _).le)

/-- **`SGDC1b` (`probGibbsExpect_quadSum_kl_bound_of_component_subGaussian`):**
    Converse Donsker–Varadhan discharge of `hlow` for **every** normalized positive bounded `q`
    (zero `c_low` restriction needed!) from component sub-Gaussian dipole bounds. -/
theorem probGibbsExpect_quadSum_kl_bound_of_component_subGaussian
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ ω, 0 < w ω)
    {m R : ℕ} (hm : 1 ≤ m) (hR : 1 ≤ R)
    {G₀ : Set Ω} (hG₀ : MeasurableSet G₀)
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) {B_Z : ℝ}
    (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_bdd : ∀ ω, Z ω ≤ B_Z)
    (X : Fin m → Ω → ℝ) (hX_cont : ∀ a : Fin m, Continuous (X a))
    {c_rem γ₀ M_sg : ℝ} (hc_rem : 0 ≤ c_rem) (hγ₀ : 0 < γ₀) (hM_sg : 1 ≤ M_sg)
    (hdom : ∀ ω ∈ G₀, Z ω ≤ c_rem * ((R : ℝ)⁻¹) ^ 4 + ∑ a : Fin m, (X a ω) ^ 2)
    (hsg : ∀ a : Fin m,
      probGibbsExpect μ w
        (G₀.indicator fun ω ↦ Real.exp (γ₀ * (R : ℝ) ^ 4 * (X a ω) ^ 2)) ≤ M_sg)
    {q : Ω → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ ω, 0 ≤ q ω)
    {Mq : ℝ} (hq_bdd : ∀ ω, q ω ≤ Mq) (hq_norm : probGibbsExpect μ w q = 1) :
    probGibbsExpect μ w (fun ω ↦ q ω * G₀.indicator Z ω) ≤
      (c_rem + (m : ℝ) * M_sg / γ₀) * ((R : ℝ)⁻¹) ^ 4 * (1 + probGibbsKL μ w q) := by
  have hZ_pos := probGibbsZ_pos μ hw_cont hw_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hkl_nn := probGibbsKL_nonneg hw_cont hw_pos hq_meas hq_nn hq_bdd hq_norm
  have hjnt := (probGibbsExpect_exp_avg_sq_le_of_component_subGaussian hw_cont hw_pos hm hG₀
    hZ_meas hZ_nn hZ_bdd X hX_cont hc_rem hγ₀ hdom hsg).1
  set α : ℝ := (γ₀ / (m : ℝ)) * (R : ℝ) ^ 4
  have hα_pos : 0 < α := mul_pos (div_pos hγ₀ hm_pos) (pow_pos hR_pos 4)
  set S : Ω → ℝ := fun ω ↦ ∑ a : Fin m, (X a ω) ^ 2
  have hS_cont : Continuous S := continuous_finsetSum Finset.univ fun a _ ↦ (hX_cont a).pow 2
  obtain ⟨Ms, hMs⟩ := isCompact_univ.exists_bound_of_continuousOn hS_cont.continuousOn
  have hS_bdd : ∀ ω, |S ω| ≤ max Ms 0 := fun ω ↦ by
    have h1 := hMs ω (Set.mem_univ ω)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left Ms 0)
  have hq_abs : ∀ ω, |q ω| ≤ max Mq 0 := fun ω ↦ by
    rw [abs_of_nonneg (hq_nn ω)]; exact (hq_bdd ω).trans (le_max_left Mq 0)
  have hint_q := sgdc_integrable_w_mul_bdd (μ := μ) hw_cont hq_meas hq_abs
  have hm_kl : Measurable (fun ω ↦ q ω * Real.log (q ω)) :=
    hq_meas.mul (Real.measurable_log.comp hq_meas)
  have hint_kl := sgdc_integrable_w_mul_bdd (μ := μ) hw_cont
    (f := fun ω ↦ q ω * Real.log (q ω)) hm_kl
    (fun ω ↦ sgdc_abs_mul_log_bdd (hq_nn ω) (hq_bdd ω))
  have hint_one := sgdc_integrable_w_mul_bdd (μ := μ) hw_cont
    (f := fun _ ↦ (1 : ℝ)) measurable_const (B := 1) (fun _ ↦ by norm_num)
  have hint_ind_exp := sgdc_integrable_w_mul_bdd (μ := μ) hw_cont
    (f := G₀.indicator fun ω ↦ Real.exp (α * S ω))
    ((Real.continuous_exp.comp
      ((continuous_const (y := α)).mul hS_cont)).measurable.indicator hG₀)
    (B := Real.exp (α * max Ms 0)) (fun ω ↦ by
      by_cases hω : ω ∈ G₀
      · rw [Set.indicator_of_mem hω, abs_of_pos (Real.exp_pos _)]
        have hs := (le_abs_self (S ω)).trans (hS_bdd ω)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hα_pos.le)
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact (Real.exp_pos _).le)
  have hint_qS := sgdc_integrable_w_mul_bdd (μ := μ) hw_cont
    (f := fun ω ↦ q ω * G₀.indicator S ω)
    (hq_meas.mul (hS_cont.measurable.indicator hG₀))
    (B := max Mq 0 * max Ms 0) (fun ω ↦ by
      rw [abs_mul]
      refine mul_le_mul (hq_abs ω) ?_ (abs_nonneg _) (le_max_right Mq 0)
      by_cases hω : ω ∈ G₀
      · rw [Set.indicator_of_mem hω]; exact hS_bdd ω
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact le_max_right Ms 0)
  have hα_qS : α * probGibbsExpect μ w (fun ω ↦ q ω * G₀.indicator S ω) ≤
      probGibbsKL μ w q + M_sg := by
    unfold probGibbsKL
    unfold probGibbsExpect
    dsimp only
    rw [← mul_div_assoc, ← integral_const_mul]
    have hsub : Integrable
        (fun ω ↦ w ω * (q ω * Real.log (q ω)) - w ω * q ω) μ :=
      hint_kl.sub hint_q
    have hadd1 : Integrable
        (fun ω ↦ (w ω * (q ω * Real.log (q ω)) - w ω * q ω) +
          w ω * G₀.indicator (fun z ↦ Real.exp (α * S z)) ω) μ :=
      hsub.add hint_ind_exp
    have h1 : (∫ ω, α * (w ω * (q ω * G₀.indicator S ω)) ∂μ) ≤
        ((∫ ω, w ω * (q ω * Real.log (q ω)) ∂μ - ∫ ω, w ω * q ω ∂μ) +
          ∫ ω, w ω * G₀.indicator (fun z ↦ Real.exp (α * S z)) ω ∂μ) +
          ∫ ω, w ω * 1 ∂μ := by
      rw [← integral_sub hint_kl hint_q,
        ← integral_add hsub hint_ind_exp,
        ← integral_add hadd1 hint_one]
      refine integral_mono (hint_qS.const_mul α) (hadd1.add hint_one) (fun ω ↦ ?_)
      change α * (w ω * (q ω * G₀.indicator S ω)) ≤
        w ω * (q ω * Real.log (q ω)) - w ω * q ω +
          w ω * G₀.indicator (fun z ↦ Real.exp (α * S z)) ω + w ω * 1
      have hy := sgdc_young_gibbs (hq_nn ω) (v := α * G₀.indicator S ω)
      have hexp_le : Real.exp (α * G₀.indicator S ω) ≤
          G₀.indicator (fun z ↦ Real.exp (α * S z)) ω + 1 := by
        by_cases hω : ω ∈ G₀
        · simp only [Set.indicator_of_mem hω, le_add_iff_nonneg_right, zero_le_one]
        · simp only [Set.indicator_of_notMem hω, mul_zero, Real.exp_zero, zero_add, le_refl]
      have hy2 : q ω * (α * G₀.indicator S ω) ≤
          q ω * Real.log (q ω) - q ω +
            G₀.indicator (fun z ↦ Real.exp (α * S z)) ω + 1 := by
        linarith [hy, hexp_le]
      have hm_w := mul_le_mul_of_nonneg_left hy2 (hw_pos ω).le
      linarith
    have hq_int : ∫ ω, w ω * q ω ∂μ = probGibbsZ μ w :=
      (div_eq_one_iff_eq hZ_pos.ne').mp hq_norm
    have h1_int : ∫ ω, w ω * 1 ∂μ = probGibbsZ μ w := by simp [probGibbsZ]
    have hj_int : (∫ ω, w ω * G₀.indicator (fun z ↦ Real.exp (α * S z)) ω ∂μ) ≤
        M_sg * probGibbsZ μ w := (div_le_iff₀ hZ_pos).mp hjnt
    have h1_bd : (∫ ω, α * (w ω * (q ω * G₀.indicator S ω)) ∂μ) ≤
        ∫ ω, w ω * (q ω * Real.log (q ω)) ∂μ + M_sg * probGibbsZ μ w := by
      linarith [h1, hq_int, h1_int, hj_int]
    have hdiv := div_le_div_of_nonneg_right h1_bd hZ_pos.le
    have hrhs_eq : (∫ ω, w ω * (q ω * Real.log (q ω)) ∂μ + M_sg * probGibbsZ μ w) /
        probGibbsZ μ w =
        (∫ ω, w ω * (q ω * Real.log (q ω)) ∂μ) / probGibbsZ μ w + M_sg := by
      rw [add_div, mul_div_cancel_right₀ _ hZ_pos.ne']
    linarith [hdiv, hrhs_eq]
  have hS_kl : probGibbsExpect μ w (fun ω ↦ q ω * G₀.indicator S ω) ≤
      ((m : ℝ) * M_sg / γ₀) * ((R : ℝ)⁻¹) ^ 4 * (1 + probGibbsKL μ w q) := by
    have h1 : probGibbsKL μ w q + M_sg ≤ M_sg * (1 + probGibbsKL μ w q) := by
      nlinarith [hkl_nn, hM_sg]
    have h2 := mul_le_mul_of_nonneg_left (hα_qS.trans h1) (inv_pos.mpr hα_pos).le
    have hlhs_can : α⁻¹ * (α * probGibbsExpect μ w (fun ω ↦ q ω * G₀.indicator S ω)) =
        probGibbsExpect μ w (fun ω ↦ q ω * G₀.indicator S ω) := by
      rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
    have hrhs_can : α⁻¹ * (M_sg * (1 + probGibbsKL μ w q)) =
        ((m : ℝ) * M_sg / γ₀) * ((R : ℝ)⁻¹) ^ 4 * (1 + probGibbsKL μ w q) := by
      dsimp only [α]
      rw [inv_pow]; field_simp [hm_pos.ne', hγ₀.ne', hR_pos.ne']
    rwa [hlhs_can, hrhs_can] at h2
  have hint_qZ := sgdc_integrable_w_mul_bdd (μ := μ) hw_cont
    (f := fun ω ↦ q ω * G₀.indicator Z ω)
    (hq_meas.mul (hZ_meas.indicator hG₀))
    (B := max Mq 0 * max B_Z 0) (fun ω ↦ by
      rw [abs_mul]
      refine mul_le_mul (hq_abs ω) ?_ (abs_nonneg _) (le_max_right Mq 0)
      by_cases hω : ω ∈ G₀
      · rw [Set.indicator_of_mem hω, abs_of_nonneg (hZ_nn ω)]
        exact (hZ_bdd ω).trans (le_max_left B_Z 0)
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact le_max_right B_Z 0)
  have hZ_dom : probGibbsExpect μ w (fun ω ↦ q ω * G₀.indicator Z ω) ≤
      c_rem * ((R : ℝ)⁻¹) ^ 4 * probGibbsExpect μ w q +
        probGibbsExpect μ w (fun ω ↦ q ω * G₀.indicator S ω) := by
    unfold probGibbsExpect
    dsimp only
    rw [← mul_div_assoc, ← add_div, ← integral_const_mul]
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    rw [← integral_add (hint_q.const_mul (c_rem * ((R : ℝ)⁻¹) ^ 4)) hint_qS]
    refine integral_mono hint_qZ ((hint_q.const_mul (c_rem * ((R : ℝ)⁻¹) ^ 4)).add hint_qS)
      (fun ω ↦ ?_)
    change w ω * (q ω * G₀.indicator Z ω) ≤
      c_rem * ((R : ℝ)⁻¹) ^ 4 * (w ω * q ω) + w ω * (q ω * G₀.indicator S ω)
    by_cases hω : ω ∈ G₀
    · simp only [Set.indicator_of_mem hω]
      have hd := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hdom ω hω) (hq_nn ω)) (hw_pos ω).le
      dsimp only [S] at hd ⊢; linarith
    · simp only [Set.indicator_of_notMem hω, mul_zero]
      have hnn : 0 ≤ c_rem * ((R : ℝ)⁻¹) ^ 4 * (w ω * q ω) :=
        mul_nonneg (by positivity) (mul_nonneg (hw_pos ω).le (hq_nn ω))
      linarith
  rw [hq_norm, mul_one] at hZ_dom
  have hrem_kl : c_rem * ((R : ℝ)⁻¹) ^ 4 ≤
      c_rem * ((R : ℝ)⁻¹) ^ 4 * (1 + probGibbsKL μ w q) :=
    le_mul_of_one_le_right (by positivity) (by linarith [hkl_nn])
  calc probGibbsExpect μ w (fun ω ↦ q ω * G₀.indicator Z ω)
      ≤ c_rem * ((R : ℝ)⁻¹) ^ 4 * (1 + probGibbsKL μ w q) +
          ((m : ℝ) * M_sg / γ₀) * ((R : ℝ)⁻¹) ^ 4 * (1 + probGibbsKL μ w q) :=
        hZ_dom.trans (add_le_add hrem_kl hS_kl)
    _ = (c_rem + (m : ℝ) * M_sg / γ₀) * ((R : ℝ)⁻¹) ^ 4 *
          (1 + probGibbsKL μ w q) := by ring


/-!
## Section 2 (`SGDC2`): 1D Hubbard–Stratonovich Gibbs Bridge from Linear Sub-Gaussian Tail
-/

/-- **`SGDC2` (`probGibbsExpect_exp_sq_le_two_of_linear_subGaussian`):**
    If continuous `X : Ω → ℝ` satisfies the 1D linear Brascamp–Lieb Laplace bound
    `E_w[G₀.indicator (exp (t * X))] ≤ exp ((σ_sq / 2) * t ^ 2)` for all `t` (`0 < σ_sq`),
    then `E_w[G₀.indicator (exp ((4 * σ_sq)⁻¹ * X ^ 2))] ≤ 2`. -/
theorem probGibbsExpect_exp_sq_le_two_of_linear_subGaussian
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ ω, 0 < w ω)
    {G₀ : Set Ω} (hG₀ : MeasurableSet G₀)
    {X : Ω → ℝ} (hX_cont : Continuous X)
    {σ_sq : ℝ} (hσ : 0 < σ_sq)
    (hlin : ∀ t : ℝ,
      probGibbsExpect μ w (G₀.indicator fun ω ↦ Real.exp (t * X ω)) ≤
        Real.exp ((σ_sq / 2) * t ^ 2)) :
    probGibbsExpect μ w
      (G₀.indicator fun ω ↦ Real.exp ((4 * σ_sq)⁻¹ * (X ω) ^ 2)) ≤ 2 := by
  have hZ_pos := probGibbsZ_pos μ hw_cont hw_pos
  set γ : ℝ := (4 * σ_sq)⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr (by linarith)
  set s2γ : ℝ := Real.sqrt (2 * γ)
  obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw_cont.continuousOn
  obtain ⟨Mx, hMx⟩ := isCompact_univ.exists_bound_of_continuousOn (hX_cont.pow 2).continuousOn
  set Cw : ℝ := max Mw 0
  set Cx : ℝ := max Mx 0
  have hw_le : ∀ ω, w ω ≤ Cw := fun ω ↦ by
    have h1 := hMw ω (Set.mem_univ ω)
    rw [Real.norm_eq_abs, abs_of_pos (hw_pos ω)] at h1
    exact h1.trans (le_max_left Mw 0)
  have hx_le : ∀ ω, (X ω) ^ 2 ≤ Cx := fun ω ↦ by
    have h1 := hMx ω (Set.mem_univ ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
    exact h1.trans (le_max_left Mx 0)
  set f : Ω → ℝ → ℝ := fun ω u ↦
    w ω * G₀.indicator (fun ω' ↦ Real.exp (s2γ * X ω' * u - (1 / 2 : ℝ) * u ^ 2)) ω
  have hf_meas : Measurable (Function.uncurry f) := by
    have hc_exp : Continuous (fun p : Ω × ℝ ↦
        Real.exp (s2γ * X p.1 * p.2 - (1 / 2 : ℝ) * p.2 ^ 2)) :=
      Real.continuous_exp.comp
        (((continuous_const.mul (hX_cont.comp continuous_fst)).mul continuous_snd).sub
          (continuous_const.mul (continuous_snd.pow 2)))
    have hm_ind : Measurable (fun p : Ω × ℝ ↦
        (G₀ ×ˢ (Set.univ : Set ℝ)).indicator
          (fun q : Ω × ℝ ↦ Real.exp (s2γ * X q.1 * q.2 - (1 / 2 : ℝ) * q.2 ^ 2)) p) :=
      hc_exp.measurable.indicator (hG₀.prod MeasurableSet.univ)
    have heq_f : Function.uncurry f = fun p : Ω × ℝ ↦
        w p.1 * (G₀ ×ˢ (Set.univ : Set ℝ)).indicator
          (fun q : Ω × ℝ ↦ Real.exp (s2γ * X q.1 * q.2 - (1 / 2 : ℝ) * q.2 ^ 2)) p := by
      funext ⟨ω, u⟩
      dsimp only [Function.uncurry, f]
      by_cases hω : ω ∈ G₀
      · have hp : (ω, u) ∈ G₀ ×ˢ (Set.univ : Set ℝ) := ⟨hω, trivial⟩
        simp only [Set.indicator_of_mem hω, Set.indicator_of_mem hp]
      · have hp : (ω, u) ∉ G₀ ×ˢ (Set.univ : Set ℝ) := fun h ↦ hω h.1
        simp only [Set.indicator_of_notMem hω, Set.indicator_of_notMem hp]
    rw [heq_f]
    exact (hw_cont.comp continuous_fst).measurable.mul hm_ind
  have hf_joint : Integrable (Function.uncurry f) (μ.prod (volume : Measure ℝ)) := by
    have hg1 : Integrable (fun _ω : Ω ↦ Cw * Real.exp (2 * γ * Cx)) μ := integrable_const _
    have hg2 : Integrable (fun u : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
    refine (hg1.mul_prod hg2).mono' hf_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, f]
    by_cases hω : p.1 ∈ G₀
    · rw [Set.indicator_of_mem hω, Real.norm_eq_abs,
        abs_of_pos (mul_pos (hw_pos p.1) (Real.exp_pos _))]
      have hsq_id : s2γ * X p.1 * p.2 - (1 / 2 : ℝ) * p.2 ^ 2 =
          2 * γ * (X p.1) ^ 2 - (1 / 4 : ℝ) * p.2 ^ 2 -
            ((1 / 2 : ℝ) * p.2 - s2γ * X p.1) ^ 2 := by
        have hs2 : s2γ ^ 2 = 2 * γ := Real.sq_sqrt (by positivity)
        calc s2γ * X p.1 * p.2 - (1 / 2 : ℝ) * p.2 ^ 2
            = (s2γ ^ 2) * (X p.1) ^ 2 - (1 / 4 : ℝ) * p.2 ^ 2 -
                ((1 / 2 : ℝ) * p.2 - s2γ * X p.1) ^ 2 := by ring
          _ = 2 * γ * (X p.1) ^ 2 - (1 / 4 : ℝ) * p.2 ^ 2 -
                ((1 / 2 : ℝ) * p.2 - s2γ * X p.1) ^ 2 := by rw [hs2]
      have hexp_le : Real.exp (s2γ * X p.1 * p.2 - (1 / 2 : ℝ) * p.2 ^ 2) ≤
          Real.exp (2 * γ * Cx) * Real.exp (-(1 / 4 : ℝ) * p.2 ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hx_p := mul_le_mul_of_nonneg_left (hx_le p.1) (mul_pos zero_lt_two hγ_pos).le
        have hsq_nn : 0 ≤ ((1 / 2 : ℝ) * p.2 - s2γ * X p.1) ^ 2 := sq_nonneg _
        linarith [hsq_id, hx_p, hsq_nn]
      calc w p.1 * Real.exp (s2γ * X p.1 * p.2 - (1 / 2 : ℝ) * p.2 ^ 2)
          ≤ Cw * (Real.exp (2 * γ * Cx) * Real.exp (-(1 / 4 : ℝ) * p.2 ^ 2)) :=
            mul_le_mul (hw_le p.1) hexp_le (Real.exp_pos _).le (le_max_right Mw 0)
        _ = (Cw * Real.exp (2 * γ * Cx)) * Real.exp (-(1 / 4 : ℝ) * p.2 ^ 2) := by ring
    · rw [Set.indicator_of_notMem hω, mul_zero, norm_zero]
      have hCw_nn : 0 ≤ Cw := le_max_right Mw 0
      positivity
  have hlhs :
      (∫ ω : Ω, w ω * G₀.indicator (fun ω' ↦ Real.exp (γ * (X ω') ^ 2)) ω ∂μ) =
        (1 / Real.sqrt (2 * Real.pi)) * ∫ ω : Ω, (∫ u : ℝ, f ω u) ∂μ := by
    rw [← integral_const_mul]
    congr 1; funext ω
    by_cases hω : ω ∈ G₀
    · have hf_on : (fun u : ℝ ↦ f ω u) =
          fun u : ℝ ↦ w ω * Real.exp ((s2γ * X ω) * u - (1 / 2 : ℝ) * u ^ 2) := by
        funext u; simp only [f, Set.indicator_of_mem hω]
      have hbsq : (1 / 2 : ℝ) * (s2γ * X ω) ^ 2 = γ * (X ω) ^ 2 := by
        dsimp only [s2γ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hf_on, integral_const_mul, ← mul_assoc, mul_comm (1 / Real.sqrt (2 * Real.pi)) (w ω),
        mul_assoc, hubbard_stratonovich_one_dim (s2γ * X ω), hbsq, Set.indicator_of_mem hω]
    · have hf_off : (fun u : ℝ ↦ f ω u) = fun _u : ℝ ↦ (0 : ℝ) := by
        funext u; simp only [f, Set.indicator_of_notMem hω, mul_zero]
      rw [hf_off, integral_zero, mul_zero, Set.indicator_of_notMem hω, mul_zero]
  unfold probGibbsExpect
  rw [div_le_iff₀ hZ_pos, hlhs, MeasureTheory.integral_integral_swap hf_joint]
  have hint_dom : Integrable
      (fun u : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * u ^ 2) * probGibbsZ μ w) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).mul_const (probGibbsZ μ w)
  have hinner_le : ∀ u : ℝ,
      (∫ ω : Ω, f ω u ∂μ) ≤
        Real.exp (-(1 / 4 : ℝ) * u ^ 2) * probGibbsZ μ w := fun u ↦ by
    have hf_u : (fun ω : Ω ↦ f ω u) = fun ω : Ω ↦
        Real.exp (-(1 / 2 : ℝ) * u ^ 2) *
          (w ω * G₀.indicator (fun ω' ↦ Real.exp ((s2γ * u) * X ω')) ω) := by
      funext ω; dsimp only [f]
      by_cases hω : ω ∈ G₀
      · simp only [Set.indicator_of_mem hω]
        have he : Real.exp (s2γ * X ω * u - (1 / 2 : ℝ) * u ^ 2) =
            Real.exp (-(1 / 2 : ℝ) * u ^ 2) * Real.exp ((s2γ * u) * X ω) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [he]; ring
      · simp only [Set.indicator_of_notMem hω, mul_zero]
    rw [hf_u, integral_const_mul]
    have hlin_u := (div_le_iff₀ hZ_pos).mp (hlin (s2γ * u))
    have hm := mul_le_mul_of_nonneg_left hlin_u
      (Real.exp_pos (-(1 / 2 : ℝ) * u ^ 2)).le
    have hexp_eq : Real.exp (-(1 / 2 : ℝ) * u ^ 2) *
        (Real.exp ((σ_sq / 2) * (s2γ * u) ^ 2) * probGibbsZ μ w) =
        Real.exp (-(1 / 4 : ℝ) * u ^ 2) * probGibbsZ μ w := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 1; congr 1
      dsimp only [s2γ, γ]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hσ.ne']; ring
    exact hm.trans_eq hexp_eq
  have hint_f_u : Integrable (fun u : ℝ ↦ ∫ ω : Ω, f ω u ∂μ) volume :=
    hf_joint.swap.integral_prod_left
  have houter := integral_mono hint_f_u hint_dom hinner_le
  have hgauss : (∫ u : ℝ, Real.exp (-(1 / 4 : ℝ) * u ^ 2) * probGibbsZ μ w) =
      Real.sqrt (4 * Real.pi) * probGibbsZ μ w := by
    rw [integral_mul_const, integral_gaussian (1 / 4 : ℝ)]
    congr 1; congr 1; ring
  rw [hgauss] at houter
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)
  have hmul := mul_le_mul_of_nonneg_left houter (one_div_pos.mpr h2pi_pos).le
  have hsqrt_le : (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (4 * Real.pi) ≤ 2 := by
    rw [one_div, inv_mul_le_iff₀ h2pi_pos]
    have hsq : Real.sqrt (4 * Real.pi) ^ 2 ≤ (2 * Real.sqrt (2 * Real.pi)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      linarith [Real.pi_pos]
    nlinarith [Real.sqrt_nonneg (4 * Real.pi), h2pi_pos, hsq]
  calc (1 / Real.sqrt (2 * Real.pi)) * ∫ u : ℝ, ∫ ω : Ω, f ω u ∂μ
      ≤ ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (4 * Real.pi)) * probGibbsZ μ w := by
        linarith [hmul]
    _ ≤ 2 * probGibbsZ μ w := mul_le_mul_of_nonneg_right hsqrt_le hZ_pos.le


/-!
## Section 3 (`SGDC3`): Small-Field Linear-Dipole Discharge of `RiccatiFreeLowEntropyLayer2AHyp`
-/

/-- **`SGDC3a` (`SubGaussianDipoleCollarLayer2AHyp`, `0` `let`/`have` in `Prop`):**
    Replaces `hlow` in `RiccatiFreeLowEntropyLayer2AHyp` with a finite-rank (`1 ≤ m_dip`)
    small-field linear Brascamp–Lieb sub-Gaussian dipole bound on `annulusCondCentred` over
    `spanningCutSetGoodEvent4D`. -/
def SubGaussianDipoleCollarLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (m_dip : ℕ) (c_rem c_dip δ_uv ε₀ c_AF Λ_YM : ℝ) (mdl₂ : ℝ → ℝ)
    (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ),
    1 ≤ m_dip ∧ 0 ≤ c_rem ∧ 0 < c_dip ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
    0 < c_AF ∧ 0 < Λ_YM ∧ 0 < δ4 ∧
    (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∃ X_dip : Fin m_dip → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ,
        (∀ a : Fin m_dip, Continuous (X_dip a)) ∧
        (∀ U ∈ spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R,
          |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ≤
            c_rem * ((R : ℝ)⁻¹) ^ 4 + ∑ a : Fin m_dip, (X_dip a U) ^ 2) ∧
        (∀ (a : Fin m_dip) (t : ℝ),
          ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            ((spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R).indicator
              fun U ↦ Real.exp (t * X_dip a U)) ≤
            Real.exp (((c_dip * ((R : ℝ)⁻¹) ^ 4) / 2) * t ^ 2))) ∧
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

/-- **`SGDC3b` (`riccatiFreeLowEntropyLayer2A_of_subGaussianDipoleCollar`):**
    Discharges `RiccatiFreeLowEntropyLayer2AHyp` (`hlow` with `c_low = 1` and explicit
    `C_low = (c_rem + 8 * m_dip * c_dip) / F_sc.c_R`) from `SubGaussianDipoleCollarLayer2AHyp`. -/
theorem riccatiFreeLowEntropyLayer2A_of_subGaussianDipoleCollar
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (hdip : SubGaussianDipoleCollarLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc) :
    RiccatiFreeLowEntropyLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc := by
  obtain ⟨m_dip, c_rem, c_dip, δ_uv, ε₀, c_AF, Λ_YM, mdl₂, T₀, δ4,
    hm_dip, hc_rem, hc_dip, huv_pos, huv_le1, hε₀, hc_AF, hΛ_pos, hδ4,
    hev_dip, hmid, hmdl₂_cont, hmdl₂_eq, hmatch, hUrs⟩ := hdip
  have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hm_pos : (0 : ℝ) < (m_dip : ℝ) := Nat.cast_pos.mpr hm_dip
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hs1_pos : 0 < F_sc.wilsonPlaq 1 := by
    change 0 < charPlaq G_sc F_sc.rep 1
    rw [CarrierSmallBallRate4D.charPlaq_one_dim]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim)
  have habs : ∀ u : G_sc, |F_sc.wilsonPlaq u| ≤ F_sc.wilsonPlaq 1 := fun u ↦ by
    change |charPlaq G_sc F_sc.rep u| ≤ charPlaq G_sc F_sc.rep 1
    rw [CarrierSmallBallRate4D.charPlaq_one_dim]
    exact abs_charPlaq_le_dim G_sc F_sc.rep u
  set C_low : ℝ := (c_rem + 8 * (m_dip : ℝ) * c_dip) / F_sc.c_R
  have hC_low : 0 < C_low := div_pos (by positivity) hcR
  refine ⟨C_low, 1, δ_uv, ε₀, c_AF, Λ_YM, mdl₂, T₀, δ4,
    hC_low, one_pos, huv_pos, huv_le1, hε₀, hc_AF, hΛ_pos, hδ4,
    ?_, hmid, hmdl₂_cont, hmdl₂_eq, hmatch, hUrs⟩
  filter_upwards [hev_dip] with m hm_dip_R R hR1 hRa q hqm hqp hqb hqn _hqk
  obtain ⟨X_dip, hX_cont, hdom, hlin⟩ := hm_dip_R R hR1 hRa
  obtain ⟨Mq, hMq⟩ := hqb
  let M_m := twoLoopTorusSide M₁ K m
  have : IsProbabilityMeasure (linkHaar4D G_sc (cube4 M_m)) := by
    unfold linkHaar4D; infer_instance
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  have hG_meas : MeasurableSet (spanningCutSetGoodEvent4D F_sc ε₀ M_m R) :=
    (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀).2.1
  have hY_cont := continuous_annulusCondCentred G_sc hs_cont (β_sc m) (M := M_m) (R := R)
    (fun z ↦ continuous_plaqCubeCellField hs_cont z) 0
  have hY_le2 : ∀ U, |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R
      (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ≤ 2 := fun U ↦
    (abs_annulusCondCentred_le_collar_osc_and_two G_sc hs_cont (β_sc m) M_m R 0 0
      (plaqCubeCellField F_sc.wilsonPlaq) (fun z ↦ continuous_plaqCubeCellField hs_cont z)
      (fun x v W ↦ plaqCubeCellField_shift F_sc.wilsonPlaq x v W) U).2.2.2 habs hs1_pos
  set γ₀ : ℝ := (4 * c_dip)⁻¹
  have hγ₀ : 0 < γ₀ := inv_pos.mpr (by linarith)
  have hsg : ∀ a : Fin m_dip,
      probGibbsExpect (linkHaar4D G_sc (cube4 M_m))
        (wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m))
        ((spanningCutSetGoodEvent4D F_sc ε₀ M_m R).indicator
          fun U ↦ Real.exp (γ₀ * (R : ℝ) ^ 4 * (X_dip a U) ^ 2)) ≤ 2 := fun a ↦ by
    set σ_sq : ℝ := c_dip * ((R : ℝ)⁻¹) ^ 4
    have hσ_pos : 0 < σ_sq := by positivity
    have h2 := probGibbsExpect_exp_sq_le_two_of_linear_subGaussian
      (μ := linkHaar4D G_sc (cube4 M_m))
      (continuous_wilsonBoltzmann4D G_sc hs_cont (β_sc m))
      (fun U ↦ wilsonBoltzmann4D_pos F_sc.wilsonPlaq (β_sc m) U)
      hG_meas (hX_cont a) hσ_pos (hlin a)
    have hγ_eq : (4 * σ_sq)⁻¹ = γ₀ * (R : ℝ) ^ 4 := by
      dsimp only [σ_sq, γ₀]
      rw [inv_pow]; field_simp [hc_dip.ne', hR_pos.ne']
    rw [← hγ_eq]
    exact h2
  have hkl_bd := probGibbsExpect_quadSum_kl_bound_of_component_subGaussian
    (μ := linkHaar4D G_sc (cube4 M_m))
    (continuous_wilsonBoltzmann4D G_sc hs_cont (β_sc m))
    (fun U ↦ wilsonBoltzmann4D_pos F_sc.wilsonPlaq (β_sc m) U)
    hm_dip hR1 hG_meas hY_cont.abs.measurable (fun U ↦ abs_nonneg _) hY_le2
    X_dip hX_cont hc_rem hγ₀ (by norm_num : (1 : ℝ) ≤ 2) hdom hsg
    hqm (fun U ↦ (hqp U).le) hMq hqn
  have hcoef_eq : c_rem + (m_dip : ℝ) * 2 / γ₀ = F_sc.c_R * C_low := by
    dsimp only [γ₀, C_low]
    field_simp [hc_dip.ne', hcR.ne']; ring
  rw [← hcoef_eq]
  exact hkl_bd

/-- **`SGDC3c`
    (`clayCompleteCorrelator_of_unboundedCold_subGaussianDipole_and_algebraicCollar_layer3B`):**
    Finish-line weld from `UnboundedCold` + `SubGaussianDipoleCollarLayer2AHyp` +
    `AlgebraicCollarLayer3BAtLatticeLimitHyp`. -/
theorem clayCompleteCorrelator_of_unboundedCold_subGaussianDipole_and_algebraicCollar_layer3B
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (hUNB : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq))
    (hdip : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      SubGaussianDipoleCollarLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        ℓ_conf M₀ K (dyadicLastColdSchedule G L M₀))
    (h3B : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      AlgebraicCollarLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith hℓ M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) :=
  clayCompleteCorrelator_of_unboundedCold_lowEntropyCollar_and_algebraicCollar_layer3B
    L hfaith F_faith hℓ hUNB
    (fun K hK_top hKm ↦ riccatiFreeLowEntropyLayer2A_of_subGaussianDipoleCollar L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) (hdip K hK_top hKm))
    h3B

/-- **`SGDC3d` (`su2_clayCompleteCorrelator_of_coldPointRates_subGaussianDipole_`
    `and_algebraicCollar_layer3B`):**
    `SU(2)` specialization above `241 / 2000` (`RA3`) with `SubGaussianDipoleCollarLayer2AHyp`. -/
theorem su2_clayCompleteCorrelator_of_coldPointRates_subGaussianDipole_and_algebraicCollar_layer3B :
    ∃ S₀ : ℕ, 0 < S₀ ∧
      ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier SU2Group d_F)
        {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] {c : ℝ}, 0 < c →
        ColdPointRatesFromHyp SU2Group su2GaugeCarrier (241 / 2000) S₀ c →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          SubGaussianDipoleCollarLayer2AHyp su2IsCompactConnectedSimpleLieGroup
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
  obtain ⟨S₀, hS₀, h⟩ :=
    su2_clayCompleteCorrelator_of_coldPointRates_lowEntropyCollar_and_algebraicCollar_layer3B
  refine ⟨S₀, hS₀, fun {d_F} F_faith {ℓ_conf} hℓ {M₀} _ {c} hc hrates hdip h3B ↦
    h F_faith hℓ hc hrates
      (fun K hK_top hKm ↦ riccatiFreeLowEntropyLayer2A_of_subGaussianDipoleCollar
        su2IsCompactConnectedSimpleLieGroup
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_rep_injective)
        (hdip K hK_top hKm))
      h3B⟩


/-!
## Section 4 (`SGDC4`): Two-Sided Dimensional Dipole Scaling Foil (`d = 4` vs `d = 3`)
-/

/-- **`SGDC4` (`dipole_d4_matches_R4_while_d3_diverges_foil`):**
    For `d`-dimensional harmonic dipole variance `σ_d(R)^2 = c_dip * β⁻¹ * R⁻¹ ^ d`:
    1. At `d = 4`, `(4 * (c_dip * β⁻¹ * R⁻¹ ^ 4))⁻¹ = (β / (4 * c_dip)) * R ^ 4`
       for all `R ≥ 1`;
    2. At `d = 3`, `c_dip * β⁻¹ * R⁻¹ ^ 3` beats `C * R⁻¹ ^ 4` eventually as `R → ∞`
       for all `C : ℝ` (explaining why 4D spacetime is the exact critical dimension where
       harmonic dipole decay matches `R⁻⁴`). -/
theorem dipole_d4_matches_R4_while_d3_diverges_foil
    {c_dip β : ℝ} (hc_dip : 0 < c_dip) (hβ : 0 < β) :
    (∀ R : ℕ, 1 ≤ R →
      (4 * (c_dip * β⁻¹ * ((R : ℝ)⁻¹) ^ 4))⁻¹ = (β / (4 * c_dip)) * (R : ℝ) ^ 4) ∧
    (∀ C : ℝ, ¬ ∀ᶠ R : ℕ in atTop,
      c_dip * β⁻¹ * ((R : ℝ)⁻¹) ^ 3 ≤ C * ((R : ℝ)⁻¹) ^ 4) := by
  refine ⟨fun R hR1 ↦ ?_, fun C hev ↦ ?_⟩
  · have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
    rw [inv_pow]; field_simp [hc_dip.ne', hβ.ne', hR_pos.ne']
  · have hc_pos : 0 < c_dip * β⁻¹ := mul_pos hc_dip (inv_pos.mpr hβ)
    set N₀ : ℕ := max 1 (Nat.ceil (max C 0 / (c_dip * β⁻¹)) + 1)
    obtain ⟨R, hle, hR_ge⟩ := (hev.and (eventually_ge_atTop N₀)).exists
    have hR1 : 1 ≤ R := (le_max_left 1 _).trans hR_ge
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
    have hmul := mul_le_mul_of_nonneg_left hle (pow_pos hR_pos 4).le
    have hlhs : (R : ℝ) ^ 4 * (c_dip * β⁻¹ * ((R : ℝ)⁻¹) ^ 3) =
        (c_dip * β⁻¹) * (R : ℝ) := by
      rw [inv_pow]; field_simp [hR_pos.ne']
    have hrhs : (R : ℝ) ^ 4 * (C * ((R : ℝ)⁻¹) ^ 4) = C := by
      rw [inv_pow]; field_simp [hR_pos.ne']
    rw [hlhs, hrhs] at hmul
    have hgt_ceil : max C 0 / (c_dip * β⁻¹) < (R : ℝ) := by
      have h1 : max C 0 / (c_dip * β⁻¹) ≤ (Nat.ceil (max C 0 / (c_dip * β⁻¹)) : ℝ) :=
        Nat.le_ceil _
      have h2 : Nat.ceil (max C 0 / (c_dip * β⁻¹)) + 1 ≤ R :=
        (le_max_right 1 _).trans hR_ge
      have h2r :
          (Nat.ceil (max C 0 / (c_dip * β⁻¹)) : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast h2
      linarith
    have hgt_C : max C 0 < (c_dip * β⁻¹) * (R : ℝ) := by
      have hm := (div_lt_iff₀ hc_pos).mp hgt_ceil
      linarith
    linarith [le_max_left C 0, hmul, hgt_C]

end

end Aperanton.SubGaussianDipoleCollarAndSmallFieldHlow4D
