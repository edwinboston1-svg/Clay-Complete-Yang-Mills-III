/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SmallFieldPolymerReblockAndFormBWeld4D

/-!
# Oscillator Rényi-2 Cold-Box Floor (`N · m ≥ 8`), Nonlinear `L¹` Two-Loop Tube Summation,
`m`-Step Iterated `FineCubeSite4D` Exit, and Single-Step `Form B` Synthesis (`IFCF1`–`IFCF4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 49
(staked at `e9ecd63651` before any file of this module existed in `LEAN/`).

## What this file proves

1. **`IFCF1` (`oscillatorRenyi2Mode`, `oscillatorRenyi2Mode_bounds_and_massless_hot`,
   `dyadicConfBase_mul_mass_ge_eight_of_corrFloor`):**
   Formalizes the exact oscillator Rényi-2 defect mode
   `oscillatorRenyi2Mode u := Real.log ((Real.exp u + 1) / (Real.exp u - 1))` (`Reading Log §§15.1–
   15.3, 58.7, 58.9(1)`), proves `2 / (exp u + 1) ≤ oscillatorRenyi2Mode u ≤ 2 / (exp u - 1)` and
   strict antitone monotonicity on `(0, ∞)`, proves that the 6 nearest spatial slice modes of a
   massless field satisfy `2 / 5 < 6 * oscillatorRenyi2Mode Real.pi` (`> 32 * (1 / 80)`), and
   proves that `M_corr := max 1 (Nat.ceil (8 / m_gap))` enforces BOTH the RG-invariant correlation
   floor `8 ≤ (dyadicConfBase M₀ m : ℝ) * (m_gap / 2 ^ m)` across all `m : ℕ` AND
   `6 * oscillatorRenyi2Mode ((M₀ : ℝ) * m_gap) < 1 / 80`.
2. **`IFCF2` (`nonlinear_l1_step_gronwall_le`, `twoLoop_schedule_tube_sum_invSq_and_exp_le`,
   `exists_twoLoop_exitCoupling_for_drift_and_caps`):**
   Proves the `m`-step nonlinear `L¹` error recursion bound `η 0 = 0, η (k + 1) ≤ η k + δ k +
   2 * η k * δ k ⟹ 1 + 2 * η m ≤ ∏ (1 + 2 * δ k) ≤ exp(2 * ∑ δ k)` (`∑ δ k ≤ 1 / 12000 ⟹
   η m ≤ 1 / 5120`), proves `m`-uniform summation of `A_2 / β_k ^ 2 + A_0 * exp(-α_0 * β_k)` along
   any 2-loop half-schedule tube `(1 / 2) * B(m - k) ≤ β_k`, and constructs an explicit algebraic
   threshold `β_min` above which `β_sc₀` simultaneously satisfies the `FQMC2d` `(1 / 4) * c₁`
   two-loop drift cap, Symanzik `1×2` contraction cap, `FineCubeSite4D` patch contraction cap, and
   `≤ 1 / 12000` `L¹` Gronwall sum cap across all `m : ℕ`.
3. **`IFCF3` (`iterated_fineCube_twoLoop_exit_from_bareWilson`):**
   Performs the `m`-step downward RG induction (`k = 0, …, m` for every `m : ℕ`) starting from
   `CTLD3a` (`bareWilson_and_gradedBudget_to_exitTube`) at
   `β_bare := faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) m` and iterating `SFRB3a`
   (`dyadicGradedTower_step_from_fineCube_reblock`), discharging `SFRB4a`'s `hexit_schedule`
   hypothesis from a single-step curved `FineCubeSite4D` RG step law.
4. **`IFCF4` (`faithful_twoLoop_formB_of_singleStep_fineCube_rg`):**
   Welds `IFCF1`–`IFCF3` + `SFRB4a` (`faithful_twoLoopSchedule_formB_of_gradedBudgetExit`) on any
   simply connected compact group `[SimplyConnectedSpace G_sc]` and
   `F_sc : FaithfulGaugeCarrier G_sc d_sc` (`Spin(4k)` Dirac included, contrasted with
   `¬ SimplyConnectedSpace (SONGroup 3)`) to produce `8 ≤ (M₀ : ℝ) * m_gap`, the exact existential
   conclusion of `Layer1UnbContract.formB_faithful`, and `UnboundedCold` for both `swapDefect4D`
   and `cubicDefect` from ONLY (i) the single-step `FineCubeSite4D` RG step law above `β_uv_min`
   and (ii) an exit-window `[β_center - c₁ / 2, β_center + c₁ / 2]` `dressedCutMidBoltzmann4D`
   Poincaré gap `γ₀ > 0` at one `β_sc₀ ≥ β_min`.

## Classical tools (`W = 0`)

Discrete Gronwall product inequalities, Rényi-2 harmonic-oscillator entropy formulas, and two-loop
asymptotic renormalization-group step telescoping carry `W = 0`.

## From which hypotheses

Each statement takes the hypotheses it names.  In `IFCF3` and `IFCF4` the single-step curved
`FineCubeSite4D` RG step law above `β_uv_min` (the `Λ = ∅` small-field Boltzmann factorization
and the `Λ ≠ ∅` cell-Mayer `L¹` bound on `stapledBlockKer`) and the Poincaré lower bound
`γ₀ > 0` of `dressedCutMidBoltzmann4D` on the exit window are hypotheses.

## Origin

A text of the working directory of 2026-11-26, the fourth of a chain of seventeen texts: folder
`STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/stack`, file
`IteratedFineCubeScheduleAndColdBoxFloor4D.lean`.  As found it did not compile (19 errors on the
repaired texts below it).  The repairs of 2026-12-14 are in proof bodies alone: the positivity of
the one-loop slope from the carrier's constant, five identities of quotients, the invariant of
the induction of `IFCF3b` written with the budget of the tower as a number of its own and an
equation (as found a tower was moved along an equation of its type), the bound of the drift at
the last step through the cap, and the count of the sites of a half box for a side with its own
instance (the script `chain4_fix1.cjs`, folder
`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/chain`).  Every statement is as found.
-/

set_option autoImplicit false

namespace Aperanton.IteratedFineCubeScheduleAndColdBoxFloor4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.IteratedSchurClusterAndCutoffComparison4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.CombesThomasLogDetAndNonlinearStepClosure4D
open Aperanton.SingleStepCurvedSaddleAndClusterPushforward4D
open Aperanton.DyadicWrappingMonotonicityAndPolymerReblockStep4D
open Aperanton.SmallFieldPolymerReblockAndFormBWeld4D

noncomputable section

/-! ## Section 1 (`IFCF1`): Oscillator Rényi-2 Mode Bounds & `N · m ≥ 8` Cold-Box Floor -/

section IFCF1

/-- **`IFCF1a` (`oscillatorRenyi2Mode`):**
    Single-oscillator Rényi-2 swap-defect contribution `log coth(u / 2) =
    Real.log ((Real.exp u + 1) / (Real.exp u - 1))` (`Reading Log §§15.1–15.3, 58.9(1)`). -/
def oscillatorRenyi2Mode (u : ℝ) : ℝ :=
  Real.log ((Real.exp u + 1) / (Real.exp u - 1))

/-- **`IFCF1b` (`oscillatorRenyi2Mode_bounds_and_massless_hot`):**
    1. Two-sided rational-exponential sandwich `2 / (exp u + 1) ≤ oscillatorRenyi2Mode u ≤
       2 / (exp u - 1)` for all `0 < u`;
    2. Strict antitone monotonicity `0 < u₁ → u₁ < u₂ → oscillatorRenyi2Mode u₂ <
       oscillatorRenyi2Mode u₁`;
    3. Massless 6-nearest-slice-mode lower bound (`free_defect.txt` line 3):
       `2 / 5 < 6 * oscillatorRenyi2Mode Real.pi` (`> 32 * (1 / 80)`). -/
theorem oscillatorRenyi2Mode_bounds_and_massless_hot :
    (∀ {u : ℝ}, 0 < u →
      2 / (Real.exp u + 1) ≤ oscillatorRenyi2Mode u ∧
      oscillatorRenyi2Mode u ≤ 2 / (Real.exp u - 1)) ∧
    (∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₁ < u₂ →
      oscillatorRenyi2Mode u₂ < oscillatorRenyi2Mode u₁) ∧
    (2 / 5 : ℝ) < 6 * oscillatorRenyi2Mode Real.pi := by
  have hbounds : ∀ {u : ℝ}, 0 < u →
      2 / (Real.exp u + 1) ≤ oscillatorRenyi2Mode u ∧
      oscillatorRenyi2Mode u ≤ 2 / (Real.exp u - 1) := fun {u} hu ↦ by
    have he1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
    have he_sub : 0 < Real.exp u - 1 := by linarith
    have he_add : 0 < Real.exp u + 1 := by linarith
    have hdiv_pos : 0 < (Real.exp u + 1) / (Real.exp u - 1) := div_pos he_add he_sub
    unfold oscillatorRenyi2Mode
    refine ⟨?_, ?_⟩
    · set x := 2 / (Real.exp u + 1)
      have h1mx : 1 - x = (Real.exp u - 1) / (Real.exp u + 1) := by
        dsimp [x]; rw [one_sub_div he_add.ne']; ring
      have hle_neg : (Real.exp u - 1) / (Real.exp u + 1) ≤ Real.exp (-x) := by
        rw [← h1mx]; linarith [Real.add_one_le_exp (-x)]
      have hmul1 : Real.exp x * ((Real.exp u - 1) / (Real.exp u + 1)) ≤ 1 := by
        calc Real.exp x * ((Real.exp u - 1) / (Real.exp u + 1))
            ≤ Real.exp x * Real.exp (-x) :=
              mul_le_mul_of_nonneg_left hle_neg (Real.exp_pos x).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hprod : Real.exp x * (Real.exp u - 1) ≤ Real.exp u + 1 := by
        have hm := mul_le_mul_of_nonneg_right hmul1 he_add.le
        rwa [one_mul, mul_assoc, div_mul_cancel₀ _ he_add.ne'] at hm
      exact (Real.le_log_iff_exp_le hdiv_pos).mpr ((le_div_iff₀ he_sub).mpr hprod)
    · set y := 2 / (Real.exp u - 1)
      have h1py : (Real.exp u + 1) / (Real.exp u - 1) = 1 + y := by
        dsimp [y]; rw [one_add_div he_sub.ne']; ring
      have hle_exp : (Real.exp u + 1) / (Real.exp u - 1) ≤ Real.exp y := by
        rw [h1py]; linarith [Real.add_one_le_exp y]
      exact (Real.log_le_iff_le_exp hdiv_pos).mpr hle_exp
  have hanti : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₁ < u₂ →
      oscillatorRenyi2Mode u₂ < oscillatorRenyi2Mode u₁ := fun {u₁ u₂} hu₁ hu12 ↦ by
    set e₁ := Real.exp u₁
    set e₂ := Real.exp u₂
    have he₁_gt1 : 1 < e₁ := Real.one_lt_exp_iff.mpr hu₁
    have he12 : e₁ < e₂ := Real.exp_lt_exp.mpr hu12
    have hsub1 : 0 < e₁ - 1 := by linarith
    have hsub2 : 0 < e₂ - 1 := by linarith
    have hadd2 : 0 < e₂ + 1 := by linarith
    have hfrac : (e₂ + 1) / (e₂ - 1) < (e₁ + 1) / (e₁ - 1) := by
      rw [div_lt_div_iff₀ hsub2 hsub1]
      linarith [show (e₁ + 1) * (e₂ - 1) - (e₂ + 1) * (e₁ - 1) = 2 * (e₂ - e₁) by ring]
    exact Real.log_lt_log (div_pos hadd2 hsub2) hfrac
  refine ⟨hbounds, hanti, ?_⟩
  have hpi_lo := (hbounds Real.pi_pos).1
  have hpi_lt : Real.pi < 16 / 5 := by linarith [Real.pi_lt_d4]
  have hexp1_le : Real.exp 1 ≤ 68 / 25 := by linarith [Real.exp_one_lt_d9]
  have hexp_fifth : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
    have h1 : (4 / 5 : ℝ) ≤ Real.exp (-1 / 5 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 5 : ℝ)]
    have hm : Real.exp (1 / 5 : ℝ) * (4 / 5 : ℝ) ≤ 1 := by
      calc Real.exp (1 / 5 : ℝ) * (4 / 5 : ℝ)
          ≤ Real.exp (1 / 5 : ℝ) * Real.exp (-1 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; norm_num
    linarith
  have hexp_pi_lt : Real.exp Real.pi < 26 := by
    have hsplit : Real.exp (16 / 5 : ℝ) = (Real.exp 1) ^ 3 * Real.exp (1 / 5 : ℝ) := by
      have hp3 : (Real.exp 1) ^ 3 = Real.exp ((3 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 3).symm
      rw [hp3, ← Real.exp_add]; congr 1; norm_num
    have hp3_le : (Real.exp 1) ^ 3 ≤ (68 / 25 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le hexp1_le 3
    have h16_5_le : Real.exp (16 / 5 : ℝ) ≤ (68 / 25 : ℝ) ^ 3 * (5 / 4 : ℝ) := by
      rw [hsplit]
      exact mul_le_mul hp3_le hexp_fifth (Real.exp_pos _).le (by positivity)
    calc Real.exp Real.pi < Real.exp (16 / 5 : ℝ) := Real.exp_lt_exp.mpr hpi_lt
      _ ≤ (68 / 25 : ℝ) ^ 3 * (5 / 4 : ℝ) := h16_5_le
      _ < 26 := by norm_num
  have hden_pos : 0 < Real.exp Real.pi + 1 := by positivity
  have hfrac_gt : (4 / 9 : ℝ) < 6 * (2 / (Real.exp Real.pi + 1)) := by
    have heq : 6 * (2 / (Real.exp Real.pi + 1)) = 12 / (Real.exp Real.pi + 1) := by ring
    rw [heq, lt_div_iff₀ hden_pos]
    linarith
  linarith

/-- **`IFCF1c` (`dyadicConfBase_mul_mass_ge_eight_of_corrFloor`):**
    For any physical mass gap `0 < m_gap`, `M_corr := max 1 (Nat.ceil (8 / m_gap))` satisfies
    `0 < M_corr`, and for every exit box side `M_corr ≤ M₀`:
    1. `8 ≤ (M₀ : ℝ) * m_gap`;
    2. For every RG rung `m : ℕ`, `(dyadicConfBase M₀ m : ℝ) * (m_gap / (2 : ℝ) ^ m) =
       (M₀ : ℝ) * m_gap` (hence `≥ 8` across the entire dyadic tower);
    3. `6 * oscillatorRenyi2Mode ((M₀ : ℝ) * m_gap) < 1 / 80` (`free_defect.txt` cold-box bar). -/
theorem dyadicConfBase_mul_mass_ge_eight_of_corrFloor
    {m_gap : ℝ} (hm_pos : 0 < m_gap) :
    let M_corr : ℕ := max 1 (Nat.ceil (8 / m_gap))
    0 < M_corr ∧
    ∀ {M₀ : ℕ}, M_corr ≤ M₀ →
      8 ≤ (M₀ : ℝ) * m_gap ∧
      (∀ m : ℕ, (dyadicConfBase M₀ m : ℝ) * (m_gap / (2 : ℝ) ^ m) = (M₀ : ℝ) * m_gap) ∧
      6 * oscillatorRenyi2Mode ((M₀ : ℝ) * m_gap) < 1 / 80 := by
  intro M_corr
  have hMc_pos : 0 < M_corr := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨hMc_pos, fun {M₀} hM₀ ↦ ?_⟩
  have hceil_le : (Nat.ceil (8 / m_gap) : ℝ) ≤ (M₀ : ℝ) := by
    exact_mod_cast (le_max_right 1 (Nat.ceil (8 / m_gap))).trans hM₀
  have h8_div : 8 / m_gap ≤ (M₀ : ℝ) := (Nat.le_ceil (8 / m_gap)).trans hceil_le
  have h8_le : 8 ≤ (M₀ : ℝ) * m_gap := (div_le_iff₀ hm_pos).mp h8_div
  have hrung : ∀ m : ℕ,
      (dyadicConfBase M₀ m : ℝ) * (m_gap / (2 : ℝ) ^ m) = (M₀ : ℝ) * m_gap := fun m ↦ by
    have h2m_ne : ((2 : ℝ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
    change ((2 ^ m * M₀ : ℕ) : ℝ) * (m_gap / (2 : ℝ) ^ m) = (M₀ : ℝ) * m_gap
    push_cast
    calc (2 : ℝ) ^ m * (M₀ : ℝ) * (m_gap / (2 : ℝ) ^ m)
        = (M₀ : ℝ) * (((2 : ℝ) ^ m) * (m_gap / (2 : ℝ) ^ m)) := by ring
      _ = (M₀ : ℝ) * m_gap := by rw [mul_div_cancel₀ _ h2m_ne]
  have hmode_lt : 6 * oscillatorRenyi2Mode ((M₀ : ℝ) * m_gap) < 1 / 80 := by
    obtain ⟨hb, hanti, _⟩ := oscillatorRenyi2Mode_bounds_and_massless_hot
    have hle8 : oscillatorRenyi2Mode ((M₀ : ℝ) * m_gap) ≤ oscillatorRenyi2Mode 8 := by
      rcases eq_or_lt_of_le h8_le with heq | hlt
      · rw [heq]
      · exact (hanti (by norm_num) hlt).le
    have hub8 : oscillatorRenyi2Mode 8 ≤ 2 / (Real.exp 8 - 1) := (hb (by norm_num)).2
    have hexp8_gt : (1262 : ℝ) < Real.exp 8 := by
      have h14 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
      have hp32 := pow_le_pow_left₀ (by norm_num) h14 32
      have he32 : (Real.exp (1 / 4 : ℝ)) ^ 32 = Real.exp 8 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [he32] at hp32
      have hnum : (1262 : ℝ) < (5 / 4 : ℝ) ^ 32 := by norm_num
      exact lt_of_lt_of_le hnum hp32
    have hdiv_lt : 6 * (2 / (Real.exp 8 - 1)) < 1 / 80 := by
      have heq : 6 * (2 / (Real.exp 8 - 1)) = 12 / (Real.exp 8 - 1) := by ring
      rw [heq, div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  exact ⟨h8_le, hrung, hmode_lt⟩

end IFCF1

/-! ## Section 2 (`IFCF2`): Nonlinear `L¹` Gronwall & 2-Loop Half-Schedule Tube Sums -/

section IFCF2

private lemma exp_sub_one_le_two_mul_ifcf {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos : 0 < 1 - u := by linarith
  have hmul : Real.exp u * (1 - u) ≤ 1 := by
    calc Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hdiv : Real.exp u ≤ 1 / (1 - u) := (le_div_iff₀ hpos).mpr hmul
  have hfrac : 1 / (1 - u) - 1 ≤ 2 * u := by
    have heq : 1 / (1 - u) - 1 = u / (1 - u) := by
      rw [eq_div_iff hpos.ne', sub_mul, one_div_mul_cancel hpos.ne', one_mul]; ring
    rw [heq, div_le_iff₀ hpos]
    nlinarith [hu0, hu]
  linarith

/-- **`IFCF2a` (`nonlinear_l1_step_gronwall_le`):**
    Exact `m`-step discrete Gronwall bound for the nonlinear `L¹` remainder recurrence
    `η (k + 1) ≤ η k + δ k + 2 * η k * δ k` (`η 0 = 0`, `0 ≤ δ k`):
    `1 + 2 * η m ≤ ∏_{k < m} (1 + 2 * δ k) ≤ exp(2 * ∑_{k < m} δ k)`, and whenever
    `∑_{k < m} δ k ≤ 1 / 12000`, `η m ≤ 1 / 5120`. -/
theorem nonlinear_l1_step_gronwall_le
    (η δ : ℕ → ℝ) (m : ℕ)
    (hη0 : η 0 = 0)
    (hδ_nn : ∀ k < m, 0 ≤ δ k)
    (hstep : ∀ k < m, η (k + 1) ≤ η k + δ k + 2 * η k * δ k) :
    1 + 2 * η m ≤ ∏ k ∈ Finset.range m, (1 + 2 * δ k) ∧
    (∏ k ∈ Finset.range m, (1 + 2 * δ k)) ≤
      Real.exp (2 * ∑ k ∈ Finset.range m, δ k) ∧
    ((∑ k ∈ Finset.range m, δ k) ≤ 1 / 12000 → η m ≤ 1 / 5120) := by
  have hind : ∀ k ≤ m, 1 + 2 * η k ≤ ∏ s ∈ Finset.range k, (1 + 2 * δ s) := by
    intro k
    induction k with
    | zero => intro _; simp [hη0]
    | succ k ih =>
      intro hk1
      have hkm : k < m := Nat.lt_of_succ_le hk1
      have hprev := ih hkm.le
      have hst := hstep k hkm
      have hfac : 1 + 2 * (η k + δ k + 2 * η k * δ k) = (1 + 2 * η k) * (1 + 2 * δ k) := by ring
      rw [Finset.prod_range_succ]
      calc 1 + 2 * η (k + 1)
          ≤ 1 + 2 * (η k + δ k + 2 * η k * δ k) := by linarith
        _ = (1 + 2 * η k) * (1 + 2 * δ k) := hfac
        _ ≤ (∏ s ∈ Finset.range k, (1 + 2 * δ s)) * (1 + 2 * δ k) :=
            mul_le_mul_of_nonneg_right hprev (by linarith [hδ_nn k hkm])
  have hprod_exp : (∏ k ∈ Finset.range m, (1 + 2 * δ k)) ≤
      Real.exp (2 * ∑ k ∈ Finset.range m, δ k) := by
    calc (∏ k ∈ Finset.range m, (1 + 2 * δ k))
        ≤ ∏ k ∈ Finset.range m, Real.exp (2 * δ k) :=
          Finset.prod_le_prod₀
            (fun k hk ↦ by linarith [hδ_nn k (Finset.mem_range.mp hk)])
            (fun k _ ↦ by linarith [Real.add_one_le_exp (2 * δ k)])
      _ = Real.exp (∑ k ∈ Finset.range m, 2 * δ k) := (Real.exp_sum _ _).symm
      _ = Real.exp (2 * ∑ k ∈ Finset.range m, δ k) := by rw [← Finset.mul_sum]
  refine ⟨hind m le_rfl, hprod_exp, fun hsum_le ↦ ?_⟩
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m, δ k :=
    Finset.sum_nonneg fun k hk ↦ hδ_nn k (Finset.mem_range.mp hk)
  have h1 : 1 + 2 * η m ≤ Real.exp (2 * ∑ k ∈ Finset.range m, δ k) :=
    (hind m le_rfl).trans hprod_exp
  have h2 := exp_sub_one_le_two_mul_ifcf (u := 2 * ∑ k ∈ Finset.range m, δ k)
    (by positivity) (by linarith)
  linarith

private lemma sum_inv_sq_arith_prog_le_ifcf {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (m : ℕ) :
    (∑ j ∈ Finset.range m, 1 / (b + (j : ℝ) * d) ^ 2) ≤ 1 / b ^ 2 + 1 / (d * b) := by
  rcases m with _ | m
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have htele : ∀ k : ℕ,
        1 / (b + ((k + 1 : ℕ) : ℝ) * d) ^ 2 ≤
          (1 / d) * (1 / (b + (k : ℝ) * d) - 1 / (b + ((k + 1 : ℕ) : ℝ) * d)) := fun k ↦ by
      set x := b + (k : ℝ) * d
      have hx : 0 < x := by dsimp [x]; positivity
      have hxd : 0 < x + d := by linarith
      have heq_k1 : b + ((k + 1 : ℕ) : ℝ) * d = x + d := by dsimp [x]; push_cast; ring
      rw [heq_k1]
      have hdiff : (1 / d) * (1 / x - 1 / (x + d)) = 1 / (x * (x + d)) := by
        have hsub : 1 / x - 1 / (x + d) = d / (x * (x + d)) := by
          rw [div_sub_div 1 1 hx.ne' hxd.ne']; ring
        rw [hsub, one_div_mul_eq_div, div_div, mul_comm (x * (x + d)) d, ← div_div,
          div_self hd.ne']
      rw [hdiff]
      exact one_div_le_one_div_of_le (mul_pos hx hxd) (by nlinarith)
    have hsum_tele : ∀ n : ℕ,
        (∑ k ∈ Finset.range n,
            (1 / d) * (1 / (b + (k : ℝ) * d) - 1 / (b + ((k + 1 : ℕ) : ℝ) * d))) =
          (1 / d) * (1 / b - 1 / (b + (n : ℝ) * d)) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn]; ring
    have hbm_nn : 0 ≤ (1 / d) * (1 / (b + (m : ℝ) * d)) := by positivity
    have h1 : (∑ k ∈ Finset.range m, 1 / (b + ((k + 1 : ℕ) : ℝ) * d) ^ 2) ≤ 1 / (d * b) := by
      calc (∑ k ∈ Finset.range m, 1 / (b + ((k + 1 : ℕ) : ℝ) * d) ^ 2)
          ≤ ∑ k ∈ Finset.range m,
              (1 / d) * (1 / (b + (k : ℝ) * d) - 1 / (b + ((k + 1 : ℕ) : ℝ) * d)) :=
            Finset.sum_le_sum fun k _ ↦ htele k
        _ = (1 / d) * (1 / b - 1 / (b + (m : ℝ) * d)) := hsum_tele m
        _ ≤ (1 / d) * (1 / b) := by linarith
        _ = 1 / (d * b) := one_div_mul_one_div d b
    linarith

private lemma sum_exp_arith_prog_le_ifcf {b d α : ℝ} (hd : 0 < d) (hα : 0 < α) (m : ℕ) :
    (∑ j ∈ Finset.range m, Real.exp (-α * (b + (j : ℝ) * d))) ≤
      Real.exp (-α * b) / (1 - Real.exp (-(α * d))) := by
  set q := Real.exp (-(α * d))
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hα hd))
  have h1mq_pos : 0 < 1 - q := by linarith
  have hrew : ∀ j : ℕ, Real.exp (-α * (b + (j : ℝ) * d)) = Real.exp (-α * b) * q ^ j := fun j ↦ by
    have hpow : q ^ j = Real.exp ((j : ℝ) * (-(α * d))) := (Real.exp_nat_mul _ j).symm
    rw [hpow, ← Real.exp_add]; congr 1; ring
  simp_rw [hrew]
  rw [← Finset.mul_sum]
  have hgeom : (∑ j ∈ Finset.range m, q ^ j) * (1 - q) ≤ 1 := by
    have hid : (∑ j ∈ Finset.range m, q ^ j) * (1 - q) = 1 - q ^ m := by
      have h := geom_sum_mul q m
      linarith [show (q - 1) = -(1 - q) by ring]
    rw [hid]
    linarith [pow_nonneg hq_nn m]
  have hsum_le : (∑ j ∈ Finset.range m, q ^ j) ≤ 1 / (1 - q) :=
    (le_div_iff₀ h1mq_pos).mpr hgeom
  calc Real.exp (-α * b) * (∑ j ∈ Finset.range m, q ^ j)
      ≤ Real.exp (-α * b) * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
    _ = Real.exp (-α * b) / (1 - q) := mul_one_div _ _

/-- **`IFCF2b` (`twoLoop_schedule_tube_sum_invSq_and_exp_le`):**
    Along any `m`-step coupling trajectory `βseq : ℕ → ℝ` staying inside the `FQMC2d` lower
    half-schedule tube `(1 / 2) * faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) (m - k) ≤ βseq k`
    (`k < m`, `2 * faithfulOneLoopSlope F ≤ β_sc₀`), the cumulative `L¹` step budget is bounded
    **uniformly in `m : ℕ`** by
    `A_2 * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F * β_sc₀)) +
     A_0 * exp(-(α_0 / 2) * β_sc₀) / (1 - exp(-(α_0 * faithfulOneLoopShift2 F / 2)))`. -/
theorem twoLoop_schedule_tube_sum_invSq_and_exp_le
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d)
    {β_sc₀ α_0 A_2 A_0 : ℝ}
    (hβ0 : 2 * faithfulOneLoopSlope F ≤ β_sc₀)
    (hα : 0 < α_0) (hA2 : 0 ≤ A_2) (hA0 : 0 ≤ A_0)
    (m : ℕ) (βseq : ℕ → ℝ)
    (htube : ∀ k < m,
      (1 / 2 : ℝ) * faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) (m - k) ≤ βseq k) :
    (∑ k ∈ Finset.range m, (A_2 / (βseq k) ^ 2 + A_0 * Real.exp (-α_0 * βseq k))) ≤
      A_2 * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F * β_sc₀)) +
        A_0 * Real.exp (-(α_0 / 2) * β_sc₀) /
          (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F / 2))) := by
  have hc₁ : 0 < faithfulOneLoopSlope F := by
    unfold faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hshift_pos : 0 < faithfulOneLoopShift2 F := mul_pos hc₁ hlog2
  have hβ0_pos : 0 < β_sc₀ := by linarith
  set b_lo := (1 / 2 : ℝ) * β_sc₀
  set d_lo := (1 / 2 : ℝ) * faithfulOneLoopShift2 F
  have hb_lo : 0 < b_lo := by dsimp [b_lo]; positivity
  have hd_lo : 0 < d_lo := by dsimp [d_lo]; positivity
  have hB_ge : ∀ n : ℕ,
      β_sc₀ + (n : ℝ) * faithfulOneLoopShift2 F ≤
        faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) n := fun n ↦ by
    unfold faithfulTwoLoopBetaSchedule faithfulOneLoopShift2
    dsimp only
    have hu2 : 2 ≤ β_sc₀ / faithfulOneLoopSlope F + (n : ℝ) * Real.log 2 := by
      have h0 : 2 ≤ β_sc₀ / faithfulOneLoopSlope F := (le_div_iff₀ hc₁).mpr hβ0
      have hn : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) hlog2.le
      linarith
    have hln : 0 < Real.log (β_sc₀ / faithfulOneLoopSlope F + (n : ℝ) * Real.log 2) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two hu2)
    have h2 : 0 ≤ faithfulOneLoopSlope F * (51 / 121 : ℝ) *
        Real.log (β_sc₀ / faithfulOneLoopSlope F + (n : ℝ) * Real.log 2) :=
      mul_nonneg (mul_nonneg hc₁.le (by norm_num)) hln.le
    linarith
  have hfloor : ∀ k < m, b_lo + ((m - 1 - k : ℕ) : ℝ) * d_lo < βseq k := fun k hk ↦ by
    have hmk : m - k = (m - 1 - k) + 1 := by omega
    have h1 := htube k hk
    have h2 := hB_ge (m - k)
    rw [hmk] at h1 h2
    push_cast at h2
    dsimp [b_lo, d_lo]
    linarith
  let g_rhs : ℕ → ℝ := fun j ↦
    A_2 * (1 / (b_lo + (j : ℝ) * d_lo) ^ 2) +
      A_0 * Real.exp (-α_0 * (b_lo + (j : ℝ) * d_lo))
  have hterm : ∀ k ∈ Finset.range m,
      A_2 / (βseq k) ^ 2 + A_0 * Real.exp (-α_0 * βseq k) ≤ g_rhs (m - 1 - k) := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    have hgt := hfloor k hkm
    have hpos_j : 0 < b_lo + ((m - 1 - k : ℕ) : ℝ) * d_lo := by positivity
    have hinv : 1 / (βseq k) ^ 2 ≤ 1 / (b_lo + ((m - 1 - k : ℕ) : ℝ) * d_lo) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hpos_j) (pow_le_pow_left₀ hpos_j.le hgt.le 2)
    have hexp : Real.exp (-α_0 * βseq k) ≤
        Real.exp (-α_0 * (b_lo + ((m - 1 - k : ℕ) : ℝ) * d_lo)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    dsimp [g_rhs]
    have hm1 := mul_le_mul_of_nonneg_left hinv hA2
    have hm2 := mul_le_mul_of_nonneg_left hexp hA0
    linarith [show A_2 / (βseq k) ^ 2 = A_2 * (1 / (βseq k) ^ 2) by ring]
  have hbij : (∑ k ∈ Finset.range m, g_rhs (m - 1 - k)) = ∑ j ∈ Finset.range m, g_rhs j :=
    Finset.sum_bij (fun k _ ↦ m - 1 - k)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
      (fun j hj ↦ ⟨m - 1 - j,
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ ↦ rfl)
  calc (∑ k ∈ Finset.range m, (A_2 / (βseq k) ^ 2 + A_0 * Real.exp (-α_0 * βseq k)))
      ≤ ∑ k ∈ Finset.range m, g_rhs (m - 1 - k) := Finset.sum_le_sum hterm
    _ = ∑ j ∈ Finset.range m, g_rhs j := hbij
    _ = A_2 * (∑ j ∈ Finset.range m, 1 / (b_lo + (j : ℝ) * d_lo) ^ 2) +
          A_0 * (∑ j ∈ Finset.range m, Real.exp (-α_0 * (b_lo + (j : ℝ) * d_lo))) := by
        dsimp [g_rhs]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ A_2 * (1 / b_lo ^ 2 + 1 / (d_lo * b_lo)) +
          A_0 * (Real.exp (-α_0 * b_lo) / (1 - Real.exp (-(α_0 * d_lo)))) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (sum_inv_sq_arith_prog_le_ifcf hb_lo hd_lo m) hA2)
          (mul_le_mul_of_nonneg_left (sum_exp_arith_prog_le_ifcf hd_lo hα m) hA0)
    _ = A_2 * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F * β_sc₀)) +
          A_0 * Real.exp (-(α_0 / 2) * β_sc₀) /
            (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F / 2))) := by
        dsimp [b_lo, d_lo]
        have h1 : 1 / ((1 / 2 : ℝ) * β_sc₀) ^ 2 = 4 / β_sc₀ ^ 2 := by ring
        have h2 : 1 / (((1 / 2 : ℝ) * faithfulOneLoopShift2 F) * ((1 / 2 : ℝ) * β_sc₀)) =
            4 / (faithfulOneLoopShift2 F * β_sc₀) := by ring
        have h3 : -α_0 * ((1 / 2 : ℝ) * β_sc₀) = -(α_0 / 2) * β_sc₀ := by ring
        have h4 : -(α_0 * ((1 / 2 : ℝ) * faithfulOneLoopShift2 F)) =
            -(α_0 * faithfulOneLoopShift2 F / 2) := by ring
        rw [h1, h2, h3, h4]
        ring

/-- **`IFCF2c` (`exists_twoLoop_exitCoupling_for_drift_and_caps`):**
    Constructs an explicit algebraic threshold `β_min` above which any exit coupling `β_sc₀ ≥ β_min`
    simultaneously satisfies `2 * c₁ ≤ β_sc₀`, `β_uv_min ≤ (1 / 2) * β_sc₀`, the `FQMC2d`
    `(1 / 4) * c₁` two-loop drift cap, the `SFRB3a` Symanzik `1×2` and `FineCubeSite4D` patch
    contraction caps at `(1 / 2) * β_sc₀`, and the `≤ 1 / 12000` `L¹` tube sum cap. -/
theorem exists_twoLoop_exitCoupling_for_drift_and_caps
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d)
    {B_Φ C_rect ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 β_uv_min : ℝ}
    (hBΦ_pos : 0 < B_Φ) (hCr_pos : 0 < C_rect)
    (hρr_lt1 : ρ_r < 1) (hρp_lt1 : ρ_p < 1) (hCp2_nn : 0 ≤ C_p2)
    (hα : 0 < α_0) (hA2 : 0 ≤ A_2) (hA0 : 0 ≤ A_0) :
    ∃ β_min : ℝ,
      2 * faithfulOneLoopSlope F ≤ β_min ∧
      ∀ {β_sc₀ : ℝ}, β_min ≤ β_sc₀ →
        2 * faithfulOneLoopSlope F ≤ β_sc₀ ∧
        β_uv_min ≤ (1 / 2 : ℝ) * β_sc₀ ∧
        (8 * faithfulOneLoopSlope F + 16 * max C_rem 0 / (faithfulOneLoopSlope F) ^ 2) /
            Real.sqrt (β_sc₀ / faithfulOneLoopSlope F) ≤
          (1 / 4 : ℝ) * faithfulOneLoopSlope F ∧
        C_r1 / ((1 / 2 : ℝ) * β_sc₀) ≤ (1 - ρ_r) * C_rect ∧
        C_p1 / ((1 / 2 : ℝ) * β_sc₀) + C_p2 / ((1 / 2 : ℝ) * β_sc₀) ^ 2 ≤
          (1 - ρ_p) * B_Φ ∧
        A_2 * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F * β_sc₀)) +
          A_0 * Real.exp (-(α_0 / 2) * β_sc₀) /
            (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F / 2))) ≤ 1 / 12000 := by
  set c₁ := faithfulOneLoopSlope F
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]; unfold faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hshift_pos : 0 < faithfulOneLoopShift2 F :=
    mul_pos hc₁ (Real.log_pos one_lt_two)
  have h1r_pos : 0 < (1 - ρ_r) * C_rect := mul_pos (by linarith) hCr_pos
  have h1p_pos : 0 < (1 - ρ_p) * B_Φ := mul_pos (by linarith) hBΦ_pos
  have hden_exp : 0 < 1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F / 2)) := by
    have hlt : Real.exp (-(α_0 * faithfulOneLoopShift2 F / 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  set M_err := 8 * c₁ + 16 * max C_rem 0 / c₁ ^ 2
  have hM_pos : 0 < M_err := by dsimp [M_err]; positivity
  set K_l1 := A_2 * (4 + 4 / faithfulOneLoopShift2 F) +
    2 * A_0 / (α_0 * (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F / 2))))
  have hK_nn : 0 ≤ K_l1 := by dsimp [K_l1]; positivity
  let b1 := max (2 * c₁) (max 2 (2 * β_uv_min))
  let b2 := c₁ * (M_err / ((1 / 4 : ℝ) * c₁)) ^ 2
  let b3 := max (2 * C_r1 / ((1 - ρ_r) * C_rect))
    (2 * (C_p1 + C_p2) / ((1 - ρ_p) * B_Φ))
  let b4 := 12000 * K_l1
  let β_min := max (max b1 b2) (max b3 b4)
  have hb1_le : b1 ≤ β_min := le_trans (le_max_left b1 b2) (le_max_left _ _)
  have hb2_le : b2 ≤ β_min := le_trans (le_max_right b1 b2) (le_max_left _ _)
  have hb3_le : b3 ≤ β_min := le_trans (le_max_left b3 b4) (le_max_right _ _)
  have hb4_le : b4 ≤ β_min := le_trans (le_max_right b3 b4) (le_max_right _ _)
  refine ⟨β_min, (le_max_left (2 * c₁) _).trans hb1_le, fun {β_sc₀} hβ ↦ ?_⟩
  have h2c : 2 * c₁ ≤ β_sc₀ := ((le_max_left (2 * c₁) _).trans hb1_le).trans hβ
  have hge2 : (2 : ℝ) ≤ β_sc₀ :=
    ((le_max_left 2 _).trans ((le_max_right (2 * c₁) _).trans hb1_le)).trans hβ
  have huv : β_uv_min ≤ (1 / 2 : ℝ) * β_sc₀ := by
    have h := ((le_max_right 2 (2 * β_uv_min)).trans
      ((le_max_right (2 * c₁) _).trans hb1_le)).trans hβ
    linarith
  have hβ_pos : 0 < β_sc₀ := by linarith
  have hhalf_ge1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * β_sc₀ := by linarith
  have hhalf_pos : 0 < (1 / 2 : ℝ) * β_sc₀ := by linarith
  -- (1) Drift cap `M_err / √(β_sc₀ / c₁) ≤ (1 / 4) * c₁`.
  have hcap : M_err / Real.sqrt (β_sc₀ / c₁) ≤ (1 / 4 : ℝ) * c₁ := by
    have hsq_le : (M_err / ((1 / 4 : ℝ) * c₁)) ^ 2 ≤ β_sc₀ / c₁ :=
      (le_div_iff₀ hc₁).mpr (by rw [mul_comm]; exact hb2_le.trans hβ)
    have hrt_ge : M_err / ((1 / 4 : ℝ) * c₁) ≤ Real.sqrt (β_sc₀ / c₁) := by
      have h1 := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hrt_pos : 0 < Real.sqrt (β_sc₀ / c₁) := Real.sqrt_pos.mpr (div_pos hβ_pos hc₁)
    rw [div_le_iff₀ hrt_pos]
    have hm := mul_le_mul_of_nonneg_left hrt_ge (by positivity : (0 : ℝ) ≤ (1 / 4) * c₁)
    have hc_eq : ((1 / 4 : ℝ) * c₁) * (M_err / ((1 / 4 : ℝ) * c₁)) = M_err :=
      mul_div_cancel₀ _ (by positivity)
    linarith
  -- (2) `c_rect` contraction cap.
  have hrect : C_r1 / ((1 / 2 : ℝ) * β_sc₀) ≤ (1 - ρ_r) * C_rect := by
    rw [div_le_iff₀ hhalf_pos]
    have h := ((le_max_left _ _).trans hb3_le).trans hβ
    have hm := (div_le_iff₀ h1r_pos).mp h
    linarith
  -- (3) Patch contraction cap (`1 ≤ (1 / 2) * β_sc₀` gives `x ≤ x ^ 2`).
  have hpatch : C_p1 / ((1 / 2 : ℝ) * β_sc₀) + C_p2 / ((1 / 2 : ℝ) * β_sc₀) ^ 2 ≤
      (1 - ρ_p) * B_Φ := by
    have hsq_ge : (1 / 2 : ℝ) * β_sc₀ ≤ ((1 / 2 : ℝ) * β_sc₀) ^ 2 := by nlinarith
    have hp2_le : C_p2 / ((1 / 2 : ℝ) * β_sc₀) ^ 2 ≤ C_p2 / ((1 / 2 : ℝ) * β_sc₀) :=
      div_le_div_of_nonneg_left hCp2_nn hhalf_pos hsq_ge
    have hsum_le : C_p1 / ((1 / 2 : ℝ) * β_sc₀) + C_p2 / ((1 / 2 : ℝ) * β_sc₀) ^ 2 ≤
        (C_p1 + C_p2) / ((1 / 2 : ℝ) * β_sc₀) := by rw [add_div]; linarith
    refine hsum_le.trans ?_
    rw [div_le_iff₀ hhalf_pos]
    have h := ((le_max_right _ _).trans hb3_le).trans hβ
    have hm := (div_le_iff₀ h1p_pos).mp h
    linarith
  -- (4) `L¹` sum cap (`1 / β_sc₀ ^ 2 ≤ 1 / β_sc₀` and `exp(-x) ≤ 1 / x`).
  have hl1 : A_2 * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F * β_sc₀)) +
      A_0 * Real.exp (-(α_0 / 2) * β_sc₀) /
        (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F / 2))) ≤ 1 / 12000 := by
    have hsq_ge : β_sc₀ ≤ β_sc₀ ^ 2 := by nlinarith
    have h4_sq : 4 / β_sc₀ ^ 2 ≤ 4 / β_sc₀ :=
      div_le_div_of_nonneg_left (by norm_num) hβ_pos hsq_ge
    have hexp_inv : Real.exp (-(α_0 / 2) * β_sc₀) ≤ 2 / (α_0 * β_sc₀) := by
      have hx_pos : 0 < (α_0 / 2) * β_sc₀ := by positivity
      have h1 : (α_0 / 2) * β_sc₀ ≤ Real.exp ((α_0 / 2) * β_sc₀) := by
        linarith [Real.add_one_le_exp ((α_0 / 2) * β_sc₀)]
      have hm : Real.exp (-(α_0 / 2) * β_sc₀) * ((α_0 / 2) * β_sc₀) ≤ 1 := by
        calc Real.exp (-(α_0 / 2) * β_sc₀) * ((α_0 / 2) * β_sc₀)
            ≤ Real.exp (-(α_0 / 2) * β_sc₀) * Real.exp ((α_0 / 2) * β_sc₀) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = 1 := by
            rw [← Real.exp_add,
              show -(α_0 / 2) * β_sc₀ + (α_0 / 2) * β_sc₀ = 0 by ring, Real.exp_zero]
      have hdiv := (le_div_iff₀ hx_pos).mpr hm
      exact hdiv.trans_eq (by ring)
    have hterm1 : A_2 * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F * β_sc₀)) ≤
        A_2 * (4 + 4 / faithfulOneLoopShift2 F) / β_sc₀ := by
      have heq : A_2 * (4 + 4 / faithfulOneLoopShift2 F) / β_sc₀ =
          A_2 * (4 / β_sc₀ + 4 / (faithfulOneLoopShift2 F * β_sc₀)) := by
        rw [mul_div_assoc, add_div, div_div]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by linarith) hA2
    have hterm2 : A_0 * Real.exp (-(α_0 / 2) * β_sc₀) /
        (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F / 2))) ≤
        (2 * A_0 / (α_0 * (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F / 2))))) / β_sc₀ := by
      have hm := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_inv hA0) hden_exp.le
      exact hm.trans_eq (by field_simp)
    have htot : A_2 * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F * β_sc₀)) +
        A_0 * Real.exp (-(α_0 / 2) * β_sc₀) /
          (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F / 2))) ≤ K_l1 / β_sc₀ := by
      dsimp [K_l1]; rw [add_div]; linarith
    refine htot.trans ?_
    rw [div_le_iff₀ hβ_pos]
    have h := hb4_le.trans hβ
    dsimp [b4] at h
    linarith
  exact ⟨h2c, huv, hcap, hrect, hpatch, hl1⟩

end IFCF2

/-! ## Section 3 (`IFCF3`): `m`-Step Iterated `FineCubeSite4D` Two-Loop Exit from Bare Wilson -/

section IFCF3

local instance instNeZeroTwoPowMul_ifcf (j M₀ : ℕ) [NeZero M₀] : NeZero (2 ^ j * M₀) :=
  ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos j)) (NeZero.ne M₀)⟩

local instance instNeZeroBoxHalf_ifcf (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local instance instNeZeroBoxFull_ifcf (L : ℕ) [NeZero L] :
    ∀ μ : Fin 4, NeZero (boxFull4D L μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-- **`IFCF3a` (`FineCubeSingleStepWitness`):**
    DAG-pure (`0` `ColdAt` / `defect` / `swapDefect4D` / `theoryDefect` tokens) single-step curved
    `FineCubeSite4D` RG step certificate advancing `W : DyadicGradedTower` across all `j : ℕ` with:
    - 2-loop coupling drift up to `C_rem / W.β_eff ^ 2`,
    - Symanzik `1×2` contraction (`ρ_r`) + `O(1 / W.β_eff)` source,
    - `FineCubeSite4D` patch contraction (`ρ_p`) + `O(1 / W.β_eff + 1 / W.β_eff ^ 2)` source,
    - Combes–Thomas wrapping remainders (`B_banach, κ`),
    - `Λ = ∅` Boltzmann factorization and `Λ ≠ ∅` cell-Mayer `L¹` bound
      `δ_l1 := A_2 / W.β_eff ^ 2 + A_0 * exp(-α_0 * W.β_eff)`. -/
structure FineCubeSingleStepWitness
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ M₀ : ℕ) [NeZero M₀]
    (δ a₀ B_Φ β_lo β_hi C_rect η_wrap η_l1 κ B_banach : ℝ)
    (ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 : ℝ)
    (W : DyadicGradedTower G d F r₀ B_Φ β_lo β_hi C_rect η_wrap η_l1 M₀) where
  z_cell : ℝ
  hz_cell : 0 < z_cell
  β'_eff : ℝ
  c'_rect : ℝ
  hβ_drift :
    |β'_eff - (W.β_eff - faithfulOneLoopShift2 F -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / W.β_eff)| ≤
      C_rem / W.β_eff ^ 2
  hrect_step : |c'_rect - ρ_r * W.c_rect| ≤ C_r1 / W.β_eff
  Φ_reblock : (PatchLinkIdx r₀ → G) → ℝ
  hreb_cont : Continuous Φ_reblock
  hreb_gi : IsPatchGaugeInvariant Φ_reblock
  hreb_bd : ∀ p : PatchLinkIdx r₀ → G, |Φ_reblock p| ≤ ρ_p * B_Φ
  w_cube : Finset (FineCubeSite4D r₀) → (PatchLinkIdx r₀ → G) → ℝ
  k_cube : Finset (FineCubeSite4D r₀) → ℝ
  hw_cont : ∀ γ₀ : Finset (FineCubeSite4D r₀), Continuous (w_cube γ₀)
  hw_gi : ∀ γ₀ : Finset (FineCubeSite4D r₀), IsPatchGaugeInvariant (w_cube γ₀)
  hw_bd : ∀ (γ₀ : Finset (FineCubeSite4D r₀)) (p : PatchLinkIdx r₀ → G),
    |w_cube γ₀ p| ≤ |k_cube γ₀|
  hk_new : (∑ γ₀ : Finset (FineCubeSite4D r₀), |k_cube γ₀|) ≤
    C_p1 / W.β_eff + C_p2 / W.β_eff ^ 2
  R'_wrap_h : ∀ j : ℕ, (Link4D (boxHalf4D (2 ^ j * M₀)) → G) → ℝ
  R'_wrap_f : ∀ j : ℕ, (Link4D (boxFull4D (2 ^ j * M₀)) → G) → ℝ
  hR'_h_cont : ∀ j : ℕ, Continuous (R'_wrap_h j)
  hR'_f_cont : ∀ j : ℕ, Continuous (R'_wrap_f j)
  hR'_h_ct : ∀ (j : ℕ) (U : Link4D (boxHalf4D (2 ^ j * M₀)) → G),
    |R'_wrap_h j U| ≤
      (Fintype.card (Site4D (boxHalf4D (2 ^ j * M₀))) : ℝ) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ))
  hR'_f_ct : ∀ (j : ℕ) (V : Link4D (boxFull4D (2 ^ j * M₀)) → G),
    |R'_wrap_f j V| ≤
      (Fintype.card (Site4D (boxFull4D (2 ^ j * M₀))) : ℝ) * B_banach *
        Real.exp (-(κ / 2) * ((2 ^ j * M₀ : ℕ) : ℝ))
  hNf_h : ∀ (j : ℕ) (μ : Fin 4),
    boxHalf4D (2 ^ (j + 1) * M₀) μ = 2 * boxHalf4D (2 ^ j * M₀) μ
  hNf_f : ∀ (j : ℕ) (μ : Fin 4),
    boxFull4D (2 ^ (j + 1) * M₀) μ = 2 * boxFull4D (2 ^ j * M₀) μ
  hsmall_h : ∀ (j : ℕ) (U : Link4D (boxHalf4D (2 ^ j * M₀)) → G),
    cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_h j)
      (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).β_eff (W.level (j + 1)).c_rect
        (fun Uf' ↦ localPatchAction4D (W.level (j + 1)).Φ_loc Uf' +
          (W.level (j + 1)).R_wrap_h Uf'))
      ∅ U =
    z_cell ^ (Fintype.card (Site4D (boxHalf4D (2 ^ j * M₀)))) *
      dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
        (fun U' ↦
          localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule r₀ w_cube p) U' +
          R'_wrap_h j U') U
  hsmall_f : ∀ (j : ℕ) (V : Link4D (boxFull4D (2 ^ j * M₀)) → G),
    cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_f j)
      (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).β_eff (W.level (j + 1)).c_rect
        (fun Vf' ↦ localPatchAction4D (W.level (j + 1)).Φ_loc Vf' +
          (W.level (j + 1)).R_wrap_f Vf'))
      ∅ V =
    z_cell ^ (Fintype.card (Site4D (boxFull4D (2 ^ j * M₀)))) *
      dressedBoltzmann4D F.wilsonPlaq β'_eff c'_rect
        (fun V' ↦
          localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule r₀ w_cube p) V' +
          R'_wrap_f j V') V
  hmayer_h_l1 : ∀ j : ℕ,
    ∫ U, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxHalf4D (2 ^ j * M₀))))).erase ∅,
        cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_h j)
          (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).β_eff (W.level (j + 1)).c_rect
            (fun Uf' ↦ localPatchAction4D (W.level (j + 1)).Φ_loc Uf' +
              (W.level (j + 1)).R_wrap_h Uf'))
          Λ U| ∂(linkHaar4D G (boxHalf4D (2 ^ j * M₀))) ≤
    (A_2 / W.β_eff ^ 2 + A_0 * Real.exp (-α_0 * W.β_eff)) *
      (z_cell ^ (Fintype.card (Site4D (boxHalf4D (2 ^ j * M₀)))) *
        dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxHalf4D (2 ^ j * M₀))
          (fun U' ↦
            localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule r₀ w_cube p) U' +
            R'_wrap_h j U'))
  hmayer_f_l1 : ∀ j : ℕ,
    ∫ V, |∑ Λ ∈ (Finset.univ : Finset (Finset (Site4D (boxFull4D (2 ^ j * M₀))))).erase ∅,
        cellCustomPolymerWeight G F.wilsonPlaq δ a₀ (hNf_f j)
          (dressedBoltzmann4D F.wilsonPlaq (W.level (j + 1)).β_eff (W.level (j + 1)).c_rect
            (fun Vf' ↦ localPatchAction4D (W.level (j + 1)).Φ_loc Vf' +
              (W.level (j + 1)).R_wrap_f Vf'))
          Λ V| ∂(linkHaar4D G (boxFull4D (2 ^ j * M₀))) ≤
    (2 * (A_2 / W.β_eff ^ 2 + A_0 * Real.exp (-α_0 * W.β_eff))) *
      (z_cell ^ (Fintype.card (Site4D (boxFull4D (2 ^ j * M₀)))) *
        dressedPartition4D G F.wilsonPlaq β'_eff c'_rect (boxFull4D (2 ^ j * M₀))
          (fun V' ↦
            localPatchAction4D (fun p ↦ Φ_reblock p + patchFromFineCubeRule r₀ w_cube p) V' +
            R'_wrap_f j V'))

private lemma twoLoop_oneStep_drift_advance_ifcf
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d)
    {β_sc₀ C_rem β_k β'_eff : ℝ} (hβ0 : 2 * faithfulOneLoopSlope F ≤ β_sc₀)
    (j m : ℕ) (hjm : j < m)
    (hcap :
      (8 * faithfulOneLoopSlope F + 16 * max C_rem 0 / (faithfulOneLoopSlope F) ^ 2) /
          Real.sqrt (β_sc₀ / faithfulOneLoopSlope F) ≤
        (1 / 4 : ℝ) * faithfulOneLoopSlope F)
    (hprev :
      |β_k - faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) (j + 1)| ≤
        (8 * faithfulOneLoopSlope F + 16 * max C_rem 0 / (faithfulOneLoopSlope F) ^ 2) *
          (1 / Real.sqrt (β_sc₀ / faithfulOneLoopSlope F + ((j + 1 : ℕ) : ℝ) * Real.log 2) -
            1 / Real.sqrt (β_sc₀ / faithfulOneLoopSlope F + (m : ℝ) * Real.log 2)))
    (hstep :
      |β'_eff - (β_k - faithfulOneLoopShift2 F -
          ((51 / 121 : ℝ) * (faithfulOneLoopSlope F) ^ 2 * Real.log 2) / β_k)| ≤
        max C_rem 0 / β_k ^ 2) :
    let c₁ := faithfulOneLoopSlope F
    let u := fun n : ℕ ↦ β_sc₀ / c₁ + (n : ℝ) * Real.log 2
    let B := fun n : ℕ ↦ faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) n
    let M_err := 8 * c₁ + 16 * max C_rem 0 / c₁ ^ 2
    |β'_eff - B j| ≤ M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) ∧
    0 ≤ β'_eff ∧
    β'_eff ≤ B m + c₁ := by
  intro c₁ u B M_err
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]; unfold faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM_nn : 0 ≤ M_err := by dsimp [M_err]; positivity
  obtain ⟨href, _, _⟩ := faithfulTwoLoop_step_drift_telescope F hβ0 0
  have hu_ge2 : ∀ n : ℕ, 2 ≤ u n := fun n ↦ by
    dsimp [u]
    have h0 : 2 ≤ β_sc₀ / c₁ := (le_div_iff₀ hc₁).mpr hβ0
    have hn : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) hlog2.le
    linarith
  have hB_ge : ∀ n : ℕ, c₁ * u n ≤ B n := fun n ↦ by
    dsimp [B, u]
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    have hln : 0 < Real.log (β_sc₀ / c₁ + (n : ℝ) * Real.log 2) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two (hu_ge2 n))
    have h2 : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (n : ℝ) * Real.log 2) :=
      mul_nonneg (mul_nonneg hc₁.le (by norm_num)) hln.le
    have h1 : c₁ * (β_sc₀ / c₁ + (n : ℝ) * Real.log 2) =
        β_sc₀ + (n : ℝ) * (c₁ * Real.log 2) := by
      rw [mul_add, mul_div_cancel₀ _ hc₁.ne', mul_left_comm]
    linarith
  have hd_hi : Real.log 2 < 1 := by
    have ha : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hp2 := pow_le_pow_left₀ (by norm_num) ha 2
    have he2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he2] at hp2
    exact (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith)
  have hd_lo : (1 / 2 : ℝ) < Real.log 2 := by
    by_contra hle
    replace hle : Real.log 2 ≤ 1 / 2 := le_of_not_gt hle
    have hexp := Real.exp_le_exp.mpr hle
    rw [Real.exp_log zero_lt_two] at hexp
    have h1 : (9 / 16 : ℝ) ≤ Real.exp (-7 / 16 : ℝ) := by
      linarith [Real.add_one_le_exp (-7 / 16 : ℝ)]
    have h3 : (15 / 16 : ℝ) ≤ Real.exp (-1 / 16 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 16 : ℝ)]
    have hprod : Real.exp (-7 / 16 : ℝ) * Real.exp (-1 / 16 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have hmul := mul_le_mul h1 h3 (by norm_num) (Real.exp_pos _).le
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hrate3 : ∀ {w : ℝ}, 2 ≤ w →
      1 / (w + Real.log 2) ^ 2 ≤
        4 * (1 / Real.sqrt w - 1 / Real.sqrt (w + Real.log 2)) := fun {w} hw2 ↦ by
    set d := Real.log 2
    have hw_pos : 0 < w := by linarith
    have hw' : 0 < w + d := by linarith
    set sw := Real.sqrt w
    set sv := Real.sqrt (w + d)
    have hsw : 0 < sw := Real.sqrt_pos.mpr hw_pos
    have hsv : 0 < sv := Real.sqrt_pos.mpr hw'
    have hsv_sq : sv ^ 2 = w + d := Real.sq_sqrt hw'.le
    have hsw_sq : sw ^ 2 = w := Real.sq_sqrt hw_pos.le
    have hbase : d / (2 * (w + d) * sv) ≤ 1 / sw - 1 / sv := by
      have hd_eq : (sv - sw) * (sv + sw) = d := by nlinarith [hsv_sq, hsw_sq]
      have hden_pos : 0 < sw * sv * (sv + sw) := by positivity
      have hle_sv : sw ≤ sv := Real.sqrt_le_sqrt (by linarith)
      have hden_le : sw * sv * (sv + sw) ≤ 2 * (w + d) * sv := by
        have h1 : sw * sv ≤ w + d := by
          nlinarith [hsv_sq, mul_le_mul_of_nonneg_right hle_sv hsv.le]
        nlinarith
      have hdiv := div_le_div_of_nonneg_left hlog2.le hden_pos hden_le
      have hid : d / (sw * sv * (sv + sw)) = 1 / sw - 1 / sv := by
        have hs_ne : sv + sw ≠ 0 := (add_pos hsv hsw).ne'
        rw [← hd_eq, div_sub_div 1 1 hsw.ne' hsv.ne',
          div_eq_div_iff (mul_ne_zero (mul_ne_zero hsw.ne' hsv.ne') hs_ne)
            (mul_ne_zero hsw.ne' hsv.ne')]
        ring
      linarith
    have hsv_ge1 : 1 ≤ sv := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hden : 2 * (w + d) * sv ≤ 4 * d * (w + d) ^ 2 := by
      have h1 : sv ≤ w + d := by nlinarith [hsv_sq, hsv_ge1]
      have h2 : (2 : ℝ) ≤ 4 * d := by dsimp [d]; linarith
      calc 2 * (w + d) * sv ≤ 2 * (w + d) * (w + d) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * (w + d) ^ 2 := by ring
        _ ≤ 4 * d * (w + d) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have hstep_r : 1 / (w + d) ^ 2 ≤ (4 * d) / (2 * (w + d) * sv) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have heq4 : (4 * d) / (2 * (w + d) * sv) = 4 * (d / (2 * (w + d) * sv)) := by ring
    linarith
  have hu0_le : ∀ n : ℕ, u 0 ≤ u n := fun n ↦ by
    dsimp [u]
    have h1 : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) hlog2.le
    linarith
  have hu0_eq : u 0 = β_sc₀ / c₁ := by dsimp [u]; simp
  have hinv_le : ∀ n : ℕ,
      1 / Real.sqrt (u n) - 1 / Real.sqrt (u m) ≤ 1 / Real.sqrt (β_sc₀ / c₁) := fun n ↦ by
    have h1 : 1 / Real.sqrt (u n) ≤ 1 / Real.sqrt (u 0) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith [hu_ge2 0]))
        (Real.sqrt_le_sqrt (hu0_le n))
    have h2 : 0 ≤ 1 / Real.sqrt (u m) := by have := hu_ge2 m; positivity
    rw [← hu0_eq]; linarith
  have herr_qtr : |β_k - B (j + 1)| ≤ (1 / 4 : ℝ) * c₁ := by
    calc |β_k - B (j + 1)|
        ≤ M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) := hprev
      _ ≤ M_err * (1 / Real.sqrt (β_sc₀ / c₁)) :=
          mul_le_mul_of_nonneg_left (hinv_le (j + 1)) hM_nn
      _ = M_err / Real.sqrt (β_sc₀ / c₁) := mul_one_div _ _
      _ ≤ (1 / 4 : ℝ) * c₁ := hcap
  have hBj1_ge2c : 2 * c₁ ≤ B (j + 1) := by
    have h1 : c₁ * 2 ≤ c₁ * u (j + 1) := mul_le_mul_of_nonneg_left (hu_ge2 (j + 1)) hc₁.le
    linarith [hB_ge (j + 1)]
  have hβ_half : (1 / 2 : ℝ) * B (j + 1) ≤ β_k := by
    linarith [hBj1_ge2c, (abs_le.mp herr_qtr).1]
  have huj1_pos : 0 < u (j + 1) := lt_of_lt_of_le zero_lt_two (hu_ge2 (j + 1))
  have hBj1_pos : 0 < B (j + 1) := by linarith
  have hβ_cu : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ≤ β_k :=
    (mul_le_mul_of_nonneg_left (hB_ge (j + 1)) (by norm_num)).trans hβ_half
  have hβ_pos : 0 < β_k := by linarith [mul_pos hc₁ huj1_pos]
  set c₂ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
  have huj1_eq : u (j + 1) = u j + Real.log 2 := by dsimp [u]; push_cast; ring
  have hr3_raw := hrate3 (hu_ge2 j)
  rw [← huj1_eq] at hr3_raw
  let Δs : ℝ := 1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))
  have hr3 : 1 / u (j + 1) ^ 2 ≤ 4 * Δs := hr3_raw
  have hlip : |c₂ * (1 / B (j + 1) - 1 / β_k)| ≤ 4 * c₁ * Δs := by
    have hdiff_eq : c₂ * (1 / B (j + 1) - 1 / β_k) =
        c₂ * (β_k - B (j + 1)) / (B (j + 1) * β_k) := by
      rw [div_sub_div 1 1 hBj1_pos.ne' hβ_pos.ne', mul_div_assoc]; ring
    rw [hdiff_eq, abs_div, abs_mul, abs_of_pos (by dsimp [c₂]; positivity),
      abs_of_pos (mul_pos hBj1_pos hβ_pos)]
    have hden : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2 ≤ B (j + 1) * β_k := by
      have hm := mul_le_mul (hB_ge (j + 1)) hβ_cu (by positivity) hBj1_pos.le
      linarith [show (c₁ * u (j + 1)) * ((1 / 2 : ℝ) * (c₁ * u (j + 1))) =
        (1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2 by ring]
    have hnum : c₂ * |β_k - B (j + 1)| ≤ (1 / 2 : ℝ) * c₁ ^ 3 := by
      have hc2_le : c₂ ≤ (1 / 2 : ℝ) * c₁ ^ 2 := by
        dsimp [c₂]
        have m1 : (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 ≤ (51 / 121 : ℝ) * c₁ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hd_hi.le (by positivity)
        exact m1.trans (by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg c₁))
      have herr_c1 : |β_k - B (j + 1)| ≤ c₁ := by linarith
      calc c₂ * |β_k - B (j + 1)| ≤ ((1 / 2 : ℝ) * c₁ ^ 2) * c₁ :=
            mul_le_mul hc2_le herr_c1 (abs_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * c₁ ^ 3 := by ring
    have hs1 : c₂ * |β_k - B (j + 1)| / (B (j + 1) * β_k) ≤
        ((1 / 2 : ℝ) * c₁ ^ 3) / ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) :=
      (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    have hsimp : ((1 / 2 : ℝ) * c₁ ^ 3) / ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) =
        c₁ * (1 / u (j + 1) ^ 2) := by
      have hne : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2 ≠ 0 := by positivity
      rw [div_eq_iff hne]
      have hu_ne : u (j + 1) ^ 2 ≠ 0 := pow_ne_zero 2 huj1_pos.ne'
      calc ((1 / 2 : ℝ) * c₁ ^ 3)
          = (c₁ * (u (j + 1) ^ 2 * (1 / u (j + 1) ^ 2))) * ((1 / 2 : ℝ) * c₁ ^ 2) := by
            rw [mul_one_div_cancel hu_ne]; ring
        _ = c₁ * (1 / u (j + 1) ^ 2) * ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) := by ring
    rw [hsimp] at hs1
    exact hs1.trans ((mul_le_mul_of_nonneg_left hr3 hc₁.le).trans_eq (by ring))
  have hrem_bd : max C_rem 0 / β_k ^ 2 ≤ (16 * max C_rem 0 / c₁ ^ 2) * Δs := by
    have hsq : (1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2 ≤ β_k ^ 2 := by
      have hp := pow_le_pow_left₀ (by positivity) hβ_cu 2
      linarith [show ((1 / 2 : ℝ) * (c₁ * u (j + 1))) ^ 2 =
        (1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2 by ring]
    have hs1 : max C_rem 0 / β_k ^ 2 ≤ max C_rem 0 / ((1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2) :=
      div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hsq
    have hsimp : max C_rem 0 / ((1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2) =
        (4 * max C_rem 0 / c₁ ^ 2) * (1 / u (j + 1) ^ 2) := by
      have hne : (1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2 ≠ 0 := by positivity
      have hc2_ne : c₁ ^ 2 ≠ 0 := pow_ne_zero 2 hc₁.ne'
      have hu_ne : u (j + 1) ^ 2 ≠ 0 := pow_ne_zero 2 huj1_pos.ne'
      rw [div_eq_iff hne]
      calc max C_rem 0
          = (4 * max C_rem 0 / c₁ ^ 2 * c₁ ^ 2) *
              (u (j + 1) ^ 2 * (1 / u (j + 1) ^ 2)) * (1 / 4 : ℝ) := by
            rw [div_mul_cancel₀ _ hc2_ne, mul_one_div_cancel hu_ne]; ring
        _ = (4 * max C_rem 0 / c₁ ^ 2) * (1 / u (j + 1) ^ 2) *
              ((1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2) := by ring
    rw [hsimp] at hs1
    exact hs1.trans ((mul_le_mul_of_nonneg_left hr3 (by positivity)).trans_eq (by ring))
  have hδB := href j
  set r_step := β'_eff - (β_k - faithfulOneLoopShift2 F - c₂ / β_k)
  set δ_ref := B (j + 1) - B j - c₁ * Real.log 2 - c₂ / B (j + 1)
  have hdecomp : β'_eff - B j =
      (β_k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / β_k) + r_step + δ_ref := by
    dsimp [r_step, δ_ref, c₁]; unfold faithfulOneLoopShift2; ring
  have htri : |β'_eff - B j| ≤
      |β_k - B (j + 1)| + |c₂ * (1 / B (j + 1) - 1 / β_k)| + |r_step| + |δ_ref| := by
    rw [hdecomp]
    linarith [abs_add_le ((β_k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / β_k) + r_step) δ_ref,
      abs_add_le ((β_k - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / β_k)) r_step,
      abs_add_le (β_k - B (j + 1)) (c₂ * (1 / B (j + 1) - 1 / β_k))]
  have hmain : |β'_eff - B j| ≤ M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) := by
    calc |β'_eff - B j|
        ≤ |β_k - B (j + 1)| + M_err * Δs := by
          dsimp [M_err, Δs] at *; linarith [htri, hlip, hstep, hrem_bd, hδB]
      _ ≤ M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) + M_err * Δs := by
          linarith [hprev]
      _ = M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) := by
          dsimp [Δs]; ring
  have herr'_qtr : |β'_eff - B j| ≤ (1 / 4 : ℝ) * c₁ := by
    calc |β'_eff - B j|
        ≤ M_err * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) := hmain
      _ ≤ M_err * (1 / Real.sqrt (β_sc₀ / c₁)) :=
          mul_le_mul_of_nonneg_left (hinv_le j) hM_nn
      _ = M_err / Real.sqrt (β_sc₀ / c₁) := mul_one_div _ _
      _ ≤ (1 / 4 : ℝ) * c₁ := hcap
  have hBj_ge2c : 2 * c₁ ≤ B j := by
    have h1 : c₁ * 2 ≤ c₁ * u j := mul_le_mul_of_nonneg_left (hu_ge2 j) hc₁.le
    linarith [hB_ge j]
  have hBj_le_Bm : B j ≤ B m := by
    dsimp [B]
    unfold faithfulTwoLoopBetaSchedule
    dsimp only
    have hj_le_m : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm.le
    have h1 : (j : ℝ) * (c₁ * Real.log 2) ≤ (m : ℝ) * (c₁ * Real.log 2) :=
      mul_le_mul_of_nonneg_right hj_le_m (by positivity)
    have huj_pos : 0 < β_sc₀ / c₁ + (j : ℝ) * Real.log 2 := lt_of_lt_of_le zero_lt_two (hu_ge2 j)
    have hln_le : Real.log (β_sc₀ / c₁ + (j : ℝ) * Real.log 2) ≤
        Real.log (β_sc₀ / c₁ + (m : ℝ) * Real.log 2) :=
      Real.log_le_log huj_pos (by
        have := mul_le_mul_of_nonneg_right hj_le_m hlog2.le; linarith)
    have h2 : c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (j : ℝ) * Real.log 2) ≤
        c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (m : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hln_le (by positivity)
    linarith
  exact ⟨hmain, by linarith [(abs_le.mp herr'_qtr).1, hBj_ge2c],
    by linarith [(abs_le.mp herr'_qtr).2, hBj_le_Bm]⟩

/-- **`IFCF3b` (`iterated_fineCube_twoLoop_exit_from_bareWilson`):**
    Complete `m`-step downward RG induction (`k = 0, …, m` for every `m : ℕ`) starting from
    `CTLD3a` (`bareWilson_and_gradedBudget_to_exitTube`) at
    `β_bare := faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) m` and iterating `SFRB3a`
    (`dyadicGradedTower_step_from_fineCube_reblock`), producing rungwise `GradedBudgetExitTube`
    landing witnesses inside
    `[faithfulTwoLoopTargetCenter F β_sc₀ - (1 / 2) * c₁,
      faithfulTwoLoopTargetCenter F β_sc₀ + (1 / 2) * c₁]` with `η_l1 m ≤ 1 / 5120`! -/
theorem iterated_fineCube_twoLoop_exit_from_bareWilson
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ M₀ : ℕ) [NeZero M₀] (hr₀ : 2 ≤ r₀)
    {δ a₀ B_Φ C_rect κ B_banach : ℝ}
    {ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 β_uv_min β_sc₀ : ℝ}
    (ha₀ : 0 < a₀) (hκ : 0 < κ) (hB_ban : 0 ≤ B_banach)
    (h4_le : 4 ≤ (κ / 2) * (M₀ : ℝ))
    (hBΦ_pos : 0 < B_Φ) (hCr_pos : 0 < C_rect)
    (hρr_nn : 0 ≤ ρ_r) (hρr_lt1 : ρ_r < 1) (hCr1_nn : 0 ≤ C_r1)
    (hρp_nn : 0 ≤ ρ_p) (hρp_lt1 : ρ_p < 1) (hCp1_nn : 0 ≤ C_p1) (hCp2_nn : 0 ≤ C_p2)
    (hα : 0 < α_0) (hA2 : 0 ≤ A_2) (hA0 : 0 ≤ A_0)
    (hβ0 : 2 * faithfulOneLoopSlope F ≤ β_sc₀)
    (huv : β_uv_min ≤ (1 / 2 : ℝ) * β_sc₀)
    (hcap :
      (8 * faithfulOneLoopSlope F + 16 * max C_rem 0 / (faithfulOneLoopSlope F) ^ 2) /
          Real.sqrt (β_sc₀ / faithfulOneLoopSlope F) ≤
        (1 / 4 : ℝ) * faithfulOneLoopSlope F)
    (hrect_cap : C_r1 / ((1 / 2 : ℝ) * β_sc₀) ≤ (1 - ρ_r) * C_rect)
    (hpatch_cap : C_p1 / ((1 / 2 : ℝ) * β_sc₀) + C_p2 / ((1 / 2 : ℝ) * β_sc₀) ^ 2 ≤
      (1 - ρ_p) * B_Φ)
    (hl1_cap :
      A_2 * (4 / β_sc₀ ^ 2 + 4 / (faithfulOneLoopShift2 F * β_sc₀)) +
        A_0 * Real.exp (-(α_0 / 2) * β_sc₀) /
          (1 - Real.exp (-(α_0 * faithfulOneLoopShift2 F / 2))) ≤ 1 / 12000)
    (hstep_rg : ∀ {β_top η_w η_l1 : ℝ}
      (W : DyadicGradedTower G d F r₀ B_Φ 0 β_top C_rect η_w η_l1 M₀),
      β_uv_min < W.β_eff →
      Nonempty (FineCubeSingleStepWitness G F r₀ M₀ δ a₀ B_Φ 0 β_top C_rect η_w η_l1
        κ B_banach ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 W)) :
    let c₁ := faithfulOneLoopSlope F
    let β_center := faithfulTwoLoopTargetCenter F β_sc₀
    ∃ (T_exit : ℕ → GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀)
      (η_w η_l1 : ℕ → ℝ),
      (∀ m : ℕ, (T_exit m).β_bare = faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) m) ∧
      (∀ m : ℕ, (T_exit m).sharpnesses.length = m) ∧
      (∀ m : ℕ, η_w m ≤ 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ))) ∧
      (∀ m : ℕ, η_l1 m ≤ 1 / 5120) ∧
      (∀ m : ℕ,
        GradedBudgetExitTube G F r₀ B_Φ (β_center - (1 / 2 : ℝ) * c₁)
          (β_center + (1 / 2 : ℝ) * c₁) C_rect (η_w m) (η_l1 m) (T_exit m)) := by
  intro c₁ β_center
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]; unfold faithfulOneLoopSlope; have := F.hc_R_pos; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hshift_pos : 0 < faithfulOneLoopShift2 F := mul_pos hc₁ hlog2
  have hβ0_pos : 0 < β_sc₀ := by linarith
  have hhalf_pos : 0 < (1 / 2 : ℝ) * β_sc₀ := by linarith
  set u := fun n : ℕ ↦ β_sc₀ / c₁ + (n : ℝ) * Real.log 2
  set B := fun n : ℕ ↦ faithfulTwoLoopBetaSchedule F β_sc₀ (fun _ ↦ 0) n
  set M_err := 8 * c₁ + 16 * max C_rem 0 / c₁ ^ 2
  have hM_nn : 0 ≤ M_err := by dsimp [M_err]; positivity
  set η_w_ceil := 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ))
  have hηw_ceil_nn : 0 ≤ η_w_ceil := by dsimp [η_w_ceil]; positivity
  have hB_ge : ∀ n : ℕ, β_sc₀ + (n : ℝ) * faithfulOneLoopShift2 F ≤ B n := fun n ↦ by
    dsimp [B]
    unfold faithfulTwoLoopBetaSchedule faithfulOneLoopShift2
    dsimp only
    have hu2 : 2 ≤ β_sc₀ / c₁ + (n : ℝ) * Real.log 2 := by
      have h0 : 2 ≤ β_sc₀ / c₁ := (le_div_iff₀ hc₁).mpr hβ0
      have hn : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) hlog2.le
      linarith
    have hln : 0 < Real.log (β_sc₀ / c₁ + (n : ℝ) * Real.log 2) :=
      Real.log_pos (lt_of_lt_of_le one_lt_two hu2)
    have h2 : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (β_sc₀ / c₁ + (n : ℝ) * Real.log 2) :=
      mul_nonneg (mul_nonneg hc₁.le (by norm_num)) hln.le
    linarith
  -- Construct for each `m : ℕ` its iterated `m`-step exit witness via `Classical.choice`.
  have hex_m : ∀ m : ℕ,
      ∃ (T_m : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀) (ηw_m ηl1_m : ℝ),
        T_m.β_bare = B m ∧
        T_m.sharpnesses.length = m ∧
        ηw_m ≤ η_w_ceil ∧
        ηl1_m ≤ 1 / 5120 ∧
        GradedBudgetExitTube G F r₀ B_Φ (β_center - (1 / 2 : ℝ) * c₁)
          (β_center + (1 / 2 : ℝ) * c₁) C_rect ηw_m ηl1_m T_m := fun m ↦ by
    let β_bare := B m
    let B_top := β_bare + c₁
    have hβ_bare_ge : β_sc₀ ≤ β_bare := by
      have h := hB_ge m
      have hn : 0 ≤ (m : ℝ) * faithfulOneLoopShift2 F :=
        mul_nonneg (Nat.cast_nonneg m) hshift_pos.le
      dsimp [β_bare]; linarith
    have hβ_bare_nn : 0 ≤ β_bare := by linarith
    have hbare_le_top : β_bare ≤ B_top := by dsimp [B_top]; linarith
    have hbase_all := fun j : ℕ ↦ (bareWilson_and_gradedBudget_to_exitTube G F r₀ hr₀).1
      (2 ^ j * M₀) hBΦ_pos.le hCr_pos.le hβ_bare_nn hβ_bare_nn hbare_le_top
    let W₀ : DyadicGradedTower G d F r₀ B_Φ 0 B_top C_rect 0 0 M₀ :=
      { β_bare := β_bare
        β_eff := β_bare
        c_rect := 0
        Φ_loc := fun _ ↦ 0
        sharpnesses := []
        level := fun j ↦ (hbase_all j).choose
        hbare_eq := fun j ↦ (hbase_all j).choose_spec.2.1
        hsharp_eq := fun j ↦ (hbase_all j).choose_spec.2.2.1
        heff_eq := fun j ↦ (hbase_all j).choose_spec.2.2.2.1
        hrect_eq := fun j ↦ (hbase_all j).choose_spec.2.2.2.2.1
        hΦ_eq := fun j ↦ (hbase_all j).choose_spec.2.2.2.2.2.1
        htube := fun j ↦ (hbase_all j).choose_spec.2.2.2.2.2.2 }
    -- Inductive invariant `P k` for `k ≤ m`.
    have hind : ∀ k ≤ m,
        ∃ (βseq : ℕ → ℝ) (ηseq : ℕ → ℝ) (η_w η_l : ℝ)
          (W : DyadicGradedTower G d F r₀ B_Φ 0 B_top C_rect η_w η_l M₀),
          η_l = ηseq k ∧
          ηseq 0 = 0 ∧
          (∀ s ≤ k, 0 ≤ ηseq s) ∧
          (∀ s < k,
            (1 / 2 : ℝ) * B (m - s) ≤ βseq s ∧
            ηseq (s + 1) ≤ ηseq s +
              (A_2 / (βseq s) ^ 2 + A_0 * Real.exp (-α_0 * βseq s)) +
              2 * ηseq s * (A_2 / (βseq s) ^ 2 + A_0 * Real.exp (-α_0 * βseq s))) ∧
          W.β_bare = β_bare ∧
          W.sharpnesses.length = k ∧
          W.β_eff = βseq k ∧
          η_w ≤ η_w_ceil ∧
          |βseq k - B (m - k)| ≤ M_err * (1 / Real.sqrt (u (m - k)) - 1 / Real.sqrt (u m)) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨fun _ ↦ β_bare, fun _ ↦ 0, 0, 0, W₀, rfl, rfl, fun _ _ ↦ le_rfl,
          fun _ hs ↦ absurd hs (Nat.not_lt_zero _), rfl, rfl, rfl, hηw_ceil_nn,
          by dsimp [β_bare]; simp⟩
      | succ k ih =>
        intro hk1
        have hkm : k < m := Nat.lt_of_succ_le hk1
        obtain ⟨βseq, ηseq, η_w, η_l, W, hηl, hη0, hη_nn, hhist, hWb, hWlen, hWeff, _, hprev⟩ :=
          ih hkm.le
        subst hηl
        set j := m - (k + 1)
        have hjm : j < m := by dsimp [j]; omega
        have hmk : m - k = j + 1 := by dsimp [j]; omega
        rw [hmk] at hprev
        -- Deduce `(1 / 2) * B (j + 1) ≤ W.β_eff` and `(1 / 2) * β_sc₀ < W.β_eff`.
        have hu0_le : u 0 ≤ u (j + 1) := by
          dsimp [u]
          have : 0 ≤ ((j + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
          linarith
        have hinv_j1 : 1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m) ≤
            1 / Real.sqrt (β_sc₀ / c₁) := by
          have hu0_eq : u 0 = β_sc₀ / c₁ := by dsimp [u]; simp
          have h1 : 1 / Real.sqrt (u (j + 1)) ≤ 1 / Real.sqrt (u 0) :=
            one_div_le_one_div_of_le
              (Real.sqrt_pos.mpr (by rw [hu0_eq]; exact div_pos hβ0_pos hc₁))
              (Real.sqrt_le_sqrt hu0_le)
          have h2 : 0 ≤ 1 / Real.sqrt (u m) := by
            have hm_nn : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg m) hlog2.le
            have hum_pos : 0 < u m := by dsimp [u]; linarith [div_pos hβ0_pos hc₁]
            positivity
          rw [← hu0_eq]; linarith
        have herr_qtr : |βseq k - B (j + 1)| ≤ (1 / 4 : ℝ) * c₁ := by
          calc |βseq k - B (j + 1)|
              ≤ M_err * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) := hprev
            _ ≤ M_err * (1 / Real.sqrt (β_sc₀ / c₁)) :=
                mul_le_mul_of_nonneg_left hinv_j1 hM_nn
            _ = M_err / Real.sqrt (β_sc₀ / c₁) := mul_one_div _ _
            _ ≤ (1 / 4 : ℝ) * c₁ := hcap
        have hBj1_gt : β_sc₀ + faithfulOneLoopShift2 F ≤ B (j + 1) := by
          have h := hB_ge (j + 1)
          have hj_ge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
          have hm1 := mul_le_mul_of_nonneg_right hj_ge1 hshift_pos.le
          linarith
        have hBj1_ge2c : 2 * c₁ ≤ B (j + 1) := by linarith
        have hβk_half : (1 / 2 : ℝ) * B (j + 1) ≤ βseq k := by
          linarith [hBj1_ge2c, (abs_le.mp herr_qtr).1]
        have hhot_half : (1 / 2 : ℝ) * β_sc₀ < W.β_eff := by
          rw [hWeff]; linarith [hBj1_gt, hβk_half, hshift_pos]
        have hhot_uv : β_uv_min < W.β_eff := lt_of_le_of_lt huv hhot_half
        -- Invoke the single-step `FineCubeSingleStepWitness` on `W`!
        obtain ⟨S⟩ := hstep_rg W hhot_uv
        have hdrift_max : |S.β'_eff - (βseq k - faithfulOneLoopShift2 F -
            ((51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2) / βseq k)| ≤
            max C_rem 0 / (βseq k) ^ 2 := by
          rw [← hWeff]
          exact S.hβ_drift.trans
            (div_le_div_of_nonneg_right (le_max_left C_rem 0) (sq_nonneg W.β_eff))
        obtain ⟨hnext_drift, hβ'_nn, hβ'_top⟩ :=
          twoLoop_oneStep_drift_advance_ifcf F hβ0 j m hjm hcap hprev hdrift_max
        set δ_k := A_2 / W.β_eff ^ 2 + A_0 * Real.exp (-α_0 * W.β_eff)
        have hδ_nn : 0 ≤ δ_k := by dsimp [δ_k]; positivity
        obtain ⟨_, _, _, _, W', hW'b, hW'sh, hW'eff, _, _⟩ :=
          dyadicGradedTower_step_from_fineCube_reblock G F r₀ M₀
            ha₀ hκ hB_ban h4_le hhalf_pos hCr_pos.le hBΦ_pos.le
            hρr_nn hρr_lt1 hCr1_nn hρp_nn hρp_lt1 hCp1_nn hCp2_nn
            W hhot_half S.hz_cell hδ_nn hβ'_nn hβ'_top S.hrect_step hrect_cap
            S.Φ_reblock S.hreb_cont S.hreb_gi S.hreb_bd
            S.w_cube S.k_cube S.hw_cont S.hw_gi S.hw_bd S.hk_new hpatch_cap
            S.R'_wrap_h S.R'_wrap_f S.hR'_h_cont S.hR'_f_cont S.hR'_h_ct S.hR'_f_ct
            S.hNf_h S.hNf_f S.hsmall_h S.hsmall_f S.hmayer_h_l1 S.hmayer_f_l1
        let βseq' : ℕ → ℝ := fun n ↦ if n ≤ k then βseq n else S.β'_eff
        let η_next : ℝ := ηseq k + δ_k + 2 * ηseq k * δ_k
        let ηseq' : ℕ → ℝ := fun n ↦ if n ≤ k then ηseq n else η_next
        have hη'0 : ηseq' 0 = 0 := by simp [ηseq', hη0]
        have hη'_k1 : ηseq' (k + 1) = η_next := by
          dsimp [ηseq']; rw [ite_eq_right (by omega)]
        have hβ'_k1 : βseq' (k + 1) = S.β'_eff := by
          dsimp [βseq']; rw [ite_eq_right (by omega)]
        have hη_next_nn : 0 ≤ η_next := by
          dsimp [η_next]; have := hη_nn k le_rfl; positivity
        have hη'_nn : ∀ s ≤ k + 1, 0 ≤ ηseq' s := fun s hs ↦ by
          dsimp [ηseq']
          split_ifs with hle
          · exact hη_nn s hle
          · exact hη_next_nn
        have hhist' : ∀ s < k + 1,
            (1 / 2 : ℝ) * B (m - s) ≤ βseq' s ∧
            ηseq' (s + 1) ≤ ηseq' s +
              (A_2 / (βseq' s) ^ 2 + A_0 * Real.exp (-α_0 * βseq' s)) +
              2 * ηseq' s * (A_2 / (βseq' s) ^ 2 + A_0 * Real.exp (-α_0 * βseq' s)) := by
          intro s hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | hsk
          · have h1 : s ≤ k := hlt.le
            have h2 : s + 1 ≤ k := hlt
            have hs_old := hhist s hlt
            simp only [βseq', ηseq', ite_eq_left h1, ite_eq_left h2]
            exact hs_old
          · rw [hsk]
            have hk_le : k ≤ k := le_rfl
            have hβk : βseq' k = βseq k := by dsimp [βseq']; rw [ite_eq_left hk_le]
            have hηk : ηseq' k = ηseq k := by dsimp [ηseq']; rw [ite_eq_left hk_le]
            have hδ_eq : δ_k = A_2 / (βseq k) ^ 2 + A_0 * Real.exp (-α_0 * βseq k) := by
              dsimp [δ_k]; rw [hWeff]
            rw [hη'_k1, hβk, hηk]
            refine ⟨by rw [hmk]; exact hβk_half, le_of_eq ?_⟩
            dsimp only [η_next]
            rw [hδ_eq]
        have hW'len : W'.sharpnesses.length = k + 1 := by
          rw [hW'sh, List.length_append, hWlen]; rfl
        have hη_cast : η_w * 0 + (ηseq k + δ_k + 2 * ηseq k * δ_k) = ηseq' (k + 1) := by
          rw [hη'_k1]; dsimp [η_next]; ring
        refine ⟨βseq', ηseq', η_w_ceil, _, W', hη_cast, hη'0, hη'_nn, hhist', hW'b.trans hWb,
          hW'len, ?_, le_rfl, ?_⟩
        · rw [hβ'_k1]; exact hW'eff
        · rw [hβ'_k1]; exact hnext_drift
    -- Evaluate `hind m le_rfl`!
    obtain ⟨βseq, ηseq, η_w, η_l, W_m, hηl, hη0, hη_nn, hhist, hWmb, hWmlen, hWmeff, hηw_bd,
      hm_drift⟩ := hind m le_rfl
    subst hηl
    simp only [Nat.sub_self] at hm_drift
    have hcenter_eq : B 0 = β_center := rfl
    rw [hcenter_eq] at hm_drift
    have hm_qtr : |βseq m - β_center| ≤ (1 / 4 : ℝ) * c₁ := by
      have hu0_eq : u 0 = β_sc₀ / c₁ := by dsimp [u]; simp
      have hum_nn : 0 ≤ 1 / Real.sqrt (u m) := by positivity
      calc |βseq m - β_center|
          ≤ M_err * (1 / Real.sqrt (u 0) - 1 / Real.sqrt (u m)) := hm_drift
        _ ≤ M_err * (1 / Real.sqrt (β_sc₀ / c₁)) :=
            mul_le_mul_of_nonneg_left (by rw [← hu0_eq]; linarith) hM_nn
        _ = M_err / Real.sqrt (β_sc₀ / c₁) := mul_one_div _ _
        _ ≤ (1 / 4 : ℝ) * c₁ := hcap
    have hlo_m : β_center - (1 / 2 : ℝ) * c₁ ≤ W_m.β_eff := by
      linarith [(abs_le.mp hm_qtr).1, hc₁]
    have hhi_m : W_m.β_eff ≤ β_center + (1 / 2 : ℝ) * c₁ := by
      linarith [(abs_le.mp hm_qtr).2, hc₁]
    -- Bound `ηseq m ≤ 1 / 5120` via `IFCF2a` + `IFCF2b` + `hl1_cap`!
    let δseq : ℕ → ℝ := fun s ↦ A_2 / (βseq s) ^ 2 + A_0 * Real.exp (-α_0 * βseq s)
    have hδ_nn_all : ∀ s < m, 0 ≤ δseq s := fun s _ ↦ by dsimp [δseq]; positivity
    have hsum_δ_le : (∑ s ∈ Finset.range m, δseq s) ≤ 1 / 12000 :=
      (twoLoop_schedule_tube_sum_invSq_and_exp_le F hβ0 hα hA2 hA0 m βseq
        (fun s hs ↦ (hhist s hs).1)).trans hl1_cap
    have hηm_le : ηseq m ≤ 1 / 5120 :=
      (nonlinear_l1_step_gronwall_le ηseq δseq m hη0 hδ_nn_all
        (fun s hs ↦ (hhist s hs).2)).2.2 hsum_δ_le
    -- Extract `j = 0` (`2 ^ 0 * M₀ = M₀`) and re-window into `[β_center - c₁/2, β_center + c₁/2]`.
    let T₀ : GeneralRangeCoupledExitTheory G d F r₀ B_Φ (2 ^ 0 * M₀) := W_m.level 0
    have hT₀_gr : GradedBudgetExitTube G F r₀ B_Φ
        (β_center - (1 / 2 : ℝ) * c₁) (β_center + (1 / 2 : ℝ) * c₁)
        C_rect η_w (ηseq m) T₀ :=
      { hr₀ := (W_m.htube 0).hr₀
        hBΦ_nn := (W_m.htube 0).hBΦ_nn
        hηw_nn := (W_m.htube 0).hηw_nn
        hηl1_nn := (W_m.htube 0).hηl1_nn
        hβ_lo := (W_m.heff_eq 0).symm ▸ hlo_m
        hβ_hi := (W_m.heff_eq 0).symm ▸ hhi_m
        hrect_bd := (W_m.htube 0).hrect_bd
        hΦ_bd := (W_m.htube 0).hΦ_bd
        hRw_h_bd := (W_m.htube 0).hRw_h_bd
        hRw_f_bd := (W_m.htube 0).hRw_f_bd
        hElf_h_l1 := (W_m.htube 0).hElf_h_l1
        hElf_f_l1 := (W_m.htube 0).hElf_f_l1 }
    have hpow0 : 2 ^ 0 * M₀ = M₀ := one_mul M₀
    have hcast_gr : ∀ {L : ℕ} [NeZero L] (hL : L = M₀)
        (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ L),
        T.β_bare = B m →
        T.sharpnesses.length = m →
        GradedBudgetExitTube G F r₀ B_Φ
          (β_center - (1 / 2 : ℝ) * c₁) (β_center + (1 / 2 : ℝ) * c₁)
          C_rect η_w (ηseq m) T →
        ∃ T_m : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
          T_m.β_bare = B m ∧
          T_m.sharpnesses.length = m ∧
          GradedBudgetExitTube G F r₀ B_Φ
            (β_center - (1 / 2 : ℝ) * c₁) (β_center + (1 / 2 : ℝ) * c₁)
            C_rect η_w (ηseq m) T_m := by
      intro L _ hL T hb hlen hgr
      subst hL
      exact ⟨T, hb, hlen, hgr⟩
    obtain ⟨T_m, hTmb, hTmlen, hTm_gr⟩ := hcast_gr hpow0 T₀
      ((W_m.hbare_eq 0).trans hWmb)
      (by rw [W_m.hsharp_eq 0, hWmlen])
      hT₀_gr
    exact ⟨T_m, η_w, ηseq m, hTmb, hTmlen, hηw_bd, hηm_le, hTm_gr⟩
  exact ⟨fun m ↦ (hex_m m).choose,
    fun m ↦ (hex_m m).choose_spec.choose,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.1,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.2.1,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.2.2.1,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.2.2.2.1,
    fun m ↦ (hex_m m).choose_spec.choose_spec.choose_spec.2.2.2.2⟩

end IFCF3

/-! ## Section 4 (`IFCF4`): Single-Step `FineCubeSite4D` RG + Exit-Window Gap → `Form B` -/

section IFCF4

/-- **`IFCF4a` (`faithful_twoLoop_formB_of_singleStep_fineCube_rg`):**
    Complete Layer-1A synthesis on any simply connected compact group `[SimplyConnectedSpace G_sc]`
    and `F_sc : FaithfulGaugeCarrier G_sc d_sc` (`Spin(4k)` reducible Dirac included, contrasted
    with `¬ SimplyConnectedSpace (SONGroup 3)`):
    reduces the **entire `Layer1UnbContract.formB_faithful` conclusion** + `8 ≤ (M₀ : ℝ) * m_gap`
    (`free_defect.txt` cold-box floor) + `UnboundedCold` for `swapDefect4D` and `cubicDefect` to:
    1. A single-step curved `FineCubeSite4D` RG step law (`FineCubeSingleStepWitness`) above
       `β_uv_min`, and
    2. An exit-window `[β_center - c₁ / 2, β_center + c₁ / 2]` `dressedCutMidBoltzmann4D` Poincaré
       gap `γ₀ > 0` at one exit coupling `β_sc₀ ≥ β_min`! -/
theorem faithful_twoLoop_formB_of_singleStep_fineCube_rg
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {δ a₀ B_Φ C_rect κ B_banach m_gap : ℝ}
    {ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 β_uv_min : ℝ}
    (ha₀ : 0 < a₀) (hκ : 0 < κ) (hB_ban : 0 ≤ B_banach) (hm_gap : 0 < m_gap)
    (hBΦ_pos : 0 < B_Φ) (hCr_pos : 0 < C_rect)
    (hρr_nn : 0 ≤ ρ_r) (hρr_lt1 : ρ_r < 1) (hCr1_nn : 0 ≤ C_r1)
    (hρp_nn : 0 ≤ ρ_p) (hρp_lt1 : ρ_p < 1) (hCp1_nn : 0 ≤ C_p1) (hCp2_nn : 0 ≤ C_p2)
    (hα : 0 < α_0) (hA2 : 0 ≤ A_2) (hA0 : 0 ≤ A_0)
    (hstep_rg : ∀ (M₀ : ℕ) [NeZero M₀],
      8 * r₀ ≤ M₀ →
      4 ≤ (κ / 2) * (M₀ : ℝ) →
      ∀ {β_top η_w η_l1 : ℝ}
        (W : DyadicGradedTower G_sc d_sc F_sc r₀ B_Φ 0 β_top C_rect η_w η_l1 M₀),
        β_uv_min < W.β_eff →
        Nonempty (FineCubeSingleStepWitness G_sc F_sc r₀ M₀ δ a₀ B_Φ 0 β_top C_rect η_w η_l1
          κ B_banach ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 W))
    (hexit_poinc : ∀ β_min : ℝ, 2 * faithfulOneLoopSlope F_sc ≤ β_min →
      ∃ (β_sc₀ γ₀ : ℝ),
        β_min ≤ β_sc₀ ∧
        0 < γ₀ ∧
        ∀ (M₀ : ℕ) [NeZero M₀], 8 * r₀ ≤ M₀ →
          ∀ {β_eff c_rect : ℝ},
            faithfulTwoLoopTargetCenter F_sc β_sc₀ - (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc ≤
              β_eff →
            β_eff ≤
              faithfulTwoLoopTargetCenter F_sc β_sc₀ + (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc →
            |c_rect| ≤ C_rect →
            ∀ {Φ : (PatchLinkIdx r₀ → G_sc) → ℝ},
              Continuous Φ → IsPatchGaugeInvariant Φ → (∀ p, |Φ p| ≤ B_Φ) →
              (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
                ∀ {f : (Link4D (boxHalf4D M₀) → G_sc) → ℝ} {Kf : ℝ},
                  Measure.Obs f Kf → IsGaugeInvariantObs f →
                  γ₀ * gibbsVar (probHaar G_sc)
                      (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                        β_eff c_rect Φ τ u) f ≤
                    heatBathDirichlet (probHaar G_sc)
                      (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                        β_eff c_rect Φ τ u) f) ∧
              (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
                ∀ {f : (Link4D (boxFull4D M₀) → G_sc) → ℝ} {Kf : ℝ},
                  Measure.Obs f Kf → IsGaugeInvariantObs f →
                  γ₀ * gibbsVar (probHaar G_sc)
                      (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                        β_eff c_rect Φ τ u) f ≤
                    heatBathDirichlet (probHaar G_sc)
                      (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                        β_eff c_rect Φ τ u) f)) :
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    ∃ (ℓ_conf : ℝ) (_ : 0 < ℓ_conf) (M₀ : ℕ) (_ : NeZero M₀)
      (β_sc₀ : ℝ) (δβ_sc : ℕ → ℝ),
      8 ≤ (M₀ : ℝ) * m_gap ∧
      6 * oscillatorRenyi2Mode ((M₀ : ℝ) * m_gap) < 1 / 80 ∧
      2 * faithfulOneLoopSlope F_sc ≤ β_sc₀ ∧
      (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m) ∧
      Tendsto δβ_sc atTop (𝓝 0) ∧
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
          (dyadicConfBase M₀ m) ≤ 1 / 80 ∧
        cubicDefect G_sc F_sc.rep
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
          (8 * dyadicConfBase M₀ m) ≤ 1 / 120) ∧
      UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
      UnboundedCold (cubicDefect G_sc F_sc.rep) := by
  have hnot_so3 : ¬ SimplyConnectedSpace (SONGroup 3) :=
    so3_not_simplyConnectedSpace_and_guard_refusal.1
  have hc₁ : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  obtain ⟨β_min, hβmin_ge, hcaps⟩ :=
    exists_twoLoop_exitCoupling_for_drift_and_caps F_sc
      (C_r1 := C_r1) (C_p1 := C_p1) (C_rem := C_rem) (β_uv_min := β_uv_min)
      hBΦ_pos hCr_pos hρr_lt1 hρp_lt1 hCp2_nn hα hA2 hA0
  obtain ⟨β_sc₀, γ₀, hβ_ge, hγ₀, hwin_poinc⟩ := hexit_poinc β_min hβmin_ge
  obtain ⟨hβ0, huv, hcap, hrect_cap, hpatch_cap, hl1_cap⟩ := hcaps hβ_ge
  set β_floor := faithfulTwoLoopTargetCenter F_sc β_sc₀ - (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc
  set β_target := faithfulTwoLoopTargetCenter F_sc β_sc₀ + (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc
  have hβ_max_nn : 0 ≤ max (|β_floor|) (|β_target|) := le_trans (abs_nonneg _) (le_max_left _ _)
  obtain ⟨M_min, h8r_min, _, hscale_min⟩ :=
    exists_exitSide_for_generalRange_heatBath_gap d_sc r₀ hr₀ hBΦ_pos.le hβ_max_nn hCr_pos.le hγ₀
  obtain ⟨M_wrap, hMw_pos, h4_Mw, hwrap_cap⟩ :=
    exists_dyadic_wrapping_side_threshold hκ hB_ban (by norm_num : (0 : ℝ) < 1 / 2560)
  obtain ⟨hMc_pos, hcorr_all⟩ := dyadicConfBase_mul_mass_ge_eight_of_corrFloor hm_gap
  let M_corr : ℕ := max 1 (Nat.ceil (8 / m_gap))
  let M₀ : ℕ := max M_corr (max M_min M_wrap)
  have hM₀_ge_corr : M_corr ≤ M₀ := le_max_left _ _
  have hM₀_ge_min : M_min ≤ M₀ := le_trans (le_max_left M_min M_wrap) (le_max_right _ _)
  have hM₀_ge_wrap : M_wrap ≤ M₀ := le_trans (le_max_right M_min M_wrap) (le_max_right _ _)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hMc_pos hM₀_ge_corr
  have : NeZero M₀ := ⟨hM₀_pos.ne'⟩
  have h8r_M₀ : 8 * r₀ ≤ M₀ := h8r_min.trans hM₀_ge_min
  have h4_M₀ : 4 ≤ (κ / 2) * (M₀ : ℝ) := by
    have hm : (M_wrap : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge_wrap
    exact h4_Mw.trans (mul_le_mul_of_nonneg_left hm (half_pos hκ).le)
  obtain ⟨h8_mass, _, hmode_cold⟩ := hcorr_all hM₀_ge_corr
  have hηw_M₀ : 8 * (M₀ : ℝ) ^ 4 * B_banach * Real.exp (-(κ / 2) * (M₀ : ℝ)) ≤ 1 / 2560 := by
    have h0 := (hwrap_cap M₀ hM₀_ge_wrap 0).1
    have hcard_gen : ∀ (L : ℕ) [NeZero L],
        (Fintype.card (Site4D (boxHalf4D L)) : ℝ) = 8 * (L : ℝ) ^ 4 := by
      intro L _
      have hpi : Fintype.card (Site4D (boxHalf4D L)) =
          ∏ μ : Fin 4, Fintype.card (ZMod (boxHalf4D L μ)) := Fintype.card_pi
      rw [hpi, Fin.prod_univ_four]
      have c0 : Fintype.card (ZMod (boxHalf4D L 0)) = L := ZMod.card L
      have c1 : Fintype.card (ZMod (boxHalf4D L 1)) = 2 * L := ZMod.card (2 * L)
      have c2 : Fintype.card (ZMod (boxHalf4D L 2)) = 2 * L := ZMod.card (2 * L)
      have c3 : Fintype.card (ZMod (boxHalf4D L 3)) = 2 * L := ZMod.card (2 * L)
      rw [c0, c1, c2, c3]; push_cast; ring
    have hcard_M₀ : (Fintype.card (Site4D (boxHalf4D (2 ^ 0 * M₀))) : ℝ) =
        8 * ((2 ^ 0 * M₀ : ℕ) : ℝ) ^ 4 := hcard_gen (2 ^ 0 * M₀)
    have hpow0_r : ((2 ^ 0 * M₀ : ℕ) : ℝ) = (M₀ : ℝ) := by simp
    rwa [hcard_M₀, hpow0_r] at h0
  obtain ⟨T_exit, η_w, η_l1, hTbare, hTlen, hηw_bd, hηl1_bd, hT_gr⟩ :=
    iterated_fineCube_twoLoop_exit_from_bareWilson G_sc F_sc r₀ M₀ hr₀
      ha₀ hκ hB_ban h4_M₀ hBΦ_pos hCr_pos hρr_nn hρr_lt1 hCr1_nn
      hρp_nn hρp_lt1 hCp1_nn hCp2_nn hα hA2 hA0
      hβ0 huv hcap hrect_cap hpatch_cap hl1_cap (hstep_rg M₀ h8r_M₀ h4_M₀)
  have hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ (fun _ : ℕ ↦ (0 : ℝ)) m :=
    fun _ ↦ by linarith
  have hδ_zero : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hasymp := faithfulTwoLoopBetaSchedule_subseq_asymptotics F_sc
    (hℓ := zero_lt_one) hM₀_pos hβ0 hδ_lo hδ_zero strictMono_id
  have hsched_pos : ∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m :=
    hasymp.2.1
  have hsched_top : Tendsto (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0)) atTop atTop :=
    hasymp.2.2.1
  have hrung : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m) (dyadicConfBase M₀ m) ≤ 1 / 80 ∧
      cubicDefect G_sc F_sc.rep
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m)
        (8 * dyadicConfBase M₀ m) ≤ 1 / 120 := fun m ↦ by
    have hTm_exit : InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_target C_rect
        (T_exit m) :=
      (bareWilson_and_gradedBudget_to_exitTube G_sc F_sc r₀ hr₀).2 M₀ (T_exit m)
        (hT_gr m) ((hηw_bd m).trans hηw_M₀) (hηl1_bd m)
    have hβ_abs : |(T_exit m).β_eff| ≤ max (|β_floor|) (|β_target|) := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : -|β_floor| ≤ β_floor := neg_abs_le β_floor
        have h2 : |β_floor| ≤ max (|β_floor|) (|β_target|) := le_max_left _ _
        linarith [hTm_exit.hβ_lo]
      · have h1 : β_target ≤ |β_target| := le_abs_self β_target
        have h2 : |β_target| ≤ max (|β_floor|) (|β_target|) := le_max_right _ _
        linarith [hTm_exit.hβ_hi]
    obtain ⟨hlen_m, hgap_m⟩ := hscale_min hM₀_ge_min hβ_abs hTm_exit.hrect_bd
    obtain ⟨hpoinc_h, hpoinc_f⟩ := hwin_poinc M₀ h8r_M₀ hTm_exit.hβ_lo hTm_exit.hβ_hi
      hTm_exit.hrect_bd (T_exit m).hΦ_cont (T_exit m).hΦ_gi hTm_exit.hΦ_bd
    have htd_cold := generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap
      G_sc F_sc r₀ M₀ (T_exit m) hTm_exit hγ₀.le hlen_m hgap_m hpoinc_h hpoinc_f
    have hdm_pos : 0 < dyadicConfBase M₀ m := dyadicConfBase_pos hM₀_pos m
    have hside_eq : 2 ^ (T_exit m).sharpnesses.length * M₀ = dyadicConfBase M₀ m := by
      rw [hTlen m]; rfl
    have : NeZero (2 ^ (T_exit m).sharpnesses.length * M₀) :=
      ⟨Nat.pos_iff_ne_zero.mp (by rw [hside_eq]; exact hdm_pos)⟩
    have htd_eq : GradedBridgeReduction4D.theoryDefect G_sc (T_exit m).sideTheory M₀ =
        swapDefect4D G_sc F_sc.wilsonPlaq
          (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m) (dyadicConfBase M₀ m) := by
      rw [(T_exit m).hpush,
        GradedBridgeReduction4D.theoryDefect_blockAlong G_sc F_sc.continuous_wilsonPlaq
          (T_exit m).sharpnesses _ M₀,
        GradedBridgeReduction4D.theoryDefect_wilsonTheory G_sc F_sc.continuous_wilsonPlaq
          (T_exit m).hβ_bare (2 ^ (T_exit m).sharpnesses.length * M₀),
        hTbare m, hside_eq]
    have hbridge : swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m) (dyadicConfBase M₀ m) ≤ 1 / 80 :=
      htd_eq ▸ htd_cold
    have hcub := (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G_sc F_sc.rep
      (hsched_pos m).le hdm_pos hbridge).1
    exact ⟨hbridge, hcub⟩
  have hunb_swap : UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
    intro B_min
    obtain ⟨m₁, hm₁⟩ := (hsched_top.eventually_ge_atTop B_min).exists
    exact ⟨faithfulTwoLoopBetaSchedule F_sc β_sc₀ (fun _ ↦ 0) m₁, hm₁,
      dyadicConfBase M₀ m₁, dyadicConfBase_pos hM₀_pos m₁, (hrung m₁).1⟩
  have hunb_cub : UnboundedCold (cubicDefect G_sc F_sc.rep) :=
    (unboundedCold_cubicDefect_iff_swapDefect4D G_sc F_sc.rep).mpr hunb_swap
  exact ⟨hnot_so3, 1, zero_lt_one, M₀, inferInstance, β_sc₀, fun _ ↦ 0,
    h8_mass, hmode_cold, hβ0, hδ_lo, hδ_zero, hrung, hunb_swap, hunb_cub⟩

end IFCF4

end

end Aperanton.IteratedFineCubeScheduleAndColdBoxFloor4D
