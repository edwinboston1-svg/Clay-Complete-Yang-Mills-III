/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SimultaneousHarmonicControlOfWilsonShellsThroughTheTwentyFourthRoot4D
import Aperanton.TheLimitingHarmonicSeriesOfWilsonShellLosses4D

/-!
# A uniform bound for the positive relative losses up to the twenty-fourth root

Compare the entire vector of losses with the fixed harmonic series.
At radius s and comparison radius t, the absolute error in the scaled
energy is at most a constant times (s/t)⁴. Summing these errors as
a geometric progression costs at most 16/15 times the last bound.
No logarithmic factor appears.

Apply the estimate to the same sparse event at every radius of the
row. Separate the change in the running multipliers and bound it
using the faithful two-loop schedule.

-/

namespace Aperanton.UniformWilsonLossesUpToTheTwentyFourthRoot4D

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (charge amount amount_anti prob_nn raw_nonneg raw raw_excision)
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
  (loss prob product_loss_le least_loss running_nonneg running_zero)
open Aperanton.OscillatingCorrectionsAndTheWilsonShellSum4D (positive_part)
open Aperanton.SummableDyadicErrorForCentralHarmonicEvaluations4D (base)
open Aperanton.TheSquaredHarmonicKernelAtSuccessiveWilsonRadii4D
open Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D (kernelEnergy)
open Aperanton.SimultaneousHarmonicControlOfWilsonShellsThroughTheTwentyFourthRoot4D
  (price24 price24_nn simultaneous)
open Aperanton.TheLimitingHarmonicSeriesOfWilsonShellLosses4D
  (profile series value series_nn series_summable comparison_loss multiplier observed
    cost_of_multiplier value_limit)
open Aperanton.SU2StapledNormalizer4D (chi)

open Aperanton.SparseWilsonCubeCorrelators4D (slope slope_pos)
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D (F₂)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
  (eventually_faithfulTwoLoopStep_pos tendsto_faithfulTwoLoopStep)
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (factor factor_nonneg loss_eq halfSide half_side linear_cap cont)
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
  (row target_open targetSet schedule_lower cubeSource cube_continuous cube_bounded)
open Aperanton.TheIntegerMarginInTheSparseWilsonAnnulusCap4D (all_radii)
open Aperanton.TheUniformSumAlongTheSparseTwoLoopWilsonSchedule4D (single crude crude_nonneg extra)

set_option autoImplicit false
noncomputable section


def price := price24 + 4

theorem price_pos : 0 < price := by unfold price; linarith only [price24_nn]

def rate := 257 * price / floorValue

theorem rate_pos : 0 < rate :=
  div_pos (mul_pos (by norm_num) price_pos) floorValue_pos

variable {M m t k n : ℕ} [NeZero M] {β : ℝ}
variable {E : Set (Link4D (cube4 M) → SU2Group)}

theorem event_error {s : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hs₀ : 0 < s) (hst : s ≤ t)
    (hM : 16 * t ^ 4 ≤ M) (hb : (t : ℝ) ^ 24 ≤ β)
    (hE : IsOpen E) (hp : 0 < prob chi β E) (hq : β ^ 3 * prob chi β Eᶜ ≤ 1) :
    ((s : ℝ) ^ 4 * (t : ℝ) ^ 4) * |β ^ 2 * amount β E s - kernelEnergy s| ≤ price := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  let w := (s : ℝ) ^ 4 * (t : ℝ) ^ 4
  have hu : w ≤ β := by
    have h : (s : ℝ) ^ 4 ≤ (t : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hst) _
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (t : ℝ) ^ 4)).trans
      ((show (t : ℝ) ^ 4 * t ^ 4 = (t : ℝ) ^ 8 by ring).trans_le
        ((pow_le_pow_right₀ ht' (by decide : 8 ≤ 24)).trans hb))
  have hw' : 0 ≤ w := by unfold w; positivity
  let a := raw β (Set.univ : Set (Link4D (cube4 M) → SU2Group)) s
  have hx : |amount β E s - a| ≤ 4 * prob chi β Eᶜ := by
    rw [abs_sub_comm]
    exact raw_excision β hE hp hs₀
  have hd := mul_le_mul_of_nonneg_left hx (mul_nonneg hw' (sq_nonneg β))
  have ha := mul_le_mul_of_nonneg_right hu
    (mul_nonneg (sq_nonneg β) (prob_nn β Eᶜ))
  have hk : w * |β ^ 2 * a - kernelEnergy s| ≤ price24 :=
    simultaneous he hm hs₀ hst (le_trans (by
      have h : 4 * t ^ 2 ≤ t ^ 4 :=
        (Nat.mul_le_mul_right (t ^ 2) (show 2 ^ 2 ≤ t ^ 2 from Nat.pow_le_pow_left ht 2)).trans_eq
          (by ring)
      omega) hM) hb
  have hs := abs_sub_le (β ^ 2 * amount β E s) (β ^ 2 * a) (kernelEnergy s)
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg β)] at hs
  have hw := mul_le_mul_of_nonneg_left hs hw'
  change w * _ ≤ price24 + 4
  linarith only [hd,ha,hq,hk,hw]

theorem scaled_error {s : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hs₀ : 0 < s) (hst : s ≤ t)
    (hM : 16 * t ^ 4 ≤ M) (hb : (t : ℝ) ^ 24 ≤ β)
    (hE : IsOpen E) (hp : 0 < prob chi β E) (hq : β ^ 3 * prob chi β Eᶜ ≤ 1) :
    |(s : ℝ) ^ 8 * β ^ 2 * amount β E s - scaled s| ≤ price * (s / (t : ℝ)) ^ 4 := by
  have h := event_error he hm ht hs₀ hst hM hb hE hp hq
  unfold scaled
  rw [mul_assoc ((s : ℝ) ^ 8),←mul_sub,abs_mul,abs_of_nonneg
    (pow_nonneg (Nat.cast_nonneg _) 8),div_pow,←mul_div_assoc,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (s : ℝ) ^ 4))
  exact le_of_eq (by ring)

theorem term_error (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hM : 16 * t ^ 4 ≤ M) (hb : (t : ℝ) ^ 24 ≤ β)
    (hE : IsOpen E) (hp : 0 < prob chi β E) (hq : β ^ 3 * prob chi β Eᶜ ≤ 1)
    (c : ℕ → ℝ) (hk : 2 ^ (k + 1) ≤ t) :
    |observed β E c k - series k| ≤
      |c k - 256| + rate * (2 ^ (k+1) / (t : ℝ)) ^ 4 := by
  have hy : 0 ≤ amount β E (2 * 2 ^ k) := mul_nonneg hp.le (raw_nonneg β hE.measurableSet _)
  have hx : amount β E (2 * 2 ^ k) ≤ amount β E (2 ^ k) :=
    amount_anti β hE.measurableSet (by omega)
  have h (i : ℕ) (hi : i ≤ k+1) :
      |(↑(2 ^ i : ℕ) : ℝ) ^ 8 * β ^ 2 * amount β E (2 ^ i) - profile i| ≤
        price * (2 ^ (k+1) / (t : ℝ)) ^ 4 := by
    have h₀ : (2 : ℕ) ^ i ≤ 2 ^ (k+1) := Nat.pow_le_pow_right (by decide) hi
    refine (scaled_error he hm ht (by positivity : (0 : ℕ) < 2 ^ i)
      (h₀.trans hk) hM hb hE hp hq).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) _) price_pos.le
    exact_mod_cast h₀
  have h₁ := h k (Nat.le_succ _)
  have h₂ := h (k + 1) le_rfl
  rw [pow_succ' (2 : ℕ),
    show (↑(2 * 2 ^ k : ℕ) : ℝ) ^ 8 * β ^ 2 =
      256 * ((↑(2 ^ k : ℕ) : ℝ) ^ 8 * β ^ 2) by push_cast; ring] at h₂
  have hh := comparison_loss hy hx (by positivity :
    0 ≤ (↑(2 ^ k : ℕ) : ℝ) ^ 8 * β ^ 2) h₁ h₂
  refine (abs_sub_le _ _ _).trans (add_le_add (multiplier hy hx (c k) 256) ?_)
  exact hh.trans_eq (by unfold rate; ring)

theorem fourth_sum (n t : ℕ) :
    ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (k+1) / t) ^ 4 ≤ (16/15) * (2 ^ n / (t : ℝ)) ^ 4 := by
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; positivity
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine (add_le_add ih le_rfl).trans_eq ?_
    rw [pow_succ (2 : ℝ) n]
    ring

def cost := rate * (16 / 15)

theorem cost_pos : 0 < cost := mul_pos rate_pos (by norm_num)

theorem total_error (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hM : 16 * t ^ 4 ≤ M) (hb : (t : ℝ) ^ 24 ≤ β)
    (hE : IsOpen E) (hp : 0 < prob chi β E) (hq : β ^ 3 * prob chi β Eᶜ ≤ 1)
    (c : ℕ → ℝ) (hn : 2 ^ n ≤ t) :
    ∑ k ∈ Finset.range n, |observed β E c k - series k| ≤
      (∑ k ∈ Finset.range n, |c k - 256|) + cost * (2 ^ n / (t : ℝ)) ^ 4 := by
  refine (Finset.sum_le_sum (s := Finset.range n) (fun k hk ↦
    term_error he hm ht hM hb hE hp hq c (k := k)
      ((Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hk)).trans hn))).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,cost,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (fourth_sum _ _) rate_pos.le)

variable {b : ℕ → ℝ} {A ε : ℝ} {j i : ℕ}

theorem margin (M : ℕ) [NeZero M] (hj : 1 ≤ j) (hA : 16 * A ≤ j)
    (hb : b j ≤ A * (j + 1 : ℝ)) (hn : 2 ^ n ≤ t) (ht : (t : ℝ) ^ 24 ≤ b j) :
    2 ≤ halfSide M j ∧ 16 * t ^ 4 ≤ 2 * halfSide M j ∧ 2 * n ≤ j := by
  have hd := half_side M j
  have ht₀ : (1 : ℝ) ≤ t :=
    by exact_mod_cast (Nat.one_le_pow _ _ (by decide : 1 ≤ 2)).trans hn
  have hx : 16 * (t : ℝ) ^ 4 ≤ j * (j + 1 : ℝ) := by
    have h := (pow_le_pow_right₀ ht₀ (by decide : 4 ≤ 24)).trans (ht.trans hb)
    linarith only [h,mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ j + 1)]
  have hh : (1 : ℝ) ≤ j := by exact_mod_cast hj
  refine ⟨?_,?_,?_⟩
  · have h : 2 ≤ (halfSide M j : ℝ) := by
      push_cast at hd
      nlinarith only [hd,hh]
    exact_mod_cast h
  · have h : 16 * (t : ℝ) ^ 4 ≤ ↑(2 * halfSide M j : ℕ) := by
      linarith only [hd,hx,Nat.cast_nonneg (α := ℝ) j]
    exact_mod_cast h
  · have h₁ : 2 * (t : ℝ) ≤ j := by
      by_contra! h
      have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg j (α := ℝ)) h.le 2
      have h₃ := pow_le_pow_right₀ ht₀ (by decide : 2 ≤ 4)
      nlinarith only [hx,hh,h₂,h₃]
    have h₂ : 2 * t ≤ j := by exact_mod_cast h₁
    exact (Nat.mul_le_mul_left 2 ((Nat.lt_two_pow_self (n := n)).le.trans hn)).trans h₂

theorem vector_bound (M : ℕ) [NeZero M] (he : 0 < ε)
    (hl : ∀ m : ℕ, slope F₂ * (m + 1 : ℝ) ≤ b m)
    (hu : ∀ m : ℕ, b m ≤ A * (m + 1 : ℝ))
    (hi : ∀ m ≥ i, b m ≤ b (m + 1) ∧ b (m + 1) - b m ≤ 2 * slope F₂) :
    ∀ᶠ j : ℕ in atTop, ∀ R n t : ℕ, 2 ≤ t → 2 ^ n ≤ t → (t : ℝ) ^ 24 ≤ b j →
      ∑ k ∈ Finset.range n, |loss (row M ε b j R) k - series k| ≤
        2048 * A / t + cost * (2 ^ n / (t : ℝ)) ^ 4 := by
  have hp (m) : 0 < b m := (mul_pos (slope_pos F₂) (by positivity)).trans_le (hl m)
  filter_upwards [all_radii M he,eventually_ge_atTop (2 * i),eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16 * A))]
      with j hE hj hj' hA
  intro R n t ht hn hb
  have hv : slope F₂ * j ≤ b j :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (slope_pos F₂).le).trans (hl j)
  obtain ⟨h₁,h₂⟩ := hE _ hv R
  obtain ⟨hm,hM,hj₂⟩ := margin M hj' hA (hu j) hn hb
  have hh := total_error rfl hm ht hM hb (target_open M ε j R) h₁ h₂ (factor b j) hn
  have h (k : ℕ) (hk : k ∈ Finset.range n) : |factor b j k - 256| ≤ 2048 / ((j : ℝ) + 1) :=
    cost_of_multiplier hl hi (show n + i ≤ j by omega) (by omega) (Finset.mem_range.mp hk)
  have hc : ∑ k ∈ Finset.range n, |factor b j k - 256| ≤ 2048 * A / t := by
    refine (Finset.sum_le_sum h).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h₀ : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    have ht₂ := (pow_le_pow_right₀ h₀ (by decide : 2 ≤ 24)).trans (hb.trans (hu j))
    have hnt : n ≤ t := (Nat.lt_two_pow_self (n := n)).le.trans hn
    linarith only [ht₂,mul_le_mul_of_nonneg_right
      (show (n : ℝ) ≤ t by exact_mod_cast hnt) (Nat.cast_nonneg t)]
  refine le_trans (le_of_eq ?_) (hh.trans (add_le_add hc le_rfl))
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (fun a ↦ |a - series k|) (loss_eq M ε hp j R k h₁)

theorem schedule_bound (M : ℕ) [NeZero M] (he : 0 < ε)
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {u : ℕ → ℝ} (hu : ∀ i, -faithfulOneLoopSlope F₂ ≤ u i)
    (ht : Tendsto u atTop (𝓝 0)) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ u
    ∃ C : ℝ, ∀ᶠ j : ℕ in atTop, ∀ R n t : ℕ, 2 ≤ t → 2 ^ n ≤ t → (t : ℝ) ^ 24 ≤ b j →
      ∑ k ∈ Finset.range n, |loss (row M ε b j R) k - series k| ≤
        C / t + cost * (2 ^ n / (t : ℝ)) ^ 4 := by
  intro b
  obtain ⟨A,_,hcap⟩ := linear_cap hb hu ht
  have h : ∀ᶠ m : ℕ in atTop, b m ≤ b (m + 1) ∧ b (m + 1) - b m ≤ 2 * slope F₂ := by
    have hh := tendsto_faithfulTwoLoopStep F₂ hb ht
    have hl : faithfulOneLoopSlope F₂ * Real.log 2 < 2 * slope F₂ :=
      show slope F₂ < 2 * slope F₂ by linarith only [slope_pos F₂]
    filter_upwards [eventually_faithfulTwoLoopStep_pos F₂ hb ht,
      hh.eventually (gt_mem_nhds hl)] with m hm h'
    exact ⟨(sub_pos.mp hm).le,h'.le⟩
  obtain ⟨i,hi⟩ := eventually_atTop.mp h
  exact ⟨_,vector_bound M he (schedule_lower hb hu) hcap hi⟩


theorem uniform_sum (M : ℕ) [NeZero M] (he : 0 < ε)
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {u : ℕ → ℝ} (hu : ∀ i, -faithfulOneLoopSlope F₂ ≤ u i)
    (ht : Tendsto u atTop (𝓝 0)) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ u
    ∃ K : ℝ, ∀ j R n : ℕ, ((2 : ℝ) ^ n) ^ 24 ≤ b j →
      ∑ k ∈ Finset.range n, loss (row M ε b j R) k ≤ K := by
  intro b
  obtain ⟨C,hC⟩ := schedule_bound M he hb hu ht
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hC
  obtain ⟨A,hA,hcap⟩ := linear_cap hb hu ht
  let K := |value| + (|C| + cost)
  refine ⟨max K (A * (J + 1 : ℝ) * crude A),fun j R n hn ↦ ?_⟩
  rcases le_or_gt J j with hj|hj
  · refine le_trans ?_ (le_max_left _ _)
    by_cases hn₀ : n = 0
    · rw [hn₀,Finset.range_zero,Finset.sum_empty]
      have hc := cost_pos
      unfold K
      positivity
    have hn' : 2 ≤ (2 : ℕ) ^ n :=
      (le_of_eq (pow_one (2 : ℕ)).symm).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    have h := hJ j hj R n (2 ^ n) hn' le_rfl (by simpa using hn)
    push_cast at h
    rw [div_self (by positivity),one_pow,mul_one] at h
    have h₀ : C / (2 : ℝ) ^ n ≤ |C| :=
      (div_le_div_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ 2 ^ n)).trans
        (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num)))
    have h₁ : ∑ k ∈ Finset.range n, series k ≤ |value| :=
      (series_summable.sum_le_tsum _ (fun k _ ↦ series_nn k)).trans (le_abs_self _)
    have h₂ := (Finset.abs_sum_le_sum_abs _ _).trans h
    rw [Finset.sum_sub_distrib] at h₂
    unfold K
    linarith only [h₀,h₁,(abs_le.mp h₂).2]
  have h₀ : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h₁ : (n : ℝ) ≤ A * (J + 1 : ℝ) :=
    h₀.trans ((le_self_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (by decide : 24 ≠ 0)).trans ((hn.trans (hcap j)).trans
        (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr hj.le) le_rfl)
          (zero_le_one.trans hA))))
  have hd := Finset.sum_le_sum (s := Finset.range n)
    (fun k _ ↦ single M ε hA (schedule_lower hb hu) hcap j R k)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hd
  exact (hd.trans (mul_le_mul_of_nonneg_right h₁ (crude_nonneg _))).trans (le_max_right _ _)

theorem uniform_product (M : ℕ) [NeZero M] (he : 0 < ε)
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {u : ℕ → ℝ} (hu : ∀ i, -faithfulOneLoopSlope F₂ ≤ u i)
    (ht : Tendsto u atTop (𝓝 0)) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ u
    ∃ K : ℝ, ∀ j R n : ℕ, ((2 : ℝ) ^ n) ^ 24 ≤ b j →
      (∏ k ∈ Finset.range n, (1 + loss (row M ε b j R) k)) ≤ K ∧
      ∀ k < n, row M ε b j R (k + 1) ≤
        (1 + loss (row M ε b j R) k) * row M ε b j R k := by
  intro b
  obtain ⟨C,h⟩ := uniform_sum M he hb hu ht
  refine ⟨Real.exp C,fun j R n hn ↦ ⟨(product_loss_le _ n).trans
    (Real.exp_le_exp.mpr (h j R n hn)),fun k _ ↦ ?_⟩⟩
  have hp (m) : 0 < b m :=
    (mul_pos (slope_pos F₂) (by positivity)).trans_le (schedule_lower hb hu m)
  have hS := (target_open M ε j R).measurableSet
  exact ((least_loss (running_nonneg cont b j hS (cubeSource M j))
    (running_zero cont hp j hS (cube_continuous M j).measurable
      (cube_bounded M j)) k _).mp le_rfl).2

theorem uniform_limit (M : ℕ) [NeZero M] (he : 0 < ε)
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {u : ℕ → ℝ} (hu : ∀ i, -faithfulOneLoopSlope F₂ ≤ u i)
    (ht : Tendsto u atTop (𝓝 0)) (N T : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hr : Tendsto (fun j ↦ (2 : ℝ) ^ N j / T j) atTop (𝓝 0))
    (hn : ∀ᶠ j : ℕ in atTop, 2 ^ N j ≤ T j ∧
      (T j : ℝ) ^ 24 ≤ faithfulTwoLoopBetaSchedule F₂ b₀ u j) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ u
    ∀ η : ℝ, 0 < η → ∀ᶠ j : ℕ in atTop, ∀ R : ℕ,
      |(∑ k ∈ Finset.range (N j), loss (row M ε b j R) k) - value| < η := by
  intro b η hη
  obtain ⟨C,hC⟩ := schedule_bound M he hb hu ht
  have hh := half_pos hη
  have hn' : Tendsto (fun j ↦ (T j : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.comp hN)
    filter_upwards [hn] with j hj
    exact Nat.cast_le.mpr ((Nat.lt_two_pow_self (n := N j)).le.trans hj.1)
  have ht' : Tendsto (fun j ↦ C / (T j : ℝ) + cost * ((2 : ℝ) ^ N j / T j) ^ 4)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).div_atTop hn' |>.add ((hr.pow 4).const_mul cost)
  filter_upwards [hC,hn,hN.eventually (eventually_ge_atTop 1),
    ht'.eventually (gt_mem_nhds hh),(Metric.tendsto_nhds.mp (value_limit.comp hN) _ hh)]
      with j hc hj h₁ h₂ h₃
  intro R
  have hp : 2 ≤ (2 : ℕ) ^ N j :=
    (le_of_eq (pow_one (2 : ℕ)).symm).trans (Nat.pow_le_pow_right (by decide) h₁)
  have h := hc R _ _ (hp.trans hj.1) hj.1 hj.2
  rw [Real.dist_eq] at h₃
  refine (abs_sub_le _ (∑ k ∈ Finset.range (N j), series k) _).trans_lt ?_
  rw [← Finset.sum_sub_distrib]
  exact (add_lt_add ((Finset.abs_sum_le_sum_abs _ _).trans_lt (h.trans_lt h₂)) h₃).trans_eq
    (add_halves η)

end
end Aperanton.UniformWilsonLossesUpToTheTwentyFourthRoot4D
