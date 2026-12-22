/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.UniformBoundForTheSumOfWilsonShellLossesOnAPowerWindow4D
import Aperanton.TheIntegerMarginInTheSparseWilsonAnnulusCap4D
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

/-!
# Uniform positive variation along the two-loop Wilson schedule

The bound on the sum of the least admissible relative increments
uses every index, every original sparse radius and each prefix
of doublings with (2^n)^300 ≤ β_j. The constant on the tail is
independent of the base torus, the threshold and the schedule
correction. To include the initial indices, bound each charge by
the elementary consequence of the exact shell balance.

The same elementary argument controls a bounded number of further
doublings. A product estimate for the original Wilson row follows
with the very same minimal charges.
-/

namespace Aperanton.TheUniformSumAlongTheSparseTwoLoopWilsonSchedule4D

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SparseWilsonCubeCorrelators4D (slope slope_pos)
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D (F₂)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D (eventually_faithfulTwoLoopStep_pos)
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (factor factor_bound loss_eq halfSide half_side linear_cap cont)
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
  (targetSet target_open row loss running_nonneg running_zero cubeSource cube_continuous
    cube_bounded signalEnergy spent energy_nonneg shell_requirement schedule_lower
    least_loss product_loss_le)
open Aperanton.UniformBoundForTheSumOfWilsonShellLossesOnAPowerWindow4D
  (sum_charge uniformBound)
open Aperanton.TheIntegerMarginInTheSparseWilsonAnnulusCap4D (all_radii)

set_option autoImplicit false
noncomputable section
variable {b : ℕ → ℝ} {A ε : ℝ} {j n i : ℕ}


theorem room (hj : 2 * i ≤ j) (hA : 16 * A ≤ j) (hb : b j ≤ A * (j + 1 : ℝ))
    (hn : ((2 : ℝ) ^ n) ^ 300 ≤ b j) : n + i ≤ j := by
  have ht : (n : ℝ) + 1 ≤ 2 ^ n :=
    by exact_mod_cast (show n + 1 ≤ 2 ^ n from Nat.lt_two_pow_self)
  have hu := (pow_le_pow_left₀ (by positivity) ht 2).trans
    ((pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n))
      (show 2 ≤ 300 by decide)).trans (hn.trans hb))
  by_contra! h
  have hd : (j : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by
    exact_mod_cast (show j + 1 ≤ 2 * (n + 1) by omega)
  have hk := pow_le_pow_left₀ (by positivity) hd 2
  have hv := mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ j + 1)
  nlinarith only [hv,hu,hk,Nat.cast_nonneg (α := ℝ) j]

theorem little_factor (hp : ∀ k, 0 < b k) (hi : ∀ m ≥ i, b m ≤ b (m + 1))
    (hj : n + i ≤ j) : ∀ k < n, factor b j k ≤ 256 := by
  intro k hk
  have hh := hi (j - (k + 1)) (by omega)
  rw [show j - (k + 1) + 1 = j - k by omega] at hh
  rw [factor,div_le_iff₀ (sq_pos_of_pos (hp _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp _).le hh 2) (by norm_num)

theorem torus_room {t : ℕ} (M : ℕ) [NeZero M] (hj : 1 ≤ j) (hA : 16 * A ≤ j)
    (hb : b j ≤ A * (j + 1 : ℝ)) (ht : 1 ≤ t) (hn : (t : ℝ) ^ 300 ≤ b j) :
    2 ≤ halfSide M j ∧ 16 * t ^ 36 ≤ 2 * halfSide M j := by
  have hd := half_side M j
  constructor
  · have h : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hh : 2 ≤ (halfSide M j : ℝ) := by
      push_cast at hd
      nlinarith only [hd,h]
    exact_mod_cast hh
  have h₀ : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h : (t : ℝ) ^ 36 ≤ A * (j + 1 : ℝ) :=
    (pow_le_pow_right₀ h₀ (by decide : 36 ≤ 300)).trans (hn.trans hb)
  have ht : 16 * (t : ℝ) ^ 36 ≤ ↑(2 * halfSide M j : ℕ) := by
    linarith only [hd,h,mul_le_mul_of_nonneg_right hA
      (by positivity : (0 : ℝ) ≤ j + 1),Nat.cast_nonneg (α := ℝ) j]
  exact_mod_cast ht

/-- The index from which the constant is universal may depend on the
threshold, base torus and correction. It does not depend on the radius. -/
theorem late (M : ℕ) [NeZero M] (he : 0 < ε)
    (hl : ∀ m : ℕ, slope F₂ * (m + 1 : ℝ) ≤ b m)
    (hu : ∀ m : ℕ, b m ≤ A * (m + 1 : ℝ))
    (hi : ∀ m ≥ i, b m ≤ b (m + 1)) :
    ∀ᶠ j : ℕ in atTop, ∀ R n : ℕ, ((2 : ℝ) ^ n) ^ 300 ≤ b j →
      ∑ k ∈ Finset.range n, loss (row M ε b j R) k ≤ uniformBound := by
  have hp (m) : 0 < b m := (mul_pos (slope_pos F₂) (by positivity)).trans_le (hl m)
  filter_upwards [all_radii M he,eventually_ge_atTop (2 * i),eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16 * A))]
      with j hE hj hj' hA
  intro R n hn
  have hb : slope F₂ * j ≤ b j :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (slope_pos F₂).le).trans (hl j)
  obtain ⟨h₁,h₂⟩ := hE _ hb R
  obtain ⟨hm,hM⟩ := torus_room M hj' hA (hu j)
    (Nat.one_le_pow n 2 (by decide)) (by simpa using hn)
  have h := sum_charge rfl hm hM hn (target_open M ε j R) h₁ h₂
    (little_factor hp hi (room hj hA (hu j) hn))
  exact le_trans (le_of_eq (Finset.sum_congr rfl (fun k _ ↦ loss_eq M ε hp j R k h₁))) h

def crude (A : ℝ) := 256 * (20 * A) ^ 2

theorem crude_nonneg (A : ℝ) : 0 ≤ crude A := by unfold crude; positivity

theorem single (M : ℕ) [NeZero M] (ε : ℝ) (hA : 1 ≤ A)
    (hl : ∀ m : ℕ, slope F₂ * (m + 1 : ℝ) ≤ b m)
    (hu : ∀ m : ℕ, b m ≤ A * (m + 1 : ℝ)) (j R k : ℕ) :
    loss (row M ε b j R) k ≤ crude A := by
  have hp (m) : 0 < b m := (mul_pos (slope_pos F₂) (by positivity)).trans_le (hl m)
  have hS := (target_open M ε j R).measurableSet
  have hf := (cube_continuous M j).measurable
  have hb := cube_bounded M j
  apply (least_loss (running_nonneg cont b j hS (cubeSource M j))
    (running_zero cont hp j hS hf hb) k _).mpr
  refine ⟨crude_nonneg _,(shell_requirement cont b j hS hf hb k _).mpr ?_⟩
  have hh := (div_le_iff₀ (sq_pos_of_pos (hp (j - k)))).mp (factor_bound hA hl hu j k)
  have hc : 256 * b (j - (k + 1)) ^ 2 - (1 + crude A) * b (j - k) ^ 2 ≤ 0 := by
    unfold crude
    linarith only [hh,sq_nonneg (b (j - k))]
  have h₀ : 0 ≤ signalEnergy F₂.wilsonPlaq (b j) (targetSet M ε j R) (cubeSource M j)
      (2 ^ k) := energy_nonneg cont _ hS _
  exact (mul_nonpos_of_nonpos_of_nonneg hc h₀).trans
    (mul_nonneg (by positivity) (energy_nonneg cont _ hS _))

theorem all_indices (M : ℕ) [NeZero M] (he : 0 < ε) (hA : 1 ≤ A)
    (hl : ∀ m : ℕ, slope F₂ * (m + 1 : ℝ) ≤ b m)
    (hu : ∀ m : ℕ, b m ≤ A * (m + 1 : ℝ))
    (hi : ∀ m ≥ i, b m ≤ b (m + 1)) :
    ∃ C : ℝ, ∀ j R n : ℕ, ((2 : ℝ) ^ n) ^ 300 ≤ b j →
      ∑ k ∈ Finset.range n, loss (row M ε b j R) k ≤ C := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (late M he hl hu hi)
  refine ⟨max uniformBound (A * (J + 1 : ℝ) * crude A),fun j R n hn ↦ ?_⟩
  rcases le_or_gt J j with hj|hj
  · exact (hJ j hj R n hn).trans (le_max_left _ _)
  have h₀ : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h₁ : (n : ℝ) ≤ A * (J + 1 : ℝ) :=
    h₀.trans ((le_self_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (by decide : 300 ≠ 0)).trans ((hn.trans (hu j)).trans
        (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr hj.le) le_rfl)
          (zero_le_one.trans hA))))
  have hd := Finset.sum_le_sum (s := Finset.range n) (fun k _ ↦ single M ε hA hl hu j R k)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hd
  exact (hd.trans (mul_le_mul_of_nonneg_right h₁ (crude_nonneg _))).trans (le_max_right _ _)

theorem extra {u : ℕ → ℝ} (hu : ∀ k, u k ≤ crude A) (n l : ℕ) :
    ∑ k ∈ Finset.range (n + l), u k ≤ (∑ k ∈ Finset.range n, u k) + l * crude A := by
  rw [Finset.sum_range_add]
  refine add_le_add le_rfl ?_
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.range l) (fun k _ ↦ hu (n + k)))

theorem uniform_sum (M : ℕ) [NeZero M] (he : 0 < ε)
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {u : ℕ → ℝ} (hu : ∀ i, -faithfulOneLoopSlope F₂ ≤ u i)
    (ht : Tendsto u atTop (𝓝 0)) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ u
    ∃ C D : ℝ, ∀ j R n l : ℕ, ((2 : ℝ) ^ n) ^ 300 ≤ b j →
      ∑ k ∈ Finset.range (n + l), loss (row M ε b j R) k ≤ C + D * l := by
  intro b
  obtain ⟨A,hA,hcap⟩ := linear_cap hb hu ht
  obtain ⟨i,hi⟩ := eventually_atTop.mp (eventually_faithfulTwoLoopStep_pos F₂ hb ht)
  have hm (m : ℕ) (hh : i ≤ m) : b m ≤ b (m + 1) := (sub_pos.mp (hi m hh)).le
  have hl := schedule_lower hb hu
  obtain ⟨C,hC⟩ := all_indices M he hA hl hcap hm
  refine ⟨C,crude A,fun j R n l hn ↦ ?_⟩
  rw [mul_comm (crude A)]
  exact (extra (single M ε hA hl hcap j R) n l).trans (add_le_add (hC j R n hn) le_rfl)

theorem uniform_product (M : ℕ) [NeZero M] (he : 0 < ε)
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {u : ℕ → ℝ} (hu : ∀ i, -faithfulOneLoopSlope F₂ ≤ u i)
    (ht : Tendsto u atTop (𝓝 0)) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ u
    ∃ K : ℝ, ∀ j R n : ℕ, ((2 : ℝ) ^ n) ^ 300 ≤ b j →
      (∏ k ∈ Finset.range n, (1 + loss (row M ε b j R) k)) ≤ K ∧
      ∀ k < n, row M ε b j R (k + 1) ≤
        (1 + loss (row M ε b j R) k) * row M ε b j R k := by
  intro b
  obtain ⟨C,D,h⟩ := uniform_sum M he hb hu ht
  refine ⟨Real.exp C,fun j R n hn ↦ ⟨(product_loss_le _ n).trans
    (Real.exp_le_exp.mpr ?_),fun k _ ↦ ?_⟩⟩
  · simpa only [add_zero,Nat.cast_zero,mul_zero] using h j R n 0 hn
  have hp (m) : 0 < b m :=
    (mul_pos (slope_pos F₂) (by positivity)).trans_le (schedule_lower hb hu m)
  have hS := (target_open M ε j R).measurableSet
  exact ((least_loss (running_nonneg cont b j hS (cubeSource M j))
    (running_zero cont hp j hS (cube_continuous M j).measurable
      (cube_bounded M j)) k _).mp le_rfl).2

end
end Aperanton.TheUniformSumAlongTheSparseTwoLoopWilsonSchedule4D
