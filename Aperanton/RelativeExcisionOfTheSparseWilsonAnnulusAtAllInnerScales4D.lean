/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PropagationOfTheWilsonShellEnergyFromEveryPowerScale4D
import Aperanton.TheIntegerMarginInTheSparseWilsonAnnulusCap4D

/-!
# Removing the sparse event relative to the full Wilson energy

The integer margin of the cap controls one copy of the exceptional
probability and the original weighted escape estimate controls a
second copy. Use the propagated lower bound with a fixed exponential
rate to compare this probability with the actual full conditional
energy, down to the very last inner radius.

The resulting relative error decays exponentially in the coupling
even after multiplication by R + 1. The two-loop lower bound is the
only condition on the coupling. The radius can be as large as one
sixteenth of the side and all smaller radii use the same sparse event.
-/

namespace Aperanton.RelativeExcisionOfTheSparseWilsonAnnulusAtAllInnerScales4D

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SparseWilsonCubeCorrelators4D (slope slope_pos weighted_escape box)
open Aperanton.SparseWilson (grows)
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D (F₂)
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
  (targetSet target_open prob prob_compl)
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (amount amount_anti prob_nn halfSide half_side log_small raw_anti raw_excision cont)
open Aperanton.TheIntegerMarginInTheSparseWilsonAnnulusCap4D (exponential)
open Aperanton.LowerBoundForASeparatedWilsonCubePairInEveryPowerAnnulus4D (start)
open Aperanton.PropagationOfTheWilsonShellEnergyFromEveryPowerScale4D
  (energyAt initial initial_pos ratio exponential_floor)
open Aperanton.SU2StapledNormalizer4D (chi)

set_option autoImplicit false
noncomputable section

variable {ε β d : ℝ} {j R r t : ℕ}

/-! ## Controlling both the coupling and the external radius -/

theorem spare {M : ℕ}
    {p : ℝ} (hp : 0 ≤ p)
    (hb : p ≤ Real.exp (-(d * β))) (hw : Real.exp ((R : ℝ) ^ 4) * p ≤ (2 * (M : ℝ)) ^ 4)
    (hR : 1 ≤ R) :
    (R + 1 : ℝ) * p ≤ (2 * (M : ℝ)) ^ 2 * Real.exp 2 *
      Real.exp (-(d / 2 * β)) * Real.exp (-(1 / 8 * R)) := by
  have hr : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hm : 2 * ((R : ℝ) + (1 / 8 : ℝ) * R) ≤ (R : ℝ) ^ 4 + 4 := by
    have h := pow_le_pow_right₀ hr (show 2 ≤ 4 by decide)
    nlinarith only [h,sq_nonneg ((R : ℝ) - 9 / 8)]
  have hp' : p ≤ (2 * (M : ℝ)) ^ 4 * Real.exp (-((R : ℝ) ^ 4)) := by
    rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm]
    exact hw
  have hq : p ^ 2 ≤ (2 * (M : ℝ)) ^ 4 * Real.exp (-(d * β) - (R : ℝ) ^ 4) := by
    rw [sq,sub_eq_add_neg,Real.exp_add,mul_left_comm]
    exact mul_le_mul hb hp' hp (Real.exp_pos _).le
  apply le_of_sq_le_sq _ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (R : ℝ)) hp) 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ Real.exp (R : ℝ) ^ 2)).trans ?_
  rw [mul_left_comm, ← Real.exp_nat_mul,← Real.exp_add]
  rw [show ((2 * (M : ℝ)) ^ 2 * Real.exp 2 *
        Real.exp (-(d / 2 * β)) * Real.exp (-(1 / 8 * R))) ^ 2 =
      (2 * (M : ℝ)) ^ 4 * (Real.exp 2 * Real.exp (-(d / 2 * β)) *
        Real.exp (-(1 / 8 * R))) ^ 2 by ring]
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  push_cast
  linarith only [hm]

theorem payment (hd : 0 < d) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ x : ℝ in atTop,
      C * x ^ 2 * Real.exp (-(d / 2 * x)) ≤ initial * Real.exp (-(d / 4 * x)) := by
  have hi := initial_pos
  have hd' : 0 < d / 8 := by positivity
  filter_upwards [log_small (by positivity : 0 < d / 16),eventually_ge_atTop 1,
    eventually_ge_atTop ((Real.log C - Real.log initial) / (d / 8))] with x hl hx h
  have hp : 0 < x := zero_lt_one.trans_le hx
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul hi.ne' (Real.exp_pos _).ne',
    Real.log_mul hc.ne' (by positivity),Real.log_pow,Real.log_exp,Real.log_exp]
  push_cast
  linarith only [hl,(div_le_iff₀ hd').mp h]

def constant (t M : ℕ) :=
  4 * (t : ℝ) ^ 8 * ((2 * (M : ℝ)) ^ 2 * Real.exp 2)

theorem combine {M : ℕ} {p X : ℝ} (ht : 1 ≤ t) (hβ : 0 < β)
    (h : (R + 1 : ℝ) * p ≤ (2 * (M : ℝ)) ^ 2 * Real.exp 2 *
        Real.exp (-(d / 2 * β)) * Real.exp (-(1 / 8 * R)))
    (hw : constant t M * β ^ 2 * Real.exp (-(d / 2 * β)) ≤
      initial * Real.exp (-(d / 4 * β)))
    (ha : initial * Real.exp (-(1 / 8 * R)) ≤ (t : ℝ) ^ 8 * (β ^ 2 * X)) :
    (R + 1 : ℝ) * (4 * p) ≤ Real.exp (-(d / 4 * β)) * X := by
  have h₁ := mul_le_mul_of_nonneg_left h
    (show 0 ≤ 4 * (t : ℝ) ^ 8 * β ^ 2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hw (Real.exp_pos (-(1 / 8 * (R : ℝ)))).le
  have h₃ := mul_le_mul_of_nonneg_left ha (Real.exp_pos (-(d / 4 * β))).le
  apply le_of_mul_le_mul_left _ (show 0 < (t : ℝ) ^ 8 * β ^ 2 by positivity)
  unfold constant at h₂
  linarith only [h₁,h₂,h₃]

/-! ## Uniformity in every radius and every coupling above the linear floor -/

theorem room (M : ℕ) [NeZero M] (t : ℕ) :
    ∀ᶠ j : ℕ in atTop, 2 ≤ halfSide M j ∧ 16 * (16 * t) ^ 36 ≤ 2 * halfSide M j := by
  filter_upwards [eventually_ge_atTop (16 * (16 * t) ^ 36),eventually_ge_atTop 4]
    with j hj h
  have hh : (j + 1) ^ 2 ≤ 2 * halfSide M j := by exact_mod_cast half_side M j
  have ha : j ≤ 2 * halfSide M j := (Nat.le_succ j).trans
    ((Nat.le_self_pow (by decide) _).trans hh)
  omega

theorem radius_escape (M : ℕ) [NeZero M] (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, slope F₂ * j ≤ β → ∀ R : ℕ,
      Real.exp ((R : ℝ) ^ 4) * prob chi β (targetSet M ε j R)ᶜ ≤ (2 * (M : ℝ)) ^ 4 := by
  filter_upwards [weighted_escape F₂ M he 0] with j hj
  intro β hb R
  let T := 2 * F₂.c_R⁻¹ * (R : ℝ) ^ 4 + (R : ℝ) ^ 4
  have h := hj β hb (2 * R) T
  rw [zero_mul,neg_zero,Real.exp_zero,mul_one] at h
  have h' : Real.exp T * prob chi β (targetSet M ε j R)ᶜ ≤ (2 * (M : ℝ)) ^ 4 := h
  have ht : (R : ℝ) ^ 4 ≤ T := by
    have := F₂.hc_R_pos
    exact le_add_of_nonneg_left (by positivity)
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) (prob_nn _ _)).trans h'

theorem relative_mass (M : ℕ) [NeZero M] (he : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, slope F₂ * j ≤ β →
      ∀ R : ℕ, 1 ≤ R → 16 * R ≤ 2 * halfSide M j →
        0 < prob chi β (targetSet M ε j R) ∧
        0 < energyAt (2 * halfSide M j) β R ∧
        (R + 1 : ℝ) * (4 * prob chi β (targetSet M ε j R)ᶜ) ≤
          Real.exp (-(e * β)) * energyAt (2 * halfSide M j) β R := by
  obtain ⟨d,hd,hs⟩ := exponential M he
  obtain ⟨n,hn⟩ := exists_nat_gt (8 * Real.log ratio)
  let t := n + start + 1
  have ht : 1 ≤ t := by unfold t; omega
  have hl : Real.log ratio ≤ 1 / 8 * (t : ℝ) := by
    have h : (n : ℝ) ≤ t := by exact_mod_cast (show n ≤ t by unfold t; omega)
    linarith only [h,hn]
  have hm₀ := NeZero.pos M
  have hc : 0 < constant t M := by unfold constant; positivity
  have hh := grows (slope_pos F₂)
  obtain ⟨x,hx⟩ := eventually_atTop.mp (payment hd hc)
  refine ⟨d / 4,by positivity,?_⟩
  filter_upwards [hs,room M t,radius_escape M he,hh.eventually (eventually_ge_atTop x),
    hh.eventually (eventually_ge_atTop ((16 * (t : ℝ)) ^ 300))] with j hj hm hq hb hβ
  intro β hy R hR hr
  have hp : 0 < β := lt_of_lt_of_le (by positivity) (hβ.trans hy)
  have hv := exponential_floor rfl hm.1 ht (by unfold t; omega) hm.2 (hβ.trans hy)
    (by norm_num : 0 ≤ (1 / 8 : ℝ)) hl hR hr
  have hw := spare (prob_nn _ _) (hj β hy R) (hq β hy R) hR
  refine ⟨?_,?_,combine ht hp hw (hx β (hb.trans hy)) hv⟩
  · have hs' := (hj β hy R).trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hd hp)))
    linarith only [hs',prob_compl cont β (target_open M ε j R).measurableSet]
  · have hi := initial_pos
    by_contra! h
    have hh' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg β) h
    exact (lt_of_lt_of_le (by positivity) hv).not_ge
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh')

theorem relative_energy (M : ℕ) [NeZero M] (he : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, slope F₂ * j ≤ β →
      ∀ R : ℕ, 1 ≤ R → 16 * R ≤ 2 * halfSide M j →
        0 < prob chi β (targetSet M ε j R) ∧
        ∀ r : ℕ, 1 ≤ r → r ≤ R →
          0 < energyAt (2 * halfSide M j) β r ∧
          0 < amount β (targetSet M ε j R) r ∧
          (R + 1 : ℝ) * |energyAt (2 * halfSide M j) β r - amount β (targetSet M ε j R) r| ≤
            Real.exp (-(e * β)) * energyAt (2 * halfSide M j) β r := by
  obtain ⟨e,he',h⟩ := relative_mass M he
  refine ⟨e,he',?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with j hj hj'
  intro β hb R hR hr
  obtain ⟨hp,hx,hq⟩ := hj β hb R hR hr
  refine ⟨hp,fun r hr' hr₁ ↦ ?_⟩
  have hu : energyAt (2 * halfSide M j) β R ≤ energyAt (2 * halfSide M j) β r :=
    raw_anti β MeasurableSet.univ hr₁
  have ha := (mul_le_mul_of_nonneg_left (raw_excision β (target_open M ε j R) hp hr')
    (show 0 ≤ (R + 1 : ℝ) by positivity)).trans hq
  have hb' := lt_of_lt_of_le (mul_pos (slope_pos F₂) (Nat.cast_pos.mpr hj')) hb
  refine ⟨hx.trans_le hu,?_,ha.trans (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)⟩
  have hv := mul_lt_of_lt_one_left hx (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos he' hb')))
  have hh := (le_mul_of_one_le_left (abs_nonneg _) (by simp : 1 ≤ (R + 1 : ℝ))).trans ha
  have h₁ := lt_of_le_of_lt (le_abs_self _) (hh.trans_lt (hv.trans_le hu))
  unfold energyAt at h₁
  unfold amount
  exact (sub_lt_self_iff _).mp h₁

end
end Aperanton.RelativeExcisionOfTheSparseWilsonAnnulusAtAllInnerScales4D
