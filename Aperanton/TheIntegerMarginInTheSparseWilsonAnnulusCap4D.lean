/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FirstRetainedContributionToTheWilsonShellGains4D

/-!
# A uniform exponential bound from the integer annulus cap

For a fixed positive threshold the cap always exceeds the volume
cost divided by the cost per plaquette. The extra term from the
possible plaquettes is strictly positive even at radius zero. Since
the cap is an integer, the excess has a positive lower bound uniform
in both the schedule index and the radius.

For R^4 ≤ 1024 β the ordered witness count per plaquette costs
only O(log β). Pay it and the constant in the torus volume out of
this margin. For the larger radii use the established sparse tail.
The event in both estimates uses the same threshold and the original
cap. No change to either is needed.
-/

namespace Aperanton.TheIntegerMarginInTheSparseWilsonAnnulusCap4D

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SparseWilsonCubeCorrelators4D (slope slope_pos seats box)
open Aperanton.SparseWilson (escape_le grows)
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D (annulusCap)
open Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D (slrpPeierlsBetaMin)
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D (F₂)
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
  (targetSet target_open prob prob_compl)
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (box_volume box_side log_small seats_upper sparse_tail four cont)
open Aperanton.SU2StapledNormalizer4D (chi)

set_option autoImplicit false
noncomputable section

variable {ε β : ℝ} {j R : ℕ}

def entropy := 8 * Real.log 2 / slope F₂

theorem entropy_pos : 0 < entropy :=
  div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (slope_pos F₂)

theorem strict_cost (he : 0 < ε) (hj : 1 ≤ j) (R : ℕ) :
    entropy < ε / 48 * annulusCap F₂ ε F₂.c_R⁻¹ j R := by
  let k := annulusCap F₂ ε F₂.c_R⁻¹ j R
  have hm : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hs := slope_pos F₂
  have hk : (8 * Real.log 2 + 0) * j + (seats (2 * R) : ℝ) * Real.log 2 +
      (2 * F₂.c_R⁻¹ * (R : ℝ) ^ 4 + (R : ℝ) ^ 4) ≤ ε/48 * (slope F₂ * j) * k := by
    rw [mul_comm (ε/48 * _)]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hu : 0 ≤ 2 * F₂.c_R⁻¹ * (R : ℝ) ^ 4 + (R : ℝ) ^ 4 := by
    have := F₂.hc_R_pos
    positivity
  have hl : 0 < (seats (2 * R) : ℝ) * Real.log 2 :=
    mul_pos (by unfold seats; positivity) (Real.log_pos (by norm_num))
  unfold entropy
  rw [div_lt_iff₀ hs]
  apply lt_of_mul_lt_mul_right _ hm.le
  change _ < ε / 48 * k * slope F₂ * j
  linarith only [hk,hl,hu]

theorem margin (he : 0 < ε) : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
    ∀ j : ℕ, 1 ≤ j → ∀ R : ℕ,
      entropy + 2 * d ≤ (ε / 48 - d) * annulusCap F₂ ε F₂.c_R⁻¹ j R := by
  let a := ε / 48
  have ha : 0 < a := by unfold a; positivity
  let k₀ := ⌊entropy / a⌋₊ + 1
  have h₀ : entropy < a * k₀ := by
    rw [mul_comm a]
    apply (div_lt_iff₀ ha).mp
    simpa only [k₀,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (entropy / a)
  let d := min 1 (min a ((a * k₀ - entropy) / (k₀ + 2 : ℝ)))
  have hd : 0 < d := lt_min zero_lt_one
    (lt_min ha (div_pos (sub_pos.mpr h₀) (by positivity)))
  have hd' : d ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hq : d * (k₀ + 2 : ℝ) ≤ a * k₀ - entropy :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨d,hd,min_le_left _ _,fun i hi r ↦ ?_⟩
  have hk : k₀ ≤ annulusCap F₂ ε F₂.c_R⁻¹ i r := by
    apply Nat.succ_le_of_lt
    apply (Nat.floor_lt (div_nonneg entropy_pos.le ha.le)).mpr
    rw [div_lt_iff₀ ha,mul_comm]
    exact strict_cost he hi r
  exact (show entropy + 2 * d ≤ (a - d) * k₀ by linarith only [hq]).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (sub_nonneg.mpr hd'))

theorem logarithmic_room {d : ℝ} (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, ∀ r : ℕ, (r : ℝ) ^ 4 ≤ 1024 * x →
      6 * (2 * (↑(2 * r : ℕ) : ℝ) + 1) ^ 4 ≤ Real.exp (d * x) := by
  have hh : 0 < d / 2 := by positivity
  filter_upwards [log_small hh,eventually_ge_atTop 1,
    eventually_ge_atTop (Real.log 4000000 / (d / 2))] with x hl hx hx'
  intro r hr
  have h : 6 * (2 * (↑(2 * r : ℕ) : ℝ) + 1) ^ 4 ≤ 4000000 * x := by
    cases r with
    | zero => norm_num; linarith
    | succ r => exact seats_upper (Nat.succ_pos _) hr
  have hx₀ := zero_lt_one.trans_le hx
  refine h.trans ((Real.log_le_iff_le_exp (by positivity)).mp ?_)
  rw [Real.log_mul (by norm_num) hx₀.ne']
  linarith only [hl,(div_le_iff₀ hh).mp hx']

theorem volume_room (M : ℕ) [NeZero M] (hb : slope F₂ * j ≤ β)
    {d : ℝ} (hm : (2 * (M : ℝ)) ^ 4 ≤ d * β) :
    (Fintype.card (Site4D (box M j)) : ℝ) ≤ Real.exp ((entropy + d) * β) := by
  have h := mul_le_mul_of_nonneg_left hb entropy_pos.le
  rw [← mul_assoc,show entropy * slope F₂ = 8 * Real.log 2 from
    div_mul_cancel₀ _ (slope_pos F₂).ne'] at h
  rw [box_volume]
  have hh : (2 * (M : ℝ)) ^ 4 ≤ Real.exp (d * β) := by
    linarith only [hm,Real.add_one_le_exp (d * β)]
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [h]

theorem exponential (M : ℕ) [NeZero M] (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, slope F₂ * j ≤ β →
      ∀ R : ℕ, prob chi β (targetSet M ε j R)ᶜ ≤ Real.exp (-(d * β)) := by
  obtain ⟨d,hd,hdl,hk⟩ := margin he
  obtain ⟨X,hX⟩ := eventually_atTop.mp (logarithmic_room hd)
  have ht := grows (slope_pos F₂)
  refine ⟨d,hd,?_⟩
  filter_upwards [sparse_tail M he,eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop X),
    ht.eventually (eventually_ge_atTop (slrpPeierlsBetaMin 2 ε 1)),
    ht.eventually (eventually_ge_atTop ((2 * (M : ℝ)) ^ 4 / d))] with j hs hj hx hq hm
  intro β hb R
  have hp : 0 < β := lt_of_lt_of_le (mul_pos (slope_pos F₂) (Nat.cast_pos.mpr hj)) hb
  by_cases hv : (R : ℝ) ^ 4 ≤ 1024 * β
  · let k := annulusCap F₂ ε F₂.c_R⁻¹ j R
    have h := escape_le F₂ (fun _ ↦ 2 ^ (j + j) * M) (box_side M j) he
      (hq.trans hb) (2 * R) k
    have hm' : (2 * (M : ℝ)) ^ 4 ≤ d * β := by
      rw [mul_comm d]
      exact (div_le_iff₀ hd).mp (hm.trans hb)
    refine h.trans ?_
    have h' := mul_le_mul (volume_room M hb hm')
      (pow_le_pow_left₀ (by positivity) (hX β (hx.trans hb) R hv) k)
      (by positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    have hc : entropy + 2 * d ≤ (ε / 48 - d) * k := hk j hj R
    linarith only [mul_le_mul_of_nonneg_right hc hp.le]
  have hr : 2 * β < F₂.c_R⁻¹ * (R : ℝ) ^ 4 := by
    rw [four]
    linarith only [not_le.mp hv,hp]
  exact (hs β hb R hr).trans (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (hdl.trans (by norm_num)) hp.le)))

theorem all_radii (M : ℕ) [NeZero M] (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, slope F₂ * j ≤ β → ∀ R : ℕ,
      0 < prob chi β (targetSet M ε j R) ∧ β ^ 3 * prob chi β (targetSet M ε j R)ᶜ ≤ 1 := by
  obtain ⟨d,hd,h⟩ := exponential M he
  have ht := grows (slope_pos F₂)
  obtain ⟨X,hX⟩ := eventually_atTop.mp (log_small (show 0 < d / 3 by positivity))
  filter_upwards [h,ht.eventually (eventually_ge_atTop X),eventually_ge_atTop 1]
    with j hs hx hj
  intro β hb R
  have hp : 0 < β := lt_of_lt_of_le (mul_pos (slope_pos F₂) (Nat.cast_pos.mpr hj)) hb
  have hq := hs β hb R
  constructor
  · have hl : Real.exp (-(d * β)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hd hp))
    have hh := prob_compl cont β (target_open M ε j R).measurableSet
    linarith only [hh,hq,hl]
  refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ β ^ 3)).trans ?_
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _),
    ← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  push_cast
  linarith only [hX β (hx.trans hb)]

end
end Aperanton.TheIntegerMarginInTheSparseWilsonAnnulusCap4D
