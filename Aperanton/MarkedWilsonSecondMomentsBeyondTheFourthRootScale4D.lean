/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.UniformWilsonShellEnergyOnAPowerWindow4D
import Aperanton.TheIntegerMarginInTheSparseWilsonAnnulusCap4D

/-!
# A Wilson annulus estimate beyond the fourth root of the coupling

Keep the event of the outer radius fixed. Use the signed line estimate
at a smaller radius t, then the monotonicity of the unscaled squared
conditional mean. The gain t^8 is available in the whole remaining
annulus. Choosing t near the eleventh root of R pays R^8 throughout
R^40 ≤ β^11. This covers a growing range above the fourth root of β.

Both estimates on the marked annulus hold for every measurable mark.
In particular they hold with the original spanning cut set mark.
-/

namespace Aperanton.MarkedWilsonSecondMomentsBeyondTheFourthRootScale4D

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SparseWilsonCubeCorrelators4D (slope slope_pos box)
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D (F₂)
open Aperanton.NormalizedSparseWilsonAnnulus4D (restrictMean retained)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (prob_nn raw raw_nonneg raw_anti raw_excision halfSide half_side linear_cap cont)
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
  (prob prob_compl targetSet target_open signalEnergy cubeSource cube_continuous cube_bounded
    marked_second marked_first signal_factor schedule_lower)
open Aperanton.UniformWilsonShellEnergyOnAPowerWindow4D
  (power_window uniformConstant uniformConstant_pos)
open Aperanton.TheIntegerMarginInTheSparseWilsonAnnulusCap4D (all_radii)
open Aperanton.SU2StapledNormalizer4D (chi)

set_option autoImplicit false
noncomputable section
variable {M m R t : ℕ} [NeZero M] {β ε : ℝ}
variable {E : Set (Link4D (cube4 M) → SU2Group)}

def bound := 256 * (2 * (uniformConstant + 4))

theorem bound_pos : 0 < bound := by
  have h := uniformConstant_pos
  unfold bound
  positivity

theorem choose_radius (hR : 1 ≤ R) :
    ∃ t : ℕ, 1 ≤ t ∧ t ^ 11 ≤ R ∧ R ≤ (2 * t) ^ 11 := by
  have h : ∃ m : ℕ, R < m ^ 11 :=
    ⟨R + 1,(Nat.lt_succ_self R).trans_le (Nat.le_self_pow (by decide) _)⟩
  have hm := Nat.find_spec h
  cases he : Nat.find h with
  | zero => rw [he] at hm; simp at hm
  | succ t =>
    rw [he] at hm
    have ht : 1 ≤ t := by
      by_contra! ht
      rw [show t = 0 by omega] at hm
      norm_num at hm
      omega
    exact ⟨t,ht,le_of_not_gt (Nat.find_min h (show t < Nat.find h by omega)),
      hm.le.trans (Nat.pow_le_pow_left (by omega) 11)⟩

theorem scale (hl : t ^ 11 ≤ R) (hu : R ≤ (2 * t) ^ 11)
    (hb : 0 < β) (hR : (R : ℝ) ^ 40 ≤ β ^ 11) :
    (t : ℝ) ^ 40 ≤ β ∧ (R : ℝ) ^ 8 ≤ 256 * (t : ℝ) ^ 8 * β ^ 2 := by
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 11 ≠ 0) (by positivity)
    rw [← pow_mul,mul_comm (40 : ℕ),pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl : (t : ℝ) ^ 11 ≤ R) 40).trans hR
  apply le_of_pow_le_pow_left₀ (by decide : 11 ≠ 0) (by positivity)
  have hu' : (R : ℝ) ≤ (2 * (t : ℝ)) ^ 11 := by exact_mod_cast hu
  have h := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hu' 8)
    (pow_le_pow_left₀ (by positivity) hR 2) (by positivity) (by positivity)
  linarith only [h]

theorem event_bound (he : M = 2 * m) (hm : 2 ≤ m) (ht : 1 ≤ t)
    (hM : t ^ 4 ≤ M) (hb : (t : ℝ) ^ 40 ≤ β)
    (hE : IsOpen E) (hp : 1 / 2 ≤ prob chi β E) (hq : β ^ 3 * prob chi β Eᶜ ≤ 1) :
    (t : ℝ) ^ 8 * (β ^ 2 * raw β E t) ≤ 2 * (uniformConstant + 4) := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hu := (pow_le_pow_right₀ ht' (show 8 ≤ 40 by decide)).trans hb
  have hh := raw_excision β hE (by linarith only [hp]) ht
  have hz := raw_nonneg β hE.measurableSet t
  have hd := mul_le_mul_of_nonneg_left (abs_le.mp hh).1
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg t) 8) (sq_nonneg β))
  have ha := mul_le_mul_of_nonneg_right hu
    (mul_nonneg (sq_nonneg β) (prob_nn β Eᶜ))
  have hx := mul_le_mul_of_nonneg_right hp
    (show 0 ≤ (t : ℝ) ^ 8 * (β ^ 2 * raw β E t) by positivity)
  linarith only [hx,ha,hd,hq,power_window he hm ht hM hb]

theorem outer_bound (he : M = 2 * m) (hm : 2 ≤ m)
    (hR : 1 ≤ R) (hM : R ≤ M ∨ β ≤ M) (hb : 0 < β) (hc : (R : ℝ) ^ 40 ≤ β ^ 11)
    (hE : IsOpen E) (hp : 1 / 2 ≤ prob chi β E) (hq : β ^ 3 * prob chi β Eᶜ ≤ 1) :
    (R : ℝ) ^ 8 * raw β E R ≤ bound := by
  obtain ⟨t,ht,hl,hu⟩ := choose_radius hR
  obtain ⟨htb,hrb⟩ := scale hl hu hb hc
  have hm' : t ^ 4 ≤ M := by
    rcases hM with h|h
    · exact (Nat.pow_le_pow_right ht (by decide : 4 ≤ 11)).trans (hl.trans h)
    have h₀ : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have h' := (pow_le_pow_right₀ h₀ (show 4 ≤ 40 by decide)).trans (htb.trans h)
    exact_mod_cast h'
  have h := event_bound he hm ht hm' htb hE hp hq
  have hr := raw_anti β hE.measurableSet ((Nat.le_self_pow (by decide : 11 ≠ 0) _).trans hl)
  have hh := mul_le_mul hrb hr (raw_nonneg β hE.measurableSet R) (by positivity)
  unfold bound
  linarith only [hh,h]

theorem restricted (M : ℕ) [NeZero M] (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, slope F₂ * j ≤ β →
      ∀ R : ℕ, 1 ≤ R → (R ≤ 2 * halfSide M j ∨ β ≤ ↑(2 * halfSide M j : ℕ)) →
      (R : ℝ) ^ 40 ≤ β ^ 11 →
        signalEnergy F₂.wilsonPlaq β (targetSet M ε j R) (cubeSource M j) R ≤ bound := by
  filter_upwards [all_radii M he,eventually_ge_atTop 1,
    (Aperanton.SparseWilson.grows (slope_pos F₂)).eventually (eventually_ge_atTop 2)]
      with j hj hj' hh
  intro β hb R hR hm hc
  have hβ : 2 ≤ β := hh.trans hb
  have hhalf : 2 ≤ halfSide M j := by
    have h := half_side M j
    have hi : (1 : ℝ) ≤ j := by exact_mod_cast hj'
    have hd : 2 ≤ (halfSide M j : ℝ) := by
      push_cast at h
      nlinarith only [h,hi]
    exact_mod_cast hd
  have hE := target_open M ε j R
  obtain ⟨_,hq⟩ := hj β hb R
  have hp : 1 / 2 ≤ prob chi β (targetSet M ε j R) := by
    have h := prob_compl cont β hE.measurableSet
    have hw := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hβ 3)
      (prob_nn β (targetSet M ε j R)ᶜ)
    linarith only [h,hq,hw,prob_nn β (targetSet M ε j R)ᶜ]
  exact (signal_factor cont β R _ (cubeSource M j)).trans_le
    (outer_bound rfl hhalf hR hm (by linarith only [hβ]) hc hE hp hq)

theorem marked (M : ℕ) [NeZero M] (he : 0 < ε)
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {u : ℕ → ℝ} (hu : ∀ i, -faithfulOneLoopSlope F₂ ≤ u i)
    (ht : Tendsto u atTop (𝓝 0)) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ u
    ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 1 ≤ R → (R : ℝ) ^ 40 ≤ b j ^ 11 →
      ∀ D : Set (Link4D (box M j) → SU2Group), MeasurableSet D →
        let S := targetSet M ε j R
        let X := fun U ↦ (R : ℝ) ^ 4 * |retained F₂.wilsonPlaq (b j) R S (cubeSource M j) U|
        let T := ymExpect4D SU2Group F₂.wilsonPlaq (b j) (box M j)
        restrictMean T S (D.indicator X) ≤ Real.sqrt bound ∧
        restrictMean T S (D.indicator fun U ↦ X U ^ 2) ≤ bound := by
  intro b
  obtain ⟨A,_,hcap⟩ := linear_cap hb hu ht
  filter_upwards [restricted M he,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop A)] with j hj hA
  intro R hR hc D hD S X T
  have hp : slope F₂ * j ≤ b j :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (slope_pos F₂).le).trans (schedule_lower hb hu j)
  have hm : b j ≤ ↑(2 * halfSide M j : ℕ) := by
    apply (hcap j).trans
    refine le_trans ?_ (half_side M j)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hA]) (by positivity)
  have h := hj (b j) hp R hR (Or.inr hm) hc
  have hS := target_open M ε j R
  have hf := cube_continuous M j
  have h₀ := cube_bounded M j
  exact ⟨(marked_first cont (b j) hR hS hD hf h₀).trans (Real.sqrt_le_sqrt h),
    (marked_second cont (b j) hR hS hD hf h₀).trans h⟩

end
end Aperanton.MarkedWilsonSecondMomentsBeyondTheFourthRootScale4D
