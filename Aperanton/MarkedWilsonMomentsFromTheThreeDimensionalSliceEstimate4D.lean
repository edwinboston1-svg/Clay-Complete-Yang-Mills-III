/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.HigherMarkedWilsonOrdersBeyondTheFourthRootOfTheCoupling4D
import Aperanton.WilsonShellEnergyThroughTheSixteenthRootOfTheCoupling4D

/-!
# Higher Wilson moments from a single slice estimate and an exponential tail

Write h = max(1,log β / p). Above the reference crossover the
marked p-th moment of the scaled conditional cube is at most (B p)^p
simultaneously for all integers p ≥ 2 satisfying

    ((R⁴ / β)^p h^(p-2))² ≤ β.

The choice p = 2 gives exactly R¹⁶ ≤ β⁵. The bounds use a single
constant B for all orders, indices, radii and marks. Keep the sparse
event of radius R fixed, estimate the second moment using the new
slice bound, and split the integral at β|Y| = log β.
-/

namespace Aperanton.MarkedWilsonMomentsFromTheThreeDimensionalSliceEstimate4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.SparseWilsonCubeCorrelators4D (slope slope_pos box)
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D (F₂)
open Aperanton.NormalizedSparseWilsonAnnulus4D
  (restrictMean retained retained_bound measurable_retained)
open Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D (restrictedMoment full_change)
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D (su2_annulus)
open Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D
  (markedDensity marked_integral marked_integrable)
open Aperanton.ProjectedMarkOnInnerWilsonBallMoments4D (marked_product_integrable)
open Aperanton.FiniteDyadicTestsForAllIntermediateWilsonRadii4D (marked_power_scale)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (prob_nn raw raw_nonneg raw_anti halfSide half_side linear_cap cont four sparse_tail unit_bound)
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
  (prob targetSet target_open target_mass cubeSource cube_continuous cube_bounded
    marked_second signal_factor schedule_lower)
open Aperanton.HigherMarkedWilsonOrdersBeyondTheFourthRootOfTheCoupling4D
  (Y exp_power exponential domination)
open Aperanton.WilsonShellEnergyThroughTheSixteenthRootOfTheCoupling4D
  (restricted constant_pos)
open Aperanton.TheIntegerMarginInTheSparseWilsonAnnulusCap4D (all_radii)
open Aperanton.SU2StapledNormalizer4D (chi)

set_option autoImplicit false
noncomputable section
variable {M m R t p : ℕ} [NeZero M] {β ε : ℝ}
local notation "Ω" => (Link4D (cube4 M) → SU2Group)
variable {S D : Set (Link4D (cube4 M) → SU2Group)}
def level (β : ℝ) (p : ℕ) := max 1 (Real.log β / p)

def window (β : ℝ) (R p : ℕ) :=
  (((R : ℝ)^4 / β) ^ p * level β p ^ (p - 2)) ^ 2 ≤ β

theorem second_window (hb : 0 < β) :
    window β R 2 ↔ (R : ℝ) ^ 16 ≤ β ^ 5 := by
  unfold window
  rw [show (2:ℕ) - 2 = 0 by decide,pow_zero,mul_one,←pow_mul,div_pow,←pow_mul,
    div_le_iff₀ (by positivity),←pow_succ']

theorem threshold {x : ℝ} (hb : 0 < β) (hx : 0 ≤ x) (hp : 2 ≤ p)
    (ht : β ≤ (2 * (t : ℝ)) ^ 16) (h : window β R p) :
    ((R : ℝ) ^ 4 / β) ^ p * x^p ≤
      256 * (2 * (p : ℝ)) ^ p * ((t : ℝ) ^ 8 * x^2 + Real.exp x) := by
  let z := ((R : ℝ)^4 / β)^p
  let u := level β p
  have h₁ : 1 ≤ u := le_max_left _ _
  have hu := zero_le_one.trans h₁
  have hz : 0 ≤ z := by unfold z; positivity
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp₀ : (0 : ℝ) < p := zero_lt_one.trans_le hp'
  have hw : (z * u ^ (p - 2))^2 ≤ β := h
  rcases le_total x (Real.log β) with h'|h'
  · have hl : x ≤ p * u := h'.trans ((div_le_iff₀' hp₀).mp (le_max_right _ _))
    have hk : z * u ^ (p-2) ≤ 256 * (t:ℝ)^8 := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      exact (hw.trans ht).trans_eq (by ring)
    have hm : (p:ℝ)^(p-2) ≤ (2 * (p:ℝ))^p :=
      (pow_le_pow_right₀ hp' (Nat.sub_le _ _)).trans
        (pow_le_pow_left₀ hp₀.le (by linarith only [hp₀]) _)
    calc
      z * x^p = z * (x^(p-2) * x^2) := by rw [←pow_add,Nat.sub_add_cancel hp]
      _ ≤ z * (((p:ℝ) * u)^(p-2) * x^2) := by gcongr
      _ = (z * u^(p-2)) * (p:ℝ)^(p-2) * x^2 := by rw [mul_pow]; ring
      _ ≤ 256 * (t:ℝ)^8 * (2 * (p:ℝ))^p * x^2 := by gcongr
      _ ≤ _ := by
        linarith only [mul_nonneg (show 0 ≤ (2 * (p:ℝ))^p by positivity) (Real.exp_pos x).le]
  have he : z ≤ Real.exp (x/2) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.exp_pos _).le
    have hy := pow_le_pow_left₀ hz
      (le_mul_of_one_le_right hz (one_le_pow₀ h₁ (n := p-2))) 2
    rw [←Real.exp_nat_mul]
    refine (hy.trans hw).trans ?_
    rw [←Real.log_le_iff_le_exp hb]
    push_cast
    linarith only [h',hx]
  have h₂ : x^p ≤ (2 * (p:ℝ))^p * Real.exp (x/2) := by
    simpa using exp_power hx (show 1 ≤ p by omega) (le_refl 1) (le_refl p)
  calc
    z * x^p ≤ Real.exp (x/2) * ((2 * (p:ℝ))^p * Real.exp (x/2)) :=
      mul_le_mul he h₂ (by positivity) (Real.exp_pos _).le
    _ = (2 * (p:ℝ))^p * Real.exp x := by rw [mul_left_comm,←Real.exp_add,add_halves]
    _ ≤ _ := mul_le_mul (le_mul_of_one_le_left (by positivity) (by norm_num))
      (le_add_of_nonneg_left (by positivity)) (Real.exp_pos _).le (by positivity)

theorem direct {y : ℝ} (hb : 0 < β) (hp : 2 ≤ p)
    (ht : β ≤ (2 * (t : ℝ)) ^ 16) (h : window β R p) :
    ((R : ℝ) ^ 4 * |y|) ^ p ≤ 256 * (2 * (p : ℝ)) ^ p *
      ((t : ℝ) ^ 8 * (β * |y|) ^ 2 + Real.exp (β * |y|)) := by
  have hs := threshold hb (show 0 ≤ β * |y| by positivity) hp ht h
  rw [←mul_pow,div_mul_eq_mul_div,show (R:ℝ)^4 * (β * |y|) / β = (R:ℝ)^4 * |y| by
    field_simp] at hs
  exact hs


theorem choose_scale (hb : 1 ≤ β) :
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ^ 16 ≤ β ∧ β ≤ (2 * (t : ℝ)) ^ 16 := by
  obtain ⟨n,hn⟩ := exists_nat_gt β
  have h : ∃ m : ℕ, β < (m:ℝ)^16 := ⟨n,hn.trans_le
    (le_self_pow₀ (hb.trans hn.le) (by decide : 16 ≠ 0))⟩
  have hm := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    rw [he] at hm
    norm_num at hm
    linarith only [hm,hb]
  | succ t =>
    rw [he] at hm
    have ht : 1 ≤ t := by
      by_contra! h'
      rw [show t = 0 by omega] at hm
      norm_num at hm
      linarith only [hm,hb]
    exact ⟨t,ht,le_of_not_gt (Nat.find_min h (show t < Nat.find h by omega)),
      hm.le.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast
        (show t+1 ≤ 2*t by omega)) _)⟩


abbrev baseline := WilsonShellEnergyThroughTheSixteenthRootOfTheCoupling4D.constant

def C := 256 * (2 * (baseline + 4) + (3 + Real.exp 50))

theorem C_ge : 1 ≤ C := by
  unfold C baseline
  linarith only [constant_pos,Real.exp_pos 50]

/-! ## Transfer the two integrals to every measurable mark -/

theorem dominated {X Z : Ω → ℝ} (hS : MeasurableSet S) (hD : MeasurableSet D)
    (hx : Measurable X) (hn : ∀ U, 0 ≤ X U) {H A B : ℝ} (hc : ∀ U, X U ≤ H)
    (_ha : 0 ≤ A) (_hb : 0 ≤ B) (hz : ∀ U, 0 ≤ Z U)
    (h : ∀ U, Z U ≤ A * (B * X U ^ 2 + Real.exp (X U))) :
    let T := ymExpect4D SU2Group chi β (cube4 M)
    restrictMean T S (D.indicator Z) ≤ A *
      (B * restrictMean T S (Set.univ.indicator fun U ↦ (X U)^2) +
        restrictMean T S (Set.univ.indicator fun U ↦ Real.exp (X U))) := by
  intro T
  let w := markedDensity chi β S Set.univ
  let μ := linkHaar4D SU2Group (cube4 M)
  have hi : Integrable (fun U ↦ w U * (X U)^2) μ :=
    marked_product_integrable cont β hS MeasurableSet.univ (hx.pow_const 2)
      (B := H^2) (fun U ↦ (abs_of_nonneg (sq_nonneg _)).trans_le
        (pow_le_pow_left₀ (hn U) (hc U) 2))
  have hj : Integrable (fun U ↦ w U * Real.exp (X U)) μ :=
    marked_product_integrable cont β hS MeasurableSet.univ (Real.continuous_exp.measurable.comp hx)
      (B := Real.exp H) (fun U ↦ (abs_of_pos (Real.exp_pos _)).trans_le
        (Real.exp_le_exp.mpr (hc U)))
  have hw (U) : 0 ≤ w U := (marked_integrable cont β hS MeasurableSet.univ).2.1 U
  unfold T
  simp only [←marked_integral cont]
  refine (integral_mono_of_nonneg
    (Eventually.of_forall fun U ↦ mul_nonneg ((marked_integrable cont β hS hD).2.1 U) (hz U))
    (((hi.const_mul B).add hj).const_mul A) (Eventually.of_forall fun U ↦ ?_)).trans_eq ?_
  · refine (mul_le_mul (domination hS U) (h U) (hz U) (hw U)).trans_eq ?_
    change w U * (A * (B * X U ^ 2 + Real.exp (X U))) =
      A * (B * (w U * X U^2) + w U * Real.exp (X U))
    ring
  rw [integral_const_mul,integral_add' (hi.const_mul B) hj,integral_const_mul]

theorem from_inner (he : M = 2 * m) (hm : 2 ≤ m) (ht : 1 ≤ t) (htR : t ≤ R)
    (hM : 12 * t ^ 2 ≤ M) (hb : (t : ℝ) ^ 16 ≤ β)
    (hS : IsOpen S) (hs : 1 / 2 ≤ prob chi β S) (hc : β ^ 3 * prob chi β Sᶜ ≤ 1)
    (hd : prob chi β Sᶜ ≤ Real.exp (-(1024 * β))) (hD : MeasurableSet D)
    (hbt : β ≤ (2 * (t : ℝ)) ^ 16) (hp : 2 ≤ p) (h : window β R p) :
    restrictMean (ymExpect4D SU2Group chi β (cube4 M)) S (D.indicator
      fun U ↦ ((R : ℝ) ^ 4 * |Y β R S U|) ^ p) ≤ (C * 2 * p) ^ p := by
  have hR := ht.trans htR
  have hv := lt_of_lt_of_le (by positivity) hb
  let X (U : Ω) := β * |Y β R S U|
  let T := ymExpect4D SU2Group chi β (cube4 M)
  have hf := (continuous_plaqCubeCellField cont (0 : Site4D (cube4 M))).measurable
  have hx : Measurable X :=
    measurable_const.mul (measurable_retained cont β R hS.measurableSet hf).abs
  have hm' (U : Ω) : X U ≤ 2 * β := by
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left
      (retained_bound cont β hR hS.measurableSet hf unit_bound U) hv.le
  have hz : (t:ℝ)^8 * restrictMean T S (Set.univ.indicator fun U ↦ X U ^ 2) ≤
      2 * (baseline + 4) := by
    have hy := marked_second cont β hR hS MeasurableSet.univ
      (continuous_plaqCubeCellField cont 0) unit_bound
    rw [marked_power_scale cont,signal_factor cont,←pow_mul] at hy
    have h₁ : restrictMean T S (Set.univ.indicator fun U ↦ |Y β R S U|^2) ≤ raw β S R :=
      le_of_mul_le_mul_left hy (by positivity : 0 < (R:ℝ)^8)
    unfold T X
    rw [marked_power_scale cont]
    have h₂ := h₁.trans (raw_anti β hS.measurableSet htR)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (sq_nonneg β))
      (by positivity)).trans (restricted he hm ht hM hb hS hs hc)
  have h₃ : restrictMean T S (Set.univ.indicator fun U ↦ Real.exp (X U)) ≤
      3 + Real.exp 50 := exponential he hm hR hv hS.measurableSet hd
  refine (dominated (β := β) hS.measurableSet hD hx (fun U ↦ by unfold X; positivity) hm'
    (A := 256 * (2 * (p:ℝ))^p) (B := (t:ℝ)^8) (by positivity) (by positivity)
    (fun _ ↦ by positivity) (fun U ↦ direct (y := Y β R S U) hv hp hbt h)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hz h₃) (by positivity)).trans ?_
  have hn := le_self_pow₀ C_ge (show p ≠ 0 by omega)
  rw [show C * 2 * p = C * (2 * p) by ring,mul_pow C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (by positivity))
  unfold C
  exact le_of_eq (by ring)

theorem marked (M : ℕ) [NeZero M] (he : 0 < ε)
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {u : ℕ → ℝ} (hu : ∀ i, -faithfulOneLoopSlope F₂ ≤ u i)
    (ht : Tendsto u atTop (𝓝 0)) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ u
    ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
      ∀ p : ℕ, 2 ≤ p → window (b j) R p →
      ∀ D : Set (Link4D (box M j) → SU2Group), MeasurableSet D →
        let S := targetSet M ε j R
        let X := fun U ↦ (R : ℝ) ^ 4 * |retained F₂.wilsonPlaq (b j) R S (cubeSource M j) U|
        let T := ymExpect4D SU2Group F₂.wilsonPlaq (b j) (box M j)
        restrictMean T S (D.indicator fun U ↦ X U ^ p) ≤ (C * 2 * p)^p := by
  intro b
  obtain ⟨A,_,hcap⟩ := linear_cap hb hu ht
  filter_upwards [all_radii M he,sparse_tail M he,target_mass M he,
    (SparseWilson.grows (slope_pos F₂)).eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (12*A))]
      with j h₁ h₂ h₃ hh hA
  intro R hR p hp h D hD S X T
  have hl : slope F₂ * j ≤ b j :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (slope_pos F₂).le).trans (schedule_lower hb hu j)
  have hg : 1 ≤ b j := hh.trans hl
  have hm : 12 * b j ≤ ↑(2 * halfSide M j : ℕ) := by
    refine le_trans (mul_le_mul_of_nonneg_left (hcap j) (by norm_num : (0:ℝ) ≤ 12)) ?_
    refine le_trans ?_ (half_side M j)
    rw [sq,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hA]) (by positivity)
  have hf : 2 ≤ halfSide M j := by
    have h' : (4:ℝ) ≤ ↑(2 * halfSide M j : ℕ) := by linarith only [hg,hm]
    have h'' : 4 ≤ 2 * halfSide M j := by exact_mod_cast h'
    omega
  have hr : b j ≤ (R:ℝ)^4 := by
    rw [four] at hR
    linarith only [hR,hg]
  obtain ⟨t,ht₁,htb,hbt⟩ := choose_scale hg
  have hh' : (1:ℝ) ≤ t := by exact_mod_cast ht₁
  have hrt : t ≤ R := by
    exact_mod_cast (le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Nat.cast_nonneg _)
      ((pow_le_pow_right₀ hh' (by decide : 4 ≤ 16)).trans (htb.trans hr)))
  have hm' : 12 * t^2 ≤ 2 * halfSide M j := by
    exact_mod_cast (mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hh' (by decide : 2 ≤ 16)).trans htb)
      (by norm_num : (0:ℝ) ≤ 12)).trans hm
  exact from_inner rfl hf ht₁ hrt hm' htb (target_open M ε j R) (h₃ _ hl R hR)
    (h₁ _ hl R).2 (h₂ _ hl R hR) hD hbt hp h

end
end Aperanton.MarkedWilsonMomentsFromTheThreeDimensionalSliceEstimate4D
