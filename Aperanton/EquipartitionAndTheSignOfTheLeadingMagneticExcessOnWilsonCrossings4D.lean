/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThresholdCrossingAndExactAdvancesFromTheSignedWilsonMagneticIntegral4D
import Aperanton.EquipartitionOfTheWilsonActionByVariationOfTheAdjointGreenSum4D

/-!
# The sign of the leading magnetic excess at large coupling

Subtract the two interacting action estimates after multiplying the half
box estimate by two. The site terms and the equipartition terms cancel.
Choosing the heat scale at half the dyadic index bounds the signed slope
times the coupling by a quadratic polynomial times eight to that index.

On either interval tested in root 2695 the final defect exceeds the cap.
A bound on the slope therefore also gives a lower bound on the initial
cooling. Above the explicit scale below, the cooling pays for the entire
force-weighted integral. The last estimate bounds the starting coupling
of every tested interval using the strict gap below the cap at doubling.
-/

namespace Aperanton.EquipartitionAndTheSignOfTheLeadingMagneticExcessOnWilsonCrossings4D

open Finset Filter MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (target speed logWeight)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt coefficients successor dyadic_start)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start start_growth start_floor)
open Aperanton.SignedRetainedEnergyBeyondTheReserveOfTheWilsonCrossings4D (weight_lt)
open Aperanton.SignedMagneticExcessAndTheReflectedWilsonPairAlongTheCrossings4D (endpoint)
open Aperanton.SignedCancellationBetweenSuccessiveWilsonBoxesAlongTheTwoLoopSteps4D
  (increment increment_pos)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D
  (margin margin_pos start_below)
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (EvenPeriods)
open Aperanton.EquipartitionOfTheWilsonActionByVariationOfTheAdjointGreenSum4D
  (action_coefficient errorFactor)
open Aperanton.Klitys (defectSlope meanActionHalf_of_pos meanActionFull_of_pos
  continuous_defectSlope hasDerivAt_swapDefect4D)
open Aperanton.DefectSlopeLocalShift4D (card_site4D_half card_site4D_full)
open Aperanton.TheForceCorrectionInTheProjectedWilsonSeamOverAnExactTwoLoopAdvance4D
  (magnetic magnetic_eq magnetic_cont work forceFactor cooling cooling_bounds excess step_length)
open Aperanton.ThresholdCrossingAndExactAdvancesFromTheSignedWilsonMagneticIntegral4D
  (tested charge budget)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "U" => increment base

/-- Both extensive terms cancel with the volume ratio of the actual boxes. -/
theorem signed_equipartition {l j : ℕ} (hl : 2 ≤ l) (hj : 2 ^ j ≤ l)
    {t : ℝ} (ht : 64 ^ j ≤ t) :
    4 ^ j * t * |defectSlope χ t (2*l)| ≤ 256 * errorFactor j * (l:ℝ)^4 := by
  let _ : NeZero l := ⟨by omega⟩
  have hh : EvenPeriods (boxHalf4D (2*l)) := by
    intro i
    fin_cases i
    · exact ⟨l,rfl,hl⟩
    all_goals exact ⟨2*l,rfl,by omega⟩
  have hf : EvenPeriods (boxFull4D (2*l)) :=
    fun i ↦ ⟨2*l,by fin_cases i <;> rfl,by omega⟩
  have ha := action_coefficient hh ht (by
    intro i; fin_cases i <;> simp [boxHalf4D] <;> omega)
  have hb := action_coefficient hf ht (by
    intro i; fin_cases i <;> simp [boxFull4D] <;> omega)
  rw [card_site4D_half] at ha
  rw [card_site4D_full] at hb
  push_cast at ha hb
  have ht' := lt_of_lt_of_le (by positivity) ht
  rw [defectSlope,meanActionHalf_of_pos χ t (by omega),meanActionFull_of_pos χ t (by omega)]
  rw [← abs_of_pos (by positivity : (0:ℝ) < 4 ^ j),← abs_mul,abs_le] at ha hb
  rw [← abs_of_pos (by positivity : 0 < 4 ^ j * t),← abs_mul,abs_le]
  unfold errorFactor
  constructor
  · linear_combination ha.2 + hb.1 / 2
  linear_combination ha.1 + hb.2 / 2

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N]
local notation "L" => dyadicConfBase N
local notation "x" => start N

def size (k : ℕ) := 512 * errorFactor (k/2) * (N:ℝ)^4 * 8^k

omit [NeZero N] in
theorem size_nn (k : ℕ) : 0 ≤ size N k := by
  unfold size errorFactor
  positivity

private theorem half_powers (k : ℕ) :
    (64:ℝ) ^ (k/2) ≤ 8^k ∧ (2 ^ k : ℝ)^4 ≤ 4^(k/2) * 2 * 8^k := by
  constructor
  · rw [show (64:ℝ) = 8^2 by norm_num,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [show (4:ℝ) = 2^2 by norm_num,show (8:ℝ) = 2^3 by norm_num,
    ← pow_mul,← pow_mul,← pow_mul,← pow_succ,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem signed_rate (hN : 2 ≤ N) (k : ℕ) {t : ℝ} (ht : 8 ^ k ≤ t) :
    t * |defectSlope χ t (2 * L k)| ≤ size N k := by
  have hl : 2 ^ k ≤ L k := Nat.le_mul_of_pos_right _ (NeZero.pos N)
  have hj : 2 ^ (k/2) ≤ L k :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k/2 ≤ k)).trans hl
  have hd : 2 ≤ L k := hN.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  have hh := signed_equipartition hd hj ((half_powers k).1.trans ht)
  unfold dyadicConfBase at hh ⊢
  push_cast at hh
  have hp : 0 ≤ errorFactor (k/2) := by unfold errorFactor; positivity
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 ^ (k/2) by positivity)
  unfold size
  rw [mul_pow] at hh
  linear_combination hh + 256 * errorFactor (k/2) * (N:ℝ)^4 * (half_powers k).2

theorem test_data (hs : A base N ≤ 1 / 80) {k : ℕ} {u v : ℝ}
    (h : tested N k u v) :
    base ≤ u ∧ u ≤ x k ∧ x k < v ∧ v - u ≤ U ∧ cap < A v (2 * L k) := by
  rcases h with ⟨rfl,rfl,h⟩|⟨hu,hl,hm,rfl,_,hc⟩
  · refine ⟨start_floor N k,le_rfl,start_growth N hs k,
      (sub_le_sub h.le le_rfl).trans (step_length (start_floor N k)),?_⟩
    rw [endpoint N hs k]
    exact cap_lt
  rw [successor] at hc
  exact ⟨hu,hl.le,hm,step_length hu,hc⟩

theorem gain (hN : 2 ≤ N) {k : ℕ} {u a v : ℝ} (ht : 8 ^ k ≤ u)
    (ha : u ≤ a) (hv : a ≤ v) :
    A v (2 * L k) - A a (2 * L k) ≤ size N k / u * (v - a) := by
  have hp : 0 < u := lt_of_lt_of_le (by positivity) ht
  let s (t : ℝ) := defectSlope χ t (2 * L k)
  have hc : Continuous s := continuous_defectSlope (continuous_charPlaq G su2FundRep) _
  have hf := hc.intervalIntegrable a v (μ := volume)
  have he : (∫ t in a..v, s t) = A v (2 * L k) - A a (2 * L k) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ A t (2 * L k)) ?_ hf
    intro t h
    rw [Set.uIcc_of_le hv] at h
    exact hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq
      (hp.trans_le (ha.trans h.1)) (NeZero.pos _)
  have h : (∫ t in a..v, s t) ≤ ∫ _ in a..v, size N k / u := by
    refine intervalIntegral.integral_mono_on hv hf intervalIntegrable_const ?_
    intro t h
    have hl := ha.trans h.1
    refine (le_abs_self _).trans ((le_div_iff₀' hp).mpr ?_)
    exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans (signed_rate N hN k (ht.trans hl))
  rwa [he,intervalIntegral.integral_const,smul_eq_mul,mul_comm (v-a)] at h

theorem work_upper (hN : 2 ≤ N) {k : ℕ} {u v : ℝ} (ht : 8 ^ k ≤ u) (hv : u ≤ v) :
    work N k u v ≤ 2 * (size N k / u) * (v-u) := by
  have hp : 1 ≤ u := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8)).trans ht
  have hu := zero_lt_one.trans_le hp
  have h : work N k u v ≤ ∫ _ in u..v, 2 * (size N k / u) := by
    refine intervalIntegral.integral_mono_on hv
      ((magnetic_cont N k).intervalIntegrable _ _) intervalIntegrable_const ?_
    intro t h
    have hx := hu.trans_le h.1
    have hh : forceFactor t ≤ 2 := by
      unfold forceFactor
      have he := div_le_self (by norm_num : (0:ℝ) ≤ 1)
        (show 1 ≤ 8*t by linarith only [hp,h.1])
      linarith only [he]
    have hf : 0 < forceFactor t := by unfold forceFactor; positivity
    rw [magnetic_eq N k hx]
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) hf.le).trans ?_
    refine mul_le_mul hh ((le_div_iff₀' hu).mpr ?_) (abs_nonneg _) (by norm_num)
    exact (mul_le_mul_of_nonneg_right h.1 (abs_nonneg _)).trans
      (signed_rate N hN k (ht.trans h.1))
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm (v-u)] at h

/-- The bound uses the lower estimate for cooling obtained at the same
coupling as the one used to estimate the signed integral. -/
theorem leading_upper (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80)
    {k : ℕ} {u v : ℝ} (h : tested N k u v) (ht : 8 ^ k ≤ u) :
    speed * excess N k u v ≤ ((2 * speed + U) * (size N k / u) - cap) * (v-u) := by
  obtain ⟨hu,hl,hm,hd,hc⟩ := test_data N hs h
  have hv := hl.trans hm.le
  have hw := work_upper N hN ht hv
  have hg := gain N hN ht le_rfl hv
  have hp : 0 < u := lt_of_lt_of_le (by positivity) ht
  have hr := div_nonneg (size_nn N k) hp.le
  have hh := (cooling_bounds N hs hu hl).1
  have he : cap - size N k / u * U ≤ cooling N k u := by
    unfold cooling at hh ⊢
    linarith only [hh,hg,hc,mul_le_mul_of_nonneg_left hd hr]
  have hn : 0 ≤ cooling N k u :=
    (div_nonneg (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _)
      (by norm_num : (0:ℝ) ≤ 2)).trans hh
  have hq := mul_nonneg (div_nonneg (sub_pos.mpr weight_lt).le hp.le) hn
  have hδ := sub_nonneg.mpr hv
  unfold excess
  rw [mul_sub,mul_div_cancel₀ _ coefficients.2.ne']
  linear_combination mul_le_mul_of_nonneg_left hw coefficients.2.le +
    mul_le_mul_of_nonneg_right he hδ + mul_nonneg hδ hq

/-- The coefficient zero works simultaneously for short crossings and full advances. -/
theorem both_nonpositive (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80)
    {k : ℕ} {u v : ℝ} (h : tested N k u v) (ht : 8 ^ k ≤ u)
    (hx : (2 * speed + U) * size N k ≤ cap * u) :
    u^2 * excess N k u v ≤ 0 * charge k u v := by
  obtain ⟨_,hl,hm,_⟩ := test_data N hs h
  have hp : 0 < u := lt_of_lt_of_le (by positivity) ht
  have he : (2 * speed + U) * (size N k / u) ≤ cap := by
    rwa [← mul_div_assoc,div_le_iff₀ hp]
  have hh := (leading_upper N hN hs h ht).trans
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sub_nonneg.mpr (hl.trans hm.le)))
  rw [zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (nonpos_of_mul_nonpos_right hh coefficients.2)

theorem coupling_bound (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80)
    {k : ℕ} {u v : ℝ} (h : tested N k u v) :
    u ≤ max (8^k) (size N k * U / margin) := by
  obtain ⟨_,hl,hm,hd,hc⟩ := test_data N hs h
  rcases le_total u (8^k) with he|he
  · exact he.trans (le_max_left _ _)
  have hu : 0 < u := lt_of_lt_of_le (by positivity) he
  have hb : A (x k) (2 * L k) ≤ cap - margin :=
    start_below (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hs k)
  have hg := (gain N hN he hl hm.le).trans (mul_le_mul_of_nonneg_left
    ((sub_le_sub le_rfl hl).trans hd) (div_nonneg (size_nn N k) hu.le))
  have hq : margin ≤ size N k / u * U := by linarith only [hb,hc,hg]
  rw [div_mul_eq_mul_div,le_div_iff₀ hu] at hq
  exact ((le_div_iff₀' margin_pos).mpr hq).trans (le_max_right _ _)


end
end Aperanton.EquipartitionAndTheSignOfTheLeadingMagneticExcessOnWilsonCrossings4D
