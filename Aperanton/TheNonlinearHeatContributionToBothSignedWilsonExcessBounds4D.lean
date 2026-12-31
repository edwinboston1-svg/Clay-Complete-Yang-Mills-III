/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.EquipartitionAndTheSignOfTheLeadingMagneticExcessOnWilsonCrossings4D
import Aperanton.SignedHeatIntegralsAndTheDriftOfTheFirstWilsonCrossings4D

/-!
# Heat cancellation on both intervals of the leading magnetic excess

Use the same heat depth parameter on both sides and on both pieces of
the comparison. The force factor stays inside the integral. The baseline
at 187/1000 enters with a favourable sign by Wilson doubling.

After multiplication by the square of the starting coupling the charge
outside the nonlinear heat terms is at most a geometric sequence times
the length. This includes arbitrarily short intervals and uses no
hypothesis on the growth of the crossings.
-/

namespace Aperanton.TheNonlinearHeatContributionToBothSignedWilsonExcessBounds4D

open Finset Filter MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (speed logWeight)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D (coefficients)
open Aperanton.SignedRetainedEnergyBeyondTheReserveOfTheWilsonCrossings4D (weight_lt)
open Aperanton.SignedCancellationBetweenSuccessiveWilsonBoxesAlongTheTwoLoopSteps4D
  (increment increment_pos)
open Aperanton.EquipartitionOfTheWilsonActionByVariationOfTheAdjointGreenSum4D (errorFactor)
open Aperanton.TheForceCorrectionInTheProjectedWilsonSeamOverAnExactTwoLoopAdvance4D
  (magnetic magnetic_eq magnetic_cont work forceFactor cooling cooling_bounds excess)
open Aperanton.ThresholdCrossingAndExactAdvancesFromTheSignedWilsonMagneticIntegral4D
  (tested charge budget)
open Aperanton.EquipartitionAndTheSignOfTheLeadingMagneticExcessOnWilsonCrossings4D
  (size test_data coupling_bound)
open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
  (nonlinear signed_uniform)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D (traceError)
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D (radius)
open Aperanton.SignedHeatIntegralsAndTheDriftOfTheFirstWilsonCrossings4D
  (integrated_response radius_fits)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (margin margin_pos)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "U" => increment base
local notation "w" => logWeight
local notation "q" => ((1 : ℝ) / 8)

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N]
local notation "L" => dyadicConfBase N
local notation "err" => traceError (4*N)

def ceiling := 1 + 512 * 50000 * (N:ℝ)^4 * U / margin

omit [NeZero N] in
theorem ceiling_one : 1 ≤ ceiling N := by
  have hh := increment_pos (by norm_num : (0:ℝ) < base)
  have hm := margin_pos
  unfold ceiling
  exact le_add_of_nonneg_right (by positivity)

private theorem poly (j : ℕ) : errorFactor j ≤ 50000 * 4 ^ j := by
  have h : (j:ℝ) + 1 ≤ 2 ^ j := by
    exact_mod_cast (show j + 1 ≤ 2 ^ j from Nat.lt_two_pow_self)
  rw [show (4:ℝ) = 2 ^ 2 by norm_num,← pow_mul,mul_comm 2 j,pow_mul]
  have hp := pow_le_pow_left₀ (by positivity) h 2
  unfold errorFactor
  nlinarith only [hp, Nat.cast_nonneg (α := ℝ) j, sq_nonneg (j:ℝ)]

theorem tested_ceiling (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80)
    {k : ℕ} {u v : ℝ} (h : tested N k u v) : u ≤ ceiling N * 16 ^ k := by
  have hh := increment_pos (by norm_num : (0:ℝ) < base)
  have hm := margin_pos
  have he : errorFactor (k/2) ≤ 50000 * (2:ℝ)^k := by
    apply (poly (k/2)).trans
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
  refine (coupling_bound N hN hs h).trans (max_le ?_ ?_)
  · exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (8:ℝ) ≤ 16) k).trans
      (le_mul_of_one_le_left (by positivity) (ceiling_one N))
  have hs' : size N k ≤ 512 * 50000 * (N:ℝ)^4 * 16^k := by
    unfold size
    rw [show (16:ℝ) = 2*8 by norm_num,mul_pow]
    linear_combination 512 * (N:ℝ)^4 * (8:ℝ)^k * he
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs' hh.le) hm.le).trans ?_
  unfold ceiling
  rw [add_mul,one_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  exact le_of_eq (by ring)

def heatWork (k : ℕ) (u v : ℝ) :=
  ∫ t in u..v, forceFactor t * nonlinear (2 * L k) k t

def heatCooling (k : ℕ) (u : ℝ) :=
  (∫ t in base..u, nonlinear (L k) k t) - ∫ t in base..u, nonlinear (2 * L k) k t

def heatExcess (k : ℕ) (u v : ℝ) :=
  heatWork N k u v - (v-u) * (1 + (q-w)/u) * heatCooling N k u / speed

omit [NeZero N] in
private theorem dims (hN : 2 ≤ N) (k : ℕ) :
    2 ≤ L k ∧ 2 * L k ≤ 2 ^ k * (4*N) ∧ 2 * (2 * L k) ≤ 2 ^ k * (4*N) := by
  have hh : 2 ≤ L k := hN.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  have he : 2 * (2 * L k) = 2 ^ k * (4*N) := by unfold dyadicConfBase; ring
  exact ⟨hh,by omega,he.le⟩

private theorem force_bound {t : ℝ} (ht : base ≤ t) :
    |forceFactor t| ≤ 2 := by
  have hp : 0 < t := lt_of_lt_of_le (by norm_num) ht
  unfold forceFactor
  rw [abs_of_pos (by positivity)]
  linarith only [div_le_self (by norm_num : (0:ℝ) ≤ 1)
    (show 1 ≤ 8*t by linarith only [ht])]

theorem work_trace (hN : 2 ≤ N) {k : ℕ} (hr : radius k ≤ L k)
    {u v : ℝ} (hu : base ≤ u) (hv : u ≤ v) :
    |work N k u v - heatWork N k u v| ≤ 414 * err k * (v-u) := by
  obtain ⟨hl,_,hh⟩ := dims N hN k
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hf : ContinuousOn forceFactor (Set.uIcc u v) := by
    rw [Set.uIcc_of_le hv]
    have he (t) (h : t ∈ Set.Icc u v) : (8:ℝ) * t ≠ 0 := by
      have := hp.trans_le h.1
      positivity
    exact continuousOn_const.add (continuousOn_const.div
      (continuousOn_const.mul continuousOn_id) he)
  have hi (t : ℝ) (h : base ≤ t) :=
    (integrated_response (2 * L k) k (4*N) (by omega) (by omega) hh h).1
  have hm := (magnetic_cont N k).intervalIntegrable u v (μ := volume)
  have hn := ((hi u hu).symm.trans (hi v (hu.trans hv))).continuousOn_mul hf
  have h (t : ℝ) (ht : t ∈ Set.uIoc u v) :
      ‖magnetic N k t - forceFactor t * nonlinear (2 * L k) k t‖ ≤ 414 * err k := by
    rw [Set.uIoc_of_le hv] at ht
    have ht' := hu.trans ht.1.le
    rw [Real.norm_eq_abs,magnetic_eq N k (hp.trans ht.1),← mul_sub,abs_mul]
    refine (mul_le_mul (force_bound ht') (signed_uniform (by omega : 2 ≤ 2 * L k)
      (by omega : radius k ≤ 2 * L k) hh (by linarith only [ht'] : 1/10 ≤ t))
      (abs_nonneg _) (by norm_num)).trans_eq ?_
    ring
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ magnetic N k t - forceFactor t * nonlinear (2 * L k) k t) h
  rw [intervalIntegral.integral_sub hm hn,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hv)] at he
  exact he

theorem cooling_trace (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80)
    {k : ℕ} (hr : radius k ≤ L k) {u : ℝ} (hu : base ≤ u) :
    heatCooling N k u - cooling N k u ≤ 414 * err k * u := by
  obtain ⟨hl,hq,hh⟩ := dims N hN k
  have ha := (abs_le.mp (integrated_response (L k) k (4*N) hl hr hq hu).2).1
  have hb := (abs_le.mp (integrated_response (2 * L k) k (4*N) (by omega) (by omega)
    hh hu).2).2
  have hx : 0 ≤ cooling N k base :=
    (div_nonneg (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _)
      (by norm_num : (0:ℝ) ≤ 2)).trans (cooling_bounds N hs le_rfl
        (SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D.start_floor N k)).1
  have he : 0 ≤ err k := by unfold traceError; positivity
  unfold cooling at hx
  unfold heatCooling cooling
  linear_combination ha + hb + hx + 414 * base * he

private theorem comparison (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80)
    {k : ℕ} (hr : radius k ≤ L k) {u v : ℝ} (hu : base ≤ u) (hv : u ≤ v) :
    excess N k u v - heatExcess N k u v ≤
      414 * (1 + 1/speed) * (1+u) * err k * (v-u) := by
  have ht := (abs_le.mp (work_trace N hN hr hu hv)).2
  have hc := cooling_trace N hN hs hr hu
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hs' := coefficients.2
  have hw := coefficients.1
  have he : 0 ≤ err k := by unfold traceError; positivity
  have hd := sub_nonneg.mpr hv
  have hq := sub_pos.mpr weight_lt
  have hm := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (v-u) * (1 + (q-w)/u) / speed by positivity)
  have ha : (1 + (q-w)/u) * u ≤ 1 + u := by
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [hw]
  have hb := mul_le_mul_of_nonneg_left ha
    (show 0 ≤ 414 * err k * (v-u) / speed by positivity)
  unfold excess heatExcess
  simp only [div_eq_mul_inv] at hm hb ⊢
  linear_combination ht + hm + hb + 414 * mul_nonneg (mul_nonneg hp.le he) hd

private theorem geometric (k : ℕ) :
    ((16:ℝ)^k)^3 * Real.exp (k * (-27:ℝ)) ≤ (1/2:ℝ)^k := by
  have h : (8192:ℝ) ≤ Real.exp 27 := by
    have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    have hp := pow_le_pow_left₀ (by norm_num) he 27
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    exact le_trans (by norm_num) hp
  rw [Real.exp_nat_mul,Real.exp_neg,← pow_mul,mul_comm k 3,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [h]

def coefficient :=
  414 * (1 + 1/speed) * (1 + ceiling N)^3 *
    ((↑(4*N) : ℝ)^4 * (1 + (↑(4*N) : ℝ)^4))

omit [NeZero N] in
theorem coefficient_nn : 0 ≤ coefficient N := by
  have hp := coefficients.2
  have hc := zero_lt_one.trans_le (ceiling_one N)
  unfold coefficient
  positivity

omit [NeZero N] in
private theorem scaled {k : ℕ} {u : ℝ} (hu : 0 < u) (hc : u ≤ ceiling N * 16 ^ k) :
    u^2 * (414 * (1 + 1/speed) * (1+u) * err k) ≤ coefficient N * (1/2:ℝ)^k := by
  have hp := coefficients.2
  have hb := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16) (n := k)
  have hh : 1 + u ≤ (1 + ceiling N) * 16 ^ k := by
    rw [add_mul,one_mul]
    exact add_le_add hb hc
  have h : u^2 * (1+u) ≤ ((1 + ceiling N) * 16 ^ k)^3 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hh 3)
    nlinarith only [hu, sq_nonneg u]
  have he : 0 ≤ err k := by unfold traceError; positivity
  refine le_trans (b := coefficient N * (((16:ℝ)^k)^3 * Real.exp (k * (-27:ℝ)))) ?_
    (mul_le_mul_of_nonneg_left (geometric k) (coefficient_nn N))
  have hm := mul_le_mul_of_nonneg_right h
    (show 0 ≤ 414 * (1 + 1/speed) * err k by positivity)
  unfold coefficient
  unfold traceError at hm ⊢
  linear_combination hm

/-- One coefficient for all tested intervals, including arbitrarily short
ones. Only the nonlinear Wilson response remains on the right. -/
theorem tested_heat_residual (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80)
    {k : ℕ} (hr : radius k ≤ L k) {u v : ℝ} (h : tested N k u v) :
    u^2 * excess N k u v ≤ u^2 * heatExcess N k u v +
      coefficient N * (1/2:ℝ)^k * (v-u) := by
  obtain ⟨hu,hl,hm,_⟩ := test_data N hs h
  have hp : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hv := hl.trans hm.le
  have hc := scaled N hp (tested_ceiling N hN hs h)
  linear_combination u^2 * comparison N hN hs hr hu hv +
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hv)

theorem both_intervals (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80) :
    ∀ᶠ k : ℕ in atTop, ∀ u v : ℝ, tested N k u v →
      u^2 * excess N k u v ≤ u^2 * heatExcess N k u v +
        coefficient N * (1/2:ℝ)^k * charge k u v := by
  filter_upwards [radius_fits N (NeZero.pos N)] with k hr
  intro u v h
  obtain ⟨_,hl,hm,_⟩ := test_data N hs h
  refine (tested_heat_residual N hN hs hr h).trans (add_le_add le_rfl ?_)
  have hc := coefficient_nn N
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold charge
  apply le_mul_of_one_le_left (sub_nonneg.mpr (hl.trans hm.le))
  split
  · exact le_add_of_nonneg_left (by positivity)
  exact le_rfl


end
end Aperanton.TheNonlinearHeatContributionToBothSignedWilsonExcessBounds4D
