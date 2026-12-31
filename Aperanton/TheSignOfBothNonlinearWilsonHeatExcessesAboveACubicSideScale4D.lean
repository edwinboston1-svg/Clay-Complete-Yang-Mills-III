/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.UniformCubicQuarticAndGreenVariationInTheSignedWilsonHeatResponse4D

/-!
# The nonlinear Wilson heat excess at and above a cubic power of the side

Use a single comparison time on both interacting tori. The signed
nonlinear integral is bounded at its original depth. The cap at its
upper endpoint gives a lower bound on the nonlinear cooling integral
at the lower endpoint. Both estimates keep the length of the interval.

The final sign estimate needs a starting coupling at least a fixed
multiple of the cube of the dyadic side. The coefficient of this
multiple depends only on the base side.
-/

namespace Aperanton.TheSignOfBothNonlinearWilsonHeatExcessesAboveACubicSideScale4D

open Finset Filter MeasureTheory
open scoped Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D (speed logWeight)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D (cap coefficients)
open Aperanton.SignedRetainedEnergyBeyondTheReserveOfTheWilsonCrossings4D (weight_lt)
open Aperanton.SignedCancellationBetweenSuccessiveWilsonBoxesAlongTheTwoLoopSteps4D
  (increment increment_pos)
open Aperanton.TheForceCorrectionInTheProjectedWilsonSeamOverAnExactTwoLoopAdvance4D
  (cooling cooling_bounds forceFactor)
open Aperanton.ThresholdCrossingAndExactAdvancesFromTheSignedWilsonMagneticIntegral4D
  (tested charge)
open Aperanton.EquipartitionAndTheSignOfTheLeadingMagneticExcessOnWilsonCrossings4D (test_data)
open Aperanton.TheNonlinearHeatContributionToBothSignedWilsonExcessBounds4D
  (heatWork heatCooling heatExcess tested_ceiling ceiling ceiling_one)
open Aperanton.UniformCubicQuarticAndGreenVariationInTheSignedWilsonHeatResponse4D
  (nonlinear_bound signed_thermal_bound)
open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D (nonlinear)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D (traceError)
open Aperanton.TheAdjointDirichletFormOnTheFourDimensionalWilsonTorus4D (radius)
open Aperanton.SignedHeatIntegralsAndTheDriftOfTheFirstWilsonCrossings4D
  (integrated_response radius_fits initial_decay)
open Aperanton.Klitys (defectSlope hasDerivAt_swapDefect4D continuous_defectSlope)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "U" => increment base
local notation "w" => logWeight
local notation "q" => ((1 : ℝ) / 8)

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N]
local notation "L" => dyadicConfBase N
local notation "err" => traceError (4 * N)

def rate (k m : ℕ) (u : ℝ) := 256 * 272793 * (L k : ℝ) ^ 4 / (4 ^ m * u)

omit [NeZero N] in
private theorem dims (hN : 2 ≤ N) (k : ℕ) :
    2 ≤ L k ∧ 2 * L k ≤ 2 ^ k * (4 * N) ∧ 2 * (2 * L k) ≤ 2 ^ k * (4 * N) := by
  have hh : 2 ≤ L k := hN.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  have he : 2 * (2 * L k) = 2 ^ k * (4 * N) := by unfold dyadicConfBase; ring
  exact ⟨hh,by omega,he.le⟩

omit [NeZero N] in
private theorem rate_le {k m : ℕ} {u t : ℝ} (hu : 0 < u) (ht : u ≤ t) :
    rate N k m t ≤ rate N k m u :=
  div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left ht (by positivity))

theorem nonlinear_work (hN : 2 ≤ N) {k m : ℕ} (hm : 2 ^ m ≤ L k) (hr : radius k ≤ L k)
    {u v : ℝ} (hu : 64 ^ m ≤ u) (hv : u ≤ v) :
    |heatWork N k u v| ≤ 2 * (rate N k m u + 207 * err k) * (v - u) := by
  obtain ⟨hl,_,hh⟩ := dims N hN k
  have hp : 1 ≤ u := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 64)).trans hu
  have h (t : ℝ) (ht : t ∈ Set.uIoc u v) :
      ‖forceFactor t * nonlinear (2 * L k) k t‖ ≤ 2 * (rate N k m u + 207 * err k) := by
    rw [Set.uIoc_of_le hv] at ht
    have ht' := hp.trans ht.1.le
    have hf : |forceFactor t| ≤ 2 := by
      have ha := zero_lt_one.trans_le ht'
      unfold forceFactor
      rw [abs_of_pos (by positivity)]
      linarith only [div_le_self (by norm_num : (0:ℝ) ≤ 1)
        (show 1 ≤ 8 * t by linarith only [ht'])]
    have hb := nonlinear_bound hl hm (hu.trans ht.1.le) (by omega : radius k ≤ 2 * L k) hh
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul hf (hb.trans (add_le_add
      (rate_le N (zero_lt_one.trans_le hp) ht.1.le) le_rfl)) (abs_nonneg _) (by norm_num)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ forceFactor t * nonlinear (2 * L k) k t) h
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hv)] at he
  exact he

theorem gain (hN : 2 ≤ N) {k m : ℕ} (hm : 2 ^ m ≤ L k)
    {u v : ℝ} (hu : 64 ^ m ≤ u) (hv : u ≤ v) :
    A v (2 * L k) - A u (2 * L k) ≤ rate N k m u * (v - u) := by
  have hp : 0 < u := lt_of_lt_of_le (by positivity) hu
  let s (t : ℝ) := defectSlope χ t (2 * L k)
  have hc : Continuous s := continuous_defectSlope (continuous_charPlaq G su2FundRep) _
  have hf := hc.intervalIntegrable u v (μ := volume)
  have he : (∫ t in u..v, s t) = A v (2 * L k) - A u (2 * L k) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ A t (2 * L k)) ?_ hf
    intro t h
    rw [Set.uIcc_of_le hv] at h
    exact hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq
      (hp.trans_le h.1) (NeZero.pos _)
  have h : (∫ t in u..v, s t) ≤ ∫ _ in u..v, rate N k m u := by
    refine intervalIntegral.integral_mono_on hv hf intervalIntegrable_const ?_
    intro t h
    have ht := hp.trans_le h.1
    refine (le_abs_self _).trans (le_trans ?_ (rate_le N hp h.1))
    exact (le_div_iff₀' (by positivity : 0 < 4 ^ m * t)).mpr
      (signed_thermal_bound (dims N hN k).1 hm (hu.trans h.1))
  rwa [he,intervalIntegral.integral_const,smul_eq_mul,mul_comm (v - u)] at h

theorem lower_cooling (hN : 2 ≤ N) {k : ℕ} (hr : radius k ≤ L k)
    {u : ℝ} (hu : base ≤ u) :
    cooling N k u - heatCooling N k u ≤ A base (L k) + 414 * err k * u := by
  obtain ⟨hl,hq,hh⟩ := dims N hN k
  have ha := (abs_le.mp (integrated_response (L k) k (4 * N) hl hr hq hu).2).2
  have hb := (abs_le.mp (integrated_response (2 * L k) k (4 * N) (by omega) (by omega)
    hh hu).2).1
  have he : 0 ≤ err k := by unfold traceError; positivity
  have hx : 0 ≤ A base (2 * L k) := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  unfold heatCooling cooling
  linear_combination ha + hb + hx + 414 * base * he

/-- A common estimate for the two types of Wilson intervals. The
coefficient of the rate has no dependence on either heat index. -/
theorem joint_estimate (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80)
    {k m : ℕ} (hm : 2 ^ m ≤ L k) (hr : radius k ≤ L k)
    {u v : ℝ} (h : tested N k u v) (ht : 64 ^ m ≤ u) :
    speed * heatExcess N k u v ≤
      ((2 * speed + U) * rate N k m u - cap + 414 * speed * err k +
        2 * (A base (L k) + 414 * err k * u)) * (v - u) := by
  obtain ⟨hu,hl,hv,hv',hc⟩ := test_data N hs h
  have hp := lt_of_lt_of_le (by positivity) ht
  have hd := hl.trans hv.le
  have hδ := sub_nonneg.mpr hd
  have hh := (cooling_bounds N hs hu hl).1
  have hn : 0 ≤ cooling N k u :=
    (div_nonneg (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _)
      (by norm_num : (0:ℝ) ≤ 2)).trans hh
  have hb : cap - U * rate N k m u ≤ cooling N k u := by
    have hh' := gain N hN hm ht hd
    have hr' : 0 ≤ rate N k m u := by unfold rate; positivity
    unfold cooling at hh ⊢
    linarith only [hh,hh',hc,mul_le_mul_of_nonneg_right hv' hr']
  have hw := (abs_le.mp (nonlinear_work N hN hm hr ht hd)).2
  have he : 0 ≤ err k := by unfold traceError; positivity
  have ha : 0 ≤ A base (L k) := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
  have he' : 0 ≤ A base (L k) + 414 * err k * u := by positivity
  have hq := div_nonneg (sub_pos.mpr weight_lt).le hp.le
  have hq' : 1 + (q - w) / u ≤ 2 := by
    have := coefficients.1
    have h₁ : (q - w) / u ≤ 1 := by rw [div_le_iff₀ hp]; linarith only [this,hu]
    linarith only [h₁]
  have hcost := mul_le_mul_of_nonneg_left (lower_cooling N hN hr hu)
    (add_nonneg zero_le_one hq)
  have hpay : cap - U * rate N k m u - 2 * (A base (L k) + 414 * err k * u) ≤
      (1 + (q - w) / u) * heatCooling N k u := by
    linear_combination hb + hcost + mul_nonneg hq hn + mul_le_mul_of_nonneg_right hq' he'
  unfold heatExcess
  rw [mul_sub,mul_div_cancel₀ _ coefficients.2.ne']
  linear_combination mul_le_mul_of_nonneg_left hw coefficients.2.le +
    mul_le_mul_of_nonneg_right hpay hδ

omit [NeZero N] in
private theorem small_trace :
    ∀ᶠ k : ℕ in atTop, ∀ u : ℝ, 0 ≤ u → u ≤ ceiling N * 16 ^ k →
      414 * speed * err k + 2 * ((1 / 2 : ℝ) ^ k + 414 * err k * u) ≤ cap / 2 := by
  let c := (↑(4 * N) : ℝ) ^ 4 * (1 + (↑(4 * N) : ℝ) ^ 4)
  have hc : 0 ≤ c := by unfold c; positivity
  have h1 : Real.exp (-27) * 16 ≤ 1/2 := by
    have h : 32 ≤ Real.exp 27 := by
      have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
      have hp := pow_le_pow_left₀ (by norm_num) he 27
      rw [← Real.exp_nat_mul] at hp
      norm_num at hp
      exact le_trans (by norm_num) hp
    rw [Real.exp_neg,← div_eq_inv_mul,div_le_iff₀ (Real.exp_pos _)]
    linarith only [h]
  have hce := zero_lt_one.trans_le (ceiling_one N)
  have hs := coefficients.2
  let C := 414 * speed * c + 2 * (1 + 414 * c * ceiling N)
  have ht : Tendsto (fun k : ℕ ↦ C * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num [cap] : (0:ℝ) < cap / 2))]
    with k hk
  intro u _ hu
  have he : err k * 16 ^ k ≤ c * (1 / 2 : ℝ) ^ k := by
    change c * Real.exp (k * (-27:ℝ)) * 16 ^ k ≤ _
    rw [Real.exp_nat_mul,mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 _) hc
  have hn : 0 ≤ err k := by unfold traceError; positivity
  have he' := (le_mul_of_one_le_right hn
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16))).trans he
  refine le_trans ?_ hk.le
  dsimp only [C]
  linear_combination 414 * speed * he' + 828 * mul_le_mul_of_nonneg_left hu hn +
    828 * ceiling N * he

/-- A joint bound at every available comparison time, with the initial
cooling and heat trace errors absorbed into half the cap. -/
theorem eventual_rate (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80) :
    ∀ᶠ k : ℕ in atTop, ∀ (m : ℕ) (u v : ℝ), 2 ^ m ≤ L k → 64 ^ m ≤ u → tested N k u v →
      speed * heatExcess N k u v ≤
        ((2 * speed + U) * rate N k m u - cap / 2) * (v - u) := by
  filter_upwards [radius_fits N (NeZero.pos N),initial_decay N,small_trace N]
    with k hr hi he
  intro m u v hm hu ht
  obtain ⟨_,hl,hv,_⟩ := test_data N hs ht
  have hh := he u (le_trans (by positivity) hu) (tested_ceiling N hN hs ht)
  refine (joint_estimate N hN hs hm hr ht hu).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hl.trans hv.le))
  linear_combination hh + 2 * hi

def threshold :=
  max 1 (2 * (2 * speed + U) * (512 * 272793 * (N:ℝ) ^ 4) / cap)

omit [NeZero N] in
theorem threshold_one : 1 ≤ threshold N := le_max_left _ _

omit [NeZero N] in
private theorem half_rate (k : ℕ) {u : ℝ} (hu : threshold N * 8 ^ k ≤ u) :
    (2 * speed + U) * rate N k (k / 2) u ≤ cap / 2 := by
  have hs := coefficients.2
  have hi := increment_pos (by norm_num : (0:ℝ) < base)
  have hp := zero_lt_one.trans_le (threshold_one N)
  have hx := lt_of_lt_of_le (by positivity) hu
  have hc : 0 < cap := by norm_num [cap]
  have he : 2 * (2 * speed + U) * (512 * 272793 * (N:ℝ) ^ 4) / cap ≤ threshold N :=
    le_max_right _ _
  have hh := (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (8:ℝ) ^ k)).trans hu
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hh
  have hj : (2 ^ k : ℝ) ^ 4 ≤ 4 ^ (k / 2) * 2 * 8 ^ k := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num,show (8:ℝ) = 2^3 by norm_num,
      ← pow_mul,← pow_mul,← pow_mul,← pow_succ,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold rate dyadicConfBase
  push_cast
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_pow]
  linear_combination (4:ℝ) ^ (k / 2) * hh / 2 + (2 * speed + U) * 256 * 272793 * (N:ℝ) ^ 4 * hj

/-- The same constant works on both types of crossing for all sufficiently
late sides in the specified coupling range. -/
theorem both_heat_bounds (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80) :
    ∀ᶠ k : ℕ in atTop, ∀ u v : ℝ, tested N k u v → threshold N * 8 ^ k ≤ u →
      u^2 * heatExcess N k u v ≤ 0 * charge k u v := by
  filter_upwards [eventual_rate N hN hs] with k hk
  intro u v ht hu
  have he : (64:ℝ) ^ (k / 2) ≤ u := by
    refine le_trans ?_ ((le_mul_of_one_le_left (by positivity) (threshold_one N)).trans hu)
    rw [show (64:ℝ) = 8 ^ 2 by norm_num,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hm : 2 ^ (k / 2) ≤ L k :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k / 2 ≤ k)).trans
      (Nat.le_mul_of_pos_right _ (NeZero.pos N))
  obtain ⟨_,hl,hv,_⟩ := test_data N hs ht
  have hh := (hk _ u v hm he ht).trans (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (half_rate N k hu)) (sub_nonneg.mpr (hl.trans hv.le)))
  rw [zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (nonpos_of_mul_nonpos_right hh coefficients.2)

end
end Aperanton.TheSignOfBothNonlinearWilsonHeatExcessesAboveACubicSideScale4D
