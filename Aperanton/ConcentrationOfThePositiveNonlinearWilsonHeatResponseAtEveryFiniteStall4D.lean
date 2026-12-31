/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedMagneticTestsAsTheTwoLoopStepAndTheColdnessOfEveryCoupling4D
import Aperanton.TheSignOfBothNonlinearWilsonHeatExcessesAboveACubicSideScale4D

/-!
# Concentration of the positive nonlinear Wilson response at every finite stall

At the last rise of each doubled box, subtract the scale index from the
signed nonlinear response and retain only the positive part. A finite
limit of the crossings forces the integral of its square, summed over
the scales K through 2K - 1 and divided by K squared, to tend to infinity.

The test uses the signed half and full box difference at its original
heat depth. At dyadic blocks even growth linear in the block index of
the normalized cost would suffice to exclude a stall.
-/

namespace Aperanton.ConcentrationOfThePositiveNonlinearWilsonHeatResponseAtEveryFiniteStall4D

open Finset Filter MeasureTheory
open scoped Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (first first_eq lastCap cap cap_lt least ascent successor dyadic_start doubled)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start start_growth start_floor)
open Aperanton.Klitys (defectSlope continuous_defectSlope hasDerivAt_swapDefect4D)
open Aperanton.TheUnnormalizedWilsonSlopeAfterCancellationOfTheFullPrincipalTrace4D
  (nonlinear signed_uniform)
open Aperanton.SignedHeatIntegralsAndTheDriftOfTheFirstWilsonCrossings4D
  (response_measurable square_integral_error radius_fits)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D (traceError)
open Aperanton.ColdGainOneTargetWeakCoupling4D (ColdCoupling)
open Aperanton.SignedMagneticTestsAsTheTwoLoopStepAndTheColdnessOfEveryCoupling4D
  (escape_iff_cold)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "D" => ((1 : ℝ) / 80 - cap)
attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side

variable (N : ℕ) [NeZero N]
local notation "L" => dyadicConfBase N
local notation "x" => start N

def high (k : ℕ) (t : ℝ) : ℝ :=
  max (nonlinear (2 * L k) k t - (k : ℝ)) 0

def cost (k : ℕ) : ℝ :=
  ∫ t in lastCap (L k)..first (2 * L k), high N k t ^ 2

def block (K : ℕ) : ℝ :=
  (∑ i ∈ range K, cost N (K + i)) / (K : ℝ) ^ 2

omit [NeZero N] in
theorem small_error :
    ∀ᶠ k : ℕ in atTop, 207 * traceError (4 * N) k ≤ 1 := by
  let c := (↑(4 * N) : ℝ) ^ 4 * (1 + (↑(4 * N) : ℝ) ^ 4)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-27)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))).const_mul (207 * c)
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one] with k hk
  change 207 * (c * Real.exp (k * (-27 : ℝ))) ≤ 1
  rwa [Real.exp_nat_mul, ← mul_assoc]

theorem high_sq_le (k : ℕ) (t : ℝ) :
    high N k t ^ 2 ≤ nonlinear (2 * L k) k t ^ 2 := by
  unfold high
  rcases le_total (nonlinear (2 * L k) k t - (k : ℝ)) 0 with h|h
  · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [max_eq_left h]
  exact pow_le_pow_left₀ h (sub_le_self _ (Nat.cast_nonneg _)) 2

/-- A fixed rise charges the positive tail even if the slope changes sign. -/
theorem one_rise (hs : A base N ≤ 1 / 80) :
    ∀ᶠ k : ℕ in atTop, ∀ c : ℝ, 0 ≤ c →
      2 * c * D ≤ cost N k + (c ^ 2 + 2 * c * (k + 1)) * (x (k + 1) - x k) := by
  filter_upwards [radius_fits N (NeZero.pos N), small_error N] with k hr he
  intro c hc
  let a := lastCap (L k)
  let b := first (2 * L k)
  let f (t : ℝ) := defectSlope χ t (2 * L k)
  have hl := dyadicConfBase_pos (NeZero.pos N) k
  obtain ⟨ha,hb,hc₁,_⟩ := ascent hl (dyadic_start hs k)
  have h0 : base ≤ a := (least hl).1.1.trans ha
  have h1 : A b (2 * L k) = 1 / 80 := first_eq (Nat.mul_pos two_pos hl)
    ((doubled (dyadic_start hs k)).trans cap_lt.le)
  have hu : 2 ≤ 2 * L k := by omega
  have hv : 2 * (2 * L k) ≤ 2 ^ k * (4 * N) := by unfold dyadicConfBase; exact le_of_eq (by ring)
  have hr' := hr.trans (show L k ≤ 2 * L k by omega)
  have hi := (square_integral_error _ k _ hu hr' hv h0 hb.le).1
  have hsq : IntervalIntegrable (fun t ↦ high N k t ^ 2) volume a b := by
    have hm : Measurable (high N k) :=
      ((response_measurable (2 * L k) k).sub measurable_const).max measurable_const
    apply hi.mono_fun' (hm.pow_const 2).aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact high_sq_le N k t
  have hf : Continuous f := continuous_defectSlope (continuous_charPlaq G su2FundRep) _
  have hft := hf.intervalIntegrable a b (μ := volume)
  have hF : (∫ t in a..b, f t) = D := by
    rw [show D = A b (2 * L k) - A a (2 * L k) by rw [h1, show A a (2 * L k) = cap from hc₁]]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ A t (2 * L k)) ?_ hft
    intro t ht
    rw [Set.uIcc_of_le hb.le] at ht
    exact hasDerivAt_swapDefect4D su2GaugeCarrier.continuous_wilsonPlaq
      (by linarith only [h0, ht.1] : 0 < t) (NeZero.pos _)
  let P := c ^ 2 + 2 * c * (k + 1)
  have H : (∫ t in a..b, 2 * c * f t) ≤ ∫ t in a..b, high N k t ^ 2 + P := by
    refine intervalIntegral.integral_mono_on hb.le (hft.const_mul _)
      (hsq.add intervalIntegrable_const) ?_
    intro t ht
    have hh : f t - nonlinear (2 * L k) k t ≤ 1 :=
      (abs_le.mp (signed_uniform hu hr' hv (by linarith only [h0, ht.1] : 1 / 10 ≤ t))).2.trans he
    have hm : nonlinear (2 * L k) k t - (k : ℝ) ≤ high N k t := le_max_left _ _
    have h : f t ≤ high N k t + (k + 1) := by linarith only [hh,hm]
    dsimp only [P]
    linear_combination 2 * c * h + sq_nonneg (high N k t - c)
  rw [intervalIntegral.integral_const_mul, hF, intervalIntegral.integral_add hsq
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)] at H
  apply H.trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by unfold P; positivity))
  unfold start
  rw [successor]
  exact sub_le_sub le_rfl ha

/-- A normalized block inequality with an arbitrary nonnegative test value.
The length on the right is the entire drift over this block. -/
theorem block_test (hs : A base N ≤ 1 / 80) :
    ∀ᶠ K : ℕ in atTop, ∀ z : ℝ, 0 ≤ z →
      2 * z * D ≤ block N K + (z ^ 2 + 4 * z) * (x (K + K) - x K) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (one_rise N hs)
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop 0] with K hK hp
  intro z hz
  let c := (K : ℝ) * z
  let P := c ^ 2 + 4 * c * K
  have hc : 0 ≤ c := by unfold c; positivity
  have h (i : ℕ) (hi : i ∈ range K) :
      2 * c * D ≤ cost N (K + i) + P * (x (K + (i + 1)) - x (K + i)) := by
    have hi' := mem_range.mp hi
    have ha : ((K + i : ℕ) : ℝ) + 1 ≤ 2 * K := by
      exact_mod_cast (by omega : K + i + 1 ≤ 2 * K)
    refine (hm (K + i) (by omega) c hc).trans (add_le_add le_rfl ?_)
    rw [← Nat.add_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (start_growth N hs _).le)
    unfold P
    linear_combination 2 * c * ha
  have hb := sum_le_sum h
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum,
    sum_range_sub (fun i ↦ x (K + i)), Nat.add_zero] at hb
  have ht : 0 < (K : ℝ) ^ 2 := by positivity
  unfold block
  apply le_of_mul_le_mul_right _ ht
  rw [add_mul, div_mul_cancel₀ _ ht.ne']
  unfold P c at hb
  linear_combination hb

/-- The cost multiplied by the physical crossing increment cannot vanish. -/
theorem block_floor (hs : A base N ≤ 1 / 80) :
    ∀ᶠ K : ℕ in atTop, D ^ 2 ≤ (block N K + 4 * D) * (x (K + K) - x K) := by
  filter_upwards [block_test N hs, eventually_gt_atTop 0] with K hk hp
  have hm := strictMono_nat_of_lt_succ (start_growth N hs)
  have hd : 0 < x (K + K) - x K := sub_pos.mpr (hm (by omega))
  have h := hk (D / (x (K + K) - x K)) (div_nonneg (sub_nonneg.mpr cap_lt.le) hd.le)
  field_simp at h
  linarith only [h]

/-- Failure at a single coupling forces superquadratic concentration in
every sufficiently late block, with no assumed form of a critical law. -/
theorem concentration (hs : A base N ≤ 1 / 80) {β : ℝ} (hb : base ≤ β)
    (h : ¬ ColdCoupling A β) : Tendsto (block N) atTop atTop := by
  have hm := strictMono_nat_of_lt_succ (start_growth N hs)
  have hbd : BddAbove (Set.range (start N)) := by
    refine ⟨β, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_contra! hh
    exact h ⟨L k, dyadicConfBase_pos (NeZero.pos N) k,
      FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D.closed_interval
        (dyadicConfBase_pos (NeZero.pos N) k) (dyadic_start hs k) ⟨hb,hh.le⟩⟩
  have ht := tendsto_atTop_ciSup hm.monotone hbd
  have hh : Tendsto (fun K : ℕ ↦ K + K) atTop atTop :=
    tendsto_atTop_mono (fun K ↦ Nat.le_add_right K K) tendsto_id
  have hd : Tendsto (fun K : ℕ ↦ x (K + K) - x K) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using (ht.comp hh).sub ht
  refine tendsto_atTop.2 fun B ↦ ?_
  have hp := sub_pos.mpr cap_lt
  have hsmall := hd.const_mul (B + 4 * D)
  rw [mul_zero] at hsmall
  filter_upwards [block_floor N hs, hsmall.eventually_lt_const (sq_pos_of_pos hp)] with K hk hK
  by_contra! hlt
  exact (not_lt_of_ge (hk.trans (mul_le_mul_of_nonneg_right
    (add_le_add hlt.le le_rfl) (sub_nonneg.mpr (hm.monotone (Nat.le_add_right K K)))))) hK

theorem cold_of_bounded_blocks (hs : A base N ≤ 1 / 80) {B : ℝ}
    (hc : ∃ᶠ K : ℕ in atTop, block N K ≤ B) :
    ∀ β : ℝ, base ≤ β → ColdCoupling A β := by
  intro β hb
  by_contra h
  obtain ⟨_,h₁,h₂⟩ := (hc.and_eventually ((concentration N hs hb h).eventually
    (eventually_gt_atTop B))).exists
  exact h₂.not_ge h₁

/-- The compact coupling test only has to hold on blocks whose last
crossing is still in the chosen compact interval. A logarithmic loss in
the allowed block cost is harmless. -/
theorem cold_of_dyadic_blocks (hs : A base N ≤ 1 / 80)
    (hc : ∀ R : ℝ, base ≤ R → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j : ℕ in atTop,
      x (2 ^ (j + 1)) ≤ R → block N (2 ^ j) ≤ B * (j + 1)) :
    ∀ β : ℝ, base ≤ β → ColdCoupling A β := by
  refine (escape_iff_cold N hs).mp ?_
  intro R
  by_cases e : R ≤ base
  · exact ⟨0,e.trans (start_floor N 0)⟩
  by_contra! h
  obtain ⟨B,hB,hc'⟩ := hc R (le_of_not_ge e)
  have ht : Tendsto (fun j : ℕ ↦ 2 ^ j) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ Nat.lt_two_pow_self.le) tendsto_id
  have hm := strictMono_nat_of_lt_succ (start_growth N hs)
  let y (j : ℕ) := x (2 ^ j)
  let f (j : ℕ) := 1 / ((j : ℝ) + 1)
  let C := B + 4 * D
  have hD := sub_pos.mpr cap_lt
  have hC : 0 < C := by unfold C; positivity
  have hlo : ∀ᶠ j : ℕ in atTop, D ^ 2 * f j ≤ C * (y (j + 1) - y j) := by
    filter_upwards [hc', ht.eventually (block_floor N hs)] with j hj hk
    have he : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ,mul_two]
    have hy : y j ≤ y (j + 1) := hm.monotone (show 2 ^ j ≤ 2 ^ (j + 1) by
      rw [he]; exact Nat.le_add_right _ _)
    have hh : block N (2 ^ j) + 4 * D ≤ C * (j + 1) := by
      unfold C
      linear_combination hj (h _).le + 4 * mul_nonneg hD.le (Nat.cast_nonneg (α := ℝ) j)
    rw [← he] at hk
    unfold f
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    exact hk.trans ((mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hy)).trans_eq
      (by ring))
  obtain ⟨m,hm₀⟩ := eventually_atTop.1 hlo
  have hd : Tendsto (fun n ↦ ∑ j ∈ range n, f j) atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n,hn,hh⟩ := ((eventually_ge_atTop m).and (hd.eventually (eventually_gt_atTop
    ((∑ j ∈ range m, f j) + C * (R - y 0) / D ^ 2)))).exists
  rw [← sum_range_add_sum_Ico _ hn] at hh
  have hb := (div_lt_iff₀ (sq_pos_of_pos hD)).mp (lt_of_add_lt_add_left hh)
  have hu : D ^ 2 * (∑ j ∈ Ico m n, f j) ≤ C * (R - y 0) := by
    rw [mul_sum]
    refine (sum_le_sum (fun j hj ↦ hm₀ j (mem_Ico.mp hj).1)).trans ?_
    have he : y n ≤ R := (h _).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub he (le_refl (y 0))) hC.le)
    rw [← mul_sum, ← sum_range_sub y n]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ mem_range.mpr (mem_Ico.mp hj).2) (fun j _ _ ↦
        sub_nonneg.mpr (hm.monotone (Nat.pow_le_pow_right (by decide : 0 < 2)
          (Nat.le_succ j))))) hC.le
  linarith only [hu,hb]

end
end Aperanton.ConcentrationOfThePositiveNonlinearWilsonHeatResponseAtEveryFiniteStall4D
