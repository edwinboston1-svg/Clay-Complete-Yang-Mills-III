/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RecoveryOfTheNegativeWilsonSlopeAndHalfBoxVariance4D
import Aperanton.SU2WilsonVariance4D
import Aperanton.HaarVarPositive4D
import Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D

/-!
# The volume floor in the half-box variance test

The observable in WilsonRecovery.hot is the variance of the total action.
For SU(2) its volume contribution alone exceeds the test level throughout
the entire test interval on a growing range of defect values. The proof
uses separated plaquettes on a compact coupling interval and independent
link rotations for all larger couplings. No curvature of the comparison
enters the lower bound.
-/

namespace Aperanton.WilsonVarianceBulk

open Set Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (first_eq dyadic_start successor least before)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start start_floor start_growth)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (decay decay_total)
open Aperanton.OneColdBoxClusteringRate4D (forty_mul_swapDefect4D_dyadic_le)
open Aperanton.TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D (half_side)
open Aperanton.ActionVarianceFloor4D (actionVariance_ge_volume haarVar)
open Aperanton.HaarVarPositive4D (haarVar_wilsonPlaq_pos)
open Aperanton.DefectSlopeLocalShift4D (card_site4D_half)
open Aperanton.WilsonEndDisc (radius height)
open Aperanton.WilsonRecovery (hot)
open Aperanton.ColdGainOneTargetWeakCoupling4D (ColdCoupling)
open Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D
  (late_hot_intervals_of_failure reference interval_strict reference_linear)
open Aperanton.ColdOrbitOfTheWilsonComparison4D (faithfulOneLoopSlope_pos)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D (band_bound)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "χ" => su2GaugeCarrier.wilsonPlaq
local notation "A" => swapDefect4D G χ
local notation "base" => ((187 : ℝ) / 1000)
attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side

def variance (L : ℕ) [NeZero L] (x : ℝ) :=
  Klitys.actionVariance χ x (boxHalf4D (2 * L))

/-- A single positive lower coefficient works for all nonnegative couplings
and all sides. The denominator grows only quadratically in the coupling. -/
theorem floor_all :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, ∀ [NeZero L], ∀ x : ℝ, 0 ≤ x →
      c * (L : ℝ) ^ 4 ≤ (1 + x) ^ 2 * variance L x := by
  obtain ⟨b,hb,hlarge⟩ := SU2RotationVariance.variance_lower
  let d := Real.exp (-(96 * b)) * haarVar χ
  have hv := haarVar_wilsonPlaq_pos su2GaugeCarrier
  have hd : 0 < d := mul_pos (Real.exp_pos _) hv
  refine ⟨min d (1 / 2),by positivity,?_⟩
  intro L _ x hx
  have hcard : SU2RotationVariance.sites (boxHalf4D (2 * L)) = 128 * (L : ℝ) ^ 4 := by
    rw [SU2RotationVariance.sites,card_site4D_half]
    push_cast
    ring
  have hv0 : 0 ≤ variance L x :=
    ColdSublevelSuperExpSlopeAndFeynmanHellmann4D.actionVariance_nonneg G
      su2GaugeCarrier.continuous_wilsonPlaq _ _
  rcases le_total x b with h | h
  · have hsmall := actionVariance_ge_volume (half_side L)
      su2GaugeCarrier.continuous_wilsonPlaq (abs_charPlaq_le_dim G su2FundRep) x
    unfold SU2RotationVariance.sites at hcard
    rw [card_site4D,Nat.cast_prod] at hcard
    rw [hcard,abs_of_nonneg hx] at hsmall
    norm_num at hsmall
    have hd' : d ≤ Real.exp (-(96 * x)) * haarVar χ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hv.le
    have h1 : d * (L : ℝ) ^ 4 ≤ variance L x := by
      unfold variance
      nlinarith only [hsmall,mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ (L : ℝ)^4),
        mul_nonneg hd.le (by positivity : 0 ≤ (L : ℝ)^4)]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (h1.trans (le_mul_of_one_le_left hv0 (one_le_pow₀ (by linarith))))
  · have hh := hlarge x h _ (half_side L)
    rw [hcard] at hh
    change 128 * (L : ℝ) ^ 4 ≤ 192 * x ^ 2 * variance L x at hh
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
    nlinarith only [hh,mul_le_mul_of_nonneg_right
      (show x ^ 2 ≤ (1 + x) ^ 2 by nlinarith) hv0,show 0 ≤ (L : ℝ) ^ 4 by positivity]

variable (N : ℕ) [NeZero N]
local notation "M" => dyadicConfBase N
local notation "X" => start N

private theorem large_side {k : ℕ} (hk : 4 ≤ k) :
    (k : ℝ) ^ 2 ≤ (M k : ℝ) := by
  have h : k ^ 2 ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | «base» => decide
    | succ i hi ih =>
      rw [pow_succ 2 i]
      nlinarith
  have h' := h.trans (Nat.le_mul_of_pos_right _ (NeZero.pos N))
  unfold dyadicConfBase
  exact_mod_cast h'

private theorem scale {k : ℕ} (hk : 4 ≤ k) {a : ℝ}
    (hl : ((M k : ℝ) ^ 2)⁻¹ ≤ a) (hu : a ≤ 1) :
    (k : ℝ) ^ 2 / 4 ≤ a * height a ^ 5 * (M k : ℝ) ^ 2 := by
  have hm : 0 < (M k : ℝ) := by exact_mod_cast dyadicConfBase_pos (NeZero.pos N) k
  have hp := lt_of_lt_of_le (by positivity) hl
  have ht : 1 ≤ height a := by unfold height; linarith [Real.log_nonpos hp.le hu]
  have h1 : 1 ≤ a * (M k : ℝ) ^ 2 := by
    rw [← div_le_iff₀ (by positivity : 0 < (M k : ℝ) ^ 2),one_div]
    exact hl
  rcases le_total 1 (a * M k) with h | h
  · have h2 := mul_le_mul_of_nonneg_right h hm.le
    have h3 := mul_le_mul_of_nonneg_left (one_le_pow₀ ht (n := 5))
      (by positivity : 0 ≤ a * (M k : ℝ)^2)
    linarith only [h2,h3,large_side N hk,sq_nonneg (k : ℝ)]
  · have he := Real.log_nonpos (mul_nonneg hp.le hm.le) h
    rw [Real.log_mul hp.ne' hm.ne'] at he
    have hN : 1 ≤ (N : ℝ) := by exact_mod_cast (NeZero.pos N)
    have hlog : (k : ℝ) / 2 ≤ Real.log (M k : ℝ) := by
      unfold dyadicConfBase
      push_cast
      rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
      linarith only [Real.log_nonneg hN,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
        (Nat.cast_nonneg (α := ℝ) k)]
    have ht' : (k : ℝ) / 2 ≤ height a := by unfold height; linarith
    have h2 := pow_le_pow_left₀ (by positivity) ht' 2
    have h3 := pow_le_pow_right₀ ht (show 2 ≤ 5 by decide)
    have h4 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ height a ^ 5)
    linarith only [h2,h3,h4]

private theorem short {a : ℝ} (hp : 0 < a) (hu : a ≤ 1) : radius a < 1 / 10 := by
  have ht : 0 ≤ height a := by unfold height; linarith [Real.log_nonpos hp.le hu]
  have h := Real.pow_div_factorial_le_exp _ ht 6
  rw [show Real.exp (height a) = Real.exp 1 / a by
    rw [height,Real.exp_sub,Real.exp_log hp]] at h
  norm_num at h
  unfold radius
  linarith only [(le_div_iff₀ hp).mp h,Real.exp_one_lt_three]

/-- On the whole interval measured by the variance test, the weighted
variance exceeds any fixed number once the defect reaches M⁻². -/
theorem over_level (B : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc base ((k : ℝ) + 1),
      ∀ a ∈ Icc (((M k : ℝ) ^ 2)⁻¹) (1 : ℝ),
        ∀ x ∈ Icc (t - radius a) (t + radius a),
          B < a ^ 2 * height a ^ 11 * variance (M k) x := by
  obtain ⟨c,hc,hfloor⟩ := floor_all
  filter_upwards [eventually_ge_atTop 4,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (64 * B / c)] with k hk hk'
  intro t ht a ha x hx
  have hm : 0 < (M k : ℝ) := by exact_mod_cast dyadicConfBase_pos (NeZero.pos N) k
  have hp := lt_of_lt_of_le (by positivity) ha.1
  have hT : 1 ≤ height a := by unfold height; linarith [Real.log_nonpos hp.le ha.2]
  have hs := short hp ha.2
  have hk0 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hx0 : 0 ≤ x := by linarith only [hx.1,ht.1,hs]
  have hxk : 1 + x ≤ 2 * (k : ℝ) := by linarith only [hs,hx.2,ht.2,hk0]
  have hV : 0 ≤ variance (M k) x :=
    ColdSublevelSuperExpSlopeAndFeynmanHellmann4D.actionVariance_nonneg G
      su2GaugeCarrier.continuous_wilsonPlaq _ _
  have h1 := (hfloor (M k) x hx0).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hxk 2) hV)
  have h2 := pow_le_pow_left₀ (by positivity) (scale N hk ha.1 ha.2) 2
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a ^ 2 * height a ^ 10)
  have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (show 10 ≤ 11 by decide))
    (by positivity : 0 ≤ (2 * (k : ℝ)) ^ 2 * a ^ 2 * variance (M k) x)
  have h6 : 64 * B < (k : ℝ) ^ 2 * c :=
    ((div_lt_iff₀ hc).mp hk').trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith only [hk0]) hc.le)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (2 * (k : ℝ)))
  linarith only [h3,h4,h5,mul_lt_mul_of_pos_right h6 (by positivity : 0 < (k : ℝ)^2)]

/-- At every earlier fixed crossing the later box starts below M⁻². -/
private theorem small_at (hs : A base N ≤ 1 / 80) (j : ℕ) :
    ∀ᶠ k : ℕ in atTop, A (X j) (2 * M k) < ((M k : ℝ)^2)⁻¹ := by
  have hd : Summable decay := summable_of_sum_range_le
    (fun k ↦ by unfold decay; positivity) decay_total
  have hl := hd.tendsto_atTop_zero.const_mul ((M j : ℝ)^2)
  rw [mul_zero] at hl
  have htop : Tendsto (fun k : ℕ ↦ k - j) atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [eventually_ge_atTop (n+j)] with k hk using by omega
  have hj : A (X j) (M j) ≤ 1 / 80 :=
    (first_eq (dyadicConfBase_pos (NeZero.pos N) j) (dyadic_start hs j)).le
  filter_upwards [eventually_ge_atTop j,htop.eventually (hl.eventually_lt_const zero_lt_one)]
    with k hk hsmall
  let n := k - j
  have hM : 2 ^ n * M j = M k := by
    unfold dyadicConfBase n
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hk]
  have h := forty_mul_swapDefect4D_dyadic_le su2GaugeCarrier _ hj (n+1)
  rw [pow_succ 2 n,mul_comm _ 2,mul_assoc 2,hM] at h
  have h' : A (X j) (2 * M k) ≤ (1 / 2 : ℝ) ^ (2 ^ n) := by
    have hz := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (show 2 ^ n ≤ 2 * 2 ^ n by omega)
    linarith only [h,hz,show 0 ≤ (1 / 2 : ℝ) ^ (2 ^ n) by positivity]
  have hpow : (M k : ℝ)^2 ≤ (M j : ℝ)^2 * 16 ^ n := by
    have hh : (M k : ℝ) = (2 : ℝ) ^ n * M j := by exact_mod_cast hM.symm
    rw [hh,mul_pow,mul_comm,← pow_mul,mul_comm n, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
  have hm : 0 < (M k : ℝ) := by exact_mod_cast dyadicConfBase_pos (NeZero.pos N) k
  rw [← one_div,lt_div_iff₀ (by positivity)]
  refine (mul_le_mul h' hpow (sq_nonneg _) (by positivity)).trans_lt ?_
  change (M j : ℝ)^2 * (16 ^ n * (1/2 : ℝ) ^ (2 ^ n)) < 1 at hsmall
  linarith only [hsmall]

/-- The test of root 2733 is met at the centre itself and throughout a
neighbourhood. The defect value can be prescribed anywhere in the band. -/
theorem automatic (hs : A base N ≤ 1 / 80) (j : ℕ) (B : ℝ) :
    ∀ᶠ k : ℕ in atTop, X (k+1) ≤ (k : ℝ) + 1 →
      ∀ a ∈ Ico (((M k : ℝ)^2)⁻¹) (1 / 80 : ℝ),
      ∃ t ∈ Ioo (X j) (X (k+1)), A t (2 * M k) = a ∧ hot (M k) t ∧
        ∀ x ∈ Icc (t - radius a) (t + radius a),
          B < a ^ 2 * height a ^ 11 * variance (M k) x := by
  have hmono := strictMono_nat_of_lt_succ (start_growth N hs)
  filter_upwards [eventually_ge_atTop j,small_at N hs j,
    over_level N (max B 134217728)] with k hk hsmall hv
  intro hx a ha
  have hm : 0 < (M k : ℝ) := by exact_mod_cast dyadicConfBase_pos (NeZero.pos N) k
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha.1
  have hu : a ≤ 1 := by linarith only [ha.2]
  have hlast : A (X (k+1)) (2 * M k) = 1 / 80 := by
    have h := first_eq (dyadicConfBase_pos (NeZero.pos N) (k + 1)) (dyadic_start hs (k + 1))
    unfold start
    rw [successor] at h ⊢
    exact h
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (hmono (Nat.lt_succ_of_le hk)).le
    (Psychrotes.carrier_defect_continuous su2GaugeCarrier (2 * M k)).continuousOn
    (show a ∈ Icc (A (X j) (2 * M k)) (A (X (k+1)) (2 * M k)) from
      ⟨hsmall.le.trans ha.1,ha.2.le.trans hlast.ge⟩)
  have ht1 := ht.1.lt_of_ne (by rintro rfl; linarith only [hsmall,ha.1,he])
  have ht2 := ht.2.lt_of_ne (by rintro rfl; linarith only [ha.2,he,hlast])
  have hh := hv t ⟨(start_floor N j).trans ht.1,ht.2.trans hx⟩ a ⟨ha.1,hu⟩
  refine ⟨t,⟨ht1,ht2⟩,he,?_,fun x h ↦ (le_max_left _ _).trans_lt (hh x h)⟩
  have ht' : 0 < height a := by unfold height; linarith [Real.log_nonpos hp.le hu]
  have hr : 0 < radius a := by unfold radius; positivity
  have hmem : t ∈ Ioo (t - radius a) (t + radius a) :=
    ⟨sub_lt_self _ hr,lt_add_of_pos_right _ hr⟩
  change A t (2 * M k) = a at he
  unfold hot
  rw [he]
  exact ⟨t,hmem,(le_max_right _ _).trans_lt (hh t (Ioo_subset_Icc_self hmem))⟩

/-- For a finite upper bound on the crossings the hot conclusion holds
at every level in the displayed interval, independent of any slope data. -/
theorem bounded_crossings (hs : A base N ≤ 1 / 80) {β : ℝ}
    (hb : ∀ k, X k < β) (j : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ a ∈ Ico (((M k : ℝ)^2)⁻¹) (1 / 80 : ℝ),
      ∃ t ∈ Ioo (X j) (X (k+1)), t < β ∧ A t (2 * M k) = a ∧ hot (M k) t := by
  filter_upwards [automatic N hs j 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop β] with k h hk
  intro a ha
  obtain ⟨t,ht,he,hh,_⟩ := h (by linarith [hb (k+1)]) a ha
  exact ⟨t,ht,ht.2.trans (hb _),he,hh⟩

/-- Failure of the full cold route forces arbitrarily late entire bands
of hot readings, even when the first crossings are unbounded. -/
theorem unless_wall (hs : A base N ≤ 1 / 80)
    (hw : ¬ TwoWallsToClayMillennium4D.Wall1ColdRoute4D
      (swapDefect4D SU2Group su2F.wilsonPlaq) (faithfulOneLoopSlope su2F)) (j K : ℕ) :
    ∃ k ≥ K, ∀ a ∈ Ico (((M k : ℝ)^2)⁻¹) (1 / 80 : ℝ),
      ∃ t ∈ Ioo (X j) (X (k+1)), A t (2 * M k) = a ∧ hot (M k) t := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (automatic N hs j 1)
  obtain ⟨k,hk,h⟩ := late_hot_intervals_of_failure hw (2 * N) (max 120 (max K n))
  obtain ⟨h120,hK,hnk⟩ := show 120 ≤ k ∧ K ≤ k ∧ n ≤ k by omega
  have hz := band_bound h120 (t := reference (k+1)) ⟨le_rfl,(interval_strict k).le⟩
  have hM := dyadicConfBase_pos (NeZero.pos N) (k+1)
  have hh := h (M (k+1)) hM (by unfold dyadicConfBase; rw [pow_succ,mul_assoc])
    (reference (k+1)) ⟨le_rfl,(interval_strict k).le⟩
  have hz0 : base ≤ reference (k+1) := by
    have hlin := reference_linear (k+1)
    have hc : 0 < AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D.speed := by
      unfold AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D.speed
      exact mul_pos (faithfulOneLoopSlope_pos su2F) (Real.log_pos (by norm_num))
    exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hc.le)).trans hlin
  have hx : X (k+1) ≤ reference (k+1) :=
    (least hM).2 ⟨hz0,le_trans (by norm_num : (1:ℝ)/80 ≤ 1/45) hh.le⟩
  refine ⟨k,hK,?_⟩
  intro a ha
  obtain ⟨t,ht,he,hh',_⟩ := hn k hnk (by linarith [hz.2]) a ha
  exact ⟨t,ht,he,hh'⟩

end
end Aperanton.WilsonVarianceBulk
