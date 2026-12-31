/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheReflectedMidpointPairInTheProjectedWilsonSeam4D

/-!
# The signed magnetic excess on the full crossing intervals

Integrate the force identity with the deficit below the final level
as test. Its sign controls the derivative of the contact factor.
Compare the resulting signed excess to the reflected two-point function
at any admissible choice of cuts, using the exact angular distance of
the endpoints. All first crossings are included.
-/

namespace Aperanton.SignedMagneticExcessAndTheReflectedWilsonPairAlongTheCrossings4D

open Finset Filter MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt samples first first_eq dyadic_start coefficients successor drift time_identity
   time_deriv starting_sides can_sample closed_interval)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (logWeight lowerClock speed)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D
  (margin margin_pos)
open Aperanton.SquaredMagneticDifferencesInTheSignedAngularPairingOfTheWilsonBoxes4D
  (slope_split)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start spanTime reserve field area critical critical_pos start_floor start_pos
   start_growth reserve_floor field_cont energy flux energy_deriv)
open Aperanton.SignedRetainedEnergyBeyondTheReserveOfTheWilsonCrossings4D
  (remainder remainder_cont signedMass overflow bonus)
open Aperanton.TheReflectedMidpointPairInTheProjectedWilsonSeam4D
  (arc arc_strict arc_rise density density_cont reflectedPair reflectedPair_nn)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "δ" => ((1 : ℝ) / 80 - cap)
local notation "w" => logWeight

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N]
local notation "L" => dyadicConfBase N

theorem endpoint (hb : A base N ≤ 1 / 80) (k : ℕ) :
    A (start N (k+1)) (2 * L k) = 1 / 80 := by
  have hl := dyadicConfBase_pos (NeZero.pos N) k
  unfold start
  rw [successor]
  exact first_eq (by omega) (by rw [← successor]; exact dyadic_start hb (k+1))

theorem signed_upper (hb : A base N ≤ 1 / 80) (k : ℕ) :
    let x := start N k
    let y := start N (k+1)
    overflow N k + signedMass N k - bonus N k ≤ δ * (1+w/x) - critical * (y-x) := by
  intro x y
  have hx : 0 < x := start_pos N k
  have hy : 0 < y := start_pos N _
  have hxy : x ≤ y := (start_growth N hb k).le
  have hl := dyadicConfBase_pos (NeZero.pos N) k
  let g (t : ℝ) := (1 + 1/(8*t)) * (1/80) - energy N k t
  let p (t : ℝ) := -(8/(8*t)^2) * (1/80) - flux N k t
  have hd (t : ℝ) (ht : t ∈ Set.Icc x y) : HasDerivAt g (p t) t := by
    have hp := hx.trans_le ht.1
    have hf := (((hasDerivAt_const t (1:ℝ)).div
      ((hasDerivAt_id' t).const_mul 8) (by positivity)).const_add 1).mul_const (1/80)
    convert hf.sub (energy_deriv N k hp) using 1
    unfold p
    ring
  let q (t : ℝ) := (field N k t - critical) + remainder N k t + critical
  have hc : Continuous q :=
    (((field_cont N k).sub continuous_const).add (remainder_cont N k)).add continuous_const
  have hs : g y - g x ≤ ∫ t in x..y, -q t := by
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := g) (g' := p) hxy
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt)
      hc.neg.continuousOn.integrableOn_Icc ?_
    intro t ht
    have hp := hx.trans ht.1
    have ha : A t (2 * L k) ≤ 1/80 := by
      apply closed_interval (by omega) (by rw [← successor]; exact dyadic_start hb (k+1))
      rw [← successor]
      exact ⟨(start_floor N k).trans ht.1.le,ht.2.le⟩
    unfold p flux
    rw [slope_split (by omega : 2 ≤ 2 * L k) hp k k k k]
    change -(8/(8*t)^2) * (1/80) -
      (field N k t + remainder N k t - _ * A t (2 * L k)) ≤ -q t
    unfold q
    linarith only [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 8/(8*t)^2)]
  have hf : IntervalIntegrable (fun t ↦ field N k t - critical) volume x y :=
    ((field_cont N k).sub continuous_const).intervalIntegrable _ _
  have hr := (remainder_cont N k).intervalIntegrable x y (μ := volume)
  unfold q at hs
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_add
    (hf.add hr) intervalIntegrable_const,intervalIntegral.integral_add hf hr,
    intervalIntegral.integral_const,smul_eq_mul] at hs
  have he : g y = 0 := by
    unfold g energy
    rw [show A y (2 * L k) = 1 / 80 from endpoint N hb k]
    ring
  rw [he] at hs
  change 0 - g x ≤ -(area N k + signedMass N k + (y-x)*critical) at hs
  unfold g energy at hs
  unfold overflow bonus reserve
  change area N k - (cap - A x _) + signedMass N k -
    (δ * (1/8 - w) + (cap - A x _) / 8) / x ≤ _
  linear_combination hs

def distance (k : ℕ) := arc (1/80) - arc (A (start N k) (2 * L k))

theorem distance_floor (hb : A base N ≤ 1 / 80) (k : ℕ) :
    arc (1/80) - arc (cap - margin) ≤ distance N k := by
  have h : A (start N k) (2 * L k) ≤ cap - margin :=
    le_sub_comm.mp (reserve_floor N hb k)
  refine sub_le_sub le_rfl ?_
  rcases h.eq_or_lt with he|he
  · exact (congrArg arc he).le
  exact (arc_strict (su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _) he).le

theorem distance_pos (hb : A base N ≤ 1 / 80) (k : ℕ) : 0 < distance N k := by
  refine lt_of_lt_of_le (sub_pos.mpr (arc_strict ?_ ?_)) (distance_floor N hb k)
  · unfold cap margin
    norm_num
  · exact (sub_le_self _ margin_pos.le).trans_lt cap_lt

def mass (k a : ℕ) :=
  ∫ t in start N k..start N (k+1),
    density (show 0 < 2 * L k - 1 by have := dyadicConfBase_pos (NeZero.pos N) k; omega) a t

theorem distance_le_mass (hb : A base N ≤ 1 / 80) {k a : ℕ}
    (ha : 0 < a) (ha' : a < L k) : distance N k ≤ mass N k a := by
  have hl := dyadicConfBase_pos (NeZero.pos N) k
  have hp : 0 < 2 * L k - 1 := by omega
  have hm : 2 * L k - 1 = (L k - 1) + (L k - 1) + 1 := by omega
  have h := arc_rise hm hp ha (by omega) (start_pos N k) (start_growth N hb k).le
  have he (t : ℝ) : A t (2 * L k - 1 + 1) = A t (2 * L k) :=
    congrArg (A t) (by omega)
  rw [he,he,endpoint N hb k] at h
  exact h

def pairCharge (k a : ℕ) :=
  δ * (1 + w / start N k) * (mass N k a / distance N k) -
    critical * (start N (k+1) - start N k)

theorem excess_le_pair (hb : A base N ≤ 1 / 80) {k a : ℕ}
    (ha : 0 < a) (ha' : a < L k) :
    overflow N k + signedMass N k - bonus N k ≤ pairCharge N k a := by
  refine (signed_upper N hb k).trans (sub_le_sub ?_ le_rfl)
  have hw := coefficients.1
  have hx := start_pos N k
  exact le_mul_of_one_le_right (mul_nonneg (sub_nonneg.mpr cap_lt.le) (by positivity))
    ((one_le_div (distance_pos N hb k)).mpr (distance_le_mass N hb ha ha'))

private theorem clock_lower (hb : A base N ≤ 1 / 80) (k : ℕ) :
    start N (k+1) - start N k ≤ (1 + w / start N k) * spanTime N k := by
  let x := start N k
  let y := start N (k+1)
  have hx : 0 < x := start_pos N k
  have hh : x < y := start_growth N hb k
  have hw := coefficients.1
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope lowerClock
    (fun u ↦ u / (u + w)) hh
    (fun u hu ↦ (time_deriv (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun u hu ↦ time_deriv (hx.trans hu.1))
  have hp := hx.trans ht.1
  have hc : 1 ≤ (1 + w/x) * (t/(t+w)) := by
    field_simp
    linarith only [mul_lt_mul_of_pos_left ht.1 hw]
  have h := (eq_div_iff (sub_pos.mpr hh).ne').mp he
  change _ = spanTime N k at h
  rw [← h,← mul_assoc]
  exact le_mul_of_one_le_left (sub_nonneg.mpr hh.le) hc


theorem clock_le_pair (hb : A base N ≤ 1 / 80) {k a : ℕ} (ha : 0 < a) (ha' : a < L k) :
    critical * (1+w/start N k) * (speed - spanTime N k) ≤ pairCharge N k a := by
  have hs : critical * speed = δ := div_mul_cancel₀ _ coefficients.2.ne'
  have hh := mul_le_mul_of_nonneg_left (clock_lower N hb k) critical_pos.le
  have hw := coefficients.1
  have hx := start_pos N k
  have hd := mul_le_mul_of_nonneg_left
    ((one_le_div (distance_pos N hb k)).mpr (distance_le_mass N hb ha ha'))
    (mul_nonneg (sub_nonneg.mpr cap_lt.le) (by positivity : 0 ≤ 1+w/start N k))
  unfold pairCharge
  linear_combination hd + hh + (1 + w / start N k) * hs

private theorem side_pos (k : ℕ) : 0 < 2 * L k - 1 := by
  have := dyadicConfBase_pos (NeZero.pos N) k
  omega

def ratio (k : ℕ) := speed * (1 + w / start N k) / distance N k

def scaled (k a : ℕ) (t : ℝ) := ratio N k * density (side_pos N k) a t

def pairVariance (k a : ℕ) (t : ℝ) :=
  (ratio N k * (16 * ((2 * L k : ℕ) : ℝ)^4))^2 * reflectedPair (side_pos N k) a t

theorem scaled_sq {k a : ℕ} (ha : 0 < a) (ha' : a < L k) (t : ℝ) :
    scaled N k a t ^ 2 = pairVariance N k a t := by
  have hm : 2 * L k - 1 = (L k - 1) + (L k - 1) + 1 := by omega
  have hp := reflectedPair_nn hm (side_pos N k) ha (by omega) t
  unfold scaled density pairVariance
  rw [← mul_assoc,mul_pow,Real.sq_sqrt hp]
  have h : ((2 * L k - 1 + 1 : ℕ) : ℝ) = ((2 * L k : ℕ) : ℝ) := by
    exact congrArg (fun n : ℕ ↦ (n:ℝ)) (by omega)
  rw [h]

def varianceExcess (k a : ℕ) :=
  ∫ t in start N k..start N (k+1), (pairVariance N k a t - 1)

def squareSaving (k a : ℕ) :=
  ∫ t in start N k..start N (k+1), (scaled N k a t - 1)^2

theorem saving_nn (hb : A base N ≤ 1 / 80) (k a : ℕ) : 0 ≤ squareSaving N k a :=
  intervalIntegral.integral_nonneg (start_growth N hb k).le fun _ _ ↦ sq_nonneg _

theorem pair_balance {k a : ℕ} (ha : 0 < a) (ha' : a < L k) :
    pairCharge N k a =
      critical / 2 * (varianceExcess N k a - squareSaving N k a) := by
  let x := start N k
  let y := start N (k+1)
  have hc : Continuous (scaled N k a) := continuous_const.mul (density_cont _ _)
  have hv : Continuous (fun t ↦ pairVariance N k a t - 1) := by
    simp_rw [← scaled_sq N ha ha']
    exact (hc.pow 2).sub continuous_const
  have h (t : ℝ) : pairVariance N k a t - 1 - (scaled N k a t - 1)^2 =
      2 * scaled N k a t - 2 := by
    rw [← scaled_sq N ha ha']
    ring
  have he : varianceExcess N k a - squareSaving N k a =
      2 * (ratio N k * mass N k a) - (y-x)*2 := by
    have hw : Continuous (fun t ↦ (scaled N k a t - 1)^2) := (hc.sub continuous_const).pow 2
    unfold varianceExcess squareSaving
    rw [← intervalIntegral.integral_sub (hv.intervalIntegrable x y) (hw.intervalIntegrable x y)]
    simp_rw [h]
    have ht : Continuous (fun t ↦ 2 * scaled N k a t) := continuous_const.mul hc
    rw [intervalIntegral.integral_sub (ht.intervalIntegrable x y) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
    unfold scaled
    rw [intervalIntegral.integral_const_mul]
    rfl
  rw [he]
  have hs : critical * speed = δ := div_mul_cancel₀ _ coefficients.2.ne'
  unfold pairCharge ratio x y
  linear_combination -((1 + w / start N k) * (mass N k a / distance N k)) * hs

/-- The signed excess after the full reserve, and the drift of the
actual clock, are simultaneously bounded by an ordinary two-point
integral. Each split can be chosen independently on each interval. -/
theorem cumulative (hb : A base N ≤ 1 / 80) (I : Finset ℕ) (a : ℕ → ℕ)
    (ha : ∀ k ∈ I, 0 < a k ∧ a k < L k) :
    (∑ k ∈ I, max (overflow N k + signedMass N k - bonus N k)
      (critical * (1+w/start N k) * (speed - spanTime N k))) +
        critical / 2 * ∑ k ∈ I, squareSaving N k (a k) ≤
      critical / 2 * ∑ k ∈ I, varianceExcess N k (a k) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k hk ↦ ?_
  obtain ⟨hl,hu⟩ := ha k hk
  have h := max_le (excess_le_pair N hb hl hu) (clock_le_pair N hb hl hu)
  rw [pair_balance N hl hu,mul_sub (critical/2)] at h
  exact le_sub_iff_add_le.mp h

/-- No growth assumption on the first crossings. The sum keeps negative
contributions. The only choice made at each side is the location of the cut. -/
theorem drift_from_pairs (hb : A base N ≤ 1 / 80) {z : ℕ → ℝ} (hs : samples N z)
    (n : ℕ) (a : ℕ → ℕ) (ha : ∀ k < n, 0 < a k ∧ a k < L k) :
    drift N z n ≤ ∑ k ∈ range n, (varianceExcess N k (a k) - squareSaving N k (a k)) /
      (2 * (1+w/start N k)) := by
  have hd : drift N z n = ∑ k ∈ range n, (speed - spanTime N k) := by
    rw [time_identity hs,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    unfold spanTime
    rw [sum_range_sub (fun i ↦ lowerClock (start N i))]
    have he : start N 0 = first N := by simp [start,dyadicConfBase]
    rw [he]
    unfold start
    ring
  rw [hd]
  refine sum_le_sum fun k hk ↦ ?_
  obtain ⟨hl,hu⟩ := ha k (mem_range.mp hk)
  have hx := start_pos N k
  have hw := coefficients.1
  have hh := clock_le_pair N hb hl hu
  rw [pair_balance N hl hu] at hh
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ critical_pos
  linear_combination 2 * hh

theorem actual :
    ∀ᶠ m : ℕ in atTop, ∃ _h : NeZero m, ∃ z : ℕ → ℝ, samples m z ∧
      ∀ n : ℕ, drift m z n ≤
        ∑ k ∈ range n, (varianceExcess m k (dyadicConfBase m k / 2) -
          squareSaving m k (dyadicConfBase m k / 2)) / (2 * (1+w/start m k)) := by
  filter_upwards [starting_sides,eventually_ge_atTop 2] with m hm hm'
  obtain ⟨z,hz⟩ := can_sample hm.1 hm.2
  let _ : NeZero m := ⟨hm.1.ne'⟩
  refine ⟨inferInstance,z,hz,fun n ↦ drift_from_pairs m hm.2 hz n
    (fun k ↦ dyadicConfBase m k / 2) ?_⟩
  intro k _
  have h : 2 ≤ dyadicConfBase m k :=
    hm'.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  omega

end
end Aperanton.SignedMagneticExcessAndTheReflectedWilsonPairAlongTheCrossings4D
