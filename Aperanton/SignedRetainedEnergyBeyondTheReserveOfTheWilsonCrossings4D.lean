/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D

/-!
# Signed retained energy beyond the reserve of the Wilson crossings

Keep both retained energies when integrating the magnetic force equation.
The coefficient 1/8 in that equation exceeds the two-loop logarithmic
weight. This gives an extra positive allowance at each first crossing,
even after using the whole reserve. The error from differentiating the
force factor has a telescoping majorant.

If the retained terms are discarded, their cost on the crossings with
a positive clock deficit grows at most logarithmically in the number of
selected crossings, independently of their positions or spacing.

For the actual drift, start at its minimum on the prefix. Partial
summation then preserves the signed magnetic excess and pays a positive
logarithmic allowance on the whole remaining interval.
-/

namespace Aperanton.SignedRetainedEnergyBeyondTheReserveOfTheWilsonCrossings4D

open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start spanTime reserve field area critical critical_pos start_floor start_pos
   start_growth reserve_floor field_cont energy flux energy_deriv drop drop_nn drop_sum)
open Finset Filter MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.Psychrotes (carrier_defect_continuous)
open Aperanton.PlaquetteSliceCumulant4D (continuous_ymExpect4D_param)
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt samples first first_eq dyadic_start coefficients successor drift time_identity
   time_deriv starting_sides can_sample)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (logWeight lowerClock speed)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D
  (margin margin_pos)
open Aperanton.SquaredMagneticDifferencesInTheSignedAngularPairingOfTheWilsonBoxes4D
  (blocks blocks_cont slope_split)
open Aperanton.CumulativeControlOfTheSignedAngularTrialOnTheWilsonCrossings4D
  (scale retained)
open Aperanton.ColdWindowOfSU2UpTo187ThousandthsInAFixedGaugeOfTheKeptLinks4D
  (faithfulOneLoopSlope_le_window)
open Aperanton.ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D (su2F)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "δ" => ((1 : ℝ) / 80 - cap)


local notation "E" => ymExpect4D G χ
local notation "w" => logWeight

theorem weight_lt : w < 1/8 := by
  unfold logWeight
  linarith only [faithfulOneLoopSlope_le_window su2F rfl]

private theorem speed_small : speed < 1/2 := by
  unfold speed
  have hx := ColdOrbitOfTheWilsonComparison4D.faithfulOneLoopSlope_pos su2F
  linarith only [faithfulOneLoopSlope_le_window su2F rfl,
    mul_lt_mul_of_pos_left Real.log_two_lt_d9 hx]

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N]
local notation "L" => dyadicConfBase N

def remainder (k : ℕ) (t : ℝ) :=
  E t (boxFull4D (2*L k)) (blocks k k) - 2 * E t (boxHalf4D (2*L k)) (blocks k k)

def signedMass (k : ℕ) := ∫ t in start N k..start N (k+1), remainder N k t

def overflow (k : ℕ) := area N k - reserve N k

def bonus (k : ℕ) := (δ * (1/8 - w) + reserve N k / 8) / start N k

theorem bonus_pos (hb : A base N ≤ 1 / 80) (k : ℕ) : 0 < bonus N k :=
  div_pos (add_pos (mul_pos (sub_pos.mpr cap_lt) (sub_pos.mpr weight_lt))
    (div_pos (margin_pos.trans_le (reserve_floor N hb k)) (by norm_num))) (start_pos N k)

theorem remainder_cont (k : ℕ) : Continuous (remainder N k) := by
  have h (P : Fin 4 → ℕ) [∀ i, NeZero (P i)] :=
    continuous_ymExpect4D_param (continuous_charPlaq G su2FundRep) P
      (fun _ ↦ blocks k k) ((blocks_cont k k).comp continuous_snd)
  exact (h (boxFull4D (2 * L k))).sub (continuous_const.mul (h (boxHalf4D (2 * L k))))

/-- The endpoint contribution from differentiating the force factor is
bounded by the drop in reciprocal coupling divided by 640. -/
theorem signed_floor (hb : A base N ≤ 1 / 80) (k : ℕ) :
    let x := start N k
    let y := start N (k+1)
    δ - critical * (y-x) + (δ + reserve N k)/(8*x) ≤
      overflow N k + signedMass N k + drop N k / 640 := by
  intro x y
  have hx : 0 < x := start_pos N k
  have hy : 0 < y := start_pos N _
  have hh : x ≤ y := (start_growth N hb k).le
  have hl := dyadicConfBase_pos (NeZero.pos N) k
  have ha : A y (2 * L k) = 1 / 80 := by
    unfold y start
    rw [successor]
    exact first_eq (by omega) (by rw [← successor]; exact dyadic_start hb (k+1))
  have hd (t : ℝ) (ht : t ∈ Set.uIcc x y) : 0 < t := by
    rw [Set.uIcc_of_le hh] at ht
    exact hx.trans_le ht.1
  have hi : IntervalIntegrable (flux N k) volume x y := by
    have hf : ContinuousOn (flux N k) (Set.uIcc x y) := by
      have hi := (Klitys.continuous_defectSlope (continuous_charPlaq G su2FundRep) (2*L k))
      have hj := carrier_defect_continuous su2GaugeCarrier (2*L k)
      have hm : ContinuousOn (fun t : ℝ ↦ 8*t) (Set.uIcc x y) :=
        (continuous_const.mul continuous_id').continuousOn
      have hn (t : ℝ) (ht : t ∈ Set.uIcc x y) : 8*t ≠ 0 := by have := hd t ht; positivity
      exact ((continuousOn_const.add (continuousOn_const.div hm hn)).mul hi.continuousOn).sub
        ((continuousOn_const.div (hm.pow 2) (fun t ht ↦ pow_ne_zero _ (hn t ht))).mul
          hj.continuousOn)
    exact hf.intervalIntegrable
  have hc : IntervalIntegrable (fun t ↦ field N k t - critical) volume x y :=
    ((field_cont N k).sub continuous_const).intervalIntegrable _ _
  have hr := (remainder_cont N k).intervalIntegrable x y (μ := volume)
  have h := intervalIntegral.integral_mono_on hh hi
    ((hc.add hr).add (intervalIntegrable_const (c := critical))) fun t ht ↦ by
      have hp := hx.trans_le ht.1
      have hn : 0 ≤ A t (2 * L k) := su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _
      change flux N k t ≤ field N k t - critical + remainder N k t + critical
      unfold flux
      rw [slope_split (by omega : 2 ≤ 2 * L k) hp k k k k]
      change field N k t + remainder N k t - _ ≤ _
      linarith only [mul_nonneg (by positivity : 0 ≤ 8/(8*t)^2) hn]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ energy_deriv N k (hd t ht)) hi,
    intervalIntegral.integral_add (hc.add hr) intervalIntegrable_const,
    intervalIntegral.integral_add hc hr, intervalIntegral.integral_const, smul_eq_mul] at h
  change energy N k y - energy N k x ≤ area N k + signedMass N k + (y-x)*critical at h
  unfold energy at h
  rw [ha] at h
  unfold overflow reserve drop
  change δ - critical * (y-x) + (δ + (cap - A x _))/(8*x) ≤
    area N k - (cap - A x _) + signedMass N k + (1/x - 1/y)/640
  linear_combination h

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

theorem crossing (hb : A base N ≤ 1 / 80) (k : ℕ) :
    critical * (1 + w / start N k) * (speed - spanTime N k) ≤
      overflow N k + signedMass N k - bonus N k + drop N k / 640 := by
  have hs : critical * speed = δ := div_mul_cancel₀ _ coefficients.2.ne'
  have ht := mul_le_mul_of_nonneg_left (clock_lower N hb k) critical_pos.le
  unfold bonus
  linear_combination signed_floor N hb k + ht + (1 + w / start N k) * hs

/-- No reserve fraction and no restriction on which crossings are chosen. -/
theorem signed_cumulative (hb : A base N ≤ 1 / 80) (I : Finset ℕ) :
    ∑ k ∈ I, max (critical * (speed - spanTime N k) -
      max (overflow N k + signedMass N k - bonus N k) 0) 0 ≤ (1 / base) / 640 := by
  have hw := coefficients.1
  refine le_trans (sum_le_sum (g := fun k ↦ drop N k / 640) ?_) ?_
  · intro k _
    have hp := div_nonneg (drop_nn N hb k) (by norm_num : (0:ℝ) ≤ 640)
    refine max_le ?_ hp
    by_cases ht : speed ≤ spanTime N k
    · exact (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos critical_pos.le
        (sub_nonpos.mpr ht)).trans (le_max_right _ _))).trans hp
    have ha := mul_nonneg (mul_nonneg critical_pos.le
      (div_pos hw (start_pos N k)).le) (sub_nonneg.mpr (le_of_not_ge ht))
    linarith only [ha,crossing N hb k,le_max_left (overflow N k +
      signedMass N k - bonus N k) 0]
  · rw [← sum_div]
    exact div_le_div_of_nonneg_right (drop_sum N hb I) (by norm_num)

def logStep (k : ℕ) := Real.log (start N (k+1)) - Real.log (start N k)

theorem logStep_nn (hb : A base N ≤ 1 / 80) (k : ℕ) : 0 ≤ logStep N k :=
  sub_nonneg.mpr (Real.log_le_log (start_pos N k) (start_growth N hb k).le)

theorem mass_upper (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (k : ℕ) :
    signedMass N k ≤ scale N * logStep N k := by
  let x := start N k
  let y := start N (k+1)
  have hh : x ≤ y := (start_growth N hb k).le
  have hp (t : ℝ) (ht : t ∈ Set.uIcc x y) : 0 < t := by
    rw [Set.uIcc_of_le hh] at ht
    exact (start_pos N k).trans_le ht.1
  have hf : ContinuousOn (fun t ↦ scale N / t) (Set.uIcc x y) :=
    continuousOn_const.div continuousOn_id (fun t ht ↦ (hp t ht).ne')
  have hd (t : ℝ) (ht : t ∈ Set.uIcc x y) :
      HasDerivAt (fun s ↦ scale N * Real.log s) (scale N / t) t := by
    simpa only [div_eq_mul_inv] using ((Real.hasDerivAt_log (hp t ht).ne').const_mul (scale N))
  have hi : IntervalIntegrable (fun t ↦ scale N / t) volume x y := hf.intervalIntegrable
  have hr := (remainder_cont N k).intervalIntegrable x y (μ := volume)
  have h := intervalIntegral.integral_mono_on hh hr hi fun t ht ↦
    (abs_le.mp (retained N hN k ((start_pos N k).trans_le ht.1))).2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi] at h
  rw [logStep,mul_sub]
  exact h

/-- Disjoint intervals of length at most one have a total logarithmic
width bounded by that of the same lengths packed against the base. -/
theorem logStep_sum (hb : A base N ≤ 1 / 80) (I : Finset ℕ)
    (hl : ∀ k ∈ I, start N (k + 1) - start N k ≤ 1) :
    ∑ k ∈ I, logStep N k ≤ Real.log (1 + I.card / base) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h ↦ (hlt a h).false
    have hi : s ⊆ range a := fun i h ↦ mem_range.mpr (hlt i h)
    have hb' := sum_le_sum_of_subset_of_nonneg (f := logStep N) hi
      (fun i _ _ ↦ logStep_nn N hb i)
    change (∑ i ∈ s, logStep N i) ≤ ∑ i ∈ range a,
      (Real.log (start N (i+1)) - Real.log (start N i)) at hb'
    rw [sum_range_sub (fun i ↦ Real.log (start N i))] at hb'
    have hx := start_pos N a
    have hy := start_pos N (a+1)
    have hm := Real.exp_le_exp.mpr hb'
    rw [Real.exp_sub,Real.exp_log hx,Real.exp_log (start_pos N 0)] at hm
    have hn := hm.trans (div_le_div_of_nonneg_left hx.le (by norm_num) (start_floor N 0))
    have hv := ih (fun i h ↦ hl i (mem_insert_of_mem h))
    have hu := hl a (mem_insert_self _ _)
    rw [sum_insert ha,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,Real.exp_add,
      show logStep N a = Real.log (start N (a+1)) - Real.log (start N a) from rfl,
      Real.exp_sub,Real.exp_log hy,Real.exp_log hx]
    let p := Real.exp (∑ i ∈ s, logStep N i)
    calc
      _ = p + (start N (a+1) - start N a) * (p / start N a) := by
        unfold p
        field_simp
        ring
      _ ≤ 1 + s.card / base + 1 * (1/base) := by
        refine add_le_add hv (mul_le_mul hu ?_ (by unfold p; positivity) (by norm_num))
        rw [div_le_iff₀ hx]
        exact hn.trans_eq (by ring)
      _ = _ := by ring

private theorem span_lower (hb : A base N ≤ 1 / 80) (k : ℕ) :
    start N (k+1) - start N k ≤ 2 * spanTime N k := by
  have hx := start_pos N k
  have hw := coefficients.1
  have hl : w / start N k ≤ 1 := (div_le_one hx).mpr
    (weight_lt.le.trans (le_trans (by norm_num) (start_floor N k)))
  have hh := clock_lower N hb k
  have hp := pos_of_mul_pos_right ((sub_pos.mpr (start_growth N hb k)).trans_le hh)
    (by positivity)
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [hl]) hp.le)

private theorem short_interval (hb : A base N ≤ 1 / 80) (k : ℕ)
    (hk : spanTime N k < speed) : start N (k+1) - start N k ≤ 1 := by
  linarith only [span_lower N hb k,hk,speed_small]

/-- On any finite selection, after charging only the amount over the
whole reserve, the remaining positive deficits cost at most a logarithm. -/
theorem magnetic_cumulative (hN : 2 ≤ N) (hb : A base N ≤ 1 / 80) (I : Finset ℕ) :
    ∑ k ∈ I, max (critical * (speed - spanTime N k) - max (overflow N k) 0) 0 ≤
      scale N * Real.log (1 + I.card / base) + (1 / base) / 640 := by
  let J := I.filter (fun k ↦ spanTime N k < speed)
  have hp : 0 ≤ scale N := by unfold scale; positivity
  have hs := logStep_sum N hb J
    (fun k hk ↦ short_interval N hb k (mem_filter.mp hk).2)
  have hn := mul_le_mul_of_nonneg_left (hs.trans (Real.log_le_log (by positivity)
    (add_le_add le_rfl (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (show J.card ≤ I.card from card_filter_le I _)) (by norm_num))))) hp
  have h (k : ℕ) (hk : k ∈ I) (hn : k ∉ J) :
      max (critical * (speed - spanTime N k) - max (overflow N k) 0) 0 = 0 := by
    have hh : speed ≤ spanTime N k :=
      le_of_not_gt (fun ha ↦ hn (mem_filter.mpr ⟨hk,ha⟩))
    exact max_eq_right (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos critical_pos.le
      (sub_nonpos.mpr hh)).trans (le_max_right _ _)))
  rw [← sum_subset (show J ⊆ I from filter_subset _ _) h]
  refine le_trans (sum_le_sum (g := fun k ↦ scale N * logStep N k + drop N k / 640) ?_) ?_
  · intro k hk
    have ht := sub_nonneg.mpr (mem_filter.mp hk).2.le
    have ha := mul_nonneg (mul_nonneg critical_pos.le
      (div_pos coefficients.1 (start_pos N k)).le) ht
    refine max_le ?_ (add_nonneg (mul_nonneg hp (logStep_nn N hb k))
      (div_nonneg (drop_nn N hb k) (by norm_num)))
    linarith only [ha,crossing N hb k,le_max_left (overflow N k) 0,
      mass_upper N hN hb k,bonus_pos N hb k]
  · rw [sum_add_distrib,← mul_sum,← sum_div]
    exact add_le_add hn (div_le_div_of_nonneg_right (drop_sum N hb J) (by norm_num))

def gain := δ * (1/8 - w) + margin/8

theorem gain_pos : 0 < gain :=
  add_pos (mul_pos (sub_pos.mpr cap_lt) (sub_pos.mpr weight_lt))
    (div_pos margin_pos (by norm_num))

def line (i k : ℕ) := start N i + 2 * speed * ((k : ℝ) - i)

theorem line_pos {i k : ℕ} (hik : i ≤ k) : 0 < line N i k :=
  add_pos_of_pos_of_nonneg (start_pos N i)
    (mul_nonneg (mul_pos (by norm_num) coefficients.2).le
      (sub_nonneg.mpr (Nat.cast_le.mpr hik)))

private theorem log_increment {i k : ℕ} (hik : i ≤ k) :
    gain / (2 * speed) * (Real.log (line N i (k+1)) - Real.log (line N i k)) ≤
      gain / line N i k := by
  have hx := line_pos N hik
  have hy := line_pos N (Nat.le_succ_of_le hik)
  have hs := coefficients.2
  rw [← Real.log_div hy.ne' hx.ne']
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx))
    (div_pos gain_pos (by positivity : 0 < 2 * speed)).le).trans_eq ?_
  rw [show line N i (k+1) = line N i k + 2 * speed by unfold line; push_cast; ring]
  field_simp
  ring

variable {z : ℕ → ℝ}

omit [NeZero N] in
private theorem drift_step (hs : samples N z) (k : ℕ) :
    drift N z (k+1) = drift N z k + (speed - spanTime N k) := by
  rw [time_identity hs,time_identity hs,Nat.cast_succ]
  unfold spanTime start
  ring

private theorem track (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {i k : ℕ} (hik : i ≤ k) :
    start N k + 2 * (drift N z k - drift N z i) ≤ line N i k := by
  induction k, hik using Nat.le_induction with
  | «base» => simp [line]
  | succ k _ ih =>
    rw [drift_step N hs,show line N i (k+1) = line N i k + 2 * speed by
      unfold line; push_cast; ring]
    linarith only [ih,span_lower N hb k]

private theorem excursion (hb : A base N ≤ 1 / 80) (hs : samples N z)
    {i n : ℕ} (hin : i ≤ n) (hm : ∀ k ≤ n, drift N z i ≤ drift N z k) :
    critical * (1 + w / start N n) * (drift N z n - drift N z i) +
      gain / (2 * speed) * (Real.log (line N i n) - Real.log (start N i)) ≤
      ∑ k ∈ Ico i n, (overflow N k + signedMass N k + drop N k / 640) := by
  induction n, hin using Nat.le_induction with
  | «base» => simp [line]
  | succ k hik ih =>
    have ha := ih (fun j hj ↦ hm j (Nat.le_succ_of_le hj))
    have hx : start N k ≤ line N i k := by
      linarith only [track N hb hs hik,hm k (Nat.le_succ _)]
    have hw := coefficients.1
    have hn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
      (le_refl (1:ℝ)) (div_le_div_of_nonneg_left hw.le (start_pos N k)
        (start_growth N hb k).le)) critical_pos.le) (sub_nonneg.mpr (hm (k+1) le_rfl))
    have hv : gain / line N i k ≤ bonus N k := by
      refine (div_le_div_of_nonneg_left gain_pos.le (start_pos N k) hx).trans ?_
      exact div_le_div_of_nonneg_right (add_le_add le_rfl
        (div_le_div_of_nonneg_right (reserve_floor N hb k) (by norm_num))) (start_pos N k).le
    rw [sum_Ico_succ_top hik]
    rw [drift_step N hs] at hn ⊢
    linear_combination ha + hn + crossing N hb k + log_increment N hik + hv

/-- Every prefix admits a suffix starting at a minimum of the true
two-loop drift. Both signs survive summation on that suffix. -/
theorem signed_prefix (hb : A base N ≤ 1 / 80) (hs : samples N z) (n : ℕ) :
    ∃ i ≤ n, (∀ k ≤ n, drift N z i ≤ drift N z k) ∧
      critical * drift N z n +
        gain / (2 * speed) * Real.log (line N i n / start N i) ≤
        (∑ k ∈ Ico i n, (overflow N k + signedMass N k)) + (1 / start N i) / 640 := by
  obtain ⟨i,hi,hm⟩ := exists_min_image (range (n+1)) (drift N z)
    ⟨n,mem_range.mpr (Nat.lt_succ_self n)⟩
  have hin := Nat.le_of_lt_succ (mem_range.mp hi)
  have hd (k : ℕ) (hk : k ≤ n) := hm k (mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨i,hin,hd,?_⟩
  have hu := excursion N hb hs hin hd
  rw [sum_add_distrib,← sum_div] at hu
  have hdrop : ∑ k ∈ Ico i n, drop N k ≤ 1 / start N i := by
    have h := sum_range_add_sum_Ico (drop N) hin
    unfold drop at h ⊢
    rw [sum_range_sub' (fun k ↦ 1 / start N k),sum_range_sub' (fun k ↦ 1 / start N k)] at h
    linarith only [h,one_div_pos.mpr (start_pos N n)]
  have hi₀ : drift N z i ≤ 0 := (hd 0 (Nat.zero_le n)).trans_eq (by simp [drift])
  have hc := mul_nonneg (mul_nonneg critical_pos.le
    (div_pos coefficients.1 (start_pos N n)).le) (sub_nonneg.mpr (hd n le_rfl))
  rw [Real.log_div (line_pos N hin).ne' (start_pos N i).ne']
  linarith only [hu,hdrop,hc,mul_nonpos_of_nonneg_of_nonpos critical_pos.le hi₀]

/-- The drift estimate on actual sampled crossings for all sufficiently
large base sides, with the sample witnesses supplied by the Wilson law. -/
theorem actual :
    ∀ᶠ m : ℕ in atTop, ∃ _h : NeZero m, ∃ y : ℕ → ℝ, samples m y ∧
      ∀ n : ℕ, ∃ i ≤ n, (∀ k ≤ n, drift m y i ≤ drift m y k) ∧
        critical * drift m y n +
          gain / (2 * speed) * Real.log (line m i n / start m i) ≤
          (∑ k ∈ Ico i n, (overflow m k + signedMass m k)) + (1 / start m i) / 640 := by
  filter_upwards [starting_sides] with m hm
  obtain ⟨y,hy⟩ := can_sample hm.1 hm.2
  let _ : NeZero m := ⟨hm.1.ne'⟩
  exact ⟨inferInstance,y,hy,signed_prefix m hm.2 hy⟩

end
end Aperanton.SignedRetainedEnergyBeyondTheReserveOfTheWilsonCrossings4D
