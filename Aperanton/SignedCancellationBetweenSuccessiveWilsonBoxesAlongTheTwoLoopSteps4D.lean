/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedAlignmentAndTheCutDifferenceOfTheProjectedWilsonSeam4D

/-!
# Signed cancellation between successive Wilson boxes

On reaching the first crossing, double once at unchanged coupling.
Else advance by the two-loop step up to the first crossing on the
new side. The signed angular response of the larger box is integrated
against the exact loss at fixed coupling. All intermediate angular
values cancel on every uninterrupted stretch of advances.
-/

namespace Aperanton.SignedCancellationBetweenSuccessiveWilsonBoxesAlongTheTwoLoopSteps4D

open Finset Filter MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopRescaledSchedule4D (dyadicConfBase dyadicConfBase_pos)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D
  (target target_eq target_gt speed logWeight)
open Aperanton.FirstWilsonCrossingsAndTheSignedTwoLoopTimeOfTheCollarBound4D
  (cap cap_lt first_eq coefficients successor dyadic_start doubled closed_interval
   starting_sides before)
open Aperanton.SignedAreaOfTheMagneticDifferencesAcrossWholeWilsonCrossings4D
  (start start_growth start_floor start_pos)
open Aperanton.TheReflectedMidpointPairInTheProjectedWilsonSeam4D (arc arc_strict)
open Aperanton.SignedMagneticExcessAndTheReflectedWilsonPairAlongTheCrossings4D
  (varianceExcess)
open Aperanton.SignedAlignmentAndTheCutDifferenceOfTheProjectedWilsonSeam4D
  (response arc_integral recovery balance)
open SwapDefectSpine

noncomputable section
set_option autoImplicit false

local notation "A" => swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
local notation "base" => ((187 : ℝ) / 1000)
local notation "w" => logWeight

def increment (x : ℝ) := speed * (1 + w / x)

def width := arc (1 / 80) - arc cap

theorem width_pos : 0 < width :=
  sub_pos.mpr (arc_strict (by norm_num [cap]) cap_lt)

theorem increment_pos {x : ℝ} (hx : 0 < x) : 0 < increment x := by
  obtain ⟨hw,hs⟩ := coefficients
  unfold increment
  positivity

private theorem increment_anti {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    increment y ≤ increment x :=
  mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (div_le_div_of_nonneg_left coefficients.1.le hx h)) coefficients.2.le

private theorem increase (x : ℝ) : target x = x + increment x := by
  rw [target_eq,increment]
  ring

private theorem arc_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : arc x ≤ arc y := by
  rcases h.eq_or_lt with e|e
  · exact (congrArg arc e).le
  exact (arc_strict hx e).le

private theorem ann (L : ℕ) (x : ℝ) : 0 ≤ A x L :=
  su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg _ _

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N]
local notation "L" => dyadicConfBase N
local notation "x" => start N

/-- Begin at the first crossing on side i. All values before i
are just the first crossings and are omitted from the sums. -/
def path (i : ℕ) : ℕ → ℝ
  | 0 => x 0
  | k + 1 =>
    if k < i then x (k + 1)
    else if path i k = x k then x k
    else min (target (path i k)) (x (k + 1))

omit [NeZero N] in
theorem path_start {k i : ℕ} (h : k ≤ i) : path N i k = x k := by
  cases k with
  | zero => rfl
  | succ k => rw [path,ite_eq_left (by omega)]

omit [NeZero N] in
theorem path_step {i k : ℕ} (hi : i ≤ k) :
    path N i (k + 1) = if path N i k = x k then x k
      else min (target (path N i k)) (x (k + 1)) := by
  rw [path,ite_eq_right hi.not_gt]

theorem path_interval (hs : A base N ≤ 1 / 80) (i k : ℕ) :
    base ≤ path N i k ∧ path N i k ≤ x k := by
  induction k with
  | zero => rw [path]; exact ⟨start_floor _ _,le_rfl⟩
  | succ k ih =>
    by_cases h : k < i
    · rw [path_start N (by omega)]
      exact ⟨start_floor _ _,le_rfl⟩
    rw [path_step N (by omega)]
    split
    · exact ⟨start_floor _ _,(start_growth N hs k).le⟩
    exact ⟨le_min (ih.1.trans (target_gt (lt_of_lt_of_le (by norm_num) ih.1)).le)
      (start_floor _ _),min_le_right _ _⟩

theorem path_pos (hs : A base N ≤ 1 / 80) (i k : ℕ) : 0 < path N i k :=
  lt_of_lt_of_le (by norm_num) (path_interval N hs i k).1

theorem path_cold (hs : A base N ≤ 1 / 80) (i k : ℕ) :
    A (path N i k) (L k) ≤ 1 / 80 :=
  closed_interval (dyadicConfBase_pos (NeZero.pos N) _) (dyadic_start hs k)
    (path_interval N hs i k)

theorem path_range (hs : A base N ≤ 1 / 80) {i k : ℕ} (hi : i ≤ k) :
    path N i k ≤ path N i (k + 1) ∧ path N i (k + 1) ≤ target (path N i k) := by
  have hp := target_gt (path_pos N hs i k)
  rw [path_step N hi]
  split
  · rename_i e
    rw [← e]
    exact ⟨le_rfl,hp.le⟩
  exact ⟨le_min hp.le ((path_interval N hs i k).2.trans (start_growth N hs k).le),
    min_le_left _ _⟩

def level (i k : ℕ) := arc (A (path N i k) (L k))

def cooling (i k : ℕ) := level N i k - arc (A (path N i k) (L (k + 1)))

theorem cooling_nonneg (hs : A base N ≤ 1 / 80) (i k : ℕ) : 0 ≤ cooling N i k := by
  have h := ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D.wilson_double_sq
    su2GaugeCarrier (path_cold N hs i k)
  have hl := ann (L k) (path N i k)
  have hu := path_cold N hs i k
  unfold cooling level
  rw [successor]
  refine sub_nonneg.mpr (arc_mono (ann _ _) (h.trans ?_))
  nlinarith only [mul_le_mul_of_nonneg_right hu hl,hl]

theorem hit_level (hs : A base N ≤ 1 / 80) {i k : ℕ} (hh : path N i k = x k) :
    level N i k = arc (1 / 80) := by
  unfold level
  rw [hh]
  exact congrArg arc (first_eq (dyadicConfBase_pos (NeZero.pos N) _) (dyadic_start hs k))

theorem cooling_at_hit (hs : A base N ≤ 1 / 80) {i k : ℕ} (hh : path N i k = x k) :
    width ≤ cooling N i k := by
  unfold width cooling
  rw [hit_level N hs hh,successor]
  exact sub_le_sub le_rfl (arc_mono (ann _ _) (doubled (path_cold N hs i k)))

def rise (i k : ℕ) :=
  ∫ t in path N i k..path N i (k + 1), response (L (k + 1)) t

theorem rise_eq (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80) {i k : ℕ} (hi : i ≤ k) :
    rise N i k = level N i (k + 1) - arc (A (path N i k) (L (k + 1))) := by
  have hl : 2 ≤ L k := hN.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  have hm : 2 * L k - 1 = (L k - 1) + (L k - 1) + 1 := by omega
  have h := arc_integral hm (by omega) (show 0 < (1:ℕ) by omega) (by omega)
    (path_pos N hs i k) (path_range N hs hi).1
  rw [show 2 * L k - 1 + 1 = 2 * L k by omega,← successor] at h
  exact h

def signedStep (i k : ℕ) :=
  if path N i k = x k then 0 else rise N i k - cooling N i k

theorem step_eq (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80) {i k : ℕ} (hi : i ≤ k)
    (hne : path N i k ≠ x k) :
    signedStep N i k = level N i (k + 1) - level N i k := by
  rw [signedStep,ite_eq_right hne,rise_eq N hN hs hi,cooling]
  ring

def cost (k : ℕ) := increment (x k) - (x (k + 1) - x k)

def factor (k : ℕ) := (1 + w / x k)⁻¹

theorem cost_eq (hs : A base N ≤ 1 / 80) {k a b : ℕ} (ha : 0 < a) (ha' : a < L k)
    (hb : 0 < b) (hb' : b < L k) :
    (varianceExcess N k a - recovery N k a b) / (2 * (1 + w / x k)) =
      factor N k * cost N k := by
  rw [balance N hs ha ha' hb hb',cost,increment,factor]
  have hx := start_pos N k
  have hw := coefficients.1
  field_simp

private theorem factors (hs : A base N ≤ 1 / 80) (k : ℕ) :
    0 < factor N k ∧ factor N k ≤ 1 ∧ factor N k ≤ factor N (k + 1) := by
  have hp := start_pos N k
  have hq := start_pos N (k + 1)
  have hw := coefficients.1
  unfold factor
  refine ⟨by positivity,inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)),?_⟩
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (add_le_add le_rfl (div_le_div_of_nonneg_left hw.le hp (start_growth N hs k).le))

/-- Increasing weights let one retain a whole signed suffix. In particular
even a long interval with a negative contribution is kept in full. -/
private theorem suffix (hs : A base N ≤ 1 / 80) {h n : ℕ} (hn : h ≤ n) :
    ∃ i ∈ Icc h n, 0 ≤ ∑ k ∈ Ico i n, cost N k ∧
      (∑ k ∈ Ico h n, factor N k * cost N k) ≤ factor N n * ∑ k ∈ Ico i n, cost N k := by
  induction n, hn using Nat.le_induction with
  | «base» => exact ⟨h,by simp,by simp,by simp⟩
  | succ k hk ih =>
    obtain ⟨i,hi,_,hu⟩ := ih
    obtain ⟨hil,hir⟩ := mem_Icc.mp hi
    obtain ⟨hp,_,hf⟩ := factors N hs k
    have ht : (∑ j ∈ Ico h (k + 1), factor N j * cost N j) ≤
        factor N k * ∑ j ∈ Ico i (k + 1), cost N j := by
      rw [sum_Ico_succ_top hk,sum_Ico_succ_top hir,mul_add]
      exact add_le_add hu le_rfl
    rcases le_total 0 (∑ j ∈ Ico i (k + 1), cost N j) with ha|ha
    · exact ⟨i,mem_Icc.mpr ⟨hil,Nat.le_succ_of_le hir⟩,ha,
        ht.trans (mul_le_mul_of_nonneg_right hf ha)⟩
    refine ⟨k + 1,mem_Icc.mpr ⟨Nat.le_succ_of_le hk,le_rfl⟩,by simp,?_⟩
    simpa using ht.trans (mul_nonpos_of_nonneg_of_nonpos hp.le ha)

private theorem step_lower (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80) {i k : ℕ} (hi : i ≤ k) :
    level N i (k + 1) - level N i k + (if path N i k = x k then width else 0)
      ≤ signedStep N i k := by
  by_cases e : path N i k = x k
  · have h := cooling_at_hit N hs e
    unfold cooling at h
    have hp : path N i (k + 1) = path N i k := by rw [path_step N hi,ite_eq_left e,e]
    rw [signedStep,ite_eq_left e,ite_eq_left e]
    unfold level at h ⊢
    rw [hp]
    linarith only [h]
  rw [ite_eq_right e,step_eq N hN hs hi e,add_zero]

omit [NeZero N] in
private theorem level_sum (i : ℕ) {j r : ℕ} (h : j ≤ r) :
    (∑ k ∈ Ico j r, (level N i (k + 1) - level N i k)) = level N i r - level N i j := by
  induction r, h using Nat.le_induction with
  | «base» => simp
  | succ k hk ih => rw [sum_Ico_succ_top hk,ih]; ring

/-- Two returns to the first-crossing level force a fixed net angular
increase on the moving steps, with no absolute values on those steps. -/
theorem return_gain (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80) {i j r : ℕ} (hi : i ≤ j)
    (hjr : j < r) (hj : path N i j = x j) (hr : path N i r = x r) :
    width ≤ ∑ k ∈ Ico j r, signedStep N i k := by
  have h := sum_le_sum (s := Ico j r) (fun k hk ↦
    step_lower N hN hs (hi.trans (mem_Ico.mp hk).1))
  rw [sum_add_distrib,level_sum N i hjr.le,hit_level N hs hj,hit_level N hs hr,
    sub_self,zero_add] at h
  refine le_trans ?_ h
  have hp : j ∈ Ico j r := mem_Ico.mpr ⟨le_rfl,hjr⟩
  have he := single_le_sum (f := fun k ↦ if path N i k = x k then width else 0)
    (fun k _ ↦ by
      split
      · exact width_pos.le
      exact le_rfl) hp
  simpa only [ite_eq_left hj] using he

local notation "U" => increment base

private theorem umax : 0 < U := increment_pos (by norm_num)

private theorem moving (hs : A base N ≤ 1 / 80) {i k : ℕ} (hi : i ≤ k)
    (hk : path N i k ≠ x k) (hk' : path N i (k + 1) ≠ x (k + 1)) :
    increment (x k) ≤ path N i (k + 1) - path N i k := by
  have h : path N i (k + 1) = target (path N i k) := by
    rw [path_step N hi,ite_eq_right hk] at hk' ⊢
    exact min_eq_left (le_of_not_ge fun he ↦ hk' (min_eq_right he))
  rw [h,increase,add_sub_cancel_left]
  exact increment_anti (path_pos N hs i k) (path_interval N hs i k).2

private theorem fee (hs : A base N ≤ 1 / 80) {i k : ℕ} (hi : i ≤ k) :
    increment (x k) - (path N i (k + 1) - path N i k) ≤ U :=
  (sub_le_self _ (sub_nonneg.mpr (path_range N hs hi).1)).trans
    (increment_anti (by norm_num) (start_floor N k))

def price := 2 * U / width

theorem price_pos : 0 < price := div_pos (mul_pos (by norm_num) umax) width_pos

private theorem completed (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80) {i n : ℕ} (hi : i ≤ n) :
    ∃ r ∈ Icc i n, path N i r = x r ∧
      (∑ k ∈ Ico i n, cost N k) + (x n - path N i n) ≤
        price * (∑ k ∈ Ico i r, signedStep N i k) + (if path N i n = x n then 0 else U) := by
  induction n, hi using Nat.le_induction with
  | «base» =>
    have h := path_start N (le_refl i)
    exact ⟨i,by simp,h,by simp [h]⟩
  | succ k hk ih =>
    obtain ⟨r,hr,he,hu⟩ := ih
    obtain ⟨hl,hh⟩ := mem_Icc.mp hr
    have hf := fee N hs hk
    by_cases h : path N i (k + 1) = x (k + 1)
    · refine ⟨k + 1,mem_Icc.mpr ⟨Nat.le_succ_of_le hk,le_rfl⟩,h,?_⟩
      have hb : 2 * U ≤ price * ∑ j ∈ Ico r (k + 1), signedStep N i j := by
        have hg := mul_le_mul_of_nonneg_left
          (return_gain N hN hs hl (Nat.lt_succ_of_le hh) he h) price_pos.le
        rwa [show price * width = 2 * U from div_mul_cancel₀ _ width_pos.ne'] at hg
      have hd : (if path N i k = x k then (0:ℝ) else U) ≤ U := by
        split
        · exact umax.le
        exact le_rfl
      rw [ite_eq_left h,sum_Ico_succ_top hk,← sum_Ico_consecutive _ hl (Nat.le_succ_of_le hh)]
      unfold cost at hu ⊢
      linarith only [hu,hf,hb,hd]
    refine ⟨r,mem_Icc.mpr ⟨hl,Nat.le_succ_of_le hh⟩,he,?_⟩
    rw [ite_eq_right h,sum_Ico_succ_top hk]
    unfold cost at hu ⊢
    by_cases e : path N i k = x k
    · rw [ite_eq_left e] at hu
      linarith only [hu,hf]
    rw [ite_eq_right e] at hu
    linarith only [hu,moving N hs hk e h]

def corrected (a b : ℕ → ℕ) (k : ℕ) :=
  (varianceExcess N k (a k) - recovery N k (a k) (b k)) / (2 * (1 + w / x k))

/-- The bound covers every interval and both signs of the corrected sum.
The comparison on the right uses one path, and ends at a completed return.
There is at most one step of cost outside the signed sum, independent of
the sizes of the boxes and the lengths of all the crossings. -/
theorem across_scales (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80)
    {h n : ℕ} (hn : h ≤ n) (a b : ℕ → ℕ)
    (hab : ∀ k ∈ Ico h n, 0 < a k ∧ a k < L k ∧ 0 < b k ∧ b k < L k) :
    ∃ i ∈ Icc h n, ∃ r ∈ Icc i n, path N i r = x r ∧
      (∑ k ∈ Ico h n, corrected N a b k) ≤
        U + price * ∑ k ∈ Ico i r, signedStep N i k := by
  obtain ⟨i,hi,hp,hu⟩ := suffix N hs hn
  obtain ⟨r,hr,he,hc⟩ := completed N hN hs (mem_Icc.mp hi).2
  refine ⟨i,hi,r,hr,he,?_⟩
  have hsum : (∑ k ∈ Ico h n, corrected N a b k) =
      ∑ k ∈ Ico h n, factor N k * cost N k := by
    refine sum_congr rfl fun k hk ↦ ?_
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hab k hk
    exact cost_eq N hs h₁ h₂ h₃ h₄
  rw [hsum,add_comm]
  refine hu.trans ((mul_le_of_le_one_left hp (factors N hs n).2.1).trans ?_)
  refine (le_add_of_nonneg_right (sub_nonneg.mpr (path_interval N hs i n).2)).trans
    (hc.trans (add_le_add le_rfl ?_))
  split
  · exact umax.le
  exact le_rfl

private theorem reciprocal_sum (hs : A base N ≤ 1 / 80) {i r : ℕ} (hi : i ≤ r) :
    (∑ k ∈ Ico i r, (1 / path N i k - 1 / path N i (k + 1))) ≤ 1 / base := by
  have h : (∑ k ∈ Ico i r, (1 / path N i k - 1 / path N i (k + 1))) =
      1 / path N i i - 1 / path N i r := by
    induction r, hi using Nat.le_induction with
    | «base» => simp
    | succ k hk ih => rw [sum_Ico_succ_top hk,ih]; ring
  rw [h]
  exact (sub_le_self _ (one_div_pos.mpr (path_pos N hs i r)).le).trans
    (one_div_le_one_div_of_le (by norm_num) (path_interval N hs i i).1)

theorem corrected_le (hs : A base N ≤ 1 / 80) {a b : ℕ → ℕ} {k : ℕ}
    (hab : 0 < a k ∧ a k < L k ∧ 0 < b k ∧ b k < L k) :
    corrected N a b k ≤ speed := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hab
  have hx := start_pos N k
  have hw := coefficients.1
  unfold corrected
  rw [balance N hs h₁ h₂ h₃ h₄,div_le_iff₀ (by positivity)]
  linear_combination 2 * (start_growth N hs k).le

/-- Excess above the explicit bound forces one genuine advance at
positive coupling whose integrated angular response exceeds the full
fixed-coupling contraction by more than the reciprocal allowance. -/
theorem large_step (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80)
    {h n : ℕ} (hn : h ≤ n) (a b : ℕ → ℕ)
    (hab : ∀ k ∈ Ico h n, 0 < a k ∧ a k < L k ∧ 0 < b k ∧ b k < L k)
    {C : ℝ} (hC : 0 ≤ C)
    (hex : U + price * (C * (1 / base)) < ∑ k ∈ Ico h n, corrected N a b k) :
    ∃ i ≥ h, ∃ k ∈ Ico i n, path N i k < x k ∧
      path N i k < path N i (k + 1) ∧
      path N i (k + 1) = min (target (path N i k)) (x (k + 1)) ∧
      cooling N i k + C * (1 / path N i k - 1 / path N i (k + 1)) < rise N i k := by
  obtain ⟨i,hi,r,hr,_,hc⟩ := across_scales N hN hs hn a b hab
  have ht : C * (1 / base) < ∑ k ∈ Ico i r, signedStep N i k :=
    lt_of_mul_lt_mul_left (lt_of_add_lt_add_left (hex.trans_le hc)) price_pos.le
  have he : ∃ k ∈ Ico i r, C * (1 / path N i k - 1 / path N i (k + 1)) <
      signedStep N i k := by
    by_contra! h
    apply ht.not_ge
    refine (sum_le_sum h).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (reciprocal_sum N hs (mem_Icc.mp hr).1) hC
  obtain ⟨k,hk,hu⟩ := he
  obtain ⟨hik,hkr⟩ := mem_Ico.mp hk
  have hp := path_pos N hs i k
  have hne : path N i k ≠ x k := by
    intro e
    rw [signedStep,ite_eq_left e] at hu
    exact hu.not_ge (mul_nonneg hC (sub_nonneg.mpr (one_div_le_one_div_of_le hp
      (path_range N hs hik).1)))
  have hg : path N i (k + 1) = min (target (path N i k)) (x (k + 1)) := by
    rw [path_step N hik,ite_eq_right hne]
  have hx := lt_of_le_of_ne (path_interval N hs i k).2 hne
  refine ⟨i,(mem_Icc.mp hi).1,k,mem_Ico.mpr ⟨hik,hkr.trans_le (mem_Icc.mp hr).2⟩,
    hx,?_,hg,?_⟩
  · rw [hg]
    exact lt_min (target_gt hp) (hx.trans (start_growth N hs k))
  rw [signedStep,ite_eq_right hne] at hu
  exact (add_comm _ _).trans_lt (lt_sub_iff_add_lt.mp hu)

/-- The obstruction must survive at arbitrarily late sides and exceed
every fixed multiple of the reciprocal drop. All quantities here are
evaluated on the original Wilson boxes at the two consecutive sides. -/
theorem forced_at_late_sides (hN : 2 ≤ N) (hs : A base N ≤ 1 / 80) (a b : ℕ → ℕ)
    (hab : ∀ k, 0 < a k ∧ a k < L k ∧ 0 < b k ∧ b k < L k)
    (hu : ∀ B : ℝ, ∃ n, B < ∑ k ∈ range n, corrected N a b k)
    (h : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ k ≥ h, ∃ u v : ℝ, base ≤ u ∧ u < x k ∧ u < v ∧ v = min (target u) (x (k + 1)) ∧
      A u (L k) < 1 / 80 ∧ A v (L (k + 1)) ≤ 1 / 80 ∧
      arc (A u (L k)) - arc (A u (L (k + 1))) + C * (1/u - 1/v) <
        ∫ t in u..v, response (L (k + 1)) t := by
  obtain ⟨n,hn⟩ := hu (h * speed + (U + price * (C * (1 / base))))
  have hm (j : ℕ) : (∑ k ∈ range j, corrected N a b k) ≤ j * speed := by
    have he := sum_le_sum (s := range j) (fun k _ ↦ corrected_le N hs (hab k))
    simpa only [sum_const,card_range,nsmul_eq_mul] using he
  have hin : h ≤ n := by
    by_contra! e
    have he := (hm n).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr e.le) coefficients.2.le)
    have ht := price_pos
    have ht' := umax
    exact hn.not_ge (he.trans (le_add_of_nonneg_right (by positivity)))
  rw [← sum_range_add_sum_Ico _ hin] at hn
  obtain ⟨i,hi,k,hk,hl,hg,he,hq⟩ := large_step N hN hs hin a b (fun t _ ↦ hab t) hC
    (by linarith only [hn,hm h])
  have hp := (path_interval N hs i k).1
  exact ⟨k,hi.trans (mem_Ico.mp hk).1,_,_,hp,hl,hg,he,
    before (dyadicConfBase_pos (NeZero.pos N) k) hp hl,path_cold N hs i (k + 1),hq⟩

end
end Aperanton.SignedCancellationBetweenSuccessiveWilsonBoxesAlongTheTwoLoopSteps4D
