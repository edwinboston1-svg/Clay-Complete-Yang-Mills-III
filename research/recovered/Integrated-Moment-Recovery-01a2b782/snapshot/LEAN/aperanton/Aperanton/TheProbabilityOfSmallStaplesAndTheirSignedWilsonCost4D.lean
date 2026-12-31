/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D
import Aperanton.TheFullWilsonDeficitInABoxByFourChessboardEstimates4D
import Aperanton.ShiftingAllSixStapleLengthsOffZeroInTheSignedWilsonSlope4D
import Aperanton.DriftFieldOfTheStepWitnessAtTheMatchedOneLoopCouplingOfSU2AlongTheDoublingSchedule4D
import Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D
import Aperanton.LatticeSchwingerO4

/-!
# Small six-staple radii on the periodic Wilson boxes

A small radius costs 108/5 of the unnormalized action deficit.
The simultaneous box estimate charges that deficit at the full
coupling with an arbitrarily small loss in its exponent. The
result beats the growth of the number of cover links at the
SU(2) two-loop speed.

Subtract the means on the two boxes with their actual multiplicities.
The constant term in each linear threshold shift cancels exactly.
Only a function supported on the small radii remains.
-/

namespace Aperanton.TheProbabilityOfSmallStaplesAndTheirSignedWilsonCost4D

open MeasureTheory Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.PerfectCoverDecimation4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheRelativePhaseBetweenTwoRetainedWilsonFieldsAtComplexCoupling4D
  (radius radius_cont radius_range)
open Aperanton.ComplexWilsonBoxesDominatedAfterOneCommonBulkDivision4D
  (cover_count bulk_identity)
open Aperanton.TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D
  (profile excess shift half_side half_even full_side full_even two_thresholds loss
    loss_nonneg loss_le_two loss_sq loss_decreasing)
open Aperanton.ShiftingAllSixStapleLengthsOffZeroInTheSignedWilsonSlope4D
  (box stars box_const box_sub box_congr box_mono)
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D
  (core action_at_small_radius)
open Aperanton.TheFullWilsonDeficitInABoxByFourChessboardEstimates4D
  (mass weight weight_cont box_mem full_box_moment)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D (speed)
open Aperanton.LowerBoundForTheAdaptiveCouplingFromWilsonBoxesOnExplicitIntervals4D
  (reference_linear)
open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D
  (band band_floor tailCost tailCost_summable)

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "W" => Aperanton.TheFullWilsonDeficitInABoxByFourChessboardEstimates4D.box
local notation "E" => ymExpect4D G χ

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

local notation "Ω" => Link4D N → G

def lengthAt (hN : ∀ i, 2 ≤ N i) (a : CoverLink N) (U : Ω) :=
  radius hN (fun k ↦ U k.val) a

theorem lengthAt_cont (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (a : CoverLink N) :
    Continuous (lengthAt hN a) :=
  (radius_cont hN hE a).comp (continuous_pi fun k ↦ continuous_apply k.val)

theorem lengthAt_merge (hN : ∀ i, 2 ≤ N i) (a : CoverLink N) (V : CoverLink N → G)
    (U : KeptLink N → G) : lengthAt hN a (merge V U) = radius hN U a := by
  have h : (fun k : KeptLink N ↦ merge V U k.val) = U := funext fun k ↦
    merge_kept V U k.property
  rw [lengthAt,h]

theorem reconstruct (U : Ω) :
    merge (fun a : CoverLink N ↦ U a.val) (fun k : KeptLink N ↦ U k.val) = U := by
  funext e
  unfold merge
  split <;> rfl

theorem core_inside (x : Site4D N) (p : Plaquette4D N) (hp : core x p.1) :
    p ∈ W Finset.univ x := by
  apply (box_mem _ _ _).mpr
  intro i _
  obtain ⟨r,hr,hr',he⟩ := hp i
  exact ⟨⟨r, by omega, by omega, he⟩,fun _ ↦
    ⟨r + 1,by omega,by omega,by rw [he,Int.cast_add,Int.cast_one,add_assoc]⟩⟩

theorem pays (hN : ∀ i, 5 ≤ N i) (hE : ∀ i, Even (N i)) (a : CoverLink N) (U : Ω)
    (h : lengthAt (fun i ↦ (by decide : 2 ≤ 5).trans (hN i)) a U ≤ 1 / 16) :
    108 / 5 ≤ mass Finset.univ a.val.1 U := by
  have e := action_at_small_radius hN hE a (fun b ↦ U b.val) (fun k ↦ U k.val) h _
    (core_inside a.val.1)
  rw [reconstruct] at e
  exact e

def small (hN : ∀ i, 2 ≤ N i) : Set (Ω) := {U | ∃ a, lengthAt hN a U ≤ 1 / 16}

theorem small_measurable (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) :
    MeasurableSet (small hN) := by
  rw [small, ofPred_exists]
  exact MeasurableSet.iUnion fun a ↦
    (isClosed_le (lengthAt_cont hN hE a) (continuous_const (y := (1 / 16 : ℝ)))).measurableSet

def major (t : ℝ) (U : Ω) :=
  ∑ a : CoverLink N, Real.exp (-(108 / 5) * t) * weight Finset.univ a.val.1 t U

theorem major_cont (t : ℝ) : Continuous (major (N := N) t) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (weight_cont _ _ _)

theorem major_nn (t : ℝ) (U : Ω) : 0 ≤ major t U := by
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

theorem one_below (hN : ∀ i, 5 ≤ N i) (hE : ∀ i, Even (N i)) {t : ℝ} (ht : 0 ≤ t)
    (a : CoverLink N) (U : Ω)
    (h : lengthAt (fun i ↦ (by decide : 2 ≤ 5).trans (hN i)) a U ≤ 1 / 16) :
    1 ≤ Real.exp (-(108 / 5) * t) * weight Finset.univ a.val.1 t U := by
  rw [weight,← Real.exp_add, Real.one_le_exp_iff]
  linarith only [mul_le_mul_of_nonneg_left (pays hN hE a U h) ht]

theorem prob_le (hN : ∀ i, 5 ≤ N i) (hE : ∀ i, Even (N i)) {t : ℝ} (ht : 0 ≤ t) :
    wilsonProb4D G χ t N (small (fun i ↦ (by decide : 2 ≤ 5).trans (hN i))) ≤ E t N (major t) := by
  refine wilsonProb4D_le_ymExpect4D G (continuous_charPlaq G su2FundRep) t N
    (small_measurable _ hE) (major_cont t) (major_nn t) ?_
  rintro U ⟨a,ha⟩
  exact (one_below hN hE ht a U ha).trans (Finset.single_le_sum
    (f := fun b : CoverLink N ↦ Real.exp (-(108 / 5) * t) * weight Finset.univ b.val.1 t U)
    (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Finset.mem_univ a))

theorem box_as_sum (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (t : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    box hN t f = E t N (fun U ↦ ∑ a, f (lengthAt hN a U)) := by
  have hc := continuous_charPlaq G su2FundRep
  have hs : Continuous (fun U : Ω ↦ ∑ a, f (lengthAt hN a U)) :=
    continuous_finsetSum _ fun i _ ↦ hf.comp (lengthAt_cont hN hE i)
  have he := integral_linkHaar_eq_iterated
    ((continuous_wilsonBoltzmann4D G (N := N) hc t).mul hs)
  simp only [Pi.mul_apply,lengthAt_merge] at he
  simp_rw [integral_mul_const] at he
  exact congrArg (· / wilsonPartition4D G χ t N) he.symm

theorem localized (hN : ∀ i, 5 ≤ N i) (hE : ∀ i, Even (N i)) {t : ℝ} (ht : 0 ≤ t)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ r ∈ Icc (0 : ℝ) 6, 0 ≤ f r ∧ f r ≤ 1 ∧ (1 / 16 < r → f r = 0)) :
    box (fun i ↦ (by decide : 2 ≤ 5).trans (hN i)) t f ∈ Icc (0 : ℝ) (E t N (major t)) := by
  let h₂ := fun i ↦ (by decide : 2 ≤ 5).trans (hN i)
  have hc := continuous_charPlaq G su2FundRep
  rw [box_as_sum h₂ hE t hf]
  constructor
  · refine ymExpect4D_nonneg G hc t N fun U ↦ Finset.sum_nonneg fun a _ ↦ ?_
    exact (hb _ (radius_range h₂ (fun k ↦ U k.val) a)).1
  · refine ymExpect4D_mono G hc t N
      (continuous_finsetSum _ fun i _ ↦ hf.comp (lengthAt_cont h₂ hE i)) (major_cont t) ?_
    intro U
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have he := hb _ (radius_range h₂ (fun k ↦ U k.val) a)
    rcases le_or_gt (lengthAt h₂ a U) (1 / 16) with h|h
    · exact he.2.1.trans (one_below hN hE ht a U h)
    · exact le_trans (le_of_eq (he.2.2 h)) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

def price : ℝ := 2157 / 100

def budget (N : Fin 4 → ℕ) (C t : ℝ) := (↑(∏ d, N d) : ℝ) * Real.exp (C - price * t)

theorem uniform_cost :
    ∃ C : ℝ, ∀ (J : Fin 4 → ℕ) [∀ i, NeZero (J i)] (q : Fin 4 → ℕ),
      (∀ i, J i = 16 * q i) → ∀ (t : ℝ), 0 ≤ t → E t J (major t) ≤ budget J C t := by
  obtain ⟨C,hC⟩ := full_box_moment (show (0 : ℝ) < 3 / 100 by norm_num)
  refine ⟨C,?_⟩
  intro J _ q hq t ht
  have hN (i) : 2 ≤ J i := by have := NeZero.pos (J i); have := hq i; omega
  have hE (i) : Even (J i) := by rw [hq i]; exact ⟨8 * q i,by omega⟩
  let F (a : CoverLink J) (U : Link4D J → G) :=
    Real.exp (-(108 / 5) * t) * weight Finset.univ a.val.1 t U
  have hf (a : CoverLink J) : Continuous (F a) :=
    continuous_const.mul (weight_cont _ _ _)
  have he (a : CoverLink J) : E t J (F a) ≤ Real.exp (C - price * t) := by
    unfold F
    rw [ymExpect4D_const_mul]
    refine (mul_le_mul_of_nonneg_left (hC J q hq a.val.1 t ht) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,price]
    exact le_of_eq (congrArg Real.exp (by ring))
  change E t J (fun U ↦ ∑ a, F a U) ≤ _
  rw [Peristrophe.ymExpect4D_sum (continuous_charPlaq G su2FundRep) t Finset.univ F
    (fun a _ ↦ hf a)]
  refine (Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ he a).trans ?_
  rw [Finset.sum_const, Finset.card_univ, cover_count hN hE,nsmul_eq_mul]
  exact le_rfl

def dip (a r : ℝ) := max (a - r) 0

theorem dip_cont (a : ℝ) : Continuous (dip a) :=
  (continuous_const.sub continuous_id).max continuous_const

theorem profile_delta (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (t a : ℝ) :
    profile hN t a - profile hN t 0 =
    box hN t (dip a) - (↑(∏ d, N d) : ℝ) * a := by
  change box hN t (excess a) - box hN t (excess 0) = _
  have hc (b : ℝ) : Continuous (excess b) :=
    (continuous_id.sub continuous_const).max continuous_const
  rw [← box_const hN hE t a,← box_sub hN hE t (hc a) (hc 0),
    ← box_sub hN hE t (dip_cont a) continuous_const]
  apply box_congr
  intro r hr
  obtain ⟨hr,_⟩ := hr
  unfold dip excess
  rw [sub_zero,max_eq_left hr]
  rcases le_total a r with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring

theorem dip_le (hN : ∀ i, 5 ≤ N i) (hE : ∀ i, Even (N i)) {t : ℝ} (ht : 0 ≤ t)
    {a : ℝ} (ha : a ≤ 1 / 16) :
    box (fun i ↦ (by decide : 2 ≤ 5).trans (hN i)) t (dip a) ∈ Icc (0 : ℝ) (E t N (major t)) := by
  apply localized hN hE ht (dip_cont a)
  rintro r ⟨hr,_⟩
  exact ⟨le_max_right _ _,max_le (by linarith) zero_le_one,
    fun h ↦ max_eq_right (sub_nonpos.mpr (ha.trans h.le))⟩

theorem signed_delta (L : ℕ) [NeZero L] (t a : ℝ) :
    shift L t a - shift L t 0 =
      2 * box (half_side L) t (dip a) - box (full_side L) t (dip a) := by
  have hh := profile_delta (half_side L) (half_even L) t a
  have hf := profile_delta (full_side L) (full_even L) t a
  rw [bulk_identity] at hf
  push_cast at hh hf
  unfold shift
  linarith only [hh,hf]

theorem speed_positive : 0 < speed := by
  rw [speed,MatchedDrift.faithfulOneLoopSlope_su2F]
  exact mul_pos (by positivity) (Real.log_pos (by norm_num))

def margin := price * speed - 4 * Real.log 2

theorem margin_pos : 0 < margin := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hu : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ Real.pi_lt_d4 hp.le (by decide)
  have h : (4 : ℝ) < price * (11 / (6 * Real.pi ^ 2)) := by
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity),price]
    linarith only [hu]
  unfold margin speed
  rw [MatchedDrift.faithfulOneLoopSlope_su2F,← mul_assoc,← sub_mul]
  exact mul_pos (sub_pos.mpr h) (Real.log_pos (by norm_num))

def allowance (C : ℝ) (B j : ℕ) := Real.exp C * tailCost B margin j

theorem sum_allowance (C : ℝ) (B : ℕ) : Summable (allowance C B) :=
  (tailCost_summable B margin_pos).mul_left _

theorem volume_cost (C : ℝ) (B L j : ℕ) (hL : 2 * L ≤ 2 ^ j * B)
    {t : ℝ} (ht : speed * j ≤ t) :
    budget (boxFull4D (2 * L)) C t ≤ allowance C B j := by
  have hvol : (∏ i, boxFull4D (2 * L) i) ≤ (2 * (2 ^ j * B)) ^ 4 := by
    refine le_trans ?_ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hL) 4)
    rw [Fin.prod_univ_four]
    change 2 * (2 * L) * (2 * (2 * L)) * (2 * (2 * L)) * (2 * (2 * L)) ≤ _
    exact le_of_eq (by ring)
  have hp : 0 ≤ price := by unfold price; norm_num
  have hv : (↑(∏ i, boxFull4D (2 * L) i) : ℝ) ≤ (2 * (2 ^ j * (B : ℝ))) ^ 4 :=
    by exact_mod_cast hvol
  unfold budget allowance tailCost
  refine (mul_le_mul hv (Real.exp_le_exp.mpr (sub_le_sub_left
    (mul_le_mul_of_nonneg_left ht hp) C)) (Real.exp_pos _).le (by positivity)).trans ?_
  have he : (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [he,show (2 * (Real.exp (j * Real.log 2) * (B : ℝ))) ^ 4 =
    (2 * (B : ℝ)) ^ 4 * Real.exp (4 * (j * Real.log 2)) by
      have hex : Real.exp (4 * (j * Real.log 2)) = Real.exp (j * Real.log 2) ^ 4 := by
        simpa only [Nat.cast_ofNat] using Real.exp_nat_mul (j * Real.log 2) 4
      rw [hex]; ring]
  rw [mul_assoc,← Real.exp_add,mul_left_comm (Real.exp C),← Real.exp_add]
  unfold margin
  exact le_of_eq (congrArg ((2 * (B : ℝ)) ^ 4 * ·) (congrArg Real.exp (by ring)))

theorem budget_ratio (L : ℕ) (C t : ℝ) :
    2 * budget (boxHalf4D (2 * L)) C t = budget (boxFull4D (2 * L)) C t := by
  rw [budget,budget,bulk_identity]
  push_cast
  ring

theorem sizes (L : ℕ) [NeZero L] (hL : 8 ∣ L) :
    (∀ i, 5 ≤ boxHalf4D (2 * L) i) ∧ (∀ i, 5 ≤ boxFull4D (2 * L) i) ∧
    (∃ q : Fin 4 → ℕ, ∀ i, boxHalf4D (2 * L) i = 16 * q i) ∧
    (∃ q : Fin 4 → ℕ, ∀ i, boxFull4D (2 * L) i = 16 * q i) := by
  have hn := NeZero.pos L
  obtain ⟨m,hm⟩ := hL
  refine ⟨?_,?_,⟨boxHalf4D m,?_⟩,⟨boxFull4D m,?_⟩⟩ <;> intro d <;>
    fin_cases d <;> simp [boxHalf4D,boxFull4D] <;> omega

def priceBound (C : ℝ) := ∀ (J : Fin 4 → ℕ) [∀ i, NeZero (J i)] (q : Fin 4 → ℕ),
  (∀ i, J i = 16 * q i) → ∀ (t : ℝ), 0 ≤ t → E t J (major t) ≤ budget J C t

theorem two_costs {C : ℝ} (hC : priceBound C) (B L j : ℕ) [NeZero L] (hd : 8 ∣ L)
    (hL : 2 * L ≤ 2 ^ j * B) {t : ℝ} (ht : speed * j ≤ t) :
    2 * E t (boxHalf4D (2 * L)) (major t) ≤ allowance C B j ∧
    E t (boxFull4D (2 * L)) (major t) ≤ allowance C B j := by
  have ht0 := (mul_nonneg speed_positive.le (Nat.cast_nonneg j)).trans ht
  obtain ⟨_,_,⟨q,hq⟩,⟨r,hr⟩⟩ := sizes L hd
  have hv := volume_cost C B L j hL ht
  refine ⟨?_, (hC _ r hr t ht0).trans hv⟩
  rw [← budget_ratio] at hv
  exact (mul_le_mul_of_nonneg_left (hC _ q hq t ht0) (by norm_num : (0 : ℝ) ≤ 2)).trans hv

theorem probabilities {C : ℝ} (hC : priceBound C) (B L j : ℕ) [NeZero L]
    (hd : 8 ∣ L) (hL : 2 * L ≤ 2 ^ j * B) {t : ℝ} (ht : speed * j ≤ t) :
    2 * wilsonProb4D G χ t (boxHalf4D (2 * L)) (small (half_side L)) ≤ allowance C B j ∧
    wilsonProb4D G χ t (boxFull4D (2 * L)) (small (full_side L)) ≤ allowance C B j := by
  have ht0 := (mul_nonneg speed_positive.le (Nat.cast_nonneg j)).trans ht
  obtain ⟨hh,hf,-⟩ := sizes L hd
  obtain ⟨h₁,h₂⟩ := two_costs hC B L j hd hL ht
  exact ⟨(mul_le_mul_of_nonneg_left (prob_le hh (half_even L) ht0)
    (by norm_num : (0 : ℝ) ≤ 2)).trans h₁,(prob_le hf (full_even L) ht0).trans h₂⟩

theorem shift_error {C : ℝ} (hC : priceBound C) (B L j : ℕ) [NeZero L] (hd : 8 ∣ L)
    (hL : 2 * L ≤ 2 ^ j * B) {t : ℝ} (ht : speed * j ≤ t) {a : ℝ} (ha : a ≤ 1 / 16) :
    |shift L t a - shift L t 0| ≤ allowance C B j := by
  have ht0 := (mul_nonneg speed_positive.le (Nat.cast_nonneg j)).trans ht
  obtain ⟨hh,hf,-⟩ := sizes L hd
  obtain ⟨h₁,h₂⟩ := two_costs hC B L j hd hL ht
  obtain ⟨h₃,h₄⟩ := dip_le hh (half_even L) ht0 ha
  obtain ⟨h₅,h₆⟩ := dip_le hf (full_even L) ht0 ha
  rw [signed_delta, abs_le]
  exact ⟨by linarith only [h₂,h₃,h₆], by linarith only [h₁,h₄,h₅]⟩

theorem slope_error {C : ℝ} (hC : priceBound C) (B L j : ℕ) [NeZero L] (hd : 8 ∣ L)
    (hL : 2 * L ≤ 2 ^ j * B) {t : ℝ} (ht : speed * j ≤ t) :
    ∃ s ∈ Ioc (1 / 16 : ℝ) 6,
      |Klitys.defectSlope χ t (2 * L) -
        (shift L t 0 * (2 - loss (t * (1 / 16))) +
          shift L t s * (loss (t * (1 / 16)) - loss (t * 6)))| ≤ 2 * allowance C B j := by
  have ht0 := (mul_nonneg speed_positive.le (Nat.cast_nonneg j)).trans ht
  obtain ⟨r,hr,s,hs,he⟩ := two_thresholds L ht0
    (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num)
  refine ⟨s,hs,?_⟩
  rw [he,add_sub_add_right_eq_sub,← sub_mul,abs_mul,mul_comm (2 : ℝ)]
  have hp : 0 ≤ t * (1 / 16) := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr (loss_le_two hp))]
  exact mul_le_mul (shift_error hC B L j hd hL ht hr.2)
    (sub_le_self _ (loss_nonneg hp)) (sub_nonneg.mpr (loss_le_two hp))
    ((abs_nonneg _).trans (shift_error hC B L j hd hL ht hr.2))

/-- A single summable envelope for all threshold changes up to 1/16
    and both exceptional-set probabilities on the two-loop intervals. -/
theorem uniform_two_loop (B : ℕ) :
    ∃ e : ℕ → ℝ, Summable e ∧ ∀ j, ∀ t ∈ band j, ∀ L : ℕ, ∀ [NeZero L],
      8 ∣ L → 2 * L ≤ 2 ^ j * B →
      2 * wilsonProb4D G χ t (boxHalf4D (2 * L)) (small (half_side L)) ≤ e j ∧
      wilsonProb4D G χ t (boxFull4D (2 * L)) (small (full_side L)) ≤ e j ∧
      ∀ a ≤ 1 / 16, |shift L t a - shift L t 0| ≤ e j := by
  obtain ⟨C,hC⟩ := uniform_cost
  refine ⟨allowance C B,sum_allowance C B,?_⟩
  intro j t ht L _ hd hL
  obtain ⟨hh,hf⟩ := probabilities hC B L j hd hL (band_floor ht)
  exact ⟨hh,hf,fun _ ha ↦ shift_error hC B L j hd hL (band_floor ht) ha⟩

end
end Aperanton.TheProbabilityOfSmallStaplesAndTheirSignedWilsonCost4D
