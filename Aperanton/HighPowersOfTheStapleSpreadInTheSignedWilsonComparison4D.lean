/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheExponentialCostOfTheOppositeWilsonPoleAtEveryRadius4D
import Aperanton.PositivePowersOfTheSquaredSpreadInTheEffectiveWilsonInteraction4D
import Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D

/-!
# The signed Wilson response through powers of the squared staple spread

The six-staple spread X = 1 - r²/36 lies in the unit interval.
A local action estimate gives D + 8 r² ≥ 108/5 for every field.
Consequently X^n pays the full local cost of 108/5 once n ≥ 288 t.

The terms in the positive expansion of the effective interaction
past order n can therefore be estimated even after summing over
the whole volume. Use the exact multiplicities of the two boxes
to subtract their means. At every coupling on the two-loop intervals
of index j ≥ 120 one may stop at 44 j terms.
-/

namespace Aperanton.HighPowersOfTheStapleSpreadInTheSignedWilsonComparison4D

open Finset hiding box
open MeasureTheory Set
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D
  (spin)
open Aperanton.TheLocalPlaquetteCostOfACollapsingWilsonStar4D
open Aperanton.TheDistinctPlaquettesAroundTheSixWilsonStaples4D (eval_patch)
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D
  (pull pull_time pull_space patch_to_box)
open Aperanton.TheFullWilsonDeficitInABoxByFourChessboardEstimates4D
  (weight)
open Aperanton.TheExponentialCostOfTheOppositeWilsonPoleAtEveryRadius4D
  (vector link_radius link_pair strong_total alignment_le)
open Aperanton.PositivePowersOfTheSquaredSpreadInTheEffectiveWilsonInteraction4D
open Aperanton.ComplexWilsonBoxesDominatedAfterOneCommonBulkDivision4D (bulk_identity)
open Aperanton.PerfectCoverDecimation4D
open Aperanton.TheRelativePhaseBetweenTwoRetainedWilsonFieldsAtComplexCoupling4D
  (radius_range)
open Aperanton.ShiftingAllSixStapleLengthsOffZeroInTheSignedWilsonSlope4D
  (box stars box_const box_mono box_sub box_mul stars_integrable signed_value)
open Aperanton.TheProbabilityOfSmallStaplesAndTheirSignedWilsonCost4D
  (core_inside lengthAt lengthAt_cont major major_cont box_as_sum
   two_costs allowance priceBound sum_allowance uniform_cost sizes speed_positive)
open Aperanton.TheSignedWilsonResponseAndTheDerivativeOfItsRadialCorrection4D
  (half_side half_even full_side full_even value value_cont)
open Aperanton.AdaptiveColdTrajectoryAndTheWilsonResponseTelescope4D (speed)

open Aperanton.VanishingPlaquetteThresholdOnTheFixedWilsonIntervals4D (band band_floor)
open Aperanton.LinearDegreeControlOfTheSignedWilsonComparisonOnTheTwoLoopIntervals4D
  (band_bound)

set_option autoImplicit false
noncomputable section

local notation "D" => inner ℝ
local notation "G" => SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "massAt" => Aperanton.TheFullWilsonDeficitInABoxByFourChessboardEstimates4D.mass
local notation "E" => ymExpect4D G χ

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

local notation "Ω" => Link4D N → G

theorem pointwise (hN : ∀ i, 5 ≤ N i) (hE : ∀ i, Even (N i)) (a : CoverLink N) (U : Ω) :
    108 / 5 ≤ massAt univ a.val.1 U +
      8 * lengthAt (fun i ↦ (by decide : 2 ≤ 5).trans (hN i)) a U ^ 2 := by
  let σ := Equiv.swap (0 : Fin 4) a.val.2
  have ha : a.val = (a.val.1, σ 0) := by simp [σ]
  let P := pull a.val.1 σ U
  have hh : 12 - 2 * D (vector P) (spin (P.t 0 0)) + (39 / 4 - 4 / 5 * ‖vector P‖ ^ 2) ≤
      massAt univ a.val.1 U := by
    refine (strong_total (P.t 0 0) (via P 0) (fun i ↦ twice P 0 i i)
      (twice P 0) (swivel P)).trans ((face_comparison P).trans ?_)
    unfold P
    rw [pull_time,pull_space,← eval_patch]
    exact patch_to_box _ σ hN U _ (core_inside a.val.1)
  have hm := alignment_le hN hE a U
  rw [link_pair hN a U σ ha,← link_radius hN hE a U σ ha] at hm
  rw [← link_radius hN hE a U σ ha]
  change 2 * D (vector P) (spin (P.t 0 0)) ≤ 2 * ‖vector P‖ at hm
  change 108 / 5 ≤ _ + 8 * ‖vector P‖ ^ 2
  linarith only [hh,hm,sq_nonneg (36 * ‖vector P‖ - 5)]

def power (n : ℕ) (r : ℝ) := spread r ^ n

theorem power_cont (n : ℕ) : Continuous (power n) := by
  unfold power spread
  fun_prop

theorem power_le {r m t : ℝ} (hr : r ∈ Icc (0 : ℝ) 6) (hm : 108 / 5 ≤ m + 8 * r ^ 2)
    {n : ℕ} (hn : 288 * t ≤ n) (ht : 0 ≤ t) :
    power n r ≤ Real.exp (-(108 / 5) * t) * Real.exp (t * m) := by
  have hx : spread r ≤ Real.exp (-(r ^ 2 / 36)) := by
    rw [spread,sub_eq_neg_add]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (spread_mem hr).1 hx n).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hm ht, mul_le_mul_of_nonneg_right hn (sq_nonneg r)]

theorem box_power (hN : ∀ i, 5 ≤ N i) (hE : ∀ i, Even (N i)) {t : ℝ} (ht : 0 ≤ t)
    {n : ℕ} (hn : 288 * t ≤ n) :
    box (fun i ↦ (by decide : 2 ≤ 5).trans (hN i)) t (power n) ≤ E t N (major t) := by
  let h₂ := fun i ↦ (by decide : 2 ≤ 5).trans (hN i)
  rw [box_as_sum h₂ hE t (power_cont n)]
  refine ymExpect4D_mono G (continuous_charPlaq G su2FundRep) t N
    (continuous_finsetSum _ fun i _ ↦ (power_cont n).comp (lengthAt_cont h₂ hE i))
    (major_cont t) ?_
  exact fun U ↦ sum_le_sum fun a _ ↦ power_le (radius_range h₂ (fun k ↦ U k.val) a)
    (pointwise hN hE a U) hn ht

theorem box_sum (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (t : ℝ)
    (n : ℕ) (c : ℕ → ℝ) :
    box hN t (fun r ↦ ∑ i ∈ range n, c i * power (i+1) r) =
    ∑ i ∈ range n, c i * box hN t (power (i+1)) := by
  let f (i : ℕ) (r : ℝ) := c i * power (i+1) r
  have hf (i : ℕ) : Continuous (f i) := continuous_const.mul (power_cont _)
  have he : stars hN t (fun r ↦ ∑ i ∈ range n, f i r) =
      fun U ↦ ∑ i ∈ range n, stars hN t (f i) U := by
    ext U
    simp only [stars]
    rw [sum_comm,mul_sum]
  change box hN t (fun r ↦ ∑ i ∈ range n, f i r) = _
  simp_rw [← box_mul]
  unfold box
  rw [he,integral_finsetSum _ (fun i _ ↦ stars_integrable hN hE t (hf i))]
  exact sum_div _ _ _

theorem box_low (hN : ∀ i, 2 ≤ N i) (hE : ∀ i, Even (N i)) (t : ℝ) (n : ℕ) :
    box hN t (low n t) = ∑ i ∈ range n, row i 6 t * box hN t (power (i+1)) :=
  box_sum hN hE t n (fun i ↦ row i 6 t)

theorem box_slope (hN : ∀ i, 5 ≤ N i) (hE : ∀ i, Even (N i)) {t : ℝ} (ht : 0 ≤ t)
    {n : ℕ} (hn : 288 * t ≤ (n : ℝ)) :
    let h₂ := fun i ↦ (by decide : 2 ≤ 5).trans (hN i)
    (↑(∏ i, N i) : ℝ) * value t 6 - box h₂ t (value t) - box h₂ t (low n t)
      ∈ Icc (0 : ℝ) (12 * E t N (major t)) := by
  intro h₂
  have hd : Continuous (fun r ↦ value t 6 - value t r) := continuous_const.sub (value_cont t)
  have h₁ := box_mono h₂ hE t (low_r n t) hd
    (fun _ hr ↦ (sandwich n hr ht).1)
  have hc : Continuous (fun r ↦ 12 * power (n+1) r) := continuous_const.mul (power_cont _)
  have hc' : Continuous (fun r ↦ value t 6 - value t r - low n t r) := hd.sub (low_r n t)
  have ha := box_mono h₂ hE t hc' hc fun r hr ↦
    (sub_le_sub (sandwich n hr ht).2.1 le_rfl).trans (sandwich n hr ht).2.2
  rw [box_sub h₂ hE t hd (low_r n t),box_mul] at ha
  rw [box_sub h₂ hE t continuous_const (value_cont t),box_const h₂ hE] at h₁ ha
  have hn' : 288 * t ≤ (↑(n+1 : ℕ) : ℝ) := by push_cast; linarith
  exact ⟨sub_nonneg.mpr h₁,ha.trans
    (mul_le_mul_of_nonneg_left (box_power hN hE ht hn') (by norm_num))⟩

variable (L : ℕ) [NeZero L]

def signed (t : ℝ) (m : ℕ) :=
  box (full_side L) t (power m) - 2 * box (half_side L) t (power m)

def responseSum (t : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, row i 6 t * signed L t (i+1)

theorem response_sum_eq (t : ℝ) (n : ℕ) :
    responseSum L t n =
    box (full_side L) t (low n t) - 2 * box (half_side L) t (low n t) := by
  rw [box_low (full_side L) (full_even L),box_low (half_side L) (half_even L),
    mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by unfold signed; ring

theorem signed_bound {C : ℝ} (hC : priceBound C) (B j : ℕ) (hd : 8 ∣ L)
    (hL : 2 * L ≤ 2 ^ j * B) {t : ℝ} (ht : speed * j ≤ t)
    {n : ℕ} (hn : 288 * t ≤ n) :
    |Klitys.defectSlope χ t (2 * L) - responseSum L t n| ≤ 12 * allowance C B j := by
  have ht0 := (mul_nonneg speed_positive.le (Nat.cast_nonneg j)).trans ht
  obtain ⟨hh,hf,-⟩ := sizes L hd
  obtain ⟨h₁,h₂⟩ := two_costs hC B L j hd hL ht
  obtain ⟨h₃,h₄⟩ := box_slope hh (half_even L) ht0 hn
  obtain ⟨h₅,h₆⟩ := box_slope hf (full_even L) ht0 hn
  rw [bulk_identity] at h₅ h₆
  push_cast at h₃ h₄ h₅ h₆
  rw [signed_value,response_sum_eq,abs_le]
  exact ⟨by linarith only [h₁,h₄,h₅],by linarith only [h₂,h₃,h₆]⟩

theorem degree {j : ℕ} (hj : 120 ≤ j) {t : ℝ} (ht : t ∈ band j) :
    288 * t ≤ (↑(44 * j : ℕ) : ℝ) := by
  push_cast
  linarith only [(band_bound hj ht).2,Nat.cast_nonneg (α := ℝ) j]

theorem two_loop (B : ℕ) :
    ∃ e : ℕ → ℝ, Summable e ∧ ∀ j ≥ 120, ∀ t ∈ band j, ∀ L : ℕ, ∀ [NeZero L],
      8 ∣ L → 2 * L ≤ 2 ^ j * B →
      |Klitys.defectSlope χ t (2 * L) - responseSum L t (44 * j)| ≤ e j := by
  obtain ⟨C,hC⟩ := uniform_cost
  exact ⟨fun j ↦ 12 * allowance C B j,(sum_allowance C B).mul_left 12,
    fun j hj t ht L _ hd hL ↦ signed_bound L hC B j hd hL (band_floor ht) (degree hj ht)⟩

end
end Aperanton.HighPowersOfTheStapleSpreadInTheSignedWilsonComparison4D
