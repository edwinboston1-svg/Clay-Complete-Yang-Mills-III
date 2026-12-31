/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneSidedAnalyticEstimateForTheSignedWilsonCurvature4D
import Aperanton.UniformCubicQuarticAndGreenVariationInTheSignedWilsonHeatResponse4D
import Aperanton.TheSignedContactAndOffDiagonalPairsOfTheWilsonTransfer4D

/-!
# Signed Wilson row variation and the interacting curvature at each heat scale

Compare the real means at the two ends of an interval with the full
mean at its center. The extensive constant and the leading equipartition
coefficient cancel at equal coupling. The remaining displacement cost
fits in the same allowance as the errors of the two means.

Cauchy's estimate on the centered difference gives a bound on the signed
curvature at each admissible heat time. Above the cubic side scale the
radius is bounded below independently of both the side and the coupling.
The same bound holds for the weighted curvature below that scale when
N²⁴ (A log² A)³ ≤ β⁸ and β ≥ 2.

The second part bounds the variation of the spectral rows by summing
the signed energies of transitions above a single threshold. The
final theorem applies both calculations to the same interacting SU(2) rows.
-/

namespace Aperanton.WilsonRowVariation

open Metric
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.Klitys (meanActionFull meanActionFull_of_pos plaqSum)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D (weightedShift)
open Aperanton.WilsonSmallSlope (factor)
open Aperanton.WilsonEndDisc (centred second_dominates spread)
open private centred_disk entire_centred from
  Aperanton.OneSidedAnalyticEstimateForTheSignedWilsonCurvature4D
open Aperanton.TheLeadingContactOfTheWilsonCurrentWithAUniformPowerSaving4D (EvenPeriods)
open Aperanton.UniformCubicQuarticAndGreenVariationInTheSignedWilsonHeatResponse4D
  (constant_action_error)
open Aperanton.DefectSlopeLocalShift4D (card_site4D_half card_site4D_full)

noncomputable section
set_option autoImplicit false

private theorem compare_means {β x c v u w : ℝ} (hb : 0 < β) (hx : β ≤ 2 * x)
    (hc : 0 < c) (hv : c ^ 2 ≤ v) (ht : |x - β| * v ≤ β * c)
    (hu : c * |2 * x * (12 * (128 * v) - u) - 9 * (128 * v)| ≤ 272793 * (128 * v))
    (hw : c * |2 * β * (12 * (256 * v) - w) - 9 * (256 * v)| ≤ 272793 * (256 * v)) :
    β * c * |2 * u - w| ≤ 110000000 * v := by
  have hxp : 0 < x := by linarith only [hb, hx]
  have hvp := (sq_nonneg c).trans hv
  have hd : |c * (x - β) * v| ≤ 2 * x * v := by
    rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hvp, mul_assoc]
    calc
      _ ≤ c * (β * c) := mul_le_mul_of_nonneg_left ht hc.le
      _ = β * c ^ 2 := by ring
      _ ≤ β * v := mul_le_mul_of_nonneg_left hv hb.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hx hvp
  rw [abs_le] at hd
  rw [← abs_of_pos hc, ← abs_mul, abs_le] at hu hw
  have h₁ := mul_le_mul_of_nonneg_left hu.1 hb.le
  have h₂ := mul_le_mul_of_nonneg_left hu.2 hb.le
  have h₃ := mul_le_mul_of_nonneg_left hw.1 hxp.le
  have h₄ := mul_le_mul_of_nonneg_left hw.2 hxp.le
  have h₅ := mul_le_mul_of_nonneg_right hx hvp
  have h₆ := mul_nonneg hxp.le hvp
  apply le_of_mul_le_mul_left _ hxp
  rw [← mul_assoc, ← abs_of_pos (show 0 < x * (β * c) by positivity), ← abs_mul, abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄, h₅, h₆, hd.1, hd.2]

local notation "G" => SU2Group
local notation "χ" => su2GaugeCarrier.wilsonPlaq
local notation "Z" => wilsonPartition4D G χ
attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
variable (N : ℕ) [NeZero N]
local notation "H" => boxHalf4D (2 * N)
local notation "F" => boxFull4D (2 * N)
local notation "m" => fun t : ℝ ↦ meanActionFull χ t (2 * N)
local notation "μ" => fun t : ℝ ↦ ymExpect4D G χ t H (plaqSum χ)

private theorem means (hN : 2 ≤ N) {j : ℕ} (hj : 2 ^ j ≤ N)
    {β x : ℝ} (hb : 2 * 64 ^ j ≤ β) (hx : β ≤ 2 * x)
    (ht : |x - β| * (N : ℝ) ^ 4 ≤ β * 4 ^ j) :
    β * 4 ^ j * |2 * μ x - m β| ≤ 110000000 * (N : ℝ) ^ 4 := by
  have hh : EvenPeriods H := by
    intro i
    fin_cases i
    · exact ⟨N, rfl, hN⟩
    all_goals exact ⟨2 * N, rfl, by omega⟩
  have hf : EvenPeriods F :=
    fun i ↦ ⟨2 * N, by fin_cases i <;> rfl, by omega⟩
  have ha := constant_action_error hh (show (64 : ℝ) ^ j ≤ x by linarith only [hb, hx]) (by
    intro i; fin_cases i <;> simp [boxHalf4D] <;> omega)
  have hβ : (64 : ℝ) ^ j ≤ β := by
    linarith only [hb, show 0 ≤ (64 : ℝ) ^ j by positivity]
  have h₁ := constant_action_error hf hβ (by
    intro i; fin_cases i <;> simp [boxFull4D] <;> omega)
  rw [card_site4D_half] at ha
  rw [card_site4D_full] at h₁
  push_cast at ha h₁
  rw [show 8 * (2 * (N : ℝ)) ^ 4 = 128 * (N : ℝ) ^ 4 by ring] at ha
  rw [show 16 * (2 * (N : ℝ)) ^ 4 = 256 * (N : ℝ) ^ 4 by ring] at h₁
  have hv : ((4 : ℝ) ^ j) ^ 2 ≤ (N : ℝ) ^ 4 := by
    have hn : (2 : ℝ) ^ j ≤ N := by exact_mod_cast hj
    have h := pow_le_pow_left₀ (by positivity) hn 4
    rw [← pow_mul, mul_comm j 4, pow_mul] at h
    rw [← pow_mul, mul_comm j 2, pow_mul]
    norm_num at h ⊢
    exact h
  change β * 4 ^ j * |2 * μ x - meanActionFull χ β (2 * N)| ≤ _
  rw [meanActionFull_of_pos χ β (by omega)]
  exact compare_means (lt_of_lt_of_le (by positivity) hb) hx (by positivity) hv ht ha h₁

/-- Signed curvature at every heat time that fits in both boxes. -/
theorem at_scale (hN : 2 ≤ N) {j : ℕ} (hj : 2 ^ j ≤ N)
    {β : ℝ} (hb : 2 * 64 ^ j ≤ β) :
    weightedShift N β * (β * 4 ^ j) ^ 2 ≤ 12 * (110000000 * (N : ℝ) ^ 4) ^ 2 := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hc : (4 : ℝ) ^ j ≤ (N : ℝ) ^ 4 := by
    have h : (2 : ℝ) ^ j ≤ N := by exact_mod_cast hj
    rw [show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by
      rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num]
    exact (pow_le_pow_left₀ (by positivity) h 2).trans
      (pow_le_pow_right₀ hn (by decide))
  let r := β * 4 ^ j / (110000000 * (N : ℝ) ^ 4)
  have hr : 0 < r := by unfold r; positivity
  have he : r * (110000000 * (N : ℝ) ^ 4) = β * 4 ^ j := div_mul_cancel₀ _ (by positivity)
  have hsmall : 2 * r ≤ β := by
    apply le_of_mul_le_mul_right _ (show 0 < (N : ℝ) ^ 4 by positivity)
    linarith only [he, mul_le_mul_of_nonneg_left hc hp.le,
      show 0 ≤ r * (N : ℝ) ^ 4 by positivity]
  have hu (x : ℝ) (hx : |x - β| ≤ r) :
      |2 * μ x - m β| * r ≤ 1 := by
    have hd := mul_le_mul_of_nonneg_right hx (show 0 ≤ (N : ℝ) ^ 4 by positivity)
    have hh := means N hN hj hb (x := x)
      (by linarith only [(abs_le.mp hx).1, hsmall])
      (by linarith only [he, hd, show 0 ≤ r * (N : ℝ) ^ 4 by positivity])
    apply le_of_mul_le_mul_right _ (show 0 < 110000000 * (N : ℝ) ^ 4 by positivity)
    rw [mul_assoc, he, one_mul, mul_comm]
    exact hh
  have hs : spread N β r * r ≤ 1 := by
    rw [spread, max_mul_of_nonneg _ _ hr.le]
    exact max_le (hu _ (by rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hr]))
      (hu _ (by rw [add_sub_cancel_left, abs_of_pos hr]))
  have hf : Differentiable ℂ (centred N β (m β)) := entire_centred N β _
  have hbound (z : ℂ) (hz : z ∈ sphere (β : ℂ) r) :
      ‖centred N β (m β) z‖ ≤ 2 * Z β H ^ 2 * Real.exp 1 :=
    centred_disk N (by linarith only [hsmall, hr]) hs z (sphere_subset_closedBall hz)
  have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr
    hf.diffContOnCl hbound
  have hd := @second_dominates N _ β (m β) hp (by simp)
  have hq : Z β H ^ 2 * weightedShift N β ≤
      2 * (2 * Z β H ^ 2 * Real.exp 1) / r ^ 2 :=
    hd.trans ((Complex.re_le_norm _).trans (by simpa using hder))
  have hZ := pow_pos (wilsonPartition4D_pos G su2GaugeCarrier.continuous_wilsonPlaq β H) 2
  have hl : weightedShift N β * r ^ 2 ≤ 12 := by
    apply le_of_mul_le_mul_left _ hZ
    linarith only [(le_div_iff₀ (pow_pos hr 2)).mp hq,
      mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hZ.le]
  rw [← he, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)

open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.UniformCubicQuarticAndGreenVariationInTheSignedWilsonHeatResponse4D
  (signed_thermal_bound)
open private weight_le from Aperanton.TheSignedCenteredEnergyLimitOfTheWilsonCovariance4D

/-- The same heat radius bounds the quantity represented by the complete
signed spectral response, before removal of either slope term. -/
theorem joint_at_scale (hN : 2 ≤ N) {j : ℕ} (hj : 2 ^ j ≤ N)
    {β : ℝ} (hb : 2 * 64 ^ j ≤ β) :
    (weightedShift N β + slope N β / β + slope N β ^ 2) * (β * 4 ^ j) ^ 2 ≤
      14 * (110000000 * (N : ℝ) ^ 4) ^ 2 := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hc : (4 : ℝ) ^ j ≤ (N : ℝ) ^ 4 := by
    have h : (2 : ℝ) ^ j ≤ N := by exact_mod_cast hj
    rw [show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by
      rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num]
    exact (pow_le_pow_left₀ (by positivity) h 2).trans
      (pow_le_pow_right₀ hn (by decide))
  have hs : |slope N β * (β * 4 ^ j)| ≤ 110000000 * (N : ℝ) ^ 4 := by
    rw [abs_mul,abs_of_pos (show 0 < β * 4 ^ j by positivity)]
    unfold Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D.slope
    have hh := signed_thermal_bound hN hj (show 64 ^ j ≤ β by
      linarith only [hb,show 0 ≤ (64 : ℝ) ^ j by positivity])
    change 4 ^ j * β * |Klitys.defectSlope χ β (2 * N)| ≤ 256 * 272793 * (N : ℝ) ^ 4 at hh
    linarith only [hh,show 0 ≤ (N : ℝ) ^ 4 by positivity]
  have hs2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hs2
  have hs1 := mul_le_mul (le_trans (le_abs_self _) hs) hc
    (by positivity) (by positivity)
  have e : slope N β / β * (β * 4 ^ j) ^ 2 = slope N β * (β * 4 ^ j) * 4 ^ j := by
    field_simp
  rw [add_mul,add_mul,e]
  linarith only [at_scale N hN hj hb,hs1,hs2,show 0 ≤ (N : ℝ) ^ 8 by positivity]

omit [NeZero N] in
private theorem choose_scale (hN : 2 ≤ N) {β f : ℝ} (hb : 2 ≤ β)
    (hf : 0 ≤ f) (hf' : f ≤ 1) (h : (N : ℝ) ^ 24 * f ^ 3 ≤ β ^ 8) :
    ∃ j : ℕ, 2 ^ j ≤ N ∧ 2 * (64 : ℝ) ^ j ≤ β ∧
      (N : ℝ) ^ 8 * f ≤ 64 * (β * 4 ^ j) ^ 2 := by
  have hp : 0 < β := by linarith
  rcases le_total ((N : ℝ) ^ 3) β with hc|hc
  · let j := Nat.log 4 (N / 2)
    have h₁ : 4 ^ j ≤ N / 2 := Nat.pow_log_le_self _ (by omega)
    have h₂ : N / 2 < 4 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at h₂
    have hj : 2 ^ j ≤ N := (Nat.pow_le_pow_left (by decide : 2 ≤ 4) j).trans (by omega)
    have hj₁ : 2 * (4 : ℝ) ^ j ≤ N := by exact_mod_cast (show 2 * 4 ^ j ≤ N by omega)
    have hj₂ : (N : ℝ) ≤ 8 * 4 ^ j := by exact_mod_cast (show N ≤ 8 * 4 ^ j by omega)
    have ht : 2 * (64 : ℝ) ^ j ≤ β := by
      have hh := pow_le_pow_left₀ (by positivity) hj₁ 3
      rw [show (64 : ℝ) ^ j = ((4 : ℝ) ^ j) ^ 3 by
        rw [← pow_mul, mul_comm j 3, pow_mul]; norm_num]
      linarith only [hh,hc,show 0 ≤ ((4 : ℝ) ^ j) ^ 3 by positivity]
    have hv : (N : ℝ) ^ 4 ≤ 8 * (β * 4 ^ j) := by
      rw [pow_succ]
      exact (mul_le_mul hc hj₂ (by positivity) hp.le).trans_eq (by ring)
    refine ⟨j,hj,ht,?_⟩
    linarith only [mul_le_mul_of_nonneg_left hf' (by positivity : 0 ≤ (N : ℝ) ^ 8),
      pow_le_pow_left₀ (by positivity) hv 2]
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    ((one_le_div (by norm_num : (0 : ℝ) < 2)).mpr hb) (show (1 : ℝ) < 64 by norm_num)
  rw [le_div_iff₀ (by norm_num),mul_comm] at hj
  rw [div_lt_iff₀ (by norm_num),pow_succ] at hj'
  have hn : (2 : ℝ) ^ j ≤ N := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [← pow_mul,mul_comm j 3,pow_mul]
    norm_num
    have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) (by norm_num : (8 : ℝ) ≤ 64) j
    linarith only [hj,hc,he,show 0 ≤ (64 : ℝ) ^ j by positivity]
  refine ⟨j,by exact_mod_cast hn,hj,?_⟩
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  have he : β ≤ 128 * ((4 : ℝ) ^ j) ^ 3 := by
    rw [← pow_mul,mul_comm j 3,pow_mul]
    norm_num
    linarith only [hj']
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le he 2)
    (show 0 ≤ β ^ 6 by positivity)
  linarith only [h,hh,show 0 ≤ β ^ 6 * ((4 : ℝ) ^ j) ^ 6 by positivity]

/-- The bound extends below the cubic scale when the defect is small.
The two estimates use the same time and include every sign of the slope. -/
theorem uniform_region (hN : 2 ≤ N) {β a : ℝ} (hb : 2 ≤ β) (ha : 0 < a) (hu : a ≤ 1)
    (h : (N : ℝ) ^ 24 * factor a ^ 3 ≤ β ^ 8) :
    factor a * weightedShift N β ≤ 10 ^ 19 ∧
      factor a * (weightedShift N β + slope N β / β + slope N β ^ 2) ≤ 11 * 10 ^ 18 := by
  have hf : 0 ≤ factor a := mul_nonneg ha.le (sq_nonneg _)
  obtain ⟨j,hj,hβ,he⟩ := choose_scale N hN hb hf (weight_le ha hu) h
  have hp : 0 < β := by linarith
  have hp' : 0 < (β * 4 ^ j) ^ 2 := by positivity
  constructor
  · apply le_of_mul_le_mul_right _ hp'
    linarith only [mul_le_mul_of_nonneg_left (at_scale N hN hj hβ) hf,he,hp']
  · apply le_of_mul_le_mul_right _ hp'
    linarith only [mul_le_mul_of_nonneg_left (joint_at_scale N hN hj hβ) hf,he,hp']

/-- The uniform region contains the whole range β ≥ N³ even without
a bound on the defect. -/
theorem cubic (hN : 2 ≤ N) {β : ℝ} (hb : (N : ℝ) ^ 3 ≤ β) :
    weightedShift N β ≤ 10 ^ 19 := by
  have hh : 2 ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : 2 ≤ β := by
    linarith only [hb, pow_le_pow_left₀ (by norm_num) hh 3]
  have he : (N : ℝ) ^ 24 * 1 ^ 3 ≤ β ^ 8 := by
    simpa only [one_pow,mul_one,← pow_mul] using pow_le_pow_left₀ (by positivity) hb 8
  obtain ⟨j,hj,hβ,h⟩ := choose_scale N hN hp (by norm_num) le_rfl he
  have hp' : 0 < β := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < (β * 4 ^ j) ^ 2 by positivity)
  linarith only [at_scale N hN hj hβ,h,show 0 < (β * 4 ^ j) ^ 2 by positivity]

end
end Aperanton.WilsonRowVariation

/-!
# Signed spectral tails of the Wilson row variation

The geometric sum assigns each transition a weight between 1 and n.
Each threshold tests the two endpoint occupations and their negative overlap
together. Summation by parts compares the full response to one signed tail
and the response at weight one. No eigenvalue gap occurs in a denominator.
-/

namespace Aperanton.WilsonRowVariation

set_option autoImplicit false
noncomputable section

open Finset Aperanton.WilsonJointContact

section Sweep

variable {I : Type*}

/-- The price attached to the signed sum on one interval of constant support. -/
def price (m u v : ℝ) := 1 / (u * v) + 1 / m

private def budget (m u : ℝ) := 1 / u - 1 / m + (m - u) / m

private lemma split_budget {m u v : ℝ} (hu : 0 < u) (huv : u < v) :
    budget m u = (v - u) * price m u v + budget m v := by
  have hv := hu.trans huv
  unfold budget price
  rw [mul_add, show (v - u) * (1 / (u*v)) = 1/u - 1/v by field_simp]
  ring

private lemma sweep (h d : I → ℝ) (s : Finset I) {m : ℝ} (hm : 0 < m)
    {a : ℝ} (ha : 0 < a) (ham : a < m) (hs : ∀ i ∈ s, a < h i ∧ h i ≤ m) :
    ∃ u v : ℝ, a ≤ u ∧ u < v ∧ v ≤ m ∧
      (∀ i ∈ s, u < h i → v ≤ h i) ∧
      ∑ i ∈ s, (h i - a) * d i ≤ budget m a *
        ((∑ i ∈ s, if u < h i then d i else 0) / price m u v) := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | he
    · subst s
      exact ⟨a,m,le_rfl,ham,le_rfl,by simp,by simp⟩
    obtain ⟨j,hj,hl⟩ := exists_min_image s h he
    let b := h j
    obtain ⟨hab,hbm⟩ := hs j hj
    have hab' : a < b := hab
    have hbm' : b ≤ m := hbm
    have hb : 0 < b := ha.trans hab'
    have hp : 0 < price m a b := by unfold price; positivity
    let t := s.filter fun i ↦ b < h i
    let f := (∑ i ∈ s, d i) / price m a b
    have e : ∑ i ∈ s, (h i - a) * d i =
        (b - a) * price m a b * f + ∑ i ∈ t, (h i - b) * d i := by
      rw [mul_assoc, show price m a b * f = ∑ i ∈ s, d i from mul_div_cancel₀ _ hp.ne',
        mul_sum, show t = s.filter (fun i ↦ b < h i) from rfl, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun i hi ↦ ?_
      split
      · ring
      · rename_i hn
        have heq : h i = b := le_antisymm (le_of_not_gt hn) (hl i hi)
        rw [heq]; ring
    have first (ht : ∑ i ∈ t, (h i - b) * d i ≤ budget m b * f) :
        ∑ i ∈ s, (h i - a) * d i ≤
          budget m a * ((∑ i ∈ s, if a < h i then d i else 0) / price m a b) := by
      rw [e, split_budget ha hab', add_mul]
      have eq : (∑ i ∈ s, if a < h i then d i else 0) = ∑ i ∈ s, d i :=
        sum_congr rfl (fun i hi ↦ ite_eq_left (hs i hi).1)
      rw [eq]
      exact add_le_add le_rfl ht
    rcases hbm'.eq_or_lt with hbm | hbm
    · refine ⟨a,b,le_rfl,hab',hbm',fun i hi _ ↦ hl i hi,first ?_⟩
      have he : t = ∅ := filter_eq_empty_iff.mpr fun i hi ↦
        not_lt.mpr ((hs i hi).2.trans_eq hbm.symm)
      simp [he,budget,hbm]
    have ht : t ⊂ s := ssubset_iff_of_subset (filter_subset _ _) |>.mpr
      ⟨j,hj,by simp [b]⟩
    obtain ⟨u,v,hbu,huv,hvm,huv',hi⟩ := ih t ht hb hbm fun i hi ↦
      ⟨(mem_filter.mp hi).2, (hs i (mem_filter.mp hi).1).2⟩
    let g := (∑ i ∈ t, if u < h i then d i else 0) / price m u v
    rcases le_total g f with hgf | hfg
    · have hb0 : 0 ≤ budget m b :=
        add_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hb hbm.le))
          (div_nonneg (sub_nonneg.mpr hbm.le) hm.le)
      exact ⟨a,b,le_rfl,hab',hbm',fun i hi' _ ↦ hl i hi',
        first (hi.trans (mul_le_mul_of_nonneg_left hgf hb0))⟩
    refine ⟨u,v,hab'.le.trans hbu,huv,hvm,fun i hi' h ↦
      huv' i (mem_filter.mpr ⟨hi', hbu.trans_lt h⟩) h,?_⟩
    have eq : (∑ i ∈ s, if u < h i then d i else 0) =
        ∑ i ∈ t, if u < h i then d i else 0 := by
      symm
      apply sum_subset (filter_subset _ _)
      exact fun i hi' hni ↦ ite_eq_right fun h ↦ hni (mem_filter.mpr ⟨hi',hbu.trans_lt h⟩)
    rw [e,eq,split_budget ha hab',add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hfg
      (mul_nonneg (sub_nonneg.mpr hab'.le) hp.le)) hi

/-- One gap in the finite list of weights controls the whole weighted excess.
The coefficient is less than two. The signed tail is never replaced by
an absolute value or by its positive part. -/
theorem signed_layer [Fintype I] (h d : I → ℝ) {m : ℝ} (hm : 1 < m)
    (hh : ∀ i, 1 ≤ h i ∧ h i ≤ m) :
    ∃ u v : ℝ, 1 ≤ u ∧ u < v ∧ v ≤ m ∧ (∀ i, u < h i → v ≤ h i) ∧
      ∑ i, h i * d i ≤ ∑ i, d i + (2 - 2 / m) *
        ((∑ i, if u < h i then d i else 0) / price m u v) := by
  classical
  let s := univ.filter (fun i ↦ 1 < h i)
  obtain ⟨u,v,hu,huv,hv,hs,he⟩ := sweep h d s (zero_lt_one.trans hm) zero_lt_one hm
    (fun i hi ↦ ⟨(mem_filter.mp hi).2,(hh i).2⟩)
  refine ⟨u,v,hu,huv,hv,fun i hi ↦ hs i
    (mem_filter.mpr ⟨mem_univ _,hu.trans_lt hi⟩) hi,?_⟩
  have h1 : ∑ i ∈ s, (h i - 1) * d i = ∑ i, (h i - 1) * d i := by
    refine sum_subset (subset_univ _) fun i _ hi ↦ ?_
    have h0 : h i ≤ 1 := le_of_not_gt fun h ↦ hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [le_antisymm h0 (hh i).1,sub_self,zero_mul]
  have h2 : (∑ i ∈ s, if u < h i then d i else 0) =
      ∑ i, if u < h i then d i else 0 :=
    sum_subset (subset_univ _) fun i _ hi ↦ ite_eq_right fun h ↦
      hi (mem_filter.mpr ⟨mem_univ _,hu.trans_lt h⟩)
  rw [h1,h2,show budget m 1 = 2 - 2 / m by
    unfold budget; have := zero_lt_one.trans hm; field_simp; ring] at he
  simp only [sub_mul,one_mul,sum_sub_distrib] at he
  linarith only [he]

end Sweep

section Shape

open Aperanton.WilsonPairs

/-- The factor multiplying the static pair energy. Equal positive eigenvalues
get n, and a transition to a null mode gets one. -/
def weight (n : ℕ) (x y : ℝ) :=
  1 + 2 * x * y * pair n x y / (x ^ n + y ^ n)

private lemma kernel_mul {n : ℕ} (hn : 2 ≤ n) (x y : ℝ) :
    kernel n x y * (x + y) = x ^ n + y ^ n + 2 * x * y * pair n x y := by
  have e : pair n x y * (x - y) = x ^ (n - 1) - y ^ (n - 1) := by
    simpa only [pair, Nat.sub_sub] using geom_sum₂_mul x y (n - 1)
  have hx : x ^ (n - 1) * x = x ^ n := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hy : y ^ (n - 1) * y = y ^ n := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  unfold kernel
  linear_combination hx + hy - y * e

theorem weight_bounds {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 ≤ weight n x y ∧ weight n x y ≤ n := by
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hp := pair_nonneg n hx hy
  unfold weight
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  rcases (show 0 ≤ x ^ n + y ^ n by positivity).eq_or_lt with h|h
  · rwa [← h,div_zero,add_zero]
  rw [add_comm, ← le_sub_iff_add_le,div_le_iff₀ h]
  have hq : x * y * (x ^ (n - 2) + y ^ (n - 2)) ≤ x ^ n + y ^ n := by
    have hm : 0 ≤ (x - y) * (x ^ (n - 1) - y ^ (n - 1)) := by
      rcases le_total x y with he|he
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he)
          (sub_nonpos.mpr (pow_le_pow_left₀ hx he _))
      · exact mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (pow_le_pow_left₀ hy he _))
    have ee (z : ℝ) : z ^ (n - 1) = z ^ (n - 2) * z := by
      rw [← pow_succ,show n - 2 + 1=n - 1 by omega]
    have ef (z : ℝ) : z ^ n = z ^ (n - 2) * z ^ 2 := by
      rw [← pow_add,Nat.sub_add_cancel hn]
    rw [ee,ee] at hm
    rw [ef x,ef y]
    linarith only [hm]
  linarith only [mul_le_mul_of_nonneg_left (two_mul_pair_le hn hx hy) (mul_nonneg hx hy),
    mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr h1)]

/-- A tail above v sees only transitions with relative gap at most 1 / v. -/
theorem gap_bound {n : ℕ} (hn : 2 ≤ n) {x y v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hv : v ≤ weight n x y) : v * |x - y| ≤ x + y := by
  apply (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans
  rcases (show 0 ≤ x ^ n + y ^ n by positivity).eq_or_lt with h|h
  · rw [weight,← h,div_zero,add_zero,one_mul]
    exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
  have e : pair n x y * (x - y) = x ^ (n - 1) - y ^ (n - 1) := by
    simpa only [pair,Nat.sub_sub] using geom_sum₂_mul x y (n - 1)
  have he (z : ℝ) : z ^ (n - 1) * z = z ^ n := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hd : kernel n x y * (x - y) = x ^ n - y ^ n := by
    unfold kernel
    linear_combination he x - he y + y * e
  have hk : 0 ≤ kernel n x y := add_nonneg (pow_nonneg hx _)
    (mul_nonneg hy (pair_nonneg n hx hy))
  have hw : weight n x y = kernel n x y * (x + y) / (x ^ n + y ^ n) := by
    rw [kernel_mul hn,add_div,div_self h.ne',weight]
  rw [hw,div_mul_eq_mul_div,div_le_iff₀ h,mul_right_comm,← abs_of_nonneg hk,
    ← abs_mul,hd,mul_comm (x + y)]
  exact mul_le_mul_of_nonneg_right (abs_sub_le_iff.mpr
    ⟨by linarith only [pow_nonneg hy n], by linarith only [pow_nonneg hx n]⟩) (add_nonneg hx hy)

theorem tie {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) : weight n x x = n := by
  rw [weight,pair_self hn,show x ^ n = x ^ (n - 2) * x ^ 2 by rw [← pow_add,Nat.sub_add_cancel hn]]
  field_simp
  ring

variable {I : Type*}

/-- Density for one oriented pair before the time separations are summed. -/
def energy (x : I → ℝ) (b : I → I → ℝ) (i j : I) :=
  (b i j ^ 2 / x j) / (x i + x j)

theorem share_eq {n : ℕ} (hn : 2 ≤ n) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (b : I → I → ℝ) (i j : I) :
    share x b n i j = weight n (x i) (x j) * energy x b i j := by
  rcases (hx j).eq_or_lt with h|h
  · simp [energy,share,← h]
  have h1 := add_pos_of_nonneg_of_pos (hx i) h
  have h2 := add_pos_of_nonneg_of_pos (pow_nonneg (hx i) n) (pow_pos h n)
  unfold share energy weight
  rw [← div_self h2.ne', ← add_div, ← kernel_mul hn]
  field_simp

end Shape

section Rows

open private centered_sums from Aperanton.TheSignedContactAndOffDiagonalPairsOfTheWilsonTransfer4D

variable {I : Type*} [Fintype I]

/-- The row difference for an arbitrary family of ordered energies. Both
endpoints enter the row response. The last sum is the negative overlap. -/
def net (x r : I → ℝ) (n : ℕ) (z w : ℝ) (e : I → I → ℝ) :=
  contrast x (fun i ↦ r i + ∑ j, (e i j + e j i)) n z w -
    (∑ i, ∑ j, 2 * x i ^ n * x j ^ n * e i j) / w

/-- Only the static energies with time weight strictly above u. -/
def tail (x : I → ℝ) (b : I → I → ℝ) (n : ℕ) (z w u : ℝ) :=
  net x (fun _ ↦ 0) n z w fun i j ↦
    if u < weight n (x i) (x j) then energy x b i j else 0

private def flux (z w p q : ℝ) :=
  ((w - z * p) * p + (w - z * q) * q) / (z * w) - 2 * p * q / w

private lemma net_eq (x r : I → ℝ) (n : ℕ) {z w : ℝ}
    (hz : 0 < z) (hw : 0 < w) (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n))
    (e : I → I → ℝ) :
    net x r n z w e = (∑ i, (w - z * x i ^ n) * x i ^ n * r i) / (z * w) +
      ∑ i, ∑ j, flux z w (x i ^ n) (x j ^ n) * e i j := by
  have hw' : w = ∑ i, (x i ^ n) ^ 2 := by
    simpa only [Nat.mul_comm 2 n,pow_mul] using hW
  let d := fun i ↦ (w - z * x i ^ n) * x i ^ n
  let f := fun i ↦ r i + ∑ j, (e i j + e j i)
  have hc : contrast x f n z w = (∑ i, d i * f i) / (z * w) := by
    simpa only [contrast,d,Nat.mul_comm 2 n,pow_mul] using
      (centered_sums (fun i ↦ x i ^ n) f hz hw hZ hw').symm
  have hflip : (∑ i, ∑ j, d i * e j i) = ∑ i, ∑ j, d j * e i j := sum_comm
  unfold net
  rw [hc]
  simp only [f,mul_add,mul_sum,sum_add_distrib,hflip,add_div,sum_div]
  rw [add_sub_assoc]
  congr 1
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold d flux
  ring

/-- The row estimate on the whole spectrum. The interval (u,v) contains
no time weight. All transitions in the second term have small relative
gap, and the negative overlap occurs in both terms. -/
theorem variation {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (l : I → ℝ) (b : I → I → ℝ)
    {n : ℕ} (hn : 2 ≤ n) {z w : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n)) :
    ∃ u v : ℝ, 1 ≤ u ∧ u < v ∧ v ≤ n ∧
      (∀ i j, u < weight n (x i) (x j) →
        v ≤ weight n (x i) (x j) ∧ v * |x i - x j| ≤ x i + x j) ∧
      contrast x (response x l b n) n z w - overlap x b n w ≤
        net x (fun i ↦ l i / x i) n z w (energy x b) +
          (2 - 2 / (n : ℝ)) * (tail x b n z w u / price n u v) := by
  let h := fun ij : I × I ↦ weight n (x ij.1) (x ij.2)
  let d := fun ij : I × I ↦
    flux z w (x ij.1 ^ n) (x ij.2 ^ n) * energy x b ij.1 ij.2
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  obtain ⟨u,v,hu,huv,hv,hs,he⟩ := signed_layer h d hn' fun ij ↦
    weight_bounds hn (hx ij.1) (hx ij.2)
  refine ⟨u,v,hu,huv,hv,fun i j hi ↦ ⟨hs (i,j) hi,
    gap_bound hn (hx i) (hx j) (hs (i,j) hi)⟩,?_⟩
  change net x (fun i ↦ l i / x i) n z w (share x b n) ≤ _
  unfold tail
  rw [net_eq x _ n hz hw hZ hW,net_eq x _ n hz hw hZ hW,net_eq x _ n hz hw hZ hW,
    add_assoc]
  refine add_le_add le_rfl ?_
  simp only [Fintype.sum_prod_type,h,d] at he
  simp only [mul_zero,sum_const_zero,zero_div,zero_add,share_eq hn hx,mul_ite]
  conv_lhs =>
    arg 2; ext i; arg 2; ext j
    rw [mul_left_comm]
  exact he

end Rows

section Physical

open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D (sliceModeDeg)
open Aperanton.SliceTransferDeriv4D (trace_conj_diag_pow)
open Aperanton.WilsonSlabCluster4D (polyPartition4D_eq_trace_pow')
open private weight_le from Aperanton.TheSignedCenteredEnergyLimitOfTheWilsonCovariance4D
open Filter Topology Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D (weightedShift)
open Aperanton.WilsonSmallSlope (factor)
open Aperanton.TraceRung (slice4)
open Aperanton.WilsonRows (insertion)
open Aperanton.WilsonConnected (m)

attribute [local instance] OneStapleThresholdAcrossAllTheSignedWilsonCrossings4D.nonzero_side
local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "A" => swapDefect4D G su2GaugeCarrier.wilsonPlaq

variable (N : ℕ) [NeZero N]
local notation "n" => (2 * N)
local notation "M" => slice4 N
local notation "P" => polyPartition4D G R
local notation "S" => slope N
local notation "Q" => weightedShift N
local notation "𝓘" => SliceMode M 2

set_option maxHeartbeats 1200000 in
-- Keep both trace lengths and all the differentiated slice data in one spectral frame.
open scoped Classical in
/-- The physical signed curvature is bounded by the static row difference
and one signed tail at every sufficiently late cutoff. This holds at any
positive defect and coupling, including either sign of the physical slope. -/
theorem su2 {β : ℝ} (hb : 0 < β) (ha : 0 < A β n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ (U C D : Matrix (𝓘 k) (𝓘 k) ℝ) (x : 𝓘 k → ℝ)
      (a : 𝓘 k → 𝓘 k → ℝ) (u v : ℝ),
      (∀ i j, HasDerivAt (fun t ↦ insertion G M R (β * Real.exp t) k i j) (C i j) 0) ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ gramSlice G M R β (K := k) = U * diagonal x * Uᵀ ∧
      (∀ i, 0 ≤ x i) ∧ D = Uᵀ * diagonal (fun i : 𝓘 k ↦ (sliceModeDeg i : ℝ)) * U ∧
      let B := Uᵀ * insertion G M R β k * U
      let H := Uᵀ * C * U
      let z := P β k (cons4 n M)
      let w := P β k (cons4 (2 * n) M)
      let b := center x a (m x B n z - 2 * m x B (2 * n) w)
      let l := residue x H D a
      let g := net x (fun i ↦ l i / x i) n z w (energy x b) +
        (2 - 2 / (↑(2 * N : ℕ) : ℝ)) *
          (tail x b n z w u / price (↑(2 * N : ℕ) : ℝ) u v)
      let c := contrast x (response x l b n) n z w - overlap x b n w
      let jrow := 2 * (↑(2 * N : ℕ) : ℝ) * c / β ^ 2
      data x B H D a ∧ 1 ≤ u ∧ u < v ∧ v ≤ (↑(2 * N : ℕ) : ℝ) ∧
        (∀ i j, u < weight n (x i) (x j) →
          v ≤ weight n (x i) (x j) ∧ v * |x i - x j| ≤ x i + x j) ∧
        c ≤ g ∧ |jrow - (Q β + S β / β + S β ^ 2)| < ε ∧
        (2 ≤ N → 2 ≤ β → A β n ≤ 1 → (N : ℝ) ^ 24 * factor (A β n) ^ 3 ≤ β ^ 8 →
          factor (A β n) * jrow ≤ 11 * 10 ^ 18 + ε) ∧
        factor (A β n) * Q β ≤ factor (A β n) *
          (2 * (↑(2 * N : ℕ) : ℝ) * g / β ^ 2 - S β / β - S β ^ 2 + ε) := by
  filter_upwards [signed_limit N hb ha hε] with k hk
  obtain ⟨U,C,D,x,a,hc,hu,hr,ht,hx,eqD,hd,_,_,_,hrw,hq,_,_⟩ := hk
  let z := P β k (cons4 n M)
  let w := P β k (cons4 (2 * n) M)
  have hz : 0 < z := zero_lt_one.trans_le (one_le_polyPartition4D G R hb.le _)
  have hw : 0 < w := zero_lt_one.trans_le (one_le_polyPartition4D G R hb.le _)
  have hZ : z = ∑ i, x i ^ n := by
    unfold z
    rw [polyPartition4D_eq_trace_pow' G R hb.le, ht, trace_conj_diag_pow U x hu hr]
  have hW : w = ∑ i, x i ^ (2 * n) := by
    unfold w
    rw [polyPartition4D_eq_trace_pow' G R hb.le, ht, trace_conj_diag_pow U x hu hr]
  let B := Uᵀ * insertion G M R β k * U
  let b := center x a (m x B n z - 2 * m x B (2 * n) w)
  have hN := NeZero.pos N
  obtain ⟨u,v,hl,hg,hv,hs,he⟩ :=
    variation hx (residue x (Uᵀ * C * U) D a) b (by omega : 2 ≤ n) hz hw hZ hW
  rw [hrw] at hq
  have hf : 0 ≤ factor (A β n) := mul_nonneg ha.le (sq_nonneg _)
  refine ⟨U,C,D,x,a,u,v,hc,hu,hr,ht,hx,eqD,hd,hl,hg,hv,hs,he,hq,?_,?_⟩
  · intro hn hβ hu' ht'
    have bound := (uniform_region N hn hβ ha hu' ht').2
    have herr := mul_le_mul_of_nonneg_left (abs_lt.mp hq).2.le hf
    linarith only [bound,herr,mul_le_mul_of_nonneg_right (weight_le ha hu') hε.le]
  refine mul_le_mul_of_nonneg_left ?_ hf
  have hs' := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * (↑(2 * N : ℕ) : ℝ) by positivity)) (sq_nonneg β)
  unfold b B z w at hs'
  linarith only [(abs_lt.mp hq).1, hs']

end Physical

end
end Aperanton.WilsonRowVariation
