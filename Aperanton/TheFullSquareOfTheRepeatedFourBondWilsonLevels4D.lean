/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheTwoEvenCharactersOfTheFourBondWilsonHolonomies4D

/-!
# The repeated four-bond square, with all spin indices and both orders

Both gauge projections precede the spatial covariance. For two different
supports the adjoint column has a private bond even if a bond is shared.
For coinciding supports the larger variance is paid. A finite sum over
descriptions is used only as an upper estimate on nonnegative entries.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.RepeatedRows
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D
  (WalkIdx card_plaquettes_side_four card_lines_side_four)
open Aperanton.WilsonHaarContraction4D.FourBondSpins
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (chargeOn charge_nonneg rectangle_charge)
open private feature_price cell_price scalar_eigen from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private prod_paint mode_ct mode_bound from
  Aperanton.AllRepeatedSpinsOnTheFourBondRowsOfTheWilsonCovariance4D

noncomputable section
local notation "M" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "μ₃" => sliceHaar3D SU2Group M

theorem pair_modes (w v : WalkIdx) (k j : Fin 13) :
    actualCell (paint w k) (paint v j) = eigen k ^ 4 * eigen j ^ 4 *
      (∫ X, source (mode w k) X * mode v j X ∂μ₃)^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 4 (show sliceTotal ≠ 0 from common_probability.1.ne'))
  have ep (a : WalkIdx) (b : Fin 13) :
      physicalBlock (paint a b) = fun X Y ↦ mode a b X * mode a b Y :=
    funext fun X ↦ funext fun Y ↦ projected a b X Y
  have ew (a : WalkIdx) (b : Fin 13) : assignmentWeight (paint a b) = eigen b ^ 4 :=
    prod_paint a b eigen scalar_eigen
  rw [← cell_price,ep,ep,ew,ew,feature_price (mode_ct w k) (mode_ct v j)]
  ring

private def cap (k : Fin 13) : ℝ := if k = 2 then 0.819 else 2 * ((k : ℝ)+1)^2

private lemma cap_nn (k : Fin 13) : 0 ≤ cap k := by
  unfold cap
  split <;> positivity

private lemma variance_cap (w : WalkIdx) (k : Fin 13) :
    sliceVariance (mode w k) ≤ 2 * cap k := by
  unfold cap
  split
  next he =>
    subst k
    exact (adjoint_variance w).trans (by norm_num)
  next =>
    exact (mode_bound w k).2.trans (by linarith only [sq_nonneg ((k : ℝ)+1)])

private lemma cross (w v : WalkIdx) (k j : Fin 13) (h : k ≠ 2 ∨ j ≠ 2) :
    (∫ X, source (mode w k) X * mode v j X ∂μ₃)^2 ≤ cap k * cap j := by
  refine (signed_spatial_cauchy (mode_ct w k) (mode_ct v j)).trans ?_
  rcases h with h|h
  · have r : cap k = 2 * ((k : ℝ)+1)^2 := ite_eq_right h
    refine (mul_le_mul (mode_bound w k).2 (variance_cap v j) (mode_bound v j).1
      (sq_nonneg _)).trans_eq ?_
    rw [r]
    ring
  · have r : cap j = 2 * ((j : ℝ)+1)^2 := ite_eq_right h
    refine (mul_le_mul (variance_cap w k) (mode_bound v j).2 (mode_bound v j).1
      (mul_nonneg (by norm_num) (cap_nn k))).trans_eq ?_
    rw [r]
    ring

open Aperanton.BallotMomentsOfSU2 (tiltPoly)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (ballot_tab)

private lemma eigen_two : |eigen 2| ≤ 0.03761 := by
  norm_num [eigen,endpoint,tiltPoly,Finset.sum_range_succ,ballot_tab,Nat.factorial]

private def point (k : Fin 13) : ℝ :=
  if k = 2 then 0.03761^4 * 0.819
  else (0.23527^(k : ℕ) * (17/25)^((k : ℕ)-1))^4 * cap k

private lemma cost (k : Fin 13) : eigen k ^ 4 * cap k ≤ point k := by
  unfold point
  split
  next he =>
    subst k
    have he : eigen 2 ^ 4 ≤ (0.03761:ℝ)^4 := by
      simpa only [show (4:ℕ) = 2 * 2 by rfl, pow_mul, sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) eigen_two 4
    exact mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 0.819)
  next =>
    have hp : 0 ≤ eigen k :=
      div_nonneg (Aperanton.BallotMomentsOfSU2.tiltPoly_nonneg _ _ (by norm_num [endpoint]))
        (mul_nonneg (by positivity)
          (Aperanton.BallotMomentsOfSU2.tiltPoly_nonneg _ _ (by norm_num [endpoint])))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (eigen_repeated k) 4) (cap_nn _)

private def extra : ℝ := (0.03761^4 * 1.495503)^2

open scoped Classical in
private lemma one_pair (w v : WalkIdx) (k j : Fin 13) :
    actualCell (paint w k) (paint v j) ≤ point k * point j +
      if w = v then (if k = 2 then (if j = 2 then extra else 0) else 0) else 0 := by
  have hn (a : Fin 13) : 0 ≤ eigen a ^ 4 * cap a :=
    mul_nonneg (by positivity) (cap_nn _)
  have ht : 0 ≤ point k * point j := mul_nonneg ((hn k).trans (cost _)) ((hn j).trans (cost _))
  rw [pair_modes]
  by_cases h : w = v ∧ k = 2 ∧ j = 2
  · rcases h with ⟨rfl,rfl,rfl⟩
    simp only [ite_true]
    refine (mul_le_mul_of_nonneg_left (signed_spatial_cauchy (mode_ct _ _) (mode_ct _ _))
      (by positivity : 0 ≤ eigen 2 ^ 4 * eigen 2 ^ 4)).trans ?_
    refine le_add_of_nonneg_of_le ht ?_
    have ev : eigen 2 ^ 4 ≤ (0.03761:ℝ)^4 := by
      simpa only [show (4:ℕ) = 2 * 2 by rfl, pow_mul, sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) eigen_two 4
    rw [extra,mul_pow,sq, sq (1.495503:ℝ)]
    have hp := (mode_bound w 2).1
    exact mul_le_mul (mul_self_le_mul_self (by positivity) ev)
      (mul_self_le_mul_self hp (adjoint_variance w)) (mul_self_nonneg _) (by positivity)
  have hu : (∫ X, source (mode w k) X * mode v j X ∂μ₃)^2 ≤ cap k * cap j := by
    by_cases hb : k = 2 ∧ j = 2
    · obtain ⟨rfl,rfl⟩ := hb
      exact (distinct_adjoint (fun he ↦ h ⟨he,rfl,rfl⟩)).trans (by norm_num [cap])
    · exact cross w v k j (not_and_or.mp hb)
  refine le_add_of_le_of_nonneg ?_ (by unfold extra; split_ifs <;> positivity)
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ eigen k ^ 4 * eigen j ^ 4)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul (cost k) (cost j) (hn _) ((hn _).trans (cost _))

private def family := (Finset.univ : Finset WalkIdx) ×ˢ spins

def repeatedSet := family.image fun p ↦ paint p.1 p.2

private lemma sum_rep (f : Pattern → ℝ) (hf : ∀ m, 0 ≤ f m) :
    (∑ m ∈ repeatedSet, f m) ≤ ∑ w : WalkIdx, ∑ k ∈ spins, f (paint w k) := by
  unfold repeatedSet
  refine (Finset.sum_image_le_of_nonneg fun m _ ↦ hf m).trans_eq ?_
  rw [family,Finset.sum_product]

set_option maxHeartbeats 5800000 in
-- Evaluate all eleven spin weights as rational expressions.
private lemma price_sum : (∑ k ∈ spins, point k) ≤ 0.000001682 := by
  norm_num [spins,Finset.sum_filter,Fin.sum_univ_succ,point,cap,Fin.val_succ]

private lemma walks : Fintype.card WalkIdx = 240 := by
  rw [Fintype.card_sum,card_plaquettes_side_four,card_lines_side_four]

private lemma total : (∑ _w : WalkIdx, ∑ k ∈ spins, point k) ≤ 0.00040368 := by
  rw [Finset.sum_const,Finset.card_univ,walks,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left price_sum (by norm_num : (0 : ℝ) ≤ (240:ℕ))).trans
    (by norm_num)

set_option maxHeartbeats 3000000 in
-- Expand the four finite sums while isolating the coincident adjoint term.
theorem repeated_square : pairAmount repeatedSet repeatedSet ≤ 0.0000001652 := by
  classical
  have hi (k : Fin 13) : 0 ≤ point k :=
    (mul_nonneg (by positivity) (cap_nn k)).trans (cost k)
  have hb : 0 ≤ (∑ _w : WalkIdx, ∑ k ∈ spins, point k) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun k _ ↦ hi k
  have ht : (2 : Fin 13) ∈ spins := by decide
  refine (sum_rep (fun m ↦ ∑ n ∈ repeatedSet, actualCell m n)
    (fun m ↦ Finset.sum_nonneg fun n _ ↦ actualCell_nonneg _ _)).trans ?_
  refine le_trans (b := ∑ w : WalkIdx, ∑ k ∈ spins, ∑ v : WalkIdx, ∑ j ∈ spins,
    (point k * point j + if w = v then (if k = 2 then (if j = 2 then extra else 0) else 0)
      else 0)) ?_ ?_
  · refine Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    refine (sum_rep (actualCell (paint w k)) (actualCell_nonneg _)).trans ?_
    exact Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun j _ ↦ one_pair w v k j
  have e (w v : WalkIdx) (k : Fin 13) :
      (∑ j ∈ spins, if w = v then (if k = 2 then (if j = 2 then extra else 0) else 0)
        else 0) = if w = v then (if k = 2 then extra else 0) else 0 := by
    by_cases h : w = v <;> by_cases g : k = 2 <;> simp [h,g,ht]
  simp only [Finset.sum_add_distrib]
  refine (add_le_add (le_of_eq ?_) (le_of_eq ?_)).trans
    ((add_le_add (mul_self_le_mul_self hb total)
      (le_refl ((240 : ℝ) * extra))).trans (by norm_num [extra]))
  · simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  · simp only [e,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_ite_eq',ht]
    rw [Finset.sum_const,Finset.card_univ,walks,nsmul_eq_mul]
    norm_num

def high := spins.filter (fun k ↦ 3 ≤ k.val)

def highSet := ((Finset.univ : Finset WalkIdx) ×ˢ high).image fun p ↦ paint p.1 p.2

private lemma sum_high (f : Pattern → ℝ) (hf : ∀ m, 0 ≤ f m) :
    (∑ m ∈ highSet, f m) ≤ ∑ w : WalkIdx, ∑ k ∈ high, f (paint w k) := by
  unfold highSet
  refine (Finset.sum_image_le_of_nonneg fun m _ ↦ hf m).trans_eq ?_
  rw [Finset.sum_product]

set_option maxHeartbeats 5000000 in
-- Evaluate the ten higher levels separately.
private lemma high_sum : (∑ k ∈ high, point k) ≤ 0.00000004212 := by
  norm_num [high,spins,Finset.sum_filter,Fin.sum_univ_succ,point,cap,Fin.val_succ]

theorem high_square : pairAmount highSet highSet ≤ 0.00001011^2 := by
  have ht : (∑ _w : WalkIdx, ∑ k ∈ high, point k) ≤ 0.00001011 := by
    rw [Finset.sum_const,Finset.card_univ,walks,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left high_sum (by norm_num : (0 : ℝ) ≤ (240:ℕ))).trans
      (by norm_num)
  have hb : 0 ≤ (∑ _w : WalkIdx, ∑ k ∈ high, point k) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun k _ ↦
      (mul_nonneg (by positivity) (cap_nn k)).trans (cost k)
  refine (sum_high (fun m ↦ ∑ n ∈ highSet, actualCell m n)
    (fun m ↦ Finset.sum_nonneg fun n _ ↦ actualCell_nonneg _ _)).trans ?_
  refine le_trans (b := ∑ w : WalkIdx, ∑ k ∈ high, ∑ v : WalkIdx, ∑ j ∈ high,
    point k * point j) ?_ ?_
  · refine Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun k hk ↦ ?_
    refine (sum_high (actualCell (paint w k)) (actualCell_nonneg _)).trans ?_
    refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hh : k ≠ 2 := by have := (Finset.mem_filter.mp hk).2; omega
    simpa only [hh,ite_false,ite_self,add_zero] using one_pair w v k j
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ hb ht 2)
  rw [sq]
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]

end
end Aperanton.WilsonHaarContraction4D.RepeatedRows
