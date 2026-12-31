/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThreeRootedTreesForTheGaugeDiagonalOfThePolynomialWilsonTransfer4D

/-!
# Comparing temporal labels at one eighth

Only the auxiliary temporal coefficients change. The physical blocks,
the spatial density, its mean and its normalizer remain at 12223/25000.
The sign of the summed kernel is established before estimating the centered
energy. The individual higher character kernels can have either sign.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.Rooted
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D (far linkF)
open Aperanton.RaisedWilsonPairs4D (faceTwelve)
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.SquareMeanOfSU2OnTheSlice4D (ballot_tab)
open private faceTwelve_bound from
  Aperanton.RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D
open private cInt cont_pair_on oneSpin block_ct last_columns assignmentWeight_nn
  physical_ct plane_pos vacuum_pos from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open Aperanton.BondMoveDecimation4D (tempPlane)

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "Γ" => (Site3D Λ → SU2Group)
local notation "ν" => siteHaar3D SU2Group Λ
local notation "μ₀" => probHaar SU2Group
local notation "χ₁" => charPlaq SU2Group su2FundRep

set_option maxHeartbeats 2600000 in
-- Bound the third moment by the finite ballot series with its remainder.
private lemma eighth_third :
    (∫ g, |faceTwelve ((1/8:ℝ) * χ₁ g)| ^ 3 ∂μ₀) ≤ (1.024 ^ 3 : ℝ) := by
  have hb := abs_tiltB_le 0 (K := 16) (κ := 3 * (1/8 : ℝ))
    (κ' := 3 * (1/8 : ℝ)) (by norm_num) le_rfl (by norm_num)
  have h₀ : tiltB 0 (3 * (1/8 : ℝ)) ≤ 1.072 := by
    refine (le_abs_self _).trans (hb.trans ?_)
    norm_num [tiltPoly, Finset.sum_range_succ,
      Aperanton.SquareMeanOfSU2OnTheSlice4D.ballot_tab, show ballot 14 0 = 429 by decide,
      show ballot 15 0 = 0 by decide, Nat.factorial]
  simp only [tiltB,spinChar_zero,mul_one] at h₀
  have he : Real.exp (3 * (1/1000000000)) ≤ 1.00001 := by
    have h := (abs_le.mp (Real.exp_bound
      (by norm_num : |(3 : ℝ) * (1/1000000000)| ≤ 1) (by decide : 0 < 1))).2
    norm_num at h
    linarith
  have hc : Continuous (fun g ↦ Real.exp (3 * (1/8 : ℝ) * χ₁ g)) :=
    (continuous_const.mul (continuous_charPlaq SU2Group su2FundRep)).rexp
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ by positivity)
    ((cInt μ₀ hc).const_mul (1.00001 : ℝ)) (Filter.Eventually.of_forall fun g ↦ ?_)).trans ?_
  · have ht : |χ₁ g| ≤ 2 := by simpa using abs_charPlaq_le_dim SU2Group su2FundRep g
    have h := faceTwelve_bound (x := (1/8:ℝ) * χ₁ g) (by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans (by norm_num))
    rw [abs_of_pos h.1]
    refine (pow_le_pow_left₀ h.1.le h.2.2 3).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_ofNat,
      ← mul_assoc (3 : ℝ) (1/8 : ℝ)]
    exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
  · rw [integral_const_mul]
    linarith only [h₀]

private def weakFace (t : ℝ) : ℝ := faceTwelve (1/8 * t)

private lemma weak_ct : Continuous weakFace := by
  unfold weakFace faceTwelve
  exact continuous_finsetSum _ fun _ _ ↦ ((continuous_const.mul continuous_id).pow _).div_const _

private lemma weak_range (u : SU2Group) : 0 < weakFace (χ₁ u) ∧ weakFace (χ₁ u) ≤ 1.29 := by
  have ht : |χ₁ u| ≤ 2 := by simpa using abs_charPlaq_le_dim SU2Group su2FundRep u
  have hs : |(1/8:ℝ) * χ₁ u| ≤ 1/4 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans ?_
    norm_num
  refine ⟨(faceTwelve_bound (hs.trans (by norm_num))).1,?_⟩
  have h : weakFace (χ₁ u) ≤ faceTwelve (1/4) := by
    unfold weakFace faceTwelve
    refine Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right ?_ (by positivity)
    exact (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hs _)
  exact h.trans (by norm_num [faceTwelve,Finset.sum_range_succ,Nat.factorial])

private def weakZ := tiltPoly 13 0 (1/8)

private theorem z_lower : 1.0078 ≤ weakZ := by
  norm_num [weakZ,tiltPoly,Finset.sum_range_succ,ballot_tab,Nat.factorial]

private def weakLevel (j : Fin 13) : ℝ :=
  tiltPoly 13 j (1/8) / (((j:ℝ) + 1) * weakZ)

def comparison (m : Pattern) : ℝ := ∏ e, weakLevel (m e)

set_option maxHeartbeats 10000000 in
-- Check all thirteen levels including the unshifted scalar.
private lemma compare_level (j : Fin 13) :
    eigen j ≤ (4:ℝ)^(j:ℕ) * weakLevel j := by
  fin_cases j <;>
    norm_num [eigen,weakLevel,weakZ,tiltPoly,endpoint,Finset.sum_range_succ,ballot_tab,
      Aperanton.SquareMeanOfSU2AtTheSecondWindow4D.ballot_tab_high,last_columns,Nat.factorial]

theorem comparison_nn (m : Pattern) : 0 ≤ comparison m := by
  apply Finset.prod_nonneg
  intro e _
  exact div_nonneg (tiltPoly_nonneg _ _ (by norm_num))
    (mul_nonneg (by positivity) (by linarith only [z_lower]))

theorem compare_weights (m : Pattern) :
    assignmentWeight m ≤ 4 ^ labelDegree m * comparison m := by
  unfold assignmentWeight labelDegree comparison
  rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun e _ ↦ div_nonneg
    (tiltPoly_nonneg _ _ (by norm_num [endpoint]))
    (mul_nonneg (by positivity) (tiltPoly_nonneg _ _ (by norm_num [endpoint]))))
    (fun e _ ↦ compare_level (m e))

private lemma expansion (u : SU2Group) :
    weakFace (χ₁ u) = ∑ m : Fin 13, tiltPoly 13 m (1/8) * spinChar m u := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ tiltPoly 13 j (1/8) * spinChar j u) 13]
  unfold tiltPoly weakFace faceTwelve
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mul_pow, charPlaq_pow_eq_sum_range (Finset.mem_range.mp hj)]
  simp_rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma bond_sum (U V : SU2Group) :
    weakFace (χ₁ (U * V⁻¹)) = weakZ * ∑ k : Fin 13, weakLevel k * oneSpin k U V := by
  rw [expansion,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold weakLevel oneSpin
  have hz : 0 < weakZ := by linarith only [z_lower]
  have hd : 0 < (k:ℝ) + 1 := by positivity
  field_simp

def series (w : Pattern → ℝ) (X Y : Ω) := ∑ m, w m * physicalBlock m X Y

set_option maxHeartbeats 2300000 in
-- Expand before integrating. The two configurations share each site variable.
private theorem expansion_all (X Y : Ω) :
    (∫ τ : Γ, ∏ e : E, weakFace (χ₁ (gauge3D τ X e * (Y e)⁻¹)) ∂ν) =
      weakZ^192 * series comparison X Y := by
  have hl : Fintype.card E = 192 := by
    rw [Fintype.card_prod, Fintype.card_pi]
    simp [ZMod.card]
  have h (τ : Γ) :
      (∏ e : E, weakFace (χ₁ (gauge3D τ X e * (Y e)⁻¹))) =
        weakZ^192 * ∑ m, comparison m * blockKernel m (gauge3D τ X) Y := by
    let f (e : E) (k : Fin 13) := weakLevel k * oneSpin k (gauge3D τ X e) (Y e)
    simp_rw [bond_sum]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,hl]
    unfold comparison blockKernel
    simp_rw [← Finset.prod_mul_distrib]
    change weakZ^192 * (∏ e, ∑ k, f e k) = weakZ^192 * ∑ m : Pattern, ∏ e, f e (m e)
    rw [Fintype.prod_sum f]
  simp_rw [h]
  rw [integral_const_mul,integral_finsetSum]
  · simp_rw [integral_const_mul]
    rfl
  intro m _
  have hg : Continuous (fun τ : Γ ↦ gauge3D τ X) :=
    cont_pair_on (gauge3D (M := Λ) (H := SU2Group)) (continuous_gauge3D_pair SU2Group (M := Λ))
      (fun τ : Γ ↦ τ) (fun _ ↦ X) continuous_id continuous_const
  have hc : Continuous fun τ : Γ ↦ blockKernel m (gauge3D τ X) Y :=
    cont_pair_on (blockKernel m) (block_ct m)
      (fun τ : Γ ↦ gauge3D τ X) (fun _ ↦ Y) hg continuous_const
  exact (cInt ν hc).const_mul _

theorem comparison_positive (X Y : Ω) : 0 ≤ series comparison X Y := by
  apply nonneg_of_mul_nonneg_right _ (pow_pos (by linarith only [z_lower] : 0 < weakZ) 192)
  rw [← expansion_all]
  exact integral_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (weak_range _).1.le

theorem kernel_positive (X Y : Ω) : 0 ≤ series assignmentWeight X Y := by
  apply nonneg_of_mul_nonneg_right _ vacuum_pos
  unfold series
  rw [← all_physical_spins]
  exact integral_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (plane_pos _ _).le

theorem short_diagonal (X : Ω) : series comparison X X ≤ 43 := by
  have hp : (∫ u, weakFace (χ₁ u)^3 ∂μ₀) ≤ (1.024:ℝ)^3 := by
    have h := eighth_third
    change (∫ g, |weakFace (χ₁ g)| ^ 3 ∂μ₀) ≤ _ at h
    simp_rw [fun g ↦ abs_of_pos (weak_range g).1] at h
    exact h
  have h := site_product weak_ct (fun u ↦ (weak_range u).1.le) (by norm_num)
    (by norm_num) hp (fun u ↦ (weak_range u).2) X
  have he : weakZ^192 * series comparison X X ≤ (1.29:ℝ)^3 * 1.024^189 :=
    (expansion_all X X).symm.le.trans h
  have hz := pow_le_pow_left₀ (by norm_num) z_lower 192
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1.0078^192 by norm_num)
  exact ((mul_le_mul_of_nonneg_right hz (comparison_positive X X)).trans he).trans (by norm_num)

end
end Aperanton.WilsonHaarContraction4D.Rooted
