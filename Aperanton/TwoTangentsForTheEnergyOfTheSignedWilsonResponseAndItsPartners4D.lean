/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheTwoSubtractionsOnTheSixStepWilsonRowsAgainstTheFullBand4D

/-!
# Two tilt inequalities for the ordered Wilson cells

The first inequality is integrated over the true four-square star. It pays
the signed difference after its fourth integrated link. The second controls
products over two or three mutually free links of another walk. All transfers
to the polynomial law include the normalizers.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false
open MeasureTheory
namespace WilsonFourthMove
open private transfer from
  Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D
private alias fourthMove := transfer
end WilsonFourthMove

namespace Aperanton.WilsonHaarContraction4D.StarEnergy
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.EndpointCycles
open Aperanton.WilsonHaarContraction4D.HeldDifference
open Aperanton.WilsonHaarContraction4D.SeparatedDifference (response)
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.SpinsOfSU2OnTheLattice4D Aperanton.BallotMomentsOfSU2
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf)
open Aperanton.SomeLinksOfASquare4D (someLinks word4)
open Aperanton.SharpCovarianceOfTwoSquares4D (FarFromSome)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (ballot_tab)
open Aperanton.LevelOfSU2Rises4D (tiltZ)
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D
  (stapleSize linkLev continuous_linkLev su2_integral_condList_walk_sq_le_of_square_mean)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.LayerReflectionForm4D (continuous_wilsonP)
open Aperanton.SquareOfTheSlice4D (condList continuous_condList)
open Aperanton.LevelAtMostHalfTheTilt4D (spinLevel_one_le_half_mul integral_square_le_second)
open Aperanton.SliceRulesAtTheSecondWindow4D (level_four_second_le)
open private plane_ct plane_pos cInt sp_ct expSpatial fluctuation_cost from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private positive_exp from Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D
open private ct_remainder from
  Aperanton.TheSignedDifferenceOfTheThreeNewSidesFromTheHeldWilsonBond4D
open private more_ballot edge line line_ct average_line read_held from
  Aperanton.APrivateLinkVarianceFloorForTheSignedWilsonExchangeRows4D
open private transfer_bound replace_mean swap from
  Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D
open private residual abs_fourth exp_ct hw hp from
  Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D

noncomputable section
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "W₀" => wilsonP χ (endpoint : ℝ)
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "E" => Link3D Λ
local notation "P" => Plaquette3D Λ

set_option maxHeartbeats 1800000 in
-- Square certificates in the squared tilt. The remainders have
-- nonnegative coefficients, including degrees beyond the squares.
private lemma polys (x : ℝ) (hx : 0 ≤ x) :
    let p := tiltPoly 17 0 x
    let q := tiltPoly 17 1 x
    0 ≤ 0.2058*p^2 + 0.64985*x*p*q - 1.0001*q^2 ∧
    0 ≤ 0.491*p^2 + 0.47985*x*p*q - 1.0001*q^2 ∧ 1 ≤ p := by
  dsimp only
  constructor
  · refine le_trans (b := (x^2 - 1.535)^2 *
        (0.08699967 + 0.05152875*x^2 + 0.01347576*x^4 + 0.00209057*x^6 +
          0.00021848*x^8 + 0.00001650*x^10 + 0.00000092*x^12 + 0.00000003*x^14))
        (by positivity) ?_
    rw [← sub_nonneg]
    norm_num [tiltPoly,Finset.sum_range_succ,ballot_tab,more_ballot,Nat.factorial]
    apply sub_nonneg.mp
    ring_nf
    positivity
  constructor
  · refine le_trans (b := (x^2 - 2.978)^2 *
        (0.0544352599 + 0.032368257*x^2 + 0.0085781379*x^4 + 0.0013476491*x^6 +
          0.0001424663*x^8 + 0.0000109053*x^10 + 0.0000006331*x^12 +
          0.0000000284*x^14 + 0.0000000009*x^16)) (by positivity) ?_
    rw [← sub_nonneg]
    norm_num [tiltPoly,Finset.sum_range_succ,ballot_tab,more_ballot,Nat.factorial]
    apply sub_nonneg.mp
    ring_nf
    positivity
  refine le_trans (b := tiltPoly 17 0 0) ?_ (tiltPoly_mono _ _ le_rfl hx)
  norm_num [tiltPoly,Finset.sum_range_succ,ballot_tab,Nat.factorial]

private lemma errors {x a b p q : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2)
    (hp : 1 ≤ p) (hq : 0 ≤ q)
    (ha : |a - p| ≤ 0.0001) (hb : |b - q| ≤ 0.0001)
    (h₁ : 0 ≤ 0.2058 * p ^ 2 + 0.64985 * x * p * q - 1.0001 * q ^ 2)
    (h₂ : 0 ≤ 0.491 * p ^ 2 + 0.47985 * x * p * q - 1.0001 * q ^ 2) :
    b^2 ≤ 0.2064*a^2 + 0.65*x*b*a ∧ b^2 ≤ 0.492*a^2 + 0.48*x*b*a := by
  have hl : 0.9999 * p ≤ a := by linarith only [(abs_le.mp ha).1,hp]
  have hp₀ : 0 ≤ p := by linarith
  have h0 := mul_self_le_mul_self (by norm_num) hp
  have h3 := mul_self_le_mul_self (by positivity) hl
  have h4 := mul_le_mul_of_nonneg_left hl (mul_nonneg hx hq)
  have h5 := mul_le_mul_of_nonneg_right (abs_le.mp hb).1
    (mul_nonneg hx (show 0 ≤ a by linarith))
  have h6 := mul_le_mul_of_nonneg_right hu (show 0 ≤ a by linarith)
  have h7 : b^2 ≤ 1.0001*q^2 + 0.00010001 := by
    have ht := sq_le_sq.mpr (show |b| ≤ |q+0.0001| by
      rw [abs_of_nonneg (by positivity : 0 ≤ q+0.0001)]
      exact abs_le.mpr ⟨by linarith [abs_le.mp hb],by linarith [abs_le.mp hb]⟩)
    linarith only [ht,sq_nonneg (q-1)]
  constructor <;> linarith only [h₁,h₂,h0,h3,h4,h5,h6,h7,(abs_le.mp ha).2,
    mul_nonneg (mul_nonneg hx hq) hp₀,mul_le_mul_of_nonneg_right hp hp₀]

set_option maxHeartbeats 2200000 in
-- Divide by the actual squared one-link partition.
theorem tangents (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 2) :
    spinLevel 1 x ^ 2 ≤ 0.0516 + 0.325 * (x * spinLevel 1 x) ∧
    spinLevel 1 x ^ 2 ≤ 0.123 + 0.24 * (x * spinLevel 1 x) := by
  obtain ⟨h₁,h₂,hp⟩ := polys x hx
  obtain ⟨h₃,h₄⟩ := errors hx hu hp (tiltPoly_nonneg _ _ hx) (edge x hx hu 0)
    (edge x hx hu 1) h₁ h₂
  rw [tiltB_zero] at h₃ h₄
  have hz := lt_of_lt_of_le zero_lt_one (one_le_tiltZ x)
  rw [spinLevel_eq]
  push_cast
  constructor <;> field_simp <;> linarith only [h₃,h₄]

set_option maxHeartbeats 1400000 in
-- Use the integrated star identity before taking the supremum over exteriors.
theorem mean_square (e : E) :
    (∫ U, linkLev endpoint e U ^ 2 * expSpatial U ∂μ₃) ≤
      0.253503 * ∫ U, expSpatial U ∂μ₃ := by
  have hl := continuous_linkLev (M := Λ) (fun _ ↦ by norm_num)
    (show (0:ℝ) ≤ endpoint by norm_num [endpoint]) e
  have hpt (U : Ω) : linkLev endpoint e U ^ 2 + 0.65 * line e U ≤ 0.5976 := by
    obtain ⟨t,_,ht,hu,he,_⟩ := read_held e U (fun _ ↦ 1) 0
    have h := (tangents t ht hu).1
    rw [he] at h
    unfold line linkLev
    linarith only [h]
  have hc : (∫ U, linkLev endpoint e U ^ 2 * expSpatial U ∂μ₃) +
      0.65 * (∫ U, line e U * expSpatial U ∂μ₃) ≤
      0.5976 * ∫ U, expSpatial U ∂μ₃ := by
    have hj := (cInt μ₃ ((line_ct e).mul sp_ct.2)).const_mul (0.65:ℝ)
    rw [← integral_const_mul,← integral_const_mul]
    erw [← integral_add (cInt μ₃ ((hl.pow 2).mul sp_ct.2)) hj]
    refine integral_mono ((cInt μ₃ ((hl.pow 2).mul sp_ct.2)).add hj)
      ((cInt μ₃ sp_ct.2).const_mul _) fun V ↦ ?_
    change linkLev endpoint e V ^ 2 * expSpatial V + 0.65 * (line e V * expSpatial V) ≤ _
    rw [← mul_assoc (0.65 : ℝ),← add_mul]
    exact mul_le_mul_of_nonneg_right (hpt V) (positive_exp V).le
  linarith only [hc,average_line e]

set_option maxHeartbeats 1500000 in
-- The fourth-link level is squared before integrating over the full spatial law.
theorem fourth_exp (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y) (hc : Continuous y)
    (hg : Continuous (completion p i y)) (e : E)
    (hfar : FarFromSome p (othersOf i) e) (ho : readsOnce e y) :
    let b := condList SU2Group W₀ [e] (residual p i y)
    (∫ U, b U ^ 2 * expSpatial U ∂μ₃) ≤
      0.0422 * ∫ U, expSpatial U ∂μ₃ := by
  let b := condList SU2Group W₀ [e] (residual p i y)
  have hb : Continuous b := continuous_condList SU2Group hw hp [e] (exp_ct p i hc hg)
  have ht : (0:ℝ) ≤ endpoint := by norm_num [endpoint]
  have he : ∀ a, 2 ∣ Λ a := fun _ ↦ by norm_num
  have hm := mean_square e
  have hl := continuous_linkLev he ht e
  change (∫ U, b U ^ 2 * expSpatial U ∂μ₃) ≤ _
  calc
    _ ≤ 0.408 ^ 2 * ∫ U, linkLev endpoint e U ^ 2 * expSpatial U ∂μ₃ := by
      rw [← integral_const_mul]
      refine integral_mono (cInt _ ((hb.pow 2).mul sp_ct.2))
        (cInt _ (continuous_const.mul ((hl.pow 2).mul sp_ct.2))) fun V ↦ ?_
      rw [← mul_assoc (0.408^2 : ℝ),← mul_pow]
      have ht' : |b V| ≤ 0.408 * linkLev endpoint e V :=
        abs_fourth p i hy e hfar ho V
      have hs := pow_le_pow_left₀ (abs_nonneg _) ht' 2
      rw [sq_abs] at hs
      exact mul_le_mul_of_nonneg_right hs (positive_exp V).le
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 0.408^2)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (integral_nonneg fun X ↦ (positive_exp X).le)

theorem fourth_price (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y) (hc : Continuous y)
    (hg : Continuous (completion p i y)) (e : E)
    (hfar : FarFromSome p (othersOf i) e) (ho : readsOnce e y) :
    sliceVariance (response p i e y) ≤ 0.04222 := by
  have hb := continuous_condList SU2Group hw hp [e] (exp_ct p i hc hg)
  have hd := continuous_condList SU2Group plane_ct plane_pos [e] (ct_remainder p i hc hg)
  exact (transfer_bound (by norm_num : (0 : ℝ) ≤ 0.0422) hb hd
    (WilsonFourthMove.fourthMove p i hy hc hg e)
    (fourth_exp p i hy hc hg e hfar ho)).trans (by norm_num)

private lemma fourth_power {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 4 * endpoint) :
    spinLevel 1 x ^ 4 ≤ 0.145 * (x * spinLevel 1 x) ∧
    spinLevel 1 x ^ 2 ≤ 0.428 := by
  let y := spinLevel 1 x
  have hy : 0 ≤ y := spinLevel_one_nonneg hx
  have ht := (level_four_second_le hx (hu.trans (by norm_num [endpoint]))).1
  have hz : y^2 ≤ 0.428 :=
    (pow_le_pow_left₀ hy (le_of_abs_le ht) 2).trans (by norm_num)
  refine ⟨?_,hz⟩
  change y^4 ≤ 0.145 * (x * y)
  rcases le_total (y^2) 0.24 with h|h
  · linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg y),
      mul_le_mul_of_nonneg_right (show y ≤ x/2 from spinLevel_one_le_half_mul hx) hy,
      sq_nonneg y]
  have hu' : y^2 ≤ 0.123 + 0.24 * (x*y) :=
    (tangents x hx (hu.trans (by norm_num [endpoint]))).2
  linarith only [hu',hz,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz)]

theorem new_powers {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 4 * endpoint) :
    spinLevel 1 x ^ 4 ≤ 0.145 * (x * spinLevel 1 x) ∧
    spinLevel 1 x ^ 6 ≤ 0.06206 * (x * spinLevel 1 x) := by
  obtain ⟨h,h'⟩ := fourth_power hx hu
  refine ⟨h,?_⟩
  rw [show 6 = 4 + 2 by rfl,pow_add]
  refine (mul_le_mul h h' (sq_nonneg _) (by have := spinLevel_one_nonneg hx; positivity)).trans ?_
  exact le_of_eq (by ring)

open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (MutuallyFree)
open private lo hi link_transfer from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D

def cap (k : ℕ) : ℝ := if k = 1 then 1.014 else if k = 2 then 0.36032 else 0.15423

private lemma power_support {k : ℕ} (hl : 1 ≤ k) (hu : k ≤ 3) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      1.0000002 ^ 2 * (4 * (a + 2*b*endpoint*(6353/10000))) + 0.000009 ≤ cap k ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 4 * endpoint →
        spinLevel 1 x ^ (2*k) ≤ a + b * (x * spinLevel 1 x) := by
  interval_cases k
  · refine ⟨0.0516,0.325,by norm_num,by norm_num,by norm_num [cap,endpoint],?_⟩
    exact fun x h u ↦ (tangents x h (u.trans (by norm_num [endpoint]))).1
  · refine ⟨0,0.145,le_rfl,by norm_num,by norm_num [cap,endpoint],?_⟩
    intro x h u
    rw [zero_add]
    exact (new_powers h u).1
  · refine ⟨0,0.06206,le_rfl,by norm_num,by norm_num [cap,endpoint],?_⟩
    intro x h u
    rw [zero_add]
    exact (new_powers h u).2

set_option maxHeartbeats 1500000 in
-- An arbitrary ordered simple walk, including a walk across the seam.
theorem walk_price (g : List (E × Bool)) (hg : (g.map Prod.fst).Nodup)
    (T : Finset E) (hl : 1 ≤ T.card) (hu : T.card ≤ 3) (hsep : MutuallyFree T)
    (hmem : ∀ e ∈ T, e ∈ g.map Prod.fst) :
    sliceVariance (condList SU2Group endpointPlane T.toList
      (fun U ↦ χ (walkVal g U))) ≤ cap T.card := by
  obtain ⟨a,b,ha,hb,hπ,h⟩ := power_support hl hu
  have hc : Continuous (fun U ↦ χ (walkVal g U)) :=
    (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal g)
  have hM : ∀ a, 2 ∣ Λ a := fun _ ↦ ⟨2,rfl⟩
  have ht : 0 ≤ (endpoint : ℝ) := by norm_num [endpoint]
  refine le_trans ?_ hπ
  apply transfer_bound (by positivity)
    (continuous_condList SU2Group
      (continuous_wilsonP (continuous_charPlaq SU2Group su2FundRep) (endpoint : ℝ))
      (fun _ _ ↦ Real.exp_pos _) T.toList hc)
    (continuous_condList SU2Group plane_ct plane_pos T.toList hc)
    (link_transfer _ (Finset.nodup_toList T) hc (fun U ↦ by
      simpa using abs_charPlaq_le_dim SU2Group su2FundRep (walkVal g U)))
  exact su2_integral_condList_walk_sq_le_of_square_mean (M := Λ) hM ht hsep
    (Finset.card_pos.mp hl) (g := g) hg hmem T.toList (fun _ he ↦ Finset.mem_toList.mpr he)
    (a := a) (b := b) (π := 6353/10000) hb (by norm_num) h
    (fun p ↦ integral_square_le_second hM (fun _ ↦ by norm_num) lo hi p)

end
end Aperanton.WilsonHaarContraction4D.StarEnergy
