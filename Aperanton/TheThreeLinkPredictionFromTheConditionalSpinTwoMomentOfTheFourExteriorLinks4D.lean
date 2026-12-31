/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheFourthMomentOfTheStapleNormFromAllSignedPairsOnTheWilsonSlice4D
import Aperanton.BothRestoredFacesOfTheSignedWilsonStripAgainstTheFreeSkewWalk4D

/-!
# A fourth moment bound for the prediction on three mutually free links

The spin-two contraction of the outer links controls the cubic moment
of the full staple norm by its fourth and second moments. Use the result
before transferring the normalized prediction to the unshifted polynomial.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.OuterThree
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SpinsOfSU2OnTheLattice4D Aperanton.BallotMomentsOfSU2
open Aperanton.WilsonHaarContraction4D.HingeEnergy (staple_second)
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D (stapleSize linkLev)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (MutuallyFree)
open Aperanton.SquareOfTheSlice4D (condList continuous_condList)
open private cInt sp_ct expSpatial from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private hw hp from Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D
open private positive_exp from Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D
  (continuous_linkLev stapleSize_nonneg stapleSize_le_four continuous_stapleSize
   prod_le_inv_card_mul_sum_pow su2_integral_condList_walk_sq_le)
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open private plane_ct plane_pos from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private link_transfer from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D
open private transfer_bound from
  Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D


noncomputable section
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "W₀" => wilsonP χ (endpoint : ℝ)
local notation "Z₀" => (∫ V, expSpatial V ∂μ₃)
local notation "a₀" => (0.221 * (endpoint:ℝ))

private theorem even4 : ∀ a, 2 ∣ Λ a := fun _ ↦ by norm_num

theorem sixth (e : E) : (∫ X, linkLev endpoint e X ^ 6 * expSpatial X ∂μ₃) ≤
    0.02296388 * Z₀ := by
  have hn : (0:ℝ) ≤ endpoint := by norm_num [endpoint]
  have hold (X : Ω) :
      linkLev endpoint e X ^ 6 ≤ a₀^3 / 6 * (stapleSize e X ^ 4 + 9 * stapleSize e X ^ 2) := by
    let x := stapleSize e X
    have hx := stapleSize_nonneg e X
    have hc := stapleSize_le_four even4 e X
    have hu := HingeEnergy.tilt (x := endpoint * x) (mul_nonneg hn hx)
      (show endpoint * x ≤ 4 * endpoint by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hc hn)
    have hb := pow_le_pow_left₀ (sq_nonneg _) hu 3
    rw [← pow_mul] at hb
    change spinLevel 1 (endpoint*x) ^ 6 ≤ a₀^3 / 6 * (x ^ 4 + 9 * x ^ 2)
    linarith only [hb,mul_nonneg (pow_nonneg (show 0 ≤ a₀ by positivity) 3)
      (sq_nonneg (x^2 - 3*x))]
  have hl := continuous_linkLev even4 hn e
  have h₁ := cInt μ₃ (((continuous_stapleSize e).pow 4).mul sp_ct.2)
  have h₂ := cInt μ₃ (((continuous_stapleSize e).pow 2).mul sp_ct.2)
  have h : (∫ X, linkLev endpoint e X ^ 6 * expSpatial X ∂μ₃) ≤
      a₀^3 / 6 * ((∫ X, stapleSize e X ^ 4 * expSpatial X ∂μ₃) +
        9 * ∫ X, stapleSize e X ^ 2 * expSpatial X ∂μ₃) := by
    rw [← integral_const_mul (9:ℝ)]
    erw [← integral_add h₁ (h₂.const_mul 9)]
    rw [← integral_const_mul]
    refine integral_mono (cInt μ₃ ((hl.pow 6).mul sp_ct.2))
      ((h₁.add (h₂.const_mul _)).const_mul _) (fun X ↦ ?_)
    simp only [Pi.pow_apply,Pi.mul_apply]
    exact (mul_le_mul_of_nonneg_right (hold X) (positive_exp X).le).trans_eq (by ring)
  norm_num [endpoint] at h ⊢
  have hv := StarFour.fourth e
  have ht := staple_second e
  have hz : 0 ≤ Z₀ := integral_nonneg fun X ↦ (positive_exp X).le
  norm_num [endpoint] at hv ht hz
  linarith only [h,hv,ht,hz]

def cap (k : ℕ) : ℝ := if k = 3 then 0.091865 else HingeEnergy.cap k

set_option maxHeartbeats 1400000 in
-- Clear the powers in the weighted three-link arithmetic mean.
theorem free_three (T : Finset E) (ht : T.card = 3) :
    (∫ V, (∏ e ∈ T, linkLev endpoint e V)^2 * expSpatial V ∂μ₃) ≤ 0.02296388 * Z₀ := by
  have hn : (0:ℝ) ≤ endpoint := by norm_num [endpoint]
  have hl (e : E) := continuous_linkLev even4 hn e
  have hs (e : E) := cInt μ₃ (((hl e).pow 6).mul sp_ct.2)
  have hp (V : Ω) : (∏ e ∈ T, linkLev endpoint e V)^2 * expSpatial V ≤
      (3:ℝ)⁻¹ * ∑ e ∈ T, linkLev endpoint e V ^ 6 * expSpatial V := by
    rw [← Finset.prod_pow]
    have h := prod_le_inv_card_mul_sum_pow T (Finset.card_pos.mp (by omega))
      (fun e ↦ linkLev endpoint e V ^ 2) fun e _ ↦ sq_nonneg _
    rw [ht] at h
    simp only [← pow_mul,Nat.cast_ofNat] at h
    rw [← Finset.sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (positive_exp V).le
  have hc := (continuous_finsetProd T fun e _ ↦ hl e).pow 2
  refine (integral_mono (cInt μ₃ (hc.mul sp_ct.2))
    ((integrable_finsetSum T fun e _ ↦ hs e).const_mul _) hp).trans ?_
  rw [integral_const_mul,integral_finsetSum _ (fun e _ ↦ hs e)]
  have h := Finset.sum_le_sum (s := T) fun e _ ↦ sixth e
  rw [Finset.sum_const,ht,nsmul_eq_mul] at h
  push_cast at h
  simp only [Pi.mul_apply,Pi.pow_apply]
  linarith only [h]

theorem walk_price (g : List (E × Bool)) (hg : (g.map Prod.fst).Nodup)
    (T : Finset E) (hl : 1 ≤ T.card) (hu : T.card ≤ 3) (hsep : MutuallyFree T)
    (hmem : ∀ e ∈ T, e ∈ g.map Prod.fst) :
    sliceVariance (condList SU2Group endpointPlane T.toList
      (fun U ↦ χ (walkVal g U))) ≤ cap T.card := by
  by_cases h : T.card = 3
  · have h' := free_three T h
    have hπ : 1.0000002 ^ 2 * (4 * (0.02296388:ℝ)) + 0.000009 ≤ cap T.card := by
      norm_num [cap,h]
    have hc : Continuous (fun U ↦ χ (walkVal g U)) :=
      (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal g)
    have ht : 0 ≤ (endpoint : ℝ) := by norm_num [endpoint]
    refine le_trans ?_ hπ
    apply transfer_bound (by positivity) (continuous_condList SU2Group hw hp T.toList hc)
      (continuous_condList SU2Group plane_ct plane_pos T.toList hc)
      (link_transfer _ (Finset.nodup_toList T) hc (fun U ↦ by
        simpa using abs_charPlaq_le_dim SU2Group su2FundRep (walkVal g U)))
    refine (su2_integral_condList_walk_sq_le even4 ht hsep hg hmem T.toList
      (fun _ he ↦ Finset.mem_toList.mpr he)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h' (by norm_num)
  simpa only [cap,ite_eq_right h] using HingeEnergy.walk_price g hg T hl hu hsep hmem

open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.TwoReturns (Pack observable realize)
open Aperanton.WilsonHaarContraction4D.HingePrediction (Protected bill paired)
open Aperanton.WilsonHaarContraction4D.PlanarDifference (surrogate energy)
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (continuous_sqChar)
open private read_ct sixAt six_valid from
  Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private fixed_transport held_mean response_ct from
  Aperanton.TwoSeparatedFourthLinksOnTheOverlappingSixStepWilsonRows4D
open private adj_ct proj_ct from
  Aperanton.PairedSubtractionAcrossBothTriplesOfThePlanarWilsonRectangle4D
local notation "J" => descChoice 11

theorem full_price {d : Desc} {a : Pack} {A : Finset E}
    (hg : goodD d = true) (h : Protected d a A) :
    |cov (readWalk d) (observable a)| ≤ Real.sqrt (cap A.card * 0.02433) := by
  obtain ⟨hc,hs,_⟩ := realize a
  have hv := energy a.p a.q a.i a.j a.hinge h.far (fixed_transport a) hc
  have ht : Continuous (surrogate a.p a.q a.i a.j) :=
    ((adj_ct a.p a.q a.i a.j hc).add (continuous_const.mul (proj_ct a.p))).add
      (continuous_const.mul (proj_ct a.q))
  have hf := read_ct d
  have hm := ct hf A.toList
  rw [change_left hf hc h.longer]
  unfold observable
  rw [← paired a.p a.q a.i a.j hc hs hm (held_mean h.left h.hp) (held_mean h.right h.hq)]
  exact cs hm ht (walk_price (walkD d) (nodup_links_walkD hg) A
    h.first.lo h.first.hi h.first.sep h.first.seen) hv

def cost (i j : ℕ) (hit : Bool) :=
  Real.sqrt (cap i * 0.04222) + 0.2 * Real.sqrt (cap j * faceCap hit)

theorem simultaneous_cost {d : Desc} {a : Pack} {hit : Bool} {A B : Finset E}
    (hg : goodD d = true) (h : Choice d a hit A B) :
    |cov (readWalk d) (observable a)| ≤ cost A.card B.card hit := by
  have he {L : Finset E} (hf : Free d L) :
      sliceVariance (pred L.toList (readWalk d)) ≤ cap L.card :=
    walk_price (walkD d) (nodup_links_walkD hg) L hf.lo hf.hi hf.sep hf.seen
  have hf := read_ct d
  have ht := signed_identity a hf h.left h.heldLeft h.longer h.shorter
  have hu := simultaneous hf (continuous_sqChar a.q) h.right h.restore h.heldRight
  rw [hu] at ht
  rw [sub_eq_iff_eq_add.mp ht]
  refine (abs_add_le _ _).trans (add_le_add
    (cs (ct hf _) (response_ct a) (he h.first) (residual_price a)) ?_)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.2)]
  exact mul_le_mul_of_nonneg_left
    (cs (ct hf _) (ct (continuous_sqChar a.q) _) (he h.second) (restored a hit))
    (by norm_num)


theorem either_direction {d : Desc} {a : Pack} {hit : Bool} {A B : Finset E}
    (hd : d ∈ sixAt 3) (h : Choice d a hit A B) :
    let u := 0.23527 ^ 12 * cost A.card B.card hit ^ 2
    actualCell (J d) (TwoReturns.index a) ≤ u ∧
      actualCell (TwoReturns.index a) (J d) ≤ u :=
  bill hd (simultaneous_cost (six_valid 3 d hd).1 h)

end
end Aperanton.WilsonHaarContraction4D.OuterThree
