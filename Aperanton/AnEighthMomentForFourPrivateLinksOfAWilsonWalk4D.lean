/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheFullResidualWilsonBandAfterChargingEveryListedWindingPair4D

/-!
# Eighth moment of the conditional first harmonic

Use the fourth moment of the full staple norm on each of four links.
No independence between these norms under the interacting law is needed.
-/
set_option autoImplicit false
set_option maxRecDepth 850
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.FourthPrivate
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


theorem eighth (e : E) : (∫ X, linkLev endpoint e X ^ 8 * expSpatial X ∂μ₃) ≤
    0.00752951 * Z₀ := by
  have hn : (0:ℝ) ≤ endpoint := by norm_num [endpoint]
  have hl := continuous_linkLev even4 hn e
  have h : (∫ X, linkLev endpoint e X ^ 8 * expSpatial X ∂μ₃) ≤
      a₀^4 * (∫ X, stapleSize e X ^ 4 * expSpatial X ∂μ₃) := by
    rw [← integral_const_mul]
    refine integral_mono (cInt μ₃ ((hl.pow 8).mul sp_ct.2))
      ((cInt μ₃ (((continuous_stapleSize e).pow 4).mul sp_ct.2)).const_mul _) fun X ↦ ?_
    have hu := HingeEnergy.tilt (mul_nonneg hn (stapleSize_nonneg e X))
      (show endpoint * stapleSize e X ≤ 4 * endpoint by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (stapleSize_le_four even4 e X) hn)
    have hb := pow_le_pow_left₀ (sq_nonneg _) hu 4
    rw [← pow_mul,← mul_assoc,mul_pow] at hb
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (positive_exp X).le
  have hz : 0 ≤ Z₀ := integral_nonneg fun X ↦ (positive_exp X).le
  refine h.trans ((mul_le_mul_of_nonneg_left (StarFour.fourth e)
    (by positivity : 0 ≤ a₀ ^ 4)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num [endpoint]) hz

set_option maxHeartbeats 1400000 in
-- Take the arithmetic mean after taking fourth powers of the squared levels.
theorem product_four (T : Finset E) (ht : T.card = 4) :
    (∫ V, (∏ e ∈ T, linkLev endpoint e V)^2 * expSpatial V ∂μ₃) ≤ 0.00752951 * Z₀ := by
  have hn : (0:ℝ) ≤ endpoint := by norm_num [endpoint]
  have hl (e : E) := continuous_linkLev even4 hn e
  have hs (e : E) := cInt μ₃ (((hl e).pow 8).mul sp_ct.2)
  have hp (V : Ω) : (∏ e ∈ T, linkLev endpoint e V)^2 * expSpatial V ≤
      (4:ℝ)⁻¹ * ∑ e ∈ T, linkLev endpoint e V ^ 8 * expSpatial V := by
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
  have h := Finset.sum_le_sum (s := T) fun e _ ↦ eighth e
  rw [Finset.sum_const,ht,nsmul_eq_mul] at h
  push_cast at h
  simp only [Pi.mul_apply,Pi.pow_apply]
  linarith only [h]

theorem walk_price (g : List (E × Bool)) (hg : (g.map Prod.fst).Nodup)
    (T : Finset E) (h : T.card = 4) (hsep : MutuallyFree T)
    (hmem : ∀ e ∈ T, e ∈ g.map Prod.fst) :
    sliceVariance (condList SU2Group endpointPlane T.toList
      (fun U ↦ χ (walkVal g U))) ≤ 0.030128 := by
  have h' := product_four T h
  have hπ : 1.0000002 ^ 2 * (4 * (0.00752951:ℝ)) + 0.000009 ≤ 0.030128 := by
    norm_num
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

end
end Aperanton.WilsonHaarContraction4D.FourthPrivate
