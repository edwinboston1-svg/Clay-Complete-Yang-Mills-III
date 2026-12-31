/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheTwoMomentsOfAllTheUnusedFreeLinksInAWilsonPrediction4D

/-!
# Energy of a private subset of a four-link free set

Only the private subset is refreshed against the second walk. The
remaining links enter through invariance of the full energy integral.
The comparison of normalizers is applied to the actual update list.
-/
set_option autoImplicit false
set_option maxRecDepth 2600
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.WindEnergy
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SpinsOfSU2OnTheLattice4D Aperanton.BallotMomentsOfSU2
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (su2_link_tilt_staples)
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D
  (stapleSize stapleSize_eq_of_polar linkLev continuous_linkLev)
open private cInt sp_ct expSpatial from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private positive_exp from Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D
open Aperanton.SquareOfTheSlice4D
  (listInt listInt_pos condList continuous_condList integral_condList)
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (restW spatW_update_eq)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SomeLinksOfASquare4D (word4 word4_tilted)
open Aperanton.LevelOfSU2Rises4D (tiltZ)
open Aperanton.RunsOfAWalk4D (Apart condList_update_of_apart)
open Aperanton.SliceRulesAtTheSecondWindow4D (level_four_second_le)
open private hw hp updating from Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D

open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.OuterSpin
open private first_two second_single both_reads L_ct exterior pull from
  Aperanton.TheTwoOuterLinkMomentsOfAnExponentialWilsonStrip4D
open Aperanton.SquareOfTheSlice4D (condList_update_of_mem)
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
  (exists_walkVal_update)
open private unroll from Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D
open private plane_ct plane_pos from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private link_transfer from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D
open private transfer_bound from
  Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D

open private apart_ne freeze frozen_L once from
  Aperanton.TheUnusedLinksOfAFreeWilsonTripleInTheSquaredConditionalPrediction4D
open Aperanton.WilsonHaarContraction4D.WindPrediction
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D (stapleSize_nonneg stapleSize_le_four)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (MutuallyFree)
open private reduce_price from
  Aperanton.TheUnusedLinksOfAFreeWilsonTripleInTheSquaredConditionalPrediction4D
open private isolated from Aperanton.TheTwoProtectedPrefixesOfAnOrderedPairOfWilsonSkewHexagons4D
noncomputable section
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "W₀" => wilsonP χ (endpoint : ℝ)
local notation "Z₀" => (∫ V, expSpatial V ∂μ₃)
local notation "μH" => probHaar SU2Group
local notation "U" => Function.update


private theorem unchanged (l : List E) {f : Ω → ℝ} (hf : Continuous f) :
    (∫ X, f X * expSpatial X ∂μ₃) = ∫ X, run l f X * expSpatial X ∂μ₃ := by
  induction l generalizing f with
  | nil => rfl
  | cons e a ih => exact (exterior e hf).trans (ih (L_ct e hf))

private theorem project (l : List E) {f : Ω → ℝ} (hf : Continuous f) (a : List E)
    (ha : ∀ e ∈ a, e ∈ l) :
    let y := condList SU2Group W₀ l f
    (∫ X, y X ^ 2 * expSpatial X ∂μ₃) ≤ ∫ X, run a f X ^ 2 * expSpatial X ∂μ₃ := by
  let y := condList SU2Group W₀ l f
  have hy := continuous_condList SU2Group hw hp l hf
  have hl : held l y := fun e h V x ↦ condList_update_of_mem SU2Group W₀ l f h V x
  have hk (b : List E) (hb : ∀ e ∈ b, e ∈ l) {g : Ω → ℝ} (hg : Continuous g) :
      (∫ X, run b g X * y X * expSpatial X ∂μ₃) =
        ∫ X, g X * y X * expSpatial X ∂μ₃ := by
    induction b generalizing g with
    | nil => rfl
    | cons e b ih =>
      have hu : held [e] y := fun j hj ↦ hl j (hb j (by simp [List.mem_singleton.mp hj]))
      exact (ih (fun i hi ↦ hb i (List.mem_cons_of_mem _ hi)) (L_ct e hg)).trans
        (integral_condList SU2Group hw hp [e] hg hy hu).symm
  exact reduce_price (run_ct a hf) hy
    ((hk a ha hf).trans (integral_condList SU2Group hw hp l hf hy hl))

def coeff (n : ℕ) : ℕ :=
  if n = 1 then 281976 else if n = 2 then 93547 else if n = 3 then 46018 else 39710

def moment (n : ℕ) : ℝ :=
  if n = 1 then 0.253503 else if n = 2 then 0.07003 else if n = 3 then 0.02296388
  else 0.221 * (4 * endpoint) * 0.02296388

private theorem product_four (T : Finset E) (h : T.card = 4) :
    (∫ X, (∏ e ∈ T, linkLev endpoint e X)^2 * expSpatial X ∂μ₃) ≤ moment 4 * Z₀ := by
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have hh : (T.erase e).card = 3 := by rw [Finset.card_erase_of_mem he,h]
  have hu := OuterThree.free_three _ hh
  have hn : (0:ℝ) ≤ endpoint := by norm_num [endpoint]
  have ev : ∀ i, 2 ∣ Λ i := fun _ ↦ ⟨2,rfl⟩
  have hl := continuous_linkLev ev hn
  have hc (S : Finset E) := cInt μ₃ (((continuous_finsetProd S fun j _ ↦ hl j).pow 2).mul sp_ct.2)
  change _ ≤ 0.221 * (4 * endpoint) * 0.02296388 * Z₀
  rw [mul_assoc _ (0.02296388:ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [← integral_const_mul]
  refine integral_mono (hc T) ((hc (T.erase e)).const_mul _) fun X ↦ ?_
  rw [← Finset.mul_prod_erase T (fun i ↦ linkLev endpoint i X) he,mul_pow,mul_assoc]
  have hx := stapleSize_nonneg e X
  have hb : endpoint * stapleSize e X ≤ 4 * endpoint := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (stapleSize_le_four ev e X) hn
  exact mul_le_mul_of_nonneg_right ((HingeEnergy.tilt (mul_nonneg hn hx) hb).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))) (mul_nonneg (sq_nonneg _) (positive_exp X).le)

private theorem product_cost (T : Finset E) (hl : 1 ≤ T.card) (hu : T.card ≤ 4) :
    (∫ X, (∏ e ∈ T, linkLev endpoint e X)^2 * expSpatial X ∂μ₃) ≤ moment T.card * Z₀ := by
  by_cases h : T.card = 4
  · rw [h]; exact product_four T h
  by_cases h' : T.card = 3
  · rw [h']; exact OuterThree.free_three T h'
  by_cases h₂ : T.card = 2
  · obtain ⟨u,h₀,hc,hb⟩ := HingeEnergy.free_product T (by omega) (by omega)
    rw [h₂] at hc ⊢
    norm_num [HingeEnergy.cap] at hc
    exact hb.trans (mul_le_mul_of_nonneg_right (by norm_num [moment]; linarith only [hc,h₀])
      (integral_nonneg fun X ↦ (positive_exp X).le))
  obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp (show T.card = 1 by omega)
  rw [Finset.card_singleton]
  simp only [Finset.prod_singleton]
  exact StarEnergy.mean_square e

set_option maxHeartbeats 245000 in
-- Each rational price includes the error between the two normalized predictions.
theorem walk {T A : Finset E} (ht : T.card = 4) (hi : MutuallyFree T)
    (ha : A ⊆ T) (hp' : 1 ≤ A.card)
    (g : List (E × Bool)) (hg : (g.map Prod.fst).Nodup) (htg : ∀ e ∈ T, e ∈ g.map Prod.fst) :
    sliceVariance (condList SU2Group endpointPlane A.toList (fun X ↦ χ (walkVal g X))) ≤
      (coeff A.card : ℝ) / 1000000 := by
  let a := A.toList
  let b := (T \ A).toList
  let f : Ω → ℝ := fun X ↦ χ (walkVal g X)
  have hc : Continuous f := (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal g)
  have hm : ∀ X, |f X| ≤ 2 := fun X ↦ by
    simpa [f] using abs_charPlaq_le_dim SU2Group su2FundRep (walkVal g X)
  have he : ∀ e ∈ a ++ b, e ∈ T := by
    intro e h
    simp only [a,b,List.mem_append,Finset.mem_toList,Finset.mem_sdiff] at h
    exact h.elim (fun h₁ ↦ ha h₁) And.left
  have hd : (a ++ b).Nodup := by
    rw [List.nodup_append']
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro x hx hy
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).2 (Finset.mem_toList.mp hx)
  have hfree : independent (a ++ b) := by
    exact hd.pairwise_of_forall_ne fun x hx y hy hxy ↦ isolated hi (he x hx) (he y hy) hxy
  have hs : WindPrediction.linear (a ++ b) f := fun e h ↦ once g hg (htg e (he e h))
  have hz := Finset.card_le_card ha
  have hlen : b.length = 4 - A.card := by simp [b,Finset.card_sdiff_of_subset ha,ht]
  let r : ℝ := 1 + 3 * 0.3345 ^ (4 - A.card)
  have hr : 0 ≤ r := by unfold r; positivity
  have hl := continuous_linkLev (M := Λ) (fun _ ↦ by norm_num)
    (show (0:ℝ) ≤ endpoint by norm_num [endpoint])
  have ht' := project a hc a (fun _ h ↦ h)
  rw [unchanged b (show Continuous (fun X ↦ run a f X ^ 2) from (run_ct a hc).pow 2)] at ht'
  have hq : (∫ X, condList SU2Group W₀ a f X ^ 2 * expSpatial X ∂μ₃) ≤ r * moment A.card * Z₀ := by
    rw [mul_assoc]
    refine ht'.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (product_cost A hp' (hz.trans ht.le)) hr))
    rw [← integral_const_mul]
    have hf := (continuous_finsetProd A fun e _ ↦ hl e).pow 2
    refine integral_mono (cInt _ ((run_ct b ((run_ct a hc).pow 2)).mul sp_ct.2))
      ((cInt _ (hf.mul sp_ct.2)).const_mul _) fun X ↦ ?_
    have hy := prediction_sq a b hfree hs hm hc X
    rw [hlen,show a.toFinset = A by simp [a]] at hy
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hy (positive_exp X).le
  have hnn : 0 ≤ moment A.card := by unfold moment; split_ifs <;> norm_num [endpoint]
  refine (transfer_bound (mul_nonneg hr hnn) (continuous_condList SU2Group hw hp a hc)
    (continuous_condList SU2Group plane_ct plane_pos a hc)
    (link_transfer a (Finset.nodup_toList A) hc hm) hq).trans ?_
  unfold r
  have hl' : A.card ≤ 4 := hz.trans ht.le
  interval_cases A.card <;> norm_num [moment,endpoint,coeff]

end
end Aperanton.WilsonHaarContraction4D.WindEnergy
