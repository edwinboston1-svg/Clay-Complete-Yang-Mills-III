/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoDifferentSkewPredictionsForEachSignedWilsonStrip4D

/-!
# All six unordered cross terms of the four-staple norm

For each oriented hinge, every two different incidences give the signed
character of a six-edge walk. Bound its mean by the sum of a fourth-link
response and the short face with coefficient one fifth. The underlying
exponential law is used only to transfer walk predictions to the polynomial
law. This computation never substitutes a product of plaquette marginals.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.HingeEnergy
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.EndpointCycles
open Aperanton.WilsonHaarContraction4D.HeldDifference
open Aperanton.WilsonHaarContraction4D.StarEnergy (tangents fourth_exp)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (sqChar continuous_sqChar)
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D MutuallyFree)
open Aperanton.SomeLinksOfASquare4D (someLinks mem_someLinks tupOf)
open Aperanton.LevelOfTheThreeSidesOfASquare4D (continuous_sideMember sideMember chi_hol_update)
open Aperanton.SixLinksRoundTwoSquares4D (sideMember_congr)
open Aperanton.SquareOfTheSlice4D (condList continuous_condList integral_condList)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.SharpCovarianceOfTwoSquares4D (FarFromSome)
open Aperanton.PairsOfTwoPlanes4D (across across_ne placeAt trL_origin)
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D
  (linkLev stapleSize stapleSize_eq_of_polar)
open Aperanton.Su2OneLinkSharpRow4D (pr pr_smul pr_sum pr_rho)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D
  (incid mem_incid card_incid_le fst_injOn_incid starSet_eq_image
   stapleSum stapleAt continuous_stapleAt su2_link_tilt_staples)
open Aperanton.FourSquaresOfALink4D (candSquare starSet_subset_image)
open Aperanton.SixtyOneSquaresNotFar4D (trP trL candSquare_trL plaqLinks3D_trP)
open Aperanton.ClassesOfPairsOfSquares4D (farSomeC farSomeC_trP
  farFromSome_of_farSomeC trL_injective)
open Aperanton.LinkOfSU2OnTheSlice4D (plaqLinks3D_injective)
open Aperanton.LevelAtMostHalfTheTilt4D (integral_square_le_second)
open Aperanton.CharactersOfClosedWalksAreOrthonormalAndTheLayerLessTheirTermsIsOfPositiveType4D
  (charPlaq_one)
open private transport transport_read residual exp_ct hw hp from
  Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D
open private cInt expSpatial sp_ct from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private positive_exp from Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D
open private lo hi from Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D
noncomputable section
local notation "χ" => charPlaq SU2Group su2FundRep
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "P" => Plaquette3D Λ
local notation "W₀" => wilsonP χ (endpoint : ℝ)
local notation "H" => (P × Fin 4)
local notation "Z₀" => (∫ V, expSpatial V ∂μ₃)

private theorem even4 : ∀ a, 2 ∣ Λ a := fun _ ↦ by norm_num

private lemma exp_mean (l : List E) {f : Ω → ℝ} (hf : Continuous f) :
    (∫ U, f U * expSpatial U ∂μ₃) =
       ∫ U, condList SU2Group W₀ l f U * expSpatial U ∂μ₃ := by
  have h := integral_condList SU2Group hw hp l hf
    (show Continuous (fun _ : Ω ↦ (1:ℝ)) from continuous_const) (fun _ _ _ _ ↦ rfl)
  simp only [mul_one] at h
  exact h

def rim (a b : H) (V : Ω) :=
  χ (stapleAt a.1 a.2 V * (stapleAt b.1 b.2 V)⁻¹)

private lemma rim_ct (a b : H) : Continuous (rim a b) :=
  (continuous_charPlaq SU2Group su2FundRep).comp
    ((continuous_stapleAt a.1 a.2).mul (continuous_stapleAt b.1 b.2).inv)

private lemma member_eq (p : P) (i : Fin 4) (V : Ω) :
    sideMember (tupOf p V) i = stapleAt p i V := by
  fin_cases i <;> simp [sideMember,stapleAt,tupOf,mul_assoc]

private lemma rim_eq (p q : P) (i j : Fin 4) :
    completion p i (transport q j) = rim (p,i) (q,j) := by
  funext V
  rw [completion,sqChar,chi_hol_update even4]
  unfold transport
  rw [member_eq,member_eq]
  rfl

set_option maxHeartbeats 2000000 in
-- No conditional independence between the two staples is used.
theorem rim_mean (p q : P) (i j : Fin 4)
    (he : plaqLinks3D p i = plaqLinks3D q j)
    (hd : ∀ t, t ≠ j → ∀ k, plaqLinks3D p k ≠ plaqLinks3D q t)
    (hf : FarFromSome p (othersOf i) (plaqLinks3D q (across j))) :
    (∫ V, rim (p,i) (q,j) V * expSpatial V ∂μ₃) ≤ 0.333 * Z₀ := by
  let f := completion p i (transport q j)
  let e := plaqLinks3D q (across j)
  let l := someLinks p (othersOf i)
  let g := residual p i (transport q j)
  let b := condList SU2Group W₀ [e] g
  have hq : heldAt l (transport q j) := by
    intro U V h
    apply congrArg Inv.inv
    apply sideMember_congr
    intro t ht
    refine h (plaqLinks3D q t) ?_
    intro hmem
    obtain ⟨k,_,hk⟩ := mem_someLinks.mp hmem
    exact hd t ht k hk
  have hshort : shorter p i (transport q j) = sqChar q := by
    funext U
    have hcq := chi_hol_update even4 q U j (U (plaqLinks3D q j))
    rw [Function.update_eq_self] at hcq
    rw [shorter,he,sqChar,hcq]
    change χ ((sideMember (tupOf q U) j)⁻¹ * (U (plaqLinks3D q j))⁻¹) = _
    rw [← mul_inv_rev,charPlaq_inv SU2Group su2FundRep]
    exact Aperanton.LinkOfSU2OnTheSlice4D.class_comm' (fun a b ↦
      charPlaq_conj SU2Group su2FundRep a b) _ _
  have hfc : Continuous f := by unfold f; rw [rim_eq]; exact rim_ct _ _
  have ht : Continuous (transport q j) := (continuous_sideMember q j).inv
  have hg : Continuous g := exp_ct p i ht hfc
  have hb : Continuous b := continuous_condList SU2Group hw hp [e] hg
  have hb₂ : (∫ U, b U ^ 2 * expSpatial U ∂μ₃) ≤ 0.0422 * Z₀ :=
    fourth_exp p i hq ht hfc e hf (transport_read q (across_ne j))
  have hb₁ : (∫ U, b U * expSpatial U ∂μ₃) ≤ 0.20594 * Z₀ := by
    have h₁ := cInt μ₃ ((hb.pow 2).mul sp_ct.2)
    have h₂ := cInt μ₃ (hb.mul sp_ct.2)
    have h₃ := cInt μ₃ sp_ct.2
    have hv : 0.412 * (∫ U, b U * expSpatial U ∂μ₃) ≤
        (∫ U, b U^2 * expSpatial U ∂μ₃) + 0.206^2 * Z₀ := by
      rw [← integral_const_mul,← integral_const_mul]
      erw [← integral_add h₁ (h₃.const_mul (0.206^2:ℝ))]
      refine integral_mono (h₂.const_mul (0.412:ℝ)) (h₁.add (h₃.const_mul (0.206^2:ℝ))) fun U ↦ ?_
      simp only [Pi.pow_apply,Pi.mul_apply]
      linarith only [mul_nonneg (sq_nonneg (b U - 0.206)) (positive_exp U).le]
    have hz : 0 ≤ Z₀ := integral_nonneg fun U ↦ (positive_exp U).le
    linarith only [hv,hb₂,hz]
  have hmean := exp_mean [e] hg
  change (∫ U, g U * expSpatial U ∂μ₃) = ∫ U, b U * expSpatial U ∂μ₃ at hmean
  have hg' : g = fun U ↦ condList SU2Group W₀ l f U - 0.2 * sqChar q U := by
    change (fun U ↦ condList SU2Group W₀ l f U - 0.2 * shorter p i (transport q j) U) = _
    rw [hshort]
  rw [hg'] at hmean
  have hc := (continuous_condList SU2Group hw hp l hfc).mul sp_ct.2
  have hs := (continuous_sqChar q).mul sp_ct.2
  simp_rw [sub_mul,mul_assoc (0.2:ℝ)] at hmean
  erw [integral_sub (cInt μ₃ hc) ((cInt μ₃ hs).const_mul (0.2:ℝ))] at hmean
  rw [integral_const_mul] at hmean
  simp only [Pi.mul_apply] at hmean
  rw [← rim_eq]
  change (∫ V, f V * expSpatial V ∂μ₃) ≤ 0.333 * Z₀
  have hs' : (∫ U, sqChar q U * expSpatial U ∂μ₃) ≤ 6353/10000 * Z₀ :=
    integral_square_le_second even4 (fun _ ↦ by decide) lo hi q
  linarith only [exp_mean l hfc,hmean,hb₁,hs']

private def place (a : Fin 3) (c : Fin 3 × Bool) := placeAt a c.1 c.2
private def base (a : Fin 3) (c : Fin 3 × Bool) :=
  candSquare ((0 : Site3D Λ),a) c

set_option maxRecDepth 1000000 in
private theorem base_link :
    ∀ (a : Fin 3) (c : Fin 3 × Bool), c.1 ≠ a →
      plaqLinks3D (base a c) (place a c) = ((0 : Site3D Λ),a) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 5000000 in
-- Allow the kernel to evaluate the translated supports and moment identities.
private theorem base_other :
    ∀ (a : Fin 3) (c d : Fin 3 × Bool), c.1 ≠ a → d.1 ≠ a → c ≠ d →
      ∀ j, j ≠ place a d → ∀ k, plaqLinks3D (base a c) k ≠ plaqLinks3D (base a d) j := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
-- Allow the kernel to evaluate the translated supports and moment identities.
private theorem base_far :
    ∀ (a : Fin 3) (c d : Fin 3 × Bool), c.1 ≠ a → d.1 ≠ a → c ≠ d →
      farSomeC (base a c) (place a c) (plaqLinks3D (base a d) (across (place a d))) := by
  decide +kernel

private lemma places (e : E) {a : H} (ha : a ∈ incid e) :
    ∃ c : Fin 3 × Bool, c.1 ≠ e.2 ∧ a.1 = trP e.1 (base e.2 c) ∧ a.2 = place e.2 c := by
  have h : a.1 ∈ Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D.starSet e := by
    rw [starSet_eq_image]
    exact Finset.mem_image.mpr ⟨a,ha,rfl⟩
  obtain ⟨c,hc,he⟩ := Finset.mem_image.mp (starSet_subset_image e h)
  have hn := (Finset.mem_erase.mp (Finset.mem_product.mp hc).1).1
  have hh : a.1 = trP e.1 (base e.2 c) := by
    rw [base,← candSquare_trL,trL_origin]
    exact he.symm
  refine ⟨c,hn,hh,?_⟩
  apply plaqLinks3D_injective even4 a.1
  rw [mem_incid.mp ha,hh,plaqLinks3D_trP,base_link e.2 c hn,trL_origin]

theorem two_incident (e : E) {a b : H} (ha : a ∈ incid e) (hb : b ∈ incid e)
    (hne : a ≠ b) : (∫ V, rim a b V * expSpatial V ∂μ₃) ≤ 0.333 * Z₀ := by
  obtain ⟨c,hc,ha₁,ha₂⟩ := places e ha
  obtain ⟨d,hd,hb₁,hb₂⟩ := places e hb
  have h : c ≠ d := by
    rintro rfl
    exact hne (Prod.ext (ha₁.trans hb₁.symm) (ha₂.trans hb₂.symm))
  apply rim_mean a.1 b.1 a.2 b.2 ((mem_incid.mp ha).trans (mem_incid.mp hb).symm)
  · rw [ha₁,hb₁,hb₂]
    intro t ht k
    rw [plaqLinks3D_trP,plaqLinks3D_trP]
    exact (trL_injective e.1).ne (base_other e.2 c d hc hd h t ht k)
  · apply farFromSome_of_farSomeC
    rw [ha₁,hb₁,ha₂,hb₂,plaqLinks3D_trP,farSomeC_trP]
    exact base_far e.2 c d hc hd h

private theorem expansion (e : E) (V : Ω) :
    ∑ a ∈ incid e, ∑ b ∈ incid e, rim a b V = 2 * stapleSize e V ^ 2 := by
  obtain ⟨r,u,hr,_,hm,_⟩ := su2_link_tilt_staples even4 0 e V
  have h (x : SU2Group) : ∑ a ∈ incid e, χ (stapleAt a.1 a.2 V * x) = r * χ (u*x) := by
    calc
      _ = ∑ a ∈ incid e, pr (su2FundRep.ρ (stapleAt a.1 a.2 V)) x :=
        Finset.sum_congr rfl fun a _ ↦ by rw [pr_rho]
      _ = pr (stapleSum e V) x := (pr_sum _ _ x).symm
      _ = _ := by rw [hm,pr_smul,pr_rho]
  have hrev (x : SU2Group) : χ (u * x⁻¹) = χ (x * u⁻¹) := by
    rw [← charPlaq_inv SU2Group su2FundRep (u * x⁻¹),mul_inv_rev,inv_inv]
  unfold rim
  rw [Finset.sum_comm]
  simp_rw [h,hrev]
  rw [← Finset.mul_sum,h,mul_inv_cancel,charPlaq_one,stapleSize_eq_of_polar hr hm]
  ring

theorem staple_second (e : E) :
    (∫ V, stapleSize e V ^ 2 * expSpatial V ∂μ₃) ≤ 5.998 * Z₀ := by
  let I (a b : H) := ∫ V, rim a b V * expSpatial V ∂μ₃
  have hi (a b : H) : Integrable (fun V ↦ rim a b V * expSpatial V) μ₃ :=
    cInt μ₃ ((rim_ct a b).mul sp_ct.2)
  have he :
      2 * (∫ V, stapleSize e V ^ 2 * expSpatial V ∂μ₃) =
      ∑ a ∈ incid e, ∑ b ∈ incid e, I a b := by
    rw [← integral_const_mul]
    simp_rw [← mul_assoc (2:ℝ),← expansion,Finset.sum_mul]
    rw [integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi a b)]
    exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hi a b
  have hc : ((incid e).card : ℝ) ≤ 4 := by exact_mod_cast card_incid_le even4 e
  have hz : 0 ≤ Z₀ := integral_nonneg fun V ↦ (positive_exp V).le
  have row (a : H) (ha : a ∈ incid e) :
      ∑ b ∈ incid e, I a b ≤ 2.999 * Z₀ := by
    have hdiag : I a a = 2 * Z₀ := by
      unfold I rim
      simp_rw [mul_inv_cancel,charPlaq_one]
      rw [integral_const_mul]
    have he' : (((incid e).erase a).card : ℝ) ≤ 3 := by
      have h' := card_incid_le even4 e
      rw [Finset.card_erase_of_mem ha]
      exact_mod_cast (show (incid e).card - 1 ≤ 3 by omega)
    rw [← Finset.add_sum_erase _ _ ha,hdiag]
    have hb := Finset.sum_le_sum (s := (incid e).erase a) fun b h ↦
      two_incident e ha (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1.symm
    rw [Finset.sum_const,nsmul_eq_mul] at hb
    change ∑ b ∈ (incid e).erase a, I a b ≤ _ at hb
    linarith only [hb,mul_le_mul_of_nonneg_right he' hz]
  have hs := Finset.sum_le_sum row
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  linarith only [hs,he,mul_le_mul_of_nonneg_right hc hz]


open Aperanton.WilsonHaarContraction4D.TwoReturns (Pack observable)
open Aperanton.SixLinksRoundTwoSquares4D (sixWalk)
open Aperanton.WalkRoundTwoSquares4D (mem_map_fst_sixWalk)
open Aperanton.PairsOfOnePlane4D (map_stepSrc_sixWalk_trP)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc)
open Aperanton.ChoiceWithASectorOfRankOne4D (walkChoice_val_of_mem walkChoice_val_of_not_mem)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
-- Allow the kernel to evaluate the translated supports and moment identities.
private theorem base_simple :
    ∀ (a : Fin 3) (c d : Fin 3 × Bool), c.1 ≠ a → d.1 ≠ a → c ≠ d →
      ((sixWalk (base a c) (place a c) (base a d) (place a d)).map stepSrc).Nodup := by
  decide +kernel

theorem realize_incident (p q : P) (i j : Fin 4)
    (hc : plaqLinks3D p i = plaqLinks3D q j) (hne : p ≠ q) :
    ∃ a : Pack, a.p = p ∧ a.q = q ∧ a.i = i ∧ a.j = j ∧ a.l = across j := by
  let e := plaqLinks3D p i
  have ha : (p,i) ∈ incid e := mem_incid.mpr rfl
  have hb : (q,j) ∈ incid e := mem_incid.mpr hc.symm
  obtain ⟨c,hc',ha₁,ha₂⟩ := places e ha
  obtain ⟨d,hd,hb₁,hb₂⟩ := places e hb
  change p = trP e.1 (base e.2 c) at ha₁
  change q = trP e.1 (base e.2 d) at hb₁
  change i = place e.2 c at ha₂
  change j = place e.2 d at hb₂
  have h : c ≠ d := by
    rintro rfl
    exact hne (ha₁.trans hb₁.symm)
  refine ⟨⟨p,q,i,j,across j,hc,?_,?_,?_,across_ne _⟩,rfl,rfl,rfl,rfl,rfl⟩
  · rw [ha₁,hb₁,hb₂]
    intro t ht k
    rw [plaqLinks3D_trP,plaqLinks3D_trP]
    exact (trL_injective e.1).ne (base_other e.2 c d hc' hd h t ht k)
  · rw [ha₁,hb₁,ha₂,hb₂,map_stepSrc_sixWalk_trP]
    exact (base_simple e.2 c d hc' hd h).map (add_left_injective e.1)
  · apply farFromSome_of_farSomeC
    rw [ha₁,hb₁,ha₂,hb₂,plaqLinks3D_trP,farSomeC_trP]
    exact base_far e.2 c d hc' hd h

theorem flip (a : Pack) :
    ∃ b : Pack, b.p = a.q ∧ b.q = a.p ∧ b.i = a.j ∧ b.j = a.i ∧ b.l = across a.i ∧
      TwoReturns.index b = TwoReturns.index a ∧ observable b = observable a := by
  have hne : a.q ≠ a.p := fun he ↦ a.unique a.l a.side a.l (congrArg
    (fun p ↦ plaqLinks3D p a.l) he.symm)
  obtain ⟨b,hp,hq,hi,hj,hl⟩ := realize_incident _ _ _ _ a.hinge.symm hne
  refine ⟨b,hp,hq,hi,hj,hl,?_,?_⟩
  · unfold TwoReturns.index
    rw [hp,hq,hi,hj]
    funext e
    apply Fin.ext
    have h : e ∈ (sixWalk a.q a.j a.p a.i).map Prod.fst ↔
        e ∈ (sixWalk a.p a.i a.q a.j).map Prod.fst := by
      rw [mem_map_fst_sixWalk,mem_map_fst_sixWalk,or_comm]
    by_cases he : e ∈ (sixWalk a.p a.i a.q a.j).map Prod.fst
    · exact (walkChoice_val_of_mem (h.mpr he)).trans (walkChoice_val_of_mem he).symm
    · exact (walkChoice_val_of_not_mem (mt h.mp he)).trans (walkChoice_val_of_not_mem he).symm
  · unfold observable
    rw [hp,hq,hi,hj,rim_eq,rim_eq]
    funext V
    unfold rim
    rw [← charPlaq_inv SU2Group su2FundRep
      (stapleAt a.q a.j V * (stapleAt a.p a.i V)⁻¹),mul_inv_rev,inv_inv]

open Aperanton.SpinsOfSU2OnTheLattice4D Aperanton.BallotMomentsOfSU2
open Aperanton.LevelAtMostHalfTheTilt4D (spinLevel_one_le_half_mul)
open Aperanton.SliceRulesAtTheSecondWindow4D (level_four_second_le)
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

set_option maxHeartbeats 1200000 in
-- Verify both polynomial pieces with their numerical endpoints.
theorem tilt {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 4 * endpoint) :
    spinLevel 1 x ^ 2 ≤ 0.221 * x := by
  let r := spinLevel 1 x
  have hr : 0 ≤ r := spinLevel_one_nonneg hx
  have hr' : r ≤ x / 2 := spinLevel_one_le_half_mul hx
  have hu' : r ≤ 0.654 :=
    (le_of_abs_le (level_four_second_le hx
      (hu.trans (by norm_num [endpoint]))).1).trans (by norm_num)
  have ht := tangents x hx (hu.trans (by norm_num [endpoint]))
  change r^2 ≤ 0.221 * x
  by_contra! h
  have hl : 0.442 < r := by
    by_contra! ht'
    linarith only [mul_le_mul_of_nonneg_right ht' hr,h,hr']
  have hh := mul_lt_mul_of_pos_right h (show 0 < r by linarith)
  rcases le_total r 0.565 with h'|h'
  · have h₁ : r^2 ≤ 0.0516 + 0.325 * (x*r) := ht.1
    have h₂ : 0 ≤ 0.325 * (r+0.442+0.565) - 0.221 := by linarith only [hl]
    linarith only [h₁,hh,hl,h',mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr h')) h₂]
  · have h₁ : r^2 ≤ 0.123 + 0.24 * (x*r) := ht.2
    have h₂ : 0 ≤ 0.24 * (r+0.565+0.654) - 0.221 := by linarith only [h']
    linarith only [h₁,hh,h',hu',mul_nonneg
      (mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hu')) h₂]

def cap (k : ℕ) : ℝ := if k = 1 then 1.014 else if k = 2 then 0.28012 else 0.11990

private lemma power_support {k : ℕ} (hl : 2 ≤ k) (hu : k ≤ 3) :
    ∃ c : ℝ, 0 ≤ c ∧
      1.0000002 ^ 2 * (4 * (c * 5.998)) + 0.000009 ≤ cap k ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 4 → spinLevel 1 (endpoint * x) ^ (2 * k) ≤ c * x ^ 2 := by
  have step (x : ℝ) (hx : 0 ≤ x) (hh : x ≤ 4) :
      spinLevel 1 (endpoint*x) ^ 4 ≤ (0.221 * endpoint)^2 * x^2 ∧
      spinLevel 1 (endpoint*x) ^ 2 ≤ 0.428 := by
    have ht : (0 : ℝ) ≤ endpoint := by norm_num [endpoint]
    have ha := mul_nonneg ht hx
    have hb : endpoint * x ≤ 4 * endpoint := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hh ht
    have h₂ := (level_four_second_le ha (hb.trans (by norm_num [endpoint]))).1
    refine ⟨?_,(pow_le_pow_left₀ (spinLevel_one_nonneg ha) (le_of_abs_le h₂) 2).trans
      (by norm_num)⟩
    have hc := pow_le_pow_left₀ (sq_nonneg _) (tilt ha hb) 2
    rw [← pow_mul,← mul_assoc,mul_pow] at hc
    exact hc
  interval_cases k
  · refine ⟨(0.221 * endpoint)^2,sq_nonneg _,by norm_num [cap,endpoint],?_⟩
    exact fun x h u ↦ (step x h u).1
  · refine ⟨(0.221 * endpoint)^2 * 0.428,by positivity,by norm_num [cap,endpoint],?_⟩
    intro x h u
    obtain ⟨hp,hq⟩ := step x h u
    rw [show 2 * 3 = 4 + 2 by rfl,pow_add]
    exact (mul_le_mul hp hq (sq_nonneg _) (by positivity)).trans (le_of_eq (by ring))

set_option maxHeartbeats 1800000 in
-- Allow the kernel to evaluate the translated supports and moment identities.
theorem free_product (T : Finset E) (hl : 2 ≤ T.card) (hu : T.card ≤ 3) :
    ∃ u : ℝ, 0 ≤ u ∧ 1.0000002 ^ 2 * (4 * u) + 0.000009 ≤ cap T.card ∧
      (∫ V, (∏ e ∈ T, linkLev endpoint e V)^2 * expSpatial V ∂μ₃) ≤ u * Z₀ := by
  obtain ⟨c,hc,hcap,h⟩ := power_support hl hu
  refine ⟨c*5.998, by positivity,hcap,?_⟩
  have hn : 0 < (T.card : ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  have ht : (0 : ℝ) ≤ endpoint := by norm_num [endpoint]
  have hs (e : E) := cInt μ₃ (((continuous_stapleSize e).pow 2).mul sp_ct.2)
  have he : ∀ V : Ω, (∏ e ∈ T, linkLev endpoint e V)^2 * expSpatial V ≤
      (T.card : ℝ)⁻¹ * (c * ∑ e ∈ T, stapleSize e V ^ 2 * expSpatial V) := by
    intro V
    rw [← Finset.prod_pow]
    have h₁ := prod_le_inv_card_mul_sum_pow T (Finset.card_pos.mp (by omega))
      (fun e ↦ linkLev endpoint e V ^ 2) fun e _ ↦ sq_nonneg _
    have h₂ : ∀ e ∈ T, (linkLev endpoint e V ^ 2) ^ T.card ≤ c * stapleSize e V ^ 2 :=
      fun e _ ↦ by rw [← pow_mul]; exact h _ (stapleSize_nonneg e V) (stapleSize_le_four even4 e V)
    refine (mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum h₂) (inv_nonneg.mpr hn.le))) (positive_exp V).le).trans ?_
    rw [← Finset.mul_sum,mul_assoc,mul_assoc c,Finset.sum_mul]
  have hlc := (continuous_finsetProd T fun e _ ↦ continuous_linkLev even4 ht e).pow 2
  refine (integral_mono (cInt μ₃ (hlc.mul sp_ct.2))
    (((integrable_finsetSum T fun e _ ↦ hs e).const_mul c).const_mul _)
    he).trans ?_
  rw [integral_const_mul,integral_const_mul,integral_finsetSum _ (fun e _ ↦ hs e)]
  have hh := Finset.sum_le_sum (s := T) fun e _ ↦ staple_second e
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  rw [inv_mul_le_iff₀ hn]
  exact (mul_le_mul_of_nonneg_left hh hc).trans (le_of_eq (by ring))

theorem walk_price (g : List (E × Bool)) (hg : (g.map Prod.fst).Nodup)
    (T : Finset E) (hl : 1 ≤ T.card) (hu : T.card ≤ 3) (hsep : MutuallyFree T)
    (hmem : ∀ e ∈ T, e ∈ g.map Prod.fst) :
    sliceVariance (condList SU2Group endpointPlane T.toList
      (fun U ↦ χ (walkVal g U))) ≤ cap T.card := by
  by_cases h : T.card = 1
  · simpa only [cap,StarEnergy.cap,h,ite_true] using StarEnergy.walk_price g hg T hl hu hsep hmem
  obtain ⟨u,hu',hπ,h'⟩ := free_product T (by omega) hu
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
end Aperanton.WilsonHaarContraction4D.HingeEnergy
