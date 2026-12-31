/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheOrderedMultiplicityOfTwoOverlappingWilsonStripsAtOneSharedLink4D

/-!
# A shared fourth read under the unshifted Wilson density

The fourth link can occur in both observables. Integrate the square of the
signed conditional mean at this link, leaving the opposite observable out
of that integration. The shorter face remains in the covariance.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
open MeasureTheory

namespace Aperanton.WilsonHaarContraction4D.Uneven
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.EndpointCycles
open Aperanton.WilsonHaarContraction4D.HeldDifference
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf mem_othersOf)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar)
open Aperanton.SomeLinksOfASquare4D (someLinks)
open Aperanton.SharpCovarianceOfTwoSquares4D (FarFromSome)
open private plane_ct plane_pos fluctuation_cost from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private ct_shorter ct_remainder from
  Aperanton.TheSignedDifferenceOfTheThreeNewSidesFromTheHeldWilsonBond4D
local notation "χ" => charPlaq SU2Group su2FundRep
open private cInt sp_ct expSpatial compare_sp from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "E" => Link3D Λ
local notation "P" => Plaquette3D Λ
open Aperanton.SixLinksRoundTwoSquares4D
  (sixWalk walkVal_sixWalk nodup_someLinks sideWalk walkVal_sideWalk sideMember_congr)
open Aperanton.LevelOfTheThreeSidesOfASquare4D
  (sideMember continuous_sideMember chi_hol_update)
open Aperanton.SomeLinksOfASquare4D (tupOf mem_someLinks)
open Aperanton.WalkRoundTwoSquares4D
  (sideOrder sideOrder_props chained_sixWalk nodup_map_fst_sixWalk length_sixWalk map_fst_sideWalk)
open Aperanton.ChoiceWithASectorOfRankOne4D (prod_eq_pow_length_of_nodup
  walkChoice walkChoice_val_of_mem walkChoice_val_of_not_mem)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal dirVal)
open Aperanton.SectorOfAClosedWalkOfAnyLength4D (sector_closed_walk)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D (linkArg)
open Aperanton.PairsOfTwoPlanes4D
open private oneSpin scalar_eigen from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.SeparatedDifference (fourth_energy response)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.LayerReflectionForm4D (continuous_wilsonP)
open Aperanton.SquareOfTheSlice4D
  (condList continuous_condList integral_condList condList_update_of_mem)
open Aperanton.ThreeSidesOfASquareAgainstEveryMember4D (hol_eq_word4_tupOf)
open Aperanton.RunsOfAWalk4D (Apart condList_update_of_apart)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (sqChar continuous_sqChar)
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D (su2_integral_square_moments_le_second)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaquetteHolonomy3D_update_of_forall_ne)
open private exposed average_line line_ct from
  Aperanton.APrivateLinkVarianceFloorForTheSignedWilsonExchangeRows4D
open private positive_exp from Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D
open private replace_mean swap from
  Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D
open private transport transport_read even4 add_back integral_add_back from
  Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D
open private fluctuation fluctuation_ct feature_price cell_price from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
noncomputable section
local notation "W₀" => wilsonP χ (endpoint : ℝ)


open Aperanton.WilsonHaarContraction4D.TwoReturns
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D (linkLev)
open Aperanton.SomeLinksOfASquare4D (word4 word4_update1)
open Aperanton.LevelOfSU2Rises4D (tiltZ)
open Aperanton.LevelOfTheThreeSidesOfASquare4D (chi_word4_update)
open Aperanton.SU2HotWitness (charPlaq_eq)
open Aperanton.SpinsOfSU2OnTheLattice4D Aperanton.BallotMomentsOfSU2
open Aperanton.SquareMeanOfSU2OnTheSlice4D (ballot_tab)
open Aperanton.SquareOfTheSlice4D (listInt listInt_const_mul listInt_add listInt_pos)
open Aperanton.Su2OneLinkSharpRow4D (pr pr_rho pr_sub pr_smul qShape_sub
  qShape_smul qShape_rho exists_polar)
open private more_ballot edge read_held line from
  Aperanton.APrivateLinkVarianceFloorForTheSignedWilsonExchangeRows4D
open private residual exp_ct two_reads sup_residual from
  Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D
open private transfer_bound from
  Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D
open private face_second fixed_transport before last_link returned response_ct
  predicted_ct returned_ct partial_apart held_mean fixed_reads update face_limit
  restore_line both_signs from Aperanton.TwoSeparatedFourthLinksOnTheOverlappingSixStepWilsonRows4D
open private fluctuation_pair from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D

set_option maxHeartbeats 2000000 in
-- Compare the two finite series term by term before paying the two remainders.
theorem adjoint (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 2) :
    3 * |spinLevel 2 t| ≤ 0.0003 + t * spinLevel 1 t := by
  have hp : tiltPoly 17 2 t ≤ t / 2 * tiltPoly 17 1 t := by
    norm_num [tiltPoly,Finset.sum_range_succ,ballot_tab,more_ballot,Nat.factorial]
    apply sub_nonneg.mp
    ring_nf
    positivity
  have h₁ := (abs_le.mp (edge t ht hu 1)).1
  have h₂ := abs_le.mp (edge t ht hu 2)
  have ha : |tiltB 2 t| ≤ 0.0003 + t / 2 * tiltB 1 t := by
    apply abs_le.mpr
    constructor <;> linarith only [hp,hu,h₂,tiltPoly_nonneg 17 2 ht,
      mul_le_mul_of_nonneg_left h₁ ht]
  have hz := lt_of_lt_of_le zero_lt_one (one_le_tiltZ t)
  rw [spinLevel_eq,spinLevel_eq,abs_div,abs_of_pos (by positivity :
    0 < (((2:ℕ) : ℝ) + 1) * tiltZ χ t)]
  push_cast
  field_simp
  linarith only [ha,one_le_tiltZ t]

-- Polarize the signed difference itself. The extremizing update is taken
-- only after the three-link law has been shown to be fixed at that update.
private theorem signed_read (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y) (e : E)
    (hfar : FarFromSome p (othersOf i) e) (ho : readsOnce e y) (V : Ω) :
    ∃ (r : ℝ) (X : Fin 4 → SU2Group), 0 ≤ r ∧ r ≤ 0.204 ∧
      ∀ x, residual p i y (Function.update V e x) =
        r * χ (word4 (Function.update X 1 x)) := by
  obtain ⟨a,X,Y,j,k,h⟩ := two_reads p i hy e hfar ho V
  obtain ⟨r,u,hr,_,hu⟩ := exists_polar (qShape_sub
    (qShape_smul (qShape_rho (sideMember X j)) a)
    (qShape_smul (qShape_rho (sideMember Y k)) 0.2))
  have he (x : SU2Group) :
      residual p i y (Function.update V e x) = r * χ (u * x) := by
    have hm := congrArg (fun M ↦ pr M x) hu
    simp only [pr_sub,pr_smul,pr_rho] at hm
    rw [h,chi_word4_update,chi_word4_update]
    exact hm
  have hb := sup_residual p i hy (Function.update V e u⁻¹)
  rw [he,mul_inv_cancel,show χ (1 : SU2Group) = 2 by rw [charPlaq_eq]; simp] at hb
  refine ⟨r,![u,1,1,1],hr,by linarith only [le_abs_self (r * 2),hb],fun x ↦ ?_⟩
  rw [he]
  simp [word4_update1]

set_option maxHeartbeats 1600000 in
-- The conditional mass Z occurs on both sides of the spin-two identity.
private lemma one_square (e : E) (V : Ω) {b : Ω → ℝ} (hb : Continuous b)
    {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 0.204) (X : Fin 4 → SU2Group) (i : Fin 4)
    (h : ∀ x, b (Function.update V e x) = a * χ (word4 (Function.update X i x))) :
    condList SU2Group W₀ [e] (fun U ↦ b U ^ 2) V + 0.083232 * line e V ≤
      0.111544 := by
  obtain ⟨t,u,ht,ht',htv,he⟩ := read_held e V X i
  let S := word4 (Function.update X i u)
  let k := spinLevel 2 t * spinChar 2 S
  have hk : k ≤ 3 * |spinLevel 2 t| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_spinChar_le 2 S).trans (by norm_num)) (abs_nonneg _)
  let Z := listInt SU2Group [e] expSpatial V
  have hz : 0 < Z := listInt_pos SU2Group [e] sp_ct.2 positive_exp V
  let L (U : Ω) := b U ^ 2 * expSpatial U
  have hsq (g : SU2Group) : spinChar 2 g = χ g ^ 2 - 1 := by
    simpa only [Nat.zero_add,spinChar_one,spinChar_zero,sq] using spinChar_add_two 0 g
  have hid : listInt SU2Group [e] L V + -(a^2) * Z = a^2 * (Z * k) := by
    unfold Z k S
    have hL : Continuous L := (hb.pow 2).mul sp_ct.2
    have hE : Continuous (fun X ↦ -(a^2) * expSpatial X) := continuous_const.mul sp_ct.2
    rw [← listInt_const_mul,← listInt_add SU2Group [e] hL hE,← he 2,← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by
      change L (Function.update V e x) + -(a^2) * expSpatial (Function.update V e x) = _
      simp only [L,h,hsq]
      ring
  have hline : line e V = 0.84 - 0.5 * (t * spinLevel 1 t) := by
    rw [htv,line,linkLev]
    ring
  have hupp : a^2 * k + a^2 + 0.083232 * line e V ≤ 0.111544 := by
    have hj := pow_le_pow_left₀ ha hu 2
    rw [hline]
    linarith only [hj,mul_le_mul_of_nonneg_left hk (sq_nonneg a),
      mul_le_mul_of_nonneg_right hj (abs_nonneg (spinLevel 2 t)),adjoint t ht ht']
  change listInt SU2Group [e] L V / Z + _ ≤ _
  rw [← le_sub_iff_add_le,div_le_iff₀ hz]
  linarith only [hid,mul_le_mul_of_nonneg_right hupp hz.le]

set_option maxHeartbeats 1500000 in
-- The other observable need not be fixed when e is updated.
private theorem integrated (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y) (hc : Continuous y)
    (hg : Continuous (completion p i y)) (e : E)
    (hfar : FarFromSome p (othersOf i) e) (ho : readsOnce e y) :
    (∫ U, residual p i y U ^ 2 * expSpatial U ∂μ₃) ≤
      0.067484 * ∫ U, expSpatial U ∂μ₃ := by
  let b := residual p i y
  let g := condList SU2Group W₀ [e] (fun U ↦ b U ^ 2)
  have hb : Continuous b := exp_ct p i hc hg
  have hw := continuous_wilsonP (continuous_charPlaq SU2Group su2FundRep) (endpoint : ℝ)
  have hp : ∀ s x, 0 < W₀ s x := fun _ _ ↦ Real.exp_pos _
  have h₁ := integral_condList SU2Group hw hp [e] (hb.pow 2)
    (show Continuous (fun _ : Ω ↦ (1 : ℝ)) from continuous_const) (fun _ _ _ _ ↦ rfl)
  simp only [mul_one] at h₁
  have h₂ : (∫ U, b U ^ 2 * expSpatial U ∂μ₃) =
      ∫ U, g U * expSpatial U ∂μ₃ := h₁
  have hg' : Continuous g := continuous_condList SU2Group hw hp [e] (hb.pow 2)
  have h₃ : (∫ U, g U * expSpatial U ∂μ₃) +
      0.083232 * (∫ U, line e U * expSpatial U ∂μ₃) ≤
      0.111544 * ∫ U, expSpatial U ∂μ₃ := by
    have hj := (cInt μ₃ ((line_ct e).mul sp_ct.2)).const_mul (0.083232:ℝ)
    rw [← integral_const_mul,← integral_const_mul]
    erw [← integral_add (cInt μ₃ (hg'.mul sp_ct.2)) hj]
    refine integral_mono ((cInt μ₃ (hg'.mul sp_ct.2)).add hj)
      ((cInt μ₃ sp_ct.2).const_mul _) fun V ↦ ?_
    obtain ⟨a,X,ha,hu,h⟩ := signed_read p i hy e hfar ho V
    change g V * expSpatial V + 0.083232 * (line e V * expSpatial V) ≤ _
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (one_square e V hb ha hu X 1 h) (positive_exp V).le
  have hz : 0 ≤ ∫ U, expSpatial U ∂μ₃ := integral_nonneg fun V ↦ (positive_exp V).le
  change (∫ U, b U ^ 2 * expSpatial U ∂μ₃) ≤ _
  linarith only [h₂,h₃,average_line e,hz]

theorem triple_variance (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y) (hc : Continuous y)
    (hg : Continuous (completion p i y)) (e : E)
    (hfar : FarFromSome p (othersOf i) e) (ho : readsOnce e y) :
    sliceVariance (remainder p i y) ≤ 0.067494 := by
  have h (U : Ω) : |residual p i y U| ≤ 2 ∧
      |remainder p i y U - residual p i y U| ≤ 0.000002208 := by
    refine ⟨(sup_residual p i hy U).trans (by norm_num),?_⟩
    change |(condList SU2Group endpointPlane (someLinks p (othersOf i)) (completion p i y) U -
      0.2 * shorter p i y U) -
      (condList SU2Group W₀ (someLinks p (othersOf i)) (completion p i y) U -
      0.2 * shorter p i y U)| ≤ _
    rw [sub_sub_sub_cancel_right]
    exact (completion_transfer p i hy hg U).2.trans (by norm_num)
  exact (transfer_bound (by norm_num : (0:ℝ) ≤ 0.067484) (exp_ct p i hc hg)
    (ct_remainder p i hc hg) h (integrated p i hy hc hg e hfar ho)).trans (by norm_num)


def three (a : Pack) := someLinks a.p (othersOf a.i)

def free (a b : Pack) : Prop :=
  ∀ e ∈ three a, ∀ k, plaqLinks3D b.p k ≠ e ∧ plaqLinks3D b.q k ≠ e

private def raw (a : Pack) := remainder a.p a.i (transport a.q a.j)

private lemma raw_ct (a : Pack) : Continuous (raw a) :=
  ct_remainder a.p a.i (continuous_sideMember a.q a.j).inv (realize a).1

private lemma raw_energy (a : Pack) : sliceVariance (raw a) ≤ 0.067494 :=
  triple_variance _ _ (fixed_transport a) (continuous_sideMember a.q a.j).inv
    (realize a).1 _ a.far (transport_read a.q a.side)

private lemma square_cap (q : P) : sliceVariance (sqChar q) ≤ 0.98 := by
  have h₁ : 0.47053 ≤ ∫ U, density U * sqChar q U ∂μ₃ := by
    simp only [density,div_mul_eq_mul_div,integral_div]
    exact (le_div_iff₀ common_probability.1).mpr
      ((mul_le_mul_of_nonneg_right isolated_floor common_probability.1.le).trans (square_lower q))
  have h₂ : sliceVariance (sqChar q) ≤ 0.98 := by
    unfold sliceVariance
    linarith only [face_second q,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.47053) h₁ 2]
  exact h₂

private lemma three_fixed {a b : Pack} (h : free a b) :
    held (three a) (observable b) ∧ held (three a) (sqChar b.q) := by
  constructor
  · intro e he V x
    have hy : transport b.q b.j (Function.update V e x) = transport b.q b.j V := by
      apply congrArg Inv.inv
      apply sideMember_congr
      intro k _
      exact Function.update_of_ne (h e he k).2 x V
    unfold observable completion sqChar
    rw [hy, Function.update_comm (h e he b.i).1.symm,
      plaquetteHolonomy3D_update_of_forall_ne _ _ _ _ (fun k ↦ (h e he k).1)]
  intro e he V x
  unfold sqChar
  rw [plaquetteHolonomy3D_update_of_forall_ne _ _ _ _ (fun k ↦ (h e he k).2)]

private lemma back (a : Pack) {f : Ω → ℝ} (hf : Continuous f) (h : held (three a) f) :
    (∫ X, source f X * observable a X ∂μ₃) =
      ∫ X, source f X * add_back (raw a) (sqChar a.q) X ∂μ₃ := by
  have hc : Continuous (transport a.q a.j) := (continuous_sideMember a.q a.j).inv
  have he := covariance_difference a.p a.i hc (realize a).1 hf h
  rw [(realize a).2.1] at he
  rw [integral_add_back (raw_ct a) (continuous_sqChar a.q) hf]
  exact sub_eq_iff_eq_add.mp he

private lemma held_return {a b : Pack} (h : free a b) (ha : Apart (TwoReturns.links b) (three a)) :
    held (three a) (returned b) := by
  obtain ⟨hx,hq⟩ := three_fixed h
  have ht := held_mean (partial_apart ha (before b)) hx
  have hk : held (three a) (remainder b.p b.i (transport b.q b.j)) := by
    intro e he V x
    unfold remainder
    rw [(realize b).2.1,hq e he V x]
    exact congrArg (fun z ↦ z - 0.2 * sqChar b.q V) (ht e he V x)
  have hr := held_mean (partial_apart ha (last_link b)) hk
  have hd := held_mean (partial_apart ha (last_link b)) hq
  intro e he V x
  exact congrArg₂ (fun z w : ℝ ↦ z + 0.2 * w) (hr e he V x) (hd e he V x)

private lemma rescale (x y u v : ℝ) :
    |(x + 0.2*u)*(y + 0.2*v) - (1/25 + 1/28 - 1/128)*(u*v)| ≤
      ((0.78*100/121)*(x*x) + (0.78*121/100)*(y*y)) +
        ((39/1792*100/121)*(u*u) + (39/1792*121/100)*(v*v)) := by
  have h := both_signs (10*x/11) (11*y/10) (10*u/11) (11*v/10)
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h]

set_option maxHeartbeats 2300000 in
-- Apply both quadratic signs pointwise, and then subtract the signed covariance.
private lemma asymmetric {b d f g : Ω → ℝ}
    (hb : Continuous b) (hd : Continuous d) (hf : Continuous f) (hg : Continuous g)
    (hx : sliceVariance b ≤ 0.067494) (hy : sliceVariance f ≤ 0.051715)
    (hu : sliceVariance d ≤ 0.98) (hv : sliceVariance g ≤ 0.451)
    (hk : |∫ X, source d X * g X ∂μ₃| ≤ 0.339) :
    |∫ X, source (add_back b d) X * add_back f g X ∂μ₃| ≤ 0.14484 := by
  let α : ℝ := 1/25 + 1/28 - 1/128
  let β : ℝ := 39/1792
  have h₁ := fluctuation_ct hb
  have h₂ := fluctuation_ct hf
  have h₃ := fluctuation_ct hd
  have h₄ := fluctuation_ct hg
  have c₁ : Continuous (add_back b d) := hb.add (continuous_const.mul hd)
  have c₂ : Continuous (add_back f g) := hf.add (continuous_const.mul hg)
  have h₅ := fluctuation_ct c₁
  have h₆ := fluctuation_ct c₂
  have hi := cInt μ₃ (h₅.mul h₆)
  have hj := cInt μ₃ (h₃.mul h₄)
  have hxx := cInt μ₃ (h₁.mul h₁)
  have hyy := cInt μ₃ (h₂.mul h₂)
  have huu := cInt μ₃ (h₃.mul h₃)
  have hvv := cInt μ₃ (h₄.mul h₄)
  have bound : |(∫ X, source (add_back b d) X * add_back f g X ∂μ₃) -
      α * ∫ X, source d X * g X ∂μ₃| ≤
      ((0.78*100/121)*sliceVariance b + (0.78*121/100)*sliceVariance f) +
        ((β*100/121)*sliceVariance d + (β*121/100)*sliceVariance g) := by
    rw [← fluctuation_pair c₁ c₂,← fluctuation_pair hd hg,
      ← fluctuation_cost hb,← fluctuation_cost hf,← fluctuation_cost hd,← fluctuation_cost hg,
      ← integral_const_mul]
    erw [← integral_sub hi (hj.const_mul α)]
    have xx := hxx.const_mul (0.78*100/121:ℝ)
    have yy := hyy.const_mul (0.78*121/100:ℝ)
    have uu := huu.const_mul (β*100/121)
    have vv := hvv.const_mul (β*121/100)
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul]
    erw [← integral_add xx yy,← integral_add uu vv,← integral_add (xx.add yy) (uu.add vv)]
    refine (abs_integral_le_integral_abs).trans (integral_mono (hi.sub (hj.const_mul α)).abs
      ((xx.add yy).add (uu.add vv)) fun X ↦ ?_)
    simp only [Pi.mul_apply,Pi.add_apply,restore_line hb hd,restore_line hf hg]
    exact rescale _ _ _ _
  unfold α β at bound
  rw [abs_le] at bound hk ⊢
  constructor <;> linarith only [bound,hk,hx,hy,hu,hv]

/-- The right walk gets a fourth update, and the left retains the actual
shared field at its fourth link. No condition holds the right walk fixed there. -/
theorem asymmetric_covariance {a b : Pack} (ha : free a b) (hb : avoids b a)
    (h : Apart (three a) (TwoReturns.links b)) :
    |∫ X, source (observable a) X * observable b X ∂μ₃| ≤ 0.14484 := by
  have ha' : Continuous (add_back (raw a) (sqChar a.q)) :=
    (raw_ct a).add (continuous_const.mul (continuous_sqChar a.q))
  rw [update b (realize a).1 (fixed_reads hb).1,swap (realize a).1 (returned_ct b),
    back a (returned_ct b) (held_return ha h.symm),swap (returned_ct b) ha']
  have he : held [plaqLinks3D b.q b.l] (sqChar a.q) :=
    fun e he ↦ (fixed_reads hb).2 e (last_link b e he)
  have hr : sliceVariance (response b.p b.i (plaqLinks3D b.q b.l) (transport b.q b.j)) ≤
      0.051715 := fourth_energy _ _ (fixed_transport b) (continuous_sideMember b.q b.j).inv
        (realize b).1 _ b.far (transport_read b.q b.side)
  have hne : b.q ≠ a.q := by
    intro hh
    exact (hb _ (last_link b _ (List.mem_singleton_self _)) b.l).2 (by rw [hh])
  refine asymmetric (raw_ct a) (continuous_sqChar a.q) (response_ct b) (predicted_ct b.q b.l)
    (raw_energy a) hr (square_cap a.q) (predicted_variance b.q b.l) ?_
  have ht := face_limit hne
  rw [replace_mean _ (continuous_sqChar b.q) (continuous_sqChar a.q) he] at ht
  exact ht

theorem cell_limit {a b : Pack} (ha : free a b) (hb : avoids b a)
    (h : Apart (three a) (TwoReturns.links b)) :
    actualCell (index a) (index b) ≤ 0.23527 ^ 12 * 0.14484 ^ 2 := by
  rw [exact_cell]
  have hw := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 0.23526).trans
    fundamental_window.1) fundamental_window.2 12
  have hc := pow_le_pow_left₀ (abs_nonneg _) (asymmetric_covariance ha hb h) 2
  rw [sq_abs] at hc
  exact mul_le_mul hw hc (sq_nonneg _) (by positivity)

private def plain (a : Pack) := add_back (raw a) (sqChar a.q)

private lemma plain_ct (a : Pack) : Continuous (plain a) :=
  (raw_ct a).add (continuous_const.mul (continuous_sqChar a.q))

private lemma fixed_plain {a b : Pack} (h : free a b) (ha : Apart (three b) (three a)) :
    held (three a) (plain b) := by
  have ht := held_mean ha (three_fixed h).1
  intro e he U x
  have hl : plain b = condList SU2Group endpointPlane (three b) (observable b) := by
    funext V
    unfold plain add_back raw remainder
    rw [(realize b).2.1,sub_add_cancel]
    rfl
  rw [hl]
  exact ht e he U x

set_option maxHeartbeats 2300000 in
-- Apply both quadratic signs pointwise, and then subtract the signed covariance.
private lemma symmetric_price {b d f g : Ω → ℝ}
    (hb : Continuous b) (hd : Continuous d) (hf : Continuous f) (hg : Continuous g)
    (hx : sliceVariance b ≤ 0.067494) (hy : sliceVariance f ≤ 0.067494)
    (hu : sliceVariance d ≤ 0.98) (hv : sliceVariance g ≤ 0.98)
    {c : ℝ} (hk : |∫ X, source d X * g X ∂μ₃| ≤ c) :
    |∫ X, source (add_back b d) X * add_back f g X ∂μ₃| ≤ 0.14795 + (1/25 + 1/28 - 1/128) * c := by
  let α : ℝ := 1/25 + 1/28 - 1/128
  let β : ℝ := 39/1792
  have h₁ := fluctuation_ct hb
  have h₂ := fluctuation_ct hf
  have h₃ := fluctuation_ct hd
  have h₄ := fluctuation_ct hg
  have c₁ : Continuous (add_back b d) := hb.add (continuous_const.mul hd)
  have c₂ : Continuous (add_back f g) := hf.add (continuous_const.mul hg)
  have h₅ := fluctuation_ct c₁
  have h₆ := fluctuation_ct c₂
  have hi := cInt μ₃ (h₅.mul h₆)
  have hj := cInt μ₃ (h₃.mul h₄)
  have hxx := cInt μ₃ (h₁.mul h₁)
  have hyy := cInt μ₃ (h₂.mul h₂)
  have huu := cInt μ₃ (h₃.mul h₃)
  have hvv := cInt μ₃ (h₄.mul h₄)
  have bound : |(∫ X, source (add_back b d) X * add_back f g X ∂μ₃) -
      α * ∫ X, source d X * g X ∂μ₃| ≤
      0.78 * (sliceVariance b + sliceVariance f) + β * (sliceVariance d + sliceVariance g) := by
    rw [← fluctuation_pair c₁ c₂,← fluctuation_pair hd hg,
      ← fluctuation_cost hb,← fluctuation_cost hf,← fluctuation_cost hd,← fluctuation_cost hg,
      ← integral_const_mul]
    erw [← integral_sub hi (hj.const_mul α),← integral_add hxx hyy,← integral_add huu hvv]
    rw [← integral_const_mul,← integral_const_mul]
    erw [← integral_add ((hxx.add hyy).const_mul (0.78:ℝ)) ((huu.add hvv).const_mul β)]
    refine (abs_integral_le_integral_abs).trans (integral_mono (hi.sub (hj.const_mul α)).abs
      (((hxx.add hyy).const_mul _).add ((huu.add hvv).const_mul _)) fun X ↦ ?_)
    simp only [Pi.mul_apply,Pi.add_apply,restore_line hb hd,restore_line hf hg]
    exact both_signs _ _ _ _
  unfold α β at bound
  rw [abs_le] at bound hk ⊢
  constructor <;> linarith only [bound,hk,hx,hy,hu,hv]


private theorem both_plain {a b : Pack} (ha : free a b) (hb : free b a)
    (h : Apart (three a) (three b)) {c : ℝ}
    (hc : |∫ X, source (sqChar b.q) X * sqChar a.q X ∂μ₃| ≤ c) :
    |∫ X, source (observable a) X * observable b X ∂μ₃| ≤
      0.14795 + (1/25 + 1/28 - 1/128) * c := by
  erw [back b (realize a).1 (three_fixed hb).1,swap (realize a).1 (plain_ct b),
    back a (plain_ct b) (fixed_plain ha h.symm)]
  exact symmetric_price (raw_ct b) (continuous_sqChar b.q) (raw_ct a) (continuous_sqChar a.q)
    (raw_energy b) (raw_energy a) (square_cap b.q) (square_cap a.q) hc

theorem different {a b : Pack} (ha : free a b) (hb : free b a)
    (h : Apart (three a) (three b)) (hn : a.q ≠ b.q) :
    |∫ X, source (observable a) X * observable b X ∂μ₃| ≤ 0.17098 :=
  (both_plain ha hb h (face_limit hn)).trans (by norm_num)

theorem coincident {a b : Pack} (ha : free a b) (hb : free b a)
    (h : Apart (three a) (three b)) :
    |∫ X, source (observable a) X * observable b X ∂μ₃| ≤ 0.21451 := by
  have hv (q : P) : 0 ≤ sliceVariance (sqChar q) := by
    rw [← fluctuation_cost (continuous_sqChar q)]
    exact integral_nonneg fun _ ↦ mul_self_nonneg _
  have hk : |∫ X, source (sqChar b.q) X * sqChar a.q X ∂μ₃| ≤ 0.98 :=
    abs_le_of_sq_le_sq ((signed_spatial_cauchy (continuous_sqChar _) (continuous_sqChar _)).trans
      ((mul_le_mul (square_cap b.q) (square_cap a.q) (hv _) (by norm_num)).trans (by norm_num)))
        (by norm_num)
  exact (both_plain ha hb h hk).trans (by norm_num)

end
end Aperanton.WilsonHaarContraction4D.Uneven
