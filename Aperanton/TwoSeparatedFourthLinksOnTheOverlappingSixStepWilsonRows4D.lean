/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheTwoFaceDiagonalAndItsActualMeanInTheUnshiftedWilsonSquare4D
import Aperanton.APrivateLinkVarianceFloorForTheSignedWilsonExchangeRows4D

/-!
# Two refreshed triples on intersecting Wilson walks

Keep the shorter face at the same fourth link as the residual. Only the
four refreshed links of each walk need avoid the other pair of faces.
The common spatial law still couples the two outer means.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option Elab.async false
open MeasureTheory

namespace Aperanton.WilsonHaarContraction4D.TwoReturns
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

set_option maxHeartbeats 1600000 in
-- Integrate the original face at its actual site, including inverse readings.
private lemma prediction (q : P) (l : Fin 4) {g : Ω → ℝ} (hg : Continuous g)
    (hfix : ∀ V x, g (Function.update V (plaqLinks3D q l) x) = g V) :
    0.529 ≤ ∫ U, density U * (sqChar q U - g U)^2 ∂μ₃ := by
  let e := plaqLinks3D q l
  let f := fun U ↦ sqChar q U - g U
  have hf : Continuous f := (continuous_sqChar q).sub hg
  have hc : Continuous (fun U ↦ f U ^ 2) := hf.pow 2
  let Z := ∫ U, expSpatial U ∂μ₃
  have hz : 0 ≤ Z := integral_nonneg fun U ↦ (positive_exp U).le
  have h₁ : sliceTotal ≤ 1.0000002 * Z := by
    unfold sliceTotal Z
    rw [← integral_const_mul]
    exact integral_mono (cInt _ sp_ct.1) (cInt _ (continuous_const.mul sp_ct.2))
      fun X ↦ (compare_sp X).2.1
  have h₂ : 0.52938 * Z ≤ ∫ U, f U ^ 2 * expSpatial U ∂μ₃ := by
    have hw := continuous_wilsonP (continuous_charPlaq SU2Group su2FundRep) (endpoint : ℝ)
    have hp : ∀ p x, 0 < W₀ p x := fun _ _ ↦ Real.exp_pos _
    have h := integral_condList SU2Group hw hp [e] hc
      (show Continuous (fun _ : Ω ↦ (1 : ℝ)) from continuous_const) (fun _ _ _ _ ↦ rfl)
    simp only [mul_one] at h
    refine (average_line e).trans (?_ : _ ≤ ∫ U, f U ^ 2 * expSpatial U ∂μ₃)
    refine le_trans ?_ h.symm.le
    refine integral_mono (cInt _ ((line_ct e).mul sp_ct.2)) (cInt _
      ((continuous_condList SU2Group hw hp [e] hc).mul sp_ct.2)) fun V ↦ ?_
    apply mul_le_mul_of_nonneg_right _ (positive_exp V).le
    refine exposed e V hf (g V) (tupOf q V) l fun x ↦ ?_
    simp only [e,f,hfix,sqChar,hol_eq_word4_tupOf even4,tupOf_update_link even4]
  have h₃ : (∫ U, f U ^ 2 * expSpatial U ∂μ₃) ≤
      1.0000002 * (∫ U, spatial U * f U ^ 2 ∂μ₃) := by
    rw [← integral_const_mul]
    refine integral_mono (cInt _ (hc.mul sp_ct.2))
      (cInt _ (continuous_const.mul (sp_ct.1.mul hc))) fun X ↦ ?_
    rw [← mul_assoc, mul_comm (f X ^ 2)]
    exact mul_le_mul_of_nonneg_right (compare_sp X).2.2 (sq_nonneg _)
  change 0.529 ≤ ∫ U, density U * f U ^ 2 ∂μ₃
  simp only [density,div_mul_eq_mul_div,integral_div]
  refine (le_div_iff₀ (show 0 < sliceTotal from common_probability.1)).mpr ?_
  unfold sliceTotal at h₁ ⊢
  linarith only [h₁,h₂,h₃,hz]

set_option maxHeartbeats 1800000 in
-- Upper second moment and lower first moment use the same slice normalizer.
private lemma face_second (q : P) :
    (∫ X, density X * sqChar q X ^ 2 ∂μ₃) ≤ 1.0000002^2 * 1.2011 := by
  have he : ∀ i, 2 ∣ Λ i := fun _ ↦ by norm_num
  have hm : ∀ i, 3 ≤ Λ i := fun _ ↦ by norm_num
  have hl : (48890 / 100000 : ℝ) ≤ endpoint := by norm_num [endpoint]
  have hu : (endpoint : ℝ) ≤ 48892 / 100000 := by norm_num [endpoint]
  have hqf := (su2_integral_square_moments_le_second he hm hl hu q
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)).2.2.2
  simp only [mul_one,one_mul] at hqf
  rw [show (12011 / 10000 : ℝ) = 1.2011 by norm_num] at hqf
  have hf := continuous_sqChar q
  have hb : 0 ≤ (1.2011 : ℝ) := by norm_num
  have h₁ : (∫ V, expSpatial V ∂μ₃) ≤ 1.0000002 * sliceTotal := by
    unfold sliceTotal
    rw [← integral_const_mul]
    exact integral_mono (cInt _ sp_ct.2) (cInt _ (continuous_const.mul sp_ct.1))
      fun X ↦ (compare_sp X).2.2
  have h₂ : (∫ V, spatial V * sqChar q V ^ 2 ∂μ₃) ≤ (1.0000002^2 * 1.2011) * sliceTotal := by
    calc
      _ ≤ ∫ V, 1.0000002 * (sqChar q V ^ 2 * expSpatial V) ∂μ₃ := by
        refine integral_mono (cInt _ (sp_ct.1.mul (hf.pow 2)))
          (cInt _ (continuous_const.mul ((hf.pow 2).mul sp_ct.2))) fun X ↦ ?_
        rw [mul_left_comm (1.0000002:ℝ), mul_comm (spatial X)]
        exact mul_le_mul_of_nonneg_left (compare_sp X).2.1 (sq_nonneg _)
      _ ≤ 1.0000002 * (1.2011 * (1.0000002 * sliceTotal)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (hqf.trans (mul_le_mul_of_nonneg_left h₁ hb)) (by norm_num)
      _ = _ := by ring
  simp only [density,div_mul_eq_mul_div,integral_div]
  exact (div_le_iff₀ common_probability.1).mpr h₂

def predicted (q : P) (l : Fin 4) :=
  condList SU2Group endpointPlane [plaqLinks3D q l] (sqChar q)

private lemma predicted_ct (q : P) (l : Fin 4) : Continuous (predicted q l) :=
  continuous_condList SU2Group plane_ct plane_pos _ (continuous_sqChar q)

private lemma line_identity (q : P) (l : Fin 4) {h : Ω → ℝ} (hh : Continuous h)
    (hf : ∀ U x, h (Function.update U (plaqLinks3D q l) x) = h U) :
    (∫ X, density X * sqChar q X * h X ∂μ₃) =
      ∫ X, density X * predicted q l X * h X ∂μ₃ := by
  have eq := integral_condList SU2Group plane_ct plane_pos [plaqLinks3D q l]
    (continuous_sqChar q) hh (by simpa using hf)
  have repr (u : Ω → ℝ) : (∫ X, density X * u X * h X ∂μ₃) =
      (∫ X, u X * h X * spatial X ∂μ₃) / sliceTotal := by
    rw [← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by
      simp only [density,sliceTotal]
      ring)
  rw [repr,repr]
  exact congrArg (fun z : ℝ ↦ z / sliceTotal) eq

set_option maxHeartbeats 1600000 in
-- The orthogonal complement of the best one-link predictor is paid before centering.
theorem predicted_variance (q : P) (l : Fin 4) :
    sliceVariance (predicted q l) ≤ 0.451 := by
  let g := predicted q l
  have hg : Continuous g := predicted_ct q l
  have hf := continuous_sqChar q
  have hh (V x) : g (Function.update V (plaqLinks3D q l) x) = g V :=
    condList_update_of_mem SU2Group endpointPlane _ _ (List.mem_singleton_self _) V x
  have ht : Continuous density := sp_ct.1.div_const _
  have h₁ := line_identity q l (h := fun _ ↦ 1) continuous_const (fun _ _ ↦ rfl)
  simp only [mul_one] at h₁
  have h₂ := line_identity q l hg hh
  have h₃ : 0.47053 ≤ ∫ X, density X * g X ∂μ₃ := by
    rw [show g = predicted q l from rfl,← h₁]
    simp only [density,div_mul_eq_mul_div,integral_div]
    exact (le_div_iff₀ common_probability.1).mpr
      ((mul_le_mul_of_nonneg_right isolated_floor common_probability.1.le).trans (square_lower q))
  have h₄ : (∫ X, density X * (sqChar q X - g X)^2 ∂μ₃) =
      (∫ X, density X * sqChar q X ^ 2 ∂μ₃) - ∫ X, density X * g X ^ 2 ∂μ₃ := by
    have h₅ : (∫ X, density X * sqChar q X * g X ∂μ₃) =
        ∫ X, density X * g X ^ 2 ∂μ₃ := by
      refine h₂.trans (integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_))
      change density X * g X * g X = _
      ring
    have h₆ : Integrable (fun X ↦ density X * sqChar q X ^ 2) μ₃ := cInt μ₃ (ht.mul (hf.pow 2))
    have h₇ : Integrable (fun X ↦ density X * sqChar q X * g X) μ₃ := cInt μ₃ ((ht.mul hf).mul hg)
    have h₈ : Integrable (fun X ↦ density X * g X ^ 2) μ₃ := cInt μ₃ (ht.mul (hg.pow 2))
    calc
      _ = ∫ X, density X * sqChar q X ^ 2 - 2 * (density X * sqChar q X * g X) +
          density X * g X ^ 2 ∂μ₃ :=
        integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by ring)
      _ = _ := by
        erw [integral_add (h₆.sub (h₇.const_mul 2)) h₈,integral_sub h₆ (h₇.const_mul 2),
          integral_const_mul,h₅]
        ring
  change sliceVariance g ≤ _
  unfold sliceVariance
  linarith only [prediction q l hg hh, h₄, face_second q,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.47053) h₃ 2]

/-- The two faces share the removed bond. The fourth refreshed link is
on the second face. The source vertices test rules out self-intersections. -/
structure Pack where
  p : P
  q : P
  i : Fin 4
  j : Fin 4
  l : Fin 4
  hinge : plaqLinks3D p i = plaqLinks3D q j
  unique : ∀ j' : Fin 4, j' ≠ j → ∀ k : Fin 4, plaqLinks3D p k ≠ plaqLinks3D q j'
  simple : ((sixWalk p i q j).map stepSrc).Nodup
  far : FarFromSome p (othersOf i) (plaqLinks3D q l)
  side : l ≠ j

def index (a : Pack) : Pattern := walkChoice 11 (sixWalk a.p a.i a.q a.j)

def links (a : Pack) : List E :=
  someLinks a.p (othersOf a.i) ++ [plaqLinks3D a.q a.l]

def avoids (a b : Pack) : Prop :=
  ∀ e ∈ links a, ∀ k, plaqLinks3D b.p k ≠ e ∧ plaqLinks3D b.q k ≠ e

def observable (a : Pack) := completion a.p a.i (transport a.q a.j)

private def returned (a : Pack) :=
  add_back (response a.p a.i (plaqLinks3D a.q a.l) (transport a.q a.j)) (predicted a.q a.l)

set_option maxHeartbeats 2400000 in
-- Identify the projection and weight on actual positive bonds before averaging either walk.
theorem realize (a : Pack) :
    Continuous (observable a) ∧
    shorter a.p a.i (transport a.q a.j) = sqChar a.q ∧
    (∀ X Y, physicalBlock (index a) X Y = observable a X * observable a Y) ∧
    assignmentWeight (index a) = fundamental^6 := by
  rcases a with ⟨p,q,i,j,l,hcommon,hdis,hs,hfar,hl⟩
  let y := transport q j
  let w := sixWalk p i q j
  let m := walkChoice 11 w
  have hnd : (w.map Prod.fst).Nodup := nodup_map_fst_sixWalk even4 hdis
  have hn : w.length = 6 := length_sixWalk p q i j
  have hv (U : Ω) : completion p i y U = χ (walkVal w U) := by
    unfold w
    rw [completion,sqChar,chi_hol_update even4,walkVal_sixWalk]
    rfl
  have hg : Continuous (completion p i y) := by
    rw [show completion p i y = fun U ↦ χ (walkVal w U) from funext hv]
    exact (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal w)
  have hshort : shorter p i y = sqChar q := by
    funext U
    have hcq := chi_hol_update even4 q U j (U (plaqLinks3D q j))
    rw [Function.update_eq_self] at hcq
    rw [shorter,hcommon,sqChar,hcq]
    change χ ((sideMember (tupOf q U) j)⁻¹ * (U (plaqLinks3D q j))⁻¹) = _
    rw [← mul_inv_rev,charPlaq_inv SU2Group su2FundRep]
    exact Aperanton.LinkOfSU2OnTheSlice4D.class_comm' (fun a b ↦
      charPlaq_conj SU2Group su2FundRep a b) _ _
  have hd (f : Fin 13 → ℝ) (hf : f 0 = 1) : (∏ a, f (m a)) = f 1 ^ 6 := by
    have h := prod_eq_pow_length_of_nodup hnd (fun a ↦ f (m a)) (f 1)
      (fun a ha ↦ congrArg f (Fin.ext (walkChoice_val_of_mem ha)))
      (fun a ha ↦ (congrArg f (Fin.ext (walkChoice_val_of_not_mem ha))).trans hf)
    rwa [List.length_map,hn] at h
  have hm (X Y : Ω) : physicalBlock m X Y = completion p i y X * completion p i y Y := by
    have hs₁ := sector_closed_walk (g := w) (by intro h; rw [h] at hn; cases hn)
      (chained_sixWalk hcommon) hs hnd (fun e ↦ (m e : ℕ))
      (fun _ he ↦ walkChoice_val_of_mem he) (fun _ he ↦ walkChoice_val_of_not_mem he) Y X
    have he (τ : Site3D Λ → SU2Group) :
        blockKernel m (gauge3D τ X) Y =
          (2:ℝ)^w.length * ∏ a, spinChar (m a) (linkArg τ Y X a) := by
      unfold blockKernel oneSpin
      rw [Finset.prod_mul_distrib,hd (fun z ↦ (z:ℝ)+1) (by norm_num),hn]
      norm_num [linkArg,gauge3D]
    unfold physicalBlock
    simp_rw [he]
    rw [integral_const_mul,hs₁,mul_div_cancel₀ _ (by positivity : (2:ℝ)^w.length ≠ 0),hv,hv]
    exact mul_comm _ _
  have hwgt : assignmentWeight m = fundamental^6 := by
    rw [assignmentWeight,hd eigen scalar_eigen,eigen_one_poly]
  exact ⟨hg,hshort,hm,hwgt⟩

private lemma fixed_transport (a : Pack) :
    heldAt (someLinks a.p (othersOf a.i)) (transport a.q a.j) := by
  intro U V hu
  apply congrArg Inv.inv
  apply sideMember_congr
  intro k hk
  refine hu (plaqLinks3D a.q k) ?_
  intro hmem
  obtain ⟨b,_,ha⟩ := mem_someLinks.mp hmem
  exact a.unique k hk b ha

private lemma fixed_reads {a b : Pack} (h : avoids a b) :
    held (links a) (observable b) ∧ held (links a) (sqChar b.q) := by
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

private lemma partial_apart {u v w : List E} (h : Apart u w)
    (hsub : ∀ e ∈ v, e ∈ u) : Apart v w :=
  ⟨fun e he ↦ h.1 e (hsub e he),fun q k j hk ↦ h.2 q k j (hsub _ hk)⟩

private lemma held_mean {u w : List E} {f : Ω → ℝ} (h : Apart u w) (hf : held w f) :
    held w (condList SU2Group endpointPlane u f) :=
  fun e he V x ↦ condList_update_of_apart plane_pos h f he (hf e he) V x

private lemma before (a : Pack) (e : E) (he : e ∈ someLinks a.p (othersOf a.i)) :
    e ∈ links a := List.mem_append.mpr (.inl he)

private lemma last_link (a : Pack) (e : E) (he : e ∈ [plaqLinks3D a.q a.l]) :
    e ∈ links a := List.mem_append.mpr (.inr he)

private lemma fixed_return {a b : Pack} (h : avoids a b) (ha : Apart (links b) (links a)) :
    held (links a) (returned b) := by
  obtain ⟨hx,hq⟩ := fixed_reads h
  have ht := held_mean (partial_apart ha (before b)) hx
  have hk : held (links a) (remainder b.p b.i (transport b.q b.j)) := by
    intro e he V x
    unfold remainder
    rw [(realize b).2.1,hq e he V x]
    exact congrArg (fun z ↦ z - 0.2 * sqChar b.q V) (ht e he V x)
  have hr := held_mean (partial_apart ha (last_link b)) hk
  have hd := held_mean (partial_apart ha (last_link b)) hq
  intro e he V x
  exact congrArg₂ (fun z w : ℝ ↦ z + 0.2 * w) (hr e he V x) (hd e he V x)

private lemma response_ct (a : Pack) :
    Continuous (response a.p a.i (plaqLinks3D a.q a.l) (transport a.q a.j)) :=
  continuous_condList SU2Group plane_ct plane_pos _
    (ct_remainder a.p a.i (continuous_sideMember a.q a.j).inv (realize a).1)

private lemma returned_ct (a : Pack) : Continuous (returned a) :=
  (response_ct a).add (continuous_const.mul (predicted_ct a.q a.l))

private lemma update (a : Pack) {f : Ω → ℝ} (hf : Continuous f) (h : held (links a) f) :
    (∫ X, source f X * observable a X ∂μ₃) = ∫ X, source f X * returned a X ∂μ₃ := by
  have hh : held [plaqLinks3D a.q a.l] f := fun e he ↦ h e (last_link a e he)
  have hc : Continuous (transport a.q a.j) := (continuous_sideMember a.q a.j).inv
  have he := covariance_difference a.p a.i hc (realize a).1 hf
    (fun e he ↦ h e (before a e he))
  rw [(realize a).2.1, replace_mean _ (continuous_sqChar a.q) hf hh,
    replace_mean _ (ct_remainder a.p a.i hc (realize a).1) hf hh] at he
  rw [returned,integral_add_back (response_ct a) (predicted_ct a.q a.l) hf]
  exact sub_eq_iff_eq_add.mp he

open private fluctuation_pair from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.TwoLinksOfASquare4D

private lemma separate_face {p q : P} (hne : q ≠ p) :
    ∃ j, held (someLinks p (othersOf j)) (sqChar q) := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 4, ∀ i : Fin 4, i ≠ j → q ∉ starSet (plaqLinks3D p i) := by
    by_cases h : ∃ j, q ∈ starSet (plaqLinks3D p j)
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun _ hi ↦ not_mem_starSet_of_ne (M := Λ)
        (fun _ ↦ by norm_num) hne (Ne.symm hi) hj⟩
    exact ⟨0,fun i _ hi ↦ h ⟨i,hi⟩⟩
  refine ⟨j,?_⟩
  intro e he U x
  obtain ⟨i,hi,rfl⟩ := mem_someLinks.mp he
  have hs := hj i ((mem_othersOf _ _).mp hi)
  unfold sqChar
  rw [plaquetteHolonomy3D_update_of_forall_ne _ _ _ _ (fun k hk ↦
    hs (mem_starSet.mpr ⟨k,hk⟩))]

private lemma face_limit {p q : P} (hne : q ≠ p) :
    |∫ X, source (sqChar p) X * sqChar q X ∂μ₃| ≤ 0.339 := by
  have h₁ : 0.47053 ≤ ∫ U, density U * sqChar q U ∂μ₃ := by
    simp only [density,div_mul_eq_mul_div,integral_div]
    exact (le_div_iff₀ common_probability.1).mpr
      ((mul_le_mul_of_nonneg_right isolated_floor common_probability.1.le).trans (square_lower q))
  have h₂ : sliceVariance (sqChar q) ≤ 0.98 := by
    unfold sliceVariance
    linarith only [face_second q,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.47053) h₁ 2]
  obtain ⟨j,hj⟩ := separate_face hne
  rw [swap (continuous_sqChar p) (continuous_sqChar q),
    replace_mean _ (continuous_sqChar p) (continuous_sqChar q) hj]
  exact abs_le_of_sq_le_sq ((signed_spatial_cauchy (continuous_sqChar q)
    (continuous_condList SU2Group plane_ct plane_pos _ (continuous_sqChar p))).trans
    ((mul_le_mul h₂ (OffWalk.square_three p j)
      (by rw [← fluctuation_cost (continuous_condList SU2Group plane_ct plane_pos _
        (continuous_sqChar p))]; exact integral_nonneg fun _ ↦ mul_self_nonneg _)
      (by norm_num)).trans (by norm_num))) (by norm_num)

/-- The shorter pair keeps both means under the full polynomial probability. -/
theorem short_identity {a b : Pack} (hab : avoids a b) (hba : avoids b a)
    (h : Apart (links a) (links b)) :
    (∫ X, source (predicted a.q a.l) X * predicted b.q b.l X ∂μ₃) =
      ∫ X, source (sqChar a.q) X * sqChar b.q X ∂μ₃ := by
  have he : held [plaqLinks3D b.q b.l] (sqChar a.q) :=
    fun e he ↦ (fixed_reads hba).2 e (last_link b e he)
  have hf : held (links a) (predicted b.q b.l) :=
    held_mean (partial_apart h.symm (last_link b)) (fixed_reads hab).2
  have hg : held [plaqLinks3D a.q a.l] (predicted b.q b.l) :=
    fun e he ↦ hf e (last_link a e he)
  symm
  exact (replace_mean _ (continuous_sqChar b.q) (continuous_sqChar a.q) he).trans
    ((swap (continuous_sqChar a.q) (predicted_ct b.q b.l)).trans
      ((replace_mean _ (continuous_sqChar a.q) (predicted_ct b.q b.l) hg).trans
        (swap (predicted_ct b.q b.l) (predicted_ct a.q a.l))))

private lemma restore_line {b d : Ω → ℝ} (hb : Continuous b) (hd : Continuous d) (X : Ω) :
    fluctuation (add_back b d) X = fluctuation b X + 0.2 * fluctuation d X := by
  have ht : Continuous density := sp_ct.1.div_const _
  have hm : (∫ X, density X * add_back b d X ∂μ₃) =
      (∫ X, density X * b X ∂μ₃) + 0.2 * ∫ X, density X * d X ∂μ₃ := by
    rw [← integral_const_mul]
    erw [← integral_add (cInt μ₃ (ht.mul hb)) ((cInt μ₃ (ht.mul hd)).const_mul (0.2:ℝ))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by
      simp only [add_back,Pi.mul_apply]
      ring)
  unfold fluctuation
  rw [hm,add_back]
  ring

private lemma both_signs (x y u v : ℝ) :
    |(x + 0.2*u)*(y + 0.2*v) - (1/25 + 1/28 - 1/128)*(u*v)| ≤
      0.78*(x*x + y*y) + (39/1792)*(u*u + v*v) := by
  apply abs_le.mpr
  constructor
  · linarith only [sq_nonneg (14*(x-y)-5*(u-v)),sq_nonneg (64*(x+y)+5*(u+v))]
  · linarith only [sq_nonneg (14*(x+y)-5*(u+v)),sq_nonneg (64*(x-y)+5*(u-v))]

set_option maxHeartbeats 2300000 in
-- Apply both quadratic signs pointwise, and then subtract the signed covariance.
private lemma return_pair {b d f g : Ω → ℝ}
    (hb : Continuous b) (hd : Continuous d) (hf : Continuous f) (hg : Continuous g)
    (hx : sliceVariance b ≤ 0.051715) (hy : sliceVariance f ≤ 0.051715)
    (hu : sliceVariance d ≤ 0.451) (hv : sliceVariance g ≤ 0.451)
    (hk : |∫ X, source d X * g X ∂μ₃| ≤ 0.339) :
    |∫ X, source (add_back b d) X * add_back f g X ∂μ₃| ≤ 0.12333 := by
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

/-- The two updates act on one covariance. In the second replacement
the first conditional mean, with its denominator, is a held observable. -/
theorem crossing_covariance {a b : Pack} (hab : avoids a b) (hba : avoids b a)
    (h : Apart (links a) (links b)) :
    |∫ X, source (observable a) X * observable b X ∂μ₃| ≤ 0.12333 := by
  rw [update b (realize a).1 (fixed_reads hba).1,swap (realize a).1 (returned_ct b),
    update a (returned_ct b) (fixed_return hab h.symm)]
  have hr (d : Pack) :
      sliceVariance (response d.p d.i (plaqLinks3D d.q d.l) (transport d.q d.j)) ≤ 0.051715 :=
    fourth_energy _ _ (fixed_transport d) (continuous_sideMember d.q d.j).inv
      (realize d).1 _ d.far (transport_read d.q d.side)
  have hne : a.q ≠ b.q := by
    intro hh
    exact (hab _ (last_link a _ (List.mem_singleton_self _)) a.l).2 (by rw [hh])
  exact return_pair (response_ct b) (predicted_ct b.q b.l) (response_ct a)
    (predicted_ct a.q a.l) (hr b) (hr a) (predicted_variance b.q b.l)
    (predicted_variance a.q a.l) (by rw [short_identity hba hab h.symm]; exact face_limit hne)

theorem exact_cell (a b : Pack) :
    actualCell (index a) (index b) = fundamental ^ 12 *
      (∫ X, source (observable a) X * observable b X ∂μ₃)^2 := by
  obtain ⟨ha,_,ma,wa⟩ := realize a
  obtain ⟨hb,_,mb,wb⟩ := realize b
  apply mul_left_cancel₀ (pow_ne_zero 4 (show sliceTotal ≠ 0 from common_probability.1.ne'))
  rw [← cell_price,funext (fun X ↦ funext (ma X)),funext (fun X ↦ funext (mb X)),
    wa,wb,feature_price ha hb]
  ring

open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.PrivateBond (strip)
open Aperanton.WilsonHaarContraction4D.AllSlabs
open private strip_pair strip_member not_both support_size from
  Aperanton.APrivateLinkVarianceFloorForTheSignedWilsonExchangeRows4D
open private left_mem from Aperanton.DirectedGramCostsAndTheSurvivingOrderedWilsonCells4D
open private chooseTag edge from Aperanton.TheTwoPlaquettesOfEveryListedSixWalkWithTwoFreeLinks4D

/-- One shared positive link, including a link based on the periodic seam.
The updates are witnesses, never additional summation indices. -/
def admits (m n : Pattern) : Prop :=
  (support m ∩ support n).card = 1 ∧
  ∃ a b : Pack, index a = m ∧ index b = n ∧ avoids a b ∧ avoids b a ∧ Apart (links a) (links b)

-- Use the membership specification to avoid evaluating the entire strip square during reduction.
private theorem listed_selection :
    ∃ S : Finset (Pattern × Pattern), ∀ m n : Pattern, (m,n) ∈ S ↔
      (m ∈ strip ∧ n ∈ strip) ∧ admits m n := by
  classical
  refine ⟨(strip ×ˢ strip).filter fun p ↦ admits p.1 p.2,fun m n ↦ ?_⟩
  simp only [Finset.mem_filter,Finset.mem_product]

def selected : Finset (Pattern × Pattern) := Classical.choose listed_selection

theorem selected_iff (m n : Pattern) : (m,n) ∈ selected ↔
    (m ∈ strip ∧ n ∈ strip) ∧ admits m n :=
  Classical.choose_spec listed_selection m n


theorem reversed {m n : Pattern} (h : (m, n) ∈ selected) : (n, m) ∈ selected := by
  classical
  obtain ⟨hm,hp⟩ := (selected_iff m n).mp h
  change admits m n at hp
  obtain ⟨hc,a,b,rfl,rfl,ha,hb,hab⟩ := hp
  obtain ⟨hx,hy⟩ := hm
  exact (selected_iff _ _).mpr ⟨⟨hy,hx⟩,
    (congrArg Finset.card (Finset.inter_comm _ _)).trans hc,b,a,rfl,rfl,hb,ha,hab.symm⟩

private lemma far_count {m n : Pattern} (hm : m ∈ strip)
    (h : (support m ∩ support n).card = 1) : 5 ≤ labelDistance m n := by
  have hf := Finset.card_sdiff_add_card_inter (support m) (support n)
  rw [support_size hm,h] at hf
  calc
    _ = ∑ _e ∈ support m \ support n, 1 := by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      omega
    _ ≤ ∑ e ∈ support m \ support n, Nat.dist (m e) (n e) := by
      apply Finset.sum_le_sum
      intro e he
      simp only [support,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,
        ne_eq,not_not] at he
      rw [he.2,Nat.dist_zero_right]
      exact Nat.one_le_iff_ne_zero.mpr he.1
    _ ≤ labelDistance m n := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

set_option maxHeartbeats 1900000 in
-- Compare membership with the three earlier ordered deletions.
theorem included : selected ⊆ otherEntries := by
  classical
  rintro ⟨m,n⟩ h
  obtain ⟨hp,h0⟩ := (selected_iff m n).mp h
  change admits m n at h0
  have ho := h0.1
  obtain ⟨hm,hn⟩ := hp
  have he : n ≠ m := by
    intro hh
    subst n
    rw [Finset.inter_self,support_size hm] at ho
    cases ho
  have hd : labelDistance m n ≠ 4 := ne_of_gt (far_count hm ho)
  have lm := (strip_member hm).1
  have ln := (strip_member hn).1
  obtain ⟨hc,hk⟩ := strip_pair hm hn
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨(left_mem m n).mpr
      ⟨⟨⟨⟨listed_band lm,listed_band ln⟩,fun h ↦ he h.2.symm⟩,hk⟩,
        fun h ↦ hd h.2⟩,hc⟩,not_both hm⟩,?_⟩,by simp [Ne.symm he]⟩
  simp only [StripCover.paid,StripCover.partners,Finset.mem_filter]
  rintro ⟨_, _, _, hmiss⟩
  have hu : m = StripCover.index (chooseTag m) := by
    simpa only [chooseTag,dite_eq_left hm] using Classical.choose_spec (StripCover.covered hm)
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (support m ∩ support n).card by omega)
  obtain ⟨hx,hy⟩ := Finset.mem_inter.mp he
  rw [hu] at hx
  have hne : (n e : ℕ) ≠ 0 := (Finset.mem_filter.mp hy).2
  rcases edge hx with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact hne (hmiss.1 i)
  · exact hne (hmiss.2 i)

theorem entry_price {m n : Pattern} (h : (m, n) ∈ selected) :
    actualCell m n ≤ 0.23527 ^ 12 * 0.12333 ^ 2 := by
  classical
  have hq : admits m n := ((selected_iff m n).mp h).2
  obtain ⟨_,a,b,ha,hb,h₁,h₂,h₃⟩ := hq
  rw [← ha,← hb,exact_cell]
  have hw := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 0.23526).trans
    fundamental_window.1) fundamental_window.2 12
  have hc := pow_le_pow_left₀ (abs_nonneg _) (crossing_covariance h₁ h₂ h₃) 2
  rw [sq_abs] at hc
  exact mul_le_mul hw hc (sq_nonneg _) (by positivity)

def tailEntries := otherEntries \ selected

def tailAmount := ∑ p ∈ tailEntries, actualCell p.1 p.2

set_option maxHeartbeats 1250000 in
-- Keep the same ordered complement in the two finite sums.
theorem split : otherAmount = tailAmount + ∑ p ∈ selected, actualCell p.1 p.2 :=
  by
    unfold otherAmount tailAmount tailEntries
    rw [Finset.sum_sdiff included]

set_option maxHeartbeats 1200000 in
-- The cell cost includes two label products and the centered integral square.
theorem selected_price : (∑ p ∈ selected, actualCell p.1 p.2) ≤
    selected.card * (0.23527 ^ 12 * 0.12333 ^ 2) := by
  calc
    _ ≤ ∑ _p ∈ selected, (0.23527 : ℝ) ^ 12 * 0.12333 ^ 2 := by
      apply Finset.sum_le_sum
      rintro ⟨m, n⟩ hm
      exact entry_price (m := m) (n := n) hm
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]


open Aperanton.RaisedWilsonPairs4D (taylorTotal)

-- The first and second forms retain their original normalizers.
theorem signed_price :
    0.04884517 * (0.409 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * surplus) + vacuum ^ 2 * loss 0.409) ≤
      0.059492 * 1.409 * (vacuum ^ 2 * sliceTotal ^ 4) *
        (tailAmount + selected.card * (0.23527 ^ 12 * 0.12333 ^ 2) - 0.000124655552) := by
  refine signed_after_diagonal.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [TwoReturns.split]
  exact sub_le_sub (add_le_add le_rfl selected_price) le_rfl

end
end Aperanton.WilsonHaarContraction4D.TwoReturns
