/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheDirectedSkewAndTwoFaceWilsonRowsWithTheHiddenHinge4D

/-!
# Separate skew predictions for the signed difference and the restored face

Both predictions use the same centered polynomial law. For a read of
the hinge the restored face is integrated only on the remaining triple.
The squared price contains the mixed term. It applies once per retained
ordered cell, regardless of the number of compatible choices.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.EndpointCycles (completion)
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.TwoReturns
open Aperanton.WilsonHaarContraction4D.HeldDifference
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WilsonHaarContraction4D.SeparatedDifference (response)
open Aperanton.WilsonHaarContraction4D.OffWalk (square_all square_three)
open Aperanton.WilsonHaarContraction4D.StarEnergy (cap walk_price fourth_price)
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (sqChar continuous_sqChar)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D MutuallyFree)
open Aperanton.SomeLinksOfASquare4D (someLinks)
open Aperanton.LevelOfTheThreeSidesOfASquare4D (continuous_sideMember)
open Aperanton.SquareOfTheSlice4D (condList continuous_condList)
open Aperanton.RunsOfAWalk4D (Apart)
open private plane_ct plane_pos feature_price cell_price fluctuation_cost from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private read_ct sixAt six_valid valid from
  Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private replace_mean swap from
  Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D
open private transport transport_read from
  Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D
open private fixed_transport held_mean before last_link response_ct from
  Aperanton.TwoSeparatedFourthLinksOnTheOverlappingSixStepWilsonRows4D
open private ct_remainder from
  Aperanton.TheSignedDifferenceOfTheThreeNewSidesFromTheHeldWilsonBond4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "Ω" => (E → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "J" => descChoice 11

def cov (f g : Ω → ℝ) := ∫ X, source f X * g X ∂μ₃
def pred (l : List E) (f : Ω → ℝ) := condList SU2Group endpointPlane l f

theorem ct {f : Ω → ℝ} (hf : Continuous f) (l : List E) :
    Continuous (pred l f) := continuous_condList SU2Group plane_ct plane_pos l hf

theorem change_left {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    {l : List E} (h : held l g) : cov f g = cov (pred l f) g := by
  unfold cov pred
  rw [swap hf hg,replace_mean l hf hg h]
  exact swap hg (ct hf l)

theorem simultaneous {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g)
    {l r : List E} (h : Apart l r) (hl : held l g) (hr : held r f) :
    cov f g = cov (pred l f) (pred r g) := by
  rw [change_left hf hg hl]
  exact replace_mean r hg (ct hf l) (held_mean h hr)

def signedRead (a : Pack) :=
  response a.p a.i (plaqLinks3D a.q a.l) (transport a.q a.j)

theorem signed_identity (a : Pack) {f : Ω → ℝ} (hf : Continuous f)
    {A : List E} (hA : Apart A (TwoReturns.links a))
    (hh : held (TwoReturns.links a) f)
    (hc : held A (observable a)) (hs : held A (sqChar a.q)) :
    cov f (observable a) - 0.2 * cov f (sqChar a.q) = cov (pred A f) (signedRead a) := by
  rw [change_left hf (realize a).1 hc,change_left hf (continuous_sqChar a.q) hs]
  have hh' := held_mean hA hh
  have hy : Continuous (transport a.q a.j) := (continuous_sideMember a.q a.j).inv
  have hd := covariance_difference a.p a.i hy (realize a).1 (ct hf A)
    (fun e he ↦ hh' e (before a e he))
  rw [(realize a).2.1,replace_mean [plaqLinks3D a.q a.l]
    (ct_remainder a.p a.i hy (realize a).1) (ct hf A)
    (fun e he ↦ hh' e (last_link a e he))] at hd
  exact hd

def restoration (a : Pack) (hit : Bool) :=
  someLinks a.q (if hit then othersOf a.j else [0,1,2,3])

def faceCap (hit : Bool) : ℝ := if hit then 0.11659 else 0.03307

theorem restored (a : Pack) (hit : Bool) :
    sliceVariance (pred (restoration a hit) (sqChar a.q)) ≤ faceCap hit := by
  cases hit
  · exact square_all a.q
  · exact square_three a.q a.j

theorem residual_price (a : Pack) : sliceVariance (signedRead a) ≤ 0.04222 :=
  fourth_price _ _ (fixed_transport a) (continuous_sideMember a.q a.j).inv
    (realize a).1 _ a.far (transport_read a.q a.side)

theorem cs {f g : Ω → ℝ} {a b : ℝ} (hf : Continuous f) (hg : Continuous g)
    (ha : sliceVariance f ≤ a) (hb : sliceVariance g ≤ b) :
    |cov f g| ≤ Real.sqrt (a*b) := by
  have hn {w : Ω → ℝ} (h : Continuous w) : 0 ≤ sliceVariance w := by
    rw [← fluctuation_cost h]
    exact integral_nonneg fun _ ↦ mul_self_nonneg _
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((signed_spatial_cauchy hf hg).trans
    (mul_le_mul ha hb (hn hg) ((hn hf).trans ha)))

structure Free (d : Desc) (A : Finset E) : Prop where
  lo : 1 ≤ A.card
  hi : A.card ≤ 3
  sep : MutuallyFree A
  seen : ∀ e ∈ A, e ∈ (walkD d).map Prod.fst

structure Choice (d : Desc) (a : Pack) (hit : Bool) (A B : Finset E) : Prop where
  first : Free d A
  second : Free d B
  left : Apart A.toList (TwoReturns.links a)
  right : Apart B.toList (restoration a hit)
  heldLeft : held (TwoReturns.links a) (readWalk d)
  heldRight : held (restoration a hit) (readWalk d)
  longer : held A.toList (observable a)
  shorter : held A.toList (sqChar a.q)
  restore : held B.toList (sqChar a.q)

def price (i j : ℕ) (hit : Bool) :=
  Real.sqrt (cap i * 0.04222) + 0.2 * Real.sqrt (cap j * faceCap hit)

theorem simultaneous_price {d : Desc} {a : Pack} {hit : Bool} {A B : Finset E}
    (hg : goodD d = true) (h : Choice d a hit A B) :
    |cov (readWalk d) (observable a)| ≤ price A.card B.card hit := by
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

theorem exact_cell {d : Desc} (hd : d ∈ sixAt 3) (a : Pack) :
    actualCell (J d) (TwoReturns.index a) =
      fundamental ^ 12 * cov (readWalk d) (observable a) ^ 2 := by
  obtain ⟨hg,hs,hl,_⟩ := six_valid 3 d hd
  obtain ⟨hb,_,mb,wb⟩ := realize a
  apply mul_left_cancel₀ (pow_ne_zero 4 (show sliceTotal ≠ 0 from common_probability.1.ne'))
  have eq : physicalBlock (J d) = fun X Y ↦ readWalk d X * readWalk d Y :=
    funext fun X ↦ funext fun Y ↦ walk_projected hg hs X Y
  rw [← cell_price,eq,funext (fun X ↦ funext (mb X)),walk_weight hg,hl,wb,
    feature_price (read_ct d) hb]
  unfold cov
  ring

theorem both_prices {d : Desc} {a : Pack} {hit : Bool} {A B : Finset E}
    (hd : d ∈ sixAt 3) (h : Choice d a hit A B) :
    let u := 0.23527 ^ 12 * price A.card B.card hit ^ 2
    actualCell (J d) (TwoReturns.index a) ≤ u ∧
      actualCell (TwoReturns.index a) (J d) ≤ u := by
  have hc := pow_le_pow_left₀ (abs_nonneg _) (simultaneous_price (six_valid 3 d hd).1 h) 2
  rw [sq_abs] at hc
  have hw := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 0.23526).trans
    fundamental_window.1) fundamental_window.2 12
  dsimp only
  rw [actualCell_comm (TwoReturns.index a),exact_cell hd a]
  exact ⟨mul_le_mul hw hc (sq_nonneg _) (by positivity),
    mul_le_mul hw hc (sq_nonneg _) (by positivity)⟩

open Aperanton.PairsOfTwoPlanes4D (across across_ne corner_common corner_disjoint
  corner_sites corner_far mem_sideOrder)
open Aperanton.PairsOfOnePlane4D (plc plc' common_link fwd far_sides nodup_sites)
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.WilsonHaarContraction4D.HingeRows (hinge)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (signedStrip signedStrip_eq)
open Aperanton.WilsonHaarContraction4D.StripCover (covered)
open Aperanton.ThreeAndTwoLinksOfASquare4D (mem_othersOf)
open Aperanton.SomeLinksOfASquare4D (mem_someLinks)
open Aperanton.WalkRoundTwoSquares4D (mem_map_fst_sixWalk)
open Aperanton.ChoiceWithASectorOfRankOne4D (walkChoice_val_of_mem)
open Aperanton.SecondMomentOfAFamily4D (walkVal_update_of_not_mem)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaquetteHolonomy3D_update_of_forall_ne)
open Aperanton.SixLinksRoundTwoSquares4D (sideMember_congr)
open private chooseTag from Aperanton.TheTwoPlaquettesOfEveryListedSixWalkWithTwoFreeLinks4D
open private far_other from Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D

private lemma source_pack {s : Pattern} (hs : s ∈ signedStrip) :
    ∃ a : Pack, s = TwoReturns.index a ∧ hinge s = plaqLinks3D a.q a.j := by
  classical
  rw [signedStrip_eq] at hs
  have he : s = StripCover.index (chooseTag s) := by
    rw [chooseTag,dite_eq_left hs]
    exact Classical.choose_spec (covered hs)
  unfold hinge
  cases ht : chooseTag s with
  | inl r =>
    rw [ht] at he
    exact ⟨⟨r.1,fwd r.1 r.2,plc r.2,plc' r.2,across (plc' r.2),common_link r.1 r.2,
      fun j hj ↦ (far_sides r.1 r.2 j hj).1,nodup_sites r.1 r.2,
      far_other (far_sides r.1 r.2 _ (across_ne _)),across_ne _⟩,he,common_link r.1 r.2⟩
  | inr r =>
    rw [ht] at he
    exact ⟨⟨_,_,_,_,_,corner_common r,corner_disjoint r,corner_sites r,
      far_other (corner_far r),across_ne _⟩,he,corner_common r⟩

theorem source_rows {k s : Pattern} (hk : k ∈ HingeRows.skewRows) (hs : s ∈ signedStrip) :
    ∃ d ∈ sixAt 3, ∃ a : Pack, k = J d ∧ s = TwoReturns.index a ∧
      hinge s = plaqLinks3D a.q a.j := by
  obtain ⟨d,h,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
  obtain ⟨a,ha,hh⟩ := source_pack hs
  exact ⟨d,h,a,rfl,ha,hh⟩

private lemma visible (a : Pack) (e : E)
    (h : (∃ k, k ≠ a.i ∧ plaqLinks3D a.p k = e) ∨
         (∃ k, k ≠ a.j ∧ plaqLinks3D a.q k = e)) :
    e ∈ support (TwoReturns.index a) := by
  have hh : (TwoReturns.index a e : ℕ) = 1 := by
    apply walkChoice_val_of_mem
    rw [mem_map_fst_sixWalk]
    rcases h with ⟨k,hk,he⟩|⟨k,hk,he⟩
    · exact .inl (mem_someLinks.mpr ⟨k,mem_sideOrder a.i k hk,he⟩)
    · exact .inr (mem_someLinks.mpr ⟨k,mem_sideOrder a.j k hk,he⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,by omega⟩

private lemma fixes {d : Desc} {l : List E} (h : ∀ e ∈ l, e ∉ support (J d)) :
    held l (readWalk d) := by
  intro e he V x
  have ht : e ∉ (walkD d).map Prod.fst := by
    intro hmem
    have ht : (J d e : ℕ) = 1 := walkChoice_val_of_mem hmem
    exact h e he (Finset.mem_filter.mpr ⟨Finset.mem_univ e,by omega⟩)
  unfold readWalk
  rw [walkVal_update_of_not_mem ht V x]

private lemma over_face (a : Pack) {A : Finset E} {d : Desc} (ha : Free d A)
    (hd : Disjoint (support (J d)) (support (TwoReturns.index a)))
    (h : Apart A.toList (TwoReturns.links a)) :
    held A.toList (observable a) ∧ held A.toList (sqChar a.q) := by
  have hp (e) (he : e ∈ A.toList) (k) : plaqLinks3D a.p k ≠ e := by
    intro heq
    let r := across a.i
    have hr : r ∈ othersOf a.i := (mem_othersOf _ _).mpr (across_ne _)
    exact h.2 a.p k r (heq.symm ▸ he) (before a _ (mem_someLinks.mpr ⟨r,hr,rfl⟩))
  have hq (e) (he : e ∈ A.toList) (k) : plaqLinks3D a.q k ≠ e := by
    by_cases h' : k = a.j
    · rw [h',← a.hinge]
      exact hp _ he _
    intro heq
    have hv : (J d e : ℕ) = 1 := walkChoice_val_of_mem (ha.seen _ (Finset.mem_toList.mp he))
    exact Finset.disjoint_left.mp hd (Finset.mem_filter.mpr ⟨Finset.mem_univ e,by omega⟩)
      (visible a e (.inr ⟨k,h',heq⟩))
  constructor
  · intro e he V x
    have hy : transport a.q a.j (Function.update V e x) = transport a.q a.j V := by
      apply congrArg Inv.inv
      apply sideMember_congr
      intro k _
      exact Function.update_of_ne (hq e he k) x V
    unfold observable completion sqChar
    rw [hy,Function.update_comm (hp e he a.i).symm,
      plaquetteHolonomy3D_update_of_forall_ne _ _ _ _ (hp e he)]
  intro e he V x
  unfold sqChar
  rw [plaquetteHolonomy3D_update_of_forall_ne _ _ _ _ (hq e he)]

theorem build_choice {d : Desc} {a : Pack} {hit : Bool} {A B : Finset E}
    (hd : Disjoint (support (J d)) (support (TwoReturns.index a)))
    (hs : hit = false → plaqLinks3D a.q a.j ∉ support (J d))
    (ha : Free d A) (hb : Free d B)
    (hu : Apart A.toList (TwoReturns.links a))
    (hv : Apart B.toList (restoration a hit)) : Choice d a hit A B := by
  obtain ⟨hc,hq⟩ := over_face a ha hd hu
  refine ⟨ha,hb,hu,hv,fixes ?_,fixes ?_,hc,hq,?_⟩
  · intro e he ht
    apply Finset.disjoint_left.mp hd ht
    rcases List.mem_append.mp he with he|he
    · obtain ⟨r,hr,he⟩ := mem_someLinks.mp he
      exact visible a _ (.inl ⟨r,(mem_othersOf _ _).mp hr,he⟩)
    · exact visible a _ (.inr ⟨a.l,a.side,(List.mem_singleton.mp he).symm⟩)
  · intro e he ht
    obtain ⟨r,hr,rfl⟩ := mem_someLinks.mp he
    by_cases h : r = a.j
    · subst r
      cases hit
      · exact hs rfl ht
      · exact (mem_othersOf _ _).mp hr rfl
    exact Finset.disjoint_left.mp hd ht (visible a _ (.inr ⟨r,h,rfl⟩))
  · intro e he V x
    have hz (k) : plaqLinks3D a.q k ≠ e := by
      intro heq
      apply hv.2 a.q k a.l (heq.symm ▸ he)
      apply mem_someLinks.mpr
      refine ⟨a.l,?_,rfl⟩
      cases hit
      · exact (show ∀ i : Fin 4, i ∈ [0,1,2,3] by decide) a.l
      · exact (mem_othersOf _ _).mpr a.side
    unfold sqChar
    rw [plaquetteHolonomy3D_update_of_forall_ne _ _ _ _ hz]

end
end Aperanton.WilsonHaarContraction4D.DualPrediction
