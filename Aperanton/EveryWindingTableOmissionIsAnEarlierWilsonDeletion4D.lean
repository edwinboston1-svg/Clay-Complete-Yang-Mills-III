/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheTotalChargeOfTheWindingPairsLeftInTheWilsonWindow4D

/-!
# Read the full four-by-four update flag in both directions

The larger update sets must avoid the full opposite walk and every face
joining the two sets. Recover this test from actual double-row membership
by translating every positive-link read back to the same origin.
-/

set_option autoImplicit false
set_option maxRecDepth 520
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.WindUndo
open Aperanton.WilsonHaarContraction4D.SkewDisplacement
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice nodup_sites_walkD descsH_sites)
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.DualPrediction
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open Aperanton.WilsonHaarContraction4D.SkewFrame
open Aperanton.WilsonHaarContraction4D.SkewPairs (used Chain cap)
open Aperanton.WilsonHaarContraction4D.SkewCost (in_loop)
open Aperanton.WalksByMovesOnTheTorus4D (lcode siteOf)
open Aperanton.WilsonHaarContraction4D.SixRows (support)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (MutuallyFree)
open Aperanton.SixtyOneSquaresNotFar4D (trL trP plaqLinks3D_trP)
open Aperanton.ClassesOfPairsOfSquares4D (trL_injective)
open Aperanton.RunsOfAWalk4D (Apart)
open private read_ct sixAt six_valid from
  Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private fixes from Aperanton.TwoDifferentSkewPredictionsForEachSignedWilsonStrip4D
open Aperanton.WilsonHaarContraction4D.HingeRows (skewRows directed forwardSet reverseSet)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (chargeOn charge_mono)
open Aperanton.WilsonHaarContraction4D.Rooted (contacts square)
open Aperanton.WilsonHaarContraction4D.RepeatedRows (sixUp weight)
open Aperanton.WilsonHaarContraction4D.DisjointSkew (unpriced endpoint_of_remaining)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip (signedStrip signedStrip_eq)
open Aperanton.WilsonHaarContraction4D.TouchingSix (reads delta)
open Aperanton.WilsonHaarContraction4D.WindCut (axis longitudinal simple parallel)
open Aperanton.WilsonHaarContraction4D.WindEnergy (coeff)
open Aperanton.WilsonHaarContraction4D.WindWindow (keep)
open Aperanton.WilsonHaarContraction4D.WindJoint (Choices)
open Aperanton.WilsonHaarContraction4D.WholeSixCheck (mixedSix six nodup_six)
open Aperanton.WilsonHaarContraction4D.DiagonalTests (panel panel_size)
open Aperanton.WilsonHaarContraction4D.SkewStripBound (window block)
open Aperanton.WilsonHaarContraction4D.WindSplit
  (left right sizes lifted availableL choice lift_card)
open Aperanton.WilsonHaarContraction4D.WindTable (tags counts row_count available_tag)
open Aperanton.WilsonHaarContraction4D.WindWindow (entries)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (flag flag_iff)
open private shadow on_face incident clear_of from
  Aperanton.TheOrderedMultiplicityOfTwoOverlappingWilsonStripsAtOneSharedLink4D
open private support_J from
  Aperanton.TheCostOfEveryFourLinkExchangeAmongTheListedWilsonHexagonsAndOctagons4D
open private alignment from
  Aperanton.TwoIndependentPrefixesForEveryRelativeDisplacementOnTheFourSiteSkewWilsonRows4D
open private partial_pair from
  Aperanton.ACompatibleSplitOfEachPrivateWindingPairOnThePeriodicSlice4D
open private viable_panel from
  Aperanton.ThePriceOfDiagonalDominationWithTheWilsonParityZeros4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11




private lemma back (v : V) (e : E) : trL v (trL (-v) e) = e := by simp [trL]

private lemma clear_at (v : V) {A B : Finset E} (h : Apart A.toList B.toList)
    {x : E} (hx : trL v x ∈ A) (l : List E) (hl : ∀ y ∈ l, trL v y ∈ B) :
    clear x (bits l) = true := by
  refine clear_of (l := x :: shadow [x]) (r := l) ?_
  intro y hy hyl
  have hb := Finset.mem_toList.mpr (hl y hyl)
  rcases List.mem_cons.mp hy with rfl|hy
  · exact h.1 _ (Finset.mem_toList.mpr hx) hb
  simp only [shadow,List.flatMap_cons,List.flatMap_nil,List.append_nil] at hy
  obtain ⟨p,hp,hyp⟩ := List.mem_flatMap.mp hy
  obtain ⟨i,hi⟩ := on_face.mp (incident hp)
  obtain ⟨j,hj⟩ := on_face.mp hyp
  apply h.2 (trP v p) i j
  · rw [plaqLinks3D_trP,hi]
    exact Finset.mem_toList.mpr hx
  rwa [plaqLinks3D_trP,hj]

private theorem full (v : V) (i : Fin 3) (x y : List E) (A B : Finset E)
    (ha : ∀ e, e ∈ A ↔ trL (-v) e ∈ x ∧ e.2 = i)
    (hb : ∀ e, e ∈ B ↔ trL (-v) e ∈ y ∧ e.2 = i)
    (hx : x.Nodup) (hy : y.Nodup) (h : Apart A.toList B.toList)
    (hl : ∀ e ∈ A, trL (-v) e ∉ y) (hr : ∀ e ∈ B, trL (-v) e ∉ x) :
    (left i x y).length = A.card ∧ (right i x y).length = B.card := by
  let l := availableL i x y
  let r := availableL i y x
  have mem {U : Finset E} {u w : List E}
      (hu : ∀ e, e ∈ U ↔ trL (-v) e ∈ u ∧ e.2 = i)
      (hw : ∀ e ∈ U, trL (-v) e ∉ w) (e : E) :
      e ∈ availableL i u w ↔ trL v e ∈ U := by
    have ht : trL (-v) (trL v e) = e := by simp [trL]
    have he := hu (trL v e)
    rw [ht] at he
    refine ⟨fun he' ↦ he.mpr ⟨(WindSplit.access he').1,(WindSplit.access he').2.1⟩,fun he' ↦ ?_⟩
    have hw' := hw _ he'
    rw [ht] at hw'
    exact List.mem_filter.mpr ⟨(he.mp he').1,Bool.and_eq_true_iff.mpr
      ⟨beq_iff_eq.mpr (he.mp he').2,by simpa [← bit w e] using hw'⟩⟩
  have ml : ∀ e, e ∈ l ↔ trL v e ∈ A := mem ha hl
  have mr : ∀ e, e ∈ r ↔ trL v e ∈ B := mem hb hr
  have el : left i x y = l := by
    apply List.filter_eq_self.mpr
    intro e he
    exact Bool.or_eq_true_iff.mpr (.inl (clear_at v h ((ml e).mp he) r fun j hj ↦ (mr j).mp hj))
  have er : right i x y = r := by
    rw [right,el]
    apply List.filter_eq_self.mpr
    exact fun e he ↦ clear_at v h.symm ((mr e).mp he) l fun j hj ↦ (ml j).mp hj
  have card {u : List E} {U : Finset E} (h₁ : u.Nodup)
      (he : ∀ e, e ∈ u ↔ trL v e ∈ U) : u.length = U.card := by
    rw [← lift_card v h₁]
    apply congrArg Finset.card
    ext e
    rw [lifted,Finset.mem_image]
    exact ⟨fun ⟨j,hj,h⟩ ↦ h ▸ (he j).mp (List.mem_toFinset.mp hj),
      fun h' ↦ ⟨_,List.mem_toFinset.mpr ((he _).mpr ((back v e).symm ▸ h')),back v e⟩⟩
  rw [el,er]
  exact ⟨card (hx.filter _) ml,card (hy.filter _) mr⟩

theorem descriptor {d : Desc} (hd : d ∈ sixAt 4) : J d ∈ panel :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,hd,rfl⟩)

theorem cut {d : Desc} (hd : d ∈ sixAt 4) (i : Fin 3) :
    Odd (cutCount i (J d)) ↔ i = axis d.mvs := by
  have ht := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp WindCut.flags d hd)).1)
  rw [← flag_iff (six_valid 4 d hd).1]
  refine ⟨fun h ↦ ?_,fun he ↦ he.symm ▸ ht.1⟩
  have hi (j : Fin 3) : j ∈ ([0,1,2] : List (Fin 3)) := by fin_cases j <;> simp
  simpa only [h,Bool.not_true,Bool.false_or,beq_iff_eq] using
    List.all_eq_true.mp ht.2 i (hi i)

private theorem no_tag {d g : Desc} (hd : d ∈ sixAt 4) (hg : g ∈ sixAt 4)
    (hi : axis d.mvs = axis g.mvs) (hp : (J d, J g) ∈ SeparatedPanel.doubleRows) :
    (left (axis d.mvs) (loop d.mvs) (reads (rel d g))).length = 4 ∧
    (right (axis d.mvs) (loop d.mvs) (reads (rel d g))).length = 4 := by
  classical
  obtain ⟨_,a,ha,b,hb,he,hs⟩ := Finset.mem_filter.mp hp
  have eq {x y : Desc} (hx : x ∈ sixAt 4) (hy : y ∈ sixAt 4) (heq : J x = J y) : x = y :=
    List.inj_on_of_nodup_map nodup_six (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1 heq
  have ha' := eq hd ha (Prod.mk.inj he).1
  have hb' := eq hg hb (Prod.mk.inj he).2
  subst a b
  refine (full (origin d) (axis d.mvs) (loop d.mvs) (reads (rel d g)) (freeD d) (freeD g)
    (fun e ↦ (longitudinal hd).trans (and_congr (in_loop d e).symm Iff.rfl))
    (fun e ↦ (longitudinal hg).trans (and_congr (alignment d g e).symm (by rw [hi])))
    (simple hd) ((simple hg).map (trL_injective _)) hs.1 ?_ ?_).imp
      (fun h ↦ h.trans (WindJoint.free_card hd)) (fun h ↦ h.trans (WindJoint.free_card hg))
  · intro e he
    change trL (-origin d) e ∉ (loop g.mvs).map (trL (origin g - origin d))
    rw [alignment d g e,support_J,List.mem_toFinset]
    exact hs.2.1 e he
  intro e he
  rw [in_loop d e,support_J,List.mem_toFinset]
  exact hs.2.2 e he

set_option maxHeartbeats 420000 in
-- Verify the inverse implication from the exact source predicate.
theorem exact_test {d g : Desc} (hd : d ∈ sixAt 4) (hg : g ∈ sixAt 4) :
    keep (J d) (J g) ↔ sizes d.mvs (rel d g) ≠ (4,4) := by
  constructor
  · intro hk
    have ha : ¬ (axis d.mvs ≠ axis (rel d g).1 ∨ rel d g = (d.mvs,0)) := by
      rintro (ha|ha)
      · exact ha (parallel hd hg hk)
      exact hk.1 (rel_inj d (show rel d d = rel d g by rw [ha]; simp [rel]))
    have hb : delta d.mvs (rel d g) ≠ 4 := by
      rw [← WindCut.distance hd hg]
      exact hk.2.1
    obtain ⟨hc,hL,hR⟩ := choice hd hg hk
    have hn := partial_pair hd hg hk hc
    rw [lift_card _ hL,lift_card _ hR] at hn
    rw [sizes,ite_eq_right ha,ite_eq_right hb]
    exact fun e ↦ hn (Prod.mk.inj e)
  rw [sizes]
  split
  · exact fun hn ↦ False.elim (hn rfl)
  rename_i hi
  split
  · exact fun hn ↦ False.elim (hn rfl)
  rename_i hδ
  simp only [not_or,ne_eq,not_not] at hi
  have haxis : axis d.mvs = axis g.mvs := hi.1
  intro hn
  refine ⟨?_,?_,⟨viable_panel (descriptor hd),viable_panel (descriptor hg),?_⟩,
    fun hp ↦ hn (Prod.ext (no_tag hd hg haxis hp).1 (no_tag hd hg haxis hp).2)⟩
  · intro h
    have he := List.inj_on_of_nodup_map nodup_six (List.mem_filter.mp hd).1
      (List.mem_filter.mp hg).1 h
    exact hi.2 (by rw [he]; simp [rel])
  · rwa [WindCut.distance hd hg]
  intro i
  have ho := cut hd i
  rw [haxis,← cut hg i] at ho
  rw [Nat.odd_iff,Nat.odd_iff] at ho
  change Even (cutCount i (J d) + cutCount i (J g))
  rw [Nat.even_iff]
  omega

end
end Aperanton.WilsonHaarContraction4D.WindUndo
