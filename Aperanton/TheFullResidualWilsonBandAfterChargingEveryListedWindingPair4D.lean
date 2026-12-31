/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OnlyTwoFaceStripsRemainInTheSixBySixWilsonContactWindow4D

/-!
# No unlisted six-step cell can escape through the winding cut

Use the parity of the remaining bonds to extend an open trail.
Minimality makes the first closed trail exhaustive. Recover the actual
spin assignment from the closed-walk orbit, without choosing either
orientation as a new summand.
-/

set_option autoImplicit false
set_option maxRecDepth 520
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.WindStratum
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
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
  (stepSrc stepDst Chained)
open Aperanton.ClosedTrailsOnTheSlice4D (linkSet linkSet_of_mem_orbit closedNB_of_chained)
open Aperanton.ClosedTrailsOfFourSteps4D (mem_orbit_six)
open Aperanton.WilsonHaarContraction4D.SixRows (circuit balanced sixth)
open Aperanton.WilsonHaarContraction4D.WindBand (strip_only uncharged)
open private in_six from Aperanton.TheDirectedSkewAndTwoFaceWilsonRowsWithTheHiddenHinge4D
open private side_no_loop touches from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private on_step from
  Aperanton.TheDistanceOfASixLinkWilsonSkewRowFromATouchingStrip4D
open private support_J from
  Aperanton.TheCostOfEveryFourLinkExchangeAmongTheListedWilsonHexagonsAndOctagons4D
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "V" => Site3D Λ
local notation "J" => descChoice 11




local notation "W" => (List (E × Bool))

private def deg (S : Finset E) (z : V) : ℕ :=
  ∑ e ∈ S, if touches z e then 1 else 0

private def ends (S : Finset E) (a b : V) : Prop :=
  ∀ z, Even (deg S z + (if z = a then 1 else 0) + (if z = b then 1 else 0))

private lemma start {S : Finset E} {a b : V} (h : ends S a b) (hh : a ≠ b) :
    ∃ x : E × Bool, x.1 ∈ S ∧ stepSrc x = a := by
  have hz := h a
  rw [Nat.even_iff,ite_eq_left rfl,ite_eq_right hh] at hz
  by_contra hx
  have hd : deg S a = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ite_eq_right ?_
    rintro (ha|ha)
    · exact hx ⟨(e,false),he,ha.symm⟩
    exact hx ⟨(e,true),he,ha.symm⟩
  omega

private lemma remove {S : Finset E} {x : E × Bool} (hx : x.1 ∈ S)
    {b : V} (h : ends S (stepSrc x) b) : ends (S.erase x.1) (stepDst x) b := by
  intro z
  have hz := h z
  have he : deg S z = (if touches z x.1 then 1 else 0) + deg (S.erase x.1) z :=
    (Finset.add_sum_erase S (fun e ↦ if touches z e then 1 else 0) hx).symm
  have ht : (if touches z x.1 then 1 else 0 : ℕ) =
      (if z = stepSrc x then 1 else 0) + (if z = stepDst x then 1 else 0) := by
    rcases x with ⟨e,d⟩
    have hu := side_no_loop e.1 e.2
    cases d <;> simp only [touches,stepSrc,stepDst,Bool.false_eq_true,ite_false,ite_true] <;>
      split_ifs <;> first | rfl | grind
  rw [Nat.even_iff,he,ht] at hz
  rw [Nat.even_iff]
  omega

private lemma less {S : Finset E} {x : E × Bool} {l : W} :
    S \ linkSet (x :: l) = (S.erase x.1) \ linkSet l := by
  ext e
  simp only [Finset.mem_sdiff,Finset.mem_erase,linkSet,List.mem_toFinset,
    List.map_cons,List.mem_cons]
  tauto

private lemma extend (S : Finset E) (a b : V) (h : ends S a b) :
    ∃ l : W, Chained a l b ∧ (l.map Prod.fst).Nodup ∧ linkSet l ⊆ S ∧
      balanced (S \ linkSet l) := by
  by_cases he : a = b
  · subst b
    refine ⟨[],rfl,List.nodup_nil,by simp [linkSet],?_⟩
    simp only [linkSet,List.map_nil,List.toFinset_nil,Finset.sdiff_empty]
    intro z
    have hz := h z
    rw [Nat.even_iff] at hz
    change Even (deg S z)
    rw [Nat.even_iff]
    omega
  obtain ⟨x,hx,rfl⟩ := start h he
  obtain ⟨l,hc,hn,hs,hb⟩ := extend (S.erase x.1) (stepDst x) b (remove hx h)
  refine ⟨x::l,⟨rfl,hc⟩,List.nodup_cons.mpr ⟨?_,hn⟩,?_,by rw [less]; exact hb⟩
  · intro hm
    exact Finset.notMem_erase _ _ (hs (List.mem_toFinset.mpr hm))
  intro e he
  rcases List.mem_cons.mp (List.mem_toFinset.mp he) with he|he
  · exact he.symm ▸ hx
  exact (Finset.mem_erase.mp (hs (List.mem_toFinset.mpr he))).2
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hx

theorem exhaust {S : Finset E} (hs : circuit S) :
    ∃ (a : V) (l : W), Chained a l a ∧ (l.map Prod.fst).Nodup ∧ linkSet l = S := by
  obtain ⟨e,he⟩ := hs.1
  let x : E × Bool := (e,false)
  have h₀ : ends S (stepSrc x) (stepSrc x) := by
    intro z
    have hz : Even (deg S z) := hs.2.1 z
    rw [Nat.even_iff] at hz ⊢
    omega
  obtain ⟨l,hc,hn,hl,hb⟩ := extend (S.erase e) (stepDst x) (stepSrc x)
    (remove (x := x) he h₀)
  have hx : e ∉ linkSet l := fun h ↦ Finset.notMem_erase _ _ (hl h)
  have hh : S.erase e \ linkSet l = ∅ := by
    by_contra h
    have heq := hs.2.2 _ (Finset.sdiff_subset.trans (Finset.erase_subset e S))
      (Finset.nonempty_iff_ne_empty.mpr h) hb
    exact Finset.notMem_erase e S (Finset.mem_sdiff.mp (heq.symm ▸ he :
      e ∈ S.erase e \ linkSet l)).1
  have hl' : linkSet l = S.erase e :=
    Finset.Subset.antisymm hl (Finset.sdiff_eq_empty_iff_subset.mp hh)
  refine ⟨stepSrc x,x::l,⟨rfl,hc⟩,List.nodup_cons.mpr
    ⟨fun h ↦ hx (List.mem_toFinset.mpr h),hn⟩,?_⟩
  change ((e :: l.map Prod.fst).toFinset : Finset E) = S
  rw [List.toFinset_cons,show (l.map Prod.fst).toFinset = S.erase e from hl',
    Finset.insert_erase he]

theorem degree_six {m n : Pattern} (hn : actualCell m n ≠ 0) (hd : labelDegree m = 6) :
    m ∈ six := by
  obtain ⟨hc,hs,hb,_⟩ := sixth hn hd
  obtain ⟨a,l,hc',hn',he⟩ := exhaust hs
  have hl : l.length = 6 := by
    rw [← hc,← he,linkSet,List.toFinset_card_of_nodup hn',List.length_map]
  obtain ⟨d,hd,ht⟩ := mem_orbit_six hl (closedNB_of_chained hc' hn')
  have heq : support (J d) = support m := by
    rw [support_J]
    exact (linkSet_of_mem_orbit ht).symm.trans he
  have hJ : J d = m := by
    funext e
    apply Fin.ext
    rw [on_step,heq,hb]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,hd,hJ⟩)

theorem characterized {m : Pattern} : m ∈ six ↔
    labelDegree m = 6 ∧ ∃ n, actualCell m n ≠ 0 := by
  constructor
  · intro h
    have hh := WholeSixCheck.member h
    exact ⟨hh.1,m,ne_of_gt (lt_of_lt_of_le (by norm_num) hh.2)⟩
  rintro ⟨hd,n,h⟩
  exact degree_six h hd

theorem physical_strip {m n : Pattern} (hp : (m, n) ∈ uncharged)
    (hm : labelDegree m = 6) (hn : labelDegree n = 6) (hc : actualCell m n ≠ 0) :
    m ∈ signedStrip ∧ n ∈ signedStrip :=
  strip_only (degree_six hc hm) (degree_six (n := m) (by rw [actualCell_comm]; exact hc) hn) hp

open scoped Classical in
def other := uncharged.filter fun p ↦ ¬ (labelDegree p.1 = 6 ∧ labelDegree p.2 = 6)
def strips := uncharged ∩ (signedStrip ×ˢ signedStrip)

private lemma six_strip {m : Pattern} (hm : m ∈ signedStrip) : labelDegree m = 6 := by
  have h : m ∈ six := by
    rw [signedStrip_eq] at hm
    exact in_six (f := 2) hm
  exact (WholeSixCheck.member h).1

theorem separate : Disjoint strips other := by
  classical
  rw [Finset.disjoint_left]
  rintro ⟨m,n⟩ h h'
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp (Finset.mem_inter.mp h).2
  exact (Finset.mem_filter.mp h').2 ⟨six_strip hm,six_strip hn⟩

theorem split_price : chargeOn uncharged = chargeOn strips + chargeOn other := by
  classical
  have hs : strips ∪ other ⊆ uncharged :=
    Finset.union_subset Finset.inter_subset_left (Finset.filter_subset _ _)
  have ht : chargeOn (strips ∪ other) = chargeOn uncharged := by
    apply Finset.sum_subset hs
    rintro ⟨m,n⟩ h hh
    by_contra hn
    apply hh
    by_cases hd : labelDegree m = 6 ∧ labelDegree n = 6
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨h,Finset.mem_product.mpr (physical_strip h hd.1 hd.2 hn)⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,hd⟩)
  exact ht.symm.trans (Finset.sum_union separate)

theorem remaining_limits {m n : Pattern} (h : (m, n) ∈ other) :
    (labelDegree m = 6 ∧ labelDegree n ≠ 6 ∧ labelDegree n < 74) ∨
    (labelDegree m = 8 ∧ labelDegree n < 76) ∨
    (labelDegree n = 6 ∧ labelDegree m ≠ 6 ∧ labelDegree m < 74) ∨
    (labelDegree n = 8 ∧ labelDegree m < 76) := by
  classical
  obtain ⟨h,hd⟩ := Finset.mem_filter.mp h
  have hc : (m, n) ∈ contacts :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).1).1).1
  have hx := Finset.mem_sdiff.mp hc
  have hh : (m, n) ∈ Rooted.leftOver :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx.1,hx.2⟩
  have ht := Rooted.contact_limit hh hx.1
  change ¬ (labelDegree m = 6 ∧ labelDegree n = 6) at hd
  omega

theorem exact_balance : SkewStripBound.remaining =
    0.77745 * (chargeOn entries + chargeOn strips + chargeOn other) + chargeOn (sixUp square) := by
  rw [WindBalance.exact_price]
  change _ + (0.77745 * chargeOn uncharged + _) = _
  rw [split_price]
  ring

open Aperanton.WilsonHaarContraction4D.AllSlabs (surplus)
open Aperanton.WilsonHaarContraction4D.JointTransfer (loss)
open Aperanton.WilsonHaarContraction4D.RepeatedRows (absorbed exact_cost)

def balance := 0.77745 * (chargeOn strips + chargeOn other) + chargeOn (sixUp square)

theorem feedback :
    0.0652384720077 * (weight contacts square - 0.00034440519) ≤
      0.06605717 * (balance - 0.000118075025) := by
  have hp : chargeOn (SkewBound.live ∩ skewRows.offDiag) ≤ 0.000020675145 :=
    (charge_mono Finset.inter_subset_right).trans SkewBound.price.le
  unfold balance
  linarith only [absorbed,exact_cost,DisjointSkew.with_square,DisjointSkew.directed_upper,
    SkewBound.ledger,hp,SkewStripBound.exact_price,SkewStripBound.both,exact_balance,
    WindBalance.charge]

set_option maxHeartbeats 580000 in
-- Carry the original signed comparison through the single feedback absorption.
theorem signed_image :
    0.0652384720077 * (0.06605317 * (0.598 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * surplus) + vacuum ^ 2 * loss 0.598)) ≤
      0.0767 * 1.598 * (vacuum ^ 2 * sliceTotal ^ 4) *
        (1.28627 * (0.06605717 * (balance - 0.000118075025))) := by
  refine (mul_le_mul_of_nonneg_left Rooted.signed (by norm_num :
    (0:ℝ) ≤ 0.0652384720077)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left feedback
    (by norm_num : (0:ℝ) ≤ 1.28627))
    (show 0 ≤ 0.0767 * 1.598 * (vacuum ^ 2 * sliceTotal ^ 4) by positivity)
  change _ * (_ * (1.28627 * (weight contacts square - _))) ≤ _
  exact le_trans (le_of_eq (by ring)) hh

end
end Aperanton.WilsonHaarContraction4D.WindStratum
