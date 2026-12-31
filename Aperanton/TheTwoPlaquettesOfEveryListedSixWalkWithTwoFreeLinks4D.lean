/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TheSignedResidualOverTheFourthSeparatedWilsonLink4D

/-!
# Every assignment in the two-free-link strip

Match the translated descriptors to the source rectangles and corners
by their exact sets of positive links. Use membership in two plaquettes
both to price the signed rows and to test the older minimum estimate.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.StripCover
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice)
open Aperanton.ChoiceWithASectorOfRankOne4D
  (walkChoice walkChoice_val_of_mem walkChoice_val_of_not_mem)
open Aperanton.SixtyOneSquaresNotFar4D (trP trL candSquare_trL)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D MutuallyFree)
open Aperanton.SixLinksRoundTwoSquares4D (sixWalk)
open Aperanton.SomeLinksOfASquare4D (mem_someLinks)
open Aperanton.WalkRoundTwoSquares4D (mem_map_fst_sixWalk)
open Aperanton.PairsOfTwoPlanes4D
open Aperanton.PairsOfOnePlane4D
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.JointExchange4D
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.PrivateBond (strip)
open Aperanton.WilsonHaarContraction4D.RefreshChoice
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (rest restCharge split_price)
open Aperanton.WilsonHaarContraction4D.PrivateBond (improved_exchange)
open Aperanton.WilsonHaarContraction4D.OffWalk (otherSquare outside)
open Aperanton.WilsonHaarContraction4D.SeparatedDifference (rectangle corner)
open private strip_member strip_size deleted_row from
  Aperanton.APrivateLinkVarianceFloorForTheSignedWilsonExchangeRows4D
open private sixAt from Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "P" => Plaquette3D Λ
local notation "Tag" => ((P × Bool) ⊕ Corner)

private def tag : List ℕ → Tag
  | [0, 0, 2, 1, 1, 3] => .inl ((siteOf 0 0 0, ⟨(0, 1), by decide⟩), false)
  | [0, 0, 4, 1, 1, 5] => .inl ((siteOf 0 0 0, ⟨(0, 2), by decide⟩), false)
  | [0, 2, 1, 4, 3, 5] => .inr ((siteOf 0 0 0, 1), false, false)
  | [0, 2, 1, 5, 3, 4] => .inr ((siteOf 0 0 0, 1), false, true)
  | [0, 2, 2, 1, 3, 3] => .inl ((siteOf 0 0 0, ⟨(0, 1), by decide⟩), true)
  | [0, 2, 4, 1, 5, 3] => .inr ((siteOf 0 1 0, 0), true, false)
  | [0, 2, 4, 3, 1, 5] => .inr ((siteOf 1 0 0, 2), true, false)
  | [0, 2, 5, 1, 4, 3] => .inr ((siteOf 0 1 0, 0), true, true)
  | [0, 3, 4, 1, 5, 2] => .inr ((siteOf 0 3 0, 0), false, false)
  | [0, 3, 4, 2, 1, 5] => .inr ((siteOf 1 0 0, 2), true, true)
  | [0, 3, 5, 1, 4, 2] => .inr ((siteOf 0 3 0, 0), false, true)
  | [0, 4, 1, 2, 5, 3] => .inr ((siteOf 0 0 0, 2), false, false)
  | [0, 4, 1, 3, 5, 2] => .inr ((siteOf 0 0 0, 2), false, true)
  | [0, 4, 2, 5, 1, 3] => .inr ((siteOf 1 0 0, 1), true, false)
  | [0, 4, 4, 1, 5, 5] => .inl ((siteOf 0 0 0, ⟨(0, 2), by decide⟩), true)
  | [0, 5, 2, 4, 1, 3] => .inr ((siteOf 1 0 0, 1), true, true)
  | [2, 2, 4, 3, 3, 5] => .inl ((siteOf 0 0 0, ⟨(1, 2), by decide⟩), false)
  | [2, 4, 4, 3, 5, 5] => .inl ((siteOf 0 0 0, ⟨(1, 2), by decide⟩), true)
  | _ => .inr ((siteOf 0 0 0,0),false,false)

private def sides : Tag → P × Fin 4 × P × Fin 4
  | .inl x => (x.1, plc x.2, fwd x.1 x.2, plc' x.2)
  | .inr x => (cornerP x, cornerI x, cornerS x, cornerI' x)

private def circuit (z : Tag) :=
  sixWalk (sides z).1 (sides z).2.1 (sides z).2.2.1 (sides z).2.2.2

private def shifted (v : Site3D Λ) : Tag → Tag
  | .inl x => .inl (trP v x.1,x.2)
  | .inr x => .inr (trL v x.1,x.2)

private lemma circuit_shift (z : Tag) (v : Site3D Λ) :
    circuit (shifted v z) = (circuit z).map (trStep v) := by
  cases z with
  | inl x =>
    change sixWalk (trP v x.1) (plc x.2) (fwd (trP v x.1) x.2) (plc' x.2) = _
    rw [fwd_trP,sixWalk_trP]
    rfl
  | inr x =>
    have hp : cornerP (trL v x.1,x.2) = trP v (cornerP x) :=
      candSquare_trL v x.1 (dirOne x.1.2,x.2.1)
    have hs : cornerS (trL v x.1,x.2) = trP v (cornerS x) :=
      candSquare_trL v x.1 (dirTwo x.1.2,x.2.2)
    change sixWalk (cornerP (trL v x.1,x.2)) (cornerI x)
      (cornerS (trL v x.1,x.2)) (cornerI' x) = _
    rw [hp,hs,sixWalk_trP]
    rfl

private lemma moves_shift (v : Site3D Λ) (u : Site3D Λ) (ms : List Move) :
    walkOf (u + v) ms = (walkOf u ms).map (trStep v) := by
  induction ms generalizing u with
  | nil => rfl
  | cons m ms ih =>
    have he : stepAt (u + v) m = trStep v (stepAt u m) := by
      by_cases h : m.2 = true
      · simp [stepAt,trStep,trL,h,add_right_comm]
      · simp [stepAt,trStep,trL,h]
    rw [walkOf_cons,walkOf_cons,he,List.map_cons,add_right_comm u v,ih]

private def codes (l : List (E × Bool)) := maskOf (l.map fun s ↦ lcode s.1)

set_option maxHeartbeats 8000000 in
-- Eighteen masks with two marked links, checked at the origin.
private theorem match_origin :
    shapesH.all (fun s ↦ s.2.length != 2 ||
      codes (walkOf (0 : Site3D Λ) (s.1.map moveOfCode)) == codes (circuit (tag s.1))) =
      true := by decide +kernel

private lemma tag_support {d : Desc} (h : d ∈ sixAt 2) :
    ∃ z : Tag, descChoice 11 d = walkChoice 11 (circuit z) := by
  obtain ⟨hd,h2⟩ := List.mem_filter.mp h
  obtain ⟨s,hs,hmem⟩ := List.mem_flatMap.mp hd
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hmem
  change (s.2.length == 2) = true at h2
  have hx := List.all_eq_true.mp match_origin s hs
  have he : codes (walkOf (0 : Site3D Λ) (s.1.map moveOfCode)) = codes (circuit (tag s.1)) := by
    simpa [beq_iff_eq.mp h2] using hx
  have hm (a : E) : a ∈ (walkOf (0 : Site3D Λ) (s.1.map moveOfCode)).map Prod.fst ↔
      a ∈ (circuit (tag s.1)).map Prod.fst := by
    have ht := congrArg (fun n : ℕ ↦ n.testBit (lcode a)) he
    simp only [codes,testBit_maskOf] at ht
    rw [mem_links_iff (w := walkOf _ _) rfl a,mem_links_iff (w := circuit _) rfl a]
    have hu := congrArg (fun b ↦ b = true) ht
    simpa using hu
  let v := siteOf c.1 c.2.1 c.2.2
  refine ⟨shifted v (tag s.1),?_⟩
  have hv : walkOf v (s.1.map moveOfCode) =
      (walkOf (0 : Site3D Λ) (s.1.map moveOfCode)).map (trStep v) := by
    simpa only [zero_add] using moves_shift v 0 (s.1.map moveOfCode)
  have moved (w : List (E × Bool)) :
      (w.map (trStep v)).map Prod.fst = (w.map Prod.fst).map (trL v) := by
    rw [List.map_map,List.map_map]
    rfl
  change walkChoice 11 (walkOf v (s.1.map moveOfCode)) = _
  rw [hv,circuit_shift]
  funext e
  have mem : e ∈ ((walkOf (0 : Site3D Λ) (s.1.map moveOfCode)).map (trStep v)).map Prod.fst ↔
      e ∈ ((circuit (tag s.1)).map (trStep v)).map Prod.fst := by
    rw [moved,moved,List.mem_map,List.mem_map]
    simp_rw [hm]
  apply Fin.ext
  by_cases h : e ∈ ((circuit (tag s.1)).map (trStep v)).map Prod.fst
  · exact (walkChoice_val_of_mem (mem.mpr h)).trans (walkChoice_val_of_mem h).symm
  · exact (walkChoice_val_of_not_mem (mt mem.mp h)).trans (walkChoice_val_of_not_mem h).symm


def first (z : Tag) := (sides z).1
def second (z : Tag) := (sides z).2.2.1
def index (z : Tag) := walkChoice 11 (circuit z)

theorem covered {m : Pattern} (h : m ∈ strip) : ∃ z, m = index z := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact tag_support hd

private lemma edge {z : Tag} {e : E} (he : e ∈ support (index z)) :
    (∃ i, plaqLinks3D (first z) i = e) ∨ (∃ i, plaqLinks3D (second z) i = e) := by
  have hw : e ∈ (circuit z).map Prod.fst := by
    by_contra ha
    have hu : index z e = 0 := Fin.ext (walkChoice_val_of_not_mem (N := 11) ha)
    simp [support,hu] at he
  rcases (mem_map_fst_sixWalk _ _ _ _ _).mp hw with h|h
  · obtain ⟨i,_,hi⟩ := mem_someLinks.mp h
    exact Or.inl ⟨i,hi⟩
  · obtain ⟨i,_,hi⟩ := mem_someLinks.mp h
    exact Or.inr ⟨i,hi⟩

private lemma at_most_one (p : P) {A : Finset E} (ha : MutuallyFree A) :
    ∃ e : E, ∀ i, plaqLinks3D p i ∈ A → plaqLinks3D p i = e := by
  by_cases h : ∃ i, plaqLinks3D p i ∈ A
  · obtain ⟨j,hj⟩ := h
    exact ⟨plaqLinks3D p j,fun i hi ↦ congrArg _ (ha p i j hi hj)⟩
  exact ⟨plaqLinks3D p 0,fun i hi ↦ (h ⟨i,hi⟩).elim⟩

theorem two_links {m : Pattern} (hm : m ∈ strip) {A : Finset E} (ha : MutuallyFree A)
    (hs : A ⊆ support m) : A.card ≤ 2 := by
  obtain ⟨z,rfl⟩ := covered hm
  obtain ⟨a,ha'⟩ := at_most_one (first z) ha
  obtain ⟨b,hb'⟩ := at_most_one (second z) ha
  have h : A ⊆ {a,b} := by
    intro e he
    rcases edge (hs he) with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact Finset.mem_insert.mpr (Or.inl (ha' i he))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (hb' i he)))
  exact (Finset.card_le_card h).trans ((Finset.card_insert_le _ _).trans (by simp))

private lemma tariff (k : ℕ) (hk : k ≤ 2) : 0.531 ≤ estimate k := by
  interval_cases k <;> norm_num [estimate,secondPrice,endpoint]

theorem expensive {m n : Pattern} (hm : m ∈ strip) (hn : n ∈ strip) :
    0.23526^12 * 0.531^2 ≤ bestPrice m n := by
  classical
  have h : (0.531:ℝ)^2 ≤ best m n := by
    unfold best
    refine Finset.le_inf' ⟨_,empty_choice m n⟩ _ ?_
    rintro ⟨A,B⟩ hab
    simp only [candidates,Finset.mem_filter] at hab
    obtain ⟨h₁,h₂⟩ := hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h₁
    have hx : MutuallyFree A := fun q i j hi hj ↦ h₂ q i j
      (Finset.mem_union_left _ hi) (Finset.mem_union_left _ hj)
    have hy : MutuallyFree B := fun q i j hi hj ↦ h₂ q i j
      (Finset.mem_union_right _ hi) (Finset.mem_union_right _ hj)
    have hA := tariff _ (two_links hm hx (fun _ h ↦
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp ha h)).1))
    have hB := tariff _ (two_links hn hy (fun _ h ↦
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hb h)).1))
    rw [sq]
    exact mul_le_mul hA hB (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.531).trans hA)
  rw [bestPrice,(strip_member hm).2.1,(strip_member hn).2.1,← pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) fundamental_window.1 12) h
    (sq_nonneg _) (pow_nonneg ((by norm_num : (0:ℝ) ≤ 0.23526).trans fundamental_window.1) _)

open scoped Classical in
def retained := (strip ×ˢ strip).filter (fun p ↦ p ∈ rest)

theorem retained_count : 1312128 ≤ retained.card := by
  classical
  have hrow (m) (hm : m ∈ strip) : 1139 ≤ (strip.filter (fun n ↦ (m, n) ∈ rest)).card := by
    have h := Finset.card_filter_add_card_filter_not (s := strip) (fun n ↦ (m, n) ∈ rest)
    rw [strip_size] at h
    have hp := deleted_row hm
    omega
  have h := Finset.sum_le_sum (s := strip) hrow
  rw [Finset.sum_const,strip_size] at h
  unfold retained
  simp_rw [Finset.card_filter] at h ⊢
  rw [Finset.sum_product]
  exact h

open scoped Classical in
private lemma restrict_cost (R : Finset (Pattern × Pattern)) (S : Finset Pattern)
    (hs : S ⊆ strip) :
    let I := (S ×ˢ S).filter fun p ↦ p ∈ R
    let J := R.filter fun p ↦ p.1 ∈ listedCycles ∧ p.2 ∈ listedCycles
    (I.card : ℝ) * (0.23526^12 * 0.531^2) ≤ ∑ p ∈ J, bestPrice p.1 p.2 := by
  classical
  intro I J
  have hsub : I ⊆ J := by
    intro p hp
    simp only [I, Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_filter.mpr ⟨hp.2,(strip_member (hs hp.1.1)).1,(strip_member (hs hp.1.2)).1⟩
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p h _ ↦ ?_)
  · exact Finset.sum_le_sum fun p h ↦ by
      simp only [I, Finset.mem_filter, Finset.mem_product] at h
      exact expensive (hs h.1.1) (hs h.1.2)
  · simp only [J, Finset.mem_filter] at h
    exact (actualCell_nonneg _ _).trans (price_le h.2.1 h.2.2)

/-- A lower bound on the older upper estimate. No lower bound on the
physical mixed covariance is inferred from this comparison. -/
theorem obstruction : (0.010635119093 : ℝ) ≤ envelope := by
  have hn : 0 ≤ ∑ p ∈ untouched, actualCell p.1 p.2 :=
    Finset.sum_nonneg fun _ _ ↦ actualCell_nonneg _ _
  unfold envelope
  refine le_trans ?_ (le_add_of_nonneg_left hn)
  have hcard : (1312128:ℝ) ≤ retained.card := by exact_mod_cast retained_count
  calc
    _ ≤ (1312128:ℝ) * (0.23526^12 * 0.531^2) := by norm_num
    _ ≤ (retained.card : ℝ) * (0.23526^12 * 0.531^2) :=
      mul_le_mul_of_nonneg_right hcard (by norm_num)
    _ ≤ _ := restrict_cost rest strip (Finset.Subset.refl _)

open scoped Classical in
private lemma difference_nn (R : Finset (Pattern × Pattern)) :
    0 ≤ ∑ p ∈ R.filter (fun p ↦ p.1 ∈ listedCycles ∧ p.2 ∈ listedCycles),
      (bestPrice p.1 p.2 - actualCell p.1 p.2) := by
  refine Finset.sum_nonneg fun p h ↦ ?_
  simp only [Finset.mem_filter] at h
  exact sub_nonneg.mpr (price_le h.2.1 h.2.2)

private lemma pair_nn (S T : Finset Pattern) : 0 ≤ pairAmount S T :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ actualCell_nonneg _ _

set_option maxHeartbeats 1800000 in
-- Expand the complete mixed square and its ordered debits at the common density.
/-- Withdraw the exact loss once. The mismatch and the surplus of the
full denominator are separate, and neither is included here. -/
theorem signed_obstruction :
    0.00239898984 ≤ 1.401 * (envelope - 0.000410195620) - loss 0.401 / sliceTotal^4 := by
  have hu : restCharge ≤ envelope := by
    rw [← ledger]
    exact le_add_of_nonneg_right (difference_nn rest)
  have hq : otherSquare ≤ envelope + 0.000440712458 := by
    have h := outside_high_paid
    rw [split_square,split_rest] at h
    linarith only [h,diagonal_bound,improved_exchange,split_price,hu]
  have hm : 0 ≤ mixed := pair_nn outside fourList
  have hz : 0 < sliceTotal := common_probability.1
  rw [loss_eq,mul_div_cancel_left₀ _ (pow_ne_zero 4 hz.ne')]
  linarith only [hq,hm,obstruction,selected_bound]


open private subset_price from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D
open Aperanton.WilsonHaarContraction4D.SixEightExchange (retained_exact)
open Aperanton.RaisedWilsonPairs4D (taylorTotal)

open scoped Classical in
private def chooseTag (m : Pattern) : Tag :=
  if h : m ∈ strip then Classical.choose (covered h) else tag []

def misses (m n : Pattern) : Prop :=
  (∀ k, (n (plaqLinks3D (first (chooseTag m)) k) : ℕ) = 0) ∧
  (∀ k, (n (plaqLinks3D (second (chooseTag m)) k) : ℕ) = 0)

open scoped Classical in
def partners (m : Pattern) (T : Finset Pattern) :=
  T.filter (fun n ↦ (m, n) ∈ rest ∧ misses m n)

open scoped Classical in
def paid (T : Finset Pattern) :=
  (strip ×ˢ T).filter (fun p ↦ p.2 ∈ partners p.1 T)

def leftover := rest \ paid (middleList 194)

def unpaid := ∑ p ∈ leftover, actualCell p.1 p.2

open scoped Classical in
private lemma cut_subset (S T : Finset Pattern) (R : Finset (Pattern × Pattern))
    (f : Pattern → Pattern → Prop) :
    ((S ×ˢ T).filter (fun p ↦ p.2 ∈ T.filter (fun n ↦ (p.1, n) ∈ R ∧ f p.1 n))) ⊆ R := by
  rintro ⟨m,n⟩ h
  simp only [Finset.mem_filter] at h
  exact h.2.2.1

theorem account :
    unpaid + (∑ p ∈ paid (middleList 194), actualCell p.1 p.2) = restCharge := by
  exact Finset.sum_sdiff (cut_subset strip (middleList 194) rest misses)

private lemma one_way (m : Pattern) (hm : m ∈ strip) (T : Finset Pattern) :
    (∑ n ∈ partners m T, actualCell m n) ≤
      fundamental ^ 6 * Real.sqrt (pairAmount T T) * 0.0695797 := by
  classical
  have hchoose : m = index (chooseTag m) := by
    rw [chooseTag,dite_eq_left hm]
    exact Classical.choose_spec (covered hm)
  let S := partners m T
  have h₁ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D (first (chooseTag m)) k) : ℕ) = 0 :=
    fun _ hn ↦ (Finset.mem_filter.mp hn).2.2.1
  have h₂ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D (second (chooseTag m)) k) : ℕ) = 0 :=
    fun _ hn ↦ (Finset.mem_filter.mp hn).2.2.2
  have h (z : Tag) (h₁ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D (first z) k) : ℕ) = 0)
      (h₂ : ∀ n ∈ S, ∀ k, (n (plaqLinks3D (second z) k) : ℕ) = 0) :
      (∑ n ∈ S, (actualCell n (index z) + actualCell (index z) n)) ≤
        2 * fundamental ^ 6 * Real.sqrt (pairAmount S S) * 0.0695797 := by
    cases z with
    | inl x => exact rectangle x S h₁ h₂
    | inr x => exact corner x S h₁ h₂
  have he := h (chooseTag m) h₁ h₂
  rw [← hchoose] at he
  simp only [fun n ↦ actualCell_comm n m, Finset.sum_add_distrib] at he
  have hsub : S ⊆ T := Finset.filter_subset _ _
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (subset_price hsub)) (by positivity : 0 ≤ fundamental ^ 6))
      (by norm_num : (0:ℝ) ≤ 0.0695797)
  change (∑ n ∈ S, actualCell m n) ≤ _
  exact le_trans (by linarith only [he]) ht

/-- One direction per ordered cell. When both directions qualify they
appear in different rows. If only one qualifies, the other stays outside. -/
theorem strip_price (T : Finset Pattern) :
    (∑ p ∈ paid T, actualCell p.1 p.2) ≤ 0.013594 * Real.sqrt (pairAmount T T) := by
  classical
  have eq : (∑ p ∈ paid T, actualCell p.1 p.2) =
      ∑ m ∈ strip, ∑ n ∈ partners m T, actualCell m n := by
    rw [paid,Finset.sum_filter,Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have he : T.filter (fun n ↦ n ∈ partners m T) = partners m T := by
      ext n
      simp [partners]
    rw [← Finset.sum_filter,he]
  rw [eq]
  refine (Finset.sum_le_sum (fun m hm ↦ one_way m hm T)).trans ?_
  rw [Finset.sum_const,strip_size,nsmul_eq_mul]
  have h := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 0.23526).trans fundamental_window.1)
    fundamental_window.2 6
  have hx := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (pairAmount T T))
  push_cast
  linarith only [hx,Real.sqrt_nonneg (pairAmount T T)]

private lemma band_eq : bandPrice = pairAmount (middleList 194) (middleList 194) := by
  rw [bandPrice,band,← retained_exact,Finset.sum_product,pairAmount]

theorem residual :
    restCharge ≤ unpaid + 0.013594 * Real.sqrt (restCharge + 0.000440711458) := by
  have hband : bandPrice ≤ restCharge + 0.000440711458 := by
    rw [split_square,split_rest]
    linarith only [diagonal_bound,improved_exchange,split_price]
  rw [band_eq] at hband
  exact le_trans (le_of_eq account.symm) (add_le_add le_rfl
    ((strip_price _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hband) (by norm_num))))

private lemma budget :
    0.044746 * (restCharge - 0.000410195620) ≤ 0.05834 * (unpaid - 0.0000136544) := by
  have hn : 0 ≤ restCharge := Finset.sum_nonneg fun _ _ ↦ actualCell_nonneg _ _
  have hv := Real.sq_sqrt (show 0 ≤ restCharge + 0.000440711458 by linarith)
  linarith only [residual, hv, sq_nonneg (Real.sqrt (restCharge + 0.000440711458) - 0.02917)]

set_option maxHeartbeats 1600000 in
-- Carry the mismatch, the four-period credit and the signed loss through the square-root bound.
theorem signed_residual :
    0.044746 * (0.401 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * denominatorSurplus) + vacuum ^ 2 * loss 0.401) ≤
      0.05834 * 1.401 * (vacuum ^ 2 * sliceTotal ^ 4) * (unpaid - 0.0000136544) := by
  refine (mul_le_mul_of_nonneg_left PrivateBond.joint_after_private (by norm_num :
    (0 : ℝ) ≤ 0.044746)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left budget
    (by positivity : 0 ≤ vacuum ^ 2 * sliceTotal ^ 4)]

/-- A sufficient residual in the original units, without dropping the
high tail or debiting the exchange estimate a second time. -/
theorem endpoint_of_unpaid (hu : unpaid ≤ 0.0000136544) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply PrivateBond.endpoint_of_price
  linarith only [budget,hu]

end
end Aperanton.WilsonHaarContraction4D.StripCover
