import Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D

/-!
# Four changes of the spin labels in the listed part of the interacting Wilson square

A nonzero ordered cell at distance four determines a plaquette. For a six-step
row we count those plaquettes by their intersection with the row, retaining
both directions of each exchange to an eight-step row. For the eight-step
square we charge each replacement to its two lost edges. Only distinct
patterns are removed. No partition function is replaced by product Haar.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.JointExchange4D
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CyclesFourSixOnTheTorus4D Aperanton.CyclesEightOnTheTorus4D
open Aperanton.PairCeilingsFourSix4D (sHit)
open Aperanton.PairSumFourSix4D
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice)
open Aperanton.ChoiceWithASectorOfRankOne4D (walkChoice_val_of_mem walkChoice_val_of_not_mem)
open Aperanton.LengthsSixAndEightPaid4D (descsK spec_of_mem_descsK length_descsK spec_of_mem_filter)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (card_plaquettes_side_four)
open Aperanton.CutLayerLessTheFourLinkWalks4D (sqLinks mem_sqLinks sq_links_ne)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (starSet mem_starSet)
open Aperanton.FourSquaresOfALink4D (card_starSet_le)
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.WilsonHaarContraction4D.SixEightExchange (gram_cell reduced retained_exact)
open Aperanton.WilsonHaarContraction4D.EndpointCycles (four_odd_face)
open Aperanton.WilsonHaarContraction4D.JointTransfer
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open private sixAt eightAt six_valid union_cost bill valid from
  Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open Aperanton.RaisedWilsonPairs4D (taylorTotal)
noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "J" => descChoice 11
local notation "E" => Link3D Λ
local notation "P" => Plaquette3D Λ

private lemma card_links (p : P) : (sqLinks p).card = 4 := by
  obtain ⟨a,b,c,d,e,f⟩ := sq_links_ne p
  simp [sqLinks,a,b,c,d,e,f]

private lemma shape {m : Pattern} (hm : m ∈ listedCycles) :
    binary (support m) = m ∧ ((support m).card = 6 ∨ (support m).card = 8) := by
  have key (l : List Desc) (hh : ∀ d ∈ l, goodD d = true ∧
      (d.mvs.length = 6 ∨ d.mvs.length = 8)) (ha : m ∈ keys l) :
      binary (support m) = m ∧ ((support m).card = 6 ∨ (support m).card = 8) := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have he : binary (support (J d)) = J d := by
      funext e
      by_cases h : e ∈ (walkD d).map Prod.fst
      · have hu : J d e = 1 := Fin.ext (walkChoice_val_of_mem (N := 11) h)
        simp [binary,support,hu]
      · have hu : J d e = 0 := Fin.ext (walkChoice_val_of_not_mem (N := 11) h)
        simp [binary,support,hu]
    refine ⟨he,?_⟩
    rw [← binary_degree,he,walk_degree (hh d hd).1]
    exact (hh d hd).2
  have h₆ (f : ℕ) (d : Desc) (hd : d ∈ sixAt f) :
      goodD d = true ∧ (d.mvs.length = 6 ∨ d.mvs.length = 8) :=
    ⟨(six_valid f d hd).1,Or.inl (six_valid f d hd).2.2.1⟩
  have h₈ (f : ℕ) (d : Desc) (hd : d ∈ eightAt f) :
      goodD d = true ∧ (d.mvs.length = 6 ∨ d.mvs.length = 8) :=
    ⟨(spec_of_mem_filter (f := f) hd).1,Or.inr (spec_of_mem_filter (f := f) hd).2.2.1⟩
  simp only [listedCycles,Finset.mem_union] at hm
  rcases hm with ((((ha|ha)|ha)|ha)|ha)|ha
  · exact key _ (h₆ 2) ha
  · exact key _ (h₆ 3) ha
  · exact key _ (h₆ 4) ha
  · exact key _ (h₈ 3) ha
  · refine key _ ?_ ha
    intro d hd
    rcases List.mem_append.mp hd with hd|hd
    · exact h₈ 4 _ hd
    · exact ⟨(spec_of_mem_descsK hd).1,Or.inr (spec_of_mem_descsK hd).2.2.1⟩
  · exact key _ (h₈ 5) ha

def exchange (m n : Pattern) : Prop :=
  ∃ p : P, (support m \ support n) ∪ (support n \ support m) = sqLinks p

private lemma binary_changes {m n : Pattern} (hm : m ∈ listedCycles)
    (hn : n ∈ listedCycles) :
    (support m \ support n) ∪ (support n \ support m) = oddEdges m n ∧
      labelDistance m n = (oddEdges m n).card := by
  have vals (a) (ha : a ∈ listedCycles) (e : E) : (a e : ℕ) ≤ 1 := by
    have hf := congrFun (shape ha).1 e
    rw [← hf]
    unfold binary
    split <;> decide
  constructor
  · ext e
    have h₁ := vals _ hm e
    have h₂ := vals _ hn e
    simp only [Finset.mem_union,Finset.mem_sdiff,support,oddEdges,Finset.mem_filter,
      Finset.mem_univ,true_and]
    omega
  · unfold labelDistance oddEdges
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro e _
    have h₁ := vals _ hm e
    have h₂ := vals _ hn e
    unfold Nat.dist
    split <;> omega

theorem distance_four_listed {m n : Pattern} (hm : m ∈ listedCycles)
    (hn : n ∈ listedCycles) (hc : actualCell m n ≠ 0) :
    labelDistance m n = 4 ↔ exchange m n := by
  obtain ⟨hs,hd⟩ := binary_changes hm hn
  rw [hd]
  constructor
  · intro h
    obtain ⟨p,hp⟩ := four_odd_face hc h
    exact ⟨p,hs.trans hp⟩
  · rintro ⟨p,hp⟩
    rw [← hs,hp,card_links]

private lemma support_J (d : Desc) :
    support (J d) = ((walkD d).map Prod.fst).toFinset := by
  ext e
  rw [List.mem_toFinset]
  by_cases h : e ∈ (walkD d).map Prod.fst
  · have hu : J d e = 1 := Fin.ext (walkChoice_val_of_mem (N := 11) h)
    simp [support,h,hu]
  · have hu : J d e = 0 := Fin.ext (walkChoice_val_of_not_mem (N := 11) h)
    simp [support,h,hu]

private lemma reverse_exchange {m n : Pattern} (h : exchange m n) : exchange n m := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,(Finset.union_comm _ _).trans hp⟩

def degreeLoss (m n : Pattern) := (support m \ support n).card

private theorem four_differences {m n : Pattern} (h : exchange m n) :
    degreeLoss m n + degreeLoss n m = 4 := by
  obtain ⟨p,hp⟩ := h
  have hd : Disjoint (support m \ support n) (support n \ support m) :=
    Finset.disjoint_left.mpr fun _ ha hb ↦
      (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  rw [degreeLoss,degreeLoss,← Finset.card_union_of_disjoint hd,hp,card_links]

open private winding_replacement four_walk_size from
  Aperanton.ExclusionOfHigherSpinsAtTheSixToEightWilsonExchange4D
open Aperanton.CutLayerLessTheFourLinkWalks4D (lnLinks)
private def beforeWrap : Desc := ⟨0,0,0,[0,0,2,1,1,3],[0,1]⟩
private def afterWrap : Desc := ⟨0,0,0,[0,0,2,1,1,2,2,2],[0,1,5,6]⟩

set_option maxHeartbeats 2200000 in
-- Test a winding exchange against the two finite lists by kernel reduction.
/-- Both actual descriptor lists contain the winding replacement.
It contributes zero in both orders at the interacting endpoint. -/
theorem winding_control :
    ∃ m ∈ listedCycles, ∃ n ∈ listedCycles,
      labelDegree m = 6 ∧ labelDegree n = 8 ∧ labelDistance m n = 4 ∧
      oddEdges m n = lnLinks (1,0,0) ∧ actualCell m n = 0 ∧ actualCell n m = 0 := by
  have hs : beforeWrap ∈ sixAt 2 := by
    refine List.mem_filter.mpr ⟨?_,rfl⟩
    unfold descsH ofShapes
    exact List.mem_flatMap.mpr ⟨([0,0,2,1,1,3],[0,1]),List.mem_cons_self,
      List.mem_map.mpr ⟨(0,0,0),by decide +kernel,rfl⟩⟩
  have ht : afterWrap ∈ eightAt 4 := by
    refine List.mem_filter.mpr ⟨?_,rfl⟩
    have hf : ([0,0,2,1,1,2,2,2],[0,1,5,6]) ∈ shapesO := by
      unfold shapesO
      exact List.mem_map.mpr ⟨166952304, by decide +kernel, rfl⟩
    unfold descsO ofShapes
    exact List.mem_flatMap.mpr ⟨_,hf,List.mem_map.mpr ⟨(0,0,0),by decide +kernel,rfl⟩⟩
  have hm : J beforeWrap ∈ listedCycles := by
    simp only [listedCycles,Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨_,hs,rfl⟩))))))
  have hn : J afterWrap ∈ listedCycles := by
    simp only [listedCycles,Finset.mem_union]
    exact Or.inl (Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨_, List.mem_append.mpr (Or.inl ht), rfl⟩)))
  obtain ⟨hu,hv⟩ := binary_changes hm hn
  have hd : oddEdges (J beforeWrap) (J afterWrap) = lnLinks (1,0,0) := by
    rw [← hu,support_J,support_J]
    decide +kernel
  have hz := winding_replacement _ _ _ hd
  refine ⟨_,hm,_,hn,(walk_degree (six_valid 2 _ hs).1).trans rfl,
    (walk_degree (spec_of_mem_filter (f := 4) ht).1).trans rfl,?_,hd,hz,?_⟩
  · rw [hv,hd]
    exact four_walk_size (Sum.inr (1,0,0))
  · rw [actualCell_comm,hz]


private lemma undo_face (S T : Finset E) :
    (S \ ((S \ T) ∪ (T \ S))) ∪ (((S \ T) ∪ (T \ S)) \ S) = T := by
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

private lemma lost_on (S T : Finset E) :
    S \ ((S \ T) ∪ (T \ S)) = T ∩ S := by
  ext a
  simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
  tauto

open scoped Classical in
def neighbors (m : Pattern) := listedCycles.filter (exchange m)

private lemma hit {p : P} {e : E} (h : e ∈ sqLinks p) : p ∈ starSet e := by
  apply mem_starSet.mpr
  rcases mem_sqLinks.mp h with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

private lemma one_edge (m : Pattern) (e : E) (he : e ∈ support m) :
    ((neighbors m).filter fun n ↦ e ∉ support n).card ≤ 4 := by
  let changeFace (p : P) := binary ((support m \ sqLinks p) ∪ (sqLinks p \ support m))
  classical
  have hs : ((neighbors m).filter fun n ↦ e ∉ support n) ⊆ (starSet e).image changeFace := by
    intro n hn
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hn
    have hc : n ∈ listedCycles := (Finset.mem_filter.mp ha).1
    obtain ⟨p,hp⟩ := (Finset.mem_filter.mp ha).2
    have he' : e ∈ sqLinks p := hp ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,hb⟩)
    have ht : (support m \ sqLinks p) ∪ (sqLinks p \ support m) = support n := by
      rw [← hp]
      exact undo_face _ _
    refine Finset.mem_image.mpr ⟨p,hit he',?_⟩
    dsimp only [changeFace]
    rw [ht,(shape hc).1]
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (card_starSet_le e))

theorem lost_incidence (m : Pattern) :
    (∑ n ∈ neighbors m, degreeLoss m n) ≤ (support m).card * 4 := by
  have he (n) : degreeLoss m n =
      ∑ e ∈ support m, if e ∉ support n then (1:ℕ) else 0 := by
    have h : support m \ support n = (support m).filter (fun e ↦ e ∉ support n) := by
      ext e
      simp
    rw [degreeLoss,h,Finset.card_filter]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum (g := fun _ ↦ 4) (fun e he' ↦ ?_)) ?_
  · rw [← Finset.card_filter]; exact one_edge m e he'
  · simp

/-- Exact lost-link identity. Common links are counted once in each row. -/
private lemma loss_count {m n : Pattern} (h : exchange m n) :
    2 * degreeLoss m n + (support n).card = 4 + (support m).card := by
  have h₁ := four_differences h
  have h₂ := Finset.card_sdiff_add_card_inter (support m) (support n)
  have h₃ := Finset.card_sdiff_add_card_inter (support n) (support m)
  rw [Finset.inter_comm] at h₃
  unfold degreeLoss at h₁ ⊢
  omega
private def eights := keys (eightAt 3) ∪ keys (eightAt 4 ++ descsK) ∪ keys (eightAt 5)

private lemma eight_bound : (∑ m ∈ eights, actualCell m m) ≤ 0.000003864193 := by
  have d := bill (eightAt 3) 8 3 fun _ h ↦ spec_of_mem_filter h
  have e := bill (eightAt 4 ++ descsK) 8 4 fun _ h ↦ by
    rcases List.mem_append.mp h with h|h
    · exact spec_of_mem_filter h
    · exact spec_of_mem_descsK h
  have f := bill (eightAt 5) 8 5 fun _ h ↦ spec_of_mem_filter h
  unfold eights
  refine le_trans ((union_cost _ _).trans (add_le_add
      ((union_cost _ _).trans (add_le_add d e)) f)) ?_
  rw [List.length_append]
  unfold eightAt
  rw [count_descsO_three,count_descsO_four,length_descsK,count_descsO_five]
  norm_num [price,secondPrice]

private lemma in_eights {m : Pattern} (hm : m ∈ listedCycles)
    (h : (support m).card = 8) : m ∈ eights := by
  have impossible (k : ℕ) : m ∉ keys (sixAt k) := by
    intro hx
    obtain ⟨d,hd,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have ha := six_valid k d hd
    have hb : labelDegree m = 6 := he ▸ (walk_degree ha.1).trans ha.2.2.1
    rw [← binary_degree,(shape hm).1,hb] at h
    exact (by decide : (6:ℕ) ≠ 8) h
  simp only [listedCycles,Finset.mem_union,impossible,false_or] at hm
  simpa only [eights,Finset.mem_union] using hm

private def debit (m n : Pattern) : ℝ :=
  if (support m).card = (support n).card then actualCell m m
  else if (support m).card = 6 then 2 * actualCell m n else 0

private lemma charged {m n : Pattern} (hm : m ∈ listedCycles) (hn : n ∈ listedCycles) :
    2 * actualCell m n ≤ debit m n + debit n m := by
  have h : 2 * actualCell m n ≤ actualCell m m + actualCell n n := by
    have h₀ := actualCell_nonneg m m
    have h₁ := actualCell_nonneg n n
    apply le_of_sq_le_sq _ (add_nonneg h₀ h₁)
    nlinarith only [gram_cell m n,sq_nonneg (actualCell m m - actualCell n n)]
  rcases (shape hm).2 with ha|ha <;> rcases (shape hn).2 with hb|hb <;>
    norm_num [debit,ha,hb] <;> first | exact h | rw [actualCell_comm]

private def joint (S : Finset Pattern) : Finset (Pattern × Pattern) := by
  classical
  exact (S ×ˢ S).filter fun p ↦ exchange p.1 p.2

def exchanges := joint listedCycles

private lemma exchanged (S : Finset Pattern) (m n : Pattern) :
    (m,n) ∈ joint S ↔ m ∈ S ∧ n ∈ S ∧ exchange m n := by
  classical
  simp [joint,and_assoc]

private lemma reversal (S : Finset Pattern) (p : Pattern × Pattern)
    (hp : p ∈ joint S) : p.swap ∈ joint S := by
  have h := (exchanged S p.1 p.2).mp hp
  exact (exchanged S p.2 p.1).mpr ⟨h.2.1,h.1,reverse_exchange h.2.2⟩

private lemma reverse_cost (S : Finset Pattern) :
    (∑ p ∈ joint S, debit p.2 p.1) = ∑ p ∈ joint S, debit p.1 p.2 := by
  exact Finset.sum_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap) (reversal S) (reversal S)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

def row (m : Pattern) : ℝ := ∑ n ∈ neighbors m, debit m n

open scoped Classical in
private lemma price_on (S : Finset Pattern)
    (hS : ∀ {m n}, m ∈ S → n ∈ S → 2 * actualCell m n ≤ debit m n + debit n m) :
    (∑ p ∈ joint S, actualCell p.1 p.2) ≤ ∑ m ∈ S, (∑ n ∈ S.filter (exchange m), debit m n) := by
  have hc : (∑ p ∈ joint S, actualCell p.1 p.2) ≤ ∑ p ∈ joint S, debit p.1 p.2 := by
    have hh := Finset.sum_le_sum (s := (joint S))
      (f := fun p ↦ 2 * actualCell p.1 p.2) (g := fun p ↦ debit p.1 p.2 + debit p.2 p.1)
      (fun p hp ↦ by
        have h := (exchanged S p.1 p.2).mp hp
        exact hS h.1 h.2.1)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,reverse_cost] at hh
    linarith only [hh]
  refine hc.trans ?_
  unfold joint
  rw [Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  change (∑ n ∈ S, if exchange m n then debit m n else 0) ≤ _
  rw [← Finset.sum_filter]

private lemma price_rows :
    (∑ p ∈ exchanges, actualCell p.1 p.2) ≤ ∑ m ∈ listedCycles, row m :=
  price_on listedCycles charged

private lemma oct_row {m : Pattern} (hm : (support m).card = 8) :
    row m ≤ 16 * actualCell m m := by
  classical
  have h : ∀ n ∈ neighbors m,
      2 * debit m n ≤ (degreeLoss m n : ℝ) * actualCell m m := by
    intro n hn
    by_cases he : (support m).card = (support n).card
    · have ht := loss_count (Finset.mem_filter.mp hn).2
      simp only [debit,ite_eq_left he,show degreeLoss m n = 2 by omega,Nat.cast_ofNat,le_refl]
    rw [debit,ite_eq_right he,ite_eq_right (by omega),mul_zero]
    exact mul_nonneg (by positivity) (actualCell_nonneg _ _)
  have ht := Finset.sum_le_sum h
  rw [← Finset.mul_sum,← Finset.sum_mul,← Nat.cast_sum] at ht
  have hi : (↑(∑ n ∈ neighbors m, degreeLoss m n) : ℝ) ≤ 32 := by
    have hh : (∑ n ∈ neighbors m, degreeLoss m n) ≤ 32 :=
      (lost_incidence m).trans (by rw [hm])
    exact_mod_cast hh
  unfold row
  linarith only [ht,mul_le_mul_of_nonneg_right hi (actualCell_nonneg m m)]

/-- List witnesses may repeat. The finset cost occurs once and only the
upper bound may increase under repetition of a witness. -/
private lemma list_cover {α : Type} (l : List α) (key : α → Pattern)
    (S : Finset Pattern) (f : Pattern → ℝ) (c : α → ℕ)
    (hs : ∀ m ∈ S, ∃ d ∈ l, key d = m)
    (hb : ∀ d ∈ l, key d ∈ S → f (key d) ≤ (c d : ℝ) * 0.000000000001) :
    (∑ m ∈ S, f m) ≤ (lsum c l : ℝ) * 0.000000000001 := by
  classical
  induction l generalizing S with
  | nil =>
    have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun m hm ↦ by
      obtain ⟨_,ha,_⟩ := hs m hm
      cases ha
    simp [he,lsum]
  | cons a l ih =>
    have hh := ih (S.erase (key a)) (fun m hm ↦ by
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hm
      obtain ⟨d,hd,rfl⟩ := hs m hmem
      exact ⟨d,(List.mem_cons.mp hd).resolve_left (fun he ↦ hne (congrArg key he)),rfl⟩)
      (fun d hd h ↦ hb d (List.mem_cons_of_mem _ hd) (Finset.mem_erase.mp h).2)
    rw [lsum,Nat.cast_add,add_mul]
    by_cases h : key a ∈ S
    · rw [← Finset.add_sum_erase S _ h]
      exact add_le_add (hb a List.mem_cons_self h) hh
    rw [Finset.erase_eq_of_notMem h] at hh
    exact hh.trans (le_add_of_nonneg_left (by positivity))

private lemma face_links {p : Desc} (hp : p ∈ descsP) :
    ((walkD p).map Prod.fst).toFinset = sqLinks (plaqD p) := by
  rw [links_walkD_of_mem_descsP hp]
  ext e
  simp [mem_sqLinks, plaqLinks3D]

private lemma face_onto (p : P) : ∃ a ∈ descsP, plaqD a = p := by
  have h : descsP.Pairwise fun a b ↦
      Aperanton.ClosedTrailsOnTheSlice4D.linkSet (walkD a) ≠
        Aperanton.ClosedTrailsOnTheSlice4D.linkSet (walkD b) :=
    (List.pairwise_append.mp descs_pairwise).1
  have nd : (descsP.map plaqD).Nodup := by
    change (descsP.map plaqD).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    refine h.imp_of_mem ?_
    intro a b ha hb hn he
    apply hn
    exact (face_links ha).trans ((congrArg sqLinks he).trans (face_links hb).symm)
  have hu : (descsP.map plaqD).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup nd,List.length_map,length_descsP,card_plaquettes_side_four]
  exact List.mem_map.mp (List.mem_toFinset.mp (hu.symm ▸ Finset.mem_univ p))

private lemma hits {a d : Desc} (ha : a ∈ descsP) (hd : d ∈ descsH) :
    sHit a d = ((sqLinks (plaqD a)) ∩ support (J d)).card := by
  have hg := good_of_mem (mem_descs_of_mem_descsP ha)
  have hh := good_of_mem (mem_descs_of_mem_descsH hd)
  rw [sHit,← map_lcode_walkD hg,← face_links ha,support_J]
  have hj : (walkD a).map (fun s ↦ lcode s.1) = ((walkD a).map Prod.fst).map lcode := by
    rw [List.map_map]; rfl
  have he : ((walkD a).map Prod.fst).toFinset ∩ ((walkD d).map Prod.fst).toFinset =
      ((walkD a).map Prod.fst).toFinset.filter (· ∈ ((walkD d).map Prod.fst).toFinset) := by
    ext e
    simp
  rw [hj,List.countP_map,he,(nodup_links_walkD hg).card_eq_countP]
  apply List.countP_congr
  intro e _
  simp only [Function.comp_apply,maskD,testBit_maskOf,decide_eq_true_eq,List.mem_toFinset]
  exact (mem_links_iff (map_lcode_walkD hh) e).symm

private def twoBill (f : ℕ) : ℕ := if f = 2 then 51310 else if f = 3 then 35582 else 30962
private def oneBill (f : ℕ) : ℕ := if f = 2 then 4731 else if f = 3 then 3940 else 3675

private def ticket (d a : Desc) : ℕ :=
  if sHit a d = 2 then twoBill d.fr.length
  else if sHit a d = 1 then oneBill d.fr.length else 0

def faceCost (d : Desc) : ℕ := lsum (ticket d) descsP

private lemma translate_cost (y : ℕ × ℕ × ℕ) {d : Desc} (hd : Valid d) :
    faceCost (shiftD y d) = faceCost d := by
  have hp : (descsP.map (shiftD y)).Perm descsP := ofShapes_shift_perm y shapesP
  unfold faceCost
  rw [← lsum_perm (ticket (shiftD y d)) hp,lsum_map]
  refine lsum_congr fun a ha ↦ ?_
  unfold ticket
  rw [sHit_shiftD y (valid_of_mem (mem_descs_of_mem_descsP ha)) hd]
  rfl

private lemma representative_cost :
    lsum faceCost descsH = 64 * lsum (fun s ↦ faceCost (rep s)) shapesH := by
  have h : lsum faceCost descsH = lsum (fun s ↦ lsum faceCost (sites64.map
      fun c : ℕ × ℕ × ℕ ↦ (⟨c.1,c.2.1,c.2.2,s.1,s.2⟩ : Desc))) shapesH := by
    unfold descsH ofShapes
    exact lsum_flatMap faceCost _ shapesH
  rw [h,← lsum_mul_left]
  refine lsum_congr fun s hs ↦ ?_
  have hv := valid_of_mem (mem_descs_of_mem_descsH (rep_mem hs))
  rw [← length_sites64,lsum_map]
  refine lsum_const fun c hc ↦ ?_
  obtain ⟨h0,h1,h2⟩ := mem_sites64.mp hc
  rw [← shiftD_zero_coords c h0 h1 h2 s]
  exact translate_cost c hv

set_option maxHeartbeats 12000000 in
-- 40 six-link templates against all 192 translated faces. Integer units of 10^-12.
private lemma shape_total :
    lsum (fun s ↦ faceCost (rep s)) shapesH = 6168960 := by decide +kernel

theorem six_total : lsum faceCost descsH = 394813440 := by
  rw [representative_cost,shape_total]

private lemma six_shape {d : Desc} (hd : d ∈ descsH) :
    goodD d = true ∧ ((walkD d).map
      Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D.stepSrc).Nodup ∧
      d.mvs.length = 6 ∧ (d.fr.length = 2 ∨ d.fr.length = 3 ∨ d.fr.length = 4) := by
  have hs := List.all_eq_true.mp descsH_shape d hd
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs
  have hg := good_of_mem (mem_descs_of_mem_descsH hd)
  exact ⟨hg,Aperanton.HexagonsAndSteps4D.nodup_sites_walkD hg
    (List.all_eq_true.mp Aperanton.HexagonsAndSteps4D.descsH_sites d hd),hs⟩

private lemma oct_entry {m : Pattern} (h : m ∈ eights) :
    actualCell m m ≤ price 8 3 := by
  have key {l : List Desc} {f : ℕ} (hf : f = 3 ∨ f = 4 ∨ f = 5)
      (hl : ∀ d ∈ l, valid d 8 f) (ha : m ∈ keys l) :
      actualCell m m ≤ price 8 3 := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨hg,hs,hn,hf'⟩ := hl d hd
    refine (single hg hs).trans ?_
    rw [hn,hf']
    rcases hf with rfl|rfl|rfl <;> norm_num [price,secondPrice]
  simp only [eights,Finset.mem_union] at h
  rcases h with (h|h)|h
  · exact key (f := 3) (by decide) (fun _ hd ↦ spec_of_mem_filter hd) h
  · refine key (f := 4) (by decide) ?_ h
    intro d hd
    rcases List.mem_append.mp hd with h'|h'
    · exact spec_of_mem_filter h'
    · exact spec_of_mem_descsK h'
  · exact key (f := 5) (by decide) (fun _ hd ↦ spec_of_mem_filter hd) h

private def toggle (m : Pattern) (a : Desc) : Pattern :=
  binary ((support m \ sqLinks (plaqD a)) ∪ (sqLinks (plaqD a) \ support m))

private lemma cover (m : Pattern) (n : Pattern) (hn : n ∈ neighbors m) :
    ∃ a ∈ descsP, toggle m a = n := by
  classical
  have hl : n ∈ listedCycles := (Finset.mem_filter.mp hn).1
  obtain ⟨p,hp⟩ := (Finset.mem_filter.mp hn).2
  obtain ⟨a,ha,rfl⟩ := face_onto p
  refine ⟨a,ha,?_⟩
  have ht : (support m \ sqLinks (plaqD a)) ∪ (sqLinks (plaqD a) \ support m) = support n := by
    rw [← hp]
    exact undo_face _ _
  rw [toggle,ht,(shape hl).1]

private lemma six_entry {d a : Desc} (hd : d ∈ descsH) (ha : a ∈ descsP)
    (hn : toggle (J d) a ∈ neighbors (J d)) :
    debit (J d) (toggle (J d) a) ≤ (ticket d a : ℝ) * 0.000000000001 := by
  classical
  let n := toggle (J d) a
  obtain ⟨hg,hs,h6,hf⟩ := six_shape hd
  have hrow := single hg hs
  rw [h6] at hrow
  have hm : (support (J d)).card = 6 := by
    rw [support_J,List.toFinset_card_of_nodup (nodup_links_walkD hg),List.length_map,
      length_walkD,h6]
  have hu : degreeLoss (J d) n = sHit a d := by
    rw [hits ha hd,degreeLoss]
    congr 1
    dsimp only [n,toggle]
    rw [binary_support]
    exact lost_on _ _
  have he : n ∈ listedCycles ∧ exchange (J d) n := Finset.mem_filter.mp hn
  have hcount := loss_count he.2
  rw [hu,hm] at hcount
  change debit (J d) n ≤ _
  rcases (shape he.1).2 with hc|hc
  · rw [debit,hm,hc,ite_eq_left rfl,ticket,show sHit a d = 2 by omega,ite_eq_left rfl]
    refine hrow.trans ?_
    rcases hf with h|h|h <;> rw [h] <;> norm_num [price,secondPrice,twoBill]
  rw [debit,hm,hc,ite_eq_right (by decide),ite_eq_left rfl,ticket,show sHit a d = 1 by omega,
    ite_eq_right (by decide),ite_eq_left rfl]
  have hpair := (gram_cell (J d) n).trans
    (mul_le_mul hrow (oct_entry (in_eights he.1 hc)) (actualCell_nonneg _ _) (sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hpair (sq_nonneg _)).trans ?_
  rcases hf with h|h|h <;> rw [h] <;> norm_num [price,secondPrice,oneBill]

private lemma six_row {d : Desc} (hd : d ∈ descsH) :
    row (J d) ≤ (faceCost d : ℝ) * 0.000000000001 :=
  list_cover descsP (toggle (J d)) (neighbors (J d)) (debit (J d)) (ticket d)
    (cover (J d)) (fun _ ha hn ↦ six_entry hd ha hn)

private lemma cover_six (m : Pattern) (hm : m ∈ listedCycles) (hc : (support m).card = 6) :
    ∃ d ∈ descsH, J d = m := by
  have sn (f : ℕ) (ha : m ∈ keys (sixAt f)) : ∃ d ∈ descsH, J d = m := by
    obtain ⟨d,hd,he⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact ⟨d,(List.mem_filter.mp hd).1,he⟩
  have ho : m ∈ keys (sixAt 2) ∨ m ∈ keys (sixAt 3) ∨ m ∈ keys (sixAt 4) ∨ m ∈ eights := by
    simp only [listedCycles,eights,Finset.mem_union,or_assoc] at hm ⊢
    exact hm
  rcases ho with h|h|h|h
  · exact sn 2 h
  · exact sn 3 h
  · exact sn 4 h
  have hu {l : List Desc} {f : ℕ} (ha : m ∈ keys l)
      (hl : ∀ d ∈ l, valid d 8 f) : False := by
    have he : labelDegree m = 8 := by
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      obtain ⟨hg,_,hn,_⟩ := hl d hd
      exact (walk_degree hg).trans hn
    rw [← binary_degree,(shape hm).1,he] at hc
    exact (by decide : (8:ℕ) ≠ 6) hc
  exfalso
  simp only [eights,Finset.mem_union] at h
  rcases h with (h|h)|h
  · exact hu (f := 3) h fun _ hd ↦ spec_of_mem_filter hd
  · refine hu (f := 4) h ?_
    intro a ha
    rcases List.mem_append.mp ha with h'|h'
    · exact spec_of_mem_filter h'
    · exact spec_of_mem_descsK h'
  · exact hu (f := 5) h fun _ hd ↦ spec_of_mem_filter hd

private lemma six_rows :
    (∑ m ∈ listedCycles.filter (fun m ↦ (support m).card = 6), row m) ≤
      0.000394813440 := by
  refine (list_cover descsH (descChoice 11) _ row faceCost (fun m hm ↦ ?_)
    (fun _ hd _ ↦ six_row hd)).trans ?_
  · obtain ⟨hl,hc⟩ := Finset.mem_filter.mp hm
    exact cover_six m hl hc
  rw [six_total]
  norm_num

private lemma oct_rows :
    (∑ m ∈ listedCycles.filter (fun m ↦ ¬(support m).card = 6), row m) ≤
      16 * 0.000003864193 := by
  have hi (m) (hm : m ∈ listedCycles.filter (fun m ↦ ¬(support m).card = 6)) :
      (support m).card = 8 ∧ m ∈ eights := by
    obtain ⟨hl,hc⟩ := Finset.mem_filter.mp hm
    have h := (shape hl).2.resolve_left hc
    exact ⟨h,in_eights hl h⟩
  refine (Finset.sum_le_sum fun m hm ↦ oct_row (hi m hm).1).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
    (fun m hm ↦ (hi m hm).2) (fun m _ _ ↦ actualCell_nonneg m m)).trans eight_bound)
    (by norm_num)

/-- The six by six, six by eight in both orders, and eight by eight
exchanges use one common assignment ledger. -/
theorem exchange_bound :
    (∑ p ∈ exchanges, actualCell p.1 p.2) ≤ 0.000456640528 := by
  refine price_rows.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not listedCycles (fun m ↦ (support m).card = 6) row]
  linarith only [six_rows,oct_rows]

def changed := (listedCycles ×ˢ listedCycles).filter fun p ↦ labelDistance p.1 p.2 = 4

private lemma transferred (S : Finset Pattern)
    (he : ∀ {m n}, m ∈ S → n ∈ S → actualCell m n ≠ 0 →
        (labelDistance m n = 4 ↔ exchange m n)) :
    (∑ p ∈ (S ×ˢ S).filter (fun p ↦ labelDistance p.1 p.2 = 4), actualCell p.1 p.2) =
       ∑ p ∈ joint S, actualCell p.1 p.2 := by
  classical
  unfold joint
  rw [Finset.sum_filter,Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' := Finset.mem_product.mp hp
  by_cases hc : actualCell p.1 p.2 = 0
  · simp only [hc,ite_self]
  simp only [he hp'.1 hp'.2 hc]

theorem changed_bound :
    (∑ p ∈ changed, actualCell p.1 p.2) ≤ 0.000456640528 :=
  (transferred listedCycles distance_four_listed).le.trans exchange_bound

def leftPairs := restPairs \ changed
def remaining : ℝ := ∑ p ∈ leftPairs, actualCell p.1 p.2

private lemma sub_diag {S T : Finset Pattern} (hs : S ⊆ T) :
    (S ×ˢ S).filter (fun p ↦ labelDistance p.1 p.2 = 4) ⊆ (T ×ˢ T) \ S.diag := by
  intro p hp
  obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hp
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
  have hT : p ∈ T ×ˢ T :=
    (Finset.mem_product (p := p) (s := T) (t := T)).mpr ⟨hs ha,hs hb⟩
  refine Finset.mem_sdiff.mpr ⟨hT,?_⟩
  intro hi
  have he : p.1 = p.2 := (Finset.mem_diag.mp hi).2
  have hz : labelDistance p.1 p.2 = 0 := by simp [he,labelDistance,Nat.dist]
  omega

private lemma rest_sub {S T : Finset (Pattern × Pattern)} (hs : S ⊆ T) :
    (∑ p ∈ reduced T, actualCell p.1 p.2) =
      (∑ p ∈ S, actualCell p.1 p.2) + ∑ p ∈ reduced T \ S, actualCell p.1 p.2 := by
  have ht := retained_exact (T \ S)
  have hx : reduced (T \ S) = reduced T \ S := by
    classical
    unfold reduced
    ext p
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [hx] at ht
  have he := Finset.sum_sdiff hs (f := fun p ↦ actualCell p.1 p.2)
  exact (retained_exact T).symm.trans (he.symm.trans ((add_comm _ _).trans
    (congrArg (fun x ↦ (∑ p ∈ S, actualCell p.1 p.2) + x) ht)))

theorem split_rest :
    restPrice = (∑ p ∈ changed, actualCell p.1 p.2) + remaining :=
  rest_sub (S := changed) (T := (middleList 194 ×ˢ middleList 194) \ listedCycles.diag)
    (sub_diag (S := listedCycles) (T := middleList 194) listed_band)

/-- The signed four-period estimate after the entire listed distance-four class. -/
theorem joint_after_exchange :
    0.401 *
      ((taylorTotal endpoint (boxHalf4D 2) - 1.008126976129 * fullRoot) * sliceTotal ^ 2 +
       (secondForm * sliceTotal / firstForm - firstForm)^2 +
       0.008126976129 * denominatorSurplus) + vacuum ^ 2 * loss 0.401 ≤
      1.401 * (vacuum ^ 2 * sliceTotal ^ 4) * (remaining - 0.000286517041) := by
  refine joint_after_diagonal.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [split_rest]
  linarith only [changed_bound]

theorem endpoint_of_remaining (h : remaining ≤ 0.000286517041) :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) := by
  apply endpoint_of_remainder
  rw [split_rest]
  linarith only [changed_bound,h]

end
end Aperanton.WilsonHaarContraction4D.JointExchange4D
