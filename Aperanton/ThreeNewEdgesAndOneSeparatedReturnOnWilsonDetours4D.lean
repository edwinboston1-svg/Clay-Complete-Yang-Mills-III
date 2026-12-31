import Aperanton.ExclusionOfHigherSpinsAtTheSixToEightWilsonExchange4D
import Aperanton.HeldFourthArgumentInThePolynomialWilsonCovariance4D
import Aperanton.WalkRoundTwoSquaresWithACommonLinkIsClosedAndItsLinksAreTheSixOtherLinks4D

/-!
# Both orders of the three-bond detour on the periodic Wilson slice

The input on each row is any finite set of assignments of degree six
meeting a particular four-walk in three links. Zero cells may remain.
The proof projects the two patterns separately. The middle link of the
old transport is outside the three new links and all their action faces.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.DetourRows
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.EndpointCycles
open Aperanton.SpinsOfSU2OnTheLattice4D (spinChar spinChar_zero)
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal continuous_walkVal)
open Aperanton.SectorOfAClosedWalkOfAnyLength4D (sector_closed_walk)
open Aperanton.LayerOfSU2WithItsWeightCutAtASpin4D (linkArg)
open private oneSpin feature_price cell_price cInt sp_ct expSpatial
  compare_sp fluctuation_cost from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private active active_card from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D
open private basic_card four_walk_size from
  Aperanton.ExclusionOfHigherSpinsAtTheSixToEightWilsonExchange4D
open Aperanton.CutLayerLessTheFourLinkWalks4D (sqLinks mem_sqLinks)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D (starSet mem_starSet)
open Aperanton.FourSquaresOfALink4D (card_starSet_le)
open Aperanton.CutLayerLessTheFourLinkWalks4D (walkLinks lnLinks ln_links_ne)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (lineSite)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (WalkIdx card_plaquettes_side_four
  card_lines_side_four)
open Aperanton.CutLayerLessTheFourLinkWalks4D (walkJ_val_of_mem walkJ_val_of_not_mem)

noncomputable section
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "E" => Link3D Λ
local notation "P" => Plaquette3D Λ

private lemma hit {p : P} {e : E} (h : e ∈ sqLinks p) : p ∈ starSet e := by
  apply mem_starSet.mpr
  rcases mem_sqLinks.mp h with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

private lemma walk_support (w : WalkIdx) :
    support (walkPattern w) = walkLinks w := by
  ext e
  unfold support walkPattern
  by_cases he : e ∈ walkLinks w
  · rw [Finset.mem_filter,walkJ_val_of_mem (N := 11) he]
    simp [he]
  · rw [Finset.mem_filter,walkJ_val_of_not_mem (N := 11) he]
    simp [he]

private lemma walk_binary (w : WalkIdx) (e : E) : (walkPattern w e : ℕ) ≤ 1 := by
  unfold walkPattern
  by_cases he : e ∈ walkLinks w
  · exact (walkJ_val_of_mem (N := 11) he).le
  rw [walkJ_val_of_not_mem (N := 11) he]
  decide

private def eligible (w : WalkIdx) (n : Pattern) : Prop :=
  labelDegree n = 6 ∧ (support n ∩ walkLinks w).card = 3

set_option maxHeartbeats 1800000 in
-- Evaluate the cut parity and both support cardinalities.
private lemma classification {w : WalkIdx} {n : Pattern}
    (hn : eligible w n) (hc : actualCell (walkPattern w) n ≠ 0) :
    (support n).card = 6 ∧ binary (support n) = n ∧
      ∃ p : P, (support (walkPattern w) \ support n) ∪ (support n \ support (walkPattern w)) =
        sqLinks p := by
  have hr : actualCell n (walkPattern w) ≠ 0 := by rwa [actualCell_comm]
  obtain ⟨hs,_,hv,_⟩ := sixth hr hn.1
  refine ⟨hs,?_,?_⟩
  · funext e
    apply Fin.ext
    rw [hv]
    unfold binary
    split <;> rfl
  · have h3 := hn.2
    have hs' : (support n ∩ support (walkPattern w)).card = 3 := by
      rw [walk_support]
      exact h3
    have ha := Finset.card_sdiff_add_card_inter (support (walkPattern w)) (support n)
    have he := Finset.card_sdiff_add_card_inter (support n) (support (walkPattern w))
    rw [Finset.inter_comm,hs',walk_support,four_walk_size] at ha
    have hu : (support (walkPattern w) \ support n) ∪ (support n \ support (walkPattern w)) =
        oddEdges (walkPattern w) n := by
      ext e
      have hw := walk_binary w e
      have hn' : (n e : ℕ) ≤ 1 := six_binary hr hn.1 e
      simp only [Finset.mem_union,Finset.mem_sdiff,support,oddEdges,Finset.mem_filter,
        Finset.mem_univ,true_and]
      omega
    have hd : Disjoint (support (walkPattern w) \ support n)
        (support n \ support (walkPattern w)) :=
      Finset.disjoint_left.mpr fun _ hx hy ↦
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
    have hz : (oddEdges (walkPattern w) n).card = 4 := by
      rw [← hu,Finset.card_union_of_disjoint hd,walk_support]
      rw [hs',hs,walk_support] at he
      omega
    obtain ⟨p,hp⟩ := four_odd_face hc hz
    exact ⟨p,hu.trans hp⟩

private def choices (w : WalkIdx) (e : E) : Finset P :=
  match w with
  | .inl p => (starSet e).erase p
  | .inr _ => starSet e

private def perLink : WalkIdx → ℕ
  | .inl _ => 3
  | .inr _ => 4

private theorem choices_card {w : WalkIdx} {e : E} (he : e ∈ walkLinks w) :
    (choices w e).card ≤ perLink w := by
  have hh := card_starSet_le e
  cases w with
  | inl p =>
    have hp : e ∈ sqLinks p := he
    rw [choices,perLink,Finset.card_erase_of_mem (hit hp)]
    omega
  | inr l => exact hh


set_option maxHeartbeats 1800000 in
-- Count the image by choices at a specific positive link.
private lemma row_count (w : WalkIdx) (T : Finset Pattern)
    (hT : ∀ n ∈ T, eligible w n ∧ actualCell (walkPattern w) n ≠ 0) :
    T.card ≤ 4 * perLink w := by
  classical
  let code (p : P) := binary ((walkLinks w \ sqLinks p) ∪ (sqLinks p \ walkLinks w))
  have hu : T ⊆ (walkLinks w).biUnion fun e ↦ (choices w e).image code := by
    intro n hn
    obtain ⟨ha,hc⟩ := hT n hn
    obtain ⟨hs,hb,p,hp⟩ := classification ha hc
    have hi := ha.2
    rw [walk_support] at hp
    have hd := Finset.card_sdiff_add_card_inter (walkLinks w) (support n)
    rw [Finset.inter_comm,hi,four_walk_size] at hd
    obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (walkLinks w \ support n).card by omega)
    have ht : e ∈ sqLinks p := by rw [← hp]; exact Finset.mem_union_left _ he
    have hmem : p ∈ choices w e := by
      have hhit := hit ht
      cases w with
      | inr l => exact hhit
      | inl q =>
        refine Finset.mem_erase.mpr ⟨?_,hhit⟩
        intro hq
        subst q
        have hsub : support n ⊆ sqLinks p := by
          intro b h
          by_contra hh
          have h' : b ∈ (walkLinks (.inl p) \ support n) ∪ (support n \ walkLinks (.inl p)) :=
            Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,hh⟩)
          exact hh (hp ▸ h')
        have := Finset.card_le_card hsub
        rw [hs,basic_card] at this
        omega
    refine Finset.mem_biUnion.mpr ⟨e,(Finset.mem_sdiff.mp he).1,
      Finset.mem_image.mpr ⟨p,hmem,?_⟩⟩
    have h : (walkLinks w \ sqLinks p) ∪ (sqLinks p \ walkLinks w) = support n := by
      rw [← hp]
      ext a
      simp only [Finset.mem_sdiff,Finset.mem_union]
      tauto
    unfold code
    rw [h,hb]
  refine (Finset.card_le_card hu).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (g := fun _ ↦ perLink w) (fun e he ↦
    Finset.card_image_le.trans (choices_card he))).trans ?_
  rw [Finset.sum_const, four_walk_size, smul_eq_mul]

open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf othersOf_spec mem_othersOf)
open Aperanton.SomeLinksOfASquare4D (someLinks)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (sqChar)
local notation "χ₁" => charPlaq SU2Group su2FundRep

/-! ### Realizing all three-edge detours on the periodic graph -/

open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D
  (Chained stepDst)
open Aperanton.WalkRoundTwoSquares4D (chained_append chained_sideWalk sideOrder
  length_sideWalk map_fst_sideWalk)
open Aperanton.SixLinksRoundTwoSquares4D (sideWalk walkVal_sideWalk)
open Aperanton.LevelOfTheThreeSidesOfASquare4D (chi_hol_update)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal)
open Aperanton.SomeLinksOfASquare4D (mem_someLinks)
open private Dir inc nextSite opp bond shift_plus bond_ne two_steps three_steps
  different_bonds at_bond exhaust_four along has_next from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D

local notation "Step₃" => (Link3D Λ × Bool)
local notation "Site₃" => Site3D Λ

private def heading (a : Step₃) : Dir := (a.1.2,!a.2)

private lemma step_data (a : Step₃) :
    nextSite (stepSrc a) (heading a) = stepDst a ∧
    bond (stepSrc a) (heading a) = a.1 := by
  obtain ⟨⟨x,i⟩,d⟩ := a
  cases d <;> simp [heading,stepSrc,stepDst,bond,nextSite,shift_plus,inc]

private lemma one_apart (a b : Step₃) (h : stepDst a = stepSrc b) : stepSrc a ≠ stepSrc b :=
  h ▸ ((step_data a).1 ▸ bond_ne (stepSrc a) (heading a) : stepSrc a ≠ stepDst a)

private lemma two_apart (a b c : Step₃) (h : stepDst a = stepSrc b)
    (j : stepDst b = stepSrc c) (hd : a.1 ≠ b.1) : stepSrc a ≠ stepSrc c := by
  have hn : heading b ≠ opp (heading a) := by
    intro he
    apply hd
    have t := (step_data b).2
    rw [← h,← (step_data a).1,he] at t
    rw [← t]
    have hr (x : Site₃) (d : Dir) : bond (nextSite x d) (opp d) = bond x d := by
      obtain ⟨i,k⟩ := d
      cases k <;> simp [opp,bond,nextSite,inc]
    rw [hr,(step_data a).2]
  have hr := two_steps (stepSrc a) (heading a) (heading b) hn
  rwa [(step_data a).1,h,(step_data b).1,j] at hr

private lemma three_apart (a b c d : Step₃) (h : stepDst a = stepSrc b)
    (j : stepDst b = stepSrc c) (k : stepDst c = stepSrc d) : stepSrc a ≠ stepSrc d := by
  have hr := three_steps (stepSrc a) (heading a) (heading b) (heading c)
  rwa [(step_data a).1,h,(step_data b).1,j,(step_data c).1,k] at hr

set_option maxHeartbeats 1800000 in
-- Keep all six periodic sites during the closed path check.
private lemma six_sites {g : List Step₃} (hl : g.length = 6)
    {x : Site₃} (hc : Chained x g x) (he : (g.map Prod.fst).Nodup) :
    (g.map stepSrc).Nodup := by
  have hs : ∃ a b c d e f, g = [a,b,c,d,e,f] := by
    rcases g with _|⟨a,g⟩
    · simp at hl
    rcases g with _|⟨b,g⟩
    · simp at hl
    rcases g with _|⟨c,g⟩
    · simp at hl
    rcases g with _|⟨d,g⟩
    · simp at hl
    rcases g with _|⟨e,g⟩
    · simp at hl
    rcases g with _|⟨f,g⟩
    · simp at hl
    have ht : g = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
    subst g
    exact ⟨a,b,c,d,e,f,rfl⟩
  obtain ⟨a,b,c,d,e,f,rfl⟩ := hs
  simp only [Chained] at hc
  obtain ⟨ha,h1,h2,h3,h4,h5,hf⟩ := hc
  have h0 := hf.trans ha.symm
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,
    List.nodup_nil,or_false,not_or,and_true] at he ⊢
  have ne01 := one_apart a b h1.symm
  have ne02 := two_apart a b c h1.symm h2.symm (by tauto)
  have ne03 := three_apart a b c d h1.symm h2.symm h3.symm
  have ne04 := (two_apart e f a h5.symm h0 (by tauto)).symm
  have ne05 := (one_apart f a h0).symm
  have ne12 := one_apart b c h2.symm
  have ne13 := two_apart b c d h2.symm h3.symm (by tauto)
  have ne14 := three_apart b c d e h2.symm h3.symm h4.symm
  have ne15 := (two_apart f a b h0 h1.symm (Ne.symm (by tauto))).symm
  have ne23 := one_apart c d h3.symm
  have ne24 := two_apart c d e h3.symm h4.symm (by tauto)
  have ne25 := three_apart c d e f h3.symm h4.symm h5.symm
  have ne34 := one_apart d e h4.symm
  have ne35 := two_apart d e f h4.symm h5.symm (by tauto)
  have ne45 := one_apart e f h5.symm
  tauto

private def signedStep (x : Site₃) (a : Dir) : Step₃ := (bond x a,!a.2)

private theorem local_step (x : Site₃) (a : Dir) :
    stepSrc (signedStep x a) = x ∧ stepDst (signedStep x a) = nextSite x a := by
  obtain ⟨i,d⟩ := a
  cases d <;> simp [signedStep, stepSrc, stepDst, shift_plus, bond, nextSite, inc]

set_option maxHeartbeats 1800000 in
-- Construct the signed complement starting at the missing link.
private theorem complementary_path {m n : Pattern} (hc : actualCell m n ≠ 0)
    (hdg : labelDegree m = 4) (e : E) (he : e ∈ support m) :
    ∃ g : List Step₃, Chained e.1 g (shiftSite3D e.1 e.2) ∧ g.length = 3 ∧
      (g.map Prod.fst).toFinset = (support m).erase e := by
  obtain ⟨u₀,i⟩ := e
  let x := shiftSite3D u₀ i
  let a : Dir := (i,false)
  have ha₀ : nextSite x a = u₀ := by simp [x,a,nextSite,inc,shift_plus]
  have ha₁ : bond x a = (u₀,i) := by change (nextSite x a,i) = _; rw [ha₀]
  have ha : bond x a ∈ active m := ha₁.symm ▸ (show (u₀,i) ∈ active m from he)
  have h := has_next hc
  let y := nextSite x a
  obtain ⟨b,hba,hb⟩ := along h x a ha
  let z := nextSite y b
  obtain ⟨c,hcb,hc⟩ := along h y b hb
  let u := nextSite z c
  obtain ⟨d,hdc,hd⟩ := along h z c hc
  have hxy : x ≠ y := bond_ne x a
  have hxz : x ≠ z := two_steps x a b hba
  have hxu : x ≠ u := three_steps x a b c
  have hyz : y ≠ z := bond_ne y b
  have hyu : y ≠ u := two_steps y b c hcb
  have hzu : z ≠ u := bond_ne z c
  have he : ({bond x a,bond y b,bond z c,bond u d} : Finset (Link3D Λ)) = active m :=
    exhaust_four ha hb hc hd (different_bonds x y a b hxy hxz)
      (different_bonds x z a c hxz hxu) (different_bonds u x d a hxu.symm hyu.symm).symm
      (different_bonds y z b c hyz hyu) (different_bonds u y d b hyu.symm hzu.symm).symm
      (different_bonds z u c d hzu (two_steps z c d hdc))
      ((active_card m).trans hdg.le)
  obtain ⟨e,hem,hne,ht⟩ := h x _ ha ((at_bond x x a).mpr (Or.inl rfl))
  rw [← he] at hem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hem
  have hclose : x = nextSite u d := by
    rcases hem with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact False.elim (((at_bond _ _ _).mp ht).elim hxy hxz)
    · exact False.elim (((at_bond _ _ _).mp ht).elim hxz hxu)
    · exact ((at_bond _ _ _).mp ht).resolve_left hxu
  refine ⟨[signedStep y b,signedStep z c,signedStep u d],?_,rfl,?_⟩
  · change Chained u₀ _ x
    simp only [Chained,(local_step _ _).1,(local_step _ _).2]
    exact ⟨ha₀,rfl,rfl,hclose.symm⟩
  · change _ = (active m).erase (u₀,i)
    have h₁ := different_bonds x y a b hxy hxz
    have h₂ := different_bonds x z a c hxz hxu
    have h₃ := (different_bonds u x d a hxu.symm hyu.symm).symm
    rw [← he,← ha₁]
    ext j
    simp only [List.map_cons,List.map_nil,List.mem_toFinset,List.mem_cons,List.not_mem_nil,
      Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton,signedStep]
    grind

open Aperanton.ClosedTrailsOfFourSteps4D (walkVal_append_lists)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (walkFam continuous_walkFam)
open Aperanton.WilsonHaarContraction4D.SixEightExchange (walk_value_one)
open Aperanton.SquareOfTheSlice4D (plaqLinks3D_ne)

private lemma three_edges (p : P) (i : Fin 4) :
    ((sideWalk p i).map Prod.fst).toFinset =
      (sqLinks p).erase (plaqLinks3D p i) ∧
    (someLinks p (othersOf i)).toFinset = (sqLinks p).erase (plaqLinks3D p i) := by
  have ht (l : List (Fin 4)) (hl : ∀ j, j ∈ l ↔ j ≠ i) :
      (someLinks p l).toFinset = (sqLinks p).erase (plaqLinks3D p i) := by
    ext e
    rw [List.mem_toFinset,mem_someLinks,Finset.mem_erase]
    constructor
    · rintro ⟨j,hj,rfl⟩
      refine ⟨plaqLinks3D_ne (M := Λ) (fun _ ↦ by norm_num) p ((hl j).mp hj),?_⟩
      fin_cases j <;> simp [plaqLinks3D,sqLinks]
    · rintro ⟨hne,he⟩
      obtain ⟨j,hj⟩ := mem_starSet.mp (hit he)
      exact ⟨j,(hl j).mpr (by rintro rfl; exact hne hj.symm),hj⟩
  have hor : ∀ i j : Fin 4, j ∈ sideOrder i ↔ j ≠ i := by decide
  rw [map_fst_sideWalk]
  exact ⟨ht _ (hor i),ht _ (fun j ↦ mem_othersOf j i)⟩


private lemma detour_held (w : WalkIdx) (p : P) (i : Fin 4)
    (hi : support (walkPattern w) ∩ sqLinks p = {plaqLinks3D p i}) :
    heldAt (someLinks p (othersOf i)) (walkFam w) := by
  intro U V h
  have he : physicalBlock (walkPattern w) 1 U = physicalBlock (walkPattern w) 1 V := by
    unfold physicalBlock
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun τ ↦ ?_
    unfold blockKernel
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    by_cases he : (walkPattern w e : ℕ) = 0
    · simp [oneSpin,he,spinChar_zero]
    have hmem : e ∈ support (walkPattern w) := Finset.mem_filter.mpr ⟨Finset.mem_univ e,he⟩
    have hne : e ∉ someLinks p (othersOf i) := by
      intro ht
      have hh := List.mem_toFinset.mpr ht
      rw [(three_edges p i).2] at hh
      have hi' := Finset.mem_inter.mpr ⟨hmem,(Finset.mem_erase.mp hh).2⟩
      rw [hi,Finset.mem_singleton] at hi'
      exact (Finset.mem_erase.mp hh).1 hi'
    rw [h e hne]
  have hn := walk_value_one w
  rw [physicalBlock_walk] at hn
  rw [physicalBlock_walk,physicalBlock_walk] at he
  exact mul_left_cancel₀ (show walkFam w 1 ≠ 0 by
    intro hz; rw [hz,zero_mul] at hn; norm_num at hn) he

private lemma old_held {w : WalkIdx} {p : P} {i : Fin 4} (g : List Step₃)
    (hi : support (walkPattern w) ∩ sqLinks p = {plaqLinks3D p i})
    (hg : (g.map Prod.fst).toFinset = (support (walkPattern w)).erase (plaqLinks3D p i)) :
    heldAt (someLinks p (othersOf i)) (walkVal g) := by
  intro U V h
  unfold walkVal
  apply congrArg List.prod
  apply List.map_congr_left
  intro a ha
  have hs : a.1 ∈ (g.map Prod.fst).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
  rw [hg] at hs
  rw [h a.1 (by
    intro he
    have hh := List.mem_toFinset.mpr he
    rw [(three_edges p i).2] at hh
    have ht := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hs).2,(Finset.mem_erase.mp hh).2⟩
    rw [hi,Finset.mem_singleton] at ht
    exact (Finset.mem_erase.mp hs).1 ht)]

/-! ### A further fresh link on the old path -/

open private touches side_no_loop from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private face_out axisVec from
  Aperanton.TheExactFourWalkSubsumAndItsComplementInTheSignedWilsonTransfer4D
open private node corner corners exit_unique meets from
  Aperanton.ExclusionOfHigherSpinsAtTheSixToEightWilsonExchange4D
open Aperanton.SharpCovarianceOfTwoSquares4D (FarFromSome)
open Aperanton.SquareOfTheSlice4D (mem_outerSet)
local notation "V₀" => Site3D Λ

private def lo (i : Fin 4) : Fin 4 := ![0,1,2,0] i
private def hi (i : Fin 4) : Fin 4 := ![1,3,3,2] i
private def onSide (j i : Fin 4) : Prop := j = lo i ∨ j = hi i

private instance (j i : Fin 4) : Decidable (onSide j i) := by
  unfold onSide
  infer_instance

private lemma side_touches (q : P) (j i : Fin 4) (h : onSide j i) :
    touches (node q j) (plaqLinks3D q i) := by
  rcases h with rfl|rfl <;> fin_cases i <;>
    simp [touches,lo,hi,node,corner,plaqLinks3D,shift_plus,add_comm,add_left_comm]

private lemma incident_square (q : P) (i : Fin 4) : plaqLinks3D q i ∈ sqLinks q := by
  fin_cases i <;> simp [mem_sqLinks,plaqLinks3D]

private lemma connecting_side {q : P} {z : V₀} (hz : ∃ i, z = node q i)
    {b : E} (hb : b ∈ sqLinks q) (hne : ¬ touches z b) :
    ∃ (c : E) (w : V₀), touches z c ∧ touches w c ∧ touches w b := by
  have tbl : ∀ i j : Fin 4, ¬ onSide i j →
      ∃ k l, onSide i k ∧ onSide l k ∧ onSide l j := by decide +kernel
  obtain ⟨i,rfl⟩ := hz
  obtain ⟨j,rfl⟩ : ∃ j, plaqLinks3D q j = b := by
    rcases mem_sqLinks.mp hb with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  obtain ⟨k,l,hi',hl,hj⟩ := tbl i j (fun h ↦ hne (side_touches q i j h))
  exact ⟨plaqLinks3D q k,node q l,side_touches _ _ _ hi',side_touches _ _ _ hl,
    side_touches _ _ _ hj⟩

private lemma bond_only {x y : V₀} {a b : E} (hxy : x ≠ y)
    (ha : touches x a) (ha' : touches y a) (hb : touches x b) (hb' : touches y b) : a = b := by
  obtain ⟨d,rfl⟩ := face_out x a ha
  obtain ⟨c,rfl⟩ := face_out x b hb
  have t : ∀ d c : Dir, (∀ j, inc d j = inc c j) → d = c := by decide +kernel
  have eq := (((at_bond _ _ _).mp ha').resolve_left hxy.symm).symm.trans
    (((at_bond _ _ _).mp hb').resolve_left hxy.symm)
  exact congrArg (bond x) (t d c (fun j ↦ congrFun (add_left_cancel eq : inc d = inc c) j))

private lemma third_vertex {x y z : V₀} {a : E} (hx : touches x a) (hy : touches y a)
    (hz : touches z a) (h : x ≠ y) (h' : z ≠ y) : x = z := by
  unfold touches at hx hy hz
  grind

set_option maxHeartbeats 1800000 in
-- Compare incidences at both ends of the complementary path.
/-- A site just outside p has at most one incident edge returning to p.
If that site is also a corner of q, every edge common to p and q
must therefore contain its unique neighbour on p. -/
private lemma return_to_face {p : P} {a : E} (ha : a ∉ sqLinks p)
    {x z : V₀} (hx : touches x a) (hn : ∃ i, x = node p i)
    (hz : touches z a) (hne : z ≠ x) :
    (∀ i, z ≠ node p i) ∧
    ∀ q : P, (∃ i, z = node q i) → ∀ b ∈ sqLinks q, b ∈ sqLinks p → touches x b := by
  obtain ⟨t,ht,htx,hout,honly⟩ := exit_unique ha hx hn
  have ht' := third_vertex ht hx hz htx hne
  subst t
  refine ⟨hout,?_⟩
  intro q hq b hb hp
  have hnz : ¬ touches z b := fun h ↦ by
    obtain ⟨j,hj⟩ := corners hp h
    exact hout j hj
  obtain ⟨c,w,hc,hw,hwb⟩ := connecting_side hq hb hnz
  obtain ⟨i,hi'⟩ := corners hp hwb
  have he : c = a := honly c hc ⟨i,hi' ▸ hw⟩
  have hwz : w ≠ z := by rintro rfl; exact hnz hwb
  rw [he] at hw
  rw [third_vertex hx hz hw hne.symm hwz]
  exact hwb

private lemma step_touch (a : Step₃) :
    touches (stepSrc a) a.1 ∧ touches (stepDst a) a.1 ∧ stepSrc a ≠ stepDst a := by
  rw [← (step_data a).2,at_bond,at_bond,(step_data a).1]
  exact ⟨Or.inl rfl,Or.inr rfl,by
    rw [← (step_data a).1]
    exact bond_ne _ _⟩

set_option maxHeartbeats 1800000 in
-- Discharge the separation from all three new links.
/-- In a three-bond detour to the opposite end of e, the central bond
cannot share a plaquette with any of the three new bonds of p. This
also holds for a straight path through the periodic boundary. -/
private lemma middle_clear {p : P} {i : Fin 4} {a b c : Step₃}
    (h : Chained (plaqLinks3D p i).1
      [a, b, c] (shiftSite3D (plaqLinks3D p i).1 (plaqLinks3D p i).2))
    (h₁ : a.1 ∉ sqLinks p) (h₃ : c.1 ∉ sqLinks p) :
    FarFromSome p (othersOf i) b.1 := by
  let e := plaqLinks3D p i
  let y := shiftSite3D e.1 e.2
  change stepSrc a = e.1 ∧ stepSrc b = stepDst a ∧ stepSrc c = stepDst b ∧ stepDst c = y at h
  obtain ⟨h₀,hb,hc,h₄⟩ := h
  have hs := incident_square p i
  have ht : touches e.1 e := Or.inl rfl
  have hu : touches y e := Or.inr rfl
  have hxa := (step_touch a).1
  rw [h₀] at hxa
  have hyc := (step_touch c).2.1
  rw [h₄] at hyc
  obtain ⟨hu₁,hu₂⟩ := return_to_face h₁ hxa (corners hs ht) (step_touch a).2.1
    (h₀ ▸ (step_touch a).2.2.symm : stepDst a ≠ e.1)
  obtain ⟨_,hv₂⟩ := return_to_face h₃ hyc (corners hs hu) (step_touch c).1
    (h₄ ▸ (step_touch c).2.2 : stepSrc c ≠ y)
  have hq (q : P) (hq' : b.1 ∈ sqLinks q) :
      (∃ j, stepDst a = node q j) ∧ (∃ j, stepSrc c = node q j) := by
    rw [← hb,hc]
    exact ⟨corners hq' (step_touch b).1, corners hq' (step_touch b).2.1⟩
  constructor
  · intro j he
    obtain ⟨k,hk⟩ := (hq p (he ▸ incident_square p j)).1
    exact hu₁ k hk
  · intro j hj q hq' k hk
    obtain ⟨hi₁,hi₂⟩ := hq q (hk ▸ incident_square q k)
    obtain ⟨j',hj'⟩ := mem_starSet.mp (mem_outerSet.mp hq').2
    have hm : plaqLinks3D p j ∈ sqLinks q := hj' ▸ incident_square q j'
    have he := bond_only (side_no_loop e.1 e.2)
      (hu₂ q hi₁ _ hm (incident_square p j)) (hv₂ q hi₂ _ hm (incident_square p j)) ht hu
    exact plaqLinks3D_ne (M := Λ) (fun _ ↦ by norm_num) p ((mem_othersOf j i).mp hj) he

private lemma fresh_middle {p : P} {i : Fin 4} {g : List Step₃}
    (hg : Chained (plaqLinks3D p i).1 g
      (shiftSite3D (plaqLinks3D p i).1 (plaqLinks3D p i).2))
    (hl : g.length = 3) (hn : (g.map Prod.fst).Nodup)
    (havoid : ∀ x ∈ g, x.1 ∉ sqLinks p) :
    ∃ e, FarFromSome p (othersOf i) e ∧ readsOnce e (walkVal g) := by
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, g = [a,b,c] := by
    match g with
    | [a,b,c] => exact ⟨a,b,c,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at hl
  have hab : a.1 ≠ b.1 := by
    intro h
    exact (List.nodup_cons.mp hn).1 (by simp [h])
  have hcb : c.1 ≠ b.1 := by
    intro h
    exact (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [h])
  refine ⟨b.1, middle_clear hg (havoid a (by simp)) (havoid c (by simp)),?_⟩
  intro V
  refine ⟨dirVal a.2 (V a.1),dirVal c.2 (V c.1),b.2,fun x ↦ ?_⟩
  simp only [walkVal,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Function.update_of_ne hab,Function.update_of_ne hcb,Function.update_self,mul_one,mul_assoc]


set_option maxHeartbeats 1800000 in
-- Recover the missing link from the two labeled supports.
private lemma detour_data {w : WalkIdx} {n : Pattern} (h : eligible w n)
    (hc : actualCell (walkPattern w) n ≠ 0) :
    ∃ (p : P) (i : Fin 4), support (walkPattern w) ∩ sqLinks p = {plaqLinks3D p i} ∧
      support n = ((sqLinks p).erase (plaqLinks3D p i)) ∪
        ((support (walkPattern w)).erase (plaqLinks3D p i)) := by
  have hi := h.2
  obtain ⟨_,_,p,hp⟩ := classification h hc
  rw [← walk_support] at hi
  have hd := Finset.card_sdiff_add_card_inter (support (walkPattern w)) (support n)
  rw [Finset.inter_comm,hi,walk_support,four_walk_size] at hd
  rw [← walk_support] at hd
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp
    (show (support (walkPattern w) \ support n).card = 1 by omega)
  obtain ⟨i,rfl⟩ := mem_starSet.mp (hit (p := p) (e := e) (hp ▸
    Finset.mem_union_left _ (by rw [he]; exact Finset.mem_singleton_self _)))
  refine ⟨p,i,?_,?_⟩
  · rw [← hp,← he]
    ext j
    simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
    tauto
  · ext j
    have hj := Finset.ext_iff.mp he j
    rw [← hp]
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_singleton] at hj ⊢
    tauto


set_option maxHeartbeats 1800000 in
-- Retain the site averages through the complete six-link word.
private lemma detour_mode {w : WalkIdx} {n : Pattern} (hn : eligible w n)
    (hc : actualCell (walkPattern w) n ≠ 0) :
    ∃ (p : P) (i : Fin 4) (y : Ω → SU2Group),
      heldAt (someLinks p (othersOf i)) (walkFam w) ∧
      heldAt (someLinks p (othersOf i)) y ∧ Continuous (completion p i y) ∧
      (∃ e, FarFromSome p (othersOf i) e ∧ readsOnce e y) ∧
      physicalBlock n = fun X Y ↦ completion p i y X * completion p i y Y := by
  obtain ⟨p,i,hi,hs⟩ := detour_data hn hc
  have he : plaqLinks3D p i ∈ support (walkPattern w) :=
    (Finset.mem_inter.mp (hi.symm ▸ Finset.mem_singleton_self _)).1
  obtain ⟨g,hg,hl,hg'⟩ := complementary_path hc (labelDegree_walk w) _ he
  let u := sideWalk p i ++ g
  have hu : u.length = 6 := by simp [u,hl,length_sideWalk]
  have hchain := chained_append (chained_sideWalk p i) hg
  have hb : (u.map Prod.fst).toFinset = support n := by
    rw [hs,← hg',← (three_edges p i).1]
    simp [u]
  have hr : actualCell n (walkPattern w) ≠ 0 := by rwa [actualCell_comm]
  obtain ⟨hsize,_,hv,_⟩ := sixth hr hn.1
  have hnd : (u.map Prod.fst).Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup
      (m := (u.map Prod.fst : Multiset E))).mp
    change (u.map Prod.fst).toFinset.card = (u.map Prod.fst).length
    rw [hb,hsize,List.length_map,hu]
  have hnd' := six_sites (g := u) hu hchain hnd
  have hne : u ≠ [] := by intro h; simp [h] at hu
  have hx (X : Ω) : completion p i (walkVal g) X = χ₁ (walkVal u X) := by
    change χ₁ (plaquetteHolonomy3D (Function.update X (plaqLinks3D p i) (walkVal g X)) p) =
      χ₁ (walkVal (sideWalk p i ++ g) X)
    rw [chi_hol_update (M := Λ) (fun _ ↦ by norm_num),walkVal_append_lists,walkVal_sideWalk]
  have hmid : ∃ e, FarFromSome p (othersOf i) e ∧ readsOnce e (walkVal g) := by
    refine fresh_middle hg hl ?_ ?_
    · unfold u at hnd
      rw [List.map_append] at hnd
      exact (List.nodup_append'.mp hnd).2.1
    intro a ha hav
    have hma : a.1 ∈ (g.map Prod.fst).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
    rw [hg',Finset.mem_erase] at hma
    exact hma.1 (Finset.mem_singleton.mp (hi ▸ Finset.mem_inter.mpr ⟨hma.2,hav⟩))
  refine ⟨p,i,walkVal g,detour_held w p i hi,old_held g hi hg',?_,hmid,?_⟩
  · rw [show completion p i (walkVal g) = fun X ↦ χ₁ (walkVal u X) from funext hx]
    exact (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal u)
  · funext X Y
    have hs₁ := sector_closed_walk hne hchain hnd' hnd (fun e ↦ (n e : ℕ))
      (fun e he ↦ by rw [hv,← hb,ite_eq_left (List.mem_toFinset.mpr he)])
      (fun e he ↦ by rw [hv,← hb,ite_eq_right (fun h ↦ he (List.mem_toFinset.mp h))]) Y X
    have hd : (∏ e, (((n e : ℕ) : ℝ) + 1)) = 2 ^ u.length := by
      have h (e : E) : ((n e : ℕ) : ℝ) + 1 = if e ∈ support n then 2 else 1 := by
        rw [hv]
        split <;> norm_num
      simp only [h,← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
        Finset.prod_const,hsize,hu]
    have heq (τ : Site3D Λ → SU2Group) :
        blockKernel n (gauge3D τ X) Y =
          (2:ℝ)^u.length * ∏ e, spinChar (n e) (linkArg τ Y X e) := by
      unfold blockKernel oneSpin
      rw [Finset.prod_mul_distrib,hd]
      norm_num [linkArg,gauge3D]
    unfold physicalBlock
    simp_rw [heq]
    rw [integral_const_mul,hs₁,mul_div_cancel₀ _ (by positivity : (2:ℝ)^u.length ≠ 0),
      hx,hx,mul_comm]

set_option maxHeartbeats 1800000 in
-- Unfold both independent Haar projections before the cell price.
/-- The bound is on the original squared covariance including all first
and second assignment weights. There is no exponential spatial density
left on either side. -/
private theorem detour_price {w : WalkIdx} {n : Pattern} (hn : eligible w n) :
    actualCell (walkPattern w) n ≤
      fundamental ^ 10 * (0.2893065 * sliceVariance (walkFam w)) := by
  have hf := continuous_walkFam w
  have hv : 0 ≤ sliceVariance (walkFam w) := by
    rw [← fluctuation_cost hf]
    exact integral_nonneg fun _ ↦ mul_self_nonneg _
  by_cases hc : actualCell (walkPattern w) n = 0
  · rw [hc]
    positivity
  obtain ⟨p,i,y,hw,hy,hc',⟨e,hfar,ho⟩,hk⟩ := detour_mode hn hc
  have hr : actualCell n (walkPattern w) ≠ 0 := by rwa [actualCell_comm]
  have hwt := (sixth hr hn.1).2.2.2
  have he : actualCell (walkPattern w) n =
      fundamental ^ 10 * (∫ X, source (walkFam w) X * completion p i y X ∂μ₃)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 (show sliceTotal ≠ 0 from common_probability.1.ne'))
    have hm : physicalBlock (walkPattern w) = fun X Y ↦ walkFam w X * walkFam w Y :=
      funext fun X ↦ funext fun Y ↦ physicalBlock_walk w X Y
    rw [← cell_price,hm,hk,assignmentWeight_walk,hwt,feature_price hf hc']
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (middle_covariance p i hy hc' hf hw e hfar ho) (by positivity)


open private two_copies pair diff fluctuation_pair from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open Aperanton.VarianceOfASquareAtTheSecondWindow4D (su2_square_variance_le_sharp_second)
open Aperanton.WindingLinesAtTheSecondWindow4D (su2_line_variance_side_four_second)

private def varBase : WalkIdx → ℝ
  | .inl _ => 95067 / 100000
  | .inr _ => 10376 / 10000

private theorem base_nn (w : WalkIdx) : 0 ≤ varBase w := by
  cases w <;> norm_num [varBase]

private theorem base_cov (w : WalkIdx) :
    covariance μ₃ expSpatial (walkFam w) (walkFam w) ≤
      varBase w * (∫ V, expSpatial V ∂μ₃)^2 := by
  have hb : (48890 / 100000 : ℝ) ≤ endpoint := by norm_num [endpoint]
  have hu : (endpoint : ℝ) ≤ 48892 / 100000 := by norm_num [endpoint]
  unfold covariance
  simp only [← sq]
  cases w with
  | inl p =>
    exact su2_square_variance_le_sharp_second (M := Λ)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hb hu p
  | inr l => exact su2_line_variance_side_four_second hb hu (lineSite l.1 l.2.1 l.2.2) l.1

set_option maxHeartbeats 1800000 in
-- Carry the two densities through the variance calculation.
private theorem variance_transport (w : WalkIdx) :
    sliceVariance (walkFam w) ≤ 1.0000002 ^ 4 * varBase w := by
  let f := walkFam w
  have hf : Continuous f := continuous_walkFam w
  have hv : 0 ≤ (∫ X, expSpatial X ∂μ₃) :=
    integral_nonneg fun X ↦ (pos_of_mul_pos_right
      ((compare_sp X).1.trans_le (compare_sp X).2.1) (by norm_num)).le
  have hx : (∫ X, expSpatial X ∂μ₃) ≤ 1.0000002 * (∫ X, spatial X ∂μ₃) := by
    rw [← integral_const_mul]
    exact integral_mono (cInt _ sp_ct.2) ((cInt _ sp_ct.1).const_mul _) fun X ↦ (compare_sp X).2.2
  have ht : 2 * covariance μ₃ spatial f f ≤
      1.0000002^2 * (2 * covariance μ₃ expSpatial f f) := by
    have hh : Continuous (diff f) := (hf.comp continuous_fst).sub (hf.comp continuous_snd)
    have ha {u : Ω → ℝ} (hu : Continuous u) : Continuous (pair u) :=
      (hu.comp continuous_fst).mul (hu.comp continuous_snd)
    rw [← two_copies μ₃ sp_ct.1 hf hf,← two_copies μ₃ sp_ct.2 hf hf,← integral_const_mul]
    refine integral_mono (cInt _ ((ha sp_ct.1).mul (hh.mul hh)))
      ((cInt _ ((ha sp_ct.2).mul (hh.mul hh))).const_mul _) fun X ↦ ?_
    rw [← mul_assoc (1.0000002^2:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (mul_self_nonneg _)
    rw [pair,pair,sq,mul_mul_mul_comm (1.0000002:ℝ)]
    exact mul_le_mul (compare_sp _).2.1 (compare_sp _).2.1 (compare_sp _).1.le
      ((compare_sp _).1.trans_le (compare_sp _).2.1).le
  rw [← fluctuation_cost hf,fluctuation_pair hf hf,spatial_center _ _ hf hf]
  apply (div_le_iff₀ (pow_pos common_probability.1 2)).mpr
  calc
    covariance μ₃ spatial f f ≤ 1.0000002^2 * covariance μ₃ expSpatial f f :=
      by linarith only [ht]
    _ ≤ 1.0000002^2 * (varBase w * (1.0000002 * (∫ X, spatial X ∂μ₃))^2) :=
      mul_le_mul_of_nonneg_left ((base_cov w).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hx 2) (base_nn w))) (by norm_num)
    _ = _ := by ring


set_option maxHeartbeats 1800000 in
-- Bound the sum over the filtered row in the original weights.
private lemma detour_row_price (w : WalkIdx) (T : Finset Pattern)
    (hT : ∀ n ∈ T, eligible w n) :
    (∑ n ∈ T, (actualCell (walkPattern w) n + actualCell n (walkPattern w))) ≤
      4 * (perLink w : ℝ) *
        (2 * (0.23527^10 * (0.2893065 * (1.0000002^4 * varBase w)))) := by
  classical
  let A := T.filter (fun n ↦ actualCell (walkPattern w) n ≠ 0)
  have hx (n : Pattern) (hn : n ∈ A) : eligible w n ∧ actualCell (walkPattern w) n ≠ 0 :=
    ⟨hT n (Finset.mem_filter.mp hn).1,(Finset.mem_filter.mp hn).2⟩
  have hprice : (∑ n ∈ A, (actualCell (walkPattern w) n + actualCell n (walkPattern w))) =
      ∑ n ∈ T, (actualCell (walkPattern w) n + actualCell n (walkPattern w)) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn h
    have he : actualCell (walkPattern w) n = 0 := by
      by_contra hh
      exact h (Finset.mem_filter.mpr ⟨hn,hh⟩)
    rw [actualCell_comm n _,he,add_zero]
  rw [← hprice]
  let b : ℝ := 0.23527^10 * (0.2893065 * (1.0000002^4 * varBase w))
  have hnn := base_nn w
  have hb : 0 ≤ b := by unfold b; positivity
  have hu (n : Pattern) (hn : n ∈ A) : actualCell (walkPattern w) n ≤ b := by
    refine (detour_price (hx n hn).1).trans ?_
    have h : 0 ≤ fundamental := by linarith only [fundamental_window.1]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (variance_transport w) (by norm_num)) (pow_nonneg h 10)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h fundamental_window.2 10) (by positivity))
  refine (Finset.sum_le_sum (g := fun _ ↦ 2 * b) fun n hn ↦ ?_).trans ?_
  · rw [actualCell_comm n _,two_mul]
    exact add_le_add (hu n hn) (hu n hn)
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast row_count w A hx)
      (by positivity : 0 ≤ 2 * b)


/-- All six-by-four and four-by-six cells changing a single plaquette.
The same row may wrap the periodic side. -/
theorem detour_total (T : WalkIdx → Finset Pattern)
    (ht : ∀ w, ∀ n ∈ T w, labelDegree n = 6 ∧ (support n ∩ walkLinks w).card = 3) :
    (∑ w : WalkIdx, ∑ n ∈ T w, (actualCell (walkPattern w) n + actualCell n (walkPattern w))) ≤
      0.000898093054 := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun w _ ↦ detour_row_price w (T w) (ht w))).trans ?_
  rw [Fintype.sum_sum_type]
  simp only [perLink,varBase,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    card_plaquettes_side_four,card_lines_side_four]
  norm_num


/-! ### The original two rectangles and the residual -/

open Aperanton.WilsonHaarContraction4D.SixEightExchange (six_overlap reduced retained_exact)


set_option maxHeartbeats 1800000 in
-- Use all labels in the distance calculation.
private lemma near_overlap (w : WalkIdx) {n : Pattern}
    (hn : labelDegree n = 6) (hd : labelDistance (walkPattern w) n ≤ 4)
    (hc : actualCell (walkPattern w) n ≠ 0) : eligible w n := by
  have hr : actualCell n (walkPattern w) ≠ 0 := by rwa [actualCell_comm]
  obtain ⟨hs,hb,_,_⟩ := sixth hr hn
  have hu := six_overlap hs hb.2.1 w
  have he : labelDistance (walkPattern w) n +
      2 * (support n ∩ walkLinks w).card = labelDegree (walkPattern w) + labelDegree n := by
    rw [← walk_support]
    have hh : (support n ∩ support (walkPattern w)).card =
        ∑ e : E, if e ∈ support n ∩ support (walkPattern w) then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp
    rw [hh]
    unfold labelDistance labelDegree
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h₁ := walk_binary w e
    have h₂ := six_binary hr hn e
    simp only [support,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,Nat.dist]
    split <;> omega
  rw [labelDegree_walk,hn] at he
  exact ⟨hn,by omega⟩

/-- The path inserted in place of the old fourth side is read once at
the separate middle link. The three refreshed links and that middle link
are all distinct, even when the first pattern is a winding line. -/
theorem fixed_geometry {w : WalkIdx} {n : Pattern}
    (hn : labelDegree n = 6) (hd : labelDistance (walkPattern w) n ≤ 4)
    (hc : actualCell (walkPattern w) n ≠ 0) :
    ∃ (p : P) (i : Fin 4) (e : E) (y : Ω → SU2Group),
      (e :: someLinks p (othersOf i)).Nodup ∧
      FarFromSome p (othersOf i) e ∧ readsOnce e y ∧
      heldAt (someLinks p (othersOf i)) (walkFam w) ∧
      heldAt (someLinks p (othersOf i)) y ∧ Continuous (completion p i y) ∧
      physicalBlock n = fun X Y ↦ completion p i y X * completion p i y Y := by
  obtain ⟨p,i,y,hw,hy,hct,⟨e,he,hr⟩,hk⟩ := detour_mode (near_overlap w hn hd hc) hc
  refine ⟨p,i,e,y,List.nodup_cons.mpr ⟨?_,?_⟩,he,hr,hw,hy,hct,hk⟩
  · intro h
    obtain ⟨j,_,hj⟩ := mem_someLinks.mp h
    exact he.1 j hj
  exact Aperanton.SixLinksRoundTwoSquares4D.nodup_someLinks
    (M := Λ) (fun _ ↦ by norm_num) p (othersOf_spec i).1

/-- Price before summing over the three or four choices of exchanged
face at a positive bond. -/
theorem row_cell {w : WalkIdx} {n : Pattern} (hn : labelDegree n = 6)
    (hi : (support n ∩ walkLinks w).card = 3) :
    actualCell (walkPattern w) n ≤
      fundamental ^ 10 * (0.2893065 * sliceVariance (walkFam w)) :=
  detour_price ⟨hn,hi⟩

/-- Include even the rows killed by winding or site integration. -/
def shortRows : Finset (Pattern × Pattern) :=
  (fourList ×ˢ (Finset.univ : Finset Pattern)).filter
    fun p ↦ labelDegree p.2 = 6 ∧ labelDistance p.1 p.2 ≤ 4

private def transpose : (Pattern × Pattern) ↪ (Pattern × Pattern) :=
  ⟨Prod.swap,fun _ _ h ↦ by simpa using congrArg Prod.swap h⟩

def charged : Finset (Pattern × Pattern) := shortRows ∪ shortRows.map transpose

private lemma short_mem (m n : Pattern) :
    (m,n) ∈ shortRows ↔ m ∈ fourList ∧ labelDegree n = 6 ∧ labelDistance m n ≤ 4 := by
  simp only [shortRows,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true]

private lemma swapped_mem (m n : Pattern) :
    (m,n) ∈ shortRows.map transpose ↔ (n,m) ∈ shortRows := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,ha,he⟩ := Finset.mem_map.mp h
    change (b,a) = (m,n) at he
    cases he
    exact ha
  exact fun h ↦ Finset.mem_map.mpr ⟨(n,m),h,rfl⟩

theorem separate_orders : Disjoint shortRows (shortRows.map transpose) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨m,n⟩ h h'
  have hs := (short_mem _ _).mp h
  have ht := (short_mem _ _).mp ((swapped_mem _ _).mp h')
  have hm := degree_walk_mem hs.1
  exact (show (4:ℕ) ≠ 6 by decide) (hm.symm.trans ht.2.1)

theorem inside_unpaid : charged ⊆ unpaidPairs := by
  rintro ⟨m,n⟩ h
  rw [mem_unpaidPairs]
  rcases Finset.mem_union.mp h with hf|hr
  · have hd := ((short_mem _ _).mp hf).2.1
    exact Or.inr fun hn ↦ by have := degree_walk_mem hn; omega
  · have hd := ((short_mem _ _).mp ((swapped_mem _ _).mp hr)).2.1
    exact Or.inl fun hm ↦ by have := degree_walk_mem hm; omega

set_option maxHeartbeats 1800000 in
-- Regroup both finite assignment orders by walk index.
/-- The actual ordered charge. Both directions are counted even for
straight winders. Each assignment occurs at most once in each direction. -/
theorem short_price :
    (∑ p ∈ charged, actualCell p.1 p.2) ≤ 0.000898093054 := by
  let f (m n : Pattern) := actualCell m n + actualCell n m
  let R (w : WalkIdx) := (Finset.univ : Finset Pattern).filter
    (fun n ↦ labelDegree n = 6 ∧ labelDistance (walkPattern w) n ≤ 4)
  let T (w : WalkIdx) := (R w).filter (fun n ↦ actualCell (walkPattern w) n ≠ 0)
  have ht (w : WalkIdx) (n : Pattern) (h : n ∈ T w) : eligible w n := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
    obtain ⟨hn,hd⟩ := (Finset.mem_filter.mp h₁).2
    exact near_overlap w hn hd h₂
  have hsum (w : WalkIdx) :
      (∑ n ∈ R w, f (walkPattern w) n) = ∑ n ∈ T w, f (walkPattern w) n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn h
    have hz : actualCell (walkPattern w) n = 0 :=
      Classical.byContradiction fun h' ↦ h (Finset.mem_filter.mpr ⟨hn,h'⟩)
    unfold f
    rw [actualCell_comm n _,hz,add_zero]
  rw [charged, Finset.sum_union separate_orders, Finset.sum_map, ← Finset.sum_add_distrib]
  change (∑ p ∈ shortRows, f p.1 p.2) ≤ _
  rw [shortRows, Finset.sum_filter, Finset.sum_product, fourList, Finset.sum_map]
  have hrow (w : WalkIdx) : (∑ n : Pattern,
      if labelDegree n = 6 ∧ labelDistance (walkPattern w) n ≤ 4 then f (walkPattern w) n else 0) =
      ∑ n ∈ T w, f (walkPattern w) n := by
    rw [← hsum]
    unfold R
    rw [Finset.sum_filter]
  change (∑ w : WalkIdx, ∑ n : Pattern,
    if labelDegree n = 6 ∧ labelDistance (walkPattern w) n ≤ 4 then f (walkPattern w) n else 0) ≤ _
  simp_rw [hrow]
  exact detour_total T ht

set_option maxHeartbeats 1800000 in
-- Use the full finite complement in the signed sum.
/-- Original signed budget after just the two oriented short rectangles
and the zero-cell exclusions. The high-degree pairs have no cutoff. -/
theorem signed_remainder :
    unpaid ≤ vacuum ^ 2 * sliceTotal ^ 4 *
      ((∑ p ∈ reduced (unpaidPairs \ charged), actualCell p.1 p.2) + 0.000898093054) -
      (secondForm * sliceTotal / firstForm - firstForm)^2 := by
  have he : (∑ p ∈ unpaidPairs \ charged, actualCell p.1 p.2) +
      (∑ p ∈ charged, actualCell p.1 p.2) = ∑ p ∈ unpaidPairs, actualCell p.1 p.2 :=
    Finset.sum_sdiff inside_unpaid
  rw [unpaid_exact,← he,retained_exact (unpaidPairs \ charged)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl short_price) (by positivity)) le_rfl

end
end Aperanton.WilsonHaarContraction4D.DetourRows
