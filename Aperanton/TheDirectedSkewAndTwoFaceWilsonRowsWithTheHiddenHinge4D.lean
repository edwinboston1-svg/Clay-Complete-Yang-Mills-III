/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoTangentsForTheEnergyOfTheSignedWilsonResponseAndItsPartners4D

/-!
# Both directions of the disjoint skew and strip rows

For six distinct positive bonds in each slot, disjoint supports have
label distance twelve. Reverse membership tests the hinge, even though
it is absent from the visible assignment. The two six-step rectangles
overlap on these entries. The partition below prices each entry once
and leaves the other rows and the full deep square explicit.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option Elab.async false
open MeasureTheory
namespace Aperanton.WilsonHaarContraction4D.HingeRows
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonHaarContraction4D.WholeSixCheck
open Aperanton.WilsonHaarContraction4D.SixRows
open Aperanton.WilsonHaarContraction4D.JointDiagonal
open Aperanton.WilsonHaarContraction4D.DirectedRows (compatible)
open Aperanton.WilsonHaarContraction4D.SeparatedPanel (flag flag_iff doubleRows)
open Aperanton.WilsonHaarContraction4D.ReturnedStrip
  (signedStrip signedStrip_eq chargeOn heavy heavy_range reverse_iff leftover_iff)
open Aperanton.WilsonHaarContraction4D.StripCover (leftover misses)
open Aperanton.WilsonHaarContraction4D.ThreeSheets (shortRows deep tiny)
open Aperanton.WilsonHaarContraction4D.Rooted (contacts square forward both mem_wide mem_skew)
open Aperanton.WilsonHaarContraction4D.RepeatedRows (weight radius sixUp sixUp_iff)
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.HexagonsAndSteps4D (descChoice)
open private sixAt from Aperanton.TheListedSixAndEightWalksInTheJointWilsonSquare4D
open private required from Aperanton.DirectedGramCostsAndTheSurvivingOrderedWilsonCells4D
open private no_cut from Aperanton.APrivateLinkVarianceFloorForTheSignedWilsonExchangeRows4D
open private weight_iff from Aperanton.BothOrdersOfTheWilsonSpinTailFromTheIntegratedDensitySquare4D

noncomputable section
local notation "J" => descChoice 11
local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "E" => Link3D Λ
local notation "I₂" => (Pattern × Pattern)

def skewRows : Finset Pattern := keys (sixAt 3)

private theorem in_six {f : ℕ} {m : Pattern} (h : m ∈ keys (sixAt f)) : m ∈ six := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,(List.mem_filter.mp hd).1,rfl⟩)

private theorem unique {f g : ℕ} {m : Pattern} (h : m ∈ keys (sixAt f))
    (h' : m ∈ keys (sixAt g)) : f = g := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  obtain ⟨e,he,h⟩ := List.mem_map.mp (List.mem_toFinset.mp h')
  have h₁ := List.mem_filter.mp hd
  have h₂ := List.mem_filter.mp he
  have h₃ := List.inj_on_of_nodup_map nodup_six h₂.1 h₁.1 h
  subst e
  exact (beq_iff_eq.mp h₁.2).symm.trans (beq_iff_eq.mp h₂.2)

theorem distinct : Disjoint skewRows signedStrip := by
  rw [signedStrip_eq,Finset.disjoint_left]
  intro m hm hn
  exact (by decide : (3:ℕ) ≠ 2) (unique hm hn)

private lemma live {m : Pattern} (h : m ∈ six) : actualCell m m ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (by norm_num) (member h).2)

private lemma large {m : Pattern} (h : m ∈ six) :
    (0.23526:ℝ)^6 ≤ assignmentWeight m := by
  rw [(sixth (live h) (member h).1).2.2.2]
  exact pow_le_pow_left₀ (by norm_num) fundamental_window.1 _

private lemma nonheavy {m : Pattern} (h : m ∈ six) : m ∉ heavy := by
  intro hh
  have := (heavy_range hh).1
  rw [(member h).1] at this
  omega

private lemma keep_weight {m n : Pattern} (h : m ∈ six) (k : n ∈ six) :
    (m,n) ∉ forward := by
  rw [forward,Finset.mem_union,mem_wide,mem_skew,(member h).1]
  have he := large k
  exact fun h' ↦ by rcases h' with h'|h' <;> linarith only [he,h']

set_option maxHeartbeats 3600000 in
-- Every later deletion must be checked on both coordinates.
theorem cutoffs {m n : Pattern} (hm : m ∈ six) (hn : n ∈ six)
    (hs : ¬ (m ∈ signedStrip ∧ n ∈ signedStrip)) :
    (m,n) ∈ mixedSix ↔ (m,n) ∈ leftover := by
  classical
  have hc : (m,n) ∈ mixedSix ↔ (m,n) ∈ contacts := by
    rw [mixedSix,Finset.mem_filter,sixUp_iff]
    simp only [(sixth (live hm) (member hm).1).1,(sixth (live hn) (member hn).1).1,
      le_refl,and_true,hm,true_or]
  rw [hc]
  constructor
  · intro h
    have a := (Finset.mem_sdiff.mp h).1
    have b := (Finset.mem_sdiff.mp a).1
    have c := (Finset.mem_sdiff.mp b).1
    have d := (Finset.mem_sdiff.mp c).1
    have e := (Finset.mem_sdiff.mp d).1
    exact (Finset.mem_sdiff.mp e).1
  intro h
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨h,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · intro ht
    have hu := AllSlabs.trials_eight (Finset.mem_diag.mp ht).1
    rw [(member hm).1] at hu
    omega
  · rintro ht
    rcases Finset.mem_union.mp ht with ht|ht
    · rcases Finset.mem_union.mp ht with ht|ht
      · have hu := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2.1).2.1
        change 10 ≤ labelDegree m at hu
        rw [(member hm).1] at hu
        omega
      · have hu := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2.2.2).2.1
        change 10 ≤ labelDegree n at hu
        rw [(member hn).1] at hu
        omega
    · exact nonheavy hm ((reverse_iff m n).mp ht).2.1
  · exact fun ht ↦ hs (Uneven.compatible.2 m n ht)
  · have nt {b : Pattern} (h : b ∈ six) : b ∉ tiny := by
      rw [weight_iff]
      exact not_le.mpr (lt_of_lt_of_le (by norm_num) (large h))
    intro ht
    rcases Finset.mem_union.mp ht with ht|ht
    · exact nt hn (Finset.mem_product.mp ht).2
    · exact nt hm (Finset.mem_product.mp ht).1
  · exact fun ht ↦ nonheavy hm (Finset.mem_sdiff.mp (Finset.mem_product.mp ht).1).1
  · intro ht
    rcases Finset.mem_union.mp ht with ht|ht
    · exact keep_weight hm hn ht
    · obtain ⟨⟨x,y⟩,hx,he⟩ := Finset.mem_image.mp ht
      change (y,x) = (m,n) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact keep_weight hn hm hx

set_option maxHeartbeats 8000000 in
-- Positive bonds at coordinate three are included in each cut test.
private theorem zero_flags (i : Fin 3) :
    (sixAt 3).all (fun d ↦ !(flag i d)) = true := by
  fin_cases i <;> decide +kernel

private lemma cuts {m : Pattern} {f : ℕ} (h : m ∈ keys (sixAt f)) (hf : f = 2 ∨ f = 3)
    (i : Fin 3) : Even (cutCount i m) := by
  rcases hf with rfl|rfl
  · exact no_cut h i
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  have hg := List.all_eq_true.mp descsH_good d (List.mem_filter.mp hd).1
  have hz := List.all_eq_true.mp (zero_flags i) d hd
  exact Nat.not_odd_iff_even.mp fun ho ↦ by
    rw [(flag_iff hg i).mpr ho] at hz
    cases hz

private lemma separated_distance {m n : Pattern} (hm : m ∈ six) (hn : n ∈ six)
    (hd : Disjoint (support m) (support n)) : labelDistance m n = 12 := by
  have eq (e : E) : Nat.dist (m e : ℕ) (n e : ℕ) = (m e : ℕ) + (n e : ℕ) := by
    by_cases hh : (m e : ℕ) = 0
    · simp [hh,Nat.dist]
    have ht : (n e : ℕ) = 0 := by
      by_contra h
      exact Finset.disjoint_left.mp hd (Finset.mem_filter.mpr ⟨Finset.mem_univ e,hh⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ e,h⟩)
    simp [ht,Nat.dist]
  unfold labelDistance
  simp_rw [eq,Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (member hm).1 (member hn).1

private lemma main_test {m n : Pattern} {f g : ℕ} (hm : m ∈ keys (sixAt f))
    (hn : n ∈ keys (sixAt g)) (hf : f = 2 ∨ f = 3) (hg : g = 2 ∨ g = 3)
    (hd : Disjoint (support m) (support n)) :
    (m,n) ∈ leftover ↔ ¬ (m ∈ signedStrip ∧ misses m n) := by
  classical
  have h₁ := in_six hm
  have h₂ := in_six hn
  rw [leftover_iff]
  have he := separated_distance h₁ h₂ hd
  have hne : m ≠ n := by
    rintro rfl
    simp [labelDistance,Nat.dist] at he
  have hcomp : compatible (m,n) :=
    ⟨(required (live h₁)).1,(required (live h₂)).1,
      fun i ↦ (cuts hm hf i).add (cuts hn hg i)⟩
  have hx : (m,n) ∉ doubleRows := by
    intro ht
    obtain ⟨_,d,h,_,_,hh,_⟩ := Finset.mem_filter.mp ht
    have hy : m ∈ keys (sixAt 4) :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,h,(congrArg Prod.fst hh).symm⟩)
    have := unique hm hy
    omega
  exact ⟨fun h ↦ h.2.2.2, fun h ↦
    ⟨⟨⟨⟨⟨band h₁,band h₂⟩,fun h' ↦ hne h'.2⟩,(fun _ _ _ _ ↦ hcomp.2.1.2.2.2 (member h₂).1),
      fun _ _ _ _ ↦ hcomp.1.2.2.2 (member h₁).1⟩,
      fun h' ↦ (by omega : labelDistance m n ≠ 4) h'.2⟩,hcomp,hx,h⟩⟩

open Aperanton.PairsOfTwoPlanes4D (mem_sideOrder corner_common)
open Aperanton.PairsOfOnePlane4D (common_link)
open Aperanton.WalkRoundTwoSquares4D (mem_map_fst_sixWalk)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.SomeLinksOfASquare4D (mem_someLinks)
open Aperanton.ChoiceWithASectorOfRankOne4D (walkChoice_val_of_mem)
open private sides chooseTag from Aperanton.TheTwoPlaquettesOfEveryListedSixWalkWithTwoFreeLinks4D

def hinge (s : Pattern) : E :=
  plaqLinks3D (sides (chooseTag s)).1 (sides (chooseTag s)).2.1

private lemma sides_test (p q : Plaquette3D Λ) (i j : Fin 4) (k s : Pattern)
    (hc : plaqLinks3D p i = plaqLinks3D q j)
    (eq : s = Aperanton.ChoiceWithASectorOfRankOne4D.walkChoice 11
      (Aperanton.SixLinksRoundTwoSquares4D.sixWalk p i q j))
    (hd : Disjoint (support k) (support s)) :
    ((∀ r, (k (plaqLinks3D p r) : ℕ) = 0) ∧ (∀ r, (k (plaqLinks3D q r) : ℕ) = 0)) ↔
    plaqLinks3D p i ∉ support k := by
  have zero (e : E)
      (he : e ∈ (Aperanton.SixLinksRoundTwoSquares4D.sixWalk p i q j).map Prod.fst) :
      (k e : ℕ) = 0 := by
    by_contra hn
    have hv : (s e : ℕ) = 1 := by
      rw [eq]
      exact walkChoice_val_of_mem (N := 11) he
    exact Finset.disjoint_left.mp hd (Finset.mem_filter.mpr ⟨Finset.mem_univ e,hn⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ e,by rw [hv]; decide⟩)
  rw [support,Finset.mem_filter,not_and]
  constructor
  · exact fun h _ ht ↦ ht (h.1 i)
  intro hh
  have h₀ : (k (plaqLinks3D p i) : ℕ) = 0 := not_not.mp (hh (Finset.mem_univ _))
  constructor
  · intro r
    by_cases hr : r = i
    · rw [hr]
      exact h₀
    apply zero (plaqLinks3D p r)
    rw [mem_map_fst_sixWalk]
    exact Or.inl (mem_someLinks.mpr ⟨r,mem_sideOrder i r hr,rfl⟩)
  · intro r
    by_cases hr : r = j
    · rw [hr,← hc]
      exact h₀
    apply zero (plaqLinks3D q r)
    rw [mem_map_fst_sixWalk]
    exact Or.inr (mem_someLinks.mpr ⟨r,mem_sideOrder j r hr,rfl⟩)

private lemma tag_test (z : (Plaquette3D Λ × Bool) ⊕ Aperanton.PairsOfTwoPlanes4D.Corner)
    {k s : Pattern} (eq : s = StripCover.index z)
    (hd : Disjoint (support k) (support s)) :
    ((∀ r, (k (plaqLinks3D (StripCover.first z) r) : ℕ) = 0) ∧
     (∀ r, (k (plaqLinks3D (StripCover.second z) r) : ℕ) = 0)) ↔
    plaqLinks3D (sides z).1 (sides z).2.1 ∉ support k := by
  refine sides_test (sides z).1 (sides z).2.2.1 (sides z).2.1 (sides z).2.2.2 k s ?_ eq hd
  cases z with
  | inl x => exact common_link x.1 x.2
  | inr x => exact corner_common x

private lemma hinge_test {k s : Pattern} (hs : s ∈ signedStrip)
    (hd : Disjoint (support k) (support s)) :
    misses s k ↔ hinge s ∉ support k := by
  classical
  rw [signedStrip_eq] at hs
  refine tag_test (chooseTag s) ?_ hd
  rw [chooseTag,dite_eq_left hs]
  exact Classical.choose_spec (StripCover.covered hs)

set_option maxHeartbeats 2400000 in
-- Unfold only the two directional membership tests.
theorem both_orders {k s : Pattern} (hk : k ∈ skewRows) (hs : s ∈ signedStrip)
    (hd : Disjoint (support k) (support s)) :
    (k,s) ∈ mixedSix ∧ ((s,k) ∈ mixedSix ↔ hinge s ∈ support k) := by
  have hn := Finset.disjoint_left.mp distinct hk
  have hs' := hs
  rw [signedStrip_eq] at hs'
  have hu := in_six (f := 2) hs'
  have hv := in_six (f := 3) hk
  have ht : ¬ (k ∈ signedStrip ∧ s ∈ signedStrip) := fun h ↦ hn h.1
  rw [cutoffs hv hu ht,cutoffs hu hv (fun h ↦ ht h.symm),
    main_test (f := 3) (g := 2) hk hs' (.inr rfl) (.inl rfl) hd,
    main_test (f := 2) (g := 3) hs' hk (.inl rfl) (.inr rfl) hd.symm,
    hinge_test hs hd]
  simp [hs,hn]

def forwardSet := (skewRows ×ˢ signedStrip).filter fun p ↦
  Disjoint (support p.1) (support p.2)
def reverseSet := (forwardSet.filter fun p ↦ hinge p.2 ∈ support p.1).image Prod.swap
def directed := forwardSet ∪ reverseSet

private lemma inverse_keys (S T : Finset Pattern) (hd : Disjoint S T)
    (F : Finset I₂) (hf : F ⊆ S ×ˢ T) (h : I₂ → Prop) [DecidablePred h] :
    Disjoint F ((F.filter h).image Prod.swap) := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp'
  have h₁ := hf hp
  have h₂ := hf (Finset.mem_filter.mp hq).1
  rw [Finset.mem_product] at h₁ h₂
  exact Finset.disjoint_left.mp hd h₁.1 h₂.2

theorem no_duplicate : Disjoint forwardSet reverseSet :=
  inverse_keys skewRows signedStrip distinct forwardSet (Finset.filter_subset _ _)
    (fun p ↦ hinge p.2 ∈ support p.1)

private lemma included_of {F V : Finset I₂} {h : I₂ → Prop} [DecidablePred h]
    (ht : ∀ p ∈ F, p ∈ V ∧ (p.swap ∈ V ↔ h p)) :
    F ∪ (F.filter h).image Prod.swap ⊆ V := by
  refine Finset.union_subset (fun p hp ↦ (ht p hp).1) ?_
  intro p hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hq
  exact (ht q h₁).2.mpr h₂

private lemma ordered_inclusion (S T : Finset Pattern) (V : Finset I₂)
    (d h : I₂ → Prop) [DecidablePred d] [DecidablePred h]
    (ht : ∀ k ∈ S, ∀ s ∈ T, d (k, s) → (k, s) ∈ V ∧ ((s, k) ∈ V ↔ h (k, s))) :
    let F := (S ×ˢ T).filter d
    F ∪ (F.filter h).image Prod.swap ⊆ V := by
  apply included_of
  rintro ⟨k,s⟩ hp
  rw [Finset.mem_filter,Finset.mem_product] at hp
  exact ht k hp.1.1 s hp.1.2 hp.2

theorem included : directed ⊆ mixedSix :=
  ordered_inclusion skewRows signedStrip mixedSix
    (fun p ↦ Disjoint (support p.1) (support p.2))
    (fun p ↦ hinge p.2 ∈ support p.1)
    (fun _ hk _ hs hd ↦ both_orders hk hs hd)

theorem exact_split :
    weight (sixUp contacts) (sixUp square) =
      0.77745 * (chargeOn forwardSet + chargeOn reverseSet) +
        weight (sixUp contacts \ directed) (sixUp square) := by
  have hs : directed ⊆ sixUp contacts := included.trans (Finset.filter_subset _ _)
  have hu : chargeOn directed = chargeOn forwardSet + chargeOn reverseSet :=
    Finset.sum_union no_duplicate
  have ht : chargeOn (sixUp contacts \ directed) + chargeOn directed =
      chargeOn (sixUp contacts) := Finset.sum_sdiff hs
  unfold weight
  linarith only [hu,ht]

theorem corrected :
    chargeOn (mixedSix \ directed) + chargeOn directed +
      0.0000340736 + pairAmount six six ≤ 2 * Real.sqrt (pairAmount six six) * radius := by
  have hs : chargeOn (mixedSix \ directed) + chargeOn directed = chargeOn mixedSix :=
    Finset.sum_sdiff included
  rw [hs]
  exact signed_six

end
end Aperanton.WilsonHaarContraction4D.HingeRows
