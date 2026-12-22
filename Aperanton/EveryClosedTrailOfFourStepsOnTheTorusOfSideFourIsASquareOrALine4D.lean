/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CyclesOfTheLengthsFourAndSixOnTheTorusOfSideFourAsWalksWithTheirFreeLinks4D
import Aperanton.EntriesOfTheSumOfSquaresFromTheCovarianceRulesOfSU2OnTheSlice4D

/-!
# Every closed trail of four steps on the torus of side four is a square or a line

## What it binds
`descsP`, `descsL`, `descsH`, `walkD`, `freeD`, `plaqD` of the family of the cycles of the
lengths four and six; `closedWalks`, `card_closedWalks_four_values` of root 2029; `orbit`,
`revWalk`, `linkSet`, `closedNB_of_chained` of root 2034; `Chained` of root 2027; `walkVal` of
root 2016; `su2_walk_sq_bound`, `su2_square_sq_bound` of root 2017; `spatW`, `wilsonP`,
`sliceHaar3D`.

## The statement it supplies
* The character of the member along a walk does not change under a rotation of the walk or
  under the passage to the walk in the other direction (`charPlaq_walkVal_rotate`,
  `charPlaq_walkVal_revWalk`, `charPlaq_walkVal_of_mem_orbit`), for every continuous unitary
  representation of every group.
* A finite set of closed walks with no backtracking of the length `n`, with different links and
  pairwise different sets of links, whose `2 n` lists fill the number of the closed walks with
  no backtracking of the length `n`, holds a list of every such walk (`mem_orbit_of_card_eq`).
* On the slice of side four: `240 · 8 = 1920` and `2560 · 12 = 30720`, so every closed walk
  with no backtracking of four steps is one of the eight lists of a square or of a line of the
  family, and every one of six steps is one of the twelve lists of a cycle of the family
  (`mem_orbit_four`, `mem_orbit_six`; the walk is given by its length and `ClosedNB`, the
  two parts of `mem_closedWalks`).
* Hence, for SU(2) at Wilson's weight with `0.32956 ≤ β ≤ 0.32957`: for every closed trail `g`
  of four steps (a walk from a site to itself with different links) and every continuous
  `Ψ ≥ 0` free of the links of `g`,

      ∫ χ(g)² Ψ dν   ≤   1.0747 ∫ Ψ dν

  (`su2_closed_trail_four_sq_le`): the square by its certified second moment, the line by its
  four free links.
* For every member `d` of the family and every list `x` of its walk, the same integral is at
  most `1 + 3 (0.2035)^k` times the integral of `Ψ`, `k` the number of the free links of `d`
  (`su2_orbit_member_sq_le`); for every closed trail of six steps at most `1.12424`
  (`su2_closed_trail_six_sq_le`); a sum over the 2560 cycles of the length six of a function of
  the number of the free links is `1152 F(2) + 256 F(3) + 1152 F(4)` (`sum_descsH_by_free`).

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976)
and its forms with a greater bar: the trace of one step of the layer is bounded by a sum over
the closed trails by their length with a ceiling of the second moment at each length, and this
is the ceiling at the length four.

## From which hypotheses
None beyond those written.

## The domain of the theorems
Every slice in the sections 1 and 2; the slice `fun _ ↦ 2 * 2` in the sections 3 and 4.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.ClosedTrailsOfFourSteps4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.ClosedTrailsOnTheSlice4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (Chained)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.SquareOfTheSlice4D (sqSet mem_sqSet plaqLinks3D_mem_sqLinks)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal dirVal)
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.SecondMomentOfAFamily4D (su2_walk_sq_bound su2_square_sq_bound)
open Aperanton.GramEntriesFromTheRules4D (weight_nonneg)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulCTF (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The character along the lists of a walk -/

section Lists

variable {M : Fin 3 → ℕ}

theorem walkVal_append_lists {G : Type*} [Group G] (g₁ g₂ : List (Step M))
    (V : Link3D M → G) : walkVal (g₁ ++ g₂) V = walkVal g₁ V * walkVal g₂ V := by
  unfold walkVal
  rw [List.map_append, List.prod_append]

theorem dirVal_not {G : Type*} [Group G] (b : Bool) (v : G) :
    dirVal (!b) v = (dirVal b v)⁻¹ := by
  cases b
  · rfl
  · exact (inv_inv v).symm

/-- The member along the walk in the other direction is the inverse of the member along the
walk. -/
theorem walkVal_revWalk {G : Type*} [Group G] (g : List (Step M)) (V : Link3D M → G) :
    walkVal (revWalk g) V = (walkVal g V)⁻¹ := by
  have h : (fun x : Step M ↦ dirVal x.2 (V x.1)) ∘ revStep =
      (fun y : G ↦ y⁻¹) ∘ fun x : Step M ↦ dirVal x.2 (V x.1) := by
    funext s
    exact dirVal_not s.2 (V s.1)
  unfold walkVal revWalk
  rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map, h]

/-- The character along a rotation of a walk is the character along the walk. -/
theorem charPlaq_walkVal_rotate {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : List (Step M)) (k : ℕ) (V : Link3D M → G) :
    charPlaq G R (walkVal (g.rotate k) V) = charPlaq G R (walkVal g V) := by
  have e : walkVal (g.drop (k % g.length)) V * walkVal (g.take (k % g.length)) V =
      (walkVal (g.take (k % g.length)) V)⁻¹ *
        (walkVal (g.take (k % g.length)) V * walkVal (g.drop (k % g.length)) V) *
        ((walkVal (g.take (k % g.length)) V)⁻¹)⁻¹ := by group
  rw [List.rotate_eq_drop_append_take_mod, walkVal_append_lists, e, charPlaq_conj,
    ← walkVal_append_lists, List.take_append_drop]

/-- The character along the walk in the other direction is the character along the walk. -/
theorem charPlaq_walkVal_revWalk {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g : List (Step M)) (V : Link3D M → G) :
    charPlaq G R (walkVal (revWalk g) V) = charPlaq G R (walkVal g V) := by
  rw [walkVal_revWalk, charPlaq_inv]

/-- **Every list of a walk has the character of the walk.** -/
theorem charPlaq_walkVal_of_mem_orbit {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {g x : List (Step M)} (hx : x ∈ orbit g) (V : Link3D M → G) :
    charPlaq G R (walkVal x V) = charPlaq G R (walkVal g V) := by
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
    exact charPlaq_walkVal_rotate R g k V
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
    rw [charPlaq_walkVal_rotate, charPlaq_walkVal_revWalk]

end Lists

/-! ## Section 2. A family that fills the count -/

section Fill

variable {M : Fin 3 → ℕ}

/-- The lists of a set of walks of `n` different links with pairwise different sets of links
number `2 n` times the walks. -/
theorem card_biUnion_orbit {n : ℕ} (S : Finset (List (Step M)))
    (hS : ∀ g ∈ S, g.length = n ∧ (g.map Prod.fst).Nodup)
    (hd : ∀ g ∈ S, ∀ g' ∈ S, linkSet g = linkSet g' → g = g') :
    (S.biUnion orbit).card = 2 * n * S.card := by
  have hdis : (S : Set (List (Step M))).PairwiseDisjoint orbit := by
    intro g hg g' hg' hne
    change Disjoint (orbit g) (orbit g')
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hne (hd g (Finset.mem_coe.mp hg) g' (Finset.mem_coe.mp hg')
      ((linkSet_of_mem_orbit hx).symm.trans (linkSet_of_mem_orbit hx')))
  have h2 : ∑ g ∈ S, (orbit g).card = ∑ _g ∈ S, 2 * n :=
    Finset.sum_congr rfl fun g hg ↦ by rw [card_orbit (hS g hg).2, (hS g hg).1]
  rw [Finset.card_biUnion hdis, h2, Finset.sum_const, smul_eq_mul]
  exact mul_comm _ _

/-- **A family whose lists fill the count holds a list of every closed walk with no
backtracking.** -/
theorem mem_orbit_of_card_eq [∀ a, NeZero (M a)] {n : ℕ} (S : Finset (List (Step M)))
    (hS : ∀ g ∈ S, g.length = n ∧ ClosedNB g ∧ (g.map Prod.fst).Nodup)
    (hd : ∀ g ∈ S, ∀ g' ∈ S, linkSet g = linkSet g' → g = g')
    (hcard : (closedWalks M n).card = 2 * n * S.card) {x : List (Step M)}
    (hlen : x.length = n) (hnb : ClosedNB x) : ∃ g ∈ S, x ∈ orbit g := by
  have hx : x ∈ closedWalks M n := mem_closedWalks.mpr ⟨hlen, hnb⟩
  have hsub : S.biUnion orbit ⊆ closedWalks M n := by
    intro y hy
    obtain ⟨g, hg, hyg⟩ := Finset.mem_biUnion.mp hy
    exact orbit_subset_closedWalks (hS g hg).1 (hS g hg).2.1 hyg
  have hle : (closedWalks M n).card ≤ (S.biUnion orbit).card := by
    rw [card_biUnion_orbit S (fun g hg ↦ ⟨(hS g hg).1, (hS g hg).2.2⟩) hd, hcard]
  rw [← Finset.eq_of_subset_of_card_le hsub hle] at hx
  exact Finset.mem_biUnion.mp hx

/-- A relation that holds from every earlier member of a list to every later one, read in both
orders, holds between every two different members. -/
theorem pairwise_both {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b
  | [], _, a, ha, _, _, _ => absurd ha (List.not_mem_nil)
  | x :: l, h, a, ha, b, hb, hab => by
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd rfl hab
        · exact h1 b hb'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact hR _ _ (h1 a ha')
        · exact pairwise_both hR h2 a ha' b hb' hab

end Fill

/-! ## Section 3. The closed walks of four and of six steps on the torus of side four -/

section SideFour

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-- Two members of the family with one set of links have one walk. -/
theorem walkD_eq_of_linkSet_eq {d d' : Desc} (hd : d ∈ descs) (hd' : d' ∈ descs)
    (h : linkSet (walkD d) = linkSet (walkD d')) : walkD d = walkD d' := by
  by_contra hne
  have hdd : d ≠ d' := fun e ↦ hne (by rw [e])
  exact pairwise_both (fun a b hab ↦ hab.symm) descs_pairwise d hd d' hd' hdd h

/-- The walk of a member of the family is closed with no backtracking. -/
theorem closedNB_walkD {d : Desc} (hd : d ∈ descs) : ClosedNB (walkD d) :=
  closedNB_of_chained (chained_walkD (good_of_mem hd)) (nodup_links_walkD (good_of_mem hd))

theorem length_walkD_of_mem_descsP {d : Desc} (hd : d ∈ descsP) : (walkD d).length = 4 := by
  rw [length_walkD]
  rcases mvs_of_mem_descsP hd with h | h | h <;> rw [h] <;> rfl

theorem length_walkD_of_mem_descsL {d : Desc} (hd : d ∈ descsL) : (walkD d).length = 4 := by
  have h := List.all_eq_true.mp descsL_shape d hd
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [length_walkD]
  exact h.1

theorem length_walkD_of_mem_descsH {d : Desc} (hd : d ∈ descsH) : (walkD d).length = 6 := by
  have h := List.all_eq_true.mp descsH_shape d hd
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rw [length_walkD]
  exact h.1

/-- The walks of a list of members of the family, as a set: its number is the length of the
list. -/
theorem card_toFinset_map_walkD {l : List Desc} (hl : ∀ d ∈ l, d ∈ descs) (hn : l.Nodup) :
    (l.map walkD).toFinset.card = l.length := by
  have h1 : (l.map walkD).Nodup := by
    refine List.Nodup.map_on ?_ hn
    intro a ha b hb hab
    by_contra hne
    have hp : descs.Pairwise fun a b ↦ walkD a ≠ walkD b :=
      descs_pairwise.imp fun hab heq ↦ hab (by rw [heq])
    exact pairwise_both (fun a b hab ↦ hab.symm) hp a (hl a ha) b (hl b hb) hne hab
  rw [List.toFinset_card_of_nodup h1, List.length_map]

theorem descs_nodup : descs.Nodup := by
  have h := fam_nodup
  rw [fam] at h
  exact List.Nodup.of_map _ h

theorem descsP_nodup : descsP.Nodup := by
  have h := descs_nodup
  rw [descs] at h
  exact List.Nodup.of_append_left h

theorem descsL_nodup : descsL.Nodup := by
  have h := descs_nodup
  rw [descs] at h
  exact List.Nodup.of_append_left (List.Nodup.of_append_right h)

theorem descsH_nodup : descsH.Nodup := by
  have h := descs_nodup
  rw [descs] at h
  exact List.Nodup.of_append_right (List.Nodup.of_append_right h)

/-- The descriptors of the squares and of the lines. -/
def descs4 : List Desc := descsP ++ descsL

theorem mem_descs_of_mem_descs4 {d : Desc} (hd : d ∈ descs4) : d ∈ descs := by
  rcases List.mem_append.mp hd with h | h
  · exact mem_descs_of_mem_descsP h
  · exact mem_descs_of_mem_descsL h

theorem descs4_nodup : descs4.Nodup := by
  have h := descs_nodup
  rw [descs, ← List.append_assoc] at h
  exact List.Nodup.of_append_left h

/-- **Every closed walk with no backtracking of four steps on the torus of side four is one of
the eight lists of a square or of a line of the family.** -/
theorem mem_orbit_four {x : List (Step M4)} (hlen : x.length = 4) (hnb : ClosedNB x) :
    ∃ d ∈ descs4, x ∈ orbit (walkD d) := by
  have hS : ∀ g ∈ (descs4.map walkD).toFinset,
      g.length = 4 ∧ ClosedNB g ∧ (g.map Prod.fst).Nodup := by
    intro g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    refine ⟨?_, closedNB_walkD (mem_descs_of_mem_descs4 hd),
      nodup_links_walkD (good_of_mem (mem_descs_of_mem_descs4 hd))⟩
    rcases List.mem_append.mp hd with h | h
    · exact length_walkD_of_mem_descsP h
    · exact length_walkD_of_mem_descsL h
  have hd : ∀ g ∈ (descs4.map walkD).toFinset, ∀ g' ∈ (descs4.map walkD).toFinset,
      linkSet g = linkSet g' → g = g' := by
    intro g hg g' hg' h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg')
    exact walkD_eq_of_linkSet_eq (mem_descs_of_mem_descs4 hd) (mem_descs_of_mem_descs4 hd') h
  have hcard : (closedWalks M4 4).card = 2 * 4 * (descs4.map walkD).toFinset.card := by
    rw [card_toFinset_map_walkD (fun d hd ↦ mem_descs_of_mem_descs4 hd) descs4_nodup, descs4,
      List.length_append, length_descsP, length_descsL, card_closedWalks_four_values.2.1]
  obtain ⟨g, hg, hxg⟩ := mem_orbit_of_card_eq _ hS hd hcard hlen hnb
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
  exact ⟨d, hd, hxg⟩

/-- **Every closed walk with no backtracking of six steps on the torus of side four is one of
the twelve lists of a cycle of the family.** -/
theorem mem_orbit_six {x : List (Step M4)} (hlen : x.length = 6) (hnb : ClosedNB x) :
    ∃ d ∈ descsH, x ∈ orbit (walkD d) := by
  have hS : ∀ g ∈ (descsH.map walkD).toFinset,
      g.length = 6 ∧ ClosedNB g ∧ (g.map Prod.fst).Nodup := by
    intro g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    exact ⟨length_walkD_of_mem_descsH hd, closedNB_walkD (mem_descs_of_mem_descsH hd),
      nodup_links_walkD (good_of_mem (mem_descs_of_mem_descsH hd))⟩
  have hd : ∀ g ∈ (descsH.map walkD).toFinset, ∀ g' ∈ (descsH.map walkD).toFinset,
      linkSet g = linkSet g' → g = g' := by
    intro g hg g' hg' h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg')
    exact walkD_eq_of_linkSet_eq (mem_descs_of_mem_descsH hd) (mem_descs_of_mem_descsH hd') h
  have hcard : (closedWalks M4 6).card = 2 * 6 * (descsH.map walkD).toFinset.card := by
    rw [card_toFinset_map_walkD (fun d hd ↦ mem_descs_of_mem_descsH hd) descsH_nodup,
      length_descsH, card_closedWalks_four_values.2.2.1]
  obtain ⟨g, hg, hxg⟩ := mem_orbit_of_card_eq _ hS hd hcard hlen hnb
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
  exact ⟨d, hd, hxg⟩

end SideFour

/-! ## Section 4. The second moment of every closed trail of four steps -/

section Ceiling

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-- **The second moment of a closed trail of four steps on the torus of side four.** For SU(2)
at Wilson's weight with `0.32956 ≤ β ≤ 0.32957`, a walk `g` of four steps from a site to itself
with different links, and a continuous `Ψ ≥ 0` free of the links of `g`: the integral of the
square of the character along `g` times `Ψ` against the weight of the slice is at most `1.0747`
times the integral of `Ψ`. -/
theorem su2_closed_trail_four_sq_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) {g : List (Step M4)} {a : Site3D M4} (hlen : g.length = 4)
    (hch : Chained a g a) (hnd : (g.map Prod.fst).Nodup)
    {Ψ : (Link3D M4 → SU2Group) → ℝ} (hΨc : Continuous Ψ) (hΨ0 : ∀ V, 0 ≤ Ψ V)
    (hΨ : ∀ e ∈ g.map Prod.fst, ∀ (V : Link3D M4 → SU2Group) (x : SU2Group),
      Ψ (Function.update V e x) = Ψ V) :
    ∫ V, χ (walkVal g V) ^ 2 * Ψ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) ≤
      10747 / 10000 *
        ∫ V, Ψ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have hM : ∀ a : Fin 3, 2 ∣ M4 a := fun _ ↦ dvd_mul_right 2 2
  have hM3 : ∀ a : Fin 3, 3 ≤ M4 a := fun _ ↦ by norm_num
  obtain ⟨d, hd, hgd⟩ := mem_orbit_four hlen (closedNB_of_chained hch hnd)
  have hg := good_of_mem (mem_descs_of_mem_descs4 hd)
  have hchar : ∀ V : Link3D M4 → SU2Group, χ (walkVal g V) = χ (walkVal (walkD d) V) :=
    fun V ↦ charPlaq_walkVal_of_mem_orbit su2FundRep hgd V
  have hlinks : ∀ e, e ∈ (walkD d).map Prod.fst → e ∈ g.map Prod.fst := by
    intro e he
    have h1 : e ∈ linkSet (walkD d) := List.mem_toFinset.mpr he
    rw [← linkSet_of_mem_orbit hgd] at h1
    exact List.mem_toFinset.mp h1
  simp only [hchar]
  rcases List.mem_append.mp hd with hP | hL
  · have hmem : ∀ e ∈ sqSet (plaqD d), e ∈ (walkD d).map Prod.fst := by
      intro e he
      obtain ⟨i, rfl⟩ := mem_sqSet.mp he
      rw [links_walkD_of_mem_descsP hP]
      exact plaqLinks3D_mem_sqLinks _ i
    have hsq := su2_square_sq_bound hM hM3 hβ1 hβ2 (plaqD d) Ψ hΨc hΨ0
      (fun e he V x ↦ hΨ e (hlinks e (hmem e he)) V x)
    simp only [walkVal_walkD_of_mem_descsP hP]
    exact hsq
  · have hw := su2_walk_sq_bound hM hβ1 hβ2 (mutuallyFree_freeD hg) (nodup_links_walkD hg)
      (fun e he ↦ freeD_subset he) Ψ hΨc hΨ0
      (fun e he V x ↦ hΨ e (hlinks e (freeD_subset he)) V x)
    have hk : (freeD d).card = 4 := by
      have h := List.all_eq_true.mp descsL_shape d hL
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [card_freeD hg]
      exact h.2
    rw [hk] at hw
    have h0 : 0 ≤ ∫ V, Ψ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
      integral_nonneg fun V ↦ mul_nonneg (hΨ0 V)
        (weight_nonneg SU2Group (fun p x ↦ (wilsonP_pos β p x).le) V)
    refine hw.trans (mul_le_mul_of_nonneg_right ?_ h0)
    norm_num

/-- **The second moment of every list of a member of the family.** For SU(2) at Wilson's weight
with `0.32956 ≤ β ≤ 0.32957`, a member `d` of the family, a list `x` of its walk (a rotation of
the walk or of the walk in the other direction) and a continuous `Ψ ≥ 0` free of the links of
`x`: the integral of the square of the character along `x` times `Ψ` against the weight of the
slice is at most `1 + 3 (0.2035)^k` times the integral of `Ψ`, with `k` the number of the free
links of `d`. -/
theorem su2_orbit_member_sq_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {d : Desc} (hd : d ∈ descs) {x : List (Step M4)} (hx : x ∈ orbit (walkD d))
    {Ψ : (Link3D M4 → SU2Group) → ℝ} (hΨc : Continuous Ψ) (hΨ0 : ∀ V, 0 ≤ Ψ V)
    (hΨ : ∀ e ∈ x.map Prod.fst, ∀ (V : Link3D M4 → SU2Group) (y : SU2Group),
      Ψ (Function.update V e y) = Ψ V) :
    ∫ V, χ (walkVal x V) ^ 2 * Ψ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) ≤
      (1 + 3 * (2035 / 10000) ^ d.fr.length) *
        ∫ V, Ψ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  have hM : ∀ a : Fin 3, 2 ∣ M4 a := fun _ ↦ dvd_mul_right 2 2
  have hg := good_of_mem hd
  have hchar : ∀ V : Link3D M4 → SU2Group, χ (walkVal x V) = χ (walkVal (walkD d) V) :=
    fun V ↦ charPlaq_walkVal_of_mem_orbit su2FundRep hx V
  have hlinks : ∀ e, e ∈ (walkD d).map Prod.fst → e ∈ x.map Prod.fst := by
    intro e he
    have h1 : e ∈ linkSet (walkD d) := List.mem_toFinset.mpr he
    rw [← linkSet_of_mem_orbit hx] at h1
    exact List.mem_toFinset.mp h1
  simp only [hchar]
  have hw := su2_walk_sq_bound hM hβ1 hβ2 (mutuallyFree_freeD hg) (nodup_links_walkD hg)
    (fun e he ↦ freeD_subset he) Ψ hΨc hΨ0
    (fun e he V y ↦ hΨ e (hlinks e (freeD_subset he)) V y)
  rw [card_freeD hg] at hw
  exact hw

/-- The number of the free links of a cycle of the length six of the family is two, three or
four. -/
theorem fr_length_of_mem_descsH {d : Desc} (hd : d ∈ descsH) :
    d.fr.length = 2 ∨ d.fr.length = 3 ∨ d.fr.length = 4 := by
  have h := List.all_eq_true.mp descsH_shape d hd
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact h.2

/-- **The second moment of a closed trail of six steps on the torus of side four.** For SU(2)
at Wilson's weight with `0.32956 ≤ β ≤ 0.32957`, a walk `g` of six steps from a site to itself
with different links, and a continuous `Ψ ≥ 0` free of the links of `g`: the integral of the
square of the character along `g` times `Ψ` against the weight of the slice is at most
`1.12424` times the integral of `Ψ`. -/
theorem su2_closed_trail_six_sq_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) {g : List (Step M4)} {a : Site3D M4} (hlen : g.length = 6)
    (hch : Chained a g a) (hnd : (g.map Prod.fst).Nodup)
    {Ψ : (Link3D M4 → SU2Group) → ℝ} (hΨc : Continuous Ψ) (hΨ0 : ∀ V, 0 ≤ Ψ V)
    (hΨ : ∀ e ∈ g.map Prod.fst, ∀ (V : Link3D M4 → SU2Group) (x : SU2Group),
      Ψ (Function.update V e x) = Ψ V) :
    ∫ V, χ (walkVal g V) ^ 2 * Ψ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) ≤
      112424 / 100000 *
        ∫ V, Ψ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
  obtain ⟨d, hd, hgd⟩ := mem_orbit_six hlen (closedNB_of_chained hch hnd)
  have hw := su2_orbit_member_sq_le hβ1 hβ2 (mem_descs_of_mem_descsH hd) hgd hΨc hΨ0 hΨ
  have h0 : 0 ≤ ∫ V, Ψ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
    integral_nonneg fun V ↦ mul_nonneg (hΨ0 V)
      (weight_nonneg SU2Group (fun p x ↦ (wilsonP_pos β p x).le) V)
  refine hw.trans (mul_le_mul_of_nonneg_right ?_ h0)
  rcases fr_length_of_mem_descsH hd with h | h | h <;> rw [h] <;> norm_num

/-- A sum over a list of a function of a number that is two, three or four at every member is
the sum of the three values with the numbers of the members. -/
theorem sum_map_of_two_three_four {α : Type*} (k : α → ℕ) (F : ℕ → ℝ) :
    ∀ l : List α, (∀ a ∈ l, k a = 2 ∨ k a = 3 ∨ k a = 4) →
      (l.map fun a ↦ F (k a)).sum =
        ((l.filter fun a ↦ k a == 2).length : ℝ) * F 2 +
          ((l.filter fun a ↦ k a == 3).length : ℝ) * F 3 +
          ((l.filter fun a ↦ k a == 4).length : ℝ) * F 4
  | [], _ => by simp
  | a :: l, h => by
      have ih := sum_map_of_two_three_four k F l fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
      rw [List.map_cons, List.sum_cons, ih]
      rcases h a (List.mem_cons.mpr (Or.inl rfl)) with h2 | h3 | h4
      · simp only [List.filter_cons, h2, beq_self_eq_true, ite_true, List.length_cons,
          Nat.cast_add, Nat.cast_one, show ((2 : ℕ) == 3) = false from rfl,
          show ((2 : ℕ) == 4) = false from rfl, Bool.false_eq_true, ite_false]
        ring
      · simp only [List.filter_cons, h3, beq_self_eq_true, ite_true, List.length_cons,
          Nat.cast_add, Nat.cast_one, show ((3 : ℕ) == 2) = false from rfl,
          show ((3 : ℕ) == 4) = false from rfl, Bool.false_eq_true, ite_false]
        ring
      · simp only [List.filter_cons, h4, beq_self_eq_true, ite_true, List.length_cons,
          Nat.cast_add, Nat.cast_one, show ((4 : ℕ) == 2) = false from rfl,
          show ((4 : ℕ) == 3) = false from rfl, Bool.false_eq_true, ite_false]
        ring

/-- **The sum of a function of the number of the free links over the cycles of the length six
of the family**: 1152 have two free links, 256 have three, 1152 have four. -/
theorem sum_descsH_by_free (F : ℕ → ℝ) :
    (descsH.map fun d ↦ F d.fr.length).sum = 1152 * F 2 + 256 * F 3 + 1152 * F 4 := by
  rw [sum_map_of_two_three_four (fun d : Desc ↦ d.fr.length) F descsH
    fun d hd ↦ fr_length_of_mem_descsH hd, count_descsH_two, count_descsH_three,
    count_descsH_four]
  norm_num

end Ceiling

end

end Aperanton.ClosedTrailsOfFourSteps4D
