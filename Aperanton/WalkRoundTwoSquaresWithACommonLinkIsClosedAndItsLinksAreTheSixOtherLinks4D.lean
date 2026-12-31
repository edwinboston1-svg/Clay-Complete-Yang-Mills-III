/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PartOfAClosedWalkIsAtMostALevelPowerTimesTheVarianceOfItsConditionalMean4D
import Aperanton.MeanOverSixLinksOfTheWalkRoundTwoSquaresOfSU2WithFarSidesAtTheSecondWindow4D

/-!
# The walk round two squares with a common link is closed and its links are the six other links

WHAT IT BINDS. `Chained`, `stepSrc`, `stepDst` of root 2027 (walks on the slice); `revWalk` of
root 2034; `sideWalk`, `sixWalk`, `nodup_someLinks`, `su2_six_links_sixWalk_abs_le` of root
2481 (the walk through the three other links of a square, the walk of six links of two squares,
and the ceiling `2888/10000` of the mean of its character over the six links at the window of
the second rung); `someLinks` of root 2011; `FarFromSome` of root 2303; `walkChoice`, `suppOf`
of root 2633; `choicePart`, `choicePart_walkChoice_le` of root 2641.

WHAT IT PROVES.
* `stepSrc_rev`, `stepDst_rev`: a step in the other direction starts where the step ends and
  ends where it starts. `chained_append`: a walk from `a` to `b` followed by a walk from `b` to
  `c` is a walk from `a` to `c`. `chained_revWalk`: the walk in the other direction of a walk
  from `a` to `b` is a walk from `b` to `a`.
* `chained_sideWalk`: on every slice, for every square `p` and every place `i`, the walk through
  the three other links of `p` is a walk from the far end of the link of `p` at the place `i` to
  the site of that link.
* `chained_sixWalk`: for two squares with the same link at the places `i`, `i'`, the walk of six
  links is a closed walk from the far end of that link.
* `sideOrder`, `sideOrder_props`, `length_sideWalk`, `length_sixWalk`, `map_fst_sideWalk`,
  `map_fst_revWalk`, `map_fst_sixWalk`, `mem_map_fst_sixWalk`: the walk has six steps, and its
  links are the links of the first square at the three other places followed by those of the
  second square in the reversed order.
* `nodup_map_fst_sixWalk`: on a slice of even sides, if no link of the second square at a place
  other than `i'` is a link of the first square, the six links are different.
* `choicePart_sixWalk_le`: ON THE SLICE OF SIDE FOUR, for `48890/100000 ≤ β ≤ 48892/100000`,
  every cut `N`, two squares `p`, `p'` with the same link at the places `i`, `i'`, the links of
  `p'` at the other places far from `p` (`FarFromSome`), and the six sites of the walk different:
  `choicePart β N (walkChoice N (sixWalk p i p' i')) ≤ t ^ 6 (2888/10000)² q²`, `t` the level of
  the spin one half and `q` the integral of the weight of the slice.

THE PROOF. The four walks through three sides of a square are read at the four places; the one
equation between sites that is not an identity is that two steps along two directions commute.
The links of the walk are read from the lists. The ceiling is that of root 2481 at the list
`suppOf (walkChoice N g)`, which has no repetition and holds exactly the links of the walk (root
2633); the bound is `choicePart_walkChoice_le` of root 2641 at six steps.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: `t ^ 6 (2888/10000)²`. At `β = 0.48891` the
level is `t = 0.235263`, `t ^ 6 = 1.6956e-4`, and the bound of one walk is `1.414e-5 q²`; the
slice of side four has 384 pairs of squares of one plane with a common link (a count of
`proofplan_1219/ro/hex/shapes8.cjs`, no statement of the library), `0.00543 q²` in all, of the
`0.078 q²` that root 2476 admits for the whole sum.

THE CONTROLS. For `p' = p` and `i' = i` the walk goes round the three links and back: it is
closed (`chained_sixWalk`), its links are not different, and `nodup_map_fst_sixWalk` asks a
hypothesis that fails. At the place `0` the walk `sideWalk p 0` runs along the links at the
places `1`, `2`, `3`, from the far end of the link at `0` to its site.

THE FIELD IT WORKS TOWARDS. The second rung of SU(2) from the start `1/10`
(`su2_second_rung_from_tenth_of_near_and_means`, root 2476): its hypothesis on the sum of the
conditional means, which root 2641 writes as the sum over the choices of spins of their parts;
the parts of the walks round two squares of one plane with a common link are bounded here.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.WalkRoundTwoSquares4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D (Plane4 spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.SomeLinksOfASquare4D (someLinks mem_someLinks)
open Aperanton.SharpCovarianceOfTwoSquares4D (FarFromSome)
open Aperanton.SquareOfTheSlice4D (condList)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc
  stepDst Chained)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal)
open Aperanton.ClosedTrailsOnTheSlice4D (revWalk revWalk_cons length_revWalk)
open Aperanton.ClosedWalksOnTheTorus4D (revStep)
open Aperanton.SixLinksRoundTwoSquares4D (sideWalk sixWalk nodup_someLinks
  su2_six_links_sixWalk_abs_le)
open Aperanton.ChoiceWithASectorOfRankOne4D (suppOf nodup_suppOf walkChoice
  mem_suppOf_walkChoice)
open Aperanton.PartOfAWalkInTheMean4D (choicePart choicePart_walkChoice_le)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. Walks one after the other and walks in the other direction -/

section Walks

variable {M : Fin 3 → ℕ}

/-- A step in the other direction starts where the step ends. -/
theorem stepSrc_rev (e : Link3D M) (b : Bool) :
    stepSrc ((e, !b) : Link3D M × Bool) = stepDst (e, b) := by
  cases b <;> rfl

/-- A step in the other direction ends where the step starts. -/
theorem stepDst_rev (e : Link3D M) (b : Bool) :
    stepDst ((e, !b) : Link3D M × Bool) = stepSrc (e, b) := by
  cases b <;> rfl

/-- A walk from `a` to `b` followed by a walk from `b` to `c` is a walk from `a` to `c`. -/
theorem chained_append {a b c : Site3D M} {g g' : List (Link3D M × Bool)}
    (h : Chained a g b) (h' : Chained b g' c) : Chained a (g ++ g') c := by
  induction g generalizing a with
  | nil =>
    have e : a = b := h
    rw [List.nil_append, e]
    exact h'
  | cons x g ih =>
    have h1 : stepSrc x = a ∧ Chained (stepDst x) g b := h
    change stepSrc x = a ∧ Chained (stepDst x) (g ++ g') c
    exact ⟨h1.1, ih h1.2⟩

/-- The walk in the other direction of a walk from `a` to `b` is a walk from `b` to `a`. -/
theorem chained_revWalk {a b : Site3D M} {g : List (Link3D M × Bool)} (h : Chained a g b) :
    Chained b (revWalk g) a := by
  induction g generalizing a with
  | nil =>
    have e : a = b := h
    rw [e]
    exact rfl
  | cons x g ih =>
    have h1 : stepSrc x = a ∧ Chained (stepDst x) g b := h
    rw [revWalk_cons]
    refine chained_append (ih h1.2) ?_
    change stepSrc (revStep x) = stepDst x ∧ stepDst (revStep x) = a
    exact ⟨stepSrc_rev x.1 x.2, (stepDst_rev x.1 x.2).trans h1.1⟩

/-- The links of the walk in the other direction are the links of the walk in the reversed
order. -/
theorem map_fst_revWalk (g : List (Link3D M × Bool)) :
    (revWalk g).map Prod.fst = (g.map Prod.fst).reverse := by
  have e : ∀ l : List (Link3D M × Bool), (l.map revStep).map Prod.fst = l.map Prod.fst := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => exact congrArg (List.cons x.1) ih
  unfold revWalk
  rw [List.map_reverse, e]

end Walks

/-! ## Section 2. The walk through three sides of a square and the walk of six links -/

section Squares

variable {M : Fin 3 → ℕ}

/-- The places of the three other links of a square in the order of the walk through them. -/
def sideOrder : Fin 4 → List (Fin 4) := ![[1, 2, 3], [2, 3, 0], [1, 0, 3], [2, 1, 0]]

/-- The three places of `sideOrder i` are different, and `i` is none of them. -/
theorem sideOrder_props :
    ∀ i : Fin 4, (sideOrder i).Nodup ∧ (sideOrder i).length = 3 ∧ i ∉ sideOrder i := by
  decide

/-- **The walk through the three other links of a square** runs from the far end of the link at
the place `i` to the site of that link. -/
theorem chained_sideWalk (p : Plaquette3D M) : ∀ i : Fin 4,
    Chained (shiftSite3D (plaqLinks3D p i).1 (plaqLinks3D p i).2) (sideWalk p i)
      (plaqLinks3D p i).1 := by
  have hc : shiftSite3D (shiftSite3D p.1 p.2.1.2) p.2.1.1 =
      shiftSite3D (shiftSite3D p.1 p.2.1.1) p.2.1.2 :=
    shiftSite3D_comm p.1 (ne_of_lt p.2.2).symm
  have h0 : Chained (shiftSite3D (plaqLinks3D p 0).1 (plaqLinks3D p 0).2) (sideWalk p 0)
      (plaqLinks3D p 0).1 := by
    change stepSrc (plaqLinks3D p 1, false) = shiftSite3D p.1 p.2.1.1 ∧
      stepSrc (plaqLinks3D p 2, true) = stepDst (plaqLinks3D p 1, false) ∧
      stepSrc (plaqLinks3D p 3, true) = stepDst (plaqLinks3D p 2, true) ∧
      stepDst (plaqLinks3D p 3, true) = p.1
    exact ⟨rfl, hc, rfl, rfl⟩
  have h1 : Chained (shiftSite3D (plaqLinks3D p 1).1 (plaqLinks3D p 1).2) (sideWalk p 1)
      (plaqLinks3D p 1).1 := by
    change stepSrc (plaqLinks3D p 2, true) = shiftSite3D (shiftSite3D p.1 p.2.1.1) p.2.1.2 ∧
      stepSrc (plaqLinks3D p 3, true) = stepDst (plaqLinks3D p 2, true) ∧
      stepSrc (plaqLinks3D p 0, false) = stepDst (plaqLinks3D p 3, true) ∧
      stepDst (plaqLinks3D p 0, false) = shiftSite3D p.1 p.2.1.1
    exact ⟨hc, rfl, rfl, rfl⟩
  have h2 : Chained (shiftSite3D (plaqLinks3D p 2).1 (plaqLinks3D p 2).2) (sideWalk p 2)
      (plaqLinks3D p 2).1 := by
    change stepSrc (plaqLinks3D p 1, true) = shiftSite3D (shiftSite3D p.1 p.2.1.2) p.2.1.1 ∧
      stepSrc (plaqLinks3D p 0, true) = stepDst (plaqLinks3D p 1, true) ∧
      stepSrc (plaqLinks3D p 3, false) = stepDst (plaqLinks3D p 0, true) ∧
      stepDst (plaqLinks3D p 3, false) = shiftSite3D p.1 p.2.1.2
    exact ⟨hc.symm, rfl, rfl, rfl⟩
  have h3 : Chained (shiftSite3D (plaqLinks3D p 3).1 (plaqLinks3D p 3).2) (sideWalk p 3)
      (plaqLinks3D p 3).1 := by
    change stepSrc (plaqLinks3D p 2, false) = shiftSite3D p.1 p.2.1.2 ∧
      stepSrc (plaqLinks3D p 1, true) = stepDst (plaqLinks3D p 2, false) ∧
      stepSrc (plaqLinks3D p 0, true) = stepDst (plaqLinks3D p 1, true) ∧
      stepDst (plaqLinks3D p 0, true) = p.1
    exact ⟨rfl, hc.symm, rfl, rfl⟩
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- **The walk of six links of two squares with a common link is closed.** -/
theorem chained_sixWalk {p p' : Plaquette3D M} {i i' : Fin 4}
    (h : plaqLinks3D p i = plaqLinks3D p' i') :
    Chained (shiftSite3D (plaqLinks3D p i).1 (plaqLinks3D p i).2) (sixWalk p i p' i')
      (shiftSite3D (plaqLinks3D p i).1 (plaqLinks3D p i).2) := by
  have h' := chained_revWalk (chained_sideWalk p' i')
  rw [← h] at h'
  unfold sixWalk
  exact chained_append (chained_sideWalk p i) h'

/-- The walk through the three other links of a square has three steps. -/
theorem length_sideWalk (p : Plaquette3D M) : ∀ i : Fin 4, (sideWalk p i).length = 3 := by
  intro i
  fin_cases i <;> rfl

/-- The walk of six links has six steps. -/
theorem length_sixWalk (p p' : Plaquette3D M) (i i' : Fin 4) :
    (sixWalk p i p' i').length = 6 := by
  unfold sixWalk
  rw [List.length_append, length_revWalk, length_sideWalk, length_sideWalk]

/-- The links of the walk through the three other links of a square. -/
theorem map_fst_sideWalk (p : Plaquette3D M) : ∀ i : Fin 4,
    (sideWalk p i).map Prod.fst = someLinks p (sideOrder i) := by
  intro i
  fin_cases i <;> rfl

/-- The links of the walk of six links. -/
theorem map_fst_sixWalk (p p' : Plaquette3D M) (i i' : Fin 4) :
    (sixWalk p i p' i').map Prod.fst =
      someLinks p (sideOrder i) ++ (someLinks p' (sideOrder i')).reverse := by
  unfold sixWalk
  rw [List.map_append, map_fst_revWalk, map_fst_sideWalk, map_fst_sideWalk]

/-- A link is a link of the walk of six links exactly when it is a link of one of the two
squares at one of its three other places. -/
theorem mem_map_fst_sixWalk (p p' : Plaquette3D M) (i i' : Fin 4) (e : Link3D M) :
    e ∈ (sixWalk p i p' i').map Prod.fst ↔
      e ∈ someLinks p (sideOrder i) ∨ e ∈ someLinks p' (sideOrder i') := by
  rw [map_fst_sixWalk, List.mem_append, List.mem_reverse]

/-- **The six links of the walk are different** where no link of the second square at a place
other than `i'` is a link of the first square. -/
theorem nodup_map_fst_sixWalk [∀ a, NeZero (M a)] (hM : ∀ a, 2 ∣ M a) {p p' : Plaquette3D M}
    {i i' : Fin 4}
    (hdis : ∀ j : Fin 4, j ≠ i' → ∀ k : Fin 4, plaqLinks3D p k ≠ plaqLinks3D p' j) :
    ((sixWalk p i p' i').map Prod.fst).Nodup := by
  rw [map_fst_sixWalk]
  refine List.Nodup.append (nodup_someLinks hM p (sideOrder_props i).1)
    (List.nodup_reverse.mpr (nodup_someLinks hM p' (sideOrder_props i').1)) ?_
  refine List.disjoint_left.mpr fun a ha ha' ↦ ?_
  obtain ⟨k, _, hk⟩ := mem_someLinks.mp ha
  obtain ⟨j, hj, hja⟩ := mem_someLinks.mp (List.mem_reverse.mp ha')
  exact hdis j (fun h ↦ (sideOrder_props i').2.2 (h ▸ hj)) k (hk.trans hja.symm)

end Squares

/-! ## Section 3. The slice of side four: the part of the walk round two squares -/

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-- **The part of the walk round two squares with a common link and far sides, at the window of
the second rung.** -/
theorem choicePart_sixWalk_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000)
    (N : ℕ) {p p' : Plaquette3D M4} {i i' : Fin 4}
    (hcommon : plaqLinks3D p i = plaqLinks3D p' i')
    (hfar : ∀ j : Fin 4, j ≠ i' → FarFromSome p (sideOrder i) (plaqLinks3D p' j))
    (hsites : ((sixWalk p i p' i').map stepSrc).Nodup) :
    choicePart β N (walkChoice N (sixWalk p i p' i')) ≤
      spinLevel 1 β ^ 6 * (2888 / 10000) ^ 2 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 := by
  have hβ : 0 ≤ β := le_trans (by norm_num) hβ1
  have hM : ∀ _a : Fin 3, 2 ∣ (2 * 2 : ℕ) := fun _ ↦ ⟨2, rfl⟩
  have hM3 : ∀ _a : Fin 3, 3 ≤ (2 * 2 : ℕ) := fun _ ↦ by norm_num
  have hlen := length_sixWalk p p' i i'
  have hne : sixWalk p i p' i' ≠ [] := fun h0 ↦ by
    rw [h0] at hlen
    exact absurd hlen (by decide)
  have hl : ((sixWalk p i p' i').map Prod.fst).Nodup :=
    nodup_map_fst_sixWalk hM fun j hj ↦ (hfar j hj).1
  have hc : ∀ V, |condList SU2Group (wilsonP χ β) (suppOf (walkChoice N (sixWalk p i p' i')))
      (fun U ↦ χ (walkVal (sixWalk p i p' i') U)) V| ≤ 2888 / 10000 := fun V ↦
    su2_six_links_sixWalk_abs_le hM hM3 hβ1 hβ2 p p' V (sideOrder_props i).1
      (sideOrder_props i).2.1 (sideOrder_props i).2.2 (sideOrder_props i').1
      (sideOrder_props i').2.1 (sideOrder_props i').2.2 hfar (nodup_suppOf _)
      fun a ↦ mem_suppOf_walkChoice.trans (mem_map_fst_sixWalk p p' i i' a)
  have h := choicePart_walkChoice_le hβ N hne (chained_sixWalk hcommon) hsites hl hc
  rw [hlen] at h
  exact h

end

end Aperanton.WalkRoundTwoSquares4D
