/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WalkRoundTwoSquaresWithACommonLinkIsClosedAndItsLinksAreTheSixOtherLinks4D
import Aperanton.ClassesOfThePairsOfSquaresOfTheSliceOfSideFourAndTheSharperSumOverThePairs4D

/-!
# The pairs of squares of one plane with a common link on the slice of side four, and their
# part of the sum of the conditional means

WHAT IT BINDS. `trP`, `trL`, a square and a link moved by a site (root 2361); `farSomeC`, the
decidable form of the far sides, with `farFromSome_of_farSomeC` (root 2405); `sideWalk`,
`sixWalk` (root 2481); `walkChoice` (root 2633); `choicePart`, the part of a choice of spins in
the sum of the conditional means of the second rung (root 2641); `choicePart_sixWalk_le`, the
bound of the part of the walk round two squares from the far sides and six different sites
(root 2648).

WHAT IT PROVES.
* `trStep`, `stepSrc_trStep`, `revWalk_map_trStep`, `sideWalk_trP`, `sixWalk_trP`,
  `map_stepSrc_sixWalk_trP`: on every slice, the walk round two moved squares is the moved walk,
  and the starts of its steps are the moved starts.
* `fwd p s`: the square of the plane of `p` one step forward along the first direction of the
  plane (`s = false`) or the second (`s = true`); `plc s`, `plc' s`: the places of the common
  link in `p` and in `fwd p s`; `common_link`; `fwd_trP`.
* `far_sides_base`, `nodup_sites_base`: on the slice of side four, at the origin, in each of the
  three planes and for both directions: every link of `fwd p s` other than the common one is
  far from the three other links of `p` (`farSomeC`), and the starts of the six steps of the
  walk round the two squares are different sites. Both by the kernel.
* `far_sides`, `nodup_sites`: the same at every square of the slice of side four.
* `rectChoice N x`: the choice of spins of the walk round the pair `x = (p, s)`;
  `choicePart_rect_le`: FOR `48890/100000 ≤ β ≤ 48892/100000`, EVERY CUT AND EVERY PAIR, WITH
  NO HYPOTHESIS ON THE PAIR, the part of that choice is at most `t ^ 6 (2888/10000)² q²`.
* `card_pairs`: the pairs number `384`.
* `sum_choicePart_rect_le`: the sum of the parts over the choices of the pairs is at most
  `384 t ^ 6 (2888/10000)² q²`.
* `sum_means_le_rect_add_rest`: the sum of the conditional means of root 2476 is at most that
  number plus the sum of the parts of the choices that are not of a pair.

THE PROOF. The two facts at the origin are decided by the kernel on the slice of side four. A
move of both squares by a site moves every link of the walk and every start of a step, so the
facts hold at every square. The bound is `choicePart_sixWalk_le` of root 2648; the sum is over
the image of the pairs, and the parts are not negative (root 2641).

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: `384 t ^ 6 (2888/10000)²`. At `β = 0.48891` the
level is `t = 0.235263`, `t ^ 6 = 1.6956e-4`, and the number is `0.00543`, of the `0.078` that
root 2476 admits for the whole sum.

THE CONTROLS. `fwd p s` is not `p` (its site is one step away), and the two places of the common
link are different (`1` and `3`; `2` and `0`); a pair and the same pair read from its second
square give the same six links, and each pair is counted once: the second square is always the
one a step FORWARD.

THE FIELD IT WORKS TOWARDS. The second rung of SU(2) from the start `1/10`
(`su2_second_rung_from_tenth_of_near_and_means`, root 2476): its hypothesis on the sum of the
conditional means; the pairs of squares of one plane with a common link are paid here with no
hypothesis.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.PairsOfOnePlane4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D (Plane3 Plane4 spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (plaqLinks3D)
open Aperanton.SharpCovarianceOfTwoSquares4D (FarFromSome)
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf mem_othersOf)
open Aperanton.SquareOfTheSlice4D (condList)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc)
open Aperanton.ClosedTrailsOnTheSlice4D (revWalk)
open Aperanton.ClosedWalksOnTheTorus4D (revStep card_site_four)
open Aperanton.SixLinksRoundTwoSquares4D (sideWalk sixWalk)
open Aperanton.SixtyOneSquaresNotFar4D (trP trL plaqLinks3D_trP shiftSite3D_add)
open Aperanton.ClassesOfPairsOfSquares4D (farSomeC farSomeC_trP farFromSome_of_farSomeC)
open Aperanton.CentredFormFromNearPairsAndConditionalMeans4D (wcov)
open Aperanton.SpinExpansionOfTheCutLayerOfSU2 (Idx ft)
open Aperanton.CutLayerLessTheFourLinkWalks4D (restCoef)
open Aperanton.SecondRungFromNearPairsAndMeans4D (suppList)
open Aperanton.ChoiceWithASectorOfRankOne4D (walkChoice)
open Aperanton.PartOfAWalkInTheMean4D (choicePart choicePart_nonneg
  sum_restCoef_wcov_eq_sum_choicePart)
open Aperanton.WalkRoundTwoSquares4D (sideOrder sideOrder_props choicePart_sixWalk_le)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. The walk round two moved squares -/

section Moved

variable {M : Fin 3 → ℕ}

/-- A step moved by a site. -/
def trStep (v : Site3D M) (s : Link3D M × Bool) : Link3D M × Bool := (trL v s.1, s.2)

/-- The start of a moved step is the moved start of the step. -/
theorem stepSrc_trStep (v : Site3D M) (s : Link3D M × Bool) :
    stepSrc (trStep v s) = stepSrc s + v := by
  obtain ⟨⟨x, a⟩, b⟩ := s
  cases b
  · rfl
  · exact shiftSite3D_add x v a

/-- The walk in the other direction of a moved walk is the moved walk in the other
direction. -/
theorem revWalk_map_trStep (v : Site3D M) (g : List (Link3D M × Bool)) :
    revWalk (g.map (trStep v)) = (revWalk g).map (trStep v) := by
  have e : ∀ l : List (Link3D M × Bool),
      (l.map (trStep v)).map revStep = (l.map revStep).map (trStep v) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => exact congrArg (List.cons (trStep v (revStep x))) ih
  unfold revWalk
  rw [e, List.map_reverse]

/-- The walk through the three other links of a moved square is the moved walk. -/
theorem sideWalk_trP (v : Site3D M) (p : Plaquette3D M) :
    ∀ i : Fin 4, sideWalk (trP v p) i = (sideWalk p i).map (trStep v) := by
  have h : ∀ k : Fin 4, plaqLinks3D (trP v p) k = trL v (plaqLinks3D p k) :=
    plaqLinks3D_trP v p
  have h0 : sideWalk (trP v p) 0 = (sideWalk p 0).map (trStep v) := by
    change [(plaqLinks3D (trP v p) 1, false), (plaqLinks3D (trP v p) 2, true),
        (plaqLinks3D (trP v p) 3, true)] =
      [(trL v (plaqLinks3D p 1), false), (trL v (plaqLinks3D p 2), true),
        (trL v (plaqLinks3D p 3), true)]
    rw [h 1, h 2, h 3]
  have h1 : sideWalk (trP v p) 1 = (sideWalk p 1).map (trStep v) := by
    change [(plaqLinks3D (trP v p) 2, true), (plaqLinks3D (trP v p) 3, true),
        (plaqLinks3D (trP v p) 0, false)] =
      [(trL v (plaqLinks3D p 2), true), (trL v (plaqLinks3D p 3), true),
        (trL v (plaqLinks3D p 0), false)]
    rw [h 2, h 3, h 0]
  have h2 : sideWalk (trP v p) 2 = (sideWalk p 2).map (trStep v) := by
    change [(plaqLinks3D (trP v p) 1, true), (plaqLinks3D (trP v p) 0, true),
        (plaqLinks3D (trP v p) 3, false)] =
      [(trL v (plaqLinks3D p 1), true), (trL v (plaqLinks3D p 0), true),
        (trL v (plaqLinks3D p 3), false)]
    rw [h 1, h 0, h 3]
  have h3 : sideWalk (trP v p) 3 = (sideWalk p 3).map (trStep v) := by
    change [(plaqLinks3D (trP v p) 2, false), (plaqLinks3D (trP v p) 1, true),
        (plaqLinks3D (trP v p) 0, true)] =
      [(trL v (plaqLinks3D p 2), false), (trL v (plaqLinks3D p 1), true),
        (trL v (plaqLinks3D p 0), true)]
    rw [h 2, h 1, h 0]
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- **The walk round two moved squares is the moved walk.** -/
theorem sixWalk_trP (v : Site3D M) (p p' : Plaquette3D M) (i i' : Fin 4) :
    sixWalk (trP v p) i (trP v p') i' = (sixWalk p i p' i').map (trStep v) := by
  unfold sixWalk
  rw [sideWalk_trP, sideWalk_trP, revWalk_map_trStep, List.map_append]

/-- The starts of the steps of the walk round two moved squares are the moved starts. -/
theorem map_stepSrc_sixWalk_trP (v : Site3D M) (p p' : Plaquette3D M) (i i' : Fin 4) :
    (sixWalk (trP v p) i (trP v p') i').map stepSrc =
      ((sixWalk p i p' i').map stepSrc).map (· + v) := by
  rw [sixWalk_trP, List.map_map, List.map_map]
  exact List.map_congr_left fun s _ ↦ stepSrc_trStep v s

/-- The square of the plane of `p` one step forward: along the first direction of the plane
for `s = false`, along the second for `s = true`. -/
def fwd (p : Plaquette3D M) (s : Bool) : Plaquette3D M :=
  (shiftSite3D p.1 (if s then p.2.1.2 else p.2.1.1), p.2)

/-- The place in `p` of the link that `p` and `fwd p s` have in common. -/
def plc (s : Bool) : Fin 4 := if s then 2 else 1

/-- The place in `fwd p s` of the link that `p` and `fwd p s` have in common. -/
def plc' (s : Bool) : Fin 4 := if s then 0 else 3

/-- **A square and the square one step forward in its plane have a common link.** -/
theorem common_link (p : Plaquette3D M) (s : Bool) :
    plaqLinks3D p (plc s) = plaqLinks3D (fwd p s) (plc' s) := by
  cases s <;> rfl

/-- The square one step forward of a moved square is the moved square one step forward. -/
theorem fwd_trP (v : Site3D M) (p : Plaquette3D M) (s : Bool) :
    fwd (trP v p) s = trP v (fwd p s) :=
  Prod.ext (shiftSite3D_add p.1 v (if s then p.2.1.2 else p.2.1.1)) rfl

end Moved

/-! ## Section 2. The slice of side four: the far sides and the six sites -/

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

set_option maxRecDepth 1000000 in
/-- On the slice of side four, at the origin: every link of the square one step forward other
than the common link is far from the three other links of the square. -/
theorem far_sides_base : ∀ (pl : Plane3) (s : Bool) (j : Fin 4), j ≠ plc' s →
    farSomeC ((0 : Site3D M4), pl) (plc s)
      (plaqLinks3D (fwd ((0 : Site3D M4), pl) s) j) := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- On the slice of side four, at the origin: the starts of the six steps of the walk round a
square and the square one step forward are different sites. -/
theorem nodup_sites_base : ∀ (pl : Plane3) (s : Bool),
    ((sixWalk ((0 : Site3D M4), pl) (plc s) (fwd ((0 : Site3D M4), pl) s) (plc' s)).map
      stepSrc).Nodup := by
  decide +kernel

/-- **On the slice of side four every link of the square one step forward other than the
common link is far from the three other links of the square.** -/
theorem far_sides (p : Plaquette3D M4) (s : Bool) (j : Fin 4) (hj : j ≠ plc' s) :
    FarFromSome p (sideOrder (plc s)) (plaqLinks3D (fwd p s) j) := by
  have hp : trP p.1 ((0 : Site3D M4), p.2) = p := by
    simp [trP]
  have h0 := far_sides_base p.2 s j hj
  have h1 : farSomeC p (plc s) (plaqLinks3D (fwd p s) j) := by
    have h2 := (farSomeC_trP p.1 ((0 : Site3D M4), p.2) (plc s)
      (plaqLinks3D (fwd ((0 : Site3D M4), p.2) s) j)).mpr h0
    rw [← plaqLinks3D_trP, ← fwd_trP, hp] at h2
    exact h2
  have h3 := farFromSome_of_farSomeC h1
  exact ⟨h3.1, fun i hi ↦ h3.2 i ((mem_othersOf i (plc s)).mpr
    fun h ↦ (sideOrder_props (plc s)).2.2 (h ▸ hi))⟩

/-- **On the slice of side four the starts of the six steps of the walk round a square and the
square one step forward are different sites.** -/
theorem nodup_sites (p : Plaquette3D M4) (s : Bool) :
    ((sixWalk p (plc s) (fwd p s) (plc' s)).map stepSrc).Nodup := by
  have hp : trP p.1 ((0 : Site3D M4), p.2) = p := by
    simp [trP]
  have h0 := nodup_sites_base p.2 s
  have h1 := map_stepSrc_sixWalk_trP p.1 ((0 : Site3D M4), p.2)
    (fwd ((0 : Site3D M4), p.2) s) (plc s) (plc' s)
  rw [← fwd_trP, hp] at h1
  rw [h1]
  exact h0.map (add_left_injective p.1)

/-! ## Section 3. The parts of the pairs -/

/-- The choice of spins of the walk round a square and the square one step forward. -/
def rectChoice (N : ℕ) (x : Plaquette3D M4 × Bool) : Link3D M4 → Fin (N + 1 + 1) :=
  walkChoice N (sixWalk x.1 (plc x.2) (fwd x.1 x.2) (plc' x.2))

/-- **The part of the walk round a square and the square one step forward, at the window of
the second rung, with no hypothesis on the pair.** -/
theorem choicePart_rect_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000)
    (N : ℕ) (x : Plaquette3D M4 × Bool) :
    choicePart β N (rectChoice N x) ≤
      spinLevel 1 β ^ 6 * (2888 / 10000) ^ 2 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 :=
  choicePart_sixWalk_le hβ1 hβ2 N (common_link x.1 x.2) (far_sides x.1 x.2)
    (nodup_sites x.1 x.2)

/-- The pairs of a square of the slice of side four and a direction of its plane number
`384`. -/
theorem card_pairs : Fintype.card (Plaquette3D M4 × Bool) = 384 := by
  have h : Fintype.card Plane3 = 3 := by
    decide
  have e : Fintype.card (Plaquette3D M4 × Bool) = 64 * 3 * 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, card_site_four, Fintype.card_bool, h]
  exact e.trans (by norm_num)

/-- **The sum of the parts over the choices of the pairs of squares of one plane with a common
link.** -/
theorem sum_choicePart_rect_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (N : ℕ) :
    ∑ J ∈ (Finset.univ : Finset (Plaquette3D M4 × Bool)).image (rectChoice N),
        choicePart β N J ≤
      384 * (spinLevel 1 β ^ 6 * (2888 / 10000) ^ 2 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) := by
  have hβ : 0 ≤ β := le_trans (by norm_num) hβ1
  have h1 : ∑ J ∈ (Finset.univ : Finset (Plaquette3D M4 × Bool)).image (rectChoice N),
      choicePart β N J ≤ ∑ x : Plaquette3D M4 × Bool, choicePart β N (rectChoice N x) :=
    Finset.sum_image_le_of_nonneg fun J _ ↦ choicePart_nonneg hβ N J
  have h2 : ∑ x : Plaquette3D M4 × Bool, choicePart β N (rectChoice N x) ≤
      ∑ _x : Plaquette3D M4 × Bool, spinLevel 1 β ^ 6 * (2888 / 10000) ^ 2 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 :=
    Finset.sum_le_sum fun x _ ↦ choicePart_rect_le hβ1 hβ2 N x
  have h3 : ∑ _x : Plaquette3D M4 × Bool, spinLevel 1 β ^ 6 * (2888 / 10000) ^ 2 *
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 =
      384 * (spinLevel 1 β ^ 6 * (2888 / 10000) ^ 2 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, card_pairs, nsmul_eq_mul]
    norm_num
  exact (h1.trans h2).trans (le_of_eq h3)

/-- **The sum of the conditional means of the second rung is at most the part of the pairs of
one plane plus the sum of the parts of the other choices.** -/
theorem sum_means_le_rect_add_rest {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (N : ℕ) :
    ∑ i : Idx M4 (N + 1), restCoef β N i *
        wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
          (condList SU2Group (wilsonP χ β) (suppList i) (ft i))
          (condList SU2Group (wilsonP χ β) (suppList i) (ft i)) ≤
      384 * (spinLevel 1 β ^ 6 * (2888 / 10000) ^ 2 *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) +
      ∑ J ∈ ((Finset.univ : Finset (Plaquette3D M4 × Bool)).image (rectChoice N))ᶜ,
        choicePart β N J := by
  rw [sum_restCoef_wcov_eq_sum_choicePart,
    ← Finset.sum_add_sum_compl ((Finset.univ : Finset (Plaquette3D M4 × Bool)).image
      (rectChoice N))]
  exact add_le_add (sum_choicePart_rect_le hβ1 hβ2 N) le_rfl

end

end Aperanton.PairsOfOnePlane4D
