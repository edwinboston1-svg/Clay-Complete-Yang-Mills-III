/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CyclesOfTheLengthEightOnTheTorusOfSideFourAsWalksWithTheirFreeLinks4D
import Aperanton.SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D

/-!
# The second rung of SU(2) with the cycles of the lengths six and eight paid

WHAT IT BINDS. `descsO`, the `39360` cycles of the length eight on the torus of side four that no
translation keeps, as walks by moves with a set of links of which no square holds two (the module on
the cycles of the length eight); `scode`, `startsD`, `nodup_sites_walkD`, `descChoice`, `sixFam`,
`sum_means_le_six_link_walks_add_rest` (root 2849); `choicePart_walkChoice_le_of_free`, the part of
a closed walk through different sites with a set of free links (root 2659);
`su2_second_rung_with_the_six_link_walks_paid`, the second rung from the pairs that are not far and
the choices of no cycle of the length six (root 2851).

WHAT IT PROVES.
* `map_stepSrc_walkOf_add`, `nodup_sites_walkOf`: the sites of a walk by moves from a moved first
  site are the moved sites, so they are different from every first site when they are from one.
* `descsO_sites`: the eight sites of every member of `descsO` are different.
* `descsK`: THE `480` CYCLES OF THE LENGTH EIGHT THAT A TRANSLATION KEEPS, 18 shapes, each at 32 or
  at 16 first sites, with four free links; `descsK_good`, `descsK_sites`, `descsK_masks_nodup`:
  they are closed walks with different links, different sites and different sets of links.
* `descChoice_le_of_good`: the part of the closed walk of a descriptor with `n` steps and `f` free
  links, at the window of the second rung, is at most
  `t ^ n · 4 · 0.654 ^ (2 f - 2) · β · 0.6353 · q²`, for every `n` and every `f ≥ 1`.
* `sum_octThree_le`, `sum_octFour_le`, `sum_octFive_le`: the sums of the parts of the `8448`,
  `23712` and `7680` cycles with three, four and five free links.
* `parts_of_eight_link_walks_le`: the three numbers together are at most `427/10000 q²`.
* `sum_compl_six_le`: THE SUM OVER THE CHOICES OF NO CYCLE OF THE LENGTH SIX is at most
  `427/10000 q²` plus the sum over the choices that are of no cycle of the lengths six and eight of
  the lists.
* `su2_second_rung_with_the_lengths_six_and_eight_paid`: THE SECOND RUNG OF SU(2) FROM THE START
  `1/10` with the ceiling `s q²` asked of the choices of no cycle of the lists of the lengths six
  and eight, `s ≤ 1046/10000`, and `m q⁴` of the pairs that are not far, where
  `m + 205/1000 (s + 1004/10000) ≤ (205/1000)²`.

THE PROOF. A walk by moves from `x + y` is the walk from `x` moved by `y`; the kernel reads the
codes of the sites at the 615 representatives of `descsO` and at the 480 members of `descsK`. The
mean over the free links, the others given, is a product of the levels of the links at the field,
and each factor but one brings `0.654²` for the square; the one that is left brings the mean of a
square of the slice, at most `0.6353`. The last statement is root 2851 at `s + 427/10000`.

THE CONSTANTS AT THE VALUES THEIR HYPOTHESES FORCE. With `t ≤ 0.23527`, `β ≤ 0.48892`:
`t ^ 8 = 9.387e-6`; three, four and five free links bring the factors `0.2273`, `0.0972`, `0.0416`;
so `8448 · 0.2273 + 23712 · 0.0972 + 7680 · 0.0416 = 4544.7` and the three numbers are
`0.0180 + 0.0216 + 0.0030 = 0.0427`. What the choices of no cycle of the two lengths may take falls
from `0.1473` to `0.1046`; with `s = 0` the pairs that are not far may take
`0.042025 - 0.205 · 0.1004 = 0.021443`.

THE CONTROLS. The numbers of the cycles are met by a count outside the kernel that does not read the
lists (`oct_1226/count8.cjs`): `39840 = 39360 + 480` closed walks through eight different sites, up
to the first site and the sense, `8448`, `23712`, `7680` of them with a largest free set of three,
four, five links; the same count gives `240` and `2560` at the lengths four and six. At `β = 0`
every part is zero and the bounds read `0 ≤ 0`. A larger list of paid choices only lowers the sum
that is asked: with the list of the length eight empty the last statement is root 2851.

THE FIELD IT WORKS TOWARDS. The second rung of SU(2) from the start `1/10`, for the cold schedule,
the first premise of the end theorem of SU(2): the sum over the choices of spins, with the cycles of
the lengths six and eight taken out.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.LengthsSixAndEightPaid4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.BondMoveDecimation4D (Plane4 spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.ClosedWalksOnTheTorus4D (Step Move disp stepAt)
open Aperanton.WalksByMovesOnTheTorus4D (walkOf walkOf_cons siteOf moveOfCode)
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.PairSumFourSix4D (shiftD rep)
open Aperanton.CyclesEightOnTheTorus4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.TelescopedSplitOfTheCutLayer4D (spinLevel_nonneg)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (level_one_le_window)
open Aperanton.LevelAtMostHalfTheTilt4D (choicePart_walkChoice_le_of_free)
open Aperanton.CentredFormFromNearPairsAndConditionalMeans4D (wcov)
open Aperanton.SpinExpansionOfTheCutLayerOfSU2 (Idx ft)
open Aperanton.CutLayerLessTheFourLinkWalks4D (restCoef)
open Aperanton.SecondRungFromNearPairsAndMeans4D (farIdx)
open Aperanton.PartOfAWalkInTheMean4D (choicePart choicePart_nonneg)
open Aperanton.HexagonsAndSteps4D (start_of_stepAt startsD nodup_sites_walkD descChoice
  sum_toFinset_le_length_mul sixFam sum_compl_le_add)
open Aperanton.SecondRungAtTheMirrorBar4D (su2_second_rung_with_the_six_link_walks_paid)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

local notation "su2Car" =>
  (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful)

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The sites of a walk by moves from a moved first site -/

/-- **The sites of a walk by moves from a moved first site are the moved sites.** -/
theorem map_stepSrc_walkOf_add : ∀ (ms : List Move) (x y : Site3D M4),
    (walkOf (x + y) ms).map stepSrc = ((walkOf x ms).map stepSrc).map (· + y)
  | [], _, _ => rfl
  | m :: ms, x, y => by
      have ih := map_stepSrc_walkOf_add ms (x + disp m) y
      have e : x + y + disp m = x + disp m + y := add_right_comm x y (disp m)
      rw [walkOf_cons, walkOf_cons, List.map_cons, List.map_cons, List.map_cons,
        start_of_stepAt, start_of_stepAt, e, ih]

/-- The sites of a walk by moves are different from every first site when they are from one. -/
theorem nodup_sites_walkOf (ms : List Move) {x : Site3D M4} (y : Site3D M4)
    (h : ((walkOf x ms).map stepSrc).Nodup) : ((walkOf y ms).map stepSrc).Nodup := by
  have e : y = x + (y - x) := (add_sub_cancel x y).symm
  rw [e, map_stepSrc_walkOf_add]
  exact h.map (add_left_injective (y - x))

/-! ## Section 2. The cycles of the length eight that no translation keeps -/

/-- The walks of the 615 shapes from the site zero run through eight different sites each. -/
theorem repsO_sites : (shapesO.map rep).all (fun d ↦ nodupB (startsD d)) = true := by
  decide +kernel

/-- **The eight sites of every cycle of the length eight of the list are different.** -/
theorem descsO_sites {d : Desc} (hd : d ∈ descsO) : ((walkD d).map stepSrc).Nodup := by
  obtain ⟨s, hs, c, -, rfl⟩ := mem_ofShapes hd
  have h0 : ((walkD (rep s)).map stepSrc).Nodup :=
    nodup_sites_walkD (rep_good hs)
      (List.all_eq_true.mp repsO_sites (rep s) (List.mem_map.mpr ⟨s, hs, rfl⟩))
  exact nodup_sites_walkOf (s.1.map moveOfCode) _ h0

/-! ## Section 3. The cycles of the length eight that a translation keeps -/

/-- The coordinate of a site along the axis of the move of the code `j`. -/
def alongN (j : ℕ) (c : ℕ × ℕ × ℕ) : ℕ := if j < 2 then c.1 else if j < 4 then c.2.1 else c.2.2

/-- The 18 shapes of the cycles of the length eight that a translation keeps: the codes of the
moves, the positions of four free links, and the bound of the coordinate of the first site along the
axis of the first move (two for the six zigzags and the six walks by double steps, which a
translation of order two keeps, one for the six stairs, which a translation of order four keeps). -/
def shapesK : List (List ℕ × List ℕ × ℕ) :=
  [([0, 2, 0, 3, 0, 2, 0, 3], [0, 2, 4, 6], 2), ([2, 0, 2, 1, 2, 0, 2, 1], [0, 2, 4, 6], 2),
    ([0, 4, 0, 5, 0, 4, 0, 5], [0, 2, 4, 6], 2), ([4, 0, 4, 1, 4, 0, 4, 1], [0, 2, 4, 6], 2),
    ([2, 4, 2, 5, 2, 4, 2, 5], [0, 2, 4, 6], 2), ([4, 2, 4, 3, 4, 2, 4, 3], [0, 2, 4, 6], 2),
    ([0, 0, 2, 2, 0, 0, 2, 2], [0, 1, 3, 5], 2), ([0, 0, 3, 3, 0, 0, 3, 3], [0, 1, 3, 5], 2),
    ([0, 0, 4, 4, 0, 0, 4, 4], [0, 1, 3, 5], 2), ([0, 0, 5, 5, 0, 0, 5, 5], [0, 1, 3, 5], 2),
    ([2, 2, 4, 4, 2, 2, 4, 4], [0, 1, 3, 5], 2), ([2, 2, 5, 5, 2, 2, 5, 5], [0, 1, 3, 5], 2),
    ([0, 2, 0, 2, 0, 2, 0, 2], [0, 2, 4, 6], 1), ([0, 3, 0, 3, 0, 3, 0, 3], [0, 2, 4, 6], 1),
    ([0, 4, 0, 4, 0, 4, 0, 4], [0, 2, 4, 6], 1), ([0, 5, 0, 5, 0, 5, 0, 5], [0, 2, 4, 6], 1),
    ([2, 4, 2, 4, 2, 4, 2, 4], [0, 2, 4, 6], 1), ([2, 5, 2, 5, 2, 5, 2, 5], [0, 2, 4, 6], 1)]

/-- The descriptors of the `480` cycles of the length eight that a translation keeps. -/
def descsK : List Desc :=
  shapesK.flatMap fun s ↦
    (sites64.filter fun c ↦ decide (alongN (s.1.headD 0) c < s.2.2)).map fun c ↦
      ⟨c.1, c.2.1, c.2.2, s.1, s.2.1⟩

theorem length_descsK : descsK.length = 480 := by decide +kernel

/-- Every member is admitted. -/
theorem descsK_good : descsK.all goodD = true := by decide +kernel

/-- Every member has eight moves and four free links. -/
theorem descsK_shape : descsK.all (fun d ↦ d.mvs.length == 8 && d.fr.length == 4) = true := by
  decide +kernel

/-- The eight sites of every member are different. -/
theorem descsK_sites : descsK.all (fun d ↦ nodupB (startsD d)) = true := by decide +kernel

/-- No two members have one set of links. -/
theorem descsK_masks_nodup : (descsK.map maskD).Nodup :=
  nodup_of_incB_msortF (f := 10) (by decide +kernel)

/-! ## Section 4. The part of a closed walk with its free links -/

/-- **The part of the closed walk of a descriptor with `n` steps and `f` free links, at the window
of the second rung.** -/
theorem descChoice_le_of_good {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000)
    (N : ℕ) {d : Desc} (hg : goodD d = true) (hs : ((walkD d).map stepSrc).Nodup) {n f : ℕ}
    (hn : d.mvs.length = n) (hf : d.fr.length = f) (hf0 : 0 < f) :
    choicePart β N (descChoice N d) ≤
      spinLevel 1 β ^ n *
          (4 * (2 * ((654 / 1000) ^ (2 * f - 2) / 2) * β * (6353 / 10000))) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 := by
  have hc : (freeD d).card = f := (card_freeD hg).trans hf
  have h := choicePart_walkChoice_le_of_free hβ1 hβ2 N (walkD_ne_nil hg) (chained_walkD hg) hs
    (nodup_links_walkD hg) (mutuallyFree_freeD hg)
    (Finset.card_pos.mp (by rw [hc]; exact hf0)) (fun e he ↦ freeD_subset he)
  rw [length_walkD, hn, hc] at h
  exact h

/-! ## Section 5. The three sums over the cycles of the length eight -/

/-- The choices of spins of the `8448` cycles of the length eight with three free links. -/
def octThree (N : ℕ) : Finset (Link3D M4 → Fin (N + 1 + 1)) :=
  ((descsO.filter fun d ↦ d.fr.length == 3).map (descChoice N)).toFinset

/-- The choices of spins of the `23712` cycles of the length eight with four free links. -/
def octFour (N : ℕ) : Finset (Link3D M4 → Fin (N + 1 + 1)) :=
  (((descsO.filter fun d ↦ d.fr.length == 4) ++ descsK).map (descChoice N)).toFinset

/-- The choices of spins of the `7680` cycles of the length eight with five free links. -/
def octFive (N : ℕ) : Finset (Link3D M4 → Fin (N + 1 + 1)) :=
  ((descsO.filter fun d ↦ d.fr.length == 5).map (descChoice N)).toFinset

/-- The choices of spins of the cycles of the length eight of the two lists. -/
def octFam (N : ℕ) : Finset (Link3D M4 → Fin (N + 1 + 1)) := octThree N ∪ (octFour N ∪ octFive N)

/-- The sum of the parts of the choices of a list of admitted closed walks of one length with one
number of free links. -/
theorem sum_desc_list_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (N : ℕ)
    {n f c : ℕ} (hf0 : 0 < f) {l : List Desc} (hl : l.length = c)
    (h : ∀ d ∈ l, goodD d = true ∧ ((walkD d).map stepSrc).Nodup ∧ d.mvs.length = n ∧
      d.fr.length = f) :
    ∑ J ∈ (l.map (descChoice N)).toFinset, choicePart β N J ≤
      c * (spinLevel 1 β ^ n *
          (4 * (2 * ((654 / 1000) ^ (2 * f - 2) / 2) * β * (6353 / 10000))) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) := by
  have hβ : 0 ≤ β := le_trans (by norm_num) hβ1
  have ht : 0 ≤ spinLevel 1 β ^ n := pow_nonneg (spinLevel_nonneg 1 hβ) n
  have h1 := sum_toFinset_le_length_mul (l.map (descChoice N)) (f := fun J ↦ choicePart β N J)
    (c := spinLevel 1 β ^ n *
        (4 * (2 * ((654 / 1000) ^ (2 * f - 2) / 2) * β * (6353 / 10000))) *
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2)
    (mul_nonneg (mul_nonneg ht (by positivity)) (sq_nonneg _)) (by
        intro J hJ
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hJ
        obtain ⟨hg, hs, hn, hf⟩ := h d hd
        exact descChoice_le_of_good hβ1 hβ2 N hg hs hn hf hf0)
  rw [List.length_map, hl] at h1
  exact h1

/-- The members of the list of the cycles that no translation keeps with `f` free links. -/
theorem spec_of_mem_filter {f : ℕ} {d : Desc}
    (hd : d ∈ descsO.filter fun d ↦ d.fr.length == f) :
    goodD d = true ∧ ((walkD d).map stepSrc).Nodup ∧ d.mvs.length = 8 ∧ d.fr.length = f := by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hd
  exact ⟨good_of_mem_descsO h1, descsO_sites h1, (shape_of_mem_descsO h1).1, beq_iff_eq.mp h2⟩

/-- The members of the list of the cycles that a translation keeps. -/
theorem spec_of_mem_descsK {d : Desc} (hd : d ∈ descsK) :
    goodD d = true ∧ ((walkD d).map stepSrc).Nodup ∧ d.mvs.length = 8 ∧ d.fr.length = 4 := by
  have hg : goodD d = true := List.all_eq_true.mp descsK_good d hd
  have h := List.all_eq_true.mp descsK_shape d hd
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  exact ⟨hg, nodup_sites_walkD hg (List.all_eq_true.mp descsK_sites d hd), h.1, h.2⟩

/-- **The cycles of the length eight with three free links.** -/
theorem sum_octThree_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (N : ℕ) :
    ∑ J ∈ octThree N, choicePart β N J ≤
      (8448 : ℕ) * (spinLevel 1 β ^ 8 *
          (4 * (2 * ((654 / 1000) ^ (2 * 3 - 2) / 2) * β * (6353 / 10000))) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) :=
  sum_desc_list_le hβ1 hβ2 N (by norm_num) count_descsO_three fun _ hd ↦ spec_of_mem_filter hd

/-- **The cycles of the length eight with four free links.** -/
theorem sum_octFour_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (N : ℕ) :
    ∑ J ∈ octFour N, choicePart β N J ≤
      (23712 : ℕ) * (spinLevel 1 β ^ 8 *
          (4 * (2 * ((654 / 1000) ^ (2 * 4 - 2) / 2) * β * (6353 / 10000))) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) := by
  have hl : ((descsO.filter fun d ↦ d.fr.length == 4) ++ descsK).length = 23712 := by
    rw [List.length_append, count_descsO_four, length_descsK]
  refine sum_desc_list_le hβ1 hβ2 N (by norm_num) hl fun d hd ↦ ?_
  rcases List.mem_append.mp hd with h | h
  · exact spec_of_mem_filter h
  · exact spec_of_mem_descsK h

/-- **The cycles of the length eight with five free links.** -/
theorem sum_octFive_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (N : ℕ) :
    ∑ J ∈ octFive N, choicePart β N J ≤
      (7680 : ℕ) * (spinLevel 1 β ^ 8 *
          (4 * (2 * ((654 / 1000) ^ (2 * 5 - 2) / 2) * β * (6353 / 10000))) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) :=
  sum_desc_list_le hβ1 hβ2 N (by norm_num) count_descsO_five fun _ hd ↦ spec_of_mem_filter hd

/-! ## Section 6. The three numbers together -/

/-- **THE THREE NUMBERS OF THE CYCLES OF THE LENGTH EIGHT TOGETHER**, at the window of the second
rung: at most `427/10000` of the square of the total. -/
theorem parts_of_eight_link_walks_le {β q : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 48892 / 100000) :
    (8448 : ℕ) * (spinLevel 1 β ^ 8 *
        (4 * (2 * ((654 / 1000) ^ (2 * 3 - 2) / 2) * β * (6353 / 10000))) * q ^ 2) +
      (23712 : ℕ) * (spinLevel 1 β ^ 8 *
        (4 * (2 * ((654 / 1000) ^ (2 * 4 - 2) / 2) * β * (6353 / 10000))) * q ^ 2) +
      (7680 : ℕ) * (spinLevel 1 β ^ 8 *
        (4 * (2 * ((654 / 1000) ^ (2 * 5 - 2) / 2) * β * (6353 / 10000))) * q ^ 2) ≤
      427 / 10000 * q ^ 2 := by
  have ht8 : spinLevel 1 β ^ 8 ≤ (23527 / 100000) ^ 8 :=
    pow_le_pow_left₀ (spinLevel_nonneg 1 hβ0) (level_one_le_window hβ0 hβ2) 8
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 8448 * (4 * (654 / 1000) ^ 4 * (6353 / 10000)) +
      23712 * (4 * (654 / 1000) ^ 6 * (6353 / 10000)) +
      7680 * (4 * (654 / 1000) ^ 8 * (6353 / 10000)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; norm_num
  have h2 : spinLevel 1 β ^ 8 * (c * β) ≤ (23527 / 100000) ^ 8 * (c * (48892 / 100000)) :=
    mul_le_mul ht8 (mul_le_mul_of_nonneg_left hβ2 hc0) (mul_nonneg hc0 hβ0) (by positivity)
  have h3 : ((23527 : ℝ) / 100000) ^ 8 * (c * (48892 / 100000)) ≤ 427 / 10000 := by
    rw [hc]; norm_num
  have e : (8448 : ℕ) * (spinLevel 1 β ^ 8 *
        (4 * (2 * ((654 / 1000) ^ (2 * 3 - 2) / 2) * β * (6353 / 10000))) * q ^ 2) +
      (23712 : ℕ) * (spinLevel 1 β ^ 8 *
        (4 * (2 * ((654 / 1000) ^ (2 * 4 - 2) / 2) * β * (6353 / 10000))) * q ^ 2) +
      (7680 : ℕ) * (spinLevel 1 β ^ 8 *
        (4 * (2 * ((654 / 1000) ^ (2 * 5 - 2) / 2) * β * (6353 / 10000))) * q ^ 2) =
      spinLevel 1 β ^ 8 * (c * β) * q ^ 2 := by
    have e3 : (2 * 3 - 2 : ℕ) = 4 := rfl
    have e4 : (2 * 4 - 2 : ℕ) = 6 := rfl
    have e5 : (2 * 5 - 2 : ℕ) = 8 := rfl
    rw [hc, e3, e4, e5]
    push_cast
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (h2.trans h3) (sq_nonneg q)

/-- A sum of nonnegative numbers over a union is at most the two sums. -/
theorem sum_union_le {α : Type*} [DecidableEq α] (A B : Finset α) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ A ∪ B, f a ≤ ∑ a ∈ A, f a + ∑ a ∈ B, f a := by
  have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have h2 : 0 ≤ ∑ a ∈ A ∩ B, f a := Finset.sum_nonneg fun a _ ↦ hf a
  linarith

/-- **The sum of the parts of the cycles of the length eight.** -/
theorem sum_octFam_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (N : ℕ) :
    ∑ J ∈ octFam N, choicePart β N J ≤
      427 / 10000 * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 := by
  have hβ : 0 ≤ β := le_trans (by norm_num) hβ1
  have h0 : ∀ J, 0 ≤ choicePart β N J := fun J ↦ choicePart_nonneg hβ N J
  have h1 := sum_union_le (octThree N) (octFour N ∪ octFive N) h0
  have h2 := sum_union_le (octFour N) (octFive N) h0
  have h3 := sum_octThree_le hβ1 hβ2 N
  have h4 := sum_octFour_le hβ1 hβ2 N
  have h5 := sum_octFive_le hβ1 hβ2 N
  have h6 := parts_of_eight_link_walks_le
    (q := ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) hβ hβ2
  unfold octFam
  linarith

/-- **THE SUM OVER THE CHOICES OF NO CYCLE OF THE LENGTH SIX, WITH THE LENGTH EIGHT PAID**: it is at
most `427/10000 q²` plus the sum over the choices of no cycle of the lists of the two lengths. -/
theorem sum_compl_six_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (N : ℕ) :
    ∑ J ∈ (sixFam N)ᶜ, choicePart β N J ≤
      427 / 10000 * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 +
        ∑ J ∈ (sixFam N ∪ octFam N)ᶜ, choicePart β N J := by
  have hβ : 0 ≤ β := le_trans (by norm_num) hβ1
  have h1 := sum_compl_le_add (sixFam N) (octFam N) (f := fun J ↦ choicePart β N J)
    fun J ↦ choicePart_nonneg hβ N J
  have h2 := sum_octFam_le hβ1 hβ2 N
  linarith

/-! ## Section 7. The second rung with the two lengths paid -/

/-- **THE SECOND RUNG OF SU(2) FROM THE START `1/10`, WITH THE CYCLES OF THE LENGTHS SIX AND EIGHT
PAID.** The pairs of the other choices that are not far at most `m q⁴`, and the parts of the choices
that are of no cycle of the lists of the lengths six and eight at most `s q²`. -/
theorem su2_second_rung_with_the_lengths_six_and_eight_paid {m s : ℝ} (hs : 0 ≤ s)
    (hsc : s ≤ 1046 / 10000) (hms : m + 205 / 1000 * (s + 1004 / 10000) ≤ (205 / 1000) ^ 2)
    (hnear : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      (∑ i : Idx M4 (N + 1), ∑ j : Idx M4 (N + 1), if farIdx i j then 0 else
        restCoef β N i * restCoef β N j *
          wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β)) (ft i) (ft j) ^ 2) ≤
        m * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 4)
    (hrest : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      ∑ J ∈ (sixFam N ∪ octFam N)ᶜ, choicePart β N J ≤
        s * (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) := by
  refine su2_second_rung_with_the_six_link_walks_paid (m := m) (s := s + 427 / 10000)
    (by linarith) (by linarith) (by linarith) hnear fun β h1 h2 N ↦ ?_
  have h3 := sum_compl_six_le h1 h2 N
  have h4 := hrest β h1 h2 N
  linarith

end

end Aperanton.LengthsSixAndEightPaid4D
