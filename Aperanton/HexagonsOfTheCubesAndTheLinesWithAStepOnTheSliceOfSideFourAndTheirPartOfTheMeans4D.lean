/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CyclesOfTheLengthsFourAndSixOnTheTorusOfSideFourAsWalksWithTheirFreeLinks4D
import Aperanton.PairsOfSquaresOfTwoPlanesWithACommonLinkOnTheSliceOfSideFourAndTheirPartOfTheMeans4D

/-!
# The hexagons of the cubes and the lines with a step on the slice of side four, and their part of
# the sum of the conditional means

WHAT IT BINDS. `Desc`, `walkD`, `freeD`, `descsH`, the `2560` cycles of the length six on the torus
of side four as walks by moves with a largest set of links of which no square holds two
(root 2045 and the module on walks by moves that it imports); `choicePart`, the part of a choice of
spins in the sum of the conditional means of the second rung (root 2641);
`choicePart_walkChoice_le_of_free`, the part of a closed walk through different sites with a set of
free links (root 2659); `rectChoice`, `cornerChoice`, `sum_means_le_rect_add_corner_add_rest`, the
pairs of squares with a common link (roots 2651, 2809).

WHAT IT PROVES.
* `scode`, `startCodes`, `map_scode_walkOf`: the codes of the sites where the steps of a walk by
  moves start are computed from the coordinates of its first site and the codes of its moves;
  `nodup_sites_walkD`: the sites are different when the computed codes are; `descsH_sites`: they
  are, for all `2560` cycles.
* `descChoice_le`: for every cycle of the length six with `f` free links, at the window of the
  second rung, the part of its choice of spins is at most
  `t ^ 6 · 4 · 0.654 ^ (2 f - 2) · β · 0.6353 · q²`.
* `sum_hexFam_le`: THE `256` HEXAGONS, three free links each: the walk round three squares at a
  corner of a cube. `sum_stepFam_le`: THE `1152` LINES WITH A STEP, four free links each: the walk
  round the torus that goes over to the next line and comes back.
* `sum_means_le_six_link_walks_add_rest`: the sum of the conditional means of the second rung is at
  most the four numbers of the `384` pairs of one plane, the `768` pairs of two planes, the
  hexagons and the lines with a step, plus the sum of the parts of the choices that are of no
  cycle of the length six.
* `parts_of_six_link_walks_le`: the four numbers together are at most `577/10000 q²`.

THE PROOF. The mean over the free links, the others given, is a product of the levels of the links
at the field, and each factor but one brings `0.654²` for the square; the one that is left brings
the mean of a square of the slice, at most `0.6353`. The walks, their links and their free links are
those of the family of root 2045; that their six sites are different is read by the kernel from the
codes.

THE CONSTANTS AT THE VALUES THEIR HYPOTHESES FORCE. With `t ≤ 0.23527`, `β ≤ 0.48892`: a hexagon has
the factor `4 (0.654)⁴ 0.3106 = 0.2273`, a line with a step `4 (0.654)⁶ 0.3106 = 0.0972`; so
`256 t⁶ 0.2273 = 0.00987` and `1152 t⁶ 0.0972 = 0.01899`, with the pairs `0.02880` together
`0.05766`.

THE CONTROLS. `384 + 768 + 256 + 1152 = 2560` is the number of the cycles of the length six on the
torus of side four. At `β = 0` every part is zero and the bound reads `0 ≤ 0`.

THE FIELD IT WORKS TOWARDS. The second rung of SU(2) from the start `1/10`: its hypothesis on the
sum of the conditional means of the other choices, with every cycle of the length six paid.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.HexagonsAndSteps4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D (Plane4 spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.ClosedWalksOnTheTorus4D (Step Move disp stepAt coord code mv coord_lt
  coord_add_disp0 coord_add_disp1 coord_add_disp2)
open Aperanton.WalksByMovesOnTheTorus4D (walkOf walkOf_cons siteOf coord_siteOf0 coord_siteOf1
  coord_siteOf2 moveOfCode map_code_map_moveOfCode site_ext_coord)
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc)
open Aperanton.SquareOfTheSlice4D (condList)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.TelescopedSplitOfTheCutLayer4D (spinLevel_nonneg)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (level_one_le_window)
open Aperanton.LevelAtMostHalfTheTilt4D (choicePart_walkChoice_le_of_free)
open Aperanton.CentredFormFromNearPairsAndConditionalMeans4D (wcov)
open Aperanton.SpinExpansionOfTheCutLayerOfSU2 (Idx ft)
open Aperanton.CutLayerLessTheFourLinkWalks4D (restCoef)
open Aperanton.SecondRungFromNearPairsAndMeans4D (suppList)
open Aperanton.ChoiceWithASectorOfRankOne4D (walkChoice)
open Aperanton.PartOfAWalkInTheMean4D (choicePart choicePart_nonneg)
open Aperanton.PairsOfOnePlane4D (rectChoice)
open Aperanton.PairsOfTwoPlanes4D (Corner cornerChoice sum_means_le_rect_add_corner_add_rest)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The sites of a walk by moves, by their codes -/

/-- The code of a site of the torus of side four. -/
def scode (x : Site3D M4) : ℕ := coord x 0 + 4 * coord x 1 + 16 * coord x 2

/-- Two sites with one code are one site. -/
theorem scode_injective : Function.Injective scode := by
  intro x y h
  have hx0 := coord_lt x 0
  have hx1 := coord_lt x 1
  have hx2 := coord_lt x 2
  have hy0 := coord_lt y 0
  have hy1 := coord_lt y 1
  have hy2 := coord_lt y 2
  have h' : coord x 0 + 4 * coord x 1 + 16 * coord x 2 =
      coord y 0 + 4 * coord y 1 + 16 * coord y 2 := h
  exact site_ext_coord (by omega) (by omega) (by omega)

/-- The codes of the sites where the steps start, for the walk from the site of the coordinates
`c0, c1, c2` with the moves of the codes `js`. -/
def startCodes : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | _, _, _, [] => []
  | c0, c1, c2, j :: js =>
      (c0 + 4 * c1 + 16 * c2) :: startCodes (mv 0 j c0) (mv 1 j c1) (mv 2 j c2) js

/-- The step from a site starts at the site. -/
theorem start_of_stepAt (x : Site3D M4) (m : Move) : stepSrc (stepAt x m) = x :=
  ClosedWalksOnTheTorus4D.stepSrc_stepAt x m

/-- **The codes of the sites of a walk by moves** are computed from the coordinates of its first
site and the codes of its moves. -/
theorem map_scode_walkOf : ∀ (ms : List Move) (x : Site3D M4),
    (walkOf x ms).map (fun s ↦ scode (stepSrc s)) =
      startCodes (coord x 0) (coord x 1) (coord x 2) (ms.map code)
  | [], _ => rfl
  | m :: ms, x => by
      have ih := map_scode_walkOf ms (x + disp m)
      rw [coord_add_disp0, coord_add_disp1, coord_add_disp2] at ih
      rw [walkOf_cons, List.map_cons, List.map_cons, start_of_stepAt, ih]
      rfl

/-- The codes of the sites of the walk of a descriptor. -/
def startsD (d : Desc) : List ℕ := startCodes d.c0 d.c1 d.c2 d.mvs

/-- The walk of an admitted descriptor runs through different sites when the computed codes are
different. -/
theorem nodup_sites_walkD {d : Desc} (h : goodD d = true) (hs : nodupB (startsD d) = true) :
    ((walkD d).map stepSrc).Nodup := by
  obtain ⟨h0, h1, h2, h3, -⟩ := goodD_spec h
  have e : ((walkD d).map stepSrc).map scode = startsD d := by
    have h4 := map_scode_walkOf (d.mvs.map moveOfCode) (siteOf d.c0 d.c1 d.c2)
    rw [coord_siteOf0 d.c1 d.c2 h0, coord_siteOf1 d.c0 d.c2 h1, coord_siteOf2 d.c0 d.c1 h2,
      map_code_map_moveOfCode h3] at h4
    rw [List.map_map]
    exact h4
  have hn : (((walkD d).map stepSrc).map scode).Nodup := by
    rw [e]
    exact nodup_of_nodupB hs
  exact List.Nodup.of_map _ hn

set_option maxHeartbeats 4000000 in
-- the kernel reads the six codes of the sites of the 2560 cycles
/-- The six sites of every cycle of the length six are different. -/
theorem descsH_sites : descsH.all (fun d ↦ nodupB (startsD d)) = true := by decide +kernel

/-! ## Section 2. The part of a cycle of the length six with its free links -/

/-- The choice of spins of the walk of a descriptor. -/
def descChoice (N : ℕ) (d : Desc) : Link3D M4 → Fin (N + 1 + 1) := walkChoice N (walkD d)

/-- The cycles of the family have six steps. -/
theorem length_of_mem_descsH {d : Desc} (hd : d ∈ descsH) : (walkD d).length = 6 := by
  have h := List.all_eq_true.mp descsH_shape d hd
  rw [Bool.and_eq_true, beq_iff_eq] at h
  rw [length_walkD]
  exact h.1

/-- **The part of a cycle of the length six with `f` free links, at the window of the second
rung.** -/
theorem descChoice_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (N : ℕ)
    {d : Desc} (hd : d ∈ descsH) {f : ℕ} (hf : d.fr.length = f) (hf0 : 0 < f) :
    choicePart β N (descChoice N d) ≤
      spinLevel 1 β ^ 6 *
          (4 * (2 * ((654 / 1000) ^ (2 * f - 2) / 2) * β * (6353 / 10000))) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 := by
  have hg : goodD d = true := good_of_mem (mem_descs_of_mem_descsH hd)
  have hc : (freeD d).card = f := (card_freeD hg).trans hf
  have h := choicePart_walkChoice_le_of_free hβ1 hβ2 N (walkD_ne_nil hg) (chained_walkD hg)
    (nodup_sites_walkD hg (List.all_eq_true.mp descsH_sites d hd)) (nodup_links_walkD hg)
    (mutuallyFree_freeD hg) (Finset.card_pos.mp (by rw [hc]; exact hf0))
    (fun e he ↦ freeD_subset he)
  rw [length_of_mem_descsH hd, hc] at h
  exact h

/-! ## Section 3. The hexagons and the lines with a step -/

/-- The descriptors of the `256` hexagons: the cycles of the length six with three free links. -/
def descsHex : List Desc := descsH.filter fun d ↦ d.fr.length == 3

/-- The descriptors of the `1152` lines with a step: the cycles of the length six with four free
links. -/
def descsStep : List Desc := descsH.filter fun d ↦ d.fr.length == 4

/-- The choices of spins of the hexagons. -/
def hexFam (N : ℕ) : Finset (Link3D M4 → Fin (N + 1 + 1)) :=
  (descsHex.map (descChoice N)).toFinset

/-- The choices of spins of the lines with a step. -/
def stepFam (N : ℕ) : Finset (Link3D M4 → Fin (N + 1 + 1)) :=
  (descsStep.map (descChoice N)).toFinset

/-- A sum over the members of a list with a common ceiling. -/
theorem sum_toFinset_le_length_mul {α : Type*} [DecidableEq α] (l : List α) {f : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a ∈ l, f a ≤ c) : ∑ a ∈ l.toFinset, f a ≤ l.length * c := by
  have h1 := Finset.sum_le_card_nsmul l.toFinset f c fun a ha ↦ h a (List.mem_toFinset.mp ha)
  rw [nsmul_eq_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l.toFinset_card_le) hc)

/-- **THE HEXAGONS**: the sum of the parts of the `256` cycles of the length six with three free
links. -/
theorem sum_hexFam_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (N : ℕ) :
    ∑ J ∈ hexFam N, choicePart β N J ≤
      256 * (spinLevel 1 β ^ 6 * (4 * (2 * ((654 / 1000) ^ 4 / 2) * β * (6353 / 10000))) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) := by
  have hβ : 0 ≤ β := le_trans (by norm_num) hβ1
  have ht : 0 ≤ spinLevel 1 β ^ 6 := pow_nonneg (spinLevel_nonneg 1 hβ) 6
  have h1 := sum_toFinset_le_length_mul (descsHex.map (descChoice N))
    (f := fun J ↦ choicePart β N J)
    (c := spinLevel 1 β ^ 6 * (4 * (2 * ((654 / 1000) ^ 4 / 2) * β * (6353 / 10000))) *
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) (by positivity) (by
        intro J hJ
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hJ
        obtain ⟨hd1, hd2⟩ := List.mem_filter.mp hd
        exact descChoice_le hβ1 hβ2 N hd1 (f := 3) (beq_iff_eq.mp hd2) (by norm_num))
  have hl : (descsHex.map (descChoice N)).length = 256 := by
    rw [List.length_map]
    exact count_descsH_three
  rw [hl] at h1
  exact_mod_cast h1

/-- **THE LINES WITH A STEP**: the sum of the parts of the `1152` cycles of the length six with
four free links. -/
theorem sum_stepFam_le {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000) (N : ℕ) :
    ∑ J ∈ stepFam N, choicePart β N J ≤
      1152 * (spinLevel 1 β ^ 6 * (4 * (2 * ((654 / 1000) ^ 6 / 2) * β * (6353 / 10000))) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) := by
  have hβ : 0 ≤ β := le_trans (by norm_num) hβ1
  have ht : 0 ≤ spinLevel 1 β ^ 6 := pow_nonneg (spinLevel_nonneg 1 hβ) 6
  have h1 := sum_toFinset_le_length_mul (descsStep.map (descChoice N))
    (f := fun J ↦ choicePart β N J)
    (c := spinLevel 1 β ^ 6 * (4 * (2 * ((654 / 1000) ^ 6 / 2) * β * (6353 / 10000))) *
      (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) (by positivity) (by
        intro J hJ
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hJ
        obtain ⟨hd1, hd2⟩ := List.mem_filter.mp hd
        exact descChoice_le hβ1 hβ2 N hd1 (f := 4) (beq_iff_eq.mp hd2) (by norm_num))
  have hl : (descsStep.map (descChoice N)).length = 1152 := by
    rw [List.length_map]
    exact count_descsH_four
  rw [hl] at h1
  exact_mod_cast h1

/-! ## Section 4. The sum of the conditional means with every cycle of the length six paid -/

/-- The choices of spins of the cycles of the length six: the pairs of squares of one plane and of
two planes with a common link, the hexagons, the lines with a step. -/
def sixFam (N : ℕ) : Finset (Link3D M4 → Fin (N + 1 + 1)) :=
  ((Finset.univ : Finset (Plaquette3D M4 × Bool)).image (rectChoice N) ∪
    (Finset.univ : Finset Corner).image (cornerChoice N)) ∪ (hexFam N ∪ stepFam N)

/-- A sum of nonnegative numbers over the outside of a set, with a second set taken out. -/
theorem sum_compl_le_add {α : Type*} [Fintype α] [DecidableEq α] (S T : Finset α) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ Sᶜ, f a ≤ ∑ a ∈ T, f a + ∑ a ∈ (S ∪ T)ᶜ, f a := by
  have h1 : Sᶜ ⊆ T ∪ (S ∪ T)ᶜ := by
    intro a ha
    by_cases h : a ∈ T
    · exact Finset.mem_union_left _ h
    · refine Finset.mem_union_right _ (Finset.mem_compl.mpr fun h2 ↦ ?_)
      rcases Finset.mem_union.mp h2 with h3 | h3
      · exact Finset.mem_compl.mp ha h3
      · exact h h3
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg h1 fun a _ _ ↦ hf a
  have h3 := Finset.sum_union_inter (s₁ := T) (s₂ := (S ∪ T)ᶜ) (f := f)
  have h4 : 0 ≤ ∑ a ∈ T ∩ (S ∪ T)ᶜ, f a := Finset.sum_nonneg fun a _ ↦ hf a
  linarith

/-- **THE SUM OF THE CONDITIONAL MEANS OF THE SECOND RUNG WITH EVERY CYCLE OF THE LENGTH SIX
PAID**: it is at most the four numbers of the pairs of squares of one plane, of the pairs of two
planes, of the hexagons and of the lines with a step, plus the sum of the parts of the choices that
are of no such cycle. -/
theorem sum_means_le_six_link_walks_add_rest {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (N : ℕ) :
    ∑ i : Idx M4 (N + 1), restCoef β N i *
        wcov (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
          (condList SU2Group (wilsonP χ β) (suppList i) (ft i))
          (condList SU2Group (wilsonP χ β) (suppList i) (ft i)) ≤
      (384 * (spinLevel 1 β ^ 6 * (2888 / 10000) ^ 2 *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) +
        768 * (spinLevel 1 β ^ 6 * (4 * (38 / 100) ^ 2 * (β * (6353 / 10000))) *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) +
        256 * (spinLevel 1 β ^ 6 * (4 * (2 * ((654 / 1000) ^ 4 / 2) * β * (6353 / 10000))) *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2) +
        1152 * (spinLevel 1 β ^ 6 * (4 * (2 * ((654 / 1000) ^ 6 / 2) * β * (6353 / 10000))) *
          (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2)) +
      ∑ J ∈ (sixFam N)ᶜ, choicePart β N J := by
  have hβ : 0 ≤ β := le_trans (by norm_num) hβ1
  have h0 := sum_means_le_rect_add_corner_add_rest hβ1 hβ2 N
  have h1 := sum_compl_le_add
    ((Finset.univ : Finset (Plaquette3D M4 × Bool)).image (rectChoice N) ∪
      (Finset.univ : Finset Corner).image (cornerChoice N)) (hexFam N ∪ stepFam N)
    (f := fun J ↦ choicePart β N J) fun J ↦ choicePart_nonneg hβ N J
  have h2 := Finset.sum_union_inter (s₁ := hexFam N) (s₂ := stepFam N)
    (f := fun J ↦ choicePart β N J)
  have h3 : 0 ≤ ∑ J ∈ hexFam N ∩ stepFam N, choicePart β N J :=
    Finset.sum_nonneg fun J _ ↦ choicePart_nonneg hβ N J
  have h4 := sum_hexFam_le hβ1 hβ2 N
  have h5 := sum_stepFam_le hβ1 hβ2 N
  unfold sixFam
  linarith

/-- **THE FOUR NUMBERS OF THE CYCLES OF THE LENGTH SIX TOGETHER**, at the window of the second rung:
at most `577/10000` of the square of the total. -/
theorem parts_of_six_link_walks_le {β q : ℝ} (hβ0 : 0 ≤ β) (hβ2 : β ≤ 48892 / 100000) :
    384 * (spinLevel 1 β ^ 6 * (2888 / 10000) ^ 2 * q ^ 2) +
      768 * (spinLevel 1 β ^ 6 * (4 * (38 / 100) ^ 2 * (β * (6353 / 10000))) * q ^ 2) +
      256 * (spinLevel 1 β ^ 6 * (4 * (2 * ((654 / 1000) ^ 4 / 2) * β * (6353 / 10000))) *
        q ^ 2) +
      1152 * (spinLevel 1 β ^ 6 * (4 * (2 * ((654 / 1000) ^ 6 / 2) * β * (6353 / 10000))) *
        q ^ 2) ≤ 577 / 10000 * q ^ 2 := by
  have ht6 : spinLevel 1 β ^ 6 ≤ (23527 / 100000) ^ 6 :=
    pow_le_pow_left₀ (spinLevel_nonneg 1 hβ0) (level_one_le_window hβ0 hβ2) 6
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 768 * (4 * (38 / 100) ^ 2 * (6353 / 10000)) +
      256 * (4 * (2 * ((654 / 1000) ^ 4 / 2) * (6353 / 10000))) +
      1152 * (4 * (2 * ((654 / 1000) ^ 6 / 2) * (6353 / 10000))) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; norm_num
  have h1 : 384 * (2888 / 10000) ^ 2 + c * β ≤ 384 * (2888 / 10000) ^ 2 + c * (48892 / 100000) := by
    linarith [mul_le_mul_of_nonneg_left hβ2 hc0]
  have h2 : spinLevel 1 β ^ 6 * (384 * (2888 / 10000) ^ 2 + c * β) ≤
      (23527 / 100000) ^ 6 * (384 * (2888 / 10000) ^ 2 + c * (48892 / 100000)) :=
    mul_le_mul ht6 h1 (by positivity) (by positivity)
  have h3 : ((23527 : ℝ) / 100000) ^ 6 * (384 * (2888 / 10000) ^ 2 + c * (48892 / 100000)) ≤
      577 / 10000 := by
    rw [hc]; norm_num
  calc 384 * (spinLevel 1 β ^ 6 * (2888 / 10000) ^ 2 * q ^ 2) +
      768 * (spinLevel 1 β ^ 6 * (4 * (38 / 100) ^ 2 * (β * (6353 / 10000))) * q ^ 2) +
      256 * (spinLevel 1 β ^ 6 * (4 * (2 * ((654 / 1000) ^ 4 / 2) * β * (6353 / 10000))) *
        q ^ 2) +
      1152 * (spinLevel 1 β ^ 6 * (4 * (2 * ((654 / 1000) ^ 6 / 2) * β * (6353 / 10000))) *
        q ^ 2)
      = spinLevel 1 β ^ 6 * (384 * (2888 / 10000) ^ 2 + c * β) * q ^ 2 := by rw [hc]; ring
    _ ≤ 577 / 10000 * q ^ 2 := mul_le_mul_of_nonneg_right (h2.trans h3) (sq_nonneg q)

end

end Aperanton.HexagonsAndSteps4D
