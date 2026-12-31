/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheTransportFromTheCornerOfABoxAndTheChangeOfItsLoopsOverThreeFields4D
import Aperanton.TwoPairsOfFieldAndFramesNearOneCoarseSiteInOneGaugeAndTheirTransitions4D
/-!
# The cells of a block step are paid by their framed links, their lines and their held frames

Namespace
`Aperanton.TheCellsOfABlockStepArePaidByTheirFramedLinksLinesAndOwnFramesOverThreeFields4D`.

## What it binds

One block step of the side `L` in SU(2) with frames, over three fields and families of frames.
`framesAt r y` are the frames of the coarse site `y`, `linkEnds U r y e` the change of the link `e`
read in them, `lineEnds L U r ℓ z` the change of the framed line of the coarse link `ℓ` that starts
at `z`; a change is the distance of the first and the third of the three (`ends`). The frames of
the other coarse sites near a fine site are compared through `between`, the transition of two
families of frames at that site.

## What it proves

1. `axisHol_framed`, `between_two`: a line read in frames, and the transition at two places of a box
   carried along one path in the first and in the second frames.
2. `ends_transit_le`: THE TRANSITIONS BETWEEN TWO NEIGHBOURING CUBES change by at most one line of
   the coarse link, whichever its start, and `49 L` times the largest change of a framed link.
3. `ends_two_lines_le`: two lines of one coarse link against each other change by at most `50 L`
   times the largest change of a framed link, and by the change of the first line times the distance
   of the framed links from the unit.
4. `ends_frames_le`: at one fine site the changes of the frames of any two coarse sites are within
   `16 T`, if every transition there changes by at most `T`.
5. `cells_near`: ALL CELLS OF A COARSE SITE. Its frames in its cube change by at most
   `o + 16 (ω + 49 L γ)`, the links of its cube by at most twice this and `γ`: `γ` bounds the
   changes of the framed links near `y`, `ω` that of one line of every coarse link near `y`, and
   `o` that of one frame at every fine site of the cube.

## The proof

The path from the corner of the common part of two cubes has at most `12 L` links, so a transition
known at the end of one line is known at every place the cubes share. Two coarse sites near one
fine site are joined by at most eight steps between neighbours near it.

## The row

The second difference of the potential pays the framed links, the lines and the held frames. With
this module it pays every link and every frame by itself, which a gap in all variables asks.

## The constants at the values the hypotheses force

`16`, `49 L`. AGAINST THE QUANTITY THEY STAND BESIDE: they enter squared, with the number of the
cells of a cube, as a power of `L` in front of the gap; the side `L` is free of the coupling.

## The controls

Three equal fields and frames: all changes are zero. The forged claim leaves the held frames out: a
turn of the whole field with its frames at one fine site leaves every framed link and every line as
it is and moves the frames there.

## The field it works towards

The convexity of the potential of one block step over the weight of Wilson in all links and frames,
which the exchange of outsides at every level asks (roots 2982, 3002) in the second hypothesis of
the end theorem of SU(2) (root 2935).

## The names it supplies

`axisHol_framed`; `axisHol_one`; `fromCorner_one`; `between_shift`; `between_place`; `between_two`;
`ends_axisHol_le`; `against`; `ends_against`; `dev_axisHol_le`; `dev_fromCorner_le`; `dev_mul_le`;
`dev_inv`; `ends_mul_three_le`; `ends_inv_mul_le`; `framesAt`; `linkEnds`; `lineEnds`;
`framedLine_eq`; `sum_overlap_le`; `line_end`; `line_links`; `overlap_links`; `ends_transit_end_le`;
`ends_path_le`; `ends_transit_le`; `ends_two_lines_le`; `norm_passage_sub`; `ends_eq_dev`;
`ends_frames_le`; `cells_near`.

## The domain of the statements

Every torus with `Nf = L Nc`, `L > 0` and at least four coarse sites along every axis; statement 1
for every group.
-/

set_option autoImplicit false

namespace Aperanton.TheCellsOfABlockStepArePaidByTheirFramedLinksLinesAndOwnFramesOverThreeFields4D



noncomputable section

open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along along_zero along_succ)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt
  shift_pt along_pt)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  coarseOf NearBlock cubeLinks)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (framedLink
  between)
open Aperanton.LinkFieldsOnABox4D (Pt sites links up mem_sites mem_links)
open Aperanton.OneGaugeForTwoPairsOfFieldAndFramesByTheMeanOverTheShiftedBlocks4D (passage
  spread_of_steps)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (cubeBase
  cubeBox midBlock mem_midBlock ahead mem_cubeLinks)
open Aperanton.TheDifferenceOfTwoFramedFieldsAndTheirTransitionsIsPaidByTheGainsOfAnExchange4D
  (overlap overlap_le ahead_mem_of_overlap mem_links_of_overlap midBlock_subset_overlap)
open Aperanton.TheFramesOfAPairThatCannotSaveInAWindowOfABlockStepAreRegular4D (Within)
open Aperanton.TwoPairsOfFieldAndFramesNearOneCoarseSiteInOneGaugeAndTheirTransitions4D
  (place_shift exists_overlap within_of_near)
open Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D
open Aperanton.TheTransportFromTheCornerOfABoxAndTheChangeOfItsLoopsOverThreeFields4D

/-! ## 1. Lines and transitions of one field read in frames -/

section Transport

variable {N : Fin 4 → ℕ} {G : Type*} [Group G]

/-- A line read in frames is the line of the framed field. -/
theorem axisHol_framed (U : Link4D N → G) (q : Site4D N → G) (x : Site4D N) (ν : Fin 4)
    (n : ℕ) : axisHol (framedLink U q) x ν n = (q x)⁻¹ * axisHol U x ν n * q (along x ν n) := by
  induction n with
  | zero => rw [axisHol_zero, axisHol_zero, along_zero, mul_one, inv_mul_cancel]
  | succ n ih =>
    have h : framedLink U q (along x ν n, ν) =
        (q (along x ν n))⁻¹ * U (along x ν n, ν) * q (shiftSite4D (along x ν n) ν) := rfl
    rw [axisHol_succ, axisHol_succ, ih, along_succ, h]
    group

theorem axisHol_one (x : Site4D N) (ν : Fin 4) (n : ℕ) :
    axisHol (fun _ ↦ (1 : G)) x ν n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [axisHol_succ, ih, one_mul]

theorem fromCorner_one (x₀ : Site4D N) (a : Pt) : fromCorner (fun _ ↦ (1 : G)) x₀ a = 1 := by
  induction a using place_induction with
  | zero => exact fromCorner_zero _ _
  | step a κ hz ih => rw [fromCorner_up hz, ih, one_mul]

/-- ONE STEP OF THE TRANSITION between two families of frames of one field. -/
theorem between_shift (U : Link4D N → G) (q q' : Site4D N → G) (x : Site4D N) (μ : Fin 4) :
    between q q' (shiftSite4D x μ) =
      (framedLink U q (x, μ))⁻¹ * between q q' x * framedLink U q' (x, μ) := by
  change (q (shiftSite4D x μ))⁻¹ * q' (shiftSite4D x μ) =
    ((q x)⁻¹ * U (x, μ) * q (shiftSite4D x μ))⁻¹ * ((q x)⁻¹ * q' x) *
      ((q' x)⁻¹ * U (x, μ) * q' (shiftSite4D x μ))
  group

theorem between_place (U : Link4D N → G) (q q' : Site4D N → G) (x₀ : Site4D N) (a : Pt) :
    between q q' (pt x₀ a) = (fromCorner (framedLink U q) x₀ a)⁻¹ * between q q' x₀ *
      fromCorner (framedLink U q') x₀ a := by
  induction a using place_induction with
  | zero => rw [pt_corner, fromCorner_zero, fromCorner_zero, inv_one, one_mul, mul_one]
  | step a κ hz ih =>
    have h1 : pt x₀ (up a κ) = shiftSite4D (pt x₀ a) κ := (shift_pt _ _ _).symm
    rw [h1, between_shift U, ih, fromCorner_up hz, fromCorner_up hz]
    group

/-- **THE TRANSITION AT TWO PLACES OF A BOX.** The one is the other, carried along a path in the
first frames and along the same path in the second ones. -/
theorem between_two (U : Link4D N → G) (q q' : Site4D N → G) (x₀ : Site4D N) (a b : Pt) :
    between q q' (pt x₀ a) =
      (fromCorner (framedLink U q) x₀ a)⁻¹ * fromCorner (framedLink U q) x₀ b *
        between q q' (pt x₀ b) *
          ((fromCorner (framedLink U q') x₀ b)⁻¹ * fromCorner (framedLink U q') x₀ a) := by
  rw [between_place U q q' x₀ a, between_place U q q' x₀ b]
  group

end Transport

/-! ## 2. The change of a line, and its distance from the unit -/

section Lines

variable {N : Fin 4 → ℕ} {V : Fin 3 → Link4D N → SU2Group} {W : Link4D N → SU2Group}
  {x : Site4D N} {ν : Fin 4} {γ η : ℝ}

theorem ends_axisHol_le (n : ℕ) (h : ∀ j < n, ends (fun s ↦ V s (along x ν j, ν)) ≤ γ) :
    ends (fun s ↦ axisHol (V s) x ν n) ≤ n * γ := by
  induction n with
  | zero => simp only [axisHol_zero, ends_const, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
    simp only [axisHol_succ]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (ends_mul_le _ _).trans (add_le_add (ih fun j hj ↦ h j (hj.trans (Nat.lt_add_one n)))
      (h n (Nat.lt_add_one n)))

/-- A field and the unit field twice: the change over these three is the distance from the unit. -/
def against (W : Link4D N → SU2Group) : Fin 3 → Link4D N → SU2Group :=
  ![W, fun _ ↦ 1, fun _ ↦ 1]

theorem ends_against (W : Link4D N → SU2Group) {F : (Link4D N → SU2Group) → SU2Group}
    (h1 : F (fun _ ↦ 1) = 1) : ends (fun s ↦ F (against W s)) = ‖quat (F W) - 1‖ := by
  change ‖quat (F W) - quat (F fun _ ↦ 1)‖ = _
  rw [h1, quat_one]

theorem dev_axisHol_le (n : ℕ) (h : ∀ j < n, ‖quat (W (along x ν j, ν)) - 1‖ ≤ η) :
    ‖quat (axisHol W x ν n) - 1‖ ≤ n * η := by
  have h1 := ends_axisHol_le (V := against W) (x := x) (ν := ν) (γ := η) n fun j hj ↦ by
    rw [ends_against W (F := fun V ↦ V (along x ν j, ν)) rfl]
    exact h j hj
  rwa [ends_against W (F := fun V ↦ axisHol V x ν n) (axisHol_one x ν n)] at h1

theorem dev_fromCorner_le {x₀ : Site4D N} {k a : Pt}
    (h : ∀ μ, ∀ a ∈ links k μ, ‖quat (W (pt x₀ a, μ)) - 1‖ ≤ η) (ha : a ∈ sites k) :
    ‖quat (fromCorner W x₀ a) - 1‖ ≤ ((∑ μ, a μ : ℕ) : ℝ) * η := by
  have h1 := ends_fromCorner_le (U := against W) (x₀ := x₀) (k := k) (u := η) (fun μ a ha ↦ by
    rw [ends_against W (F := fun V ↦ V (pt x₀ a, μ)) rfl]
    exact h μ a ha) a ha
  rwa [ends_against W (F := fun V ↦ fromCorner V x₀ a) (fromCorner_one x₀ a)] at h1

theorem dev_mul_le (g h : SU2Group) :
    ‖quat (g * h) - 1‖ ≤ ‖quat g - 1‖ + ‖quat h - 1‖ := by
  have e : quat (g * h) - 1 = quat g * (quat h - 1) + (quat g - 1) := by
    rw [quat_mul, mul_sub, mul_one]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_quat, one_mul, add_comm]

theorem dev_inv (g : SU2Group) : ‖quat g⁻¹ - 1‖ = ‖quat g - 1‖ := by
  have e : quat g⁻¹ - 1 = quat g⁻¹ * (1 - quat g) := by
    rw [mul_sub, mul_one, ← quat_mul, inv_mul_cancel, quat_one]
  rw [e, norm_mul, norm_quat, one_mul, norm_sub_rev]

/-- The change of a product of three factors. -/
theorem ends_mul_three_le (f g h : Fin 3 → SU2Group) :
    ends (fun s ↦ f s * g s * h s) ≤ ends f + ends g + ends h :=
  (ends_mul_le (fun s ↦ f s * g s) h).trans (add_le_add (ends_mul_le f g) le_rfl)

/-- The change of a path back and then of another one. -/
theorem ends_inv_mul_le (f g : Fin 3 → SU2Group) :
    ends (fun s ↦ (f s)⁻¹ * g s) ≤ ends f + ends g :=
  (ends_mul_le (fun s ↦ (f s)⁻¹) g).trans (add_le_add (le_of_eq (ends_inv f)) le_rfl)

end Lines

/-! ## 3. Two neighbouring coarse sites -/

section Neighbours

variable {Nf Nc : Fin 4 → ℕ} {L : ℕ}

/-- The frames of one coarse site. -/
abbrev framesAt (r : Site4D Nc × Site4D Nf → SU2Group) (y : Site4D Nc) : Site4D Nf → SU2Group :=
  fun x ↦ r (y, x)

/-- The change of a link read in the frames of the coarse site `y`. -/
def linkEnds (U : Fin 3 → Link4D Nf → SU2Group) (r : Fin 3 → Site4D Nc × Site4D Nf → SU2Group)
    (y : Site4D Nc) (e : Link4D Nf) : ℝ := ends fun s ↦ framedLink (U s) (framesAt (r s) y) e

/-- The change of a framed line of the coarse link `ℓ`. -/
def lineEnds (L : ℕ) (U : Fin 3 → Link4D Nf → SU2Group)
    (r : Fin 3 → Site4D Nc × Site4D Nf → SU2Group) (ℓ : Link4D Nc) (z : Site4D Nf) : ℝ :=
  ends fun s ↦ framedLine L (U s) (r s) ℓ z

/-- A framed line is a line of the framed field, then the transition at its end. -/
theorem framedLine_eq (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (y : Site4D Nc) (ν : Fin 4) (z : Site4D Nf) : framedLine L U r (y, ν) z =
      axisHol (framedLink U (framesAt r y)) z ν L *
        between (framesAt r y) (framesAt r (shiftSite4D y ν)) (along z ν L) := by
  rw [axisHol_framed]
  change (r (y, z))⁻¹ * axisHol U z ν L * r (shiftSite4D y ν, along z ν L) =
    (r (y, z))⁻¹ * axisHol U z ν L * r (y, along z ν L) *
      ((r (y, along z ν L))⁻¹ * r (shiftSite4D y ν, along z ν L))
  group

theorem sum_overlap_le {ν : Fin 4} {a : Pt} (ha : a ∈ sites (overlap L ν)) :
    ((∑ μ, a μ : ℕ) : ℝ) ≤ 12 * L := by
  have h := sum_place_le (K := 3 * L) (fun i ↦ overlap_le i) ha
  have h2 : ∑ μ, a μ ≤ 12 * L := by omega
  exact_mod_cast h2

theorem line_end [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ, Nf μ = L * Nc μ) (y : Site4D Nc) (ν : Fin 4)
    (b : Pt) : along (pt (cubeBase L y) b : Site4D Nf) ν L =
      pt (cubeBase L (shiftSite4D y ν)) b := by
  rw [along_pt]
  exact (place_shift hNf y ν b).symm

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- The links of a line of the coarse link lie in the cube of its start. -/
theorem line_links (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) (ν : Fin 4) {b : Pt} (hb : b ∈ midBlock L) {j : ℕ} (hj : j < L) :
    ((along (pt (cubeBase L y) b) ν j, ν) : Link4D Nf) ∈ cubeLinks L y := by
  have h1 : along (pt (cubeBase L y) b : Site4D Nf) ν j = pt (cubeBase L y) (ahead b ν j) :=
    along_pt _ _ _ _
  have h2 := mem_midBlock.mp hb
  have h3 : ahead b ν j ν = b ν + j := Function.update_self _ _ _
  have h5 : ahead b ν j ∈ links (cubeBox L) ν := by
    refine mem_links.mpr ⟨mem_sites.mpr fun i ↦ ?_, ?_⟩
    · by_cases hi : i = ν
      · have h6 := h2 ν
        rw [hi, h3]
        change _ < 3 * L
        omega
      · have h6 := h2 i
        have h7 : ahead b ν j i = b i := Function.update_of_ne hi _ _
        rw [h7]
        change _ < 3 * L
        omega
    · have h6 := h2 ν
      rw [h3]
      change _ < 3 * L
      omega
  rw [h1]
  exact (mem_cubeLinks hL hNf h4 y (mem_links.mp h5).1).mpr h5

/-- The links of the common part of two cubes lie in both. -/
theorem overlap_links (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) {ν μ : Fin 4} {a : Pt} (ha : a ∈ links (overlap L ν) μ) :
    ((pt (cubeBase L (shiftSite4D y ν)) a, μ) : Link4D Nf) ∈ cubeLinks L y ∧
      ((pt (cubeBase L (shiftSite4D y ν)) a, μ) : Link4D Nf) ∈ cubeLinks L (shiftSite4D y ν) := by
  constructor
  · have h := ahead_mem_of_overlap ha
    rw [place_shift hNf y ν a]
    exact (mem_cubeLinks hL hNf h4 y (mem_links.mp h).1).mpr h
  · have h := mem_links_of_overlap ha
    exact (mem_cubeLinks hL hNf h4 _ (mem_links.mp h).1).mpr h

variable {U : Fin 3 → Link4D Nf → SU2Group} {r : Fin 3 → Site4D Nc × Site4D Nf → SU2Group}
  {y : Site4D Nc} {ν : Fin 4} {γ η : ℝ}

/-- The transition at the end of a line changes by at most the line and `L` links. -/
theorem ends_transit_end_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (hγ : ∀ e ∈ cubeLinks L y, linkEnds U r y e ≤ γ) {b : Pt} (hb : b ∈ midBlock L) :
    ends (fun s ↦ between (framesAt (r s) y) (framesAt (r s) (shiftSite4D y ν))
      (pt (cubeBase L (shiftSite4D y ν)) b)) ≤
        lineEnds L U r (y, ν) (pt (cubeBase L y) b) + L * γ := by
  have h1 := ends_le_mul_left
    (fun s ↦ axisHol (framedLink (U s) (framesAt (r s) y)) (pt (cubeBase L y) b) ν L)
    fun s ↦ between (framesAt (r s) y) (framesAt (r s) (shiftSite4D y ν))
      (pt (cubeBase L (shiftSite4D y ν)) b)
  have h2 : ends (fun s ↦
      axisHol (framedLink (U s) (framesAt (r s) y)) (pt (cubeBase L y) b) ν L) ≤ L * γ :=
    ends_axisHol_le L fun j hj ↦ hγ _ (line_links hL hNf h4 y ν hb hj)
  have h3 : (fun s ↦ axisHol (framedLink (U s) (framesAt (r s) y)) (pt (cubeBase L y) b) ν L *
      between (framesAt (r s) y) (framesAt (r s) (shiftSite4D y ν))
        (pt (cubeBase L (shiftSite4D y ν)) b)) =
          fun s ↦ framedLine L (U s) (r s) (y, ν) (pt (cubeBase L y) b) := funext fun s ↦ by
    rw [framedLine_eq, line_end hNf]
  rw [h3] at h1
  exact h1.trans (add_le_add le_rfl h2)

/-- The paths through the common part of the two cubes, in the frames of either site. -/
theorem ends_path_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (γ0 : 0 ≤ γ) (hγ : ∀ e ∈ cubeLinks L y, linkEnds U r y e ≤ γ)
    (hγ' : ∀ e ∈ cubeLinks L (shiftSite4D y ν), linkEnds U r (shiftSite4D y ν) e ≤ γ) {a : Pt}
    (ha : a ∈ sites (overlap L ν)) :
    ends (fun s ↦ fromCorner (framedLink (U s) (framesAt (r s) y))
      (cubeBase L (shiftSite4D y ν)) a) ≤ 12 * L * γ ∧
    ends (fun s ↦ fromCorner (framedLink (U s) (framesAt (r s) (shiftSite4D y ν)))
      (cubeBase L (shiftSite4D y ν)) a) ≤ 12 * L * γ := by
  have h1 := mul_le_mul_of_nonneg_right (sum_overlap_le ha) γ0
  constructor
  · exact (ends_fromCorner_le (U := fun s ↦ framedLink (U s) (framesAt (r s) y))
      (fun μ b hb ↦ hγ _ (overlap_links hL hNf h4 y hb).1) a ha).trans h1
  · exact (ends_fromCorner_le (U := fun s ↦ framedLink (U s) (framesAt (r s) (shiftSite4D y ν)))
      (fun μ b hb ↦ hγ' _ (overlap_links hL hNf h4 y hb).2) a ha).trans h1

/-- **THE TRANSITIONS BETWEEN TWO NEIGHBOURING CUBES.** At every place the cubes have in common the
transition changes by at most one line of the coarse link, whichever its start, and `49 L` times the
largest change of a framed link. -/
theorem ends_transit_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (γ0 : 0 ≤ γ) (hγ : ∀ e ∈ cubeLinks L y, linkEnds U r y e ≤ γ)
    (hγ' : ∀ e ∈ cubeLinks L (shiftSite4D y ν), linkEnds U r (shiftSite4D y ν) e ≤ γ) {a b : Pt}
    (ha : a ∈ sites (overlap L ν)) (hb : b ∈ midBlock L) :
    ends (fun s ↦ between (framesAt (r s) y) (framesAt (r s) (shiftSite4D y ν))
      (pt (cubeBase L (shiftSite4D y ν)) a)) ≤
        lineEnds L U r (y, ν) (pt (cubeBase L y) b) + 49 * L * γ := by
  have h1 := ends_transit_end_le (ν := ν) hL hNf h4 hγ hb
  have h2 := ends_path_le hL hNf h4 γ0 hγ hγ' ha
  have h3 := ends_path_le hL hNf h4 γ0 hγ hγ' (midBlock_subset_overlap L ν hb)
  have e : (fun s ↦ between (framesAt (r s) y) (framesAt (r s) (shiftSite4D y ν))
      (pt (cubeBase L (shiftSite4D y ν)) a)) = fun s ↦
        (fromCorner (framedLink (U s) (framesAt (r s) y)) (cubeBase L (shiftSite4D y ν)) a)⁻¹ *
          fromCorner (framedLink (U s) (framesAt (r s) y)) (cubeBase L (shiftSite4D y ν)) b *
            between (framesAt (r s) y) (framesAt (r s) (shiftSite4D y ν))
              (pt (cubeBase L (shiftSite4D y ν)) b) *
                ((fromCorner (framedLink (U s) (framesAt (r s) (shiftSite4D y ν)))
                  (cubeBase L (shiftSite4D y ν)) b)⁻¹ *
                    fromCorner (framedLink (U s) (framesAt (r s) (shiftSite4D y ν)))
                      (cubeBase L (shiftSite4D y ν)) a) :=
    funext fun s ↦ between_two (U s) _ _ _ a b
  rw [e]
  refine (ends_mul_three_le _ _ _).trans ?_
  have h5 := ends_inv_mul_le
    (fun s ↦ fromCorner (framedLink (U s) (framesAt (r s) y)) (cubeBase L (shiftSite4D y ν)) a)
    fun s ↦ fromCorner (framedLink (U s) (framesAt (r s) y)) (cubeBase L (shiftSite4D y ν)) b
  have h6 := ends_inv_mul_le
    (fun s ↦ fromCorner (framedLink (U s) (framesAt (r s) (shiftSite4D y ν)))
      (cubeBase L (shiftSite4D y ν)) b)
    fun s ↦ fromCorner (framedLink (U s) (framesAt (r s) (shiftSite4D y ν)))
      (cubeBase L (shiftSite4D y ν)) a
  linarith only [h1, h5, h6, h2.1, h2.2, h3.1, h3.2]

/-- **TWO LINES OF ONE COARSE LINK.** The one against the other changes by at most `50 L` times the
largest change of a framed link, and by the change of the first line times the distance of the
framed links from the unit. -/
theorem ends_two_lines_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (γ0 : 0 ≤ γ) (hγ : ∀ e ∈ cubeLinks L y, linkEnds U r y e ≤ γ)
    (hγ' : ∀ e ∈ cubeLinks L (shiftSite4D y ν), linkEnds U r (shiftSite4D y ν) e ≤ γ) (η0 : 0 ≤ η)
    (hη : ∀ e ∈ cubeLinks L y, ‖quat (framedLink (U 2) (framesAt (r 2) y) e) - 1‖ ≤ η) {b c : Pt}
    (hb : b ∈ midBlock L) (hc : c ∈ midBlock L) :
    ends (fun s ↦ (framedLine L (U s) (r s) (y, ν) (pt (cubeBase L y) c))⁻¹ *
      framedLine L (U s) (r s) (y, ν) (pt (cubeBase L y) b)) ≤
        50 * L * γ + 52 * L * η * (lineEnds L U r (y, ν) (pt (cubeBase L y) c) + L * γ) := by
  have b1 := midBlock_subset_overlap L ν hb
  have c1 := midBlock_subset_overlap L ν hc
  have hF := ends_path_le hL hNf h4 γ0 hγ hγ' b1
  have hF' := ends_path_le hL hNf h4 γ0 hγ hγ' c1
  have hT := ends_transit_end_le (ν := ν) hL hNf h4 hγ hc
  have hA : ∀ {b}, b ∈ midBlock L → ends (fun s ↦
      axisHol (framedLink (U s) (framesAt (r s) y)) (pt (cubeBase L y) b) ν L) ≤ L * γ := fun hb ↦
    ends_axisHol_le L fun j hj ↦ hγ _ (line_links hL hNf h4 y ν hb hj)
  have dA : ∀ {b}, b ∈ midBlock L →
      ‖quat (axisHol (framedLink (U 2) (framesAt (r 2) y)) (pt (cubeBase L y) b) ν L) - 1‖ ≤
        L * η := fun hb ↦
    dev_axisHol_le L fun j hj ↦ hη _ (line_links hL hNf h4 y ν hb hj)
  have dF : ∀ {b}, b ∈ sites (overlap L ν) →
      ‖quat (fromCorner (framedLink (U 2) (framesAt (r 2) y)) (cubeBase L (shiftSite4D y ν)) b) -
        1‖ ≤ 12 * L * η := fun {b} hb ↦
    (dev_fromCorner_le (fun μ a ha ↦ hη _ (overlap_links hL hNf h4 y ha).1) hb).trans
      (mul_le_mul_of_nonneg_right (sum_overlap_le hb) η0)
  obtain ⟨A, eA⟩ : ∃ A : Fin 3 → Pt → SU2Group, ∀ s b, A s b =
    axisHol (framedLink (U s) (framesAt (r s) y)) (pt (cubeBase L y) b) ν L := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨F, eF⟩ : ∃ F : Fin 3 → Pt → SU2Group, ∀ s b, F s b =
    fromCorner (framedLink (U s) (framesAt (r s) y)) (cubeBase L (shiftSite4D y ν)) b :=
      ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨F', eF'⟩ : ∃ F' : Fin 3 → Pt → SU2Group, ∀ s b, F' s b =
    fromCorner (framedLink (U s) (framesAt (r s) (shiftSite4D y ν)))
      (cubeBase L (shiftSite4D y ν)) b := ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨T, eT⟩ : ∃ T : Fin 3 → Pt → SU2Group, ∀ s b, T s b =
    between (framesAt (r s) y) (framesAt (r s) (shiftSite4D y ν))
      (pt (cubeBase L (shiftSite4D y ν)) b) := ⟨_, fun _ _ ↦ rfl⟩
  have eW : ∀ s b, framedLine L (U s) (r s) (y, ν) (pt (cubeBase L y) b) = A s b * T s b :=
    fun s b ↦ by rw [framedLine_eq, line_end hNf, eA, eT]
  have e2 : ∀ s, T s b = (F s b)⁻¹ * F s c * T s c * ((F' s c)⁻¹ * F' s b) := fun s ↦ by
    rw [eT, eT, eF, eF, eF', eF']
    exact between_two (U s) _ _ _ b c
  simp only [← eA, ← eF, ← eF', ← eT] at hF hF' hT hA dA dF
  have e3 : (fun s ↦ (framedLine L (U s) (r s) (y, ν) (pt (cubeBase L y) c))⁻¹ *
      framedLine L (U s) (r s) (y, ν) (pt (cubeBase L y) b)) = fun s ↦
        (T s c)⁻¹ * ((A s c)⁻¹ * A s b * ((F s b)⁻¹ * F s c)) * ((T s c)⁻¹)⁻¹ *
          ((F' s c)⁻¹ * F' s b) := funext fun s ↦ by
    rw [eW, eW, e2 s]
    group
  rw [e3]
  have h1 := ends_conj_le (fun s ↦ (T s c)⁻¹) fun s ↦ (A s c)⁻¹ * A s b * ((F s b)⁻¹ * F s c)
  have h2 : ends (fun s ↦ (T s c)⁻¹) = ends fun s ↦ T s c := ends_inv _
  have h3 : ends (fun s ↦ (A s c)⁻¹ * A s b * ((F s b)⁻¹ * F s c)) ≤ 26 * L * γ := by
    have h5 := ends_mul_le (fun s ↦ (A s c)⁻¹ * A s b) fun s ↦ (F s b)⁻¹ * F s c
    have h6 := ends_inv_mul_le (fun s ↦ A s c) fun s ↦ A s b
    have h7 := ends_inv_mul_le (fun s ↦ F s b) fun s ↦ F s c
    linarith only [h5, h6, h7, hA hb, hA hc, hF.1, hF'.1]
  have h5 : ‖quat ((A 2 c)⁻¹ * A 2 b * ((F 2 b)⁻¹ * F 2 c)) - 1‖ ≤ 26 * L * η := by
    have h6 := dev_mul_le ((A 2 c)⁻¹ * A 2 b) ((F 2 b)⁻¹ * F 2 c)
    have h7 := dev_mul_le (A 2 c)⁻¹ (A 2 b)
    have h8 := dev_mul_le (F 2 b)⁻¹ (F 2 c)
    rw [dev_inv] at h7 h8
    linarith only [h6, h7, h8, dA hb, dA hc, dF b1, dF c1]
  have h6 : ends (fun s ↦ (F' s c)⁻¹ * F' s b) ≤ 24 * L * γ := by
    have h7 := ends_inv_mul_le (fun s ↦ F' s c) fun s ↦ F' s b
    linarith only [h7, hF.2, hF'.2]
  have h7 := ends_mul_le (fun s ↦ (T s c)⁻¹ * ((A s c)⁻¹ * A s b * ((F s b)⁻¹ * F s c)) *
    ((T s c)⁻¹)⁻¹) fun s ↦ (F' s c)⁻¹ * F' s b
  have h8 : 2 * ‖quat ((A 2 c)⁻¹ * A 2 b * ((F 2 b)⁻¹ * F 2 c)) - 1‖ * ends (fun s ↦ (T s c)⁻¹) ≤
      2 * (26 * L * η) * (lineEnds L U r (y, ν) (pt (cubeBase L y) c) + L * γ) := by
    rw [h2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h5 two_pos.le) hT (ends_nonneg _) (by positivity)
  linarith only [h1, h3, h6, h7, h8]

end Neighbours

/-! ## 4. The frames at one fine site, and the links -/

section Cells

theorem norm_passage_sub (a a' b b' : SU2Group) :
    ‖quat (b * b'⁻¹) - quat (a * a'⁻¹)‖ = ‖quat (a⁻¹ * b) - quat (a'⁻¹ * b')‖ := by
  have e : quat (b * b'⁻¹) - quat (a * a'⁻¹) =
      quat a * (quat (a⁻¹ * b) - quat (a'⁻¹ * b')) * quat b'⁻¹ := by
    have e1 : b * b'⁻¹ = a * (a⁻¹ * b) * b'⁻¹ := by group
    have e2 : a * a'⁻¹ = a * (a'⁻¹ * b') * b'⁻¹ := by group
    rw [e1, e2, quat_mul, quat_mul, quat_mul _ b'⁻¹, quat_mul a (a'⁻¹ * b'), mul_sub, sub_mul]
  rw [e, norm_mul, norm_mul, norm_quat, norm_quat, one_mul, mul_one]

theorem ends_eq_dev (g : Fin 3 → SU2Group) : ends g = ‖quat (g 0 * (g 2)⁻¹) - 1‖ := by
  have e : quat (g 0 * (g 2)⁻¹) - 1 = (quat (g 0) - quat (g 2)) * quat (g 2)⁻¹ := by
    rw [sub_mul, ← quat_mul, ← quat_mul, mul_inv_cancel, quat_one]
  rw [e, norm_mul, norm_quat, mul_one]
  rfl

variable {Nf Nc : Fin 4 → ℕ} {L : ℕ} {U : Fin 3 → Link4D Nf → SU2Group}
  {r : Fin 3 → Site4D Nc × Site4D Nf → SU2Group}

/-- **THE FRAMES OF ALL COARSE SITES AT ONE FINE SITE.** If every transition there changes by at
most `T`, the changes of any two of the frames are within `16 T`. -/
theorem ends_frames_le {z : Site4D Nf} {T : ℝ} (T0 : 0 ≤ T)
    (h : ∀ y ν, NearBlock L y z → NearBlock L (shiftSite4D y ν) z →
      ends (fun s ↦ between (framesAt (r s) y) (framesAt (r s) (shiftSite4D y ν)) z) ≤ T)
    {y y' : Site4D Nc} (hy : NearBlock L y z) (hy' : NearBlock L y' z) :
    ends (fun s ↦ r s (y, z)) ≤ ends (fun s ↦ r s (y', z)) + 16 * T := by
  have h1 := spread_of_steps (f := fun y ↦ passage (r 0) (r 2) (y, z)) (z := z) (t := T)
    (fun y ν h2 h3 ↦ by
      have h5 : ‖passage (r 0) (r 2) (shiftSite4D y ν, z) - passage (r 0) (r 2) (y, z)‖ =
          ends fun s ↦ between (framesAt (r s) y) (framesAt (r s) (shiftSite4D y ν)) z :=
        norm_passage_sub _ _ _ _
      rw [h5]
      exact h y ν h2 h3) T0 y y' hy hy'
  have h2 : ends (fun s ↦ r s (y, z)) = ‖passage (r 0) (r 2) (y, z) - 1‖ := ends_eq_dev _
  have h3 : ends (fun s ↦ r s (y', z)) = ‖passage (r 0) (r 2) (y', z) - 1‖ := ends_eq_dev _
  have h5 := norm_sub_le_norm_sub_add_norm_sub (passage (r 0) (r 2) (y, z))
    (passage (r 0) (r 2) (y', z)) 1
  rw [h2, h3]
  linarith

variable [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {y : Site4D Nc} {γ ω o : ℝ}

/-- **ALL CELLS OF A COARSE SITE.** The frames and the links in the cube of `y` change by at most
the frames that are held at the fine sites, one line of every coarse link near `y`, and `L` times
the largest change of a framed link near `y`. -/
theorem cells_near (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ) (γ0 : 0 ≤ γ)
    (ω0 : 0 ≤ ω) (hγ : ∀ y', Within 2 y y' → ∀ e ∈ cubeLinks L y', linkEnds U r y' e ≤ γ)
    (hω : ∀ y' ν, Within 2 y y' → Within 2 y (shiftSite4D y' ν) →
      ∃ b ∈ midBlock L, lineEnds L U r (y', ν) (pt (cubeBase L y') b) ≤ ω)
    (ho : ∀ z, NearBlock L y z → ∃ y', NearBlock L y' z ∧ ends (fun s ↦ r s (y', z)) ≤ o) :
    (∀ z, NearBlock L y z → ends (fun s ↦ r s (y, z)) ≤ o + 16 * (ω + 49 * L * γ)) ∧
      ∀ e ∈ cubeLinks L y, ends (fun s ↦ U s e) ≤ 2 * (o + 16 * (ω + 49 * L * γ)) + γ := by
  classical
  have h1 : ∀ z, NearBlock L y z → ends (fun s ↦ r s (y, z)) ≤ o + 16 * (ω + 49 * L * γ) := by
    intro z hz
    obtain ⟨y', hy', h2⟩ := ho z hz
    refine (ends_frames_le (T := ω + 49 * L * γ) (by positivity) (fun y₁ ν n1 n2 ↦ ?_) hz
      hy').trans (add_le_add h2 le_rfl)
    have w1 := within_of_near hz n1
    have w2 := within_of_near hz n2
    obtain ⟨a, ha, rfl⟩ := exists_overlap hL hNf h4 n1 n2
    obtain ⟨b, hb, h3⟩ := hω y₁ ν w1 w2
    exact (ends_transit_le hL hNf h4 γ0 (hγ y₁ w1) (hγ _ w2) ha hb).trans
      (add_le_add h3 le_rfl)
  refine ⟨h1, fun e he ↦ ?_⟩
  have h2 : NearBlock L y e.1 ∧ NearBlock L y (shiftSite4D e.1 e.2) := (Finset.mem_filter.mp he).2
  have e1 : (fun s ↦ U s e) = fun s ↦ r s (y, e.1) * framedLink (U s) (framesAt (r s) y) e *
      (r s (y, shiftSite4D e.1 e.2))⁻¹ := funext fun s ↦ by
    change U s e = r s (y, e.1) * ((r s (y, e.1))⁻¹ * U s e * r s (y, shiftSite4D e.1 e.2)) *
      (r s (y, shiftSite4D e.1 e.2))⁻¹
    group
  have h3 := ends_mul_three_le (fun s ↦ r s (y, e.1))
    (fun s ↦ framedLink (U s) (framesAt (r s) y) e) fun s ↦ (r s (y, shiftSite4D e.1 e.2))⁻¹
  have h5 : ends (fun s ↦ (r s (y, shiftSite4D e.1 e.2))⁻¹) =
      ends fun s ↦ r s (y, shiftSite4D e.1 e.2) := ends_inv _
  have h6 : ends (fun s ↦ framedLink (U s) (framesAt (r s) y) e) ≤ γ :=
    hγ y (within_of_near h2.1 h2.1) e he
  rw [e1]
  linarith only [h3, h5, h6, h1 _ h2.1, h1 _ h2.2]

end Cells

end

end Aperanton.TheCellsOfABlockStepArePaidByTheirFramedLinksLinesAndOwnFramesOverThreeFields4D
