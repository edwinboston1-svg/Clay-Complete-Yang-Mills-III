/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LargestVarianceOfTheCopiesOfAFunctionOfATileInTheCovarianceFormOfTheSliceOfSU24D
import Aperanton.BoundOfAWalkOfSU2InTheCharacterOfEverySpinAndTheSecondMomentOfAWalk4D

/-!
# The copies of a walk of the closed tile of the slice are the walks of its mirror images

Namespace `Aperanton.CopiesOfAWalkOfTheClosedTileOfTheSliceAreTheWalksOfItsMirrorImages4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

The member of the group along a walk of the slice, `walkVal` with `dirVal` (root 2016); the
configuration of the slice read from a tile, `tilePull3`, `tileSite3`, `closedTileLink3` (the
module `LargestVarianceOfTheCopiesOfAFunctionOfTheClosedTileUnderTheLawOfTheSlice4D`); the bound
`covW_tile_combination_le` for the covariance form `covW` of the slice of SU(2) (the module
`LargestVarianceOfTheCopiesOfAFunctionOfATileInTheCovarianceFormOfTheSliceOfSU24D`).

## What it proves

1. `pullStep3`, `walkVal_tilePull3`: the member along a walk `g` on the configuration read from
   the tile `t` is the member along the walk `g.map (pullStep3 L t)` on the configuration: each
   step is moved to the tile, and reversed where the tile is mirrored on the axis of its link.
2. `walkVal_congr`: a walk reads the configuration on its own links only.
3. `covW_walk_copies_le`: THE FUNCTIONS OF THE MIRROR IMAGES OF A WALK OF THE CLOSED TILE: THE SUM
   HAS THE LARGEST VARIANCE FOR ONE TILE. On a slice `M a = m3 a * L` with every `m3 a` even, for
   a walk `g` with its links in the closed tile, a continuous `φ` on SU(2), all numbers `ρ t` and
   every `β`:
   `covW β (∑ t, ρ t * φ (walkVal (g.map (pullStep3 L t)) ·)) (the same) ≤
   (∑ t, ρ t ^ 2) * ((number of tiles)⁻¹ * covW β (∑ t, φ (walkVal (g.map (pullStep3 L t)) ·))
   (the same))`.

## The row

Roots 2356 to 2405 bound the covariances of the characters of two walks of the slice pair by
pair. Statement 3 is a bound for all the mirror images of one walk at once: the matrix of the
covariances of `φ` of the images of a walk under the mirrors of the tiles has its largest
eigenvalue at the constant numbers, where it is the variance for one tile of the sum.

## The constants

`(number of tiles)⁻¹`, the tiles of the slice.

## The controls

For the numbers `ρ t = 1` the two sides of statement 3 are equal. The function `φ` need not be
a class function: statement 1 is an equality of members of the group.

## The field it works towards

The rest of the layer at the second rung of SU(2) (`hrest` of root 2405, premise 1 of the
end theorem of root 1594): the sums over the pairs of the walks of six and more links.

## The proofs

Statement 1: one step at a time; the value of a reversed link is the inverse, and the inverse
in a direction is the member in the other direction. Statement 3: `covW_tile_combination_le` for
the function `φ` of the member along the walk, which is continuous and reads the links of the
closed tile only, and statement 1.
-/

open Function MeasureTheory
open Aperanton.LatticeGaugeModel4D
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (dirVal walkVal walkVal_cons continuous_walkVal)
open Aperanton.PairsOfFourLinkWalksAtTheSecondWindow4D (covW)
open Aperanton.LargestVarianceOfTheCopiesOfAFunctionOfTheClosedTileUnderTheLawOfTheSlice4D
open Aperanton.LargestVarianceOfTheCopiesOfAFunctionOfATileInTheCovarianceFormOfTheSliceOfSU24D

namespace Aperanton.CopiesOfAWalkOfTheClosedTileOfTheSliceAreTheWalksOfItsMirrorImages4D

noncomputable section

/-! ## Section 1. A walk on the configuration read from a tile -/

section Walks

variable {G : Type*} [Group G] {m3 Ms : Fin 3 → ℕ}

/-- The step of a walk that the tile `t` reads at a step of the base tile: the link of the tile,
reversed where the tile is mirrored on the axis of the link. -/
def pullStep3 (L : ℕ) (t : ∀ a, ZMod (m3 a)) (x : Link3D Ms × Bool) : Link3D Ms × Bool :=
  if (t x.1.2).val % 2 = 1 then
    ((update (tileSite3 L t x.1.1) x.1.2 (tileSite3 L t x.1.1 x.1.2 - 1), x.1.2), !x.2)
  else ((tileSite3 L t x.1.1, x.1.2), x.2)

/-- The inverse in a direction is the member in the other direction. -/
theorem dirVal_inv (b : Bool) (u : G) : dirVal b u⁻¹ = dirVal (!b) u := by
  cases b
  · rfl
  · exact inv_inv u

/-- The value of a step of a walk on the configuration read from a tile. -/
theorem dirVal_tilePull3 (L : ℕ) (t : ∀ a, ZMod (m3 a)) (V : Link3D Ms → G)
    (x : Link3D Ms × Bool) :
    dirVal x.2 (tilePull3 L t V x.1) =
      dirVal (pullStep3 L t x).2 (V (pullStep3 L t x).1) := by
  obtain ⟨⟨y, a⟩, b⟩ := x
  by_cases hp : (t a).val % 2 = 1
  · have e1 : tilePull3 L t V (y, a) =
        (V (update (tileSite3 L t y) a (tileSite3 L t y a - 1), a))⁻¹ := ite_eq_left hp
    have e2 : pullStep3 L t ((y, a), b) =
        ((update (tileSite3 L t y) a (tileSite3 L t y a - 1), a), !b) := ite_eq_left hp
    rw [e2]
    change dirVal b (tilePull3 L t V (y, a)) =
      dirVal (!b) (V (update (tileSite3 L t y) a (tileSite3 L t y a - 1), a))
    rw [e1, dirVal_inv]
  · have e1 : tilePull3 L t V (y, a) = V (tileSite3 L t y, a) := ite_eq_right hp
    have e2 : pullStep3 L t ((y, a), b) = ((tileSite3 L t y, a), b) := ite_eq_right hp
    rw [e2]
    change dirVal b (tilePull3 L t V (y, a)) = dirVal b (V (tileSite3 L t y, a))
    rw [e1]

/-- **THE WALK ON THE CONFIGURATION READ FROM A TILE** is the mirror image of the walk on the
configuration. -/
theorem walkVal_tilePull3 (L : ℕ) (t : ∀ a, ZMod (m3 a)) (g : List (Link3D Ms × Bool))
    (V : Link3D Ms → G) :
    walkVal g (tilePull3 L t V) = walkVal (g.map (pullStep3 L t)) V := by
  induction g with
  | nil => rfl
  | cons x g ih =>
      rw [List.map_cons, walkVal_cons, walkVal_cons, ih, dirVal_tilePull3]

/-- A walk whose links lie in a set reads the configuration on that set only. -/
theorem walkVal_congr {P : Link3D Ms → Prop} (g : List (Link3D Ms × Bool))
    (hg : ∀ x ∈ g, P x.1) {V W : Link3D Ms → G} (h : ∀ e, P e → V e = W e) :
    walkVal g V = walkVal g W := by
  induction g with
  | nil => rfl
  | cons x g ih =>
      rw [walkVal_cons, walkVal_cons, h x.1 (hg x (List.mem_cons.mpr (Or.inl rfl))),
        ih fun y hy ↦ hg y (List.mem_cons.mpr (Or.inr hy))]

end Walks

/-! ## Section 2. The mirror images of a walk of the closed tile of the slice of SU(2) -/

section SU2

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **THE FUNCTIONS OF THE MIRROR IMAGES OF A WALK OF THE CLOSED TILE: THE SUM HAS THE LARGEST
VARIANCE FOR ONE TILE.** -/
theorem covW_walk_copies_le {m3 n3 : Fin 3 → ℕ} [∀ a, NeZero (m3 a)] {L : ℕ}
    (hM : ∀ a, M a = m3 a * L) (hm3 : ∀ a, m3 a = 2 * n3 a) (β : ℝ)
    (g : List (Link3D M × Bool)) (hg : ∀ x ∈ g, closedTileLink3 L x.1)
    {φ : SU2Group → ℝ} (hφ : Continuous φ) (ρ : (∀ a : Fin 3, ZMod (m3 a)) → ℝ) :
    covW β (fun V ↦ ∑ t, ρ t * φ (walkVal (g.map (pullStep3 L t)) V))
        (fun V ↦ ∑ t, ρ t * φ (walkVal (g.map (pullStep3 L t)) V)) ≤
      (∑ t, ρ t ^ 2) * ((Fintype.card (∀ a : Fin 3, ZMod (m3 a)) : ℝ)⁻¹ *
        covW β
          (fun V ↦ ∑ t : (∀ a : Fin 3, ZMod (m3 a)), φ (walkVal (g.map (pullStep3 L t)) V))
          (fun V ↦ ∑ t : (∀ a : Fin 3, ZMod (m3 a)), φ (walkVal (g.map (pullStep3 L t)) V))) := by
  have h := covW_tile_combination_le hM hm3 β
    (F := fun V : Link3D M → SU2Group ↦ φ (walkVal g V))
    (hφ.comp (continuous_walkVal g))
    (fun V W hVW ↦ congrArg φ (walkVal_congr (P := closedTileLink3 L) g hg hVW)) ρ
  simp only [walkVal_tilePull3] at h
  exact h

end SU2

end

end Aperanton.CopiesOfAWalkOfTheClosedTileOfTheSliceAreTheWalksOfItsMirrorImages4D
