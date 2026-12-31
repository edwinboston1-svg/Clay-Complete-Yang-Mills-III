/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThreeChannelsReadFromTheTilesAndTheCouplingsOfTheAllTileTilt4D

/-!
# Signed products of cell fields from one periodic arrangement at the scale of each point

Namespace `Aperanton.SignedProductsFromPeriodicArrangements4D`.

## What it binds

Wilson's expectation `ymExpect4D` on the torus `Link4D N`, the closed tiles of a side `L` with the
map `tilePull` of the base tile onto each of them (root 2292), and the fields of cells with a sign
on every axis `IsCellChannel` with the copy `tileCell` of a cell in a tile (root 2311): the cube
field `plaqCubeCellField` is one of them.

## What it proves

1. `abs_ymExpect4D_tile_arrangement_le_prod`: THE CHESSBOARD OF CLOSED TILES FOR FUNCTIONS OF ANY
   SIGN. The size of the mean of a product of functions of the tiles is at most the product of the
   weights of their kinds, when the size of the mean of the constant arrangement of each kind is at
   most its weight to the power of the number of the tiles.
2. `foldCell`, `cellTile`, `tileCell_cellTile`, `foldCell_tileCell`: a cell is the copy, in its
   tile, of its place in the base tile; all copies of a cell in large tiles have one place in the
   smaller tiles.
3. `abs_ymExpect4D_prod_le_of_groups`: ONE SIDE OF THE TILES. The points of a product are cut into
   groups by the tiles of one side; the bound of the copies of each group in all tiles gives the
   bound of the product.
4. `abs_ymExpect4D_prod_le_of_levels`: THE CHESSBOARD WITH A SIDE OF THE TILES FOR EACH POINT. A
   family of points `x i` with levels `j i`, such that the tile of the side `b ^ j i` that holds
   `x i` holds no other point. For every compact group, every continuous class function `s` with
   `s u⁻¹ = s u` and every real coupling:

       |ymExpect4D (∏ i, O i (x i))| ≤ ∏ i, w i,

   where the weight of a point of a level `j i ≥ 1` is read from ONE PERIODIC ARRANGEMENT, the mean
   of the product of the copies of that point alone, one in each tile of the side `b ^ j i`
   (`ArrangementBound`), and the weight of a point of the level `0` is a bound of its field.
5. `readsCell_plaqCubeCellField`: the cube field at a cell reads the links of that closed cell.

## The row

`ymExpect4D_tile_arrangement_le_prod` (root 2292) is the chessboard of one side of the tiles for
functions `≥ 0`; `abs_ymExpect4D_prod_family_sub_mean_le` (root 2324) bounds a product of smeared
fields in different tiles of one side by the excess variances of the tiles. Here the functions have
any sign, each point has its own side of the tiles, and every number of points at any distances is
reduced to arrangements with one point in each tile.

## The constants

No constant enters: the bound is the product of the weights, with no factor of the number of the
points. For a constant field `c` with `|c| ≤ 1` the arrangement bound holds with `w = |c|` and both
sides are equal.

## The controls

At the level `0` for all points the statement is the bound of a product by the sizes of its factors.
With two points in one tile of a side `b ^ j i ≥ b` the hypothesis on the tiles fails for both, and
the group of the tile has two points: the arrangement of one point says nothing of the pair.

## The field it works towards

The product bound of the correlators of the rescaled cube field at every number of points
(`CorrelatorProductBound`), the first statement of the second premise of the end theorems.

## The proofs

Statement 1: the square of a mean is at most the product of two means, so at most the product of
their sizes, and the induction of the chessboard reads only that inequality. Statement 4: induction
over the sides, from the largest. In a tile of the side `b ^ (J + 1)` either one point has the level
`J + 1`, and it is alone; or all its points have smaller levels, and their copies in all tiles are
a family of the same kind with levels at most `J`: a copy has the same place in the smaller tiles,
and two copies in one small tile are the copies of one point in one large tile.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Function MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D
open Aperanton.TileInteriorsTranslatesAndTheSusceptibilityFormOfTheCalibratedChessboard4D
  (side_lt)
open Aperanton.ThreeChannelsReadFromTheTilesAndTheCouplingsOfTheAllTileTilt4D

namespace Aperanton.SignedProductsFromPeriodicArrangements4D

noncomputable section

/-! ## 1. One coordinate: the tile of a number and its place in the base tile -/

section OneCoordinate

/-- The place in `[0, L)` of the number `n` after the tile of `n` is folded onto the base tile. -/
def foldN (L n : ℕ) : ℕ := if n / L % 2 = 1 then L - 1 - n % L else n % L

/-- The number of the tile `t` that is folded onto the place `p`. -/
def cellN (L t p : ℕ) : ℕ := if t % 2 = 1 then t * L + (L - 1 - p) else t * L + p

theorem foldN_lt {L : ℕ} (hL : 0 < L) (n : ℕ) : foldN L n < L := by
  have h := Nat.mod_lt n hL
  unfold foldN
  split_ifs <;> omega

theorem cellN_foldN {L : ℕ} (hL : 0 < L) (n : ℕ) : cellN L (n / L) (foldN L n) = n := by
  have h := Nat.mod_lt n hL
  have h' := Nat.div_add_mod' n L
  unfold cellN foldN
  split_ifs <;> omega

theorem cellN_div {L t p : ℕ} (hp : p < L) : cellN L t p / L = t := by
  have hL : 0 < L := (Nat.zero_le p).trans_lt hp
  unfold cellN
  split_ifs
  · rw [mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt (by omega), add_zero]
  · rw [mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt hp, add_zero]

theorem cellN_lt {L t p m : ℕ} (hp : p < L) (ht : t < m) : cellN L t p < m * L := by
  have h : t * L + L ≤ m * L :=
    calc t * L + L = (t + 1) * L := by ring
      _ ≤ m * L := Nat.mul_le_mul_right L ht
  unfold cellN
  split_ifs <;> omega

/-- The number of the tile `t` folded onto the place `p`, seen in the smaller tiles of the side
    `ℓ`: it is the sum of a multiple of `ℓ` and of a remainder. -/
theorem cellN_split {c ℓ t p : ℕ} (hℓ : 0 < ℓ) (hp : p < ℓ * c) :
    cellN (ℓ * c) t p = if t % 2 = 1 then ℓ * (t * c + (c - 1 - p / ℓ)) + (ℓ - 1 - p % ℓ)
      else ℓ * (t * c + p / ℓ) + p % ℓ := by
  have h1 : p / ℓ < c := Nat.div_lt_of_lt_mul hp
  have h2 := Nat.div_add_mod p ℓ
  have h3 := Nat.mod_lt p hℓ
  unfold cellN
  split_ifs
  · obtain ⟨d, hd⟩ : ∃ d, d = c - 1 - p / ℓ := ⟨_, rfl⟩
    have hc : c = p / ℓ + 1 + d := by omega
    have e1 : ℓ * c = ℓ * (p / ℓ) + ℓ + ℓ * d := by
      conv_lhs => rw [hc]
      ring
    have e2 : ℓ * (t * c + d) = t * (ℓ * c) + ℓ * d := by ring
    rw [← hd, e2]
    omega
  · have e : ℓ * (t * c + p / ℓ) = t * (ℓ * c) + ℓ * (p / ℓ) := by ring
    rw [e]
    omega

theorem cellN_div_of_dvd {c ℓ t p : ℕ} (hℓ : 0 < ℓ) (hp : p < ℓ * c) :
    cellN (ℓ * c) t p / ℓ =
      if t % 2 = 1 then t * c + (c - 1 - p / ℓ) else t * c + p / ℓ := by
  rw [cellN_split hℓ hp]
  split_ifs
  · rw [Nat.mul_add_div hℓ, Nat.div_eq_of_lt (show ℓ - 1 - p % ℓ < ℓ by omega), add_zero]
  · rw [Nat.mul_add_div hℓ, Nat.div_eq_of_lt (Nat.mod_lt p hℓ), add_zero]

theorem cellN_mod_of_dvd {c ℓ t p : ℕ} (hℓ : 0 < ℓ) (hp : p < ℓ * c) :
    cellN (ℓ * c) t p % ℓ = if t % 2 = 1 then ℓ - 1 - p % ℓ else p % ℓ := by
  rw [cellN_split hℓ hp]
  split_ifs
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mul_add_mod, Nat.mod_mod]

/-- **THE FOLDING ONTO A SMALL TILE FORGETS THE FOLDING ONTO A LARGE ONE.** -/
theorem foldN_cellN {ℓ L t p : ℕ} (hd : ℓ ∣ L) (hp : p < L) :
    foldN ℓ (cellN L t p) = foldN ℓ p := by
  obtain ⟨c, rfl⟩ := hd
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, zero_mul] at hp
    exact Nat.not_lt_zero p hp
  have h1 : p / ℓ < c := Nat.div_lt_of_lt_mul hp
  have h3 := Nat.mod_lt p hℓ
  unfold foldN
  rw [cellN_div_of_dvd hℓ hp, cellN_mod_of_dvd hℓ hp]
  by_cases ht : t % 2 = 1
  · obtain ⟨k, hk⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
    have e : t * c = 2 * (k * c) + c := by
      rw [hk]
      ring
    rw [ite_eq_left ht, ite_eq_left ht, e]
    split_ifs <;> omega
  · obtain ⟨k, hk⟩ : ∃ k, t = 2 * k := ⟨t / 2, by omega⟩
    have e : t * c = 2 * (k * c) := by
      rw [hk]
      ring
    rw [ite_eq_right ht, ite_eq_right ht, e]
    split_ifs <;> omega

theorem foldN_foldN {ℓ L : ℕ} (hd : ℓ ∣ L) (hL : 0 < L) (n : ℕ) :
    foldN ℓ (foldN L n) = foldN ℓ n :=
  (foldN_cellN hd (foldN_lt hL n)).symm.trans (congrArg (foldN ℓ) (cellN_foldN hL n))

/-- Two numbers of large tiles in one small tile are of one large tile, and their places are in one
    small tile. -/
theorem eq_of_cellN_div_eq {ℓ L t t' p p' : ℕ} (hd : ℓ ∣ L) (hp : p < L) (hp' : p' < L)
    (h : cellN L t p / ℓ = cellN L t' p' / ℓ) : t = t' ∧ p / ℓ = p' / ℓ := by
  obtain ⟨c, rfl⟩ := hd
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hp
    exact Nat.not_lt_zero p hp
  have h1 : p / ℓ < c := Nat.div_lt_of_lt_mul hp
  have h1' : p' / ℓ < c := Nat.div_lt_of_lt_mul hp'
  have ht : t = t' :=
    calc t = cellN (ℓ * c) t p / ℓ / c := by rw [Nat.div_div_eq_div_mul, cellN_div hp]
      _ = cellN (ℓ * c) t' p' / ℓ / c := by rw [h]
      _ = t' := by rw [Nat.div_div_eq_div_mul, cellN_div hp']
  subst ht
  refine ⟨rfl, ?_⟩
  rw [cellN_div_of_dvd hℓ hp, cellN_div_of_dvd hℓ hp'] at h
  split_ifs at h <;> omega

/-- Two numbers of one large tile whose places are in one small tile are in one small tile. -/
theorem div_eq_of_foldN_div_eq {ℓ L n n' : ℕ} (hd : ℓ ∣ L) (hL : 0 < L) (h : n / L = n' / L)
    (h' : foldN L n / ℓ = foldN L n' / ℓ) : n / ℓ = n' / ℓ := by
  obtain ⟨c, rfl⟩ := hd
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hL
    exact Nat.not_lt_zero 0 hL
  have e1 := cellN_div_of_dvd (t := n / (ℓ * c)) hℓ (foldN_lt hL n)
  have e2 := cellN_div_of_dvd (t := n' / (ℓ * c)) hℓ (foldN_lt hL n')
  rw [cellN_foldN hL] at e1 e2
  rw [e1, e2, h, h']

end OneCoordinate

/-! ## 2. The tile of a cell of the torus and its place in the base tile -/

section Cells

variable {N : Fin 4 → ℕ}

/-- The number of the tiles of the side `L` on the axis `κ`, for a side that divides the side of
    the torus. -/
def tileCount (N : Fin 4 → ℕ) (L : ℕ) (κ : Fin 4) : ℕ := (N κ - 1) / L + 1

instance instNeZeroTileCount (N : Fin 4 → ℕ) (L : ℕ) (κ : Fin 4) : NeZero (tileCount N L κ) :=
  ⟨Nat.succ_ne_zero _⟩

/-- The tiles of the side `L` of the torus. -/
abbrev Tiles (N : Fin 4 → ℕ) (L : ℕ) : Type := ∀ κ, ZMod (tileCount N L κ)

theorem tileCount_mul {L : ℕ} {κ : Fin 4} (hN : 0 < N κ) (h : L ∣ N κ) :
    N κ = tileCount N L κ * L := by
  obtain ⟨q, hq⟩ := h
  have hL : 0 < L := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hq
    omega
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by
    have hq0 : q ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hq
      omega
    omega⟩
  have e0 : L * (r + 1) = L * r + L := by ring
  have e : N κ - 1 = L * r + (L - 1) := by omega
  unfold tileCount
  rw [e, Nat.mul_add_div hL, Nat.div_eq_of_lt (by omega), add_zero, hq, mul_comm]

/-- The tile of the side `L` that holds the cell `x`. -/
def cellTile (L : ℕ) (x : Site4D N) : Tiles N L :=
  fun κ ↦ (((x κ).val / L : ℕ) : ZMod (tileCount N L κ))

/-- The place of the cell `x` in the base tile after its tile is folded onto the base tile. -/
def foldCell (L : ℕ) (x : Site4D N) : Site4D N :=
  fun κ ↦ ((foldN L (x κ).val : ℕ) : ZMod (N κ))

variable [∀ μ, NeZero (N μ)]

theorem cellTile_val {L : ℕ} (h : ∀ κ, L ∣ N κ) (x : Site4D N) (κ : Fin 4) :
    (cellTile L x κ).val = (x κ).val / L := by
  refine ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul ((ZMod.val_lt (x κ)).trans_eq ?_))
  exact (tileCount_mul (NeZero.pos (N κ)) (h κ)).trans (mul_comm _ _)

theorem foldCell_val {L : ℕ} (hL : 0 < L) (h : ∀ κ, L ∣ N κ) (x : Site4D N) (κ : Fin 4) :
    (foldCell L x κ).val = foldN L (x κ).val :=
  ZMod.val_natCast_of_lt
    ((foldN_lt hL _).trans_le (Nat.le_of_dvd (NeZero.pos (N κ)) (h κ)))

theorem foldCell_lt {L : ℕ} (hL : 0 < L) (h : ∀ κ, L ∣ N κ) (x : Site4D N) (κ : Fin 4) :
    (foldCell L x κ).val < L := by
  rw [foldCell_val hL h]
  exact foldN_lt hL _

theorem tileCell_apply {L : ℕ} (t : Tiles N L) {p : Site4D N} {κ : Fin 4}
    (hp : (p κ).val < L) :
    tileCell L t p κ = ((cellN L (t κ).val (p κ).val : ℕ) : ZMod (N κ)) := by
  unfold cellN
  by_cases h : (t κ).val % 2 = 1
  · rw [tileCell_odd h, ite_eq_left h, tileOff, Nat.cast_add, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
    ring
  · rw [tileCell_even h, ite_eq_right h, tileOff, Nat.cast_add, ZMod.natCast_zmod_val]

theorem tileCell_val {L : ℕ} (h : ∀ κ, L ∣ N κ) (t : Tiles N L) {p : Site4D N} {κ : Fin 4}
    (hp : (p κ).val < L) :
    (tileCell L t p κ).val = cellN L (t κ).val (p κ).val := by
  rw [tileCell_apply t hp]
  exact ZMod.val_natCast_of_lt ((cellN_lt hp (ZMod.val_lt (t κ))).trans_eq
    (tileCount_mul (NeZero.pos (N κ)) (h κ)).symm)

/-- A cell is the cell of its tile at its place. -/
theorem tileCell_cellTile {L : ℕ} (hL : 0 < L) (h : ∀ κ, L ∣ N κ) (x : Site4D N) :
    tileCell L (cellTile L x) (foldCell L x) = x := by
  funext κ
  rw [tileCell_apply _ (foldCell_lt hL h x κ), cellTile_val h, foldCell_val hL h,
    cellN_foldN hL, ZMod.natCast_zmod_val]

/-- **THE COPIES OF A CELL IN THE LARGE TILES HAVE ONE PLACE IN THE SMALL TILES.** -/
theorem foldCell_tileCell {ℓ L : ℕ} (hd : ℓ ∣ L) (h : ∀ κ, L ∣ N κ) (t : Tiles N L)
    {p : Site4D N} (hp : ∀ κ, (p κ).val < L) :
    foldCell ℓ (tileCell L t p) = foldCell ℓ p := by
  funext κ
  unfold foldCell
  rw [tileCell_val h t (hp κ), foldN_cellN hd (hp κ)]

theorem foldCell_foldCell {ℓ L : ℕ} (hd : ℓ ∣ L) (hL : 0 < L) (h : ∀ κ, L ∣ N κ)
    (x : Site4D N) : foldCell ℓ (foldCell L x) = foldCell ℓ x := by
  funext κ
  change ((foldN ℓ (foldCell L x κ).val : ℕ) : ZMod (N κ)) = ((foldN ℓ (x κ).val : ℕ) : ZMod (N κ))
  rw [foldCell_val hL h, foldN_foldN hd hL]

end Cells

/-! ## 3. Fields that read their cell -/

section Reads

variable {G : Type*} {N : Fin 4 → ℕ}

/-- A link of the closed unit cube at the site `x`. -/
def cellLink (x : Site4D N) (e : Link4D N) : Prop :=
  (∀ κ, e.1 κ = x κ ∨ e.1 κ = x κ + 1) ∧ e.1 e.2 = x e.2

/-- A field of cells whose value at a cell depends on the links of that closed cell alone. -/
def ReadsCell (O : Site4D N → (Link4D N → G) → ℝ) : Prop :=
  ∀ (x : Site4D N) (U V : Link4D N → G), (∀ e, cellLink x e → U e = V e) → O x U = O x V

theorem closedTileLink_of_cellLink [∀ μ, NeZero (N μ)] {L : ℕ} (hLN : ∀ κ, L < N κ)
    {p : Site4D N} (hp : ∀ κ, (p κ).val < L) {e : Link4D N} (he : cellLink p e) :
    closedTileLink L e := by
  obtain ⟨h1, h2⟩ := he
  refine ⟨fun κ ↦ ?_, ?_⟩
  · rcases h1 κ with h | h
    · rw [h]
      exact (hp κ).le
    · have e1 : p κ + 1 = (((p κ).val + 1 : ℕ) : ZMod (N κ)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [h, e1, ZMod.val_natCast_of_lt ((Nat.succ_le_of_lt (hp κ)).trans_lt (hLN κ))]
      exact hp κ
  · rw [h2]
    exact hp _

/-- **THE CUBE FIELD READS ITS CELL.** -/
theorem readsCell_plaqCubeCellField [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) : ReadsCell (plaqCubeCellField s : Site4D N → (Link4D N → G) → ℝ) := by
  intro x U V h
  unfold plaqCubeCellField
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  congr 1
  rcases f with ⟨⟨ε, ⟨⟨a, b⟩, hab⟩⟩, ha, hb⟩
  have hc : ∀ κ, cubeShiftSite x ε κ = x κ ∨ cubeShiftSite x ε κ = x κ + 1 := fun κ ↦ by
    rw [cubeShiftSite_apply]
    by_cases hε : ε κ = true
    · exact Or.inr (by rw [ite_eq_left hε])
    · exact Or.inl (by rw [ite_eq_right hε, add_zero])
  have h0 : ∀ κ, ε κ = false → cubeShiftSite x ε κ = x κ := fun κ hκ ↦ by
    rw [cubeShiftSite_apply, hκ, ite_eq_right Bool.false_ne_true, add_zero]
  have h1 : ∀ c, ε c = false → cellLink x (cubeShiftSite x ε, c) := fun c hc0 ↦
    ⟨hc, h0 c hc0⟩
  have h2 : ∀ c c', ε c = false → ε c' = false → c' ≠ c →
      cellLink x (shiftSite4D (cubeShiftSite x ε) c, c') := fun c c' hc0 hc0' hne ↦ by
    refine ⟨fun κ ↦ ?_, ?_⟩
    · change update (cubeShiftSite x ε) c (cubeShiftSite x ε c + 1) κ = x κ ∨
        update (cubeShiftSite x ε) c (cubeShiftSite x ε c + 1) κ = x κ + 1
      by_cases hκ : κ = c
      · subst hκ
        exact Or.inr (by rw [update_self, h0 κ hc0])
      · rw [update_of_ne hκ]
        exact hc κ
    · change update (cubeShiftSite x ε) c (cubeShiftSite x ε c + 1) c' = x c'
      rw [update_of_ne hne, h0 c' hc0']
  have hab' : a ≠ b := ne_of_lt hab
  simp only [plaquetteHolonomy4D]
  rw [h _ (h1 a ha), h _ (h2 a b ha hb hab'.symm), h _ (h2 b a hb ha hab'), h _ (h1 b hb)]

/-- The product of the field `O` over the copies of the cell `p` of the base tile in all tiles of
    the side `L`: one point in each tile. -/
def arrangement (O : Site4D N → (Link4D N → G) → ℝ) (L : ℕ) (p : Site4D N)
    (U : Link4D N → G) : ℝ :=
  ∏ t : Tiles N L, O (tileCell L t p) U

end Reads

/-! ## 4. The chessboard of closed tiles for functions of any sign -/

section Chessboard

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **THE CHESSBOARD OF CLOSED TILES FOR FUNCTIONS OF ANY SIGN**: the size of the mean of a product
    of functions of the tiles is at most the product of the weights of their kinds, when the size of
    the mean of the constant arrangement of each kind is at most its weight to the power of the
    number of the tiles. -/
theorem abs_ymExpect4D_tile_arrangement_le_prod {m n : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ}
    (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {A : Type*} (g : A → (Link4D N → G) → ℝ) (hg_cont : ∀ a, Continuous (g a))
    (hg_loc : ∀ a (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) → g a U = g a V)
    (w : A → ℝ) (hw : ∀ a, 0 < w a)
    (hconst : ∀ a, |ymExpect4D G s β N
      (fun U ↦ ∏ t : (∀ κ, ZMod (m κ)), g a (tilePull L t U))| ≤
        w a ^ Fintype.card (∀ κ, ZMod (m κ)))
    (τ : (∀ κ, ZMod (m κ)) → A) :
    |ymExpect4D G s β N (fun U ↦ ∏ t, g (τ t) (tilePull L t U))| ≤ ∏ t, w (τ t) := by
  refine tile_arrangement_le_prod hm
    (fun σ ↦ |ymExpect4D G s β N fun U ↦ ∏ t, g (σ t) (tilePull L t U)|)
    (fun σ ↦ abs_nonneg _) ?_ w hw hconst τ
  intro μ c σ
  have h2 : ∀ μ, 2 ∣ m μ := fun μ ↦ ⟨n μ, hm μ⟩
  have hNμ : N μ = 2 * (n μ * L) := by
    rw [hN, hm]
    ring
  have hnL : 0 < n μ * L := by
    have := NeZero.pos (N μ)
    omega
  have h := mirror_inequality (r := mirrorTile μ c) (h := fun t ↦ (t μ - c).val < n μ)
    (ymExpect4D G s β N) (reflAtConf μ (tileOff (N μ) L c))
    (fun F ↦ Continuous F ∧ ∀ U V : Link4D N → G,
      (∀ e, ¬ isNegHalfLinkAt μ (n μ * L) (tileOff (N μ) L c) e → U e = V e) → F U = F V)
    (mirrorTile_involutive μ c) (fun t ↦ mirrorTile_half (hm μ) c t)
    (fun φ hφ ↦ ⟨continuous_finsetProd _ fun t ht ↦ (hφ t (Finset.mem_filter.mp ht).2).1,
      fun U V hUV ↦ Finset.prod_congr rfl fun t ht ↦
        (hφ t (Finset.mem_filter.mp ht).2).2 U V hUV⟩)
    (fun F K hF hK ↦ ymExpect4D_cut_schwarz μ hNμ hnL _ hs hs_conj hs_inv β hF.1 hK.1 hF.2 hK.2)
    (fun a t U ↦ g a (tilePull L t U))
    (fun a t ht ↦ ⟨(hg_cont a).comp (continuous_tilePull L t), fun U V hUV ↦
      hg_loc a _ _ fun e he ↦ tilePull_agree hN hm ht hUV e he⟩)
    (fun a t U ↦ congrArg (g a) (tilePull_reflAtConf hN h2 μ c t U)) σ
  exact le_trans (le_of_eq (sq_abs _))
    (h.trans ((le_abs_self _).trans (le_of_eq (abs_mul _ _))))

/-! ## 5. The copies of a point in all tiles of one side -/

/-- The size of the mean of the arrangement of the cell `p` at the side `L` is at most `w` to the
    power of the number of the tiles. -/
def ArrangementBound (s : G → ℝ) (β : ℝ) (O : Site4D N → (Link4D N → G) → ℝ) (L : ℕ)
    (p : Site4D N) (w : ℝ) : Prop :=
  |ymExpect4D G s β N (arrangement O L p)| ≤ w ^ Fintype.card (Tiles N L)

omit [T2Space G] [SecondCountableTopology G] in
theorem ArrangementBound.mono {s : G → ℝ} {β : ℝ} {O : Site4D N → (Link4D N → G) → ℝ} {L : ℕ}
    {p : Site4D N} {w w' : ℝ} (h : ArrangementBound s β O L p w) (hw : 0 ≤ w) (hww : w ≤ w') :
    ArrangementBound s β O L p w' :=
  h.trans (pow_le_pow_left₀ hw hww _)

/-! ## 6. One side of the tiles -/

/-- **ONE SIDE OF THE TILES.** The points `x i` are cut into groups by the tiles of the side `L`.
    When for each group the copies of its points in all tiles have a mean of the size at most the
    product of the weights of the group to the power of the number of the tiles, the mean of the
    product over all points has the size at most the product of the weights. -/
theorem abs_ymExpect4D_prod_le_of_groups {L : ℕ} (hL : 0 < L) (hdvd : ∀ μ, 2 * L ∣ N μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {ι : Type} [Fintype ι]
    (σ : ι → Fin 4 → ℝ) (O : ι → Site4D N → (Link4D N → G) → ℝ) (x : ι → Site4D N) (w : ι → ℝ)
    (hO : ∀ i, IsCellChannel (σ i) (O i)) (hc : ∀ i y, Continuous (O i y))
    (hr : ∀ i, ReadsCell (O i)) (hw : ∀ i, 0 < w i)
    (hgroup : ∀ a : Tiles N L, |ymExpect4D G s β N fun U ↦
        ∏ q : Tiles N L × {i // cellTile L (x i) = a},
          O q.2 (tileCell L q.1 (foldCell L (x q.2))) U| ≤
      (∏ i : {i // cellTile L (x i) = a}, w i) ^ Fintype.card (Tiles N L)) :
    |ymExpect4D G s β N fun U ↦ ∏ i, O i (x i) U| ≤ ∏ i, w i := by
  have hd : ∀ μ, L ∣ N μ := fun μ ↦ (Dvd.intro_left 2 rfl).trans (hdvd μ)
  have hN : ∀ μ, N μ = tileCount N L μ * L := fun μ ↦ tileCount_mul (NeZero.pos (N μ)) (hd μ)
  have hm : ∀ μ, tileCount N L μ = 2 * (N μ / (2 * L)) := fun μ ↦ by
    refine Nat.eq_of_mul_eq_mul_right hL ((hN μ).symm.trans ?_)
    calc N μ = 2 * L * (N μ / (2 * L)) := (Nat.mul_div_cancel' (hdvd μ)).symm
      _ = 2 * (N μ / (2 * L)) * L := by ring
  have h2 : ∀ μ, 2 ∣ tileCount N L μ := fun μ ↦ ⟨_, hm μ⟩
  have hLN : ∀ μ, L < N μ := fun μ ↦ side_lt (hN μ) (hm μ) (NeZero.ne (N μ))
  obtain ⟨g, hg⟩ : ∃ g : Tiles N L → (Link4D N → G) → ℝ, ∀ a V, g a V =
      ∏ i : {i // cellTile L (x i) = a}, O i (foldCell L (x i)) V := ⟨_, fun _ _ ↦ rfl⟩
  have hcopy : ∀ (a t : Tiles N L) (U : Link4D N → G), g a (tilePull L t U) =
      (∏ i : {i // cellTile L (x i) = a}, tileSign (σ i) t) *
        ∏ i : {i // cellTile L (x i) = a}, O i (tileCell L t (foldCell L (x i))) U := by
    intro a t U
    rw [hg, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (hO i).tilePull_eq hN h2 t _ U
  have hsign : ∀ a t : Tiles N L,
      |∏ i : {i // cellTile L (x i) = a}, tileSign (σ i) t| = 1 := fun a t ↦ by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun i _ ↦ abs_tileSign (hO i).sign_mul_self t
  have hall : (fun U : Link4D N → G ↦ ∏ a, g a (tilePull L a U)) = fun U ↦
      (∏ a : Tiles N L, ∏ i : {i // cellTile L (x i) = a}, tileSign (σ i) a) *
        ∏ i, O i (x i) U := by
    funext U
    rw [← Fintype.prod_fiberwise (fun i ↦ cellTile L (x i)) fun i ↦ O i (x i) U,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [hcopy]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    obtain ⟨i, rfl⟩ := i
    change O i (tileCell L (cellTile L (x i)) (foldCell L (x i))) U = O i (x i) U
    rw [tileCell_cellTile hL hd]
  have hone : |∏ a : Tiles N L, ∏ i : {i // cellTile L (x i) = a}, tileSign (σ i) a| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun a _ ↦ hsign a a
  have hE : |ymExpect4D G s β N fun U ↦ ∏ i, O i (x i) U| =
      |ymExpect4D G s β N fun U ↦ ∏ a, g (id a) (tilePull L a U)| := by
    change _ = |ymExpect4D G s β N fun U ↦ ∏ a, g a (tilePull L a U)|
    rw [hall, ymExpect4D_const_mul, abs_mul, hone, one_mul]
  rw [hE, ← Fintype.prod_fiberwise (fun i ↦ cellTile L (x i)) w]
  refine abs_ymExpect4D_tile_arrangement_le_prod hN hm hs hs_conj hs_inv β g (fun a ↦ ?_)
    (fun a U V hUV ↦ ?_) (fun a ↦ ∏ i : {i // cellTile L (x i) = a}, w i)
    (fun a ↦ Finset.prod_pos fun i _ ↦ hw i) (fun a ↦ ?_) id
  · rw [show g a = fun V ↦ ∏ i : {i // cellTile L (x i) = a}, O i (foldCell L (x i)) V from
      funext (hg a)]
    exact continuous_finsetProd _ fun i _ ↦ hc i _
  · rw [hg, hg]
    exact Finset.prod_congr rfl fun i _ ↦ hr i _ U V fun e he ↦
      hUV e (closedTileLink_of_cellLink hLN (foldCell_lt hL hd (x i)) he)
  · have e : (fun U : Link4D N → G ↦ ∏ t : Tiles N L, g a (tilePull L t U)) = fun U ↦
        (∏ t : Tiles N L, ∏ i : {i // cellTile L (x i) = a}, tileSign (σ i) t) *
          ∏ q : Tiles N L × {i // cellTile L (x i) = a},
            O q.2 (tileCell L q.1 (foldCell L (x q.2))) U := by
      funext U
      rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun t _ ↦ hcopy a t U
    have hone' : |∏ t : Tiles N L, ∏ i : {i // cellTile L (x i) = a}, tileSign (σ i) t| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one fun t _ ↦ hsign a t
    rw [e, ymExpect4D_const_mul, abs_mul, hone', one_mul]
    exact hgroup a

/-! ## 7. A side of the tiles for each point -/

/-- **THE CHESSBOARD WITH A SIDE OF THE TILES FOR EACH POINT.** Each point `x i` has a level `j i`,
    and the tile of the side `b ^ j i` that holds `x i` holds no other point. A point of the level
    `0` has a weight that bounds its field; a point of a level `j i ≥ 1` has a weight that bounds
    the arrangement of its place: one copy of it alone in every tile of the side `b ^ j i`. Then
    the size of the mean of the product over all points is at most the product of the weights. -/
theorem abs_ymExpect4D_prod_le_of_levels {b : ℕ} (hb : 0 < b) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (J : ℕ) : (∀ μ, 2 * b ^ J ∣ N μ) → ∀ {ι : Type} [Fintype ι] (σ : ι → Fin 4 → ℝ)
      (O : ι → Site4D N → (Link4D N → G) → ℝ) (x : ι → Site4D N) (j : ι → ℕ) (w : ι → ℝ),
      (∀ i, IsCellChannel (σ i) (O i)) → (∀ i y, Continuous (O i y)) → (∀ i, ReadsCell (O i)) →
      (∀ i, 0 < w i) → (∀ i, j i ≤ J) → (∀ i, j i = 0 → ∀ y U, |O i y U| ≤ w i) →
      (∀ i, j i ≠ 0 → ∀ i', i' ≠ i → ∃ κ, (x i' κ).val / b ^ j i ≠ (x i κ).val / b ^ j i) →
      (∀ i, j i ≠ 0 →
        ArrangementBound s β (O i) (b ^ j i) (foldCell (b ^ j i) (x i)) (w i)) →
      |ymExpect4D G s β N fun U ↦ ∏ i, O i (x i) U| ≤ ∏ i, w i := by
  induction J with
  | zero =>
    intro _ ι _ σ O x j w _ hc _ _ hj hB _ _
    refine abs_ymExpect4D_le G hs β N (continuous_finsetProd _ fun i _ ↦ hc i (x i)) fun U ↦ ?_
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦
      hB i (Nat.le_zero.mp (hj i)) _ U
  | succ J ih =>
    intro hdvd ι _ σ O x j w hO hc hr hw hj hB hD hA
    have hL : 0 < b ^ (J + 1) := pow_pos hb _
    have hd : ∀ μ, b ^ (J + 1) ∣ N μ := fun μ ↦ (Dvd.intro_left 2 rfl).trans (hdvd μ)
    refine abs_ymExpect4D_prod_le_of_groups hL hdvd hs hs_conj hs_inv β σ O x w hO hc hr hw
      fun a ↦ ?_
    by_cases ha : ∃ i : {i // cellTile (b ^ (J + 1)) (x i) = a}, j i = J + 1
    · obtain ⟨⟨i₀, hi₀⟩, hj₀⟩ := ha
      change j i₀ = J + 1 at hj₀
      have hj₀' : j i₀ ≠ 0 := hj₀ ▸ Nat.succ_ne_zero J
      have huniq : ∀ y : {i // cellTile (b ^ (J + 1)) (x i) = a}, y = ⟨i₀, hi₀⟩ := by
        rintro ⟨i, hi⟩
        refine Subtype.ext ?_
        by_contra hne
        obtain ⟨κ, hκ⟩ := hD i₀ hj₀' i hne
        rw [hj₀, ← cellTile_val hd, ← cellTile_val hd, hi, hi₀] at hκ
        exact hκ rfl
      have : Subsingleton {i // cellTile (b ^ (J + 1)) (x i) = a} :=
        ⟨fun y y' ↦ (huniq y).trans (huniq y').symm⟩
      have hA₀ := hA i₀ hj₀'
      rw [hj₀] at hA₀
      have e : (fun U : Link4D N → G ↦
          ∏ q : Tiles N (b ^ (J + 1)) × {i // cellTile (b ^ (J + 1)) (x i) = a},
            O q.2 (tileCell (b ^ (J + 1)) q.1 (foldCell (b ^ (J + 1)) (x q.2))) U) =
          arrangement (O i₀) (b ^ (J + 1)) (foldCell (b ^ (J + 1)) (x i₀)) := by
        funext U
        rw [Fintype.prod_prod_type]
        exact Finset.prod_congr rfl fun t _ ↦
          Fintype.prod_subsingleton _ (⟨i₀, hi₀⟩ : {i // cellTile (b ^ (J + 1)) (x i) = a})
      rw [e, Fintype.prod_subsingleton _ (⟨i₀, hi₀⟩ : {i // cellTile (b ^ (J + 1)) (x i) = a})]
      exact hA₀
    · have hlt : ∀ i : {i // cellTile (b ^ (J + 1)) (x i) = a}, j i ≤ J := fun i ↦
        Nat.le_of_lt_succ (lt_of_le_of_ne (hj i) fun h ↦ ha ⟨i, h⟩)
      have hp : ∀ i κ, (foldCell (b ^ (J + 1)) (x i) κ).val < b ^ (J + 1) := fun i ↦
        foldCell_lt hL hd (x i)
      have h := ih (fun μ ↦ (Nat.mul_dvd_mul_left 2 (pow_dvd_pow b (Nat.le_succ J))).trans
          (hdvd μ))
        (fun q : Tiles N (b ^ (J + 1)) × {i // cellTile (b ^ (J + 1)) (x i) = a} ↦ σ q.2)
        (fun q ↦ O q.2) (fun q ↦ tileCell (b ^ (J + 1)) q.1 (foldCell (b ^ (J + 1)) (x q.2)))
        (fun q ↦ j q.2) (fun q ↦ w q.2) (fun q ↦ hO q.2) (fun q ↦ hc q.2) (fun q ↦ hr q.2)
        (fun q ↦ hw q.2) (fun q ↦ hlt q.2) (fun q ↦ hB q.2)
        (fun q hq q' hne ↦ by
          by_contra hcon
          have hdiv : b ^ j q.2 ∣ b ^ (J + 1) := pow_dvd_pow b (hj q.2)
          have key : ∀ κ, (q'.1 κ).val = (q.1 κ).val ∧
              (foldCell (b ^ (J + 1)) (x q'.2) κ).val / b ^ j q.2 =
                (foldCell (b ^ (J + 1)) (x q.2) κ).val / b ^ j q.2 := fun κ ↦ by
            have h : (tileCell (b ^ (J + 1)) q'.1 (foldCell (b ^ (J + 1)) (x q'.2)) κ).val /
                b ^ j q.2 = (tileCell (b ^ (J + 1)) q.1 (foldCell (b ^ (J + 1)) (x q.2)) κ).val /
                b ^ j q.2 := not_ne_iff.mp (not_exists.mp hcon κ)
            rw [tileCell_val hd _ (hp _ κ), tileCell_val hd _ (hp _ κ)] at h
            exact eq_of_cellN_div_eq hdiv (hp _ κ) (hp _ κ) h
          have h1 : q'.1 = q.1 := funext fun κ ↦ ZMod.val_injective _ (key κ).1
          have h2 : (q'.2 : ι) = q.2 := by
            by_contra hne'
            obtain ⟨κ, hκ⟩ := hD q.2 hq q'.2 hne'
            refine hκ (div_eq_of_foldN_div_eq hdiv hL ?_ ?_)
            · rw [← cellTile_val hd, ← cellTile_val hd, q'.2.2, q.2.2]
            · have h3 := (key κ).2
              rwa [foldCell_val hL hd, foldCell_val hL hd] at h3
          exact hne (Prod.ext h1 (Subtype.ext h2)))
        (fun q hq ↦ by
          have hdiv : b ^ j q.2 ∣ b ^ (J + 1) := pow_dvd_pow b (hj q.2)
          rw [foldCell_tileCell hdiv hd q.1 (hp q.2), foldCell_foldCell hdiv hL hd]
          exact hA q.2 hq)
      refine h.trans_eq ?_
      rw [Fintype.prod_prod_type]
      change ∏ _t : Tiles N (b ^ (J + 1)), ∏ i : {i // cellTile (b ^ (J + 1)) (x i) = a}, w i = _
      rw [Finset.prod_const, Finset.card_univ]

end Chessboard

end

end Aperanton.SignedProductsFromPeriodicArrangements4D
