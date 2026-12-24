/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ReflectionPositivityOfTheTiltedLawAtTileFacesAndTheLargestVarianceOfItsCopies4D

/-!
# The squares of the closed tile with their weights, and their sum over the tiles

Namespace `Aperanton.SquaresOfTheClosedTileWithTheirWeightsAndTheirSumOverTheTiles4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

The closed tiles of the four-torus `N μ = m μ * L`, their sites `tileSite`, the configuration
read from a tile `tilePull` and the offsets `tileOff` (root 2292); the sum `tileSum` of the copies
of a function of the closed tile (root 2295); the holonomy `plaquetteHolonomy4D` of a square and
`shiftSite4D` (the module `LatticeGaugeModel4D`); the step back `backSite` of a site (the module
`WilsonLatticeGroup4D`).

## What it proves

1. `sum_tile_range_eq_one`: on one axis of the length `M = m * L` every coordinate is
   `j * L + w` for exactly one tile `j` and one `w < L`.
2. `sum_axis_eq_one`, `sum_cross_eq_one`: the same count through the tiles as `tileSite` lays
   them, the tiles of an odd index mirrored: on an axis of a square with the weight `1` below `L`
   (`axisWgt`), on an axis across a square with the weight `1 / 2` at the two faces `0` and `L`
   and `1` between them (`crossWgt`), for `m ≥ 2`.
3. `s_holonomy_tilePull`: for a class function `s` with `s u⁻¹ = s u`, the value of `s` at the
   holonomy of the square `(x, (a, b))` of the configuration read from the tile `t` is its value
   at the holonomy of the square `(pullSite L t (a, b) x, (a, b))` of the configuration.
4. `count_eq_one`: for every plane and every site `y` of the torus, the sum over the tiles `t`
   and the sites `x` of the weight `tileWgt L (x, ab)` at `pullSite L t ab x = y` is `1`.
5. `tileSum_tileSquares`: THE SUM OVER THE TILES OF THE WEIGHTED SQUARES OF THE CLOSED TILE IS
   THE SUM OVER ALL SQUARES. With `tileSquares π s L U` the sum over the squares `p` of
   `π (plane of p) * tileWgt L p * s (holonomy of p)`:
   `tileSum G m L (tileSquares π s L) U = ∑ p, π (plane of p) * s (holonomy of p)`.
6. `continuous_tileSquares`, `tileSquares_congr`: `tileSquares π s L` is continuous for
   continuous `s`, and for `L < N μ` it reads the links of the closed tile only.

## The row

Root 2325 bounds the variance of a combination of the copies of a function of the closed tile
under Wilson's law tilted by the sum of the copies of ANY continuous function `H` of the closed
tile. Here is the function `H` whose copies add up to the action of a chosen set of planes. With
`π` the indicator of the planes that hold the axis `0`, the tilt by this sum with the coefficient
that cancels Wilson's weight on those planes leaves a law with no square in them: the product of
the laws of the time slices.

## The constants

A square of the plane `(a, b)` at the site `x` has the weight `1` when its coordinates lie below
`L` on `a` and `b` and strictly between `0` and `L` on the two axes across it, `1 / 2` with one
of the two coordinates across it on a face, `1 / 4` with both. For `L = 1` the closed tile is a
unit cube with `4` squares in each of the `6` planes, each of the weight `1 / 4`, and every
square of the torus lies in `4` unit cubes.

## The controls

For `m μ = 1` the tile is the whole axis and its two faces are one layer: the count of statement
2 across a square reads `1 / 2` at the coordinate `0`, so `2 ≤ m μ` is asked. Without
`s u⁻¹ = s u` statement 3 fails at a tile mirrored on one axis of the square, where the square
is read in the other sense.

## The field it works towards

The rest of the layer at the second rung of SU(2) (`hrest` of root 2405, premise 1 of the
end theorem of root 1594): the form of `torusTiltCov_combination_le` (root 2325) for the law of
the slice, `sliceHaar3D` with `spatW`, an input of the bound of the rest of the layer.

## The proofs

Statement 1: division with remainder. Statement 2: the mirror of a tile is the reflection
`k ↦ L - 1 - k` of `[0, L)`, or `k ↦ L - k` of `[0, L]`, under which the weights are the same;
the weight across a square is half the sum of the indicators of `[0, L)` and of `(0, L]`.
Statement 3: the four cases of the parities of the tile on the two axes of the square; the word
read is the holonomy, a conjugate of it, or a conjugate of its inverse. Statement 4: the weight
and the condition are products over the four axes, so the sum is the product of the sums of
statement 2. Statement 5: statements 3 and 4.
-/

open Function
open Aperanton.LatticeGaugeModel4D Aperanton.LatticeGroup4D
open Aperanton.ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D

namespace Aperanton.SquaresOfTheClosedTileWithTheirWeightsAndTheirSumOverTheTiles4D

noncomputable section

/-! ## Section 1. One axis -/

section OneAxis

variable {m M L : ℕ}

/-- A natural number is a class of the ring of the length `M` when its remainder is the value
of the class. -/
theorem natCast_eq_iff_mod [NeZero M] (a : ℕ) (y : ZMod M) :
    ((a : ℕ) : ZMod M) = y ↔ a % M = y.val := by
  constructor
  · intro h
    have h1 : ((a % M : ℕ) : ZMod M) = y := by
      rw [ZMod.natCast_mod]
      exact h
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos M))] at h2
  · intro h
    calc ((a : ℕ) : ZMod M) = ((a % M : ℕ) : ZMod M) := (ZMod.natCast_mod a M).symm
      _ = ((y.val : ℕ) : ZMod M) := by rw [h]
      _ = y := ZMod.natCast_zmod_val y

/-- The side of the tiles of an axis that is not empty is positive. -/
theorem side_pos [NeZero M] (hM : M = m * L) : 0 < L :=
  Nat.pos_of_ne_zero fun h ↦ NeZero.ne M (by rw [hM, h, Nat.mul_zero])

/-- **THE HALF-OPEN TILES OF ONE AXIS COVER EVERY COORDINATE ONCE.** -/
theorem sum_tile_range_eq_one [NeZero m] [NeZero M] (hM : M = m * L) (y : ZMod M) :
    ∑ j : ZMod m, ∑ w ∈ Finset.range L,
      (if ((j.val * L + w : ℕ) : ZMod M) = y then (1 : ℝ) else 0) = 1 := by
  have hL : 0 < L := side_pos hM
  have hylt : y.val < m * L := lt_of_lt_of_eq (ZMod.val_lt y) hM
  have hq : y.val / L < m := (Nat.div_lt_iff_lt_mul hL).mpr hylt
  have hr : y.val % L < L := Nat.mod_lt _ hL
  have key : ∀ (j : ZMod m) (w : ℕ), w < L →
      (((j.val * L + w : ℕ) : ZMod M) = y ↔ j.val = y.val / L ∧ w = y.val % L) := by
    intro j w hw
    have hjlt : j.val < m := ZMod.val_lt j
    have hlt : j.val * L + w < M := by
      rw [hM]
      calc j.val * L + w < j.val * L + L := by omega
        _ = (j.val + 1) * L := by ring
        _ ≤ m * L := Nat.mul_le_mul_right L hjlt
    rw [natCast_eq_iff_mod, Nat.mod_eq_of_lt hlt]
    constructor
    · intro h
      have h1 : (j.val * L + w) / L = j.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hw, Nat.zero_add]
      have h2 : (j.val * L + w) % L = w := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
      rw [← h]
      exact ⟨h1.symm, h2.symm⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2, Nat.mul_comm]
      exact Nat.div_add_mod _ _
  have hval : (((y.val / L : ℕ)) : ZMod m).val = y.val / L := ZMod.val_natCast_of_lt hq
  rw [Finset.sum_eq_single ((y.val / L : ℕ) : ZMod m)]
  · rw [Finset.sum_eq_single (y.val % L)]
    · exact ite_eq_left ((key _ _ hr).mpr ⟨hval, rfl⟩)
    · intro w hw hne
      exact ite_eq_right fun h ↦ hne ((key _ w (Finset.mem_range.mp hw)).mp h).2
    · intro h
      exact absurd (Finset.mem_range.mpr hr) h
  · intro j _ hne
    refine Finset.sum_eq_zero fun w hw ↦ ite_eq_right fun h ↦ hne ?_
    have h1 := ((key j w (Finset.mem_range.mp hw)).mp h).1
    rw [← ZMod.natCast_zmod_val j, h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A sum over the classes of a function of their values is the sum over the range. -/
theorem sum_zmod_val [NeZero M] (f : ℕ → ℝ) :
    ∑ v : ZMod M, f v.val = ∑ k ∈ Finset.range M, f k := by
  refine Finset.sum_bij (fun v _ ↦ v.val) (fun v _ ↦ Finset.mem_range.mpr (ZMod.val_lt v))
    (fun v _ w _ h ↦ ZMod.val_injective M h) (fun k hk ↦ ?_) (fun v _ ↦ rfl)
  exact ⟨(k : ZMod M), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩

/-- The sum over the classes of a function that vanishes from the value `K` on. -/
theorem sum_zmod_lt [NeZero M] {K : ℕ} (hK : K ≤ M) (f : ℕ → ℝ) :
    ∑ v : ZMod M, (if v.val < K then f v.val else 0) = ∑ k ∈ Finset.range K, f k := by
  have h1 : ∑ v : ZMod M, (if v.val < K then f v.val else 0) =
      ∑ k ∈ Finset.range M, (if k < K then f k else 0) :=
    sum_zmod_val fun k ↦ if k < K then f k else 0
  rw [h1, ← Finset.sum_subset (Finset.range_mono hK)]
  · exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_range.mp hk)
  · intro k _ hk
    exact ite_eq_right fun h ↦ hk (Finset.mem_range.mpr h)

/-- The coordinate, on one axis, of the site of the tile `j` at the coordinate `v` of the base
tile: the tiles of an odd index are mirrored. -/
def tileCoord (M L : ℕ) (j : ZMod m) (v : ZMod M) : ZMod M :=
  if j.val % 2 = 1 then tileOff M L j + (L : ZMod M) - v else tileOff M L j + v

/-- The weight of a coordinate of a square on an axis of the square. -/
def axisWgt (L v : ℕ) : ℝ := if v < L then 1 else 0

/-- The weight of a coordinate of a square on an axis across the square: a half on the two
faces of the tile. -/
def crossWgt (L v : ℕ) : ℝ := if v = 0 ∨ v = L then 1 / 2 else if v < L then 1 else 0

/-- The coordinate of the square read by the tile `j`, on an axis of the square. -/
theorem tileCoord_axis [NeZero M] (j : ZMod m) {v : ZMod M} (hv : v.val < L) :
    tileCoord M L j v - (if j.val % 2 = 1 then 1 else 0) =
      ((j.val * L + (if j.val % 2 = 1 then L - 1 - v.val else v.val) : ℕ) : ZMod M) := by
  unfold tileCoord tileOff
  by_cases hp : j.val % 2 = 1
  · simp only [ite_eq_left hp]
    have hle : 1 + v.val ≤ L := by omega
    have h2 : ((L - 1 - v.val : ℕ) : ZMod M) = (L : ZMod M) - 1 - v := by
      rw [Nat.sub_sub, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      ring
    rw [Nat.cast_add, h2]
    ring
  · simp only [ite_eq_right hp]
    rw [Nat.cast_add, ZMod.natCast_zmod_val, sub_zero]

/-- The coordinate of the site read by the tile `j`, on an axis across the square. -/
theorem tileCoord_cross [NeZero M] (j : ZMod m) {v : ZMod M} (hv : v.val ≤ L) :
    tileCoord M L j v =
      ((j.val * L + (if j.val % 2 = 1 then L - v.val else v.val) : ℕ) : ZMod M) := by
  unfold tileCoord tileOff
  by_cases hp : j.val % 2 = 1
  · simp only [ite_eq_left hp]
    rw [Nat.cast_add, Nat.cast_sub hv, ZMod.natCast_zmod_val]
    ring
  · simp only [ite_eq_right hp]
    rw [Nat.cast_add, ZMod.natCast_zmod_val]

/-- **THE TILES COVER AN AXIS OF A SQUARE ONCE**, the tiles of an odd index mirrored. -/
theorem sum_axis_eq_one [NeZero m] [NeZero M] (hM : M = m * L) (y : ZMod M) :
    ∑ j : ZMod m, ∑ v : ZMod M, axisWgt L v.val *
      (if tileCoord M L j v - (if j.val % 2 = 1 then 1 else 0) = y then (1 : ℝ) else 0) = 1 := by
  have hLM : L ≤ M := by
    rw [hM]
    exact Nat.le_mul_of_pos_left L (NeZero.pos m)
  refine Eq.trans ?_ (sum_tile_range_eq_one hM y)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun k ↦
      if ((j.val * L + (if j.val % 2 = 1 then L - 1 - k else k) : ℕ) : ZMod M) = y
        then (1 : ℝ) else 0 := ⟨_, rfl⟩
  have h1 : ∀ v : ZMod M, axisWgt L v.val *
      (if tileCoord M L j v - (if j.val % 2 = 1 then 1 else 0) = y then (1 : ℝ) else 0) =
      if v.val < L then F v.val else 0 := by
    intro v
    rw [hF]
    unfold axisWgt
    by_cases hv : v.val < L
    · rw [ite_eq_left hv, ite_eq_left hv, one_mul, tileCoord_axis j hv]
    · rw [ite_eq_right hv, ite_eq_right hv, zero_mul]
  calc ∑ v : ZMod M, axisWgt L v.val *
        (if tileCoord M L j v - (if j.val % 2 = 1 then 1 else 0) = y then (1 : ℝ) else 0)
      = ∑ v : ZMod M, (if v.val < L then F v.val else 0) :=
        Finset.sum_congr rfl fun v _ ↦ h1 v
    _ = ∑ k ∈ Finset.range L, F k := sum_zmod_lt hLM F
    _ = ∑ w ∈ Finset.range L,
          (if ((j.val * L + w : ℕ) : ZMod M) = y then (1 : ℝ) else 0) := by
        rw [hF]
        by_cases hp : j.val % 2 = 1
        · simp only [ite_eq_left hp]
          exact Finset.sum_range_reflect
            (fun w ↦ if ((j.val * L + w : ℕ) : ZMod M) = y then (1 : ℝ) else 0) L
        · simp only [ite_eq_right hp]

/-- The weight across a square is the same at `k` and at `L - k`. -/
theorem crossWgt_reflect {k : ℕ} (hk : k ≤ L) : crossWgt L (L - k) = crossWgt L k := by
  unfold crossWgt
  by_cases h0 : k = 0
  · have h1 : L - k = 0 ∨ L - k = L := by omega
    have h2 : k = 0 ∨ k = L := Or.inl h0
    rw [ite_eq_left h1, ite_eq_left h2]
  · by_cases hL : k = L
    · have h1 : L - k = 0 ∨ L - k = L := by omega
      have h2 : k = 0 ∨ k = L := Or.inr hL
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h1 : ¬ (L - k = 0 ∨ L - k = L) := by omega
      have h2 : ¬ (k = 0 ∨ k = L) := by omega
      have h3 : L - k < L := by omega
      have h4 : k < L := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_left h4]

/-- The weight across a square is half the sum of the indicators of `[0, L)` and of `(0, L]`. -/
theorem crossWgt_eq {k : ℕ} (hL : 0 < L) (hk : k ≤ L) :
    crossWgt L k = 1 / 2 * ((if k < L then (1 : ℝ) else 0) + (if 0 < k then 1 else 0)) := by
  unfold crossWgt
  by_cases h0 : k = 0
  · have h2 : k = 0 ∨ k = L := Or.inl h0
    have h4 : k < L := by omega
    have h5 : ¬ 0 < k := by omega
    rw [ite_eq_left h2, ite_eq_left h4, ite_eq_right h5]
    norm_num
  · by_cases hkL : k = L
    · have h2 : k = 0 ∨ k = L := Or.inr hkL
      have h4 : ¬ k < L := by omega
      have h5 : 0 < k := by omega
      rw [ite_eq_left h2, ite_eq_right h4, ite_eq_left h5]
      norm_num
    · have h2 : ¬ (k = 0 ∨ k = L) := by omega
      have h4 : k < L := by omega
      have h5 : 0 < k := by omega
      rw [ite_eq_right h2, ite_eq_left h4, ite_eq_left h5]
      norm_num

/-- **THE CLOSED TILES COVER AN AXIS ACROSS A SQUARE ONCE**, with the weight a half on their
faces, the tiles of an odd index mirrored. -/
theorem sum_cross_eq_one [NeZero m] [NeZero M] (hM : M = m * L) (hm : 2 ≤ m) (y : ZMod M) :
    ∑ j : ZMod m, ∑ v : ZMod M, crossWgt L v.val *
      (if tileCoord M L j v = y then (1 : ℝ) else 0) = 1 := by
  have hL : 0 < L := side_pos hM
  have hLM : L + 1 ≤ M := by
    rw [hM]
    calc L + 1 ≤ L + L := by omega
      _ = 2 * L := by ring
      _ ≤ m * L := Nat.mul_le_mul_right L hm
  have key : ∀ j : ZMod m, ∑ v : ZMod M, crossWgt L v.val *
      (if tileCoord M L j v = y then (1 : ℝ) else 0) =
      1 / 2 * ((∑ k ∈ Finset.range L,
          (if ((j.val * L + k : ℕ) : ZMod M) = y then (1 : ℝ) else 0)) +
        ∑ k ∈ Finset.range L,
          (if ((j.val * L + k : ℕ) : ZMod M) = y - 1 then (1 : ℝ) else 0)) := by
    intro j
    obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, H = fun k ↦
        if ((j.val * L + k : ℕ) : ZMod M) = y then (1 : ℝ) else 0 := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun k ↦
        crossWgt L k * H (if j.val % 2 = 1 then L - k else k) := ⟨_, rfl⟩
    have h1 : ∀ v : ZMod M, crossWgt L v.val *
        (if tileCoord M L j v = y then (1 : ℝ) else 0) =
        if v.val < L + 1 then F v.val else 0 := by
      intro v
      rw [hF, hH]
      by_cases hv : v.val < L + 1
      · have hv' : v.val ≤ L := by omega
        rw [ite_eq_left hv, tileCoord_cross j hv']
      · rw [ite_eq_right hv]
        have h0 : crossWgt L v.val = 0 := by
          unfold crossWgt
          have ha : ¬ (v.val = 0 ∨ v.val = L) := by omega
          have hb : ¬ v.val < L := by omega
          rw [ite_eq_right ha, ite_eq_right hb]
        rw [h0, zero_mul]
    have h2 : ∑ k ∈ Finset.range (L + 1), F k =
        ∑ k ∈ Finset.range (L + 1), crossWgt L k * H k := by
      rw [hF]
      by_cases hp : j.val % 2 = 1
      · simp only [ite_eq_left hp]
        refine Eq.trans ?_ (Finset.sum_range_reflect (fun k ↦ crossWgt L k * H k) (L + 1))
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ L := by
          have := Finset.mem_range.mp hk
          omega
        change crossWgt L k * H (L - k) = crossWgt L (L + 1 - 1 - k) * H (L + 1 - 1 - k)
        rw [Nat.add_sub_cancel, crossWgt_reflect hk']
      · simp only [ite_eq_right hp]
    have h3 : ∑ k ∈ Finset.range (L + 1), crossWgt L k * H k =
        1 / 2 * ((∑ k ∈ Finset.range L, H k) + ∑ k ∈ Finset.range L, H (k + 1)) := by
      have e : ∀ k ∈ Finset.range (L + 1), crossWgt L k * H k =
          1 / 2 * ((if k < L then H k else 0) + (if 0 < k then H k else 0)) := by
        intro k hk
        have hk' : k ≤ L := by
          have := Finset.mem_range.mp hk
          omega
        rw [crossWgt_eq hL hk']
        split_ifs <;> ring
      have e1 : ∑ k ∈ Finset.range (L + 1), (if k < L then H k else 0) =
          ∑ k ∈ Finset.range L, H k := by
        rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl L), add_zero]
        exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_range.mp hk)
      have e2 : ∑ k ∈ Finset.range (L + 1), (if 0 < k then H k else 0) =
          ∑ k ∈ Finset.range L, H (k + 1) := by
        rw [Finset.sum_range_succ', ite_eq_right (lt_irrefl 0), add_zero]
        exact Finset.sum_congr rfl fun k _ ↦ ite_eq_left (Nat.succ_pos k)
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_add_distrib, e1, e2]
    have e4 : ∑ k ∈ Finset.range L, H (k + 1) = ∑ k ∈ Finset.range L,
        (if ((j.val * L + k : ℕ) : ZMod M) = y - 1 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hH]
      have e : (((j.val * L + (k + 1) : ℕ)) : ZMod M) = y ↔
          ((j.val * L + k : ℕ) : ZMod M) = y - 1 := by
        rw [← Nat.add_assoc, Nat.cast_add _ 1, Nat.cast_one, eq_sub_iff_add_eq]
      simp only [e]
    calc ∑ v : ZMod M, crossWgt L v.val * (if tileCoord M L j v = y then (1 : ℝ) else 0)
        = ∑ v : ZMod M, (if v.val < L + 1 then F v.val else 0) :=
          Finset.sum_congr rfl fun v _ ↦ h1 v
      _ = ∑ k ∈ Finset.range (L + 1), F k := sum_zmod_lt hLM F
      _ = 1 / 2 * ((∑ k ∈ Finset.range L,
            (if ((j.val * L + k : ℕ) : ZMod M) = y then (1 : ℝ) else 0)) +
          ∑ k ∈ Finset.range L,
            (if ((j.val * L + k : ℕ) : ZMod M) = y - 1 then (1 : ℝ) else 0)) := by
          rw [h2, h3, e4, hH]
  calc ∑ j : ZMod m, ∑ v : ZMod M, crossWgt L v.val *
        (if tileCoord M L j v = y then (1 : ℝ) else 0)
      = ∑ j : ZMod m, 1 / 2 * ((∑ k ∈ Finset.range L,
          (if ((j.val * L + k : ℕ) : ZMod M) = y then (1 : ℝ) else 0)) +
        ∑ k ∈ Finset.range L,
          (if ((j.val * L + k : ℕ) : ZMod M) = y - 1 then (1 : ℝ) else 0)) :=
        Finset.sum_congr rfl fun j _ ↦ key j
    _ = 1 / 2 * (1 + 1) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_tile_range_eq_one hM y,
          sum_tile_range_eq_one hM (y - 1)]
    _ = 1 := by norm_num

/-- The value of the next class of a ring, below the modulus. -/
theorem val_add_one_of_lt [NeZero M] {v : ZMod M} (h : v.val + 1 < M) :
    (v + 1).val = v.val + 1 := by
  have e : v + 1 = ((v.val + 1 : ℕ) : ZMod M) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast_of_lt h]

end OneAxis

/-! ## Section 2. The sites of a square read from a tile -/

section Sites

variable {m N : Fin 4 → ℕ} {L : ℕ}

theorem shiftSite4D_backSite_of_ne (x : Site4D N) {a b : Fin 4} (hab : a ≠ b) :
    shiftSite4D (backSite x a) b = backSite (shiftSite4D x b) a := by
  unfold shiftSite4D backSite
  rw [Function.update_of_ne hab.symm, Function.update_of_ne hab]
  exact Function.update_comm hab _ _ _

theorem backSite_comm (x : Site4D N) {a b : Fin 4} (hab : a ≠ b) :
    backSite (backSite x a) b = backSite (backSite x b) a := by
  unfold backSite
  rw [Function.update_of_ne hab.symm, Function.update_of_ne hab]
  exact Function.update_comm hab _ _ _

/-- The site of a tile at the next site of the base tile on the axis `κ`: one step back where
the tile is mirrored on that axis, one step on where it is not. -/
theorem tileSite_shiftSite4D (L : ℕ) (t : ∀ κ, ZMod (m κ)) (x : Site4D N) (κ : Fin 4) :
    tileSite L t (shiftSite4D x κ) =
      if (t κ).val % 2 = 1 then backSite (tileSite L t x) κ
        else shiftSite4D (tileSite L t x) κ := by
  funext κ'
  by_cases hp : (t κ).val % 2 = 1
  · rw [ite_eq_left hp]
    by_cases h : κ' = κ
    · rw [h, tileSite_odd hp]
      unfold backSite shiftSite4D
      rw [Function.update_self, Function.update_self, tileSite_odd hp]
      ring
    · simp only [tileSite, shiftSite4D, backSite, Function.update_of_ne h]
  · rw [ite_eq_right hp]
    by_cases h : κ' = κ
    · rw [h, tileSite_even hp]
      unfold shiftSite4D
      rw [Function.update_self, Function.update_self, tileSite_even hp]
      ring
    · simp only [tileSite, shiftSite4D, Function.update_of_ne h]

/-- The site of the square of the torus that the tile `t` reads at the square `(x, ab)` of the
base tile: the site of the tile, one step back on the axes of the square where the tile is
mirrored. -/
def pullSite (L : ℕ) (t : ∀ κ, ZMod (m κ)) (ab : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (x : Site4D N) : Site4D N :=
  fun κ ↦ tileSite L t x κ -
    (if (κ = ab.1.1 ∨ κ = ab.1.2) ∧ (t κ).val % 2 = 1 then 1 else 0)

theorem pullSite_even_even {a b : Fin 4} (hab : a < b) {t : ∀ κ, ZMod (m κ)}
    (ha : ¬ (t a).val % 2 = 1) (hb : ¬ (t b).val % 2 = 1) (x : Site4D N) :
    pullSite L t ⟨(a, b), hab⟩ x = tileSite L t x := by
  funext κ
  dsimp only [pullSite]
  have h0 : ¬ ((κ = a ∨ κ = b) ∧ (t κ).val % 2 = 1) := by
    rintro ⟨h | h, hp⟩
    · rw [h] at hp
      exact ha hp
    · rw [h] at hp
      exact hb hp
  rw [ite_eq_right h0, sub_zero]

theorem pullSite_odd_even {a b : Fin 4} (hab : a < b) {t : ∀ κ, ZMod (m κ)}
    (ha : (t a).val % 2 = 1) (hb : ¬ (t b).val % 2 = 1) (x : Site4D N) :
    pullSite L t ⟨(a, b), hab⟩ x = backSite (tileSite L t x) a := by
  funext κ
  dsimp only [pullSite, backSite]
  by_cases h : κ = a
  · have hc : (a = a ∨ a = b) ∧ (t a).val % 2 = 1 := ⟨Or.inl rfl, ha⟩
    rw [h, ite_eq_left hc, Function.update_self]
  · have h0 : ¬ ((κ = a ∨ κ = b) ∧ (t κ).val % 2 = 1) := by
      rintro ⟨h' | h', hp⟩
      · exact h h'
      · rw [h'] at hp
        exact hb hp
    rw [ite_eq_right h0, sub_zero, Function.update_of_ne h]

theorem pullSite_even_odd {a b : Fin 4} (hab : a < b) {t : ∀ κ, ZMod (m κ)}
    (ha : ¬ (t a).val % 2 = 1) (hb : (t b).val % 2 = 1) (x : Site4D N) :
    pullSite L t ⟨(a, b), hab⟩ x = backSite (tileSite L t x) b := by
  funext κ
  dsimp only [pullSite, backSite]
  by_cases h : κ = b
  · have hc : (b = a ∨ b = b) ∧ (t b).val % 2 = 1 := ⟨Or.inr rfl, hb⟩
    rw [h, ite_eq_left hc, Function.update_self]
  · have h0 : ¬ ((κ = a ∨ κ = b) ∧ (t κ).val % 2 = 1) := by
      rintro ⟨h' | h', hp⟩
      · rw [h'] at hp
        exact ha hp
      · exact h h'
    rw [ite_eq_right h0, sub_zero, Function.update_of_ne h]

theorem pullSite_odd_odd {a b : Fin 4} (hab : a < b) {t : ∀ κ, ZMod (m κ)}
    (ha : (t a).val % 2 = 1) (hb : (t b).val % 2 = 1) (x : Site4D N) :
    pullSite L t ⟨(a, b), hab⟩ x = backSite (backSite (tileSite L t x) a) b := by
  have hne : a ≠ b := ne_of_lt hab
  funext κ
  dsimp only [pullSite, backSite]
  by_cases h1 : κ = b
  · have hc : (b = a ∨ b = b) ∧ (t b).val % 2 = 1 := ⟨Or.inr rfl, hb⟩
    rw [h1, ite_eq_left hc, Function.update_self, Function.update_of_ne hne.symm]
  · by_cases h2 : κ = a
    · have hc : (a = a ∨ a = b) ∧ (t a).val % 2 = 1 := ⟨Or.inl rfl, ha⟩
      rw [h2, ite_eq_left hc, Function.update_of_ne hne, Function.update_self]
    · have h0 : ¬ ((κ = a ∨ κ = b) ∧ (t κ).val % 2 = 1) := by
        rintro ⟨h' | h', -⟩
        · exact h2 h'
        · exact h1 h'
      rw [ite_eq_right h0, sub_zero, Function.update_of_ne h1, Function.update_of_ne h2]

end Sites

/-! ## Section 3. The holonomy of a square of the configuration read from a tile -/

section Holonomy

variable {G : Type*} [Group G] {m N : Fin 4 → ℕ} {L : ℕ}

theorem plaquetteHolonomy4D_mk (V : Link4D N → G) (x : Site4D N) {a b : Fin 4} (hab : a < b) :
    plaquetteHolonomy4D V (x, ⟨(a, b), hab⟩) =
      V (x, a) * V (shiftSite4D x a, b) * (V (shiftSite4D x b, a))⁻¹ * (V (x, b))⁻¹ := rfl

/-- The link read by a tile that is mirrored on the axis of the link. -/
theorem tilePull_odd' {t : ∀ κ, ZMod (m κ)} {ν : Fin 4} (hp : (t ν).val % 2 = 1)
    (U : Link4D N → G) (x : Site4D N) :
    tilePull L t U (x, ν) = (U (backSite (tileSite L t x) ν, ν))⁻¹ :=
  tilePull_odd hp U x

theorem s_word_odd_even {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (p q r w : G) :
    s (p⁻¹ * w * r⁻¹⁻¹ * q⁻¹) = s (p * q * r⁻¹ * w⁻¹) := by
  have e : p⁻¹ * w * r⁻¹⁻¹ * q⁻¹ =
      p⁻¹ * (p * q * r⁻¹ * w⁻¹)⁻¹ * p⁻¹⁻¹ := by
    group
  rw [e, hs_conj, hs_inv]

theorem s_word_even_odd {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (p q r w : G) :
    s (r * q⁻¹ * p⁻¹ * w⁻¹⁻¹) = s (p * q * r⁻¹ * w⁻¹) := by
  have e : r * q⁻¹ * p⁻¹ * w⁻¹⁻¹ =
      w⁻¹ * (p * q * r⁻¹ * w⁻¹)⁻¹ * w⁻¹⁻¹ := by
    group
  rw [e, hs_conj, hs_inv]

theorem s_word_odd_odd {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (p q r w : G) :
    s (r⁻¹ * w⁻¹ * p⁻¹⁻¹ * q⁻¹⁻¹) = s (p * q * r⁻¹ * w⁻¹) := by
  have e : r⁻¹ * w⁻¹ * p⁻¹⁻¹ * q⁻¹⁻¹ =
      r⁻¹ * w⁻¹ * (p * q * r⁻¹ * w⁻¹) * (r⁻¹ * w⁻¹)⁻¹ := by
    group
  rw [e, hs_conj]

/-- **THE SQUARE READ FROM A TILE.** For a class function `s` with `s u⁻¹ = s u`, the value of
`s` at the holonomy of the square `(x, ab)` of the configuration read from the tile `t` is its
value at the holonomy of the square `(pullSite L t ab x, ab)` of the configuration. -/
theorem s_holonomy_tilePull {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (L : ℕ) (t : ∀ κ, ZMod (m κ)) (U : Link4D N → G)
    (x : Site4D N) (ab : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    s (plaquetteHolonomy4D (tilePull L t U) (x, ab)) =
      s (plaquetteHolonomy4D U (pullSite L t ab x, ab)) := by
  obtain ⟨⟨a, b⟩, hab⟩ := ab
  have hab' : a < b := hab
  have hne : a ≠ b := ne_of_lt hab'
  rw [plaquetteHolonomy4D_mk _ _ hab', plaquetteHolonomy4D_mk _ _ hab']
  by_cases ha : (t a).val % 2 = 1
  · by_cases hb : (t b).val % 2 = 1
    · obtain ⟨z, hz⟩ : ∃ z, z = backSite (backSite (tileSite L t x) a) b := ⟨_, rfl⟩
      have hp : pullSite L t ⟨(a, b), hab⟩ x = z := by
        rw [hz]
        exact pullSite_odd_odd hab' ha hb x
      have e1 : tilePull L t U (x, a) = (U (shiftSite4D z b, a))⁻¹ := by
        rw [tilePull_odd' ha, hz, shiftSite4D_backSite]
      have e2 : tilePull L t U (shiftSite4D x a, b) = (U (z, b))⁻¹ := by
        rw [tilePull_odd' hb, tileSite_shiftSite4D L t x a, ite_eq_left ha, hz]
      have e3 : tilePull L t U (shiftSite4D x b, a) = (U (z, a))⁻¹ := by
        rw [tilePull_odd' ha, tileSite_shiftSite4D L t x b, ite_eq_left hb, hz, backSite_comm _ hne]
      have e4 : tilePull L t U (x, b) = (U (shiftSite4D z a, b))⁻¹ := by
        rw [tilePull_odd' hb, hz, shiftSite4D_backSite_of_ne _ hne.symm, shiftSite4D_backSite]
      rw [hp, e1, e2, e3, e4]
      exact s_word_odd_odd hs_conj _ _ _ _
    · obtain ⟨z, hz⟩ : ∃ z, z = backSite (tileSite L t x) a := ⟨_, rfl⟩
      have hp : pullSite L t ⟨(a, b), hab⟩ x = z := by
        rw [hz]
        exact pullSite_odd_even hab' ha hb x
      have e1 : tilePull L t U (x, a) = (U (z, a))⁻¹ := by
        rw [tilePull_odd' ha, hz]
      have e2 : tilePull L t U (shiftSite4D x a, b) = U (z, b) := by
        rw [tilePull_even hb, tileSite_shiftSite4D L t x a, ite_eq_left ha, hz]
      have e3 : tilePull L t U (shiftSite4D x b, a) = (U (shiftSite4D z b, a))⁻¹ := by
        rw [tilePull_odd' ha, tileSite_shiftSite4D L t x b, ite_eq_right hb, hz,
          shiftSite4D_backSite_of_ne _ hne]
      have e4 : tilePull L t U (x, b) = U (shiftSite4D z a, b) := by
        rw [tilePull_even hb, hz, shiftSite4D_backSite]
      rw [hp, e1, e2, e3, e4]
      exact s_word_odd_even hs_conj hs_inv _ _ _ _
  · by_cases hb : (t b).val % 2 = 1
    · obtain ⟨z, hz⟩ : ∃ z, z = backSite (tileSite L t x) b := ⟨_, rfl⟩
      have hp : pullSite L t ⟨(a, b), hab⟩ x = z := by
        rw [hz]
        exact pullSite_even_odd hab' ha hb x
      have e1 : tilePull L t U (x, a) = U (shiftSite4D z b, a) := by
        rw [tilePull_even ha, hz, shiftSite4D_backSite]
      have e2 : tilePull L t U (shiftSite4D x a, b) = (U (shiftSite4D z a, b))⁻¹ := by
        rw [tilePull_odd' hb, tileSite_shiftSite4D L t x a, ite_eq_right ha, hz,
          shiftSite4D_backSite_of_ne _ hne.symm]
      have e3 : tilePull L t U (shiftSite4D x b, a) = U (z, a) := by
        rw [tilePull_even ha, tileSite_shiftSite4D L t x b, ite_eq_left hb, hz]
      have e4 : tilePull L t U (x, b) = (U (z, b))⁻¹ := by
        rw [tilePull_odd' hb, hz]
      rw [hp, e1, e2, e3, e4]
      exact s_word_even_odd hs_conj hs_inv _ _ _ _
    · rw [pullSite_even_even hab' ha hb, tilePull_even ha U x, tilePull_even hb U x,
        tilePull_even hb U (shiftSite4D x a), tilePull_even ha U (shiftSite4D x b),
        tileSite_shiftSite4D L t x a, ite_eq_right ha, tileSite_shiftSite4D L t x b,
        ite_eq_right hb]

end Holonomy

/-! ## Section 4. The count of the tiles that read a square -/

section Count

variable {m N : Fin 4 → ℕ} {L : ℕ}

/-- The weight of the square `p` in the closed base tile. -/
def tileWgt (L : ℕ) (p : Plaquette4D N) : ℝ :=
  ∏ κ : Fin 4, if κ = p.2.1.1 ∨ κ = p.2.1.2 then axisWgt L (p.1 κ).val
    else crossWgt L (p.1 κ).val

/-- **EVERY SQUARE OF THE TORUS IS READ ONCE**, counted with the weights of the closed tile. -/
theorem count_eq_one [∀ μ, NeZero (N μ)] [∀ μ, NeZero (m μ)] (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, 2 ≤ m μ) (ab : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (y : Site4D N) :
    ∑ t : (∀ κ, ZMod (m κ)), ∑ x : Site4D N,
      tileWgt L (x, ab) * (if pullSite L t ab x = y then (1 : ℝ) else 0) = 1 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ∀ κ : Fin 4, ZMod (m κ) → ZMod (N κ) → ℝ,
      φ = fun κ j v ↦
        (if κ = ab.1.1 ∨ κ = ab.1.2 then axisWgt L v.val else crossWgt L v.val) *
        (if tileCoord (N κ) L j v -
            (if (κ = ab.1.1 ∨ κ = ab.1.2) ∧ j.val % 2 = 1 then 1 else 0) = y κ
          then (1 : ℝ) else 0) := ⟨_, rfl⟩
  have h1 : ∀ (t : ∀ κ, ZMod (m κ)) (x : Site4D N),
      tileWgt L (x, ab) * (if pullSite L t ab x = y then (1 : ℝ) else 0) =
        ∏ κ, φ κ (t κ) (x κ) := by
    intro t x
    have h2 : (if pullSite L t ab x = y then (1 : ℝ) else 0) =
        ∏ κ, (if pullSite L t ab x κ = y κ then (1 : ℝ) else 0) := by
      by_cases h : pullSite L t ab x = y
      · rw [ite_eq_left h]
        exact (Finset.prod_eq_one fun κ _ ↦ ite_eq_left (congrFun h κ)).symm
      · rw [ite_eq_right h]
        obtain ⟨κ, hκ⟩ := Function.ne_iff.mp h
        exact (Finset.prod_eq_zero (Finset.mem_univ κ) (ite_eq_right hκ)).symm
    rw [h2, hφ]
    unfold tileWgt
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun κ _ ↦ rfl
  have h3 : ∀ κ : Fin 4, ∑ j : ZMod (m κ), ∑ v : ZMod (N κ), φ κ j v = 1 := by
    intro κ
    rw [hφ]
    by_cases hκ : κ = ab.1.1 ∨ κ = ab.1.2
    · have h0 : ∀ j : ZMod (m κ),
          (if (κ = ab.1.1 ∨ κ = ab.1.2) ∧ j.val % 2 = 1 then (1 : ZMod (N κ)) else 0) =
            (if j.val % 2 = 1 then 1 else 0) := by
        intro j
        by_cases hp : j.val % 2 = 1
        · have hc : (κ = ab.1.1 ∨ κ = ab.1.2) ∧ j.val % 2 = 1 := ⟨hκ, hp⟩
          rw [ite_eq_left hc, ite_eq_left hp]
        · have hc : ¬ ((κ = ab.1.1 ∨ κ = ab.1.2) ∧ j.val % 2 = 1) := fun h ↦ hp h.2
          rw [ite_eq_right hc, ite_eq_right hp]
      simp only [ite_eq_left hκ, h0]
      exact sum_axis_eq_one (hN κ) (y κ)
    · have h0 : ∀ j : ZMod (m κ),
          (if (κ = ab.1.1 ∨ κ = ab.1.2) ∧ j.val % 2 = 1 then (1 : ZMod (N κ)) else 0) = 0 :=
        fun j ↦ ite_eq_right fun h ↦ hκ h.1
      simp only [ite_eq_right hκ, h0, sub_zero]
      exact sum_cross_eq_one (hN κ) (hm κ) (y κ)
  calc ∑ t : (∀ κ, ZMod (m κ)), ∑ x : Site4D N,
        tileWgt L (x, ab) * (if pullSite L t ab x = y then (1 : ℝ) else 0)
      = ∑ t : (∀ κ, ZMod (m κ)), ∑ x : Site4D N, ∏ κ, φ κ (t κ) (x κ) :=
        Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun x _ ↦ h1 t x
    _ = ∑ t : (∀ κ, ZMod (m κ)), ∏ κ, ∑ v : ZMod (N κ), φ κ (t κ) v :=
        Finset.sum_congr rfl fun t _ ↦ (Fintype.prod_sum fun κ v ↦ φ κ (t κ) v).symm
    _ = ∏ κ, ∑ j : ZMod (m κ), ∑ v : ZMod (N κ), φ κ j v :=
        (Fintype.prod_sum fun κ j ↦ ∑ v : ZMod (N κ), φ κ j v).symm
    _ = ∏ _κ : Fin 4, (1 : ℝ) := Finset.prod_congr rfl fun κ _ ↦ h3 κ
    _ = 1 := Finset.prod_const_one

/-- The sum over the tiles and the sites of the base tile, with the weights of the closed tile,
of a function of the site that is read, is the sum of the function over the torus. -/
theorem sum_pull_eq [∀ μ, NeZero (N μ)] [∀ μ, NeZero (m μ)] (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, 2 ≤ m μ) (ab : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) (g : Site4D N → ℝ) :
    ∑ t : (∀ κ, ZMod (m κ)), ∑ x : Site4D N, tileWgt L (x, ab) * g (pullSite L t ab x) =
      ∑ y : Site4D N, g y := by
  have h1 : ∀ (t : ∀ κ, ZMod (m κ)) (x : Site4D N),
      tileWgt L (x, ab) * g (pullSite L t ab x) = ∑ y : Site4D N,
        g y * (tileWgt L (x, ab) * (if pullSite L t ab x = y then (1 : ℝ) else 0)) := by
    intro t x
    symm
    rw [Finset.sum_eq_single (pullSite L t ab x)]
    · rw [ite_eq_left rfl]
      ring
    · intro y _ hy
      rw [ite_eq_right (Ne.symm hy)]
      ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc ∑ t : (∀ κ, ZMod (m κ)), ∑ x : Site4D N, tileWgt L (x, ab) * g (pullSite L t ab x)
      = ∑ t : (∀ κ, ZMod (m κ)), ∑ x : Site4D N, ∑ y : Site4D N,
          g y * (tileWgt L (x, ab) * (if pullSite L t ab x = y then (1 : ℝ) else 0)) :=
        Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun x _ ↦ h1 t x
    _ = ∑ t : (∀ κ, ZMod (m κ)), ∑ y : Site4D N, ∑ x : Site4D N,
          g y * (tileWgt L (x, ab) * (if pullSite L t ab x = y then (1 : ℝ) else 0)) :=
        Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm
    _ = ∑ y : Site4D N, ∑ t : (∀ κ, ZMod (m κ)), ∑ x : Site4D N,
          g y * (tileWgt L (x, ab) * (if pullSite L t ab x = y then (1 : ℝ) else 0)) :=
        Finset.sum_comm
    _ = ∑ y : Site4D N, g y * ∑ t : (∀ κ, ZMod (m κ)), ∑ x : Site4D N,
          tileWgt L (x, ab) * (if pullSite L t ab x = y then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ y : Site4D N, g y := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [count_eq_one hN hm ab y, mul_one]

end Count

/-! ## Section 5. The weighted squares of the closed tile -/

section Squares

variable {G : Type*} [Group G] {m N : Fin 4 → ℕ} {L : ℕ}

/-- The squares of the closed base tile with the weights `π` of their planes and the weights of
the closed tile. -/
def tileSquares [∀ μ, NeZero (N μ)] (π : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ)
    (s : G → ℝ) (L : ℕ) (U : Link4D N → G) : ℝ :=
  ∑ p : Plaquette4D N, π p.2 * tileWgt L p * s (plaquetteHolonomy4D U p)

/-- **THE SUM OVER THE TILES OF THE WEIGHTED SQUARES OF THE CLOSED TILE IS THE SUM OVER ALL
SQUARES.** -/
theorem tileSum_tileSquares [∀ μ, NeZero (N μ)] [∀ μ, NeZero (m μ)]
    (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, 2 ≤ m μ) {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (π : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ) (U : Link4D N → G) :
    tileSum G m L (tileSquares π s L) U =
      ∑ p : Plaquette4D N, π p.2 * s (plaquetteHolonomy4D U p) := by
  unfold tileSum tileSquares
  calc ∑ t : (∀ κ, ZMod (m κ)), ∑ p : Plaquette4D N,
        π p.2 * tileWgt L p * s (plaquetteHolonomy4D (tilePull L t U) p)
      = ∑ t : (∀ κ, ZMod (m κ)), ∑ ab : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          ∑ x : Site4D N,
            tileWgt L (x, ab) * (π ab * s (plaquetteHolonomy4D U (pullSite L t ab x, ab))) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ab _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        change π ab * tileWgt L (x, ab) * s (plaquetteHolonomy4D (tilePull L t U) (x, ab)) =
          tileWgt L (x, ab) * (π ab * s (plaquetteHolonomy4D U (pullSite L t ab x, ab)))
        rw [s_holonomy_tilePull hs_conj hs_inv]
        ring
    _ = ∑ ab : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ t : (∀ κ, ZMod (m κ)),
          ∑ x : Site4D N,
            tileWgt L (x, ab) * (π ab * s (plaquetteHolonomy4D U (pullSite L t ab x, ab))) :=
        Finset.sum_comm
    _ = ∑ ab : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, ∑ y : Site4D N,
          π ab * s (plaquetteHolonomy4D U (y, ab)) :=
        Finset.sum_congr rfl fun ab _ ↦
          sum_pull_eq hN hm ab fun y ↦ π ab * s (plaquetteHolonomy4D U (y, ab))
    _ = ∑ p : Plaquette4D N, π p.2 * s (plaquetteHolonomy4D U p) := by
        rw [Finset.sum_comm]
        exact (Fintype.sum_prod_type
          (f := fun p : Plaquette4D N ↦ π p.2 * s (plaquetteHolonomy4D U p))).symm

/-- The weighted squares of the closed tile are a continuous function of the configuration. -/
theorem continuous_tileSquares [TopologicalSpace G] [IsTopologicalGroup G]
    [∀ μ, NeZero (N μ)] (π : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ) {s : G → ℝ}
    (hs : Continuous s) (L : ℕ) :
    Continuous (tileSquares (N := N) π s L) := by
  change Continuous fun U : Link4D N → G ↦
    ∑ p : Plaquette4D N, π p.2 * tileWgt L p * s (plaquetteHolonomy4D U p)
  exact continuous_finsetSum _ fun p _ ↦
    continuous_const.mul (hs.comp (continuous_plaquetteHolonomy4D G p))

/-- The coordinates of a square with a weight that is not zero lie in the closed tile. -/
theorem le_of_tileWgt_ne_zero {p : Plaquette4D N} (h : tileWgt L p ≠ 0) (κ : Fin 4) :
    (p.1 κ).val ≤ L ∧ ((κ = p.2.1.1 ∨ κ = p.2.1.2) → (p.1 κ).val < L) := by
  have h1 : (if κ = p.2.1.1 ∨ κ = p.2.1.2 then axisWgt L (p.1 κ).val
      else crossWgt L (p.1 κ).val) ≠ 0 := by
    intro h0
    exact h (Finset.prod_eq_zero (Finset.mem_univ κ) h0)
  by_cases hκ : κ = p.2.1.1 ∨ κ = p.2.1.2
  · rw [ite_eq_left hκ] at h1
    have h2 : (p.1 κ).val < L := by
      by_contra hlt
      exact h1 (ite_eq_right hlt)
    exact ⟨h2.le, fun _ ↦ h2⟩
  · rw [ite_eq_right hκ] at h1
    refine ⟨?_, fun h' ↦ absurd h' hκ⟩
    by_contra hle
    apply h1
    unfold crossWgt
    have ha : ¬ ((p.1 κ).val = 0 ∨ (p.1 κ).val = L) := by omega
    have hb : ¬ (p.1 κ).val < L := by omega
    rw [ite_eq_right ha, ite_eq_right hb]

/-- **THE WEIGHTED SQUARES OF THE CLOSED TILE READ THE LINKS OF THE CLOSED TILE ONLY.** -/
theorem tileSquares_congr [∀ μ, NeZero (N μ)] (hLN : ∀ μ, L < N μ)
    (π : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } → ℝ) (s : G → ℝ) {U V : Link4D N → G}
    (h : ∀ e, closedTileLink L e → U e = V e) :
    tileSquares π s L U = tileSquares π s L V := by
  unfold tileSquares
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h0 : tileWgt L p = 0
  · simp only [h0, mul_zero, zero_mul]
  · obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
    have hab' : a < b := hab
    have hne : a ≠ b := ne_of_lt hab'
    have hx : ∀ κ, (x κ).val ≤ L := fun κ ↦ (le_of_tileWgt_ne_zero h0 κ).1
    have hxa : (x a).val < L := (le_of_tileWgt_ne_zero h0 a).2 (Or.inl rfl)
    have hxb : (x b).val < L := (le_of_tileWgt_ne_zero h0 b).2 (Or.inr rfl)
    have hlta : (x a).val + 1 < N a := by
      have := hLN a
      omega
    have hltb : (x b).val + 1 < N b := by
      have := hLN b
      omega
    have hsa : ∀ κ, (shiftSite4D x a κ).val ≤ L := by
      intro κ
      unfold shiftSite4D
      by_cases hκ : κ = a
      · rw [hκ, Function.update_self, val_add_one_of_lt hlta]
        omega
      · rw [Function.update_of_ne hκ]
        exact hx κ
    have hsb : ∀ κ, (shiftSite4D x b κ).val ≤ L := by
      intro κ
      unfold shiftSite4D
      by_cases hκ : κ = b
      · rw [hκ, Function.update_self, val_add_one_of_lt hltb]
        omega
      · rw [Function.update_of_ne hκ]
        exact hx κ
    have e1 : U (x, a) = V (x, a) := h _ (And.intro hx hxa)
    have e2 : U (shiftSite4D x a, b) = V (shiftSite4D x a, b) := by
      refine h _ (And.intro hsa ?_)
      change (shiftSite4D x a b).val < L
      unfold shiftSite4D
      rw [Function.update_of_ne hne.symm]
      exact hxb
    have e3 : U (shiftSite4D x b, a) = V (shiftSite4D x b, a) := by
      refine h _ (And.intro hsb ?_)
      change (shiftSite4D x b a).val < L
      unfold shiftSite4D
      rw [Function.update_of_ne hne]
      exact hxa
    have e4 : U (x, b) = V (x, b) := h _ (And.intro hx hxb)
    rw [plaquetteHolonomy4D_mk U x hab', plaquetteHolonomy4D_mk V x hab', e1, e2, e3, e4]

end Squares

end

end Aperanton.SquaresOfTheClosedTileWithTheirWeightsAndTheirSumOverTheTiles4D
