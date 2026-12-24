/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WilsonsLawTiltedByItsTimeSquaresIsTheProductOfTheLawsOfTheSlices4D

/-!
# The largest variance of the copies of a function of the closed tile under the law of the slice

Namespace
`Aperanton.LargestVarianceOfTheCopiesOfAFunctionOfTheClosedTileUnderTheLawOfTheSlice4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

The law of the slice `sliceLawMean`, `sliceLawCov` and its form as Wilson's law on a torus
tilted by the time squares, `torusTiltCov_timeSquares_slice` (the module
`WilsonsLawTiltedByItsTimeSquaresIsTheProductOfTheLawsOfTheSlices4D`); the bound of the
variance of the sum of one function of the closed tile at each tile,
`torusTiltCov_arrangement_le` (root 2325); the tiles of the four-torus `tileSite`, `tilePull`,
`closedTileLink` (root 2292); the slice at a time `sliceAt` and the sites `consSite4D`.

## What it proves

1. The tiles of the slice: `tileSite3`, `tilePull3`, `closedTileLink3`, the tiles of the side
   `L` of the three-torus `Ms a = m3 a * L`, a tile of an odd index on an axis mirrored on that
   axis, as on the four-torus.
2. `sliceAt_zero_tilePull`: on `cons4 L0 Ms` with `L0 = 2 * L` and two tiles on the axis `0`,
   the slice at the time `0` of the configuration read from the tile `t` is the slice at the
   time `0` read from the tile of the slice with the indices of `t` on the three axes of the
   slice, for both tiles of the axis `0`.
3. `sliceLawCov_torus_tiles_le`: for a continuous function `F` of the links of the closed tile
   of the slice and numbers `r t` at the tiles of the four-torus, the variance under the law of
   the slice of `∑ t, r t * F (copy at the tile of the slice of t)` is at most
   `(∑ t, r t ^ 2)` times the variance for one tile of the four-torus of the sum of the copies.
4. `sliceLawCov_combination_le`, `sliceLawCov_tile_combination_le`: THE SUM OF THE COPIES OF A
   FUNCTION OF THE CLOSED TILE HAS THE LARGEST VARIANCE FOR ONE TILE UNDER THE LAW OF THE SLICE.
   On a three-torus `Ms a = m3 a * L` with every `m3 a` even, for numbers `ρ t` at the tiles of
   the slice:
   `Var (∑ t, ρ t * F (copy at t)) ≤ (∑ t, ρ t ^ 2) * ((number of tiles)⁻¹ * Var (∑ t, F (copy
   at t)))`, the variances under the law of the slice at the coupling `β`, for every class
   function `s` with `s u⁻¹ = s u`.

## The row

Root 2325 holds this bound under Wilson's law on the four-torus tilted by the copies of a
function of the closed tile. With the tilt by the time squares at the coefficient `-β` that law
is the product of the laws of the slices, and the two tiles of the axis `0` of the torus of the
height `2 * L` read the same slice, so the bound is a bound under the law of one slice with the
constant of the three-torus.

## The constants

The constant `(number of tiles)⁻¹` is that of the tiles of the slice: the four-torus has twice
as many tiles, each number `ρ t` is laid on the two tiles above a tile of the slice in two
halves, and the sum of the copies over the four-torus is twice the sum over the slice.

## The controls

For constant numbers `ρ t = 1` the two sides are equal. For `F` constant both sides are `0`.

## The field it works towards

The rest of the layer at the second rung of SU(2) (`hrest` of root 2405, premise 1 of the
end theorem of root 1594): a bound of the covariances of the copies of a function of a tile of
the slice by the variance of their sum, under the law of the slice.

## The proofs

Statement 2: the time coordinate of the site of a tile at the time `0` is `0` for the tile `0`
and `L + L = L0` for the mirrored tile `1`; on the three axes of the slice the site of the tile
is the site of the tile of the slice. Statement 3: `torusTiltCov_arrangement_le` for the
functions `r t * F (slice at the time 0)` of the closed tile of the four-torus, statement 2, and
`torusTiltCov_timeSquares_slice`. Statement 4: the numbers `ρ t / 2` at the two tiles above a
tile of the slice.
-/

open Function MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.SliceInsertionTrace4D Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.TileInteriorsTranslatesAndTheSusceptibilityFormOfTheCalibratedChessboard4D
open Aperanton.ReflectionPositivityOfTheTiltedLawAtTileFacesAndTheLargestVarianceOfItsCopies4D
open Aperanton.SquaresOfTheClosedTileWithTheirWeightsAndTheirSumOverTheTiles4D
open Aperanton.WilsonsLawTiltedByItsTimeSquaresIsTheProductOfTheLawsOfTheSlices4D

namespace Aperanton.LargestVarianceOfTheCopiesOfAFunctionOfTheClosedTileUnderTheLawOfTheSlice4D

noncomputable section

/-! ## Section 1. The tiles of the slice -/

section Tiles

variable {G : Type*} [Group G] {m3 Ms : Fin 3 → ℕ}

/-- The site of the tile `t` of the slice that corresponds to the site `x` of the base tile: the
tiles with an odd index on an axis are mirrored on that axis. -/
def tileSite3 (L : ℕ) (t : ∀ a, ZMod (m3 a)) (x : Site3D Ms) : Site3D Ms :=
  fun a ↦ if (t a).val % 2 = 1 then tileOff (Ms a) L (t a) + (L : ZMod (Ms a)) - x a
    else tileOff (Ms a) L (t a) + x a

/-- A link of the closed base tile `[0, L]³` of the slice. -/
def closedTileLink3 (L : ℕ) (e : Link3D Ms) : Prop :=
  (∀ a, (e.1 a).val ≤ L) ∧ (e.1 e.2).val < L

/-- The configuration of the slice read from the tile `t`: a link reversed by the map of the
base tile onto the tile carries the inverse. -/
def tilePull3 (L : ℕ) (t : ∀ a, ZMod (m3 a)) (V : Link3D Ms → G) : Link3D Ms → G :=
  fun e ↦ if (t e.2).val % 2 = 1 then
      (V (update (tileSite3 L t e.1) e.2 (tileSite3 L t e.1 e.2 - 1), e.2))⁻¹
    else V (tileSite3 L t e.1, e.2)

end Tiles

/-! ## Section 2. The slice at the time `0` of the configuration read from a tile -/

section Bridge

variable {G : Type*}

/-- A site of the four-torus over a slice, changed on an axis of the slice. -/
theorem update_consSite4D_succ {L0 : ℕ} {Ms : Fin 3 → ℕ} (τ : ZMod L0) (z : Site3D Ms)
    (a : Fin 3) (w : ZMod (Ms a)) :
    update (consSite4D τ z) (Fin.succ a) w = consSite4D τ (update z a w) :=
  (Fin.cons_update (α := fun μ : Fin 4 ↦ ZMod (cons4 L0 Ms μ)) (x := τ) (p := z) (i := a)
    (y := w)).symm

/-- **THE SITE OF A TILE AT THE TIME `0`**: on a torus of the height `2 * L` with two tiles on
the axis `0`, the site of a tile at a site of the time `0` is at the time `0`, over the site of
the tile of the slice. -/
theorem tileSite_consSite4D_zero {L0 : ℕ} {Ms : Fin 3 → ℕ} {m : Fin 4 → ℕ}
    [∀ μ, NeZero (m μ)] {L : ℕ} (hL0 : L0 = 2 * L) (h0 : m 0 = 2) (t : ∀ κ, ZMod (m κ))
    (x : Site3D Ms) :
    tileSite L t (consSite4D (0 : ZMod L0) x) =
      consSite4D (0 : ZMod L0) (tileSite3 L (fun a ↦ t (Fin.succ a)) x) := by
  funext κ
  refine Fin.cases ?_ (fun a ↦ ?_) κ
  · change (if (t 0).val % 2 = 1 then tileOff L0 L (t 0) + (L : ZMod L0) - (0 : ZMod L0)
      else tileOff L0 L (t 0) + (0 : ZMod L0)) = 0
    have hv : (t 0).val < 2 := by
      have := ZMod.val_lt (t 0)
      omega
    by_cases hp : (t 0).val % 2 = 1
    · have h1 : (t 0).val = 1 := by omega
      have e : 1 * L + L = L0 := by
        rw [hL0]
        ring
      rw [ite_eq_left hp]
      unfold tileOff
      rw [h1, sub_zero, ← Nat.cast_add, e, ZMod.natCast_self]
    · have h1 : (t 0).val = 0 := by omega
      rw [ite_eq_right hp]
      unfold tileOff
      rw [h1, add_zero, Nat.zero_mul, Nat.cast_zero]
  · rfl

/-- **THE SLICE AT THE TIME `0` OF THE CONFIGURATION READ FROM A TILE** is the slice at the time
`0` read from the tile of the slice. -/
theorem sliceAt_zero_tilePull [Group G] {L0 : ℕ} {Ms : Fin 3 → ℕ}
    {m : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ} (hL0 : L0 = 2 * L) (h0 : m 0 = 2)
    (t : ∀ κ, ZMod (m κ)) (U : Link4D (cons4 L0 Ms) → G) :
    sliceAt 0 (tilePull L t U) = tilePull3 L (fun a ↦ t (Fin.succ a)) (sliceAt 0 U) := by
  funext e
  obtain ⟨x, a⟩ := e
  obtain ⟨z, hzdef⟩ : ∃ z : Site3D Ms, z = tileSite3 L (fun a ↦ t (Fin.succ a)) x := ⟨_, rfl⟩
  have hz : tileSite L t (consSite4D (0 : ZMod L0) x) = consSite4D (0 : ZMod L0) z := by
    rw [hzdef]
    exact tileSite_consSite4D_zero hL0 h0 t x
  change tilePull L t U (consSite4D 0 x, Fin.succ a) =
    (if (t (Fin.succ a)).val % 2 = 1 then
      (U (consSite4D 0 (update (tileSite3 L (fun a ↦ t (Fin.succ a)) x) a
        (tileSite3 L (fun a ↦ t (Fin.succ a)) x a - 1)), Fin.succ a))⁻¹
    else U (consSite4D 0 (tileSite3 L (fun a ↦ t (Fin.succ a)) x), Fin.succ a))
  rw [← hzdef]
  by_cases hp : (t (Fin.succ a)).val % 2 = 1
  · rw [ite_eq_left hp, tilePull_odd hp, hz]
    exact congrArg (fun y : Site4D (cons4 L0 Ms) ↦ (U (y, Fin.succ a))⁻¹)
      (update_consSite4D_succ (0 : ZMod L0) z a (z a - 1))
  · rw [ite_eq_right hp, tilePull_even hp, hz]

/-- A link of the closed tile of the slice at the time `0` is a link of the closed tile of the
four-torus. -/
theorem closedTileLink_consSite4D_zero {L0 : ℕ} {Ms : Fin 3 → ℕ} {L : ℕ}
    {e : Link3D Ms} (he : closedTileLink3 L e) :
    closedTileLink L ((consSite4D (0 : ZMod L0) e.1, Fin.succ e.2) : Link4D (cons4 L0 Ms)) := by
  obtain ⟨h1, h2⟩ := he
  refine And.intro (fun κ ↦ ?_) h2
  refine Fin.cases ?_ (fun a ↦ ?_) κ
  · change (0 : ZMod L0).val ≤ L
    rw [ZMod.val_zero]
    exact Nat.zero_le L
  · exact h1 a

end Bridge

/-! ## Section 3. The covariance of a multiple -/

section Multiple

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

omit [T2Space G] [SecondCountableTopology G] in
theorem sliceLawMean_const_mul (s : G → ℝ) (β : ℝ) (c : ℝ) (f : (Link3D Ms → G) → ℝ) :
    sliceLawMean s β (fun V ↦ c * f V) = c * sliceLawMean s β f := by
  have e : (fun V : Link3D Ms → G ↦ spatW G (wilsonP s β) V * (c * f V)) =
      fun V ↦ c * (spatW G (wilsonP s β) V * f V) := by
    funext V
    ring
  change (∫ V, spatW G (wilsonP s β) V * (c * f V) ∂(sliceHaar3D G Ms)) /
      (∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms)) =
    c * ((∫ V, spatW G (wilsonP s β) V * f V ∂(sliceHaar3D G Ms)) /
      ∫ V, spatW G (wilsonP s β) V ∂(sliceHaar3D G Ms))
  rw [e, integral_const_mul, mul_div_assoc]

omit [T2Space G] [SecondCountableTopology G] in
theorem sliceLawCov_const_mul (s : G → ℝ) (β : ℝ) (c : ℝ) (f : (Link3D Ms → G) → ℝ) :
    sliceLawCov s β (fun V ↦ c * f V) (fun V ↦ c * f V) = c ^ 2 * sliceLawCov s β f f := by
  have e : (fun V : Link3D Ms → G ↦ c * f V * (c * f V)) = fun V ↦ c ^ 2 * (f V * f V) := by
    funext V
    ring
  change sliceLawMean s β (fun V ↦ c * f V * (c * f V)) -
      sliceLawMean s β (fun V ↦ c * f V) * sliceLawMean s β (fun V ↦ c * f V) =
    c ^ 2 * (sliceLawMean s β (fun V ↦ f V * f V) - sliceLawMean s β f * sliceLawMean s β f)
  rw [e, sliceLawMean_const_mul, sliceLawMean_const_mul]
  ring

end Multiple

/-! ## Section 4. The variance of a combination of the copies -/

section Variance

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE VARIANCE OF A COMBINATION OF THE COPIES, THE NUMBERS AT THE TILES OF THE FOUR-TORUS.**
Under the law of the slice, the variance of the combination of the copies of `F` with the
numbers `r t` is at most the sum of the `r t ^ 2` times the variance for one tile of the
four-torus of the sum of the copies. -/
theorem sliceLawCov_torus_tiles_le {L0 : ℕ} [NeZero L0] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]
    {m n : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ}
    (hN : ∀ μ, cons4 L0 Ms μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ) (h0 : m 0 = 2)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {F : (Link3D Ms → G) → ℝ} (hF : Continuous F)
    (hF_loc : ∀ V W : Link3D Ms → G, (∀ e, closedTileLink3 L e → V e = W e) → F V = F W)
    (r : (∀ κ, ZMod (m κ)) → ℝ) :
    sliceLawCov s β (fun V ↦ ∑ t, r t * F (tilePull3 L (fun a ↦ t (Fin.succ a)) V))
        (fun V ↦ ∑ t, r t * F (tilePull3 L (fun a ↦ t (Fin.succ a)) V)) ≤
      (∑ t, r t ^ 2) * ((Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ *
        sliceLawCov s β
          (fun V ↦ ∑ t : (∀ κ, ZMod (m κ)), F (tilePull3 L (fun a ↦ t (Fin.succ a)) V))
          (fun V ↦ ∑ t : (∀ κ, ZMod (m κ)), F (tilePull3 L (fun a ↦ t (Fin.succ a)) V))) := by
  have hL0 : L0 = 2 * L := by
    have h := hN 0
    rw [h0] at h
    exact h
  have hm2 : ∀ μ, 2 ≤ m μ := fun μ ↦ by
    have h1 := hm μ
    have h2 := NeZero.ne (m μ)
    omega
  have hLN : ∀ μ, L < cons4 L0 Ms μ := fun μ ↦ by
    have hL := side_pos (hN μ)
    rw [hN μ]
    calc L < 2 * L := by omega
      _ ≤ m μ * L := Nat.mul_le_mul_right L (hm2 μ)
  obtain ⟨fS, hfS⟩ : ∃ fS : (Link3D Ms → G) → ℝ, fS = fun V ↦
      ∑ t, r t * F (tilePull3 L (fun a ↦ t (Fin.succ a)) V) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Link3D Ms → G) → ℝ, Φ = fun V ↦
      ∑ t : (∀ κ, ZMod (m κ)), F (tilePull3 L (fun a ↦ t (Fin.succ a)) V) := ⟨_, rfl⟩
  rw [← hfS, ← hΦ]
  have e1 : ∀ U : Link4D (cons4 L0 Ms) → G,
      ∑ t, r t * F (sliceAt 0 (tilePull L t U)) = fS (sliceAt 0 U) := by
    intro U
    rw [hfS]
    simp only [sliceAt_zero_tilePull hL0 h0]
  have e2 : ∀ (t : ∀ κ, ZMod (m κ)) (U : Link4D (cons4 L0 Ms) → G),
      tileSum G m L (fun U ↦ r t * F (sliceAt 0 U)) U = r t * Φ (sliceAt 0 U) := by
    intro t U
    rw [hΦ]
    unfold tileSum
    simp only [sliceAt_zero_tilePull hL0 h0, Finset.mul_sum]
  have hloc : ∀ U V : Link4D (cons4 L0 Ms) → G, (∀ e, closedTileLink L e → U e = V e) →
      F (sliceAt 0 U) = F (sliceAt 0 V) := fun U V hUV ↦
    hF_loc _ _ fun e he ↦ hUV _ (closedTileLink_consSite4D_zero he)
  have h : torusTiltCov s β (tileSum G m L (tileSquares timeInd s L)) (-β)
        (fun U : Link4D (cons4 L0 Ms) → G ↦ ∑ t, r t * F (sliceAt 0 (tilePull L t U)))
        (fun U : Link4D (cons4 L0 Ms) → G ↦ ∑ t, r t * F (sliceAt 0 (tilePull L t U))) ≤
      ∑ t : (∀ κ, ZMod (m κ)), (Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ *
        torusTiltCov s β (tileSum G m L (tileSquares timeInd s L)) (-β)
          (tileSum G m L (fun U : Link4D (cons4 L0 Ms) → G ↦ r t * F (sliceAt 0 U)))
          (tileSum G m L (fun U : Link4D (cons4 L0 Ms) → G ↦ r t * F (sliceAt 0 U))) :=
    torusTiltCov_arrangement_le hN hm hs hs_conj hs_inv β
      (continuous_tileSquares timeInd hs L)
      (fun U V hUV ↦ tileSquares_congr hLN timeInd s hUV) (-β)
      (fun t U ↦ r t * F (sliceAt 0 U))
      (fun t ↦ continuous_const.mul (hF.comp (continuous_sliceAt 0)))
      (fun t U V hUV ↦ by rw [hloc U V hUV])
  have hL : torusTiltCov s β (tileSum G m L (tileSquares timeInd s L)) (-β)
        (fun U : Link4D (cons4 L0 Ms) → G ↦ ∑ t, r t * F (sliceAt 0 (tilePull L t U)))
        (fun U : Link4D (cons4 L0 Ms) → G ↦ ∑ t, r t * F (sliceAt 0 (tilePull L t U))) =
      sliceLawCov s β fS fS := by
    rw [funext e1]
    exact torusTiltCov_timeSquares_slice hN hm2 hs hs_conj hs_inv β fS fS
  have hR : ∀ t : (∀ κ, ZMod (m κ)),
      torusTiltCov s β (tileSum G m L (tileSquares timeInd s L)) (-β)
          (tileSum G m L (fun U : Link4D (cons4 L0 Ms) → G ↦ r t * F (sliceAt 0 U)))
          (tileSum G m L (fun U : Link4D (cons4 L0 Ms) → G ↦ r t * F (sliceAt 0 U))) =
        r t ^ 2 * sliceLawCov s β Φ Φ := by
    intro t
    rw [funext (e2 t),
      torusTiltCov_timeSquares_slice hN hm2 hs hs_conj hs_inv β (fun V ↦ r t * Φ V)
        (fun V ↦ r t * Φ V)]
    exact sliceLawCov_const_mul s β (r t) Φ
  rw [hL] at h
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hR t]
  ring

/-- A sum over the tiles of the four-torus of a function of their indices on the axes of the
slice is the number of the tiles of the axis `0` times the sum over the tiles of the slice. -/
theorem sum_tiles_tail {m : Fin 4 → ℕ} [∀ μ, NeZero (m μ)]
    (φ : (∀ a : Fin 3, ZMod (m (Fin.succ a))) → ℝ) :
    ∑ t : (∀ κ, ZMod (m κ)), φ (fun a ↦ t (Fin.succ a)) =
      (Fintype.card (ZMod (m 0)) : ℝ) * ∑ t' : (∀ a : Fin 3, ZMod (m (Fin.succ a))), φ t' := by
  rw [← (Fin.consEquiv (fun κ : Fin 4 ↦ ZMod (m κ))).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.cons_succ, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

/-- **THE SUM OF THE COPIES HAS THE LARGEST VARIANCE FOR ONE TILE UNDER THE LAW OF THE SLICE.**
The numbers `ρ t` at the tiles of the slice, the slice under a torus of the height `2 * L`. -/
theorem sliceLawCov_combination_le {L0 : ℕ} [NeZero L0] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]
    {m n : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ}
    (hN : ∀ μ, cons4 L0 Ms μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ) (h0 : m 0 = 2)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {F : (Link3D Ms → G) → ℝ} (hF : Continuous F)
    (hF_loc : ∀ V W : Link3D Ms → G, (∀ e, closedTileLink3 L e → V e = W e) → F V = F W)
    (ρ : (∀ a : Fin 3, ZMod (m (Fin.succ a))) → ℝ) :
    sliceLawCov s β (fun V ↦ ∑ t', ρ t' * F (tilePull3 L t' V))
        (fun V ↦ ∑ t', ρ t' * F (tilePull3 L t' V)) ≤
      (∑ t', ρ t' ^ 2) * ((Fintype.card (∀ a : Fin 3, ZMod (m (Fin.succ a))) : ℝ)⁻¹ *
        sliceLawCov s β
          (fun V ↦ ∑ t' : (∀ a : Fin 3, ZMod (m (Fin.succ a))), F (tilePull3 L t' V))
          (fun V ↦ ∑ t' : (∀ a : Fin 3, ZMod (m (Fin.succ a))), F (tilePull3 L t' V))) := by
  have hc : (Fintype.card (ZMod (m 0)) : ℝ) = 2 := by
    rw [ZMod.card, h0]
    norm_num
  have hA : (fun V : Link3D Ms → G ↦ ∑ t : (∀ κ, ZMod (m κ)),
        ρ (fun a ↦ t (Fin.succ a)) / 2 * F (tilePull3 L (fun a ↦ t (Fin.succ a)) V)) =
      fun V ↦ ∑ t', ρ t' * F (tilePull3 L t' V) := by
    funext V
    rw [sum_tiles_tail (m := m) (fun t' ↦ ρ t' / 2 * F (tilePull3 L t' V)), hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t' _ ↦ by ring
  have hB : (fun V : Link3D Ms → G ↦ ∑ t : (∀ κ, ZMod (m κ)),
        F (tilePull3 L (fun a ↦ t (Fin.succ a)) V)) =
      fun V ↦ 2 * ∑ t' : (∀ a : Fin 3, ZMod (m (Fin.succ a))), F (tilePull3 L t' V) := by
    funext V
    rw [sum_tiles_tail (m := m) (fun t' ↦ F (tilePull3 L t' V)), hc]
  have hS : ∑ t : (∀ κ, ZMod (m κ)), (ρ (fun a ↦ t (Fin.succ a)) / 2) ^ 2 =
      (∑ t', ρ t' ^ 2) / 2 := by
    rw [sum_tiles_tail (m := m) (fun t' ↦ (ρ t' / 2) ^ 2), hc, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t' _ ↦ by ring
  have hcard : (Fintype.card (∀ κ, ZMod (m κ)) : ℝ) =
      2 * (Fintype.card (∀ a : Fin 3, ZMod (m (Fin.succ a))) : ℝ) := by
    have h := sum_tiles_tail (m := m) (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    rw [h, hc]
  have h := sliceLawCov_torus_tiles_le hN hm h0 hs hs_conj hs_inv β hF hF_loc
    (fun t ↦ ρ (fun a ↦ t (Fin.succ a)) / 2)
  rw [hA, hB, hS, hcard, sliceLawCov_const_mul] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- **THE SAME BOUND FOR A THREE-TORUS OF TILES**: `Ms a = m3 a * L` with every `m3 a` even. -/
theorem sliceLawCov_tile_combination_le {Ms m3 n3 : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]
    [∀ a, NeZero (m3 a)] {L : ℕ} (hMs : ∀ a, Ms a = m3 a * L) (hm3 : ∀ a, m3 a = 2 * n3 a)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {F : (Link3D Ms → G) → ℝ} (hF : Continuous F)
    (hF_loc : ∀ V W : Link3D Ms → G, (∀ e, closedTileLink3 L e → V e = W e) → F V = F W)
    (ρ : (∀ a : Fin 3, ZMod (m3 a)) → ℝ) :
    sliceLawCov s β (fun V ↦ ∑ t, ρ t * F (tilePull3 L t V))
        (fun V ↦ ∑ t, ρ t * F (tilePull3 L t V)) ≤
      (∑ t, ρ t ^ 2) * ((Fintype.card (∀ a : Fin 3, ZMod (m3 a)) : ℝ)⁻¹ *
        sliceLawCov s β (fun V ↦ ∑ t : (∀ a : Fin 3, ZMod (m3 a)), F (tilePull3 L t V))
          (fun V ↦ ∑ t : (∀ a : Fin 3, ZMod (m3 a)), F (tilePull3 L t V))) := by
  have hL : 0 < L := side_pos (hMs 0)
  have : NeZero (2 * L) := ⟨by omega⟩
  have hN : ∀ μ, cons4 (2 * L) Ms μ = cons4 2 m3 μ * L := by
    intro μ
    refine Fin.cases ?_ (fun a ↦ ?_) μ
    · rfl
    · exact hMs a
  have hm : ∀ μ, cons4 2 m3 μ = 2 * cons4 1 n3 μ := by
    intro μ
    refine Fin.cases ?_ (fun a ↦ ?_) μ
    · rfl
    · exact hm3 a
  exact sliceLawCov_combination_le (L0 := 2 * L) (m := cons4 2 m3) (n := cons4 1 n3)
    hN hm rfl hs hs_conj hs_inv β hF hF_loc ρ

end Variance

end

end Aperanton.LargestVarianceOfTheCopiesOfAFunctionOfTheClosedTileUnderTheLawOfTheSlice4D
