/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
import Aperanton.TheHeightsAndTheNumberOfTheTilesOfABoxOnFourAxes4D
import Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D
/-!
# A function small near the unit field changes by a small multiple of the energy near the change

Namespace
`Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D`.

## What it binds

A function `Φ` of the link fields of a torus of four dimensions with values in a group, the lengths
read by a homomorphism `ρ` into the elements of a normed ring that raise no norm (`offOne ρ g`, the
norm of `ρ g - 1`). `Φ` is unchanged by gauge transformations, translations and reflections, has the
exchange for one link and for a set of links (`LinkExchange`, `BoxExchange`), and is SMALL NEAR THE
UNIT FIELD (`SmallNearUnit`): on a field with squares of a length of at most `s ≤ t` and links of at
most `6 l s` it differs from its value at the unit field by at most `H s ^ 2` for each link. Two
fields `U`, `U'` are `t`-clean on a box and differ in its inner part only.

## What it proves

1. `isLength_offOne`, `exists_gauge_on_box`: A CLEAN FIELD IS SMALL IN ONE GAUGE ON A SMALL BOX:
   `s`-clean on a box with at most `L` links a side, it is within `3 L s` of the unit after the
   gauge transformation by the combs from one corner.
2. `exists_size`: a clean field on a set is `s`-clean there for a number `s` whose square is at most
   the energy of the field on the set.
3. `abs_tile_sub_le`: THE VALUE ON A TILE is within `H` times the energy of the field on the box of
   the tile of the value at the unit field, for each link of the torus.
4. `abs_tile_diff_le`: TWO FIELDS ON ONE TILE: the two values are equal if the fields agree there,
   and else within the energies near the change.
5. `card_layerLinks_mul_le`, `card_links_eq`: the number of the links of a layer, and of the torus
   by the number of the copies of the box.
6. `abs_sub_le_energy`: THE CHANGE OF `Φ` IS A SMALL MULTIPLE OF THE ENERGY NEAR THE CHANGE:
   `Φ U' - Φ U` is at most `26244 l ^ 4 H` times the energy of the two fields on the squares within
   two cells of a link on which they differ, up to the errors of the exchange.

## The proof

The change of `Φ` is read off the tiles (set 1222tb). On a tile the pull-back of the field is a
clean field on the whole torus that reads the box of the tile only; in one gauge it is near the unit
field, and the bound by the square of the size is asked along such fields alone. The square of the
size is at most the energy on the box. Every square lies in few tiles (set 1222td), and the number
of the links of the torus by the number of the copies is `4 ((K + 1) l) ^ 4`, which the count of the
tiles brings back to `4 l ^ 4`.

## The row

The action of a level is the form of the tower at the unit field plus a function with a small second
derivative at the unit field and a bounded third one at clean fields. The second part is small near
the unit field in the sense of `SmallNearUnit`, with `H` the coupling times the clean threshold and
powers of the logarithm. With this module it is a small part of the energy, on boxes of every size.

## The constants at the values the hypotheses force

`26244 = 4 * 9 ^ 4`. With `X = J + 1` for a side `2 ^ J` of a step, `l` a power of `X` and `H` the
coupling times the clean threshold `t` and a power of `X`, the factor is `t` times a power of `X`
below the coupling; the clean threshold is a high negative power of `X`. The errors carry powers of
the box and of `l` in front of the numbers of the exchange, which are below every power of the
coupling.

## The controls

Equal fields: the energy near the change is that of no square, and both sides are the errors. The
sum of the squares of the lengths of the squares, times `H`, is small near the unit field in this
sense and changes by the size of the bound. The forged claim leaves the length of a cell out.

## The field it works towards

The comparison of the actions of two clean fields of a level that agree off a box, for the chance of
a rough place at the next level and the exchange of outsides (roots 2982, 3002) in the second
hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`isLength_offOne`; `baseBox`; `mem_baseBox`; `cell_eq_loop`; `exists_gauge_on_box`;
`length_pullBack_le`; `squaresIn`; `exists_size`; `SmallNearUnit`; `wordBox_eq`; `wordBox_subset`;
`abs_tile_sub_le`; `within_of_wordBox`; `hit_of_wordBox`; `abs_tile_diff_le`;
`card_layerLinks_mul_le`; `card_links_eq`; `abs_sub_le_energy`.

## The domain of the statements

Every group with a homomorphism into the elements of a normed ring that raise no norm, SU(2) with
its unit quaternions among them (`quatHom`, root 2965); tori whose sides are multiples of the period
of the run through the box; every function with the listed properties.
-/

set_option autoImplicit false

namespace Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.MovingMirror4D (IsLength loop loop_swap Clean clean_iff)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (TwoSided offOne offOne_nonneg
  squareHol_one cell)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
  (offOne_inv_eq norm_sub_mul_mul_le pt shift_pt comb mix rel rel_pt strip offOne_loop_le
  card_above_le)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.AFunctionOfCleanFieldsWithFallingMixedDifferencesIsAClosedLawOfWords4D
open Aperanton.TwoFieldsOnTheRunsThroughABoxAreComparedByTheirTilesOnFourAxes4D
open Aperanton.TheHeightsAndTheNumberOfTheTilesOfABoxOnFourAxes4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D

/-! ## Section 1. A clean field is small in one gauge on a small box -/

section Gauge

variable {G : Type*} [Group G] {M : Type*} [NormedRing M] {ρ : G →* M}

/-- The distance from the unit under a homomorphism into elements that raise no norm is a length. -/
theorem isLength_offOne (hρ : ∀ g, TwoSided (ρ g)) : IsLength (offOne ρ) where
  one := by
    unfold offOne
    rw [map_one, sub_self, norm_zero]
  inv g := offOne_inv_eq hρ g
  mul g h := by
    have e : ρ (g * h) - 1 = (ρ g - 1) * ρ h + (ρ h - 1) := by
      rw [map_mul, sub_mul, one_mul]
      abel
    unfold offOne
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add ((hρ h).2 _) le_rfl)
  conj g h := by
    have key : ∀ g h : G, offOne ρ (h * g * h⁻¹) ≤ offOne ρ g := by
      intro g h
      have h1 := norm_sub_mul_mul_le hρ h h⁻¹ g 1
      rwa [mul_one, mul_inv_cancel, map_one] at h1
    refine le_antisymm (key g h) ?_
    have h2 := key (h * g * h⁻¹) h⁻¹
    rwa [show h⁻¹ * (h * g * h⁻¹) * h⁻¹⁻¹ = g by group] at h2

variable {N : Fin 4 → ℕ}

/-- The box of the sites with coordinates from `0` to `n κ` from the base site `x₀`. -/
def baseBox (x₀ : Site4D N) (n : Fin 4 → ℕ) : Set (Site4D N) :=
  {z | ∃ a, (∀ κ, a κ ≤ n κ) ∧ z = pt x₀ a}

theorem mem_baseBox {x₀ : Site4D N} {n a : Fin 4 → ℕ} (h : ∀ κ, a κ ≤ n κ) :
    pt x₀ a ∈ baseBox x₀ n := by
  unfold baseBox
  exact ⟨a, h, rfl⟩

theorem cell_eq_loop (U : Link4D N → G) (x : Site4D N) (μ ν : Fin 4) :
    cell ρ U x μ ν = offOne ρ (loop U x μ ν) :=
  congrArg (offOne ρ) (squareHol_one U x μ ν)

/-- **A CLEAN FIELD IS SMALL IN ONE GAUGE ON A SMALL BOX**: `s`-clean on a box with at most `L`
    links a side, it is within `3 L s` of the unit after the gauge transformation by the combs. -/
theorem exists_gauge_on_box (hρ : ∀ g, TwoSided (ρ g)) (U : Link4D N → G) (x₀ : Site4D N)
    {n : Fin 4 → ℕ} (hn : ∀ κ, n κ + 1 < N κ) {L : ℕ} (hL : ∀ κ, n κ ≤ L) {s : ℝ} (h0 : 0 ≤ s)
    (hU : CleanOn (offOne ρ) s (baseBox x₀ n) U) :
    ∃ g : Site4D N → G, ∀ z ν, z ∈ baseBox x₀ n → shiftSite4D z ν ∈ baseBox x₀ n →
      offOne ρ (gaugeTransform4D g U (z, ν)) ≤ 3 * (L * s) := by
  refine ⟨fun z ↦ comb U x₀ (fun _ ↦ 0) (rel x₀ z) 4, fun z i hz hz' ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := hz
  obtain ⟨b, hb, hab⟩ := hz'
  have ra : rel x₀ (pt x₀ a) = a := rel_pt x₀ fun κ ↦ by
    have h1 := ha κ
    have h2 := hn κ
    omega
  have h1 : ∀ κ, Function.update a i (a i + 1) κ < N κ := by
    intro κ
    have h2 := hn κ
    by_cases hκ : κ = i
    · subst hκ
      rw [Function.update_self]
      have h3 := ha κ
      omega
    · rw [Function.update_of_ne hκ]
      have h3 := ha κ
      omega
  have rb : rel x₀ (shiftSite4D (pt x₀ a) i) = Function.update a i (a i + 1) := by
    rw [shift_pt]
    exact rel_pt x₀ h1
  have eb : b = Function.update a i (a i + 1) := by
    rw [← rb, hab]
    exact (rel_pt x₀ fun κ ↦ by
      have h2 := hb κ
      have h3 := hn κ
      omega).symm
  have hi : a i + 1 ≤ n i := by
    have h2 := hb i
    rwa [eb, Function.update_self] at h2
  have h2 := offOne_loop_le hρ U x₀ i (fun _ ↦ 0) a
  have e1 : gaugeTransform4D (fun z ↦ comb U x₀ (fun _ ↦ 0) (rel x₀ z) 4) U (pt x₀ a, i) =
      comb U x₀ (fun _ ↦ 0) a 4 * U (pt x₀ a, i) *
        (comb U x₀ (fun _ ↦ 0) (Function.update a i (a i + 1)) 4)⁻¹ := by
    change comb U x₀ (fun _ ↦ 0) (rel x₀ (pt x₀ a)) 4 * U (pt x₀ a, i) *
      (comb U x₀ (fun _ ↦ 0) (rel x₀ (shiftSite4D (pt x₀ a) i)) 4)⁻¹ = _
    rw [ra, rb]
  rw [e1]
  refine h2.trans ?_
  -- every strip holds at most `L` squares of the box
  have h3 : ∀ κ ∈ univ.filter (fun κ : Fin 4 ↦ i < κ),
      strip ρ U x₀ i (fun _ ↦ 0) a κ ≤ L * s := by
    intro κ hκ
    have hik : i < κ := (mem_filter.mp hκ).2
    have h4 : ∀ j ∈ Ico (min 0 (a κ)) (max 0 (a κ)),
        cell ρ U (pt x₀ (Function.update (mix (κ : ℕ) a fun _ ↦ 0) κ j)) κ i ≤ s := by
      intro j hj
      have h5 := mem_Ico.mp hj
      have hj1 : j < a κ := by omega
      obtain ⟨c, hc⟩ : ∃ c, c = Function.update (mix (κ : ℕ) a fun _ ↦ 0) κ j := ⟨_, rfl⟩
      have cκ : c κ = j := by rw [hc, Function.update_self]
      have ci : c i = a i := by
        rw [hc, Function.update_of_ne hik.ne]
        change (if (i : ℕ) < (κ : ℕ) then a i else 0) = a i
        exact ite_eq_left (Fin.lt_def.mp hik)
      have cn : ∀ μ, c μ ≤ n μ := by
        intro μ
        rw [hc]
        by_cases hμ : μ = κ
        · rw [hμ, Function.update_self]
          have h6 := ha κ
          omega
        · rw [Function.update_of_ne hμ]
          change (if (μ : ℕ) < (κ : ℕ) then a μ else 0) ≤ n μ
          split_ifs
          · exact ha μ
          · exact Nat.zero_le _
      have up : ∀ {d : Fin 4 → ℕ} (μ : Fin 4), (∀ ν, d ν ≤ n ν) → d μ + 1 ≤ n μ →
          ∀ ν, Function.update d μ (d μ + 1) ν ≤ n ν := by
        intro d μ hd hμ ν
        by_cases hν : ν = μ
        · rw [hν, Function.update_self]
          exact hμ
        · rw [Function.update_of_ne hν]
          exact hd ν
      have hκn : c κ + 1 ≤ n κ := by
        rw [cκ]
        have h6 := ha κ
        omega
      have hin : c i + 1 ≤ n i := by
        rw [ci]
        exact hi
      rw [← hc, cell_eq_loop]
      have m1 : shiftSite4D (pt x₀ c) κ ∈ baseBox x₀ n := by
        rw [shift_pt]
        exact mem_baseBox (up κ cn hκn)
      have m2 : shiftSite4D (pt x₀ c) i ∈ baseBox x₀ n := by
        rw [shift_pt]
        exact mem_baseBox (up i cn hin)
      have m3 : shiftSite4D (shiftSite4D (pt x₀ c) κ) i ∈ baseBox x₀ n := by
        rw [shift_pt, shift_pt]
        refine mem_baseBox (up i (up κ cn hκn) ?_)
        rw [Function.update_of_ne hik.ne]
        exact hin
      exact hU (pt x₀ c) κ i hik.ne' (mem_baseBox cn) m1 m2 m3
    unfold strip
    refine (sum_le_sum h4).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) h0
    have h6 := ha κ
    have h7 := hL κ
    omega
  refine (sum_le_card_nsmul _ _ _ h3).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg L) h0)
  calc ((univ.filter fun κ : Fin 4 ↦ i < κ).card : ℝ) ≤ ((3 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (card_above_le i)
    _ = 3 := Nat.cast_ofNat

end Gauge

/-! ## Section 2. The value on a tile -/

section Tile

variable {N' N : Fin 4 → ℕ} {G : Type*} [Group G] {δ : G → ℝ}

/-- The links of a pull-back are as near to the unit as those of the field on the image. -/
theorem length_pullBack_le (hδ : IsLength δ) {φ : CoordMap N' N} (hφ : FitMap φ)
    {A : Set (Site4D N)} (hA : ∀ x, onSites φ x ∈ A) {W : Link4D N → G} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z ν, z ∈ A → shiftSite4D z ν ∈ A → δ (W (z, ν)) ≤ r) (e : Link4D N') :
    δ (pullBack φ W e) ≤ r := by
  obtain ⟨x, μ⟩ := e
  have g := goes_onSites hφ x μ
  have h1 := hA x
  have h2 := hA (shiftSite4D x μ)
  change δ (moveVal W (φ.dir μ (x μ)) (onSites φ x) (onSites φ (shiftSite4D x μ)) μ) ≤ r
  cases hd : φ.dir μ (x μ) with
  | up =>
    rw [hd] at g
    have e1 : onSites φ (shiftSite4D x μ) = shiftSite4D (onSites φ x) μ := g
    exact h _ μ h1 (by rw [← e1]; exact h2)
  | stay =>
    change δ 1 ≤ r
    rw [hδ.one]
    exact hr
  | down =>
    rw [hd] at g
    have e1 : onSites φ x = shiftSite4D (onSites φ (shiftSite4D x μ)) μ := g
    change δ (W (onSites φ (shiftSite4D x μ), μ))⁻¹ ≤ r
    rw [hδ.inv]
    exact h _ μ h2 (by rw [← e1]; exact h1)

/-- The squares with all corners in a set. -/
def squaresIn (A : Set (Site4D N)) (p : Plaquette4D N) : Prop :=
  p.1 ∈ A ∧ shiftSite4D p.1 p.2.1.1 ∈ A ∧ shiftSite4D p.1 p.2.1.2 ∈ A ∧
    shiftSite4D (shiftSite4D p.1 p.2.1.1) p.2.1.2 ∈ A

/-- **THE SIZE OF A CLEAN FIELD ON A SET**: a field that is `t`-clean on a set is `s`-clean there
    for a number `s ≤ t` whose square is at most the sum of the squares of the lengths of its
    squares there. -/
theorem exists_size [∀ κ, NeZero (N κ)] (hδ : IsLength δ) {t : ℝ} (h0 : 0 ≤ t)
    {A : Set (Site4D N)} {U : Link4D N → G} (hU : CleanOn δ t A U) {S : Finset (Plaquette4D N)}
    (hS : ∀ p, squaresIn A p → p ∈ S) : ∃ s, 0 ≤ s ∧ s ≤ t ∧ CleanOn δ s A U ∧
      s ^ 2 ≤ ∑ p ∈ S, δ (plaquetteHolonomy4D U p) ^ 2 := by
  classical
  have up : ∀ {s : ℝ}, (∀ p, squaresIn A p → δ (plaquetteHolonomy4D U p) ≤ s) →
      CleanOn δ s A U := by
    intro s hs x μ ν hne h1 h2 h3 h4
    rcases lt_or_gt_of_ne hne with h | h
    · exact hs (x, ⟨(μ, ν), h⟩) ⟨h1, h2, h3, h4⟩
    · have h5 : δ (loop U x ν μ) ≤ s := hs (x, ⟨(ν, μ), h⟩) ⟨h1, h3, h2, by
        rw [← shiftSite4D_comm x hne]
        exact h4⟩
      rw [loop_swap, hδ.inv] at h5
      exact h5
  have down : ∀ p, squaresIn A p → δ (plaquetteHolonomy4D U p) ≤ t := by
    intro p hp
    exact hU p.1 p.2.1.1 p.2.1.2 p.2.2.ne hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  rcases (S.filter fun p ↦ squaresIn A p).eq_empty_or_nonempty with h | h
  · refine ⟨0, le_rfl, h0, up fun p hp ↦ ?_, ?_⟩
    · have h1 : p ∈ S.filter fun p ↦ squaresIn A p := mem_filter.mpr ⟨hS p hp, hp⟩
      rw [h] at h1
      exact absurd h1 (notMem_empty p)
    · rw [zero_pow two_ne_zero]
      exact sum_nonneg fun p _ ↦ sq_nonneg _
  · obtain ⟨q, hq, hmax⟩ := exists_max_image _ (fun p ↦ δ (plaquetteHolonomy4D U p)) h
    obtain ⟨h1, h2⟩ := mem_filter.mp hq
    refine ⟨δ (plaquetteHolonomy4D U q), hδ.nonneg _, down q h2,
      up fun p hp ↦ hmax p (mem_filter.mpr ⟨hS p hp, hp⟩), ?_⟩
    exact single_le_sum (f := fun p ↦ δ (plaquetteHolonomy4D U p) ^ 2)
      (fun p _ ↦ sq_nonneg _) h1

variable [∀ κ, NeZero (N κ)]

/-- **SMALL NEAR THE UNIT FIELD**: on a field with squares of a length of at most `s ≤ t` and links
    of at most `r s` the function differs from its value at the unit field by at most `H s ^ 2` for
    each link. -/
def SmallNearUnit (δ : G → ℝ) (Φ : (Link4D N → G) → ℝ) (H r t : ℝ) : Prop :=
  ∀ (V : Link4D N → G) (s : ℝ), 0 ≤ s → s ≤ t → Clean δ s V → (∀ e, δ (V e) ≤ r * s) →
    |Φ V - Φ fun _ ↦ 1| ≤ H * s ^ 2 * Fintype.card (Link4D N)

end Tile

/-! ## Section 3. The value on a tile is small -/

section Value

variable {N : Fin 4 → ℕ} [∀ κ, NeZero (N κ)] {G : Type*} [Group G] {M : Type*} [NormedRing M]
  {ρ : G →* M} {l K : ℕ} {m r : Fin 4 → ℕ}

omit [∀ κ, NeZero (N κ)] in
/-- The box of four tiles is a box with a base site and at most two cells a side. -/
theorem wordBox_eq (hm : ∀ κ, 0 < m κ) {w : Fin 4 → List (ℕ × Bool)}
    (hw : ∀ κ, IsTile K (m κ) (w κ)) : ∃ (x₀ : Site4D N) (n : Fin 4 → ℕ), (∀ κ, n κ ≤ 2 * l) ∧
      wordBox N l w = baseBox x₀ n := by
  choose a n hn ha using fun κ ↦ tile_span (l := l) (hm κ) (hw κ)
  refine ⟨fun κ ↦ (a κ : ZMod (N κ)), n, hn, Set.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · have h1 : ∀ κ, ∃ v : ℕ, Covers l (w κ) v ∧ z κ = (v : ZMod (N κ)) := hz
    choose v hv hzv using h1
    have h2 : z = pt (fun κ ↦ (a κ : ZMod (N κ))) fun κ ↦ v κ - a κ := by
      funext κ
      change z κ = (a κ : ZMod (N κ)) + ((v κ - a κ : ℕ) : ZMod (N κ))
      rw [← Nat.cast_add, Nat.add_sub_cancel' ((ha κ (v κ)).mp (hv κ)).1, hzv κ]
    rw [h2]
    refine mem_baseBox fun κ ↦ ?_
    have h3 := (ha κ (v κ)).mp (hv κ)
    omega
  · obtain ⟨b, hb, rfl⟩ := hz
    intro κ
    refine ⟨a κ + b κ, (ha κ _).mpr ⟨Nat.le_add_right _ _, Nat.add_le_add_left (hb κ) _⟩, ?_⟩
    change (a κ : ZMod (N κ)) + (b κ : ZMod (N κ)) = ((a κ + b κ : ℕ) : ZMod (N κ))
    rw [Nat.cast_add]

omit [∀ κ, NeZero (N κ)] in
theorem wordBox_subset {w : Fin 4 → List (ℕ × Bool)} (hw : ∀ κ, IsTile K (m κ) (w κ)) :
    wordBox N l w ⊆ heightBox N ((K + 1) * l) := by
  intro z hz κ
  obtain ⟨v, ⟨y, hy, _, h1⟩, h2⟩ := hz κ
  refine ⟨(v : ℤ), ⟨Int.natCast_nonneg v, Nat.cast_le.mpr (h1.trans (tile_below (hw κ) y hy))⟩, ?_⟩
  rw [h2, Int.cast_natCast]

/-- **THE VALUE ON A TILE.** A function that is small near the unit field, unchanged by gauge
    transformations, differs on the pull-back of a clean field by four tiles from its value at the
    unit field by at most `H` times the energy of the field on the box of the tiles, for each link
    of the torus. -/
theorem abs_tile_sub_le (hρ : ∀ g, TwoSided (ρ g)) {t H : ℝ} (h0 : 0 ≤ t) (hH : 0 ≤ H) (hl : 0 < l)
    (T : TileNumbers N l K m r) {Φ : (Link4D N → G) → ℝ}
    (hg : ∀ (g : Site4D N → G) V, Φ (gaugeTransform4D g V) = Φ V)
    (hs : SmallNearUnit (offOne ρ) Φ H (6 * l) t) {U : Link4D N → G}
    (hU : CleanOn (offOne ρ) t (heightBox N ((K + 1) * l)) U) {w : Fin 4 → List (ℕ × Bool)}
    (hw : ∀ κ, IsTile K (m κ) (w κ)) {S : Finset (Plaquette4D N)}
    (hS : ∀ p, squaresIn (wordBox N l w) p → p ∈ S) :
    |wordsValue Φ U l ((K + 1) * l) w - Φ fun _ ↦ 1| ≤ H * Fintype.card (Link4D N) *
      ∑ p ∈ S, offOne ρ (plaquetteHolonomy4D U p) ^ 2 := by
  have hδ := isLength_offOne hρ
  have hm : ∀ κ, 0 < m κ := fun κ ↦ (tileNumbers_pos T κ).1
  obtain ⟨s, s0, s1, s2, s3⟩ := exists_size hδ h0 (cleanOn_mono (wordBox_subset hw) hU) hS
  obtain ⟨x₀, n, hn, eB⟩ := wordBox_eq (N := N) (l := l) hm hw
  have room : ∀ κ, n κ + 1 < N κ := by
    intro κ
    have h1 := T.eight κ
    have h2 : 16 * l ≤ N κ := by
      rw [← T.sides κ]
      exact Nat.mul_le_mul_right l (by omega)
    have h3 := hn κ
    omega
  have s2' := s2
  rw [eB] at s2'
  obtain ⟨g, hg'⟩ := exists_gauge_on_box hρ U x₀ room hn s0 s2'
  rw [← eB] at hg'
  have fit : FitMap (wordsMap N N l ((K + 1) * l) w) :=
    wordsMap_fit hl T.sides fun κ ↦ isTile_closed l (hm κ) (hw κ)
  have mem : ∀ x, onSites (wordsMap N N l ((K + 1) * l) w) x ∈ wordBox N l w :=
    wordsMap_mem_wordBox hl (fun κ ↦ tile_below (hw κ)) fun κ ↦ by
      rw [tile_length (hm κ) (hw κ)]
      exact T.sides κ
  have eV := pullBack_gauge fit g U
  have cV : Clean (offOne ρ) s (pullBack (wordsMap N N l ((K + 1) * l) w)
      (gaugeTransform4D g U)) := by
    rw [eV]
    exact clean_gauge hδ _ ((cleanOn_univ hδ).mp (cleanOn_pullBack hδ s0 s2 fit fun x _ ↦ mem x))
  have h3 : 0 ≤ 3 * (((2 * l : ℕ) : ℝ) * s) :=
    mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) s0)
  have lV : ∀ e, offOne ρ (pullBack (wordsMap N N l ((K + 1) * l) w) (gaugeTransform4D g U) e) ≤
      6 * (l : ℝ) * s := by
    intro e
    refine (length_pullBack_le hδ fit mem h3 hg' e).trans (le_of_eq ?_)
    rw [Nat.cast_mul, Nat.cast_ofNat]
    ring
  have h4 := hs _ s s0 s1 cV lV
  have h5 : Φ (pullBack (wordsMap N N l ((K + 1) * l) w) (gaugeTransform4D g U)) =
      wordsValue Φ U l ((K + 1) * l) w := by
    rw [eV, hg]
    rfl
  rw [h5] at h4
  refine h4.trans ?_
  have hc : (0 : ℝ) ≤ Fintype.card (Link4D N) := Nat.cast_nonneg _
  calc H * s ^ 2 * (Fintype.card (Link4D N) : ℝ) = H * Fintype.card (Link4D N) * s ^ 2 := by ring
    _ ≤ H * Fintype.card (Link4D N) * ∑ p ∈ S, offOne ρ (plaquetteHolonomy4D U p) ^ 2 :=
        mul_le_mul_of_nonneg_left s3 (mul_nonneg hH hc)

end Value

/-! ## Section 4. Two fields on the tiles -/

section Two

variable {N : Fin 4 → ℕ} [∀ κ, NeZero (N κ)] {G : Type*} [Group G] {M : Type*} [NormedRing M]
  {ρ : G →* M} {l K : ℕ} {m r : Fin 4 → ℕ}

omit [∀ κ, NeZero (N κ)] in
/-- Two sites of the box of a tile are at most two cells apart on every axis. -/
theorem within_of_wordBox (hm : ∀ κ, 0 < m κ) {w : Fin 4 → List (ℕ × Bool)}
    (hw : ∀ κ, IsTile K (m κ) (w κ)) {y z : Site4D N} (hy : y ∈ wordBox N l w)
    (hz : z ∈ wordBox N l w) (κ : Fin 4) : Within (2 * l) (y κ) (z κ) := by
  obtain ⟨a, n, hn, ha⟩ := tile_span (l := l) (hm κ) (hw κ)
  obtain ⟨u, hu, hyu⟩ := hy κ
  obtain ⟨v, hv, hzv⟩ := hz κ
  have h1 := (ha u).mp hu
  have h2 := (ha v).mp hv
  rcases Nat.le_total u v with h | h
  · refine ⟨v - u, by omega, Or.inl ?_⟩
    rw [hyu, hzv, ← Nat.cast_add, Nat.add_sub_cancel' h]
  · refine ⟨u - v, by omega, Or.inr ?_⟩
    rw [hyu, hzv, ← Nat.cast_add, Nat.add_sub_cancel' h]

omit [∀ κ, NeZero (N κ)] in
/-- The height of a site of the box of a tile lies in the tile. -/
theorem hit_of_wordBox (hl : 0 < l) (T : TileNumbers N l K m r) {w : Fin 4 → List (ℕ × Bool)}
    (hw : ∀ κ, IsTile K (m κ) (w κ)) {z : Site4D N} (hz : z ∈ wordBox N l w) (κ : Fin 4) :
    hit l (w κ) (z κ).val = 1 := by
  obtain ⟨v, hv, hzv⟩ := hz κ
  have h1 : v < N κ := by
    obtain ⟨y, hy, _, h2⟩ := hv
    have h3 := h2.trans (tile_below (hw κ) y hy)
    have h4 := (tileNumbers_pos T κ).2
    have h5 : (K + 1) * l < N κ := by
      have h6 : 0 < (K + 1) * l := Nat.mul_pos (Nat.succ_pos K) hl
      calc (K + 1) * l < 2 * ((K + 1) * l) * 1 := by omega
        _ ≤ 2 * ((K + 1) * l) * r κ := Nat.mul_le_mul_left _ h4
        _ = N κ := by
          rw [← T.sides κ, ← T.runs κ]
          ring
    omega
  rw [hzv, ZMod.val_natCast_of_lt h1]
  exact hit_eq_one hv

/-- **TWO FIELDS ON ONE TILE.** The difference of the two values is at most `H` times the energy of
    the two fields on the tile, for each link of the torus, if they differ there, and zero if not.
    `S` holds all squares within two cells of a link on which the fields differ. -/
theorem abs_tile_diff_le (hρ : ∀ g, TwoSided (ρ g)) {t H : ℝ} (h0 : 0 ≤ t) (hH : 0 ≤ H)
    (hl : 0 < l) (T : TileNumbers N l K m r) {Φ : (Link4D N → G) → ℝ}
    (hg : ∀ (g : Site4D N → G) V, Φ (gaugeTransform4D g V) = Φ V)
    (hs : SmallNearUnit (offOne ρ) Φ H (6 * l) t) {U U' : Link4D N → G}
    (hU : CleanOn (offOne ρ) t (heightBox N ((K + 1) * l)) U)
    (hU' : CleanOn (offOne ρ) t (heightBox N ((K + 1) * l)) U') {S : Finset (Plaquette4D N)}
    (hS : ∀ (p : Plaquette4D N) z ν, U' (z, ν) ≠ U (z, ν) →
      (∀ κ, Within (2 * l) (z κ) (p.1 κ)) → p ∈ S) {w : Fin 4 → List (ℕ × Bool)}
    (hw : ∀ κ, IsTile K (m κ) (w κ)) :
    |wordsValue Φ U' l ((K + 1) * l) w - wordsValue Φ U l ((K + 1) * l) w| ≤
      ∑ p ∈ S, H * Fintype.card (Link4D N) * (offOne ρ (plaquetteHolonomy4D U p) ^ 2 +
        offOne ρ (plaquetteHolonomy4D U' p) ^ 2) * hit l (w 0) (p.1 0).val *
          hit l (w 1) (p.1 1).val * hit l (w 2) (p.1 2).val * hit l (w 3) (p.1 3).val := by
  classical
  have hm : ∀ κ, 0 < m κ := fun κ ↦ (tileNumbers_pos T κ).1
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = H * Fintype.card (Link4D N) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact mul_nonneg hH (Nat.cast_nonneg _)
  rw [← hA]
  have pos : ∀ p : Plaquette4D N, 0 ≤ A * (offOne ρ (plaquetteHolonomy4D U p) ^ 2 +
      offOne ρ (plaquetteHolonomy4D U' p) ^ 2) * hit l (w 0) (p.1 0).val *
        hit l (w 1) (p.1 1).val * hit l (w 2) (p.1 2).val * hit l (w 3) (p.1 3).val := fun p ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA0
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) (hit_nonneg _ _ _)) (hit_nonneg _ _ _))
        (hit_nonneg _ _ _)) (hit_nonneg _ _ _)
  by_cases h : ∃ z ν, z ∈ wordBox N l w ∧ shiftSite4D z ν ∈ wordBox N l w ∧ U' (z, ν) ≠ U (z, ν)
  · obtain ⟨z, ν, hz, _, hne⟩ := h
    have hS' : ∀ p, squaresIn (wordBox N l w) p → p ∈ S.filter (squaresIn (wordBox N l w)) :=
      fun p hp ↦ mem_filter.mpr ⟨hS p z ν hne fun κ ↦ within_of_wordBox hm hw hz hp.1 κ, hp⟩
    have h1 := abs_tile_sub_le hρ h0 hH hl T hg hs hU hw hS'
    have h2 := abs_tile_sub_le hρ h0 hH hl T hg hs hU' hw hS'
    rw [← hA] at h1 h2
    have h3 : |wordsValue Φ U' l ((K + 1) * l) w - wordsValue Φ U l ((K + 1) * l) w| ≤
        A * ∑ p ∈ S.filter (squaresIn (wordBox N l w)), offOne ρ (plaquetteHolonomy4D U p) ^ 2 +
          A * ∑ p ∈ S.filter (squaresIn (wordBox N l w)),
            offOne ρ (plaquetteHolonomy4D U' p) ^ 2 := by
      have h4 := abs_le.mp h1
      have h5 := abs_le.mp h2
      exact abs_le.mpr ⟨by linarith only [h4.2, h5.1], by linarith only [h4.1, h5.2]⟩
    refine h3.trans ?_
    rw [← mul_add, ← sum_add_distrib, mul_sum]
    refine le_trans (le_of_eq (sum_congr rfl fun p hp ↦ ?_))
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ S) fun p _ _ ↦ pos p)
    have h4 := (mem_filter.mp hp).2.1
    rw [hit_of_wordBox hl T hw h4 0, hit_of_wordBox hl T hw h4 1, hit_of_wordBox hl T hw h4 2,
      hit_of_wordBox hl T hw h4 3, mul_one, mul_one, mul_one, mul_one]
  · have fit : FitMap (wordsMap N N l ((K + 1) * l) w) :=
      wordsMap_fit hl T.sides fun κ ↦ isTile_closed l (hm κ) (hw κ)
    have mem : ∀ x, onSites (wordsMap N N l ((K + 1) * l) w) x ∈ wordBox N l w :=
      wordsMap_mem_wordBox hl (fun κ ↦ tile_below (hw κ)) fun κ ↦ by
        rw [tile_length (hm κ) (hw κ)]
        exact T.sides κ
    have e : pullBack (wordsMap N N l ((K + 1) * l) w) U' =
        pullBack (wordsMap N N l ((K + 1) * l) w) U :=
      pullBack_eq_of_eq_on fit mem fun z ν h1 h2 ↦ by_contra fun h3 ↦ h ⟨z, ν, h1, h2, h3⟩
    unfold wordsValue
    rw [e, sub_self, abs_zero]
    exact sum_nonneg fun p _ ↦ pos p

end Two

/-! ## Section 5. The number of the links of a layer -/

section Layer

variable {N : Fin 4 → ℕ} [∀ κ, NeZero (N κ)]

/-- The links of a layer, moved to all layers, are links of the torus. -/
theorem card_layerLinks_mul_le (μ : Fin 4) (s : ZMod (N μ)) :
    (layerLinks N μ s).card * N μ ≤ Fintype.card (Link4D N) := by
  classical
  have h1 : (layerLinks N μ s ×ˢ (univ : Finset (ZMod (N μ)))).card ≤
      (univ : Finset (Link4D N)).card := by
    refine card_le_card_of_injOn (fun q ↦ (Function.update q.1.1 μ q.2, q.1.2))
      (fun q _ ↦ mem_coe.mpr (mem_univ _)) ?_
    rintro ⟨⟨x, i⟩, a⟩ hq ⟨⟨y, j⟩, b⟩ hq' h
    have hx : x μ = s := mem_layerLinks.mp (mem_product.mp (mem_coe.mp hq)).1
    have hy : y μ = s := mem_layerLinks.mp (mem_product.mp (mem_coe.mp hq')).1
    have h2 : Function.update x μ a = Function.update y μ b := congrArg Prod.fst h
    have h3 : i = j := congrArg Prod.snd h
    have h4 : a = b := by
      have h5 := congrFun h2 μ
      rwa [Function.update_self, Function.update_self] at h5
    have h6 : x = y := by
      funext κ
      by_cases hκ : κ = μ
      · rw [hκ, hx, hy]
      · have h5 := congrFun h2 κ
        rwa [Function.update_of_ne hκ, Function.update_of_ne hκ] at h5
    rw [h3, h4, h6]
  rwa [card_product, card_univ, card_univ, ZMod.card] at h1

/-- The number of the links of the torus by the number of the copies of the box. -/
theorem card_links_eq {l K : ℕ} {m r : Fin 4 → ℕ} (T : TileNumbers N l K m r) :
    Fintype.card (Link4D N) = (∏ κ, 2 * r κ) * (4 * ((K + 1) * l) ^ 4) := by
  have h1 : ∀ κ, N κ = 2 * r κ * ((K + 1) * l) := by
    intro κ
    rw [← T.sides κ, ← T.runs κ]
    ring
  have h2 : Fintype.card (Link4D N) = (∏ κ, N κ) * 4 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
    refine congrArg (· * 4) (prod_congr rfl fun κ _ ↦ ?_)
    exact ZMod.card (N κ)
  rw [h2, prod_congr rfl fun κ _ ↦ h1 κ, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  ring

end Layer

/-! ## Section 6. The change of a function that is small near the unit field -/

section Main

variable {N : Fin 4 → ℕ} [∀ κ, NeZero (N κ)] {G : Type*} [Group G] {M : Type*} [NormedRing M]
  {ρ : G →* M} {l K : ℕ} {m r : Fin 4 → ℕ}

/-- **A FUNCTION THAT IS SMALL NEAR THE UNIT FIELD CHANGES BY A SMALL MULTIPLE OF THE ENERGY NEAR
    THE CHANGE.** Two fields are clean on a box of `K + 1` cells on every axis and differ in its
    inner part only; `S` holds all squares within two cells of a link on which they differ. For a
    function with the symmetries of a lattice and the exchange for one link and for a set of links,
    which is at most `H` times the square of the size of the field for each link near the unit
    field, the difference of its values is at most `26244 l ^ 4 H` times the energy of the two
    fields on `S`, up to the errors of the exchange. The number of the cells of the box and the
    torus do not stand beside the energy. -/
theorem abs_sub_le_energy (hρ : ∀ g, TwoSided (ρ g)) {t η η' H : ℝ} (h0 : 0 ≤ t) (hη : 0 ≤ η)
    (hH : 0 ≤ H) {D : ℕ} (hl : D + 1 ≤ l) (T : TileNumbers N l K m r) {Φ : (Link4D N → G) → ℝ}
    (hΦ : LinkExchange (offOne ρ) (t + 4 * t) D η Φ)
    (hΦ' : BoxExchange (offOne ρ) t D ((K + 1) * l) η' Φ)
    (hg : ∀ (g : Site4D N → G) V, Φ (gaugeTransform4D g V) = Φ V)
    (ht : ∀ (v : Site4D N) V, Φ (pullBack (moveBy v) V) = Φ V)
    (hiso : ∀ (σ : Fin 4 → Bool) (v : Site4D N) V, Φ (pullBack (isoMap σ v) V) = Φ V)
    (hs : SmallNearUnit (offOne ρ) Φ H (6 * l) t) {U U' : Link4D N → G}
    (hU : CleanOn (offOne ρ) t (heightBox N ((K + 1) * l)) U)
    (hU' : CleanOn (offOne ρ) t (heightBox N ((K + 1) * l)) U')
    (hin : ∀ z ν, U' (z, ν) ≠ U (z, ν) → z ∈ innerBox N ((K + 1) * l) (D + 1) ∧
      shiftSite4D z ν ∈ innerBox N ((K + 1) * l) (D + 1)) {S : Finset (Plaquette4D N)}
    (hS : ∀ (p : Plaquette4D N) z ν, U' (z, ν) ≠ U (z, ν) →
      (∀ κ, Within (2 * l) (z κ) (p.1 κ)) → p ∈ S) :
    |Φ U' - Φ U| ≤ 26244 * (l : ℝ) ^ 4 * H * ∑ p ∈ S,
      (offOne ρ (plaquetteHolonomy4D U p) ^ 2 + offOne ρ (plaquetteHolonomy4D U' p) ^ 2) +
        320 * ((4 * (K : ℝ) ^ 2 + 1) * (((K : ℝ) + 2) * l)) * (((K : ℝ) + 1) * l) ^ 4 * η +
          η' := by
  have hδ := isLength_offOne hρ
  have hl0 : 0 < l := by omega
  have hk : (0 : ℝ) < (K : ℝ) + 1 := Nat.cast_add_one_pos K
  obtain ⟨R, hRe⟩ : ∃ R : ℝ, R = ((∏ κ, 2 * r κ : ℕ) : ℝ) := ⟨_, rfl⟩
  have hR : 0 < R := by
    rw [hRe]
    refine Nat.cast_pos.mpr (prod_pos fun κ _ ↦ ?_)
    have h3 := (tileNumbers_pos T κ).2
    omega
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Fintype.card (Link4D N) := ⟨_, rfl⟩
  have eC : C = R * (4 * (((K : ℝ) + 1) * l) ^ 4) := by
    rw [hC, card_links_eq T, Nat.cast_mul, ← hRe, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact Nat.cast_nonneg _
  have hN : ∀ μ, (0 : ℝ) < N μ := fun μ ↦ Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (N μ)))
  have eN : ∀ μ, (N μ : ℝ) = 2 * r μ * (((K : ℝ) + 1) * l) := by
    intro μ
    have h1 : N μ = 2 * r μ * ((K + 1) * l) := by
      rw [← T.sides μ, ← T.runs μ]
      ring
    rw [h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  -- the errors of the exchange
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℝ, ∀ μ, c μ = C * η / N μ := ⟨fun μ ↦ C * η / N μ, fun _ ↦ rfl⟩
  have hc0 : ∀ μ, 0 ≤ c μ := by
    intro μ
    rw [hc]
    exact div_nonneg (mul_nonneg hC0 hη) (hN μ).le
  have hc1 : ∀ μ s, ((layerLinks N μ s).card : ℝ) * η ≤ c μ := by
    intro μ s
    rw [hc, le_div_iff₀ (hN μ)]
    have h2 : ((layerLinks N μ s).card : ℝ) * N μ ≤ C := by
      rw [hC, ← Nat.cast_mul]
      exact Nat.cast_le.mpr (card_layerLinks_mul_le μ s)
    calc ((layerLinks N μ s).card : ℝ) * η * N μ = ((layerLinks N μ s).card : ℝ) * N μ * η := by
          ring
      _ ≤ C * η := mul_le_mul_of_nonneg_right h2 hη
  have hE : ∀ μ, r μ * ((4 * (K : ℝ) ^ 2 + 1) *
      (((2 * (K + 2) * l * ((K + 1) * l) : ℕ) : ℝ) * c μ)) ≤
        (4 * (K : ℝ) ^ 2 + 1) * (((K : ℝ) + 2) * l) * C * η := by
    intro μ
    have h2 : c μ * (2 * r μ * (((K : ℝ) + 1) * l)) = C * η := by
      rw [← eN μ, hc]
      exact div_mul_cancel₀ _ (hN μ).ne'
    refine le_of_eq ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    linear_combination ((4 * (K : ℝ) ^ 2 + 1) * (((K : ℝ) + 2) * l)) * h2
  have h1 := abs_sub_le_tiles hδ h0 hl T hΦ hΦ' hg ht hiso hU hU' hin hc0 hc1 hE
  -- the energies on the tiles
  have hβ : ∀ p ∈ S, 0 ≤ H * C * (offOne ρ (plaquetteHolonomy4D U p) ^ 2 +
      offOne ρ (plaquetteHolonomy4D U' p) ^ 2) := fun p _ ↦
    mul_nonneg (mul_nonneg hH hC0) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h2 := tiles_count (K := K) (m := m) hl0 hβ (fun p κ ↦ (p.1 κ).val)
    (B := fun x₀ x₁ x₂ x₃ ↦ |wordsValue Φ U' l ((K + 1) * l) ![x₀, x₁, x₂, x₃] -
      wordsValue Φ U l ((K + 1) * l) ![x₀, x₁, x₂, x₃]|) (by
      intro x₀ x₁ x₂ x₃ h₀ h₁ h₂ h₃
      have hw : ∀ κ, IsTile K (m κ) (![x₀, x₁, x₂, x₃] κ) := by
        intro κ
        fin_cases κ
        · exact h₀
        · exact h₁
        · exact h₂
        · exact h₃
      have h3 := abs_tile_diff_le hρ h0 hH hl0 T hg hs hU hU' hS hw
      rw [← hC] at h3
      exact h3)
  rw [← mul_sum] at h2
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ p ∈ S, (offOne ρ (plaquetteHolonomy4D U p) ^ 2 +
      offOne ρ (plaquetteHolonomy4D U' p) ^ 2) := ⟨_, rfl⟩
  rw [← hZ] at h2 ⊢
  rw [← hRe] at h1
  refine h1.trans (add_le_add ?_ le_rfl)
  rw [div_le_iff₀ hR]
  refine (add_le_add h2 le_rfl).trans (le_of_eq ?_)
  have h3 : (9 / ((K : ℝ) + 1)) ^ 4 * ((K : ℝ) + 1) ^ 4 = 6561 := by
    rw [← mul_pow, div_mul_cancel₀ _ hk.ne']
    norm_num
  rw [eC]
  linear_combination (4 * R * (l : ℝ) ^ 4 * H * Z) * h3

end Main

end

end Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
