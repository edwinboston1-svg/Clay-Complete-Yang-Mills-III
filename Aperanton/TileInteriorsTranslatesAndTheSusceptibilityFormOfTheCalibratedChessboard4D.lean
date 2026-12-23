/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D

/-!
# The interiors of the tiles, the translates, and the susceptibility form of the excess variance

Namespace
`Aperanton.TileInteriorsTranslatesAndTheSusceptibilityFormOfTheCalibratedChessboard4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

Wilson's expectation `ymExpect4D` on a torus with the sides `m μ * L`, `m μ = 2 * n μ`, at every
real coupling; the conditional expectation `regionCondExpect` (root 661); the configuration read
from a tile `tilePull` (root 2292); the logarithmic moments `condLogMoment` and `tileLogMoment`
(root 2295); the tilted variances and `excessCondVar` (root 2298).

## What it proves

1. `closedTileLinkAt`, `innerTileLinkAt`: the links of the closed tile `t` and those that lie in
   none of the hyperplanes that bound it. `plaqInside_closed_of_reads_inner`,
   `not_inner_of_closed`, `tilePull_congr_closed`: a plaquette that reads the interior of a tile
   lies in the closed tile, the closed tile holds no link of the interior of another tile, and the
   copy read from the tile reads the closed tile. `self_calibrating_tile_interiors`: THE
   SELF-CALIBRATING INEQUALITY for every set of tiles, all regions in their interiors and all
   continuous functions of the closed base tile, with no other hypothesis on the regions.
2. `parityFlip`, `tileShift`, `parityFlip_tilePull_self`: A TRANSLATE IS THE COPY OF THE REFLECTED
   FUNCTION. `tileLogMoment_comp_parityFlip`: the all-tile logarithmic moment does not see the
   reflection of the base tile. `self_calibrating_translates`: the inequality for translates, with
   one counterterm for a function at whatever tile it stands.
3. `ymExpect4D_indicator_exp_sum_abs_translate_le`,
   `ymExpect4D_indicator_prod_abs_translate_channel_le`: the exponential moment and the products
   of channels at several translates, from a lower bound `-C t` of `excessTranslateVar` on an
   event, with no factorial of the number of the tiles.
4. `tile_induction`: a property of the tiles that holds at the tile `0` and passes to the mirror
   images holds at every tile.
5. `torusTiltVar_tileSum_eq_sum_cov`: THE SUSCEPTIBILITY FORM: the variance for one tile of the
   sum of the copies of `H` under Wilson's law tilted by that sum is the sum over the tiles of the
   covariances of `H` with its copies under that law. `excessCondVar_eq_sub_sum_cov`: the excess
   conditional variance is the conditional variance, less the variance of `H` under the tilted
   law, less the covariances of `H` with the copies at the other tiles.

## The row

`self_calibrating_tiles` (root 2295) and the moment bounds of root 2298 ask for regions `P t` with
sets `Q t` that satisfy three conditions, and for functions read by reflection. Here the regions
are any sets of links in the interiors of the tiles and the functions stand at the tiles by
translation.

## The constants

The constants are those of root 2298: `2 exp (C t σ t ^ 2 / 2)` for a tile. The counterterm of a
translate is that of the function: it does not depend on the tile.

## The controls

With the closed tile in the place of its interior statement 1 fails as a separation: a link of a
common face belongs to two closed tiles. In statement 5 the covariance with the copy at the tile
`0` is the variance of `H` under the tilted law: for `H` constant every term is `0`.

## The field it works towards

The joint moment clause of `FreeBaseTowerClassLayer3BAtScheduleLimitHyp`, the third premise of
root 1594, which asks for the exponential moment of the annulus means at `n` points with a bound
`M ^ n`; and the first conjunct of `CoverSpanningCutSetLayer2AHyp` (root 626), the premise `h2A`.

## The proofs

Statement 1: the coordinate from the lower side of a tile and the coordinate have one remainder
modulo `L`. Statement 2: the reflection of the base tile after the reading from a tile is the
reading from a neighbour of the tile after a shift by `L`. Statement 5: the sum of the copies does
not change under the reading from a tile, so each copy has one covariance with it.
-/

open Function MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.Peristrophe Aperanton.RegionConditionalExpectation4D
open Aperanton.ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D

namespace Aperanton.TileInteriorsTranslatesAndTheSusceptibilityFormOfTheCalibratedChessboard4D

noncomputable section

/-! ## Section 1. The coordinates from the lower side of a tile -/

section Coordinates

variable {m M L : ℕ}

theorem val_add_one_cases [NeZero M] (a : ZMod M) :
    (a + 1).val = a.val + 1 ∨ (a.val + 1 = M ∧ (a + 1).val = 0) := by
  have h : a + 1 = ((a.val + 1 : ℕ) : ZMod M) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rcases Nat.lt_or_ge (a.val + 1) M with hlt | hge
  · exact Or.inl (by rw [h, ZMod.val_natCast_of_lt hlt])
  · have heq : a.val + 1 = M := le_antisymm (ZMod.val_lt a) hge
    exact Or.inr ⟨heq, by rw [h, heq, ZMod.natCast_self, ZMod.val_zero]⟩

theorem side_lt {n : ℕ} (hM : M = m * L) (hm : m = 2 * n) (h0 : M ≠ 0) : L < M := by
  have hL : 0 < L := Nat.pos_of_ne_zero fun h ↦ h0 (by rw [hM, h, mul_zero])
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ h0 (by rw [hM, hm, h, mul_zero, zero_mul])
  calc L < 2 * L := by omega
    _ ≤ m * L := Nat.mul_le_mul_right L (by omega)
    _ = M := hM.symm

/-- The coordinate from the lower side of a tile and the coordinate have one remainder modulo the
    side of the tiles. -/
theorem val_sub_tileOff_mod [NeZero m] [NeZero M] (hM : M = m * L) (x : ZMod M) (j : ZMod m) :
    (x - tileOff M L j).val % L = x.val % L := by
  have h : (x - tileOff M L j).val + j.val * L ≡ x.val [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    exact sub_add_cancel x (tileOff M L j)
  have h' := h.of_dvd ⟨m, by rw [hM, mul_comm]⟩
  rwa [Nat.ModEq, Nat.add_mul_mod_self_right] at h'

/-- Two tiles of an axis from which a coordinate reads the same are equal. -/
theorem eq_of_sub_tileOff_eq [NeZero m] [NeZero M] (hM : M = m * L) {x : ZMod M} {j j' : ZMod m}
    (h : (x - tileOff M L j).val = (x - tileOff M L j').val) : j = j' := by
  have hL : 0 < L := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne M (by rw [hM, h0, mul_zero])
  have hv : ∀ i : ZMod m, (tileOff M L i).val = i.val * L := fun i ↦ by
    refine ZMod.val_natCast_of_lt ?_
    rw [hM]
    exact mul_lt_mul_of_pos_right (ZMod.val_lt i) hL
  have h1 := congrArg ZMod.val (sub_right_inj.mp (ZMod.val_injective M h))
  rw [hv, hv] at h1
  exact ZMod.val_injective m (Nat.eq_of_mul_eq_mul_right hL h1)

theorem val_add_one_odd [NeZero m] (h2 : 2 ∣ m) (j : ZMod m) :
    (j + 1).val % 2 = 1 ↔ ¬ j.val % 2 = 1 := by
  obtain ⟨k, hk⟩ := h2
  rcases val_add_one_cases j with h | ⟨h, h'⟩ <;> omega

theorem tileOff_add_one [NeZero m] (hM : M = m * L) (j : ZMod m) :
    tileOff M L (j + 1) = tileOff M L j + (L : ZMod M) := by
  have h0 : (j + 1).val ≡ j.val + 1 [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  have h := h0.mul_right' L
  rw [← hM, ← ZMod.natCast_eq_natCast_iff] at h
  unfold tileOff
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h ⊢
  linear_combination h

end Coordinates

/-! ## Section 2. The interior of a tile and the closed tile -/

section TileLinks

variable {m N : Fin 4 → ℕ}

/-- The coordinate of a site on an axis from the lower side of the tile `t`. -/
def tileCoord (L : ℕ) (t : ∀ κ, ZMod (m κ)) (x : Site4D N) (κ : Fin 4) : ℕ :=
  (x κ - tileOff (N κ) L (t κ)).val

theorem tileCoord_shift_of_ne {L : ℕ} (t : ∀ κ, ZMod (m κ)) (x : Site4D N) {κ ν : Fin 4}
    (h : κ ≠ ν) : tileCoord L t (shiftSite4D x ν) κ = tileCoord L t x κ := by
  rw [tileCoord, shiftSite4D, update_of_ne h, tileCoord]

theorem tileCoord_shift_same [∀ μ, NeZero (N μ)] {L : ℕ} (t : ∀ κ, ZMod (m κ)) (x : Site4D N)
    (ν : Fin 4) : tileCoord L t (shiftSite4D x ν) ν = tileCoord L t x ν + 1 ∨
      tileCoord L t (shiftSite4D x ν) ν = 0 := by
  have e : tileCoord L t (shiftSite4D x ν) ν = (x ν - tileOff (N ν) L (t ν) + 1).val := by
    rw [tileCoord, shiftSite4D, update_self, add_sub_right_comm]
  rw [e]
  rcases val_add_one_cases (x ν - tileOff (N ν) L (t ν)) with h | h
  · exact Or.inl h
  · exact Or.inr h.2

/-- A link of the closed tile `t`. -/
def closedTileLinkAt (L : ℕ) (t : ∀ κ, ZMod (m κ)) (e : Link4D N) : Prop :=
  (∀ κ, tileCoord L t e.1 κ ≤ L) ∧ tileCoord L t e.1 e.2 < L

/-- A link of the interior of the tile `t`: a link of the closed tile that lies in none of the
    hyperplanes that bound the tile. -/
def innerTileLinkAt (L : ℕ) (t : ∀ κ, ZMod (m κ)) (e : Link4D N) : Prop :=
  tileCoord L t e.1 e.2 < L ∧
    ∀ κ, κ ≠ e.2 → 0 < tileCoord L t e.1 κ ∧ tileCoord L t e.1 κ < L

instance instDecidablePredInnerTileLinkAt (L : ℕ) (t : ∀ κ, ZMod (m κ)) :
    DecidablePred (innerTileLinkAt (N := N) L t) := fun e ↦ by
  unfold innerTileLinkAt
  infer_instance

theorem plaqReads_mono {P P' : Link4D N → Prop} (h : ∀ e, P e → P' e) {p : Plaquette4D N}
    (hp : plaqReads P p) : plaqReads P' p :=
  Or.imp (h _) (Or.imp (h _) (Or.imp (h _) (h _))) hp

/-- **EVERY PLAQUETTE THAT READS THE INTERIOR OF A TILE LIES IN THE CLOSED TILE.** -/
theorem plaqInside_closed_of_reads_inner [∀ μ, NeZero (N μ)] {L : ℕ} {t : ∀ κ, ZMod (m κ)}
    (p : Plaquette4D N) (hp : plaqReads (innerTileLinkAt L t) p) :
    plaqInside (closedTileLinkAt L t) p := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩ := p
  have hne : ν ≠ μ := (ne_of_lt hμν).symm
  have hp' : innerTileLinkAt L t (x, μ) ∨ innerTileLinkAt L t (shiftSite4D x μ, ν) ∨
      innerTileLinkAt L t (shiftSite4D x ν, μ) ∨ innerTileLinkAt L t (x, ν) := hp
  have sμ := tileCoord_shift_same (L := L) t x μ
  have sν := tileCoord_shift_same (L := L) t x ν
  have eμ : ∀ κ, κ ≠ μ → tileCoord L t (shiftSite4D x μ) κ = tileCoord L t x κ :=
    fun κ h ↦ tileCoord_shift_of_ne t x h
  have eν : ∀ κ, κ ≠ ν → tileCoord L t (shiftSite4D x ν) κ = tileCoord L t x κ :=
    fun κ h ↦ tileCoord_shift_of_ne t x h
  have key : tileCoord L t x μ < L ∧ tileCoord L t x ν < L ∧
      tileCoord L t (shiftSite4D x μ) μ ≤ L ∧ tileCoord L t (shiftSite4D x ν) ν ≤ L ∧
      ∀ κ, κ ≠ μ → κ ≠ ν → tileCoord L t x κ ≤ L := by
    rcases hp' with h | h | h | h
    · have h1 : tileCoord L t x μ < L := h.1
      have h2 : 0 < tileCoord L t x ν ∧ tileCoord L t x ν < L := h.2 ν hne
      exact ⟨h1, h2.2, by omega, by omega, fun κ hκ _ ↦ (h.2 κ hκ).2.le⟩
    · have h1 : tileCoord L t (shiftSite4D x μ) ν < L := h.1
      have h2 : 0 < tileCoord L t (shiftSite4D x μ) μ ∧
        tileCoord L t (shiftSite4D x μ) μ < L := h.2 μ hne.symm
      rw [eμ ν hne] at h1
      refine ⟨by omega, h1, by omega, by omega, fun κ hκ hκ' ↦ ?_⟩
      have h3 : 0 < tileCoord L t (shiftSite4D x μ) κ ∧
        tileCoord L t (shiftSite4D x μ) κ < L := h.2 κ hκ'
      rw [eμ κ hκ] at h3
      exact h3.2.le
    · have h1 : tileCoord L t (shiftSite4D x ν) μ < L := h.1
      have h2 : 0 < tileCoord L t (shiftSite4D x ν) ν ∧
        tileCoord L t (shiftSite4D x ν) ν < L := h.2 ν hne
      rw [eν μ hne.symm] at h1
      refine ⟨h1, by omega, by omega, by omega, fun κ hκ hκ' ↦ ?_⟩
      have h3 : 0 < tileCoord L t (shiftSite4D x ν) κ ∧
        tileCoord L t (shiftSite4D x ν) κ < L := h.2 κ hκ
      rw [eν κ hκ'] at h3
      exact h3.2.le
    · have h1 : tileCoord L t x ν < L := h.1
      have h2 : 0 < tileCoord L t x μ ∧ tileCoord L t x μ < L := h.2 μ hne.symm
      exact ⟨h2.2, h1, by omega, by omega, fun κ _ hκ' ↦ (h.2 κ hκ').2.le⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  have hx : ∀ κ, tileCoord L t x κ ≤ L := fun κ ↦ by
    by_cases h1 : κ = μ
    · rw [h1]
      exact k1.le
    by_cases h2 : κ = ν
    · rw [h2]
      exact k2.le
    exact k5 κ h1 h2
  have hxμ : ∀ κ, tileCoord L t (shiftSite4D x μ) κ ≤ L := fun κ ↦ by
    by_cases h1 : κ = μ
    · rw [h1]
      exact k3
    · rw [eμ κ h1]
      exact hx κ
  have hxν : ∀ κ, tileCoord L t (shiftSite4D x ν) κ ≤ L := fun κ ↦ by
    by_cases h1 : κ = ν
    · rw [h1]
      exact k4
    · rw [eν κ h1]
      exact hx κ
  have g2 : tileCoord L t (shiftSite4D x μ) ν < L := by
    rw [eμ ν hne]
    exact k2
  have g3 : tileCoord L t (shiftSite4D x ν) μ < L := by
    rw [eν μ hne.symm]
    exact k1
  exact ⟨⟨hx, k1⟩, ⟨hxμ, g2⟩, ⟨hxν, g3⟩, ⟨hx, k2⟩⟩

/-- **THE CLOSED TILE HOLDS NO LINK OF THE INTERIOR OF ANOTHER TILE.** -/
theorem not_inner_of_closed [∀ μ, NeZero (m μ)] [∀ μ, NeZero (N μ)] {L : ℕ}
    (hN : ∀ μ, N μ = m μ * L) {t t' : ∀ κ, ZMod (m κ)} (htt' : t ≠ t') {e : Link4D N}
    (he : closedTileLinkAt L t' e) : ¬ innerTileLinkAt L t e := by
  intro hi
  refine htt' (funext fun κ ↦ eq_of_sub_tileOff_eq (hN κ) (x := e.1 κ) ?_)
  change tileCoord L t e.1 κ = tileCoord L t' e.1 κ
  have h1 : tileCoord L t e.1 κ % L = tileCoord L t' e.1 κ % L :=
    (val_sub_tileOff_mod (hN κ) (e.1 κ) (t κ)).trans
      (val_sub_tileOff_mod (hN κ) (e.1 κ) (t' κ)).symm
  by_cases hκ : κ = e.2
  · subst hκ
    rwa [Nat.mod_eq_of_lt hi.1, Nat.mod_eq_of_lt he.2] at h1
  · have h2 := hi.2 κ hκ
    have h3 := he.1 κ
    rw [Nat.mod_eq_of_lt h2.2] at h1
    rcases Nat.lt_or_ge (tileCoord L t' e.1 κ) L with h4 | h4
    · rwa [Nat.mod_eq_of_lt h4] at h1
    · have h5 : tileCoord L t' e.1 κ = L := le_antisymm h3 h4
      rw [h5, Nat.mod_self] at h1
      omega

variable {G : Type*} [Group G]

/-- **THE CONFIGURATION READ FROM A TILE, ON THE CLOSED BASE TILE, READS THE CLOSED TILE.** -/
theorem tilePull_congr_closed [∀ μ, NeZero (N μ)] {L : ℕ} (hLN : ∀ μ, L < N μ)
    {t : ∀ κ, ZMod (m κ)} {U V : Link4D N → G}
    (hUV : ∀ e, closedTileLinkAt L t e → U e = V e) (e : Link4D N) (he : closedTileLink L e) :
    tilePull L t U e = tilePull L t V e := by
  obtain ⟨x, ν⟩ := e
  obtain ⟨hx, hxν⟩ := he
  change ∀ κ, (x κ).val ≤ L at hx
  change (x ν).val < L at hxν
  have hcoord : ∀ (y : Site4D N) (κ : Fin 4) (b : ℕ), b ≤ L →
      y κ = tileOff (N κ) L (t κ) + (b : ZMod (N κ)) → tileCoord L t y κ = b := by
    intro y κ b hb hy
    rw [tileCoord, hy, add_sub_cancel_left, ZMod.val_natCast_of_lt (hb.trans_lt (hLN κ))]
  have hle : ∀ κ, tileCoord L t (tileSite L t x) κ ≤ L := fun κ ↦ by
    obtain ⟨b, hb, hyb⟩ := tileSite_eq_off_add t (hx κ)
    rw [hcoord _ κ b hb hyb]
    exact hb
  by_cases hp : (t ν).val % 2 = 1
  · have hν : tileCoord L t (update (tileSite L t x) ν (tileSite L t x ν - 1)) ν =
        L - 1 - (x ν).val := by
      refine hcoord _ ν _ (by omega) ?_
      rw [update_self, tileSite_odd hp, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        ZMod.natCast_zmod_val, Nat.cast_one]
      ring
    have hle' : ∀ κ, tileCoord L t (update (tileSite L t x) ν (tileSite L t x ν - 1)) κ ≤ L :=
      fun κ ↦ by
        by_cases hκ : κ = ν
        · rw [hκ, hν]
          omega
        · rw [tileCoord, update_of_ne hκ]
          exact hle κ
    have hlt : tileCoord L t (update (tileSite L t x) ν (tileSite L t x ν - 1)) ν < L := by
      rw [hν]
      omega
    rw [tilePull_odd hp, tilePull_odd hp]
    exact congrArg _ (hUV _ ⟨hle', hlt⟩)
  · have hlt : tileCoord L t (tileSite L t x) ν < L := by
      rw [hcoord _ ν (x ν).val (hx ν) (by rw [tileSite_even hp, ZMod.natCast_zmod_val])]
      exact hxν
    rw [tilePull_even hp, tilePull_even hp]
    exact hUV _ ⟨hle, hlt⟩

end TileLinks

/-! ## Section 3. The reflection of the base tile and the translates -/

section Translates

variable {m N : Fin 4 → ℕ}

/-- The site `x` with the coordinate `L - x κ` in the place of `x κ` on the axes on which the tile
    `t` is odd. -/
def flipSite (L : ℕ) (t : ∀ κ, ZMod (m κ)) (x : Site4D N) : Site4D N :=
  fun κ ↦ if (t κ).val % 2 = 1 then (L : ZMod (N κ)) - x κ else x κ

theorem flipSite_odd {L : ℕ} {t : ∀ κ, ZMod (m κ)} {κ : Fin 4} (hp : (t κ).val % 2 = 1)
    (x : Site4D N) : flipSite L t x κ = (L : ZMod (N κ)) - x κ :=
  ite_eq_left hp

theorem flipSite_even {L : ℕ} {t : ∀ κ, ZMod (m κ)} {κ : Fin 4} (hp : ¬ (t κ).val % 2 = 1)
    (x : Site4D N) : flipSite L t x κ = x κ :=
  ite_eq_right hp

/-- `1` on the axes on which the tile `t` is odd, `0` on the others. -/
def oddPart (t : ∀ κ, ZMod (m κ)) : ∀ κ, ZMod (m κ) :=
  fun κ ↦ if (t κ).val % 2 = 1 then 1 else 0

/-- `L` on the axes on which the tile `t` is odd, `0` on the others. -/
def oddSite (N : Fin 4 → ℕ) (L : ℕ) (t : ∀ κ, ZMod (m κ)) : Site4D N :=
  fun κ ↦ if (t κ).val % 2 = 1 then (L : ZMod (N κ)) else 0

theorem tileSite_oddPart [∀ μ, NeZero (m μ)] {L : ℕ} (hN : ∀ μ, N μ = m μ * L)
    (h2 : ∀ μ, 2 ∣ m μ) (t t' : ∀ κ, ZMod (m κ)) (x : Site4D N) (κ : Fin 4) :
    tileSite L (t' + oddPart t) x κ - oddSite N L t κ = tileSite L t' (flipSite L t x) κ := by
  by_cases ht : (t κ).val % 2 = 1
  · have e1 : (t' + oddPart t) κ = t' κ + 1 := by rw [Pi.add_apply, oddPart, ite_eq_left ht]
    have e2 : oddSite N L t κ = (L : ZMod (N κ)) := ite_eq_left ht
    have hpar : ((t' + oddPart t) κ).val % 2 = 1 ↔ ¬ (t' κ).val % 2 = 1 := by
      rw [e1]
      exact val_add_one_odd (h2 κ) (t' κ)
    by_cases hp : (t' κ).val % 2 = 1
    · rw [tileSite_even fun h ↦ hpar.mp h hp, tileSite_odd hp, e1, e2, flipSite_odd ht,
        tileOff_add_one (hN κ)]
      ring
    · rw [tileSite_odd (hpar.mpr hp), tileSite_even hp, e1, e2, flipSite_odd ht,
        tileOff_add_one (hN κ)]
      ring
  · have e1 : (t' + oddPart t) κ = t' κ := by
      rw [Pi.add_apply, oddPart, ite_eq_right ht, add_zero]
    have e2 : oddSite N L t κ = 0 := ite_eq_right ht
    unfold tileSite
    rw [e1, e2, flipSite_even ht, sub_zero]

variable {G : Type*} [Group G]

/-- **THE REFLECTION OF THE CLOSED BASE TILE** in the axes on which the tile `t` is odd. -/
def parityFlip (L : ℕ) (t : ∀ κ, ZMod (m κ)) (V : Link4D N → G) : Link4D N → G :=
  fun e ↦ if (t e.2).val % 2 = 1 then
      (V (update (flipSite L t e.1) e.2 (flipSite L t e.1 e.2 - 1), e.2))⁻¹
    else V (flipSite L t e.1, e.2)

theorem parityFlip_odd {L : ℕ} {t : ∀ κ, ZMod (m κ)} {ν : Fin 4} (hp : (t ν).val % 2 = 1)
    (V : Link4D N → G) (x : Site4D N) : parityFlip L t V (x, ν) =
      (V (update (flipSite L t x) ν (flipSite L t x ν - 1), ν))⁻¹ :=
  ite_eq_left hp

theorem parityFlip_even {L : ℕ} {t : ∀ κ, ZMod (m κ)} {ν : Fin 4} (hp : ¬ (t ν).val % 2 = 1)
    (V : Link4D N → G) (x : Site4D N) : parityFlip L t V (x, ν) = V (flipSite L t x, ν) :=
  ite_eq_right hp

/-- The configuration read from the tile `t` by the translation. -/
def tileShift (L : ℕ) (t : ∀ κ, ZMod (m κ)) (U : Link4D N → G) : Link4D N → G :=
  fun e ↦ U (fun κ ↦ tileOff (N κ) L (t κ) + e.1 κ, e.2)

/-- **A TRANSLATE IS THE COPY READ FROM THE TILE OF THE REFLECTED FUNCTION.** -/
theorem parityFlip_tilePull_self (L : ℕ) (t : ∀ κ, ZMod (m κ)) (U : Link4D N → G) :
    parityFlip L t (tilePull L t U) = tileShift L t U := by
  have hsite : ∀ (x : Site4D N) (κ : Fin 4),
      tileSite L t (flipSite L t x) κ = tileOff (N κ) L (t κ) + x κ := by
    intro x κ
    by_cases hp : (t κ).val % 2 = 1
    · rw [tileSite_odd hp, flipSite_odd hp]
      ring
    · rw [tileSite_even hp, flipSite_even hp]
  funext ⟨x, ν⟩
  by_cases hp : (t ν).val % 2 = 1
  · rw [parityFlip_odd hp, tilePull_odd hp, inv_inv]
    refine congrArg (fun y : Site4D N ↦ U (y, ν)) (funext fun κ ↦ ?_)
    by_cases hκ : κ = ν
    · subst hκ
      rw [update_self, tileSite_odd hp, update_self, flipSite_odd hp]
      ring
    · rw [update_of_ne hκ, ← hsite x κ]
      unfold tileSite
      rw [update_of_ne hκ]
  · rw [parityFlip_even hp, tilePull_even hp]
    exact congrArg (fun y : Site4D N ↦ U (y, ν)) (funext fun κ ↦ hsite x κ)

/-- The reflection of the base tile after the reading from the tile `t'` is the reading from a
    neighbour of `t'` after a shift by the side of the tiles. -/
theorem parityFlip_tilePull [MeasurableSpace G] [∀ μ, NeZero (m μ)] {L : ℕ}
    (hN : ∀ μ, N μ = m μ * L) (h2 : ∀ μ, 2 ∣ m μ) (t t' : ∀ κ, ZMod (m κ))
    (U : Link4D N → G) : parityFlip L t (tilePull L t' U) =
      tilePull L (t' + oddPart t) (shiftConfig (oddSite N L t) U) := by
  funext ⟨x, ν⟩
  have hsite := tileSite_oddPart hN h2 t t' x
  have hlast : tileSite L (t' + oddPart t) x ν - 1 - oddSite N L t ν =
      tileSite L t' (flipSite L t x) ν - 1 := by
    rw [← hsite ν]
    ring
  by_cases ht : (t ν).val % 2 = 1
  · have e1 : (t' + oddPart t) ν = t' ν + 1 := by rw [Pi.add_apply, oddPart, ite_eq_left ht]
    have hpar : ((t' + oddPart t) ν).val % 2 = 1 ↔ ¬ (t' ν).val % 2 = 1 := by
      rw [e1]
      exact val_add_one_odd (h2 ν) (t' ν)
    have hy : ∀ κ, κ ≠ ν →
        tileSite L t' (update (flipSite L t x) ν (flipSite L t x ν - 1)) κ =
          tileSite L t' (flipSite L t x) κ := fun κ hκ ↦ by
      unfold tileSite
      rw [update_of_ne hκ]
    rw [parityFlip_odd ht]
    by_cases hp : (t' ν).val % 2 = 1
    · rw [tilePull_odd hp, inv_inv, tilePull_even fun h ↦ hpar.mp h hp, shiftConfig_eq_sub]
      refine congrArg (fun y : Site4D N ↦ U (y, ν)) (funext fun κ ↦ ?_)
      by_cases hκ : κ = ν
      · subst hκ
        rw [update_self, Pi.sub_apply, hsite, tileSite_odd hp, tileSite_odd hp, update_self]
        ring
      · rw [update_of_ne hκ, hy κ hκ, Pi.sub_apply, hsite]
    · rw [tilePull_even hp, tilePull_odd (hpar.mpr hp), shiftConfig_eq_sub]
      refine congrArg (fun y : Site4D N ↦ (U (y, ν))⁻¹) (funext fun κ ↦ ?_)
      by_cases hκ : κ = ν
      · subst hκ
        rw [Pi.sub_apply, update_self, hlast, tileSite_even hp, tileSite_even hp, update_self]
        ring
      · rw [Pi.sub_apply, update_of_ne hκ, hy κ hκ, hsite]
  · have e1 : (t' + oddPart t) ν = t' ν := by
      rw [Pi.add_apply, oddPart, ite_eq_right ht, add_zero]
    rw [parityFlip_even ht]
    by_cases hp : (t' ν).val % 2 = 1
    · have hp' : ((t' + oddPart t) ν).val % 2 = 1 := by rwa [e1]
      rw [tilePull_odd hp, tilePull_odd hp', shiftConfig_eq_sub]
      refine congrArg (fun y : Site4D N ↦ (U (y, ν))⁻¹) (funext fun κ ↦ ?_)
      by_cases hκ : κ = ν
      · subst hκ
        rw [Pi.sub_apply, update_self, update_self, hlast]
      · rw [Pi.sub_apply, update_of_ne hκ, update_of_ne hκ, hsite]
    · have hp' : ¬ ((t' + oddPart t) ν).val % 2 = 1 := by rwa [e1]
      rw [tilePull_even hp, tilePull_even hp', shiftConfig_eq_sub]
      refine congrArg (fun y : Site4D N ↦ U (y, ν)) (funext fun κ ↦ ?_)
      rw [Pi.sub_apply, hsite]

/-- The reflection of the base tile reads, on the closed base tile, the closed base tile. -/
theorem parityFlip_congr_closed [∀ μ, NeZero (N μ)] {L : ℕ} (hLN : ∀ μ, L < N μ)
    {t : ∀ κ, ZMod (m κ)} {U V : Link4D N → G} (hUV : ∀ e, closedTileLink L e → U e = V e)
    (e : Link4D N) (he : closedTileLink L e) : parityFlip L t U e = parityFlip L t V e := by
  obtain ⟨x, ν⟩ := e
  obtain ⟨hx, hxν⟩ := he
  change ∀ κ, (x κ).val ≤ L at hx
  change (x ν).val < L at hxν
  have hle : ∀ κ, (flipSite L t x κ).val ≤ L := fun κ ↦ by
    by_cases hp : (t κ).val % 2 = 1
    · have e : flipSite L t x κ = ((L - (x κ).val : ℕ) : ZMod (N κ)) := by
        rw [flipSite_odd hp, Nat.cast_sub (hx κ), ZMod.natCast_zmod_val]
      rw [e, ZMod.val_natCast_of_lt ((Nat.sub_le _ _).trans_lt (hLN κ))]
      exact Nat.sub_le _ _
    · rw [flipSite_even hp]
      exact hx κ
  by_cases hp : (t ν).val % 2 = 1
  · have e : flipSite L t x ν - 1 = ((L - 1 - (x ν).val : ℕ) : ZMod (N ν)) := by
      rw [flipSite_odd hp, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        ZMod.natCast_zmod_val, Nat.cast_one]
      ring
    have hv : (flipSite L t x ν - 1).val = L - 1 - (x ν).val := by
      rw [e, ZMod.val_natCast_of_lt (by have := hLN ν; omega)]
    have hle' : ∀ κ, (update (flipSite L t x) ν (flipSite L t x ν - 1) κ).val ≤ L := fun κ ↦ by
      by_cases hκ : κ = ν
      · subst hκ
        rw [update_self, hv]
        omega
      · rw [update_of_ne hκ]
        exact hle κ
    have hlt : (update (flipSite L t x) ν (flipSite L t x ν - 1) ν).val < L := by
      rw [update_self, hv]
      omega
    rw [parityFlip_odd hp, parityFlip_odd hp]
    exact congrArg _ (hUV _ ⟨hle', hlt⟩)
  · have hlt : (flipSite L t x ν).val < L := by
      rw [flipSite_even hp]
      exact hxν
    rw [parityFlip_even hp, parityFlip_even hp]
    exact hUV _ ⟨hle, hlt⟩

theorem continuous_parityFlip [TopologicalSpace G] [IsTopologicalGroup G] (L : ℕ)
    (t : ∀ κ, ZMod (m κ)) : Continuous (parityFlip L t : (Link4D N → G) → (Link4D N → G)) := by
  refine continuous_pi fun e ↦ ?_
  by_cases hp : (t e.2).val % 2 = 1
  · have h : (fun U : Link4D N → G ↦ parityFlip L t U e) = fun U ↦
        (U (update (flipSite L t e.1) e.2 (flipSite L t e.1 e.2 - 1), e.2))⁻¹ :=
      funext fun U ↦ parityFlip_odd hp U e.1
    rw [h]
    exact (continuous_apply _).inv
  · have h : (fun U : Link4D N → G ↦ parityFlip L t U e) = fun U ↦ U (flipSite L t e.1, e.2) :=
      funext fun U ↦ parityFlip_even hp U e.1
    rw [h]
    exact continuous_apply _

/-- A sum over the tiles of the copies of a reflected function is the sum for the function after a
    shift. -/
theorem tileSum_comp_parityFlip [MeasurableSpace G] [∀ μ, NeZero (m μ)] {L : ℕ}
    (hN : ∀ μ, N μ = m μ * L) (h2 : ∀ μ, 2 ∣ m μ) (t : ∀ κ, ZMod (m κ))
    (F : (Link4D N → G) → ℝ) (U : Link4D N → G) :
    tileSum G m L (fun V ↦ F (parityFlip L t V)) U =
      tileSum G m L F (shiftConfig (oddSite N L t) U) := by
  unfold tileSum
  rw [← Equiv.sum_comp (Equiv.addRight (oddPart t))
    fun t' ↦ F (tilePull L t' (shiftConfig (oddSite N L t) U))]
  exact Finset.sum_congr rfl fun t' _ ↦ congrArg F (parityFlip_tilePull hN h2 t t' U)

omit [Group G] in
theorem tileShift_eq_shiftConfig [MeasurableSpace G] (L : ℕ) (t : ∀ κ, ZMod (m κ))
    (U : Link4D N → G) :
    tileShift L t U = shiftConfig (fun κ ↦ -tileOff (N κ) L (t κ)) U := by
  funext ⟨x, ν⟩
  rw [shiftConfig_eq_sub]
  refine congrArg (fun y : Site4D N ↦ U (y, ν)) (funext fun κ ↦ ?_)
  rw [Pi.sub_apply, sub_neg_eq_add, add_comm]

end Translates

/-! ## Section 4. The self-calibrating inequality on the interiors of the tiles -/

section Interiors

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {m n : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ}

/-- **THE SELF-CALIBRATING INEQUALITY ON THE INTERIORS OF THE TILES.** For every coupling, every
    set `B` of tiles, regions `P t` in the interiors of the tiles, functions `H t` of the closed
    base tile and reals `a t`: the mean of the exponential of the sum over `B` of the conditional
    logarithmic moment of the copy of `H t` given the links outside `P t`, less the all-tile
    logarithmic moment of `H t`, is at most `1`. -/
theorem self_calibrating_tile_interiors (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (B : Finset (∀ κ, ZMod (m κ)))
    (P : (∀ κ, ZMod (m κ)) → Link4D N → Prop) [∀ t, DecidablePred (P t)]
    (hP : ∀ t ∈ B, ∀ e, P t e → innerTileLinkAt L t e)
    (H : (∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ) (hH : ∀ t, Continuous (H t))
    (hH_loc : ∀ t (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) →
      H t U = H t V) (a : (∀ κ, ZMod (m κ)) → ℝ) :
    ymExpect4D G s β N (fun U ↦ Real.exp (∑ t ∈ B,
      (condLogMoment G s β (P t) (fun V ↦ H t (tilePull L t V)) (a t) U -
        tileLogMoment G s β m L (H t) (a t)))) ≤ 1 :=
  self_calibrating_tiles hN hm hs hs_conj hs_inv β B P
    (fun t ↦ closedTileLinkAt L t)
    (fun t ht p hp ↦ plaqInside_closed_of_reads_inner p (plaqReads_mono (hP t ht) hp))
    (fun t ht _ _ hne e he hPe ↦ not_inner_of_closed hN hne he (hP t ht e hPe)) H hH hH_loc
    (fun t _ _ _ hUV ↦ hH_loc t _ _
      (tilePull_congr_closed (fun μ ↦ side_lt (hN μ) (hm μ) (NeZero.ne (N μ))) hUV)) a

omit [T2Space G] [SecondCountableTopology G] in
/-- The all-tile logarithmic moment does not change under the reflection of the base tile. -/
theorem tileLogMoment_comp_parityFlip (hN : ∀ μ, N μ = m μ * L) (h2 : ∀ μ, 2 ∣ m μ)
    (s : G → ℝ) (β : ℝ) (t : ∀ κ, ZMod (m κ)) (F : (Link4D N → G) → ℝ) (a : ℝ) :
    tileLogMoment G s β m L (fun V ↦ F (parityFlip L t V)) a = tileLogMoment G s β m L F a := by
  unfold tileLogMoment
  simp only [tileSum_comp_parityFlip hN h2]
  rw [ymExpect4D_shiftConfig s β (oddSite N L t) fun U ↦ Real.exp (a * tileSum G m L F U)]

/-- **THE SELF-CALIBRATING INEQUALITY FOR TRANSLATES.** The same statement for the translates of
    the functions `F t` of the closed base tile to the tiles, with no reflection: the all-tile
    logarithmic moment of `F t` does not see the tile. -/
theorem self_calibrating_translates (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (B : Finset (∀ κ, ZMod (m κ)))
    (P : (∀ κ, ZMod (m κ)) → Link4D N → Prop) [∀ t, DecidablePred (P t)]
    (hP : ∀ t ∈ B, ∀ e, P t e → innerTileLinkAt L t e)
    (F : (∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ) (hF : ∀ t, Continuous (F t))
    (hF_loc : ∀ t (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) →
      F t U = F t V) (a : (∀ κ, ZMod (m κ)) → ℝ) :
    ymExpect4D G s β N (fun U ↦ Real.exp (∑ t ∈ B,
      (condLogMoment G s β (P t) (fun V ↦ F t (tileShift L t V)) (a t) U -
        tileLogMoment G s β m L (F t) (a t)))) ≤ 1 := by
  have hLN : ∀ μ, L < N μ := fun μ ↦ side_lt (hN μ) (hm μ) (NeZero.ne (N μ))
  have h := self_calibrating_tile_interiors hN hm hs hs_conj hs_inv β B P hP
    (fun t V ↦ F t (parityFlip L t V)) (fun t ↦ (hF t).comp (continuous_parityFlip L t))
    (fun t U V hUV ↦ hF_loc t _ _ (parityFlip_congr_closed hLN hUV)) a
  simp only [parityFlip_tilePull_self,
    tileLogMoment_comp_parityFlip hN (fun μ ↦ ⟨n μ, hm μ⟩)] at h
  exact h

/-- The conditional mean of the translate of `F` to the tile `t`, given the links outside `P`,
    less the mean of `F`. -/
def centredTranslateMean (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P] (L : ℕ)
    (t : ∀ κ, ZMod (m κ)) (F : (Link4D N → G) → ℝ) (W : Link4D N → G) : ℝ :=
  regionCondExpect G s β P (fun V ↦ F (tileShift L t V)) W - ymExpect4D G s β N F

/-- The variance of the translate of `F` to the tile `t` given the links outside `P`, tilted by
    `a` times the translate, less the variance for one tile of the sum of the copies of `F` under
    Wilson's law tilted by `a` times that sum. -/
def excessTranslateVar (s : G → ℝ) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (m : Fin 4 → ℕ) [∀ μ, NeZero (m μ)] (L : ℕ) (t : ∀ κ, ZMod (m κ))
    (F : (Link4D N → G) → ℝ) (a : ℝ) (W : Link4D N → G) : ℝ :=
  condTiltVar G s β P (fun V ↦ F (tileShift L t V)) a W -
    (Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ * torusTiltVar G s β (tileSum G m L F) a

omit [T2Space G] [SecondCountableTopology G] in
theorem torusTiltVar_comp_parityFlip (hN : ∀ μ, N μ = m μ * L) (h2 : ∀ μ, 2 ∣ m μ)
    (s : G → ℝ) (β : ℝ) (t : ∀ κ, ZMod (m κ)) (F : (Link4D N → G) → ℝ) (a : ℝ) :
    torusTiltVar G s β (tileSum G m L fun V ↦ F (parityFlip L t V)) a =
      torusTiltVar G s β (tileSum G m L F) a := by
  have e : (tileSum G m L fun V ↦ F (parityFlip L t V)) =
      fun U ↦ tileSum G m L F (shiftConfig (oddSite N L t) U) :=
    funext fun U ↦ tileSum_comp_parityFlip hN h2 t F U
  have h : ∀ Φ : (Link4D N → G) → ℝ,
      ymExpect4D G s β N (fun U ↦ Φ (shiftConfig (oddSite N L t) U)) = ymExpect4D G s β N Φ :=
    fun Φ ↦ ymExpect4D_shiftConfig s β (oddSite N L t) Φ
  rw [e]
  unfold torusTiltVar torusTiltMean
  rw [h fun U ↦ tileSum G m L F U ^ 2 * Real.exp (a * tileSum G m L F U),
    h fun U ↦ tileSum G m L F U * Real.exp (a * tileSum G m L F U),
    h fun U ↦ Real.exp (a * tileSum G m L F U)]

omit [T2Space G] in
theorem centredCondMean_parityFlip (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (P : Link4D N → Prop) [DecidablePred P] (t : ∀ κ, ZMod (m κ))
    (F : (Link4D N → G) → ℝ) (W : Link4D N → G) :
    centredCondMean G s β P L t (fun V ↦ F (parityFlip L t V)) W =
      centredTranslateMean s β P L t F W := by
  have h1 := ymExpect4D_tilePull hN hm hs_conj hs_inv β t fun V ↦ F (parityFlip L t V)
  simp only [parityFlip_tilePull_self, tileShift_eq_shiftConfig] at h1
  rw [ymExpect4D_shiftConfig s β _ F] at h1
  unfold centredCondMean centredTranslateMean
  simp only [parityFlip_tilePull_self]
  rw [h1]

omit [T2Space G] [SecondCountableTopology G] in
theorem excessCondVar_parityFlip (hN : ∀ μ, N μ = m μ * L) (h2 : ∀ μ, 2 ∣ m μ) (s : G → ℝ)
    (β : ℝ) (P : Link4D N → Prop) [DecidablePred P] (t : ∀ κ, ZMod (m κ))
    (F : (Link4D N → G) → ℝ) (a : ℝ) (W : Link4D N → G) :
    excessCondVar G s β P m L t (fun V ↦ F (parityFlip L t V)) a W =
      excessTranslateVar s β P m L t F a W := by
  unfold excessCondVar excessTranslateVar
  simp only [parityFlip_tilePull_self]
  rw [torusTiltVar_comp_parityFlip hN h2]

/-- **THE EXPONENTIAL MOMENT AT SEVERAL TRANSLATES.** Let the regions `P t` lie in the interiors of
    the tiles and the excess variance of the translate of `F t` be at least `-C t` for `|r| ≤ σ t`
    on the event `E t`: on the intersection of the events the exponential moment of the sum of the
    `σ t` times the sizes of the centred conditional means of the translates is at most the
    product of the `2 * exp (C t * σ t ^ 2 / 2)`. -/
theorem ymExpect4D_indicator_exp_sum_abs_translate_le (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (B : Finset (∀ κ, ZMod (m κ))) (P : (∀ κ, ZMod (m κ)) → Link4D N → Prop)
    [∀ t, DecidablePred (P t)] (hP : ∀ t ∈ B, ∀ e, P t e → innerTileLinkAt L t e)
    (F : (∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ) (hF : ∀ t, Continuous (F t))
    (hF_loc : ∀ t (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) →
      F t U = F t V)
    (E : (∀ κ, ZMod (m κ)) → Set (Link4D N → G)) (σ C : (∀ κ, ZMod (m κ)) → ℝ)
    (hσ : ∀ t ∈ B, 0 ≤ σ t)
    (hV : ∀ t ∈ B, ∀ W ∈ E t, ∀ r, |r| ≤ σ t →
      -C t ≤ excessTranslateVar s β (P t) m L t (F t) r W) :
    ymExpect4D G s β N ({W | ∀ t ∈ B, W ∈ E t}.indicator fun W ↦
      Real.exp (∑ t ∈ B, σ t * |centredTranslateMean s β (P t) L t (F t) W|)) ≤
        ∏ t ∈ B, (2 * Real.exp (C t * σ t ^ 2 / 2)) := by
  have hLN : ∀ μ, L < N μ := fun μ ↦ side_lt (hN μ) (hm μ) (NeZero.ne (N μ))
  have h := ymExpect4D_indicator_exp_sum_abs_centredCondMean_le hN hm hs hs_conj hs_inv β B P
    (fun t ↦ closedTileLinkAt L t)
    (fun t ht p hp ↦ plaqInside_closed_of_reads_inner p (plaqReads_mono (hP t ht) hp))
    (fun t ht _ _ hne e he hPe ↦ not_inner_of_closed hN hne he (hP t ht e hPe))
    (fun t V ↦ F t (parityFlip L t V)) (fun t ↦ (hF t).comp (continuous_parityFlip L t))
    (fun t U V hUV ↦ hF_loc t _ _ (parityFlip_congr_closed hLN hUV))
    (fun t _ _ _ hUV ↦ hF_loc t _ _
      (parityFlip_congr_closed hLN (tilePull_congr_closed hLN hUV)))
    E σ C hσ fun t ht W hW r hr ↦ by
      rw [excessCondVar_parityFlip hN fun μ ↦ ⟨n μ, hm μ⟩]
      exact hV t ht W hW r hr
  simp only [centredCondMean_parityFlip hN hm hs_conj hs_inv] at h
  exact h

/-- **PRODUCTS OF CHANNELS AT THE TRANSLATES, WITH NO FACTORIAL.** Under the hypotheses of
    `ymExpect4D_indicator_exp_sum_abs_translate_le`, let `|X t|` be at most `c t` times the power
    `ℓ t` of `σ t` times the size of the centred conditional mean of the translate on the event
    `E t`: the mean on the intersection of the events of the product over the tiles of the `|X t|`
    is at most the product of the `c t * (ℓ t / exp 1) ^ ℓ t * (2 * exp (C t * σ t ^ 2 / 2))`. -/
theorem ymExpect4D_indicator_prod_abs_translate_channel_le (hN : ∀ μ, N μ = m μ * L)
    (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (B : Finset (∀ κ, ZMod (m κ))) (P : (∀ κ, ZMod (m κ)) → Link4D N → Prop)
    [∀ t, DecidablePred (P t)] (hP : ∀ t ∈ B, ∀ e, P t e → innerTileLinkAt L t e)
    (F : (∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ) (hF : ∀ t, Continuous (F t))
    (hF_loc : ∀ t (U V : Link4D N → G), (∀ e, closedTileLink L e → U e = V e) →
      F t U = F t V)
    (E : (∀ κ, ZMod (m κ)) → Set (Link4D N → G)) (σ C : (∀ κ, ZMod (m κ)) → ℝ)
    (hσ : ∀ t ∈ B, 0 ≤ σ t)
    (hV : ∀ t ∈ B, ∀ W ∈ E t, ∀ r, |r| ≤ σ t →
      -C t ≤ excessTranslateVar s β (P t) m L t (F t) r W)
    (X : (∀ κ, ZMod (m κ)) → (Link4D N → G) → ℝ) (c : (∀ κ, ZMod (m κ)) → ℝ)
    (ℓ : (∀ κ, ZMod (m κ)) → ℕ) (hc : ∀ t ∈ B, 0 ≤ c t)
    (hX : ∀ t ∈ B, ∀ W ∈ E t,
      |X t W| ≤ c t * (σ t * |centredTranslateMean s β (P t) L t (F t) W|) ^ ℓ t) :
    ymExpect4D G s β N ({W | ∀ t ∈ B, W ∈ E t}.indicator fun W ↦ ∏ t ∈ B, |X t W|) ≤
      ∏ t ∈ B, (c t * ((ℓ t : ℝ) / Real.exp 1) ^ ℓ t *
        (2 * Real.exp (C t * σ t ^ 2 / 2))) := by
  have hLN : ∀ μ, L < N μ := fun μ ↦ side_lt (hN μ) (hm μ) (NeZero.ne (N μ))
  refine ymExpect4D_indicator_prod_abs_channel_le hN hm hs hs_conj hs_inv β B P
    (fun t ↦ closedTileLinkAt L t)
    (fun t ht p hp ↦ plaqInside_closed_of_reads_inner p (plaqReads_mono (hP t ht) hp))
    (fun t ht _ _ hne e he hPe ↦ not_inner_of_closed hN hne he (hP t ht e hPe))
    (fun t V ↦ F t (parityFlip L t V)) (fun t ↦ (hF t).comp (continuous_parityFlip L t))
    (fun t U V hUV ↦ hF_loc t _ _ (parityFlip_congr_closed hLN hUV))
    (fun t _ _ _ hUV ↦ hF_loc t _ _
      (parityFlip_congr_closed hLN (tilePull_congr_closed hLN hUV)))
    E σ C hσ (fun t ht W hW r hr ↦ ?_) X c ℓ hc fun t ht W hW ↦ ?_
  · rw [excessCondVar_parityFlip hN fun μ ↦ ⟨n μ, hm μ⟩]
    exact hV t ht W hW r hr
  · rw [centredCondMean_parityFlip hN hm hs_conj hs_inv]
    exact hX t ht W hW

end Interiors

/-! ## Section 5. The susceptibility form of the variance for one tile -/

section Susceptibility

variable {m N : Fin 4 → ℕ} [∀ μ, NeZero (m μ)]

/-- **THE INDUCTION ON THE TILES.** A property of the tiles that holds at the tile `0` and passes
    from a tile to its mirror images holds at every tile. -/
theorem tile_induction {p : (∀ κ, ZMod (m κ)) → Prop} (h0 : p 0)
    (hmir : ∀ (μ : Fin 4) (c : ZMod (m μ)) (t : ∀ κ, ZMod (m κ)), p t → p (mirrorTile μ c t))
    (t : ∀ κ, ZMod (m κ)) : p t := by
  have hupd : ∀ (μ : Fin 4) (t : ∀ κ, ZMod (m κ)), p (update t μ 0) → p t := by
    intro μ t h
    rcases exists_mirror_to_zero μ t with ⟨c, hc⟩ | ⟨c, c', hc⟩
    · have h1 := hmir μ c _ h
      rwa [hc, mirrorTile_involutive μ c t] at h1
    · have h1 := hmir μ c' _ h
      rw [hc, mirrorTile_involutive μ c' _] at h1
      have h2 := hmir μ c _ h1
      rwa [mirrorTile_involutive μ c t] at h2
  have hall : ∀ S : Finset (Fin 4), p (S.piecewise 0 t) → p t := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.piecewise_empty]
      exact id
    | insert μ S _ ih =>
      rw [Finset.piecewise_insert, Pi.zero_apply]
      exact fun h ↦ ih (hupd μ _ h)
  exact hall Finset.univ (by rwa [Finset.piecewise_univ])

variable {G : Type*} [Group G] {L : ℕ}

/-- The sum of the copies read from all tiles does not change under the reading from a tile. -/
theorem tileSum_tilePull (hN : ∀ μ, N μ = m μ * L) (h2 : ∀ μ, 2 ∣ m μ)
    (H : (Link4D N → G) → ℝ) (t : ∀ κ, ZMod (m κ)) :
    ∀ U : Link4D N → G, tileSum G m L H (tilePull L t U) = tileSum G m L H U := by
  have hrefl : ∀ (μ : Fin 4) (c : ZMod (m μ)) (U : Link4D N → G),
      tileSum G m L H (reflAtConf μ (tileOff (N μ) L c) U) = tileSum G m L H U := by
    intro μ c U
    unfold tileSum
    rw [← Equiv.sum_comp (mirrorTile_involutive μ c).toPerm fun t ↦ H (tilePull L t U)]
    exact Finset.sum_congr rfl fun t _ ↦ congrArg H (tilePull_reflAtConf hN h2 μ c t U)
  refine tile_induction (p := fun t ↦ ∀ U : Link4D N → G,
    tileSum G m L H (tilePull L t U) = tileSum G m L H U) (fun U ↦ ?_) (fun μ c t h U ↦ ?_) t
  · rw [tilePull_zero]
  · rw [← tilePull_reflAtConf hN h2, h, hrefl]

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable [∀ μ, NeZero (N μ)] {n : Fin 4 → ℕ}

omit [T2Space G] in
/-- Under Wilson's law tilted by the sum of the copies the mean of a function read from a tile is
    the mean of the function. -/
theorem torusTiltMean_tilePull (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (H : (Link4D N → G) → ℝ) (a : ℝ) (Φ : (Link4D N → G) → ℝ)
    (t : ∀ κ, ZMod (m κ)) :
    torusTiltMean G s β (tileSum G m L H) a (fun U ↦ Φ (tilePull L t U)) =
      torusTiltMean G s β (tileSum G m L H) a Φ := by
  have h := ymExpect4D_tilePull hN hm hs_conj hs_inv β t
    fun U ↦ Φ U * Real.exp (a * tileSum G m L H U)
  simp only [tileSum_tilePull hN (fun μ ↦ ⟨n μ, hm μ⟩) H t] at h
  unfold torusTiltMean
  rw [h]

theorem torusTiltMean_sum {s : G → ℝ} (hs : Continuous s) (β : ℝ) {S : (Link4D N → G) → ℝ}
    (hS : Continuous S) (a : ℝ) {J : Type*} (A : Finset J) (f : J → (Link4D N → G) → ℝ)
    (hf : ∀ j ∈ A, Continuous (f j)) :
    torusTiltMean G s β S a (fun U ↦ ∑ j ∈ A, f j U) =
      ∑ j ∈ A, torusTiltMean G s β S a (f j) := by
  have hexp : Continuous fun U ↦ Real.exp (a * S U) := continuous_exp_mul hS a
  unfold torusTiltMean
  simp only [Finset.sum_mul]
  rw [ymExpect4D_sum hs β A (fun j U ↦ f j U * Real.exp (a * S U)) fun j hj ↦
    (hf j hj).mul hexp, Finset.sum_div]

/-- The covariance under Wilson's law on the torus tilted by `a * S`. -/
def torusTiltCov (s : G → ℝ) (β : ℝ) (S : (Link4D N → G) → ℝ) (a : ℝ)
    (Φ Ψ : (Link4D N → G) → ℝ) : ℝ :=
  torusTiltMean G s β S a (fun U ↦ Φ U * Ψ U) -
    torusTiltMean G s β S a Φ * torusTiltMean G s β S a Ψ

/-- **THE SUSCEPTIBILITY FORM.** The variance for one tile of the sum of the copies of `H`, under
    Wilson's law tilted by `a` times that sum, is the sum over the tiles of the covariances of `H`
    with its copies under that law. -/
theorem torusTiltVar_tileSum_eq_sum_cov (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (a : ℝ) :
    (Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ * torusTiltVar G s β (tileSum G m L H) a =
      ∑ t : (∀ κ, ZMod (m κ)),
        torusTiltCov s β (tileSum G m L H) a H fun U ↦ H (tilePull L t U) := by
  set S : (Link4D N → G) → ℝ := tileSum G m L H with hSdef
  have hS : Continuous S := continuous_tileSum hH
  have hHt : ∀ t : (∀ κ, ZMod (m κ)), Continuous fun U : Link4D N → G ↦ H (tilePull L t U) :=
    fun t ↦ hH.comp (continuous_tilePull L t)
  have hK : (Fintype.card (∀ κ, ZMod (m κ)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv := fun Φ t ↦ torusTiltMean_tilePull hN hm hs_conj hs_inv β H a Φ t
  rw [← hSdef] at hinv
  have h1 : torusTiltMean G s β S a S =
      (Fintype.card (∀ κ, ZMod (m κ)) : ℝ) * torusTiltMean G s β S a H := by
    have h := torusTiltMean_sum hs β hS a Finset.univ
      (fun t U ↦ H (tilePull L t U)) fun t _ ↦ hHt t
    rw [Finset.sum_congr rfl fun t _ ↦ hinv H t, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h
    exact h
  have h2 : torusTiltMean G s β S a (fun U ↦ S U ^ 2) =
      (Fintype.card (∀ κ, ZMod (m κ)) : ℝ) *
        torusTiltMean G s β S a (fun U ↦ H U * S U) := by
    have e : (fun U : Link4D N → G ↦ S U ^ 2) =
        fun U ↦ ∑ t : (∀ κ, ZMod (m κ)), H (tilePull L t U) * S (tilePull L t U) := by
      funext U
      have e1 : ∀ t : (∀ κ, ZMod (m κ)), S (tilePull L t U) = S U := fun t ↦
        tileSum_tilePull hN (fun μ ↦ ⟨n μ, hm μ⟩) H t U
      simp only [e1]
      rw [← Finset.sum_mul, sq]
      rfl
    rw [e, torusTiltMean_sum hs β hS a Finset.univ
      (fun t U ↦ H (tilePull L t U) * S (tilePull L t U))
      fun t _ ↦ (hHt t).mul (hS.comp (continuous_tilePull L t)),
      Finset.sum_congr rfl fun t _ ↦ hinv (fun U ↦ H U * S U) t, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have h3 : torusTiltMean G s β S a (fun U ↦ H U * S U) =
      ∑ t : (∀ κ, ZMod (m κ)),
        torusTiltMean G s β S a (fun U ↦ H U * H (tilePull L t U)) := by
    have e : (fun U : Link4D N → G ↦ H U * S U) =
        fun U ↦ ∑ t : (∀ κ, ZMod (m κ)), H U * H (tilePull L t U) :=
      funext fun U ↦ Finset.mul_sum ..
    rw [e, torusTiltMean_sum hs β hS a Finset.univ (fun t U ↦ H U * H (tilePull L t U))
      fun t _ ↦ hH.mul (hHt t)]
  have h4 : ∑ t : (∀ κ, ZMod (m κ)), torusTiltCov s β S a H (fun U ↦ H (tilePull L t U)) =
      torusTiltMean G s β S a (fun U ↦ H U * S U) -
        (Fintype.card (∀ κ, ZMod (m κ)) : ℝ) * torusTiltMean G s β S a H ^ 2 := by
    unfold torusTiltCov
    rw [Finset.sum_sub_distrib, ← h3]
    congr 1
    rw [Finset.sum_congr rfl fun t _ ↦ congrArg (torusTiltMean G s β S a H * ·) (hinv H t),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
  rw [h4, torusTiltVar, h1, h2]
  field_simp

/-- **THE EXCESS CONDITIONAL VARIANCE, SPLIT.** It is the conditional variance of the copy of `H`
    less the variance of `H` under Wilson's law tilted by the sum of the copies, less the sum of
    the covariances of `H` with the copies at the other tiles under that law. -/
theorem excessCondVar_eq_sub_sum_cov (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (t : ∀ κ, ZMod (m κ)) {H : (Link4D N → G) → ℝ} (hH : Continuous H) (a : ℝ)
    (W : Link4D N → G) :
    excessCondVar G s β P m L t H a W =
      condTiltVar G s β P (fun V ↦ H (tilePull L t V)) a W -
        torusTiltCov s β (tileSum G m L H) a H H -
          ∑ t' ∈ Finset.univ.erase (0 : ∀ κ, ZMod (m κ)),
            torusTiltCov s β (tileSum G m L H) a H fun U ↦ H (tilePull L t' U) := by
  have h0 : (fun U : Link4D N → G ↦ H (tilePull L (0 : ∀ κ, ZMod (m κ)) U)) = H :=
    funext fun U ↦ by rw [tilePull_zero]
  have h := Finset.add_sum_erase Finset.univ (fun t' : (∀ κ, ZMod (m κ)) ↦
    torusTiltCov s β (tileSum G m L H) a H fun U ↦ H (tilePull L t' U)) (Finset.mem_univ 0)
  simp only [h0] at h
  rw [excessCondVar, torusTiltVar_tileSum_eq_sum_cov hN hm hs hs_conj hs_inv β hH a, ← h,
    sub_sub]

end Susceptibility

end

end Aperanton.TileInteriorsTranslatesAndTheSusceptibilityFormOfTheCalibratedChessboard4D
