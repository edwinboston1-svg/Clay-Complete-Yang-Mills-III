/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TileInteriorsTranslatesAndTheSusceptibilityFormOfTheCalibratedChessboard4D
import Aperanton.TiltOfWilsonsLawByTheCellFieldIsAWilsonLawWithACouplingOnEveryPlaquette4D
import Aperanton.GaugeCurvatureDualAndStress4D

/-!
# The three channels read from the tiles, and the couplings of the all-tile tilt

Namespace `Aperanton.ThreeChannelsReadFromTheTilesAndTheCouplingsOfTheAllTileTilt4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

## What it binds

The scalar field `plaqCubeCellField`, the pseudoscalar field `plaqDualPseudoscalarField` and the
stress tensor field `plaqStressTensorField` of Wilson's lattice theory on the torus with any
sides; the reflections of the axes; the configuration read from a tile `tilePull` (root 2292); the
sum of the copies `tileSum` (root 2295); the excess conditional variance `excessCondVar`
(root 2298); Wilson's law with a coupling on every plaquette (root 2307).

## What it proves

1. `IsCellChannel σ O`: a field of cells that is covariant under the shifts and takes the sign
   `σ μ` under the reflection of the axis `μ`. `IsCellChannel.reflAt`: its law under the
   reflection at any hyperplane.
2. `isCellChannel_plaqCubeCellField`, `isCellChannel_plaqDualPseudoscalarField`,
   `isCellChannel_plaqStressTensorField`: THE THREE CHANNELS, on tori with any four sides: the
   scalar has the sign `1` on every axis, the pseudoscalar the sign `-1` on every axis, the
   component of the axes `α`, `γ` of the stress tensor the sign `-1` on an axis that is one of
   the two and not the other.
3. `tileCell`, `tileSign`, `IsCellChannel.tilePull_eq`: A CHANNEL READ FROM A TILE is the channel
   at the cell of the tile with the product of the signs over the axes on which the tile is odd.
4. `cellFieldSum_tilePull`, `tileSum_cellFieldSum`: the copy of a sum over cells and the sum of
   all copies are sums over cells, with the coefficients `copyCoeff` and `allTileCoeff`.
   `abs_copyCoeff_le`, `abs_allTileCoeff_le`: these have at most the size of the coefficients, for
   coefficients on the cells of the base tile.
5. `excessCondVar_cellSum`: THE EXCESS CONDITIONAL VARIANCE OF THE CELL FIELD AT A TILE is the
   difference of two variances under Wilson's laws with a coupling on every plaquette: that of the
   copy given the links outside the region, less the one for one tile of the sum of all copies.
   `abs_tiltedCoupling_copies_sub_le`: every coupling of the two laws is in the interval of the
   half width `|a| / (6 * s 1)` around `β`.

## The row

`plaqCubeCellField_reflAxis_even` and `plaqDualPseudoscalarField_reflAxis_neg` (root 383) are the
laws of two channels at the hyperplane `0` on the cubic torus. `boxExcessVar_cellSum` (root 2307)
writes the excess variance of one box through couplings on the plaquettes; here it is that of the
chessboard with all its tiles, whose counterterm is a tilt of the whole torus.

## The constants

A cell holds the mean of `24` plaquettes, and a plaquette is a face of `4` cells: with
coefficients of the size at most `1` the coupling of a plaquette moves by at most
`4 * |a| / (24 * s 1)`. The all-tile tilt moves it by no more, since every cell of the torus is
the cell of one tile only.

## The controls

With the sign `1` on every axis the law of statement 1 fails for the pseudoscalar: at a
configuration where the field is not `0` its value at the reflected cell is the opposite one.
Without the restriction to the cells of the base tile `allTileCoeff` has the size of the number of
the tiles.

## The field it works towards

The lower bound of the excess conditional variance that roots 2298 and 2302 ask for: the first
hypothesis of the moment clause (the first conjunct of `CoverSpanningCutSetLayer2AHyp`, root 626,
the premise `h2A` of root 1594), and the joint moment clause of the channels in the third premise
of root 1594.

## The proofs

Statement 1: a shift carries the hyperplane to `0`. Statement 2: the laws of the three fields under
a signed permutation, at the reflection of an axis; the scalar field is a twelfth of the sum of
the plane averages. Statement 3: induction over the mirror images of the tiles. Statement 4: the
cells of two tiles are different.
-/

open Function MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.Peristrophe Aperanton.RegionConditionalExpectation4D
open Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.ContinuumO4Restoration4D Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.TileInteriorsTranslatesAndTheSusceptibilityFormOfTheCalibratedChessboard4D
open Aperanton.TiltOfWilsonsLawByTheCellFieldIsAWilsonLawWithACouplingOnEveryPlaquette4D

namespace Aperanton.ThreeChannelsReadFromTheTilesAndTheCouplingsOfTheAllTileTilt4D

noncomputable section

/-! ## Section 1. A field of cells with a sign on every axis -/

section Channel

variable {G : Type*} [Group G] [MeasurableSpace G] {N : Fin 4 → ℕ}

/-- **A CHANNEL OF CELLS WITH THE SIGNS `σ`**: a field of cells that is covariant under the shifts
    of the torus and takes the sign `σ μ` under the reflection of the axis `μ`. -/
structure IsCellChannel (σ : Fin 4 → ℝ) (O : Site4D N → (Link4D N → G) → ℝ) : Prop where
  sign_mul_self : ∀ μ, σ μ * σ μ = 1
  shift : ∀ (x v : Site4D N) (U : Link4D N → G), O (x + v) (shiftConfig v U) = O x U
  refl : ∀ (μ : Fin 4) (x : Site4D N) (U : Link4D N → G),
    O (cellReflAxis μ x) (reflLinkConfigAxis μ U) = σ μ * O x U

/-- The law of a channel under the reflection at any hyperplane. -/
theorem IsCellChannel.reflAt {σ : Fin 4 → ℝ} {O : Site4D N → (Link4D N → G) → ℝ}
    (hO : IsCellChannel σ O) (μ : Fin 4) (h : ZMod (N μ)) (x : Site4D N) (U : Link4D N → G) :
    O (update x μ (2 * h - x μ - 1)) (reflAtConf μ h U) = σ μ * O x U := by
  set w : Site4D N := axisSite μ h with hw
  have hU : U = shiftConfig w (shiftConfig (-w) U) := by
    funext ⟨y, ν⟩
    rw [shiftConfig_eq_sub, shiftConfig_eq_sub, sub_neg_eq_add, sub_add_cancel]
  have hsite : update x μ (2 * h - x μ - 1) = cellReflAxis μ (x + -w) + w := by
    funext κ
    by_cases hκ : κ = μ
    · subst hκ
      rw [update_self, Pi.add_apply, cellReflAxis, update_self, Pi.add_apply, Pi.neg_apply, hw,
        axisSite, Pi.single_eq_same]
      ring
    · rw [update_of_ne hκ, Pi.add_apply, cellReflAxis, update_of_ne hκ, Pi.add_apply,
        Pi.neg_apply, neg_add_cancel_right]
  have hconf : reflAtConf μ h U = shiftConfig w (reflLinkConfigAxis μ (shiftConfig (-w) U)) := by
    conv_lhs => rw [hU]
    exact reflAtConf_shiftConfig μ h _
  rw [hsite, hconf, hO.shift, hO.refl, hO.shift]

end Channel

/-! ## Section 2. The cell of a tile and the sign of a tile -/

section TileCell

variable {m N : Fin 4 → ℕ}

/-- The cell of the tile `t` that corresponds to the cell at `x` of the base tile. -/
def tileCell (L : ℕ) (t : ∀ κ, ZMod (m κ)) (x : Site4D N) : Site4D N :=
  fun κ ↦ if (t κ).val % 2 = 1 then tileOff (N κ) L (t κ) + (L : ZMod (N κ)) - x κ - 1
    else tileOff (N κ) L (t κ) + x κ

theorem tileCell_odd {L : ℕ} {t : ∀ κ, ZMod (m κ)} {κ : Fin 4} (hp : (t κ).val % 2 = 1)
    (x : Site4D N) :
    tileCell L t x κ = tileOff (N κ) L (t κ) + (L : ZMod (N κ)) - x κ - 1 :=
  ite_eq_left hp

theorem tileCell_even {L : ℕ} {t : ∀ κ, ZMod (m κ)} {κ : Fin 4} (hp : ¬ (t κ).val % 2 = 1)
    (x : Site4D N) : tileCell L t x κ = tileOff (N κ) L (t κ) + x κ :=
  ite_eq_right hp

theorem tileCell_mirrorTile [∀ μ, NeZero (m μ)] {L : ℕ} (hN : ∀ μ, N μ = m μ * L)
    (h2 : ∀ μ, 2 ∣ m μ) (μ : Fin 4) (c : ZMod (m μ)) (t : ∀ κ, ZMod (m κ)) (x : Site4D N) :
    tileCell L (mirrorTile μ c t) x =
      update (tileCell L t x) μ (2 * tileOff (N μ) L c - tileCell L t x μ - 1) := by
  funext κ
  by_cases hκ : κ = μ
  · subst hκ
    have hpar : (mirrorTile κ c t κ).val % 2 = 1 ↔ ¬ (t κ).val % 2 = 1 := by
      rw [mirrorTile_same]
      exact val_mirror_odd (h2 κ) c (t κ)
    rw [update_self]
    by_cases hp : (t κ).val % 2 = 1
    · rw [tileCell_odd hp, tileCell_even fun h ↦ hpar.mp h hp, mirrorTile_same,
        tileOff_mirror (hN κ)]
      ring
    · rw [tileCell_even hp, tileCell_odd (hpar.mpr hp), mirrorTile_same, tileOff_mirror (hN κ)]
      ring
  · rw [update_of_ne hκ]
    unfold tileCell
    rw [mirrorTile_of_ne hκ]

/-- The cells of the base tile `0` are themselves. -/
theorem tileCell_zero (L : ℕ) (x : Site4D N) : tileCell L (0 : ∀ κ, ZMod (m κ)) x = x := by
  funext κ
  have h0 : ¬ ((0 : ∀ κ, ZMod (m κ)) κ).val % 2 = 1 := by
    rw [Pi.zero_apply, ZMod.val_zero]
    decide
  rw [tileCell_even h0, Pi.zero_apply, tileOff, ZMod.val_zero, zero_mul, Nat.cast_zero, zero_add]

/-- The product of the signs `σ κ` over the axes `κ` on which the tile `t` is odd. -/
def tileSign (σ : Fin 4 → ℝ) (t : ∀ κ, ZMod (m κ)) : ℝ :=
  ∏ κ, if (t κ).val % 2 = 1 then σ κ else 1

theorem tileSign_zero (σ : Fin 4 → ℝ) : tileSign σ (0 : ∀ κ, ZMod (m κ)) = 1 :=
  Finset.prod_eq_one fun κ _ ↦ ite_eq_right (by
    rw [Pi.zero_apply, ZMod.val_zero]
    decide)

theorem tileSign_one (t : ∀ κ, ZMod (m κ)) : tileSign (fun _ ↦ 1) t = 1 :=
  Finset.prod_eq_one fun κ _ ↦ by rw [ite_self]

theorem tileSign_mirrorTile [∀ μ, NeZero (m μ)] (h2 : ∀ μ, 2 ∣ m μ) {σ : Fin 4 → ℝ}
    (hσ : ∀ μ, σ μ * σ μ = 1) (μ : Fin 4) (c : ZMod (m μ)) (t : ∀ κ, ZMod (m κ)) :
    tileSign σ (mirrorTile μ c t) = tileSign σ t * σ μ := by
  have hpar : (mirrorTile μ c t μ).val % 2 = 1 ↔ ¬ (t μ).val % 2 = 1 := by
    rw [mirrorTile_same]
    exact val_mirror_odd (h2 μ) c (t μ)
  unfold tileSign
  rw [← Finset.mul_prod_erase Finset.univ (fun κ ↦ if (mirrorTile μ c t κ).val % 2 = 1 then σ κ
      else 1) (Finset.mem_univ μ),
    ← Finset.mul_prod_erase Finset.univ (fun κ ↦ if (t κ).val % 2 = 1 then σ κ else 1)
      (Finset.mem_univ μ),
    Finset.prod_congr rfl fun κ hκ ↦ by rw [mirrorTile_of_ne (Finset.ne_of_mem_erase hκ)]]
  by_cases hp : (t μ).val % 2 = 1
  · rw [ite_eq_right fun h ↦ hpar.mp h hp, ite_eq_left hp, mul_right_comm, hσ μ]
  · rw [ite_eq_left (hpar.mpr hp), ite_eq_right hp, one_mul, mul_comm]

theorem abs_tileSign {σ : Fin 4 → ℝ} (hσ : ∀ μ, σ μ * σ μ = 1) (t : ∀ κ, ZMod (m κ)) :
    |tileSign σ t| = 1 := by
  unfold tileSign
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun κ _ ↦ ?_
  split_ifs
  · rcases mul_self_eq_one_iff.mp (hσ κ) with h | h
    · rw [h, abs_one]
    · rw [h, abs_neg, abs_one]
  · exact abs_one

/-- **A CHANNEL READ FROM A TILE** is the channel at the cell of the tile with the sign of the
    tile. -/
theorem IsCellChannel.tilePull_eq {G : Type*} [Group G] [MeasurableSpace G]
    [∀ μ, NeZero (m μ)] {L : ℕ} (hN : ∀ μ, N μ = m μ * L) (h2 : ∀ μ, 2 ∣ m μ)
    {σ : Fin 4 → ℝ} {O : Site4D N → (Link4D N → G) → ℝ} (hO : IsCellChannel σ O)
    (t : ∀ κ, ZMod (m κ)) : ∀ (x : Site4D N) (U : Link4D N → G),
      O x (tilePull L t U) = tileSign σ t * O (tileCell L t x) U := by
  refine tile_induction (p := fun t ↦ ∀ (x : Site4D N) (U : Link4D N → G),
    O x (tilePull L t U) = tileSign σ t * O (tileCell L t x) U) (fun x U ↦ ?_)
    (fun μ c t h x U ↦ ?_) t
  · rw [tilePull_zero, tileSign_zero, one_mul, tileCell_zero]
  · have hr := hO.reflAt μ (tileOff (N μ) L c)
      (update (tileCell L t x) μ (2 * tileOff (N μ) L c - tileCell L t x μ - 1)) U
    have hb : update (update (tileCell L t x) μ (2 * tileOff (N μ) L c - tileCell L t x μ - 1)) μ
        (2 * tileOff (N μ) L c - update (tileCell L t x) μ
          (2 * tileOff (N μ) L c - tileCell L t x μ - 1) μ - 1) = tileCell L t x := by
      rw [update_idem, update_self]
      have e : 2 * tileOff (N μ) L c - (2 * tileOff (N μ) L c - tileCell L t x μ - 1) - 1 =
          tileCell L t x μ := by ring
      rw [e, update_eq_self]
    rw [hb] at hr
    rw [← tilePull_reflAtConf hN h2, h, hr, tileCell_mirrorTile hN h2,
      tileSign_mirrorTile h2 hO.sign_mul_self, mul_assoc]

end TileCell

/-! ## Section 3. The three channels -/

section Three

variable {G : Type*} [Group G] [MeasurableSpace G] {N : Fin 4 → ℕ}

/-- **THE SCALAR CHANNEL.** The cell field has the sign `1` on every axis. -/
theorem isCellChannel_plaqCubeCellField [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) :
    IsCellChannel (fun _ ↦ 1) (plaqCubeCellField s : Site4D N → (Link4D N → G) → ℝ) where
  sign_mul_self _ := one_mul 1
  shift x v U := plaqCubeCellField_shift s x v U
  refl μ x U := by
    have h1 := sum_cubePlanePlaqAvg_eq_twelve_plaqCubeCellField s hs_conj hs_inv
      (cellReflAxis μ x) (reflLinkConfigAxis μ U)
    have h2 := sum_cubePlanePlaqAvg_eq_twelve_plaqCubeCellField s hs_conj hs_inv x U
    have h : ∀ α γ : Fin 4, cubePlanePlaqAvg s (cellReflAxis μ x) (reflLinkConfigAxis μ U) α γ =
        cubePlanePlaqAvg s x U α γ := fun α γ ↦ by
      have h3 := cubePlanePlaqAvg_actConf (reflAxis μ) (reflAxisCompat μ N) s hs_inv x U α γ
      rwa [actCell_reflAxis] at h3
    simp only [h] at h1
    rw [one_mul]
    linarith

/-- **THE PSEUDOSCALAR CHANNEL** has the sign `-1` on every axis. -/
theorem isCellChannel_plaqDualPseudoscalarField [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) :
    IsCellChannel (fun _ ↦ -1)
      (plaqDualPseudoscalarField s : Site4D N → (Link4D N → G) → ℝ) where
  sign_mul_self _ := by norm_num
  shift x v U := plaqDualPseudoscalarField_shift s x v U
  refl μ x U := by
    have h := plaqDualPseudoscalarField_actConf (reflAxis μ) (reflAxisCompat μ N) s hs_conj
      hs_inv x U
    rwa [actCell_reflAxis, signedPermDet_reflAxis] at h

/-- **THE STRESS TENSOR CHANNEL** of the axes `α`, `γ` has the sign `-1` on an axis that is one of
    the two and not the other, and `1` on the others. -/
theorem isCellChannel_plaqStressTensorField [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (α γ : Fin 4) :
    IsCellChannel (fun κ ↦ (if α = κ then -1 else 1) * (if γ = κ then -1 else 1))
      (plaqStressTensorField s α γ : Site4D N → (Link4D N → G) → ℝ) where
  sign_mul_self κ := by split_ifs <;> norm_num
  shift x v U := plaqStressTensorField_shift s α γ x v U
  refl μ x U := by
    have h := plaqStressTensorField_actConf (reflAxis μ) (reflAxisCompat μ N) s hs_conj hs_inv
      α γ x U
    rwa [actCell_reflAxis, axisSign_reflAxis, axisSign_reflAxis] at h

end Three

/-! ## Section 4. The sum of the copies of a sum over cells -/

section Coefficients

variable {m N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The sum of `f x` times the field `O` at the cell `x`. -/
def cellFieldSum {G : Type*} (O : Site4D N → (Link4D N → G) → ℝ) (f : Site4D N → ℝ)
    (U : Link4D N → G) : ℝ :=
  ∑ x : Site4D N, f x * O x U

/-- The coefficients of the copy at the tile `t` of a sum with the coefficients `f`. -/
def copyCoeff (σ : Fin 4 → ℝ) (L : ℕ) (t : ∀ κ, ZMod (m κ)) (f : Site4D N → ℝ)
    (y : Site4D N) : ℝ :=
  ∑ x : Site4D N, if tileCell L t x = y then tileSign σ t * f x else 0

/-- The coefficients of the sum over all tiles of the copies of a sum with the coefficients
    `f`. -/
def allTileCoeff (σ : Fin 4 → ℝ) (m : Fin 4 → ℕ) [∀ μ, NeZero (m μ)] (L : ℕ) (f : Site4D N → ℝ)
    (y : Site4D N) : ℝ :=
  ∑ t : (∀ κ, ZMod (m κ)), copyCoeff σ L t f y

variable [∀ μ, NeZero (m μ)]

/-- **THE COPY OF A SUM OVER CELLS IS A SUM OVER CELLS.** -/
theorem cellFieldSum_tilePull {G : Type*} [Group G] [MeasurableSpace G] {L : ℕ}
    (hN : ∀ μ, N μ = m μ * L) (h2 : ∀ μ, 2 ∣ m μ) {σ : Fin 4 → ℝ}
    {O : Site4D N → (Link4D N → G) → ℝ} (hO : IsCellChannel σ O) (f : Site4D N → ℝ)
    (t : ∀ κ, ZMod (m κ)) (U : Link4D N → G) :
    cellFieldSum O f (tilePull L t U) = cellFieldSum O (copyCoeff σ L t f) U := by
  unfold cellFieldSum copyCoeff
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), hO.tilePull_eq hN h2]
  ring

/-- **THE SUM OF ALL COPIES OF A SUM OVER CELLS IS A SUM OVER CELLS.** -/
theorem tileSum_cellFieldSum {G : Type*} [Group G] [MeasurableSpace G] {L : ℕ}
    (hN : ∀ μ, N μ = m μ * L) (h2 : ∀ μ, 2 ∣ m μ) {σ : Fin 4 → ℝ}
    {O : Site4D N → (Link4D N → G) → ℝ} (hO : IsCellChannel σ O) (f : Site4D N → ℝ)
    (U : Link4D N → G) :
    tileSum G m L (cellFieldSum O f) U = cellFieldSum O (allTileCoeff σ m L f) U := by
  unfold tileSum
  simp only [cellFieldSum_tilePull hN h2 hO f]
  unfold cellFieldSum allTileCoeff
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul ..).symm

omit [∀ μ, NeZero (N μ)] [∀ μ, NeZero (m μ)] in
theorem tileCell_injective (L : ℕ) (t : ∀ κ, ZMod (m κ)) :
    Injective (tileCell L t : Site4D N → Site4D N) := by
  intro x y h
  funext κ
  have hκ := congrFun h κ
  by_cases hp : (t κ).val % 2 = 1
  · rw [tileCell_odd hp, tileCell_odd hp] at hκ
    exact sub_right_injective (sub_left_injective hκ)
  · rw [tileCell_even hp, tileCell_even hp] at hκ
    exact add_left_cancel hκ

/-- The cells of the base tile read from two tiles are the same cell for the same tile only. -/
theorem tile_eq_of_tileCell_eq {L : ℕ} (hN : ∀ μ, N μ = m μ * L) {t t' : ∀ κ, ZMod (m κ)}
    {x x' : Site4D N} (hx : ∀ κ, (x κ).val < L) (hx' : ∀ κ, (x' κ).val < L)
    (h : tileCell L t x = tileCell L t' x') : t = t' := by
  have hlt : ∀ (t : ∀ κ, ZMod (m κ)) (x : Site4D N), (∀ κ, (x κ).val < L) → ∀ κ,
      (tileCell L t x κ - tileOff (N κ) L (t κ)).val < L := by
    intro t x hx κ
    have hxκ := hx κ
    by_cases hp : (t κ).val % 2 = 1
    · have e : tileCell L t x κ - tileOff (N κ) L (t κ) =
          ((L - 1 - (x κ).val : ℕ) : ZMod (N κ)) := by
        rw [tileCell_odd hp, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          ZMod.natCast_zmod_val, Nat.cast_one]
        ring
      have hm : 0 < m κ := NeZero.pos (m κ)
      have hle : L ≤ N κ := by
        rw [hN κ]
        exact Nat.le_mul_of_pos_left L hm
      rw [e, ZMod.val_natCast_of_lt (by omega)]
      omega
    · rw [tileCell_even hp, add_sub_cancel_left]
      exact hxκ
  funext κ
  refine eq_of_sub_tileOff_eq (hN κ) (x := tileCell L t x κ) ?_
  have h1 : (tileCell L t x κ - tileOff (N κ) L (t κ)).val < L := hlt t x hx κ
  have h2 : (tileCell L t x κ - tileOff (N κ) L (t' κ)).val < L := by
    rw [h]
    exact hlt t' x' hx' κ
  have h3 := (val_sub_tileOff_mod (hN κ) (tileCell L t x κ) (t κ)).trans
    (val_sub_tileOff_mod (hN κ) (tileCell L t x κ) (t' κ)).symm
  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h3

omit [∀ μ, NeZero (m μ)] in
/-- The coefficients of a copy have at most the size of the coefficients. -/
theorem abs_copyCoeff_le {σ : Fin 4 → ℝ} (hσ : ∀ μ, σ μ * σ μ = 1) (L : ℕ)
    (t : ∀ κ, ZMod (m κ)) {f : Site4D N → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C)
    (y : Site4D N) : |copyCoeff σ L t f y| ≤ C := by
  unfold copyCoeff
  by_cases h : ∃ x₀, tileCell L t x₀ = y
  · obtain ⟨x₀, hx₀⟩ := h
    rw [Finset.sum_eq_single x₀ (fun x _ hx ↦ ite_eq_right fun hxy ↦
        hx (tileCell_injective L t (hxy.trans hx₀.symm)))
      (fun h ↦ (h (Finset.mem_univ x₀)).elim), ite_eq_left hx₀, abs_mul, abs_tileSign hσ, one_mul]
    exact hf x₀
  · rw [Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun hxy ↦ h ⟨x, hxy⟩, abs_zero]
    exact hC

/-- **THE COEFFICIENTS OF THE SUM OF ALL COPIES** have at most the size of the coefficients, for
    coefficients on the cells of the base tile. -/
theorem abs_allTileCoeff_le {σ : Fin 4 → ℝ} (hσ : ∀ μ, σ μ * σ μ = 1) {L : ℕ}
    (hN : ∀ μ, N μ = m μ * L) {f : Site4D N → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C)
    (hf_loc : ∀ x, f x ≠ 0 → ∀ κ, (x κ).val < L) (y : Site4D N) :
    |allTileCoeff σ m L f y| ≤ C := by
  have hzero : ∀ t : (∀ κ, ZMod (m κ)), copyCoeff σ L t f y ≠ 0 →
      ∃ x, (∀ κ, (x κ).val < L) ∧ tileCell L t x = y := by
    intro t ht
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    by_cases hxy : tileCell L t x = y
    · rw [ite_eq_left hxy] at hx
      exact ⟨x, hf_loc x (right_ne_zero_of_mul hx), hxy⟩
    · exact absurd (ite_eq_right hxy) hx
  unfold allTileCoeff
  by_cases h : ∃ t₀ : (∀ κ, ZMod (m κ)), copyCoeff σ L t₀ f y ≠ 0
  · obtain ⟨t₀, ht₀⟩ := h
    obtain ⟨x₀, hx₀, hy₀⟩ := hzero t₀ ht₀
    rw [Finset.sum_eq_single t₀ (fun t _ ht ↦ by
        by_contra hne
        obtain ⟨x, hx, hy⟩ := hzero t hne
        exact ht (tile_eq_of_tileCell_eq hN hx hx₀ (hy.trans hy₀.symm)))
      (fun h ↦ (h (Finset.mem_univ t₀)).elim)]
    exact abs_copyCoeff_le hσ L t₀ hC hf y
  · rw [Finset.sum_eq_zero fun t _ ↦ by
      by_contra hne
      exact h ⟨t, hne⟩, abs_zero]
    exact hC

end Coefficients

/-! ## Section 5. The two laws of the excess variance of the cell field -/

section Couplings

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {m n : Fin 4 → ℕ} [∀ μ, NeZero (m μ)] {L : ℕ}

/-- **THE EXCESS CONDITIONAL VARIANCE OF THE CELL FIELD AT A TILE** is the difference of two
    variances under Wilson's laws with a coupling on every plaquette: that of the copy given the
    links outside `P`, less the one for one tile of the sum of all copies on the torus. -/
theorem excessCondVar_cellSum (hN : ∀ μ, N μ = m μ * L) (hm : ∀ μ, m μ = 2 * n μ) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β a : ℝ) (P : Link4D N → Prop) [DecidablePred P]
    (t : ∀ κ, ZMod (m κ)) (f : Site4D N → ℝ) (W : Link4D N → G) :
    excessCondVar G s β P m L t (cellSum s f) a W =
      couplingCondVar G s (tiltedCoupling s β a (copyCoeff (fun _ ↦ 1) L t f)) P
          (cellSum s (copyCoeff (fun _ ↦ 1) L t f)) W -
        (Fintype.card (∀ κ, ZMod (m κ)) : ℝ)⁻¹ *
          couplingVar G s (tiltedCoupling s β a (allTileCoeff (fun _ ↦ 1) m L f))
            (cellSum s (allTileCoeff (fun _ ↦ 1) m L f)) := by
  have h2 : ∀ μ, 2 ∣ m μ := fun μ ↦ ⟨n μ, hm μ⟩
  have hO := isCellChannel_plaqCubeCellField (N := N) hs_conj hs_inv
  have e1 : (fun V : Link4D N → G ↦ cellSum s f (tilePull L t V)) =
      cellSum s (copyCoeff (fun _ ↦ 1) L t f) :=
    funext fun V ↦ cellFieldSum_tilePull hN h2 hO f t V
  have e2 : tileSum G m L (cellSum s f) = cellSum s (allTileCoeff (fun _ ↦ 1) m L f) :=
    funext fun V ↦ tileSum_cellFieldSum hN h2 hO f V
  have hb1 := wilsonAction4D_add_mul_cellSum (G := G) s β a (copyCoeff (fun _ ↦ 1) L t f)
  have hb2 := wilsonAction4D_add_mul_cellSum (G := G) s β a (allTileCoeff (fun _ ↦ 1) m L f)
  rw [excessCondVar, e1, e2, condTiltVar, torusTiltVar, couplingCondVar, couplingVar,
    condTiltMean_eq_couplingCondExpect hs β a P hb1,
    condTiltMean_eq_couplingCondExpect hs β a P hb1, torusTiltMean_eq_expMean hs β a hb2,
    torusTiltMean_eq_expMean hs β a hb2]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **THE WINDOW OF THE COUPLINGS OF THE TWO LAWS.** For coefficients of the size at most `1` on
    the cells of the base tile every coupling of the two laws of `excessCondVar_cellSum` is in the
    interval of the half width `|a| / (6 * s 1)` around `β`. -/
theorem abs_tiltedCoupling_copies_sub_le (hN : ∀ μ, N μ = m μ * L) {s : G → ℝ} (hs1 : 0 < s 1)
    (β a : ℝ) {f : Site4D N → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (hf_loc : ∀ x, f x ≠ 0 → ∀ κ, (x κ).val < L) (t : ∀ κ, ZMod (m κ)) (p : Plaquette4D N) :
    |tiltedCoupling s β a (copyCoeff (fun _ ↦ 1) L t f) p - β| ≤ |a| / (6 * s 1) ∧
      |tiltedCoupling s β a (allTileCoeff (fun _ ↦ 1) m L f) p - β| ≤ |a| / (6 * s 1) :=
  ⟨abs_tiltedCoupling_sub_le hs1 β a
      (abs_copyCoeff_le (fun _ ↦ one_mul 1) L t zero_le_one hf) p,
    abs_tiltedCoupling_sub_le hs1 β a
      (abs_allTileCoeff_le (fun _ ↦ one_mul 1) hN zero_le_one hf hf_loc) p⟩

end Couplings

end

end Aperanton.ThreeChannelsReadFromTheTilesAndTheCouplingsOfTheAllTileTilt4D
