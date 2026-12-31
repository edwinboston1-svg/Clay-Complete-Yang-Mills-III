/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D
/-!
# The energy inside a window of a block step with frames that cannot save decays from its wall

Namespace `Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D`.

## What it binds

`siteEnergy`, the energy of one coarse site of a block step of SU(2) with frames: the plaquettes of
its block, `α₁` times the noise of its links, `α₂ / L ^ 2` times the energy of its frames above the
least one; `NewPair` and `pair_energy_le`, a new pair of field and frames in a window and what it
costs (the module `TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D`);
`exists_mesh_with_edges` (root 2978) and `sum_planes_mesh_le` (root 2979), the graded mesh and its
planes in the mean over its positions.

## What it proves

1. `edge_near`, `edgeSquare_le`: the products round the squares of the coarse edges of the mesh are
   within the size of the coarse plaquettes and the slips of the links at the corners of the cell.
2. `sum_slip_le`, `sum_frameSlip_le`, `sum_rim_le`, `layer_le`: the slips and the spreads summed
   over the `L ^ 4` positions of the mesh are at most `L ^ 4` times the costs of the links, and the
   layer of the mesh lies in the blocks near the wall.
3. `exists_position_le`: ONE POSITION AT WHICH THE NEW PAIR IS PAID BY THE WALL. There is a constant
   for all steps, windows, fields, frames and coarse fields: at one position the energy of the whole
   window for the new pair is at most this constant times the energy of the old pair near the wall
   and `t ^ 2` for every coarse place of the middle, `t` a bound of the coarse plaquettes.
4. `CannotSave α₁ α₂ L y₀ m δ U r V`: no change of the fine field and of the frames inside the
   window from `1` to `m` lowers the energy of the window by more than `δ`. `growth_step`: one step
   of twelve coarse places inwards.
5. `window_energy_le`: THE ENERGY INSIDE A WINDOW OF A PAIR THAT CANNOT SAVE. For all positive `α₁`,
   `α₂` there are `C` and `θ < 1` such that for every side `2 ^ J` of the blocks, every torus, every
   window of `m` places a side, every coarse field with plaquettes of size at most `t` in the window
   and every pair that saves at most `δ`: `12 k` places inside the wall the energy of the window is
   at most `C (t ^ 2 m ^ 4 + δ) + C θ ^ k m ^ 4 2 ^ (4 J)`.

## The proof

At every position the mesh has the products of the coarse links on its edges inside the middle, so
the new pair keeps the coarse field and costs the planes of the mesh and the slips at the wall. Over
all positions the planes with their factors, the slips and the spreads are the energy of the layer
near the wall with a number, so one position has at most the mean. If the pair cannot save, its
energy `A p` at the depth `p` is at most `δ + C t ^ 2 m ^ 4 + C (A p - A (p + 12))`, that is
`A (p + 12) ≤ (1 - 1 / C) A p + (δ + C t ^ 2 m ^ 4) / C`; the start is the bound of the energy of a
coarse site by `L ^ 4`.

## The row

Root 2911 (`least_energy_small`) has this law for a field of least energy without a block step. Here
the coarse field is held, any one with plaquettes of size `t`, the fine field and the frames are the
variables, and the energy is that of the exact weight of a step: the plaquettes, the noise of the
coarse links and the normalised weight of the frames.

## The constants at the values the hypotheses force

`C` is free of `J`, of `m`, of the torus, of the fields and of the coupling. AGAINST THE QUANTITY IT
STANDS BESIDE: for `α₁ = 2`, `α₂ = 1` it is about `3 · 10 ^ 21` times the square of the constant of
root 2978, so the wall is felt over about `4 · 10 ^ 22` times that square times
`log (2 ^ (4 J) / t ^ 2)` coarse places: a number and one logarithm of the side of the blocks. For a
window of that size the energy per coarse place is of the order `t ^ 2`, against `2 ^ (4 J)` for a
field that is only bounded.

## The controls

The coarse field one, `t = 0`, `δ = 0`: a pair that cannot save has an energy that falls by `θ` with
every twelve places, and the pair of ones has zero. `k` with `24 k ≥ m`: the inner window is empty.
The forged claim asks the bound for every pair: a field with plaquettes far from the unit at every
site has an energy of the order `2 ^ (4 J)` for every coarse place at every depth.

## The field it works towards

The chance that a coarse place of a block step has a rough fine field at an outside of any kind, by
the mechanism of root 2926: an event whose fields can all save is rare. This chance is what the
orders of the annulus means (root 2371) ask at every level, in the second hypothesis of the
end theorem of SU(2) (root 2935).

## The names it supplies

`corners`; `mem_corners`; `card_corners`; `slipSum`; `slipSum_nonneg`; `slip_le_slipSum`;
`edge_near`; `norm_two_products_le`; `edgeSquare_le`; `spots`; `mem_spots`; `card_spots`;
`sum_offsets`; `spot_injective`; `sum_slip_le`; `sum_frameSlip_le`; `sum_rim_le`; `layer_le`;
`card_win`; `grid_placeOf`; `sum_cells_le`; `exists_position_le`; `CannotSave`; `growth_step`;
`window_energy_le`.

## The domain of the statements

SU(2) in four dimensions; every `J ≥ 1`, every torus with the sides `2 ^ J * Nc μ`, `m + 4 ≤ Nc μ`;
every fine field, all frames, every coarse field; `α₁`, `α₂` positive.
-/

set_option autoImplicit false

namespace Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (TwoSided along along_zero along_succ
  offOne offOne_nonneg cell cell_nonneg squareHol squareHol_one)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D (UnitField defect defect_comm next run
  run_succ up up_self up_ne)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D (Field4 shiftField Active active_link cor lo
  FaceOf)
open Aperanton.AGradedMeshWithAMiddleOfAnySizeAndNewProductsOnItsCoarseEdges4D (side lo_add_side
  MeshWith edge edgeSquare norm_edge exists_mesh_with_edges)
open Aperanton.ThePlaquettesOfAGradedMeshOnThePlanesThroughItsCornersInTheMeanOverItsPlaces4D
  (offsets mem_offsets card_offsets fieldSum fieldSum_nonneg region mem_region layer mem_layer
  cells mem_cells onPlanes mem_onPlanes sum_planes_mesh_le)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  coarseOf NearBlock cubeLinks blockWeight blockWeight_nonneg)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
open Aperanton.TheFramesAndTheLinesOfAFieldReadFromOneSiteAlongTheCombPaths4D
open Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D
  renaming sum_ite_le → sum_if_le

/-! ## Section 1. The products round the squares of the grid -/

section Squares

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L c₀ c₁ : ℕ}

/-- **(1) `corners`.** The coarse places at the corners of the cell with the first corner `c`. -/
def corners (c : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset fun μ ↦ Finset.Icc (c μ) (c μ + 1)

theorem mem_corners {c d : Fin 4 → ℕ} : d ∈ corners c ↔ ∀ μ, c μ ≤ d μ ∧ d μ ≤ c μ + 1 := by
  rw [corners, Fintype.mem_piFinset]
  exact forall_congr' fun μ ↦ Finset.mem_Icc

theorem card_corners (c : Fin 4 → ℕ) : (corners c).card = 16 := by
  have h1 : ∀ μ : Fin 4, (Finset.Icc (c μ) (c μ + 1)).card = 2 := fun μ ↦ by
    rw [Nat.card_Icc]
    omega
  rw [corners, Fintype.card_piFinset, Finset.prod_congr rfl fun μ _ ↦ h1 μ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  norm_num

/-- **(1) `slipSum`.** The slips of the links from the corners of a cell. -/
def slipSum (L c₀ c₁ : ℕ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (w c : Fin 4 → ℕ) : ℝ :=
  ∑ d ∈ corners c, ∑ ν, slip L c₀ c₁ U r V y₀ w d ν

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem slipSum_nonneg (L c₀ c₁ : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc)
    (w c : Fin 4 → ℕ) : 0 ≤ slipSum L c₀ c₁ U r V y₀ w c :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ slip_nonneg _ _ _ _ _ _ _ _ _ _

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem slip_le_slipSum (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (w : Fin 4 → ℕ) {c d : Fin 4 → ℕ}
    (hd : d ∈ corners c) (ν : Fin 4) :
    slip L c₀ c₁ U r V y₀ w d ν ≤ slipSum L c₀ c₁ U r V y₀ w c :=
  (Finset.single_le_sum (f := fun ν ↦ slip L c₀ c₁ U r V y₀ w d ν)
    (fun _ _ ↦ slip_nonneg _ _ _ _ _ _ _ _ _ _) (Finset.mem_univ ν)).trans
    (Finset.single_le_sum (f := fun d ↦ ∑ ν, slip L c₀ c₁ U r V y₀ w d ν)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ slip_nonneg _ _ _ _ _ _ _ _ _ _) hd)

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- **(1) `edge_near`.** The product of a coarse edge of the mesh is the value of its coarse link
    read in the frames at the spots, up to the slip of the link. -/
theorem edge_near (hR : Room L Nf Nc c₀ c₁) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc)
    {w : Fin 4 → ℕ} (hw : ∀ i, w i < L) {d : Fin 4 → ℕ} (hd : ∀ μ, d μ ≤ c₁ + 6) (ν : Fin 4) :
    ‖edge (fieldAt (blockBase L y₀) (baseAt L c₀ w) U) (products L c₀ r V y₀ w) (L * (c₁ - c₀)) L
        (grid L c₀ d) ν - quat (frameAt L r y₀ w d * V (pt y₀ d, ν) *
          (frameAt L r y₀ w (Function.update d ν (d ν + 1)))⁻¹)‖ ≤
      slip L c₀ c₁ U r V y₀ w d ν := by
  classical
  have hL := hR.pos
  unfold edge slip
  by_cases hact : Active (0 : Fin 4 → ℤ) (L * (c₁ - c₀)) L (grid L c₀ d) {ν}
  · simp only [hact, ↓reduceIte]
    unfold products
    rw [placeOf_grid hL, sub_self, norm_zero]
  · simp only [hact, ↓reduceIte]
    have h1 : ∀ μ, spot L d w μ + 1 < Nf μ := fun μ ↦ room_place_lt hR (by
      rw [spot_div hL hw]
      have h2 := hd μ
      omega)
    have h2 : spot L d w ν + L ≤ Nf ν := by
      have h3 : L * d ν ≤ L * (c₁ + 6) := Nat.mul_le_mul_left L (hd ν)
      have h4 := Nat.mul_le_mul_left L (hR.high ν)
      have h5 : L * (c₁ + 10) = L * (c₁ + 6) + L * 4 := by rw [← Nat.mul_add]
      have h6 := hw ν
      rw [hR.fine ν]
      change L * d ν + w ν + L ≤ L * Nc ν
      omega
    have h3 := reads_run (reads_fieldAt (blockBase L y₀) (baseAt L c₀ w) U)
      (fun μ ↦ (Nat.lt_succ_self _).trans (h1 μ)) ν L h2
    rw [intAt_spot] at h3
    have h4 : axisHol U (pt (blockBase L y₀) (spot L d w)) ν L = frameAt L r y₀ w d *
        framedLine L U r (pt y₀ d, ν) (pt (blockBase L y₀) (spot L d w)) *
          (frameAt L r y₀ w (Function.update d ν (d ν + 1)))⁻¹ := by
      rw [framedLine_spot]
      group
    rw [← h3, h4]
    exact norm_sub_mul_mul_le twoSided_quatHom _ _ _ _

/-- Four unit quaternions against four others. -/
theorem norm_two_products_le {a b c d a' b' c' d' : ℍ} (hb : ‖b‖ = 1) (hd : ‖d‖ = 1)
    (ha' : ‖a'‖ = 1) (hc' : ‖c'‖ = 1) : ‖a * b - c * d‖ ≤
      ‖a' * b' - c' * d'‖ + ‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖ + ‖d - d'‖ := by
  have e : a * b - c * d = (a' * b' - c' * d') + (a - a') * b + a' * (b - b') -
      (c - c') * d - c' * (d - d') := by
    noncomm_ring
  have h1 : ‖(a - a') * b‖ = ‖a - a'‖ := by rw [norm_mul, hb, mul_one]
  have h2 : ‖a' * (b - b')‖ = ‖b - b'‖ := by rw [norm_mul, ha', one_mul]
  have h3 : ‖(c - c') * d‖ = ‖c - c'‖ := by rw [norm_mul, hd, mul_one]
  have h4 : ‖c' * (d - d')‖ = ‖d - d'‖ := by rw [norm_mul, hc', one_mul]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h5 := norm_sub_le ((a' * b' - c' * d') + (a - a') * b + a' * (b - b')) ((c - c') * d)
  have h6 := norm_add_le ((a' * b' - c' * d') + (a - a') * b) (a' * (b - b'))
  have h7 := norm_add_le (a' * b' - c' * d') ((a - a') * b)
  linarith

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- **(1) `edgeSquare_le`.** THE PRODUCTS ROUND THE SQUARES OF A CELL are within the size of the
    coarse plaquettes and four times the slips of the links from the corners of the cell of the
    unit. -/
theorem edgeSquare_le (hR : Room L Nf Nc c₀ c₁) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) {V : Link4D Nc → SU2Group} {y₀ : Site4D Nc}
    {w : Fin 4 → ℕ} (hw : ∀ i, w i < L) {t : ℝ}
    (ht : ∀ d ∈ Win c₀ c₁, ∀ κ i, cell quatHom V (pt y₀ d) κ i ≤ t) {c : Fin 4 → ℕ}
    (hc : c ∈ Win c₀ (c₁ - 1)) {z' : Fin 4 → ℤ} {i k : Fin 4} (hik : i ≠ k)
    (hz : FaceOf (grid L c₀ c) L z' {i, k}) :
    edgeSquare (fieldAt (blockBase L y₀) (baseAt L c₀ w) U) (products L c₀ r V y₀ w)
        (L * (c₁ - c₀)) L z' i k ≤ t + 4 * slipSum L c₀ c₁ U r V y₀ w c := by
  classical
  have hL := hR.pos
  have hlt := hR.lt
  have hc1 := mem_win.mp hc
  obtain ⟨d, hd⟩ : ∃ d : Fin 4 → ℕ, ∀ l, d l = if z' l = grid L c₀ c l then c l else c l + 1 :=
    ⟨fun l ↦ if z' l = grid L c₀ c l then c l else c l + 1, fun _ ↦ rfl⟩
  have hdz : grid L c₀ d = z' := funext fun l ↦ by
    change (L : ℤ) * (((d l : ℕ) : ℤ) - c₀) = z' l
    rw [hd]
    by_cases h : z' l = grid L c₀ c l
    · simp only [h, ↓reduceIte]
      rfl
    · simp only [h, ↓reduceIte]
      have h1 : l ∉ ({i, k} : Finset (Fin 4)) := fun hl ↦ h ((hz l).1 hl)
      rcases (hz l).2 h1 with h2 | h2
      · exact absurd h2 h
      · rw [h2]
        change (L : ℤ) * (((c l + 1 : ℕ) : ℤ) - c₀) = (L : ℤ) * ((c l : ℤ) - c₀) + L
        push_cast
        ring
  have hdc : d ∈ corners c := mem_corners.mpr fun l ↦ by
    rw [hd]
    split_ifs <;> omega
  have hdi : d i = c i := by
    rw [hd]
    exact ite_eq_left ((hz i).1 (Finset.mem_insert_self i _))
  have hdk : d k = c k := by
    rw [hd]
    exact ite_eq_left ((hz k).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self k)))
  have hstep : ∀ ν : Fin 4, d ν = c ν → Function.update d ν (d ν + 1) ∈ corners c := by
    intro ν hν
    refine mem_corners.mpr fun l ↦ ?_
    by_cases hl : l = ν
    · subst hl
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne hl]
      exact mem_corners.mp hdc l
  have hup : ∀ e ∈ corners c, ∀ μ, e μ ≤ c₁ + 6 := fun e he μ ↦ by
    have h1 := mem_corners.mp he μ
    have h2 := hc1 μ
    omega
  have hdw : d ∈ Win c₀ c₁ := mem_win.mpr fun μ ↦ by
    have h1 := mem_corners.mp hdc μ
    have h2 := hc1 μ
    omega
  have n1 := edge_near hR U r V y₀ hw (hup d hdc) k
  have n2 := edge_near hR U r V y₀ hw (hup _ (hstep k hdk)) i
  have n3 := edge_near hR U r V y₀ hw (hup d hdc) i
  have n4 := edge_near hR U r V y₀ hw (hup _ (hstep i hdi)) k
  have m1 := slip_le_slipSum (L := L) (c₀ := c₀) (c₁ := c₁) U r V y₀ w hdc k
  have m2 := slip_le_slipSum (L := L) (c₀ := c₀) (c₁ := c₁) U r V y₀ w (hstep k hdk) i
  have m3 := slip_le_slipSum (L := L) (c₀ := c₀) (c₁ := c₁) U r V y₀ w hdc i
  have m4 := slip_le_slipSum (L := L) (c₀ := c₀) (c₁ := c₁) U r V y₀ w (hstep i hdi) k
  have hu : ∀ z ν, ‖edge (fieldAt (blockBase L y₀) (baseAt L c₀ w) U) (products L c₀ r V y₀ w)
      (L * (c₁ - c₀)) L z ν‖ = 1 := fun z ν ↦
    norm_edge (unit_fieldAt _ _ U) (unit_products L c₀ r V y₀ w) z ν
  unfold edgeSquare
  rw [← hdz, ← grid_next, ← grid_next]
  refine (norm_two_products_le (hu _ _) (hu _ _) (norm_quat (frameAt L r y₀ w d *
    V (pt y₀ d, k) * (frameAt L r y₀ w (Function.update d k (d k + 1)))⁻¹))
    (norm_quat (frameAt L r y₀ w d * V (pt y₀ d, i) *
      (frameAt L r y₀ w (Function.update d i (d i + 1)))⁻¹))
    (b' := quat (frameAt L r y₀ w (Function.update d k (d k + 1)) *
      V (pt y₀ (Function.update d k (d k + 1)), i) * (frameAt L r y₀ w
        (Function.update (Function.update d k (d k + 1)) i
          (Function.update d k (d k + 1) i + 1)))⁻¹))
    (d' := quat (frameAt L r y₀ w (Function.update d i (d i + 1)) *
      V (pt y₀ (Function.update d i (d i + 1)), k) * (frameAt L r y₀ w
        (Function.update (Function.update d i (d i + 1)) k
          (Function.update d i (d i + 1) k + 1)))⁻¹))).trans ?_
  have hcom : Function.update (Function.update d i (d i + 1)) k
      (Function.update d i (d i + 1) k + 1) = Function.update (Function.update d k (d k + 1)) i
        (Function.update d k (d k + 1) i + 1) := by
    rw [Function.update_of_ne hik.symm, Function.update_of_ne hik, Function.update_comm hik]
  have h5 : ‖quat (frameAt L r y₀ w d * V (pt y₀ d, k) *
      (frameAt L r y₀ w (Function.update d k (d k + 1)))⁻¹) *
      quat (frameAt L r y₀ w (Function.update d k (d k + 1)) *
        V (pt y₀ (Function.update d k (d k + 1)), i) * (frameAt L r y₀ w
          (Function.update (Function.update d k (d k + 1)) i
            (Function.update d k (d k + 1) i + 1)))⁻¹) -
      quat (frameAt L r y₀ w d * V (pt y₀ d, i) *
        (frameAt L r y₀ w (Function.update d i (d i + 1)))⁻¹) *
      quat (frameAt L r y₀ w (Function.update d i (d i + 1)) *
        V (pt y₀ (Function.update d i (d i + 1)), k) * (frameAt L r y₀ w
          (Function.update (Function.update d i (d i + 1)) k
            (Function.update d i (d i + 1) k + 1)))⁻¹)‖ ≤ t := by
    rw [hcom, ← quat_mul, ← quat_mul]
    obtain ⟨g, hg⟩ : ∃ g, g = frameAt L r y₀ w (Function.update (Function.update d k (d k + 1)) i
      (Function.update d k (d k + 1) i + 1)) := ⟨_, rfl⟩
    rw [← hg]
    have e1 : ∀ (p x y q z : SU2Group), p * x * q⁻¹ * (q * y * z⁻¹) = p * (x * y) * z⁻¹ :=
      fun p x y q z ↦ by group
    rw [e1, e1]
    refine (norm_sub_mul_mul_le twoSided_quatHom _ _ _ _).trans ?_
    have h6 := ht d hdw k i
    rw [cell_eq_norm_sub, ← quat_mul, ← quat_mul, shift_pt, shift_pt] at h6
    exact h6
  linarith

end Squares

/-! ## Section 2. The sums over the positions -/

section Positions

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L c₀ c₁ : ℕ}

/-- **(2) `spots`.** The positions of a spot in a block. -/
def spots (L : ℕ) : Finset (Fin 4 → ℕ) := boxN (fun _ ↦ 0) L

theorem mem_spots {w : Fin 4 → ℕ} : w ∈ spots L ↔ ∀ i, w i < L := by
  rw [spots, mem_boxN]
  refine forall_congr' fun i ↦ ?_
  omega

theorem card_spots (L : ℕ) : (spots L).card = L ^ 4 := card_boxN _ _

/-- The positions as integer vectors. -/
theorem sum_offsets (L : ℕ) (G : (Fin 4 → ℕ) → ℝ) :
    ∑ v ∈ offsets L, G (fun i ↦ (v i).toNat) = ∑ w ∈ spots L, G w := by
  refine Finset.sum_nbij' (fun v i ↦ (v i).toNat) (fun w i ↦ ((w i : ℕ) : ℤ)) (fun v hv ↦ ?_)
    (fun w hw ↦ ?_) (fun v hv ↦ ?_) (fun w _ ↦ ?_) fun _ _ ↦ rfl
  · refine mem_spots.mpr fun i ↦ ?_
    have h1 := mem_offsets.mp hv i
    omega
  · refine mem_offsets.mpr fun i ↦ ?_
    have h1 := mem_spots.mp hw i
    omega
  · refine funext fun i ↦ ?_
    have h1 := mem_offsets.mp hv i
    exact Int.toNat_of_nonneg h1.1
  · exact funext fun i ↦ Int.toNat_natCast _

theorem spot_injective (hL : 0 < L) (c : Fin 4 → ℕ) : Function.Injective fun w ↦ spot L c w :=
  fun w w' h ↦ funext fun i ↦ by
    have h1 : L * c i + w i = L * c i + w' i := congrFun h i
    have h2 := hL
    omega

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- **(2) `sum_slip_le`.** Over all positions the squares of the slips of a coarse link add up to at
    most `L ^ 4` times the spread of its lines. -/
theorem sum_slip_le (hL : 0 < L) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc)
    (c : Fin 4 → ℕ) (ν : Fin 4) :
    ∑ w ∈ spots L, slip L c₀ c₁ U r V y₀ w c ν ^ 2 ≤ (L : ℝ) ^ 4 * lineSpread L U r V y₀ c ν := by
  classical
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨F, hF⟩ : ∃ F : (Fin 4 → ℕ) → ℝ, ∀ a, F a = ‖quat (framedLine L U r (pt y₀ c, ν)
      (pt (blockBase L y₀) a)) - quat (V (pt y₀ c, ν))‖ ^ 2 := ⟨_, fun _ ↦ rfl⟩
  have h1 : ∑ w ∈ spots L, slip L c₀ c₁ U r V y₀ w c ν ^ 2 ≤ ∑ w ∈ spots L, F (spot L c w) := by
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [hF]
    unfold slip
    split_ifs
    · rw [zero_pow two_ne_zero]
      exact sq_nonneg _
    · exact le_rfl
  have h2 : ∑ w ∈ spots L, F (spot L c w) ≤ ∑ a ∈ boxN (blockCorner L c) L, F a :=
    sum_inj_le (spot_injective hL c) (fun w hw ↦ spot_mem (mem_spots.mp hw) c) fun a ↦ by
      rw [hF]
      exact sq_nonneg _
  have h3 : (L : ℝ) ^ 4 * lineSpread L U r V y₀ c ν = ∑ a ∈ boxN (blockCorner L c) L, F a := by
    unfold lineSpread
    rw [card_boxN, Nat.cast_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    simp only [hF]
  rw [h3]
  exact h1.trans h2

/-- **(2) `sum_frameSlip_le`.** Over all positions the slips of the frames of a coarse place add up
    to at most `4 L ^ 2` times the energy of the frames. -/
theorem sum_frameSlip_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (y₀ : Site4D Nc)
    {c : Fin 4 → ℕ} (hc : ∀ μ, 1 ≤ c μ) (hc' : ∀ μ, c μ + 2 ≤ Nc μ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) :
    ∑ w ∈ spots L, frameSlip L U r y₀ w c ≤
      (L : ℝ) ^ 4 * (4 * (cornerEnergy (cubeLinks L) U r (pt y₀ c) / (L : ℝ) ^ 2)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨F, hF⟩ : ∃ F : (Fin 4 → ℕ) → ℝ, ∀ q, F q = ∑ a ∈ boxN (blockCorner L c) L,
      offOne quatHom ((r (pt y₀ c, pt (blockBase L y₀) q))⁻¹ * comb U (blockBase L y₀) q a 4 *
        r (pt y₀ c, pt (blockBase L y₀) a)) ^ 2 := ⟨_, fun _ ↦ rfl⟩
  have h1 : ∀ w, frameSlip L U r y₀ w c = ((L : ℝ) ^ 4)⁻¹ * F (spot L c w) := fun w ↦ by
    rw [hF]
    rfl
  have h2 : ∑ w ∈ spots L, F (spot L c w) ≤ ∑ q ∈ boxN (blockCorner L c) L, F q :=
    sum_inj_le (spot_injective hL c) (fun w hw ↦ spot_mem (mem_spots.mp hw) c) fun q ↦ by
      rw [hF]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 := su2_comb_frames_le hL hNf y₀ hc hc' U r
  simp only [← hF] at h3
  simp only [h1]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- **(2) `sum_rim_le`.** Over all positions the slips and the spreads at one coarse link add up to
    at most `8 L ^ 4` times the cost of the link. -/
theorem sum_rim_le (hR : Room L Nf Nc c₀ c₁) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc)
    {c : Fin 4 → ℕ} (hc : c ∈ Shell c₀ c₁ 4 0) (ν : Fin 4) :
    ∑ w ∈ spots L, (slip L c₀ c₁ U r V y₀ w c ν ^ 2 + 2 * (lineSpread L U r V y₀ c ν +
      frameSlip L U r y₀ w c + frameSlip L U r y₀ w (Function.update c ν (c ν + 1)))) ≤
      (L : ℝ) ^ 4 * (8 * linkCost L U r V y₀ c ν) := by
  have hL := hR.pos
  have h7 := hR.low
  have hc1 := (mem_shell.mp hc).1
  have h1 := sum_slip_le (c₀ := c₀) (c₁ := c₁) hL U r V y₀ c ν
  have h2 := sum_frameSlip_le hL hR.fine y₀ (c := c) (fun μ ↦ by
    have h3 := hc1 μ
    omega) (fun μ ↦ by
    have h3 := hc1 μ
    have h4 := hR.high μ
    omega) U r
  have hstep : ∀ μ, c μ ≤ Function.update c ν (c ν + 1) μ ∧
      Function.update c ν (c ν + 1) μ ≤ c μ + 1 := fun μ ↦ by
    by_cases hμ : μ = ν
    · subst hμ
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne hμ]
      omega
  have h3 := sum_frameSlip_le hL hR.fine y₀ (c := Function.update c ν (c ν + 1)) (fun μ ↦ by
    have h3 := hc1 μ
    have h4 := hstep μ
    omega) (fun μ ↦ by
    have h3 := hc1 μ
    have h4 := hR.high μ
    have h5 := hstep μ
    omega) U r
  have e1 : ∑ w ∈ spots L, (slip L c₀ c₁ U r V y₀ w c ν ^ 2 + 2 * (lineSpread L U r V y₀ c ν +
      frameSlip L U r y₀ w c + frameSlip L U r y₀ w (Function.update c ν (c ν + 1)))) =
      ∑ w ∈ spots L, slip L c₀ c₁ U r V y₀ w c ν ^ 2 +
        2 * ((L : ℝ) ^ 4 * lineSpread L U r V y₀ c ν + ∑ w ∈ spots L, frameSlip L U r y₀ w c +
          ∑ w ∈ spots L, frameSlip L U r y₀ w (Function.update c ν (c ν + 1))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, card_spots, nsmul_eq_mul, Nat.cast_pow]
  rw [e1]
  have h4 := lineSpread_nonneg L U r V y₀ c ν
  have h5 : 0 ≤ (L : ℝ) ^ 4 * lineSpread L U r V y₀ c ν := mul_nonneg (by positivity) h4
  unfold linkCost
  rw [shift_pt, add_div]
  linarith

/-- The plaquettes of the layer round the middle are plaquettes of the blocks near the wall. -/
theorem layer_le (hR : Room L Nf Nc c₀ c₁) (U : Link4D Nf → SU2Group) (y₀ : Site4D Nc) :
    fieldSum (layer (L * (c₁ - c₀)) L) (fieldAt (blockBase L y₀) (baseAt L c₀ fun _ ↦ 0) U) ≤
      ∑ c ∈ Shell c₀ c₁ 6 5, blockPlaq L U (pt y₀ c) := by
  classical
  have hL := hR.pos
  have h7 := hR.low
  have hlt := hR.lt
  obtain ⟨g, hg⟩ : ∃ g : (Fin 4 → ℕ) → ℝ, ∀ a, g a = ∑ κ, ∑ i,
      cell quatHom U (pt (blockBase L y₀) a) κ i ^ 2 := ⟨_, fun _ ↦ rfl⟩
  have hg0 : ∀ a, 0 ≤ g a := fun a ↦ by
    rw [hg]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hN : ∀ c ∈ Shell c₀ c₁ 6 5, ∀ μ, c μ < Nc μ := fun c hc μ ↦ by
    have h1 := (mem_shell.mp hc).1 μ
    have h2 := hR.high μ
    omega
  have h0 : ∑ c ∈ Shell c₀ c₁ 6 5, blockPlaq L U (pt y₀ c) =
      ∑ a ∈ places L (Shell c₀ c₁ 6 5), g a := by
    rw [sum_places hL]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [blockPlaq_pt hL hR.fine y₀ (hN c hc) U]
    simp only [hg]
  rw [h0]
  have e0 : L * c₀ = L * (c₀ - 5) + L * 5 := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have e1 : L * c₁ = L * c₀ + L * (c₁ - c₀) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  -- the place of a site of the layer
  obtain ⟨f, hf⟩ : ∃ f : (Fin 4 → ℤ) → Fin 4 → ℕ, ∀ b i, f b i = (b i + ((L * c₀ : ℕ) : ℤ)).toNat :=
    ⟨fun b i ↦ (b i + ((L * c₀ : ℕ) : ℤ)).toNat, fun _ _ ↦ rfl⟩
  have hb : ∀ b ∈ layer (L * (c₁ - c₀)) L, ∀ i, ((f b i : ℕ) : ℤ) = b i + ((L * c₀ : ℕ) : ℤ) ∧
      c₀ - 5 ≤ f b i / L ∧ f b i / L ≤ c₁ + 6 := by
    intro b hb i
    have h1 := (mem_layer.mp hb).1 i
    have h2 : ((f b i : ℕ) : ℤ) = b i + ((L * c₀ : ℕ) : ℤ) := by
      rw [hf]
      exact Int.toNat_of_nonneg (by omega)
    refine ⟨h2, (Nat.le_div_iff_mul_le hL).mpr ?_, Nat.lt_succ_iff.mp
      ((Nat.div_lt_iff_lt_mul hL).mpr ?_)⟩
    · rw [Nat.mul_comm]
      omega
    · have e2 : (c₁ + 6).succ * L = L * c₁ + L * 7 := by
        rw [← Nat.mul_add, Nat.mul_comm]
      rw [e2]
      omega
  have h1 : fieldSum (layer (L * (c₁ - c₀)) L)
      (fieldAt (blockBase L y₀) (baseAt L c₀ fun _ ↦ 0) U) =
        ∑ b ∈ layer (L * (c₁ - c₀)) L, g (f b) := by
    unfold fieldSum
    refine Finset.sum_congr rfl fun b hbl ↦ ?_
    have h2 : intAt (f b) (baseAt L c₀ fun _ ↦ 0) = b := funext fun i ↦ by
      change ((f b i : ℕ) : ℤ) - ((L * c₀ + 0 : ℕ) : ℤ) = b i
      rw [(hb b hbl i).1, Nat.add_zero, add_sub_cancel_right]
    have h3 : ∀ μ, f b μ + 1 < Nf μ := fun μ ↦ room_place_lt hR (by
      have h4 := (hb b hbl μ).2.2
      omega)
    rw [hg]
    exact Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [reads_cell (reads_fieldAt (blockBase L y₀) (baseAt L c₀ fun _ ↦ 0) U)
        (fun μ ↦ (Nat.lt_succ_self _).trans (h3 μ)) (h3 κ) (h3 i), h2]
  rw [h1]
  refine (sum_comp_le f 1 (fun b hbl ↦ ?_) (fun a _ ↦ ?_) fun a _ ↦ hg0 a).trans
    (le_of_eq (by rw [Nat.cast_one, one_mul]))
  · refine (mem_places hL).mpr (mem_shell.mpr ⟨fun μ ↦ ?_, ?_⟩)
    · have h2 := (hb b hbl μ).2
      omega
    · obtain ⟨k, hk⟩ := (mem_layer.mp hbl).2
      have h2 := hb b hbl k
      refine ⟨k, ?_⟩
      rcases hk with hk | hk
      · left
        have h3 : f b k / L < c₀ + 3 := (Nat.div_lt_iff_lt_mul hL).mpr (by
          have e2 : (c₀ + 3) * L = L * c₀ + L * 3 := by rw [← Nat.mul_add, Nat.mul_comm]
          rw [e2]
          omega)
        change f b k / L ≤ c₀ + 5
        omega
      · right
        have h3 : c₁ - 3 ≤ f b k / L := (Nat.le_div_iff_mul_le hL).mpr (by
          have e2 : L * c₁ = L * (c₁ - 3) + L * 3 := by
            rw [← Nat.mul_add]
            congr 1
            omega
          rw [Nat.mul_comm]
          omega)
        change c₁ ≤ f b k / L + 5
        omega
  · refine Finset.card_le_one.mpr fun b hb1 b' hb2 ↦ funext fun i ↦ ?_
    obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hb1
    obtain ⟨h4, h5⟩ := Finset.mem_filter.mp hb2
    have h6 := (hb b h2 i).1
    have h8 := (hb b' h4 i).1
    rw [h3, ← h5, h8] at h6
    omega

end Positions

/-! ## Section 3. A position at which the new pair is paid by the wall -/

section Choice

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L c₀ c₁ : ℕ}

theorem card_win (i j : ℕ) : (Win i j).card = (j + 1 - i) ^ 4 := by
  rw [Win, Fintype.card_piFinset, Finset.prod_congr rfl fun _ _ ↦ Nat.card_Icc i j,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- The first corner of a cell of the middle is a place of the grid. -/
theorem grid_placeOf (hR : Room L Nf Nc c₀ c₁) {z : Fin 4 → ℤ}
    (hz : z ∈ cells (L * (c₁ - c₀)) L) :
    grid L c₀ (placeOf L c₀ z) = z ∧ placeOf L c₀ z ∈ Win c₀ (c₁ - 1) := by
  have hlt := hR.lt
  have hL0 : (0 : ℤ) < L := by exact_mod_cast hR.pos
  obtain ⟨h1, h2⟩ := mem_cells.mp hz
  have hM : ((L * (c₁ - c₀) : ℕ) : ℤ) = (L : ℤ) * ((c₁ : ℤ) - c₀) := by
    rw [Nat.cast_mul, Nat.cast_sub hlt.le]
  have h3 : ∀ i, ((placeOf L c₀ z i : ℕ) : ℤ) = z i / (L : ℤ) + c₀ ∧ 0 ≤ z i / (L : ℤ) ∧
      z i / (L : ℤ) + 1 ≤ (c₁ : ℤ) - c₀ := by
    intro i
    have h4 : 0 ≤ z i / (L : ℤ) := Int.ediv_nonneg (h2 i).1 hL0.le
    refine ⟨Int.toNat_of_nonneg (by omega), h4, ?_⟩
    have h5 := (h2 i).2
    rw [hM] at h5
    have h6 := Int.ediv_mul_cancel (h1 i)
    by_contra h
    push Not at h
    have h8 : (c₁ : ℤ) - c₀ ≤ z i / (L : ℤ) := by omega
    nlinarith
  refine ⟨funext fun i ↦ ?_, mem_win.mpr fun i ↦ ?_⟩
  · change (L : ℤ) * (((placeOf L c₀ z i : ℕ) : ℤ) - c₀) = z i
    rw [(h3 i).1, add_sub_cancel_right]
    exact Int.mul_ediv_cancel' (h1 i)
  · have h4 := h3 i
    omega

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- **(3) `sum_cells_le`.** The squares of the bounds of the squares of all cells of the middle. -/
theorem sum_cells_le (hR : Room L Nf Nc c₀ c₁) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc)
    (w : Fin 4 → ℕ) (t : ℝ) :
    ∑ z ∈ cells (L * (c₁ - c₀)) L, (t + 4 * slipSum L c₀ c₁ U r V y₀ w (placeOf L c₀ z)) ^ 2 ≤
      2 * t ^ 2 * ((c₁ - c₀ : ℕ) : ℝ) ^ 4 +
        165888 * ∑ d ∈ Shell c₀ c₁ 4 0, ∑ ν, slip L c₀ c₁ U r V y₀ w d ν ^ 2 := by
  classical
  have h7 := hR.low
  have hlt := hR.lt
  obtain ⟨G, hG⟩ : ∃ G : (Fin 4 → ℕ) → ℝ, ∀ d, G d = ∑ ν, slip L c₀ c₁ U r V y₀ w d ν ^ 2 :=
    ⟨_, fun _ ↦ rfl⟩
  have hG0 : ∀ d, 0 ≤ G d := fun d ↦ by
    rw [hG]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : ∑ z ∈ cells (L * (c₁ - c₀)) L,
      (t + 4 * slipSum L c₀ c₁ U r V y₀ w (placeOf L c₀ z)) ^ 2 ≤
      ∑ c ∈ Win c₀ (c₁ - 1), (t + 4 * slipSum L c₀ c₁ U r V y₀ w c) ^ 2 := by
    refine (sum_comp_le (placeOf L c₀) 1 (fun z hz ↦ (grid_placeOf hR hz).2) (fun c _ ↦ ?_)
      (g := fun c ↦ (t + 4 * slipSum L c₀ c₁ U r V y₀ w c) ^ 2) fun _ _ ↦ sq_nonneg _).trans
      (le_of_eq (by rw [Nat.cast_one, one_mul]))
    refine Finset.card_le_one.mpr fun z hz z' hz' ↦ ?_
    obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hz
    obtain ⟨h4, h5⟩ := Finset.mem_filter.mp hz'
    rw [← (grid_placeOf hR h2).1, ← (grid_placeOf hR h4).1, h3, h5]
  have h2 : ∀ c, (t + 4 * slipSum L c₀ c₁ U r V y₀ w c) ^ 2 ≤
      2 * t ^ 2 + 2048 * ∑ d ∈ corners c, G d := by
    intro c
    have h3 : slipSum L c₀ c₁ U r V y₀ w c ^ 2 ≤ 16 * ∑ d ∈ corners c, 4 * G d := by
      unfold slipSum
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      rw [card_corners]
      push_cast
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦ ?_) (by norm_num)
      refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_fin, hG]
      push_cast
      rfl
    rw [← Finset.mul_sum] at h3
    have h4 := sq_add_le t (4 * slipSum L c₀ c₁ U r V y₀ w c)
    rw [mul_pow] at h4
    linarith
  have h3 : ∑ c ∈ Win c₀ (c₁ - 1), ∑ d ∈ corners c, G d ≤ 81 * ∑ d ∈ Win c₀ c₁, G d := by
    refine sum_near_le (L := 1) one_pos (fun c hc μ ↦ ?_) (φ := id) Function.injective_id
      (S := corners) (fun c hc d hd ↦ ?_) (fun c hc d hd ↦ ?_) fun d _ ↦ hG0 d
    · have h4 := (mem_win.mp hc μ).1
      omega
    · refine mem_boxN.mpr fun μ ↦ ?_
      have h4 := mem_corners.mp hd μ
      change 1 * (c μ - 1) ≤ d μ ∧ d μ < 1 * (c μ - 1) + 3 * 1
      omega
    · refine mem_win.mpr fun μ ↦ ?_
      have h4 := mem_corners.mp hd μ
      have h5 := mem_win.mp hc μ
      change c₀ ≤ d μ ∧ d μ ≤ c₁
      omega
  have h4 : ∑ d ∈ Win c₀ c₁, G d ≤ ∑ d ∈ Shell c₀ c₁ 4 0, G d := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun d hd ↦ ?_))
      (sum_if_le (D := Win c₀ c₁) (I := Shell c₀ c₁ 4 0) hG0)
    by_cases hdS : d ∈ Shell c₀ c₁ 4 0
    · simp only [hdS, ↓reduceIte]
    · simp only [hdS, ↓reduceIte]
      rw [mem_shell] at hdS
      push Not at hdS
      have h5 := hdS fun μ ↦ by
        have h6 := mem_win.mp hd μ
        omega
      rw [hG]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      rw [slip_inside hR U r V y₀ w (fun i ↦ by
        have h6 := h5 i
        omega) ν, zero_pow two_ne_zero]
  have h5 : ∑ c ∈ Win c₀ (c₁ - 1), (2 * t ^ 2 + 2048 * ∑ d ∈ corners c, G d) =
      2 * t ^ 2 * ((c₁ - c₀ : ℕ) : ℝ) ^ 4 +
        2048 * ∑ c ∈ Win c₀ (c₁ - 1), ∑ d ∈ corners c, G d := by
    have h6 : c₁ - 1 + 1 - c₀ = c₁ - c₀ := by omega
    rw [Finset.sum_add_distrib, Finset.sum_const, card_win, h6, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  have h6 := h1.trans ((Finset.sum_le_sum fun c _ ↦ h2 c).trans (le_of_eq h5))
  simp only [← hG]
  linarith

/-- **(3) `exists_position_le`.** THE ENERGY OF THE WINDOW FOR ONE NEW PAIR IS PAID BY THE WALL.
    There is a constant `C` for all steps, all windows, all fields, all frames and all coarse
    fields: at one position the new pair has in the window at most `C` times the energy of the old
    pair near the wall of the middle and `C t ^ 2` for every coarse place of the middle, where `t`
    bounds the coarse plaquettes. -/
theorem exists_position_le {α₁ α₂ : ℝ} (ha₁ : 0 < α₁) (ha₂ : 0 < α₂) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (J c₀ c₁ : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
      (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (t : ℝ), 0 < J →
      Room (2 ^ J) Nf Nc c₀ c₁ →
      (∀ d ∈ Win c₀ c₁, ∀ κ i, cell quatHom V (pt y₀ d) κ i ≤ t) → 0 ≤ t →
      ∃ w W U' r', NewPair (2 ^ J) c₀ c₁ U r V y₀ w W U' r' ∧
        ∑ c ∈ Win (c₀ - 6) (c₁ + 6), siteEnergy α₁ α₂ (2 ^ J) U' r' V (pt y₀ c) ≤
          C * (∑ c ∈ Shell c₀ c₁ 6 5, siteEnergy α₁ α₂ (2 ^ J) U r V (pt y₀ c) +
            t ^ 2 * ((c₁ - c₀ : ℕ) : ℝ) ^ 4) := by
  classical
  obtain ⟨Cm, hCm, hmesh⟩ := exists_mesh_with_edges
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 9307872 + 2 / α₁ + 1064 / α₂ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    positivity
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : ℝ, Q₁ = 36 ^ 4 * (1 + 640 * Cm ^ 2) := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂ : ℝ, Q₂ = 512 * Cm ^ 2 := ⟨_, rfl⟩
  have hQ₁0 : 0 ≤ Q₁ := by
    rw [hQ₁]
    positivity
  have hQ₂0 : 0 ≤ Q₂ := by
    rw [hQ₂]
    positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 81 + 2916 * α₁ + 236196 * α₂ := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    positivity
  refine ⟨1 + 16 * E * (Q₁ + 165888 * B * Q₂ + 2 * Q₂) + 8 * α₁ * B, ?_, ?_⟩
  · have h1 : 0 ≤ 16 * E * (Q₁ + 165888 * B * Q₂ + 2 * Q₂) := by positivity
    have h2 : 0 ≤ 8 * α₁ * B := by positivity
    linarith
  intro J c₀ c₁ Nf Nc _ _ U r V y₀ t hJ hR ht ht0
  obtain ⟨L, hLJ⟩ : ∃ L, L = 2 ^ J := ⟨_, rfl⟩
  rw [← hLJ] at hR ⊢
  have hL := hR.pos
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h7 := hR.low
  have hlt := hR.lt
  have hMd : 2 ^ J ∣ L * (c₁ - c₀) := hLJ ▸ Dvd.intro _ rfl
  -- the meshes and the new pairs of all positions
  choose W hW using fun w : Fin 4 → ℕ ↦ hmesh (L * (c₁ - c₀)) J
    (fieldAt (blockBase L y₀) (baseAt L c₀ w) U) (products L c₀ r V y₀ w) hJ hMd
    (unit_fieldAt _ _ U) (unit_products L c₀ r V y₀ w)
  have hpair : ∀ w : Fin 4 → ℕ, ∃ p : (Link4D Nf → SU2Group) × (Site4D Nc × Site4D Nf → SU2Group),
      (∀ i, w i < L) → NewPair L c₀ c₁ U r V y₀ w (W w) p.1 p.2 := by
    intro w
    by_cases hw : ∀ i, w i < L
    · obtain ⟨U', r', h1⟩ := exists_newPair hLJ hR U r V y₀ hw (hW w)
      exact ⟨(U', r'), fun _ ↦ h1⟩
    · exact ⟨(U, r), fun h ↦ absurd h hw⟩
  choose p hp using hpair
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ c ∈ Shell c₀ c₁ 6 5, siteEnergy α₁ α₂ L U r V (pt y₀ c) :=
    ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = ∑ c ∈ Shell c₀ c₁ 4 0, ∑ ν, linkCost L U r V y₀ c ν := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = t ^ 2 * ((c₁ - c₀ : ℕ) : ℝ) ^ 4 := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    positivity
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun c _ ↦ siteEnergy_nonneg ha₁.le ha₂.le L U r V _
  -- the costs of the links near the wall
  have hKS : K ≤ B * S := by
    rw [hK, hS, hB]
    refine sum_linkCost_le hL hR.fine y₀ (Z' := Shell c₀ c₁ 5 1) (fun c hc μ ↦ ?_)
      (fun c hc μ ↦ ?_) (fun c hc ↦ ?_) (fun c hc ν ↦ ?_) (fun c hc c' hcc ↦ ?_)
      (fun c hc μ ↦ ?_) ha₁ ha₂ U r V
    · have h1 := (mem_shell.mp hc).1 μ
      omega
    · have h1 := (mem_shell.mp hc).1 μ
      have h2 := hR.high μ
      omega
    · obtain ⟨h1, i, h2⟩ := mem_shell.mp hc
      refine mem_shell.mpr ⟨fun μ ↦ ?_, i, ?_⟩
      · have h3 := h1 μ
        omega
      · omega
    · obtain ⟨h1, i, h2⟩ := mem_shell.mp hc
      have hstep : ∀ μ, c μ ≤ Function.update c ν (c ν + 1) μ ∧
          Function.update c ν (c ν + 1) μ ≤ c μ + 1 := fun μ ↦ by
        by_cases hμ : μ = ν
        · subst hμ
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne hμ]
          omega
      refine mem_shell.mpr ⟨fun μ ↦ ?_, i, ?_⟩
      · have h3 := h1 μ
        have h4 := hstep μ
        omega
      · have h4 := hstep i
        omega
    · obtain ⟨h1, i, h2⟩ := mem_shell.mp hc
      refine mem_shell.mpr ⟨fun μ ↦ ?_, i, ?_⟩
      · have h3 := h1 μ
        have h4 := hcc μ
        omega
      · have h4 := hcc i
        omega
    · have h1 := (mem_shell.mp hc).1 μ
      have h2 := hR.high μ
      omega
  have hlin : ∑ c ∈ Shell c₀ c₁ 4 0, ∑ ν, lineSpread L U r V y₀ c ν ≤ K := by
    rw [hK]
    refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun ν _ ↦ ?_
    unfold linkCost
    exact le_add_of_nonneg_right (div_nonneg (add_nonneg (cornerEnergy_nonneg L U r _)
      (cornerEnergy_nonneg L U r _)) (sq_nonneg _))
  -- the plane sums over the positions
  obtain ⟨U₀, hU₀⟩ : ∃ U₀, U₀ = fieldAt (blockBase L y₀) (baseAt L c₀ fun _ ↦ 0) U := ⟨_, rfl⟩
  have hbase : ∀ v ∈ offsets L, shiftField U₀ v =
      fieldAt (blockBase L y₀) (baseAt L c₀ fun i ↦ (v i).toNat) U := by
    intro v hv
    have h1 : baseAt L c₀ (fun _ ↦ 0) + v = baseAt L c₀ fun i ↦ (v i).toNat := funext fun i ↦ by
      have h2 := mem_offsets.mp hv i
      change ((L * c₀ + 0 : ℕ) : ℤ) + v i = ((L * c₀ + (v i).toNat : ℕ) : ℤ)
      omega
    rw [hU₀, shiftField_fieldAt, h1]
  have hlayer : fieldSum (layer (L * (c₁ - c₀)) L) U₀ ≤ S := by
    rw [hU₀, hS]
    refine (layer_le hR U y₀).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    unfold siteEnergy
    have h1 := mul_nonneg ha₁.le (siteNoise_nonneg L U r V (pt y₀ c))
    have h2 := mul_nonneg ha₂.le (div_nonneg (frameExcess_nonneg L U r (pt y₀ c))
      (sq_nonneg (L : ℝ)))
    linarith
  have hcells : ∑ w ∈ spots L, ∑ z ∈ cells (L * (c₁ - c₀)) L,
      (t + 4 * slipSum L c₀ c₁ U r V y₀ w (placeOf L c₀ z)) ^ 2 ≤
      (L : ℝ) ^ 4 * (2 * Y + 165888 * K) := by
    refine (Finset.sum_le_sum fun w _ ↦ sum_cells_le hR U r V y₀ w t).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, card_spots, nsmul_eq_mul, ← Finset.mul_sum,
      Nat.cast_pow]
    have h1 : ∑ w ∈ spots L, ∑ d ∈ Shell c₀ c₁ 4 0, ∑ ν, slip L c₀ c₁ U r V y₀ w d ν ^ 2 ≤
        (L : ℝ) ^ 4 * K := by
      rw [Finset.sum_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlin (by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_le_sum fun ν _ ↦ sum_slip_le hL U r V y₀ d ν
    rw [hY]
    linarith
  have hplane : ∀ Z : Finset (Fin 4), ∑ w ∈ spots L, planeSum L c₀ c₁ (W w) Z ≤
      (L : ℝ) ^ 4 * (Q₁ * S + Q₂ * (2 * Y + 165888 * K)) := by
    intro Z
    have h1 : ∑ v ∈ offsets (2 ^ J), ((2 ^ J : ℕ) : ℝ) ^ Z.card * fieldSum (onPlanes (2 ^ J) Z
        (region (L * (c₁ - c₀)) (2 ^ J))) (W fun i ↦ (v i).toNat) ≤
        36 ^ 4 * (1 + 640 * Cm ^ 2) * ((2 ^ J : ℕ) : ℝ) ^ 4 *
          fieldSum (layer (L * (c₁ - c₀)) (2 ^ J)) U₀ +
          512 * Cm ^ 2 * ∑ v ∈ offsets (2 ^ J), ∑ z ∈ cells (L * (c₁ - c₀)) (2 ^ J),
            (t + 4 * slipSum L c₀ c₁ U r V y₀ (fun i ↦ (v i).toNat) (placeOf L c₀ z)) ^ 2 := by
      refine sum_planes_mesh_le (C := Cm) hMd U₀
        (h := fun v ↦ products L c₀ r V y₀ fun i ↦ (v i).toNat)
        (W := fun v ↦ W fun i ↦ (v i).toNat)
        (s := fun v z ↦ t + 4 * slipSum L c₀ c₁ U r V y₀ (fun i ↦ (v i).toNat) (placeOf L c₀ z))
        (fun v hv ↦ ?_) (fun v z ↦ ?_) (fun v hv z hz z' i k hik hf ↦ ?_) Z
      · rw [← hLJ] at hv
        rw [hbase v hv]
        exact hW _
      · have h2 := slipSum_nonneg L c₀ c₁ U r V y₀ (fun i ↦ (v i).toNat) (placeOf L c₀ z)
        linarith
      · rw [← hLJ] at hv hz hf ⊢
        rw [hbase v hv]
        obtain ⟨h2, h3⟩ := grid_placeOf hR hz
        rw [← h2] at hf
        exact edgeSquare_le hR U r (fun i ↦ by
          have h4 := mem_offsets.mp hv i
          omega) ht h3 hik hf
    rw [← hLJ, ← hQ₁, ← hQ₂] at h1
    rw [sum_offsets L fun w ↦ ∑ z ∈ cells (L * (c₁ - c₀)) L,
      (t + 4 * slipSum L c₀ c₁ U r V y₀ w (placeOf L c₀ z)) ^ 2] at h1
    have h2 : ∑ w ∈ spots L, planeSum L c₀ c₁ (W w) Z = ∑ v ∈ offsets L, (L : ℝ) ^ Z.card *
        fieldSum (onPlanes L Z (region (L * (c₁ - c₀)) L)) (W fun i ↦ (v i).toNat) :=
      (sum_offsets L fun w ↦ planeSum L c₀ c₁ (W w) Z).symm
    rw [h2]
    refine h1.trans ?_
    have h3 := mul_le_mul_of_nonneg_left hlayer (show 0 ≤ Q₁ * (L : ℝ) ^ 4 by positivity)
    have h4 := mul_le_mul_of_nonneg_left hcells hQ₂0
    linarith
  -- the slips and the spreads near the wall over the positions
  obtain ⟨T, hT⟩ : ∃ T : (Fin 4 → ℕ) → ℝ, ∀ w, T w = ∑ c ∈ Shell c₀ c₁ 4 0, ∑ ν,
      (slip L c₀ c₁ U r V y₀ w c ν ^ 2 + 2 * (lineSpread L U r V y₀ c ν +
        frameSlip L U r y₀ w c + frameSlip L U r y₀ w (Function.update c ν (c ν + 1)))) :=
    ⟨_, fun _ ↦ rfl⟩
  have hrim : ∑ w ∈ spots L, T w ≤ (L : ℝ) ^ 4 * (8 * K) := by
    simp only [hT]
    rw [Finset.sum_comm, hK, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun ν _ ↦ sum_rim_le hR U r V y₀ hc ν
  -- all positions together
  obtain ⟨R, hRdef⟩ : ∃ R, R = (1 + 16 * E * (Q₁ + 165888 * B * Q₂ + 2 * Q₂) + 8 * α₁ * B) *
      (S + Y) := ⟨_, rfl⟩
  have hsum : ∑ w ∈ spots L, ∑ c ∈ Win (c₀ - 6) (c₁ + 6),
      siteEnergy α₁ α₂ L (p w).1 (p w).2 V (pt y₀ c) ≤ ∑ _w ∈ spots L, R := by
    have h1 : ∑ w ∈ spots L, ∑ c ∈ Win (c₀ - 6) (c₁ + 6),
        siteEnergy α₁ α₂ L (p w).1 (p w).2 V (pt y₀ c) ≤
        ∑ w ∈ spots L, (S + E * ∑ Z, planeSum L c₀ c₁ (W w) Z + α₁ * T w) := by
      refine Finset.sum_le_sum fun w hw ↦ ?_
      rw [hS, hE, hT]
      exact pair_energy_le hR (hp w (mem_spots.mp hw)) (mem_spots.mp hw) ha₁.le ha₂.le
    refine h1.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      card_spots, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm,
      Nat.cast_pow]
    have h2 : ∑ Z : Finset (Fin 4), ∑ w ∈ spots L, planeSum L c₀ c₁ (W w) Z ≤
        16 * ((L : ℝ) ^ 4 * (Q₁ * S + Q₂ * (2 * Y + 165888 * K))) := by
      refine (Finset.sum_le_sum fun Z _ ↦ hplane Z).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have h3 := mul_le_mul_of_nonneg_left h2 hE0
    have h4 := mul_le_mul_of_nonneg_left hrim ha₁.le
    have h5 : S + E * (16 * (Q₁ * S + Q₂ * (2 * Y + 165888 * K))) + α₁ * (8 * K) ≤ R := by
      have h6 := mul_le_mul_of_nonneg_left hKS
        (show 0 ≤ E * (16 * (Q₂ * 165888)) + α₁ * 8 by positivity)
      have h8 : 0 ≤ Y + 16 * E * (Q₁ + 165888 * B * Q₂) * Y + 32 * E * Q₂ * S +
          8 * α₁ * B * Y := by positivity
      rw [hRdef]
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (L : ℝ) ^ 4 by positivity)
    linarith
  have hne : (spots L).Nonempty := ⟨fun _ ↦ 0, mem_spots.mpr fun _ ↦ hL⟩
  obtain ⟨w, hw, h1⟩ := Finset.exists_le_of_sum_le hne hsum
  refine ⟨w, W w, (p w).1, (p w).2, hp w (mem_spots.mp hw), ?_⟩
  rw [← hS, ← hY, ← hRdef]
  exact h1

end Choice

/-! ## Section 4. The growth of the energy and the energy inside a window -/

section Growth

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- **(4) `CannotSave`.** No change of the fine field and of the frames inside the window of the
    coarse places from `1` to `m` lowers the energy of the window by more than `δ`. -/
def CannotSave (α₁ α₂ : ℝ) (L : ℕ) (y₀ : Site4D Nc) (m : ℕ) (δ : ℝ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) : Prop :=
  ∀ (U' : Link4D Nf → SU2Group) (r' : Site4D Nc × Site4D Nf → SU2Group),
    (∀ z μ, (∀ c ∈ Win 2 (m - 1), (coarseOf L z : Site4D Nc) ≠ pt y₀ c) →
      U' (z, μ) = U (z, μ)) →
    (∀ y, (∀ c ∈ Win 2 (m - 1), y ≠ pt y₀ c) → ∀ z, r' (y, z) = r (y, z)) →
    ∑ c ∈ Win 1 m, siteEnergy α₁ α₂ L U r V (pt y₀ c) ≤
      ∑ c ∈ Win 1 m, siteEnergy α₁ α₂ L U' r' V (pt y₀ c) + δ

/-- **(4) `growth_step`.** ONE STEP INWARDS. For a pair that saves at most `δ` in the window the
    energy at the depth `p` is at most `δ`, the constant times its part that lies less than twelve
    places further in, and the constant times `t ^ 2 m ^ 4`. -/
theorem growth_step {α₁ α₂ C : ℝ} (hC : ∀ (J c₀ c₁ : ℕ) (Nf Nc : Fin 4 → ℕ)
      [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
      (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (t : ℝ), 0 < J →
      Room (2 ^ J) Nf Nc c₀ c₁ →
      (∀ d ∈ Win c₀ c₁, ∀ κ i, cell quatHom V (pt y₀ d) κ i ≤ t) → 0 ≤ t →
      ∃ w W U' r', NewPair (2 ^ J) c₀ c₁ U r V y₀ w W U' r' ∧
        ∑ c ∈ Win (c₀ - 6) (c₁ + 6), siteEnergy α₁ α₂ (2 ^ J) U' r' V (pt y₀ c) ≤
          C * (∑ c ∈ Shell c₀ c₁ 6 5, siteEnergy α₁ α₂ (2 ^ J) U r V (pt y₀ c) +
            t ^ 2 * ((c₁ - c₀ : ℕ) : ℝ) ^ 4)) (hC0 : 0 ≤ C) {J : ℕ} (hJ : 0 < J)
    (hNf : ∀ μ, Nf μ = 2 ^ J * Nc μ) (y₀ : Site4D Nc) {m p : ℕ} (hm : ∀ μ, m + 4 ≤ Nc μ)
    (hp : 2 * p + 14 ≤ m) {t δ : ℝ} (ht0 : 0 ≤ t) {U : Link4D Nf → SU2Group}
    {r : Site4D Nc × Site4D Nf → SU2Group} {V : Link4D Nc → SU2Group}
    (ht : ∀ c ∈ Win 1 m, ∀ κ i, cell quatHom V (pt y₀ c) κ i ≤ t)
    (hsave : CannotSave α₁ α₂ (2 ^ J) y₀ m δ U r V) :
    ∑ c ∈ Win (1 + p) (m - p), siteEnergy α₁ α₂ (2 ^ J) U r V (pt y₀ c) ≤
      δ + C * (∑ c ∈ Win (1 + p) (m - p), siteEnergy α₁ α₂ (2 ^ J) U r V (pt y₀ c) -
        ∑ c ∈ Win (1 + (p + 12)) (m - (p + 12)), siteEnergy α₁ α₂ (2 ^ J) U r V (pt y₀ c)) +
        C * (t ^ 2 * (m : ℝ) ^ 4) := by
  classical
  obtain ⟨L, hLJ⟩ : ∃ L, L = 2 ^ J := ⟨_, rfl⟩
  have hL : 0 < L := by
    rw [hLJ]
    positivity
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = p + 7 := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = m - p - 6 := ⟨_, rfl⟩
  have hR : Room (2 ^ J) Nf Nc c₀ c₁ := ⟨hLJ ▸ hL, hNf, by omega, by omega, fun μ ↦ by
    have h1 := hm μ
    omega⟩
  obtain ⟨w, W, U', r', hP, h1⟩ := hC J c₀ c₁ Nf Nc U r V y₀ t hJ hR (fun d hd κ i ↦
    ht d (mem_win.mpr fun μ ↦ by
      have h2 := mem_win.mp hd μ
      omega) κ i) ht0
  rw [← hLJ] at hNf hR hP h1 hsave ⊢
  obtain ⟨e, he⟩ : ∃ e : (Fin 4 → ℕ) → ℝ, ∀ c, e c = siteEnergy α₁ α₂ L U r V (pt y₀ c) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨e', he'⟩ : ∃ e' : (Fin 4 → ℕ) → ℝ, ∀ c, e' c =
      siteEnergy α₁ α₂ L U' r' V (pt y₀ c) := ⟨_, fun _ ↦ rfl⟩
  have hD : Win (c₀ - 6) (c₁ + 6) = Win (1 + p) (m - p) := by
    have h2 : c₀ - 6 = 1 + p := by omega
    have h3 : c₁ + 6 = m - p := by omega
    rw [h2, h3]
  -- the new pair is the old one outside the inner part of the window
  have h2 := hsave U' r' (fun z μ hz ↦ by
    obtain ⟨a, ha, rfl⟩ : ∃ a, (∀ μ, a μ < Nf μ) ∧ z = pt (blockBase L y₀) a :=
      ⟨rel (blockBase L y₀) z, rel_lt _ z, (pt_rel _ z).symm⟩
    by_contra hne
    have h3 : ∀ i, c₀ ≤ a i / L + 2 ∧ a i / L ≤ c₁ + 2 := by
      intro i
      by_contra h
      refine hne (hP.same a ha ⟨i, ?_⟩ μ)
      omega
    refine hz (fun i ↦ a i / L) (mem_win.mpr fun i ↦ ?_)
      (funext fun i ↦ coarseOf_pt hL hNf y₀ a i)
    have h4 := h3 i
    change 2 ≤ a i / L ∧ a i / L ≤ m - 1
    omega) (fun y hy z ↦ hP.outer y (fun c hc h ↦ hy c (mem_win.mpr fun i ↦ by
      have h3 := mem_win.mp hc i
      omega) h) z)
  simp only [← he, ← he'] at h1 h2 ⊢
  rw [hD] at h1
  have hsub : Win (1 + p) (m - p) ⊆ Win 1 m := fun c hc ↦ mem_win.mpr fun i ↦ by
    have h3 := mem_win.mp hc i
    omega
  have hin : Win (1 + (p + 12)) (m - (p + 12)) ⊆ Win (1 + p) (m - p) := fun c hc ↦
    mem_win.mpr fun i ↦ by
      have h3 := mem_win.mp hc i
      omega
  -- away from the depth `p` the energies are the old ones
  have h3 : ∑ c ∈ Win 1 m \ Win (1 + p) (m - p), e' c =
      ∑ c ∈ Win 1 m \ Win (1 + p) (m - p), e c := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    obtain ⟨h4, h5⟩ := Finset.mem_sdiff.mp hc
    have h6 := mem_win.mp h4
    have hcN : ∀ μ, c μ < Nc μ := fun μ ↦ by
      have h8 := h6 μ
      have h9 := hm μ
      omega
    have hfar : ∀ d : Fin 4 → ℕ, (∀ i, c i ≤ d i ∧ d i ≤ c i + 1) →
        d ∉ Win (c₀ - 3) (c₁ + 3) := fun d hd h ↦ h5 (mem_win.mpr fun i ↦ by
      have h8 := mem_win.mp h i
      have h9 := hd i
      omega)
    have hstep : ∀ ν i, c i ≤ Function.update c ν (c ν + 1) i ∧
        Function.update c ν (c ν + 1) i ≤ c i + 1 := fun ν i ↦ by
      by_cases hi : i = ν
      · subst hi
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hi]
        omega
    have hcI := hfar c fun i ↦ ⟨le_rfl, Nat.le_succ _⟩
    rw [he, he']
    refine siteEnergy_congr hL hNf α₁ α₂ V (fun z μ hz ↦ same_near hR hP hcN hcI z μ hz)
      (fun z ↦ outer_frame hR hP hcN hcI z) fun ν z ↦ ?_
    rw [shift_pt]
    exact outer_frame hR hP (fun μ ↦ by
      have h8 := hstep ν μ
      have h9 := h6 μ
      have h10 := hm μ
      omega) (hfar _ (hstep ν)) z
  have h4 : ∑ c ∈ Win (1 + p) (m - p), e c ≤ ∑ c ∈ Win (1 + p) (m - p), e' c + δ := by
    rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub (f := e'), h3] at h2
    linarith
  -- the shell is the part of the window between the two depths
  have h5 : ∑ c ∈ Shell c₀ c₁ 6 5, e c = ∑ c ∈ Win (1 + p) (m - p), e c -
      ∑ c ∈ Win (1 + (p + 12)) (m - (p + 12)), e c := by
    rw [← Finset.sum_sdiff hin, add_sub_cancel_right]
    refine Finset.sum_congr (Finset.ext fun c ↦ ?_) fun _ _ ↦ rfl
    rw [mem_shell, Finset.mem_sdiff, mem_win, mem_win]
    constructor
    · rintro ⟨h6, i, h8⟩
      refine ⟨fun μ ↦ ?_, fun h9 ↦ ?_⟩
      · have h10 := h6 μ
        omega
      · have h10 := h9 i
        omega
    · rintro ⟨h6, h8⟩
      push Not at h8
      obtain ⟨i, h9⟩ := h8
      refine ⟨fun μ ↦ ?_, i, ?_⟩
      · have h10 := h6 μ
        omega
      · by_cases h10 : 1 + (p + 12) ≤ c i
        · have h11 := h9 h10
          omega
        · omega
  rw [h5] at h1
  have h6 : t ^ 2 * ((c₁ - c₀ : ℕ) : ℝ) ^ 4 ≤ t ^ 2 * (m : ℝ) ^ 4 := by
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 4) (sq_nonneg t)
    exact_mod_cast (show c₁ - c₀ ≤ m by omega)
  have h8 := mul_le_mul_of_nonneg_left h6 hC0
  linarith

/-- **(4) `window_energy_le`.** THE ENERGY INSIDE A WINDOW OF A PAIR THAT CANNOT SAVE. For all
    positive weights of the noise and of the frames there are a constant `C` and a number `θ < 1`
    with this property, for every side `2 ^ J` of the blocks, every torus, every window of `m`
    coarse places a side with room for four more, and every coarse field with plaquettes of size at
    most `t` in the window: if no change inside the window lowers the energy of the window by more
    than `δ`, then `12 k` places inside its wall the energy of the window is at most
    `C (t ^ 2 m ^ 4 + δ)` and `C θ ^ k m ^ 4` times the fourth power of the side. The constants are
    free of the side, of the window, of the fields and of the coupling. -/
theorem window_energy_le {α₁ α₂ : ℝ} (ha₁ : 0 < α₁) (ha₂ : 0 < α₂) : ∃ C θ : ℝ, 0 < C ∧ 0 ≤ θ ∧
    θ < 1 ∧ ∀ (J : ℕ) (Nf Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
      (y₀ : Site4D Nc) (m k : ℕ) (t δ : ℝ) (U : Link4D Nf → SU2Group)
      (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group), 0 < J →
      (∀ μ, Nf μ = 2 ^ J * Nc μ) → (∀ μ, m + 4 ≤ Nc μ) → 0 ≤ t → 0 ≤ δ →
      (∀ c ∈ Win 1 m, ∀ κ i, cell quatHom V (pt y₀ c) κ i ≤ t) →
      CannotSave α₁ α₂ (2 ^ J) y₀ m δ U r V →
      ∑ c ∈ Win (1 + 12 * k) (m - 12 * k), siteEnergy α₁ α₂ (2 ^ J) U r V (pt y₀ c) ≤
        C * (t ^ 2 * (m : ℝ) ^ 4 + δ) +
          C * θ ^ k * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4) := by
  obtain ⟨C, hC1, hC⟩ := exists_position_le ha₁ ha₂
  have hC0 : 0 < C := one_pos.trans_le hC1
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 - 1 / C := ⟨_, rfl⟩
  have hi0 : 0 < 1 / C := by positivity
  have hi1 : 1 / C ≤ 1 := by
    rw [div_le_one hC0]
    exact hC1
  have hθ0 : 0 ≤ θ := by
    rw [hθ]
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 64 + 8 * α₁ + 1296 * α₂ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    positivity
  refine ⟨C + B, θ, by linarith, hθ0, by rw [hθ]; linarith, ?_⟩
  intro J Nf Nc _ _ y₀ m k t δ U r V hJ hNf hm ht0 hδ ht hsave
  have hL : 0 < 2 ^ J := by positivity
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, ∀ p, A p =
      ∑ c ∈ Win (1 + p) (m - p), siteEnergy α₁ α₂ (2 ^ J) U r V (pt y₀ c) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = δ + C * (t ^ 2 * (m : ℝ) ^ 4) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    positivity
  have hA0 : ∀ p, 0 ≤ A p := fun p ↦ by
    rw [hA]
    exact Finset.sum_nonneg fun c _ ↦ siteEnergy_nonneg ha₁.le ha₂.le _ U r V _
  have hstep : ∀ p, A (p + 12) ≤ θ * A p + D / C := by
    intro p
    by_cases hp : 2 * p + 14 ≤ m
    · have h1 := growth_step hC hC0.le hJ hNf y₀ hm hp ht0 ht hsave
      rw [← hA, ← hA] at h1
      have h2 : C * A (p + 12) ≤ C * (θ * A p + D / C) := by
        have e1 : C * (θ * A p + D / C) = C * A p - A p + D := by
          have h3 : C * (1 / C) = 1 := mul_one_div_cancel hC0.ne'
          have h4 : C * (D / C) = D := mul_div_cancel₀ D hC0.ne'
          rw [hθ]
          linear_combination (-A p) * h3 + h4
        rw [e1, hD]
        linarith
      exact le_of_mul_le_mul_left h2 hC0
    · have h1 : Win (1 + (p + 12)) (m - (p + 12)) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun c hc ↦ ?_
        have h2 := mem_win.mp hc 0
        omega
      have h2 : A (p + 12) = 0 := by rw [hA, h1, Finset.sum_empty]
      rw [h2]
      exact add_nonneg (mul_nonneg hθ0 (hA0 p)) (div_nonneg hD0 hC0.le)
  have hiter : ∀ k, A (12 * k) ≤ θ ^ k * A 0 + D := by
    intro k
    induction k with
    | zero =>
      rw [Nat.mul_zero, pow_zero, one_mul]
      linarith
    | succ k ih =>
      have h1 := hstep (12 * k)
      have h2 := mul_le_mul_of_nonneg_left ih hθ0
      have h3 : θ * D + D / C = D := by
        rw [hθ]
        ring
      have e1 : θ * (θ ^ k * A 0 + D) + D / C = θ ^ (k + 1) * A 0 + D := by
        linear_combination h3
      rw [Nat.mul_succ]
      linarith
  have h0 : A 0 ≤ B * ((m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4) := by
    rw [hA]
    have h1 : ∀ c ∈ Win (1 + 0) (m - 0), siteEnergy α₁ α₂ (2 ^ J) U r V (pt y₀ c) ≤
        B * ((2 ^ J : ℕ) : ℝ) ^ 4 := fun c hc ↦ by
      rw [hB]
      refine siteEnergy_le hL hNf y₀ (fun μ ↦ ?_) (fun μ ↦ ?_) ha₁.le ha₂.le U r V
      · have h2 := mem_win.mp hc μ
        omega
      · have h2 := mem_win.mp hc μ
        have h3 := hm μ
        omega
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    have h2 : m - 0 + 1 - (1 + 0) = m := by omega
    rw [Finset.sum_const, card_win, h2, nsmul_eq_mul, Nat.cast_pow]
    ring
  have h1 := hiter k
  rw [hA] at h1
  refine h1.trans ?_
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (m : ℝ) ^ 4 * ((2 ^ J : ℕ) : ℝ) ^ 4 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = t ^ 2 * (m : ℝ) ^ 4 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    positivity
  have hY0 : 0 ≤ Y := by
    rw [hY]
    positivity
  have hq0 : 0 ≤ θ ^ k := pow_nonneg hθ0 k
  rw [← hX] at h0
  rw [hD, ← hX, ← hY]
  have h2 := mul_le_mul_of_nonneg_left h0 hq0
  have h3 : δ ≤ C * δ := le_mul_of_one_le_left hδ hC1
  have h4 : 0 ≤ B * Y + B * δ + C * θ ^ k * X := by positivity
  linarith

end Growth

end

end Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
