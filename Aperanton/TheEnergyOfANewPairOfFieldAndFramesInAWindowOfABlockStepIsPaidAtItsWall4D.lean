/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D
/-!
# The energy of a new pair of field and frames in a window of a block step is paid at its wall

Namespace
`Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D`.

## What it binds

`siteEnergy`, `linkCost`, `lineSpread` and the reading `Reads`, `fieldAt` of a torus field on `ℤ⁴`
(the module `ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D`); the graded
mesh `MeshWith` with given products on its coarse edges (root 2978); the bounds of the frames by the
comb paths (the module `AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D`) and the
sums `starSum` over the planes through one place (root 2980); `cornerEnergy`, `stepMean`, `noise`
of a block step of SU(2) with frames (roots 2964 and 2966).

## What it proves

1. `Win`, `spot`, `grid`, `Room`: the geometry of a window. The middle runs over the coarse places
   from `c₀` to `c₁` along every axis; the position `w` is a place of a block, and the spots are the
   places `w` of all blocks.
2. `comb_agree`, `axisHol_agree`: comb paths and lines of two fields that agree on a box.
3. `products`, `slip`: the values of the coarse links read in the old frames at the spots, and the
   distance of the old line at a spot from the value of its link.
   `exists_newPair`: THE NEW PAIR. Every graded mesh with these products on its coarse edges gives a
   field on the torus, equal to the old one further than two blocks from the middle, and frames for
   it, the comb paths of the new field from the spots up to three blocks from the middle and the old
   frames elsewhere.
4. `pair_plaq_le`, `pair_frames_le`: the plaquettes and the frames of the new pair near the middle
   are paid by the plaquettes of the mesh on the planes of the grid of the side `L`.
5. `pair_noise_inner`, `pair_noise_rim`: THE NOISE OF THE NEW PAIR, for the links between two places
   near the middle, and for the links with one end away from it.
6. `pair_energy_le`: ALL ENERGIES OF THE WINDOW FOR THE NEW PAIR AT ONE POSITION. They are at most
   the old energies of the sites near the wall of the middle, `81 + 2916 α₁ + 236196 α₂` times the
   squares of the plaquettes of the mesh on the planes of the grid, and `α₁` times the slips and the
   spreads at the links near the wall.

## The proof

In the frames given by the comb paths from the spots the framed line at the spot is the product of
the mesh along the coarse edge, which is the value of the link inside the middle and the old line
elsewhere; any other line of the link is within the plaquettes on the planes through the spot of it.
For a link with one end away from the middle the old frames stand at that end, and the comb paths of
the old field against the old frames cost `frameSlip`. Every plane of the grid is used by the cubes
of at most `81` places.

## The row

Root 2911 refills a box of a field at the cost of the shell round it. Here the box belongs to a
block step: the new field must also keep the values of the coarse links and the frames, and the
statement reads all three energies of the step at once.

## The constants at the values the hypotheses force

`81 + 2916 α₁ + 236196 α₂` with `236196 = 4 · 729 · 81`. AGAINST THE QUANTITY IT STANDS BESIDE: the
sums over the planes already carry the factor `L` for every axis that a plane does not span, so in
the mean over the positions they are the energy of a layer near the wall with a number (root 2979),
and no power of `L` is left.

## The controls

The field one, the frames one, the coarse field one and the mesh one: every term is zero. The forged
claim leaves the slips and the spreads out: over the field one with frames that repeat in every
block the lines are all one and the old noise is zero, the new frames round the middle are constant,
and a link through the wall between the two kinds of frames has noise.

## The field it works towards

The sum over the positions and the law of growth of the energy from the wall inwards; with it the
statement that a pair which no change in a window can improve has the energy of its coarse field,
for the chance of a rough place at every outside and the orders of the annulus means (root 2371) in
the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`Win`; `mem_win`; `spot`; `spot_mem`; `spot_next`; `baseAt`; `grid`; `intAt_spot`; `grid_dvd`;
`grid_next`; `Room`; `lt_mul_of_div_le`; `mul_le_of_le_div`; `room_place_lt`; `seg_self`;
`comb_self`; `seg_agree`; `comb_agree`; `axisHol_agree`; `frameAt`; `placeOf`; `placeOf_grid`;
`products`; `unit_products`; `slip`; `slip_nonneg`; `framedLine_spot`; `newFrames`; `NewPair`;
`spot_div`; `win_lt`; `exists_newPair`; `planeSum`; `planeSum_nonneg`; `box_subset_cube`;
`win_one_le`; `pair_star_le`; `pair_plaq_le`; `pair_frames_le`; `inner_frame`; `sq_add_le`;
`sq_add_add_le`; `lineCost`; `lineCost_nonneg`; `pair_noise_inner`; `shift_injective`; `frameSlip`;
`frameSlip_nonneg`; `outer_frame`; `pair_noise_rim`; `Shell`; `mem_shell`; `same_near`;
`slip_inside`; `sum_ite_le`; `pair_energy_le`.

## The domain of the statements

SU(2) in four dimensions; blocks of the side `L = 2 ^ J` where a mesh enters, every `L ≥ 1`
elsewhere; every torus with the sides `L * Nc μ` and a middle with seven coarse places on one side
and ten on the other; every fine field, all frames, every coarse field, `α₁`, `α₂` nonnegative.
-/

set_option autoImplicit false

namespace Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D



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
  MeshWith edge edgeSquare exists_mesh_with_edges)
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

/-! ## Section 1. Windows, spots and the grid -/

section Windows

variable {L : ℕ}

/-- **(1) `Win`.** The coarse places with all coordinates from `i` to `j`. -/
def Win (i j : ℕ) : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ ↦ Finset.Icc i j

theorem mem_win {i j : ℕ} {c : Fin 4 → ℕ} : c ∈ Win i j ↔ ∀ μ, i ≤ c μ ∧ c μ ≤ j := by
  rw [Win, Fintype.mem_piFinset]
  exact forall_congr' fun μ ↦ Finset.mem_Icc

/-- **(1) `spot`.** The place of the block of `c` that lies `w` from its first corner. -/
def spot (L : ℕ) (c w : Fin 4 → ℕ) : Fin 4 → ℕ := fun μ ↦ L * c μ + w μ

theorem spot_mem {w : Fin 4 → ℕ} (hw : ∀ μ, w μ < L) (c : Fin 4 → ℕ) :
    spot L c w ∈ boxN (blockCorner L c) L :=
  mem_boxN.mpr fun μ ↦ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (hw μ) _⟩

theorem spot_next (L : ℕ) (c w : Fin 4 → ℕ) (ν : Fin 4) :
    Function.update (spot L c w) ν (spot L c w ν + L) =
      spot L (Function.update c ν (c ν + 1)) w := by
  funext μ
  by_cases h : μ = ν
  · subst h
    rw [Function.update_self]
    change L * c μ + w μ + L = L * Function.update c μ (c μ + 1) μ + w μ
    rw [Function.update_self, Nat.mul_succ]
    omega
  · rw [Function.update_of_ne h]
    change L * c μ + w μ = L * Function.update c ν (c ν + 1) μ + w μ
    rw [Function.update_of_ne h]

/-- **(1) `baseAt`.** The place, on the lattice, of the spot `w` of the block of the diagonal
    coarse place `c₀`. -/
def baseAt (L c₀ : ℕ) (w : Fin 4 → ℕ) : Fin 4 → ℤ := fun i ↦ ((L * c₀ + w i : ℕ) : ℤ)

/-- **(1) `grid`.** The corner of the grid of the side `L` that belongs to a coarse place. -/
def grid (L c₀ : ℕ) (c : Fin 4 → ℕ) : Fin 4 → ℤ := fun i ↦ (L : ℤ) * ((c i : ℤ) - c₀)

theorem intAt_spot (L c₀ : ℕ) (c w : Fin 4 → ℕ) :
    intAt (spot L c w) (baseAt L c₀ w) = grid L c₀ c := funext fun i ↦ by
  change ((L * c i + w i : ℕ) : ℤ) - ((L * c₀ + w i : ℕ) : ℤ) = (L : ℤ) * ((c i : ℤ) - c₀)
  push_cast
  ring

theorem grid_dvd (L c₀ : ℕ) (c : Fin 4 → ℕ) (i : Fin 4) : (L : ℤ) ∣ grid L c₀ c i :=
  Dvd.intro _ rfl

theorem grid_next (L c₀ : ℕ) (c : Fin 4 → ℕ) (ν : Fin 4) :
    grid L c₀ (Function.update c ν (c ν + 1)) = up (grid L c₀ c) ν L := by
  funext i
  by_cases h : i = ν
  · subst h
    rw [up_self]
    change (L : ℤ) * (((Function.update c i (c i + 1) i : ℕ) : ℤ) - c₀) =
      (L : ℤ) * ((c i : ℤ) - c₀) + L
    rw [Function.update_self]
    push_cast
    ring
  · rw [up_ne _ _ h]
    change (L : ℤ) * (((Function.update c ν (c ν + 1) i : ℕ) : ℤ) - c₀) =
      (L : ℤ) * ((c i : ℤ) - c₀)
    rw [Function.update_of_ne h]

/-- **(1) `Room`.** The sides of a window: a fine torus with `L` sites for every coarse one, and a
    middle from `c₀` to `c₁` with room on both sides. -/
structure Room (L : ℕ) (Nf Nc : Fin 4 → ℕ) (c₀ c₁ : ℕ) : Prop where
  pos : 0 < L
  fine : ∀ μ, Nf μ = L * Nc μ
  low : 7 ≤ c₀
  lt : c₀ < c₁
  high : ∀ μ, c₁ + 10 ≤ Nc μ

theorem lt_mul_of_div_le (hL : 0 < L) {a k : ℕ} (h : a / L ≤ k) : a < L * k + L := by
  have h1 := Nat.lt_mul_div_succ a hL
  have h2 := Nat.mul_le_mul_left L (Nat.succ_le_succ h)
  rw [Nat.mul_succ] at h2
  exact h1.trans_le h2

theorem mul_le_of_le_div {a k : ℕ} (h : k ≤ a / L) : L * k ≤ a :=
  (Nat.mul_le_mul_left L h).trans (Nat.mul_div_le a L)

variable {Nf Nc : Fin 4 → ℕ} {c₀ c₁ : ℕ}

/-- The places of the cubes of the window lie inside the torus, with their next places. -/
theorem room_place_lt (hR : Room L Nf Nc c₀ c₁) {a : Fin 4 → ℕ} {μ : Fin 4}
    (h : a μ / L ≤ c₁ + 8) : a μ + 1 < Nf μ := by
  have h1 := lt_mul_of_div_le hR.pos h
  have h2 := Nat.mul_le_mul_left L (hR.high μ)
  have h3 := hR.pos
  have h4 : L * (c₁ + 10) = L * (c₁ + 8) + L + L := by ring
  rw [hR.fine μ]
  omega

end Windows

/-! ## Section 2. Two fields that agree in a box have the same paths there -/

section Agree

variable {N : Fin 4 → ℕ} {G : Type*} [Group G]

theorem seg_self (U : Link4D N → G) (x₀ : Site4D N) (a : Fin 4 → ℕ) (κ : Fin 4) (p : ℕ) :
    seg U x₀ a κ p p = 1 := inv_mul_cancel _

theorem comb_self (U : Link4D N → G) (x₀ : Site4D N) (q : Fin 4 → ℕ) (k : ℕ) :
    comb U x₀ q q k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [comb, ih, one_mul]
    split_ifs
    · exact seg_self _ _ _ _ _
    · rfl

theorem seg_agree {U U' : Link4D N → G} {x₀ : Site4D N} {a : Fin 4 → ℕ} {κ : Fin 4} {p q : ℕ}
    (h : ∀ j ∈ Finset.Ico (min p q) (max p q), U' (pt x₀ (Function.update a κ j), κ) =
      U (pt x₀ (Function.update a κ j), κ)) : seg U' x₀ a κ p q = seg U x₀ a κ p q := by
  have key : ∀ p m : ℕ, (∀ j ∈ Finset.Ico p (p + m), U' (pt x₀ (Function.update a κ j), κ) =
      U (pt x₀ (Function.update a κ j), κ)) → seg U' x₀ a κ p (p + m) = seg U x₀ a κ p (p + m) := by
    intro p m
    induction m with
    | zero =>
      intro _
      rw [Nat.add_zero, seg_self, seg_self]
    | succ m ih =>
      intro h
      rw [← Nat.add_assoc, seg_succ, seg_succ, ih fun j hj ↦ h j ?_, h (p + m) ?_]
      · exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩
      · have h1 := Finset.mem_Ico.mp hj
        exact Finset.mem_Ico.mpr ⟨h1.1, by omega⟩
  have inv : ∀ (U : Link4D N → G) (p q : ℕ), seg U x₀ a κ p q = (seg U x₀ a κ q p)⁻¹ :=
    fun U p q ↦ by
      unfold seg
      group
  rcases le_total p q with hpq | hpq
  · rw [min_eq_left hpq, max_eq_right hpq] at h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hpq
    exact key p m h
  · rw [min_eq_right hpq, max_eq_left hpq] at h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hpq
    rw [inv U', inv U, key q m h]

/-- **(2) `comb_agree`.** Two fields with the same links from the places of a box have the same comb
    paths between its places. -/
theorem comb_agree {U U' : Link4D N → G} {x₀ : Site4D N} {l : Fin 4 → ℕ} {n : ℕ}
    (h : ∀ p ∈ boxN l n, ∀ κ, U' (pt x₀ p, κ) = U (pt x₀ p, κ)) {q z : Fin 4 → ℕ}
    (hq : q ∈ boxN l n) (hz : z ∈ boxN l n) (k : ℕ) :
    comb U' x₀ q z k = comb U x₀ q z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [comb, ih]
    split_ifs with hk
    · congr 1
      refine seg_agree fun j hj ↦ h _ (mem_boxN.mpr fun m ↦ ?_) _
      have h1 := Finset.mem_Ico.mp hj
      have h2 := mem_boxN.mp hq ⟨k, hk⟩
      have h3 := mem_boxN.mp hz ⟨k, hk⟩
      by_cases hm : m = ⟨k, hk⟩
      · subst hm
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hm]
        exact mem_boxN.mp (mix_mem hq hz k) m
    · rfl

theorem axisHol_agree {U U' : Link4D N → G} {x : Site4D N} {ν : Fin 4} {n : ℕ}
    (h : ∀ i < n, U' (along x ν i, ν) = U (along x ν i, ν)) :
    axisHol U' x ν n = axisHol U x ν n := by
  induction n with
  | zero => rw [axisHol_zero, axisHol_zero]
  | succ n ih =>
    rw [axisHol_succ, axisHol_succ, ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi),
      h n (Nat.lt_add_one n)]

end Agree

/-! ## Section 3. The new field and the new frames at one position of the grid -/

section Pair

variable {Nf Nc : Fin 4 → ℕ} {L c₀ c₁ : ℕ}

/-- **(3) `frameAt`.** The frame of the coarse place `c` at the spot `w` of its block. -/
def frameAt (L : ℕ) (r : Site4D Nc × Site4D Nf → SU2Group) (y₀ : Site4D Nc) (w c : Fin 4 → ℕ) :
    SU2Group := r (pt y₀ c, pt (blockBase L y₀) (spot L c w))

/-- **(3) `placeOf`.** The coarse place of a corner of the grid. -/
def placeOf (L c₀ : ℕ) (z : Fin 4 → ℤ) : Fin 4 → ℕ := fun i ↦ (z i / (L : ℤ) + c₀).toNat

theorem placeOf_grid (hL : 0 < L) (c : Fin 4 → ℕ) : placeOf L c₀ (grid L c₀ c) = c :=
  funext fun i ↦ by
    have h1 : (L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
    change ((L : ℤ) * ((c i : ℤ) - c₀) / (L : ℤ) + c₀).toNat = c i
    rw [Int.mul_ediv_cancel_left _ h1, sub_add_cancel, Int.toNat_natCast]

/-- **(3) `products`.** The values of the coarse links read in the frames at the spots `w`: the
    products that the mesh is given on its coarse edges. -/
def products (L c₀ : ℕ) (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group)
    (y₀ : Site4D Nc) (w : Fin 4 → ℕ) : Field4 := fun z ν ↦
  quat (frameAt L r y₀ w (placeOf L c₀ z) * V (pt y₀ (placeOf L c₀ z), ν) *
    (frameAt L r y₀ w (Function.update (placeOf L c₀ z) ν (placeOf L c₀ z ν + 1)))⁻¹)

theorem unit_products (L c₀ : ℕ) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (w : Fin 4 → ℕ) :
    UnitField (products L c₀ r V y₀ w) := fun _ _ ↦ norm_quat _

open scoped Classical in
/-- **(3) `slip`.** The distance of the old framed line at the spot `w` from the value of its coarse
    link, for the links that are not inside the middle, and zero inside. -/
def slip (L c₀ c₁ : ℕ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (w c : Fin 4 → ℕ) (ν : Fin 4) : ℝ :=
  if Active (0 : Fin 4 → ℤ) (L * (c₁ - c₀)) L (grid L c₀ c) {ν} then 0 else
    ‖quat (framedLine L U r (pt y₀ c, ν) (pt (blockBase L y₀) (spot L c w))) -
      quat (V (pt y₀ c, ν))‖

theorem slip_nonneg (L c₀ c₁ : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc)
    (w c : Fin 4 → ℕ) (ν : Fin 4) : 0 ≤ slip L c₀ c₁ U r V y₀ w c ν := by
  classical
  unfold slip
  split_ifs
  · exact le_rfl
  · exact norm_nonneg _

/-- The framed line at a spot, with the frames of the two ends. -/
theorem framedLine_spot (L : ℕ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (y₀ : Site4D Nc) (w c : Fin 4 → ℕ) (ν : Fin 4) :
    framedLine L U r (pt y₀ c, ν) (pt (blockBase L y₀) (spot L c w)) =
      (frameAt L r y₀ w c)⁻¹ * axisHol U (pt (blockBase L y₀) (spot L c w)) ν L *
        frameAt L r y₀ w (Function.update c ν (c ν + 1)) := by
  change (r (pt y₀ c, pt (blockBase L y₀) (spot L c w)))⁻¹ *
    axisHol U (pt (blockBase L y₀) (spot L c w)) ν L *
      r (shiftSite4D (pt y₀ c) ν, along (pt (blockBase L y₀) (spot L c w)) ν L) = _
  rw [shift_pt, along_pt, spot_next]
  rfl

/-- **(3) `newFrames`.** The new frames: on the coarse places three steps round the middle the comb
    paths of the new field from the spots, elsewhere the old ones. -/
def newFrames (L c₀ c₁ : ℕ) (U' : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (y₀ : Site4D Nc) (w : Fin 4 → ℕ) :
    Site4D Nc × Site4D Nf → SU2Group := fun p ↦
  if rel y₀ p.1 ∈ Win (c₀ - 3) (c₁ + 3) then
    combFrame U' (blockBase L y₀) (spot L (rel y₀ p.1) w) (frameAt L r y₀ w (rel y₀ p.1)) p.2
  else r p

/-- **(3) `NewPair`.** THE NEW PAIR AT THE POSITION `w`. The new field reads `W` from the spot `w`
    and is the old one further than two blocks from the middle; the new frames are the comb paths
    from the spots up to three blocks from the middle and the old ones elsewhere; the new framed
    line at the spot of a link between such places is within the slip of the value of the link. -/
structure NewPair (L c₀ c₁ : ℕ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc) (w : Fin 4 → ℕ) (W : Field4)
    (U' : Link4D Nf → SU2Group) (r' : Site4D Nc × Site4D Nf → SU2Group) : Prop where
  reads : Reads (blockBase L y₀) (baseAt L c₀ w) U' W
  same : ∀ a : Fin 4 → ℕ, (∀ μ, a μ < Nf μ) → (∃ i, a i / L + 2 < c₀ ∨ c₁ + 2 < a i / L) →
    ∀ μ, U' (pt (blockBase L y₀) a, μ) = U (pt (blockBase L y₀) a, μ)
  inner : ∀ c ∈ Win (c₀ - 3) (c₁ + 3), ∀ z, r' (pt y₀ c, z) =
    combFrame U' (blockBase L y₀) (spot L c w) (frameAt L r y₀ w c) z
  outer : ∀ y, (∀ c ∈ Win (c₀ - 3) (c₁ + 3), y ≠ pt y₀ c) → ∀ z, r' (y, z) = r (y, z)
  edge : ∀ c ∈ Win (c₀ - 3) (c₁ + 3), ∀ ν, Function.update c ν (c ν + 1) ∈ Win (c₀ - 3) (c₁ + 3) →
    ‖quat (framedLine L U' r' (pt y₀ c, ν) (pt (blockBase L y₀) (spot L c w))) -
      quat (V (pt y₀ c, ν))‖ ≤ slip L c₀ c₁ U r V y₀ w c ν

theorem spot_div (hL : 0 < L) {w : Fin 4 → ℕ} (hw : ∀ μ, w μ < L) (c : Fin 4 → ℕ) (μ : Fin 4) :
    spot L c w μ / L = c μ := (mem_block hL).mp (spot_mem hw c) μ

theorem win_lt (hR : Room L Nf Nc c₀ c₁) {c : Fin 4 → ℕ} {j : ℕ} (hj : j ≤ 9) {i : ℕ}
    (hc : c ∈ Win i (c₁ + j)) (μ : Fin 4) : c μ < Nc μ := by
  have h1 := (mem_win.mp hc μ).2
  have h2 := hR.high μ
  omega

/-- **(3) `exists_newPair`.** Every mesh with the products of the coarse links on its edges gives a
    new pair of a field and its frames. -/
theorem exists_newPair [∀ μ, NeZero (Nc μ)] {C : ℝ} {J : ℕ}
    (hJ : L = 2 ^ J) (hR : Room L Nf Nc c₀ c₁) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc)
    {w : Fin 4 → ℕ} (hw : ∀ i, w i < L) {W : Field4}
    (hW : MeshWith C (L * (c₁ - c₀)) J (fieldAt (blockBase L y₀) (baseAt L c₀ w) U)
      (products L c₀ r V y₀ w) W) :
    ∃ U' r', NewPair L c₀ c₁ U r V y₀ w W U' r' := by
  classical
  have hL := hR.pos
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Site4D Nf, x₀ = blockBase L y₀ := ⟨_, rfl⟩
  rw [← hx₀] at hW
  obtain ⟨U', hU'⟩ := exists_reads x₀ (baseAt L c₀ w) hW.unit
  have hold := reads_fieldAt x₀ (baseAt L c₀ w) U
  have hM : L * c₁ = L * c₀ + L * (c₁ - c₀) := by
    rw [← Nat.mul_add]
    congr 1
    have h1 := hR.lt
    omega
  have hspot : ∀ c ∈ Win (c₀ - 3) (c₁ + 3), ∀ μ, spot L c w μ + 1 < Nf μ := fun c hc μ ↦
    room_place_lt hR (by
      rw [spot_div hL hw]
      have h1 := (mem_win.mp hc μ).2
      omega)
  refine ⟨U', newFrames L c₀ c₁ U' r y₀ w, by rwa [← hx₀], fun a ha hi μ ↦ ?_, fun c hc z ↦ ?_,
    fun y hy z ↦ ?_, fun c hc ν hc' ↦ ?_⟩
  · rw [← hx₀]
    refine reads_link_eq hold hU' ha (hW.out _ _ fun hact ↦ ?_)
    obtain ⟨h1, h2⟩ := active_link hact
    obtain ⟨i, hi⟩ := hi
    have h3 : lo J 0 ≤ (a i : ℤ) - ((L * c₀ + w i : ℕ) : ℤ) ∧
        (a i : ℤ) - ((L * c₀ + w i : ℕ) : ℤ) ≤ lo J 0 + side (L * (c₁ - c₀)) J 0 := by
      by_cases h : i = μ
      · subst h
        exact ⟨h1.1, (Int.le_add_one le_rfl).trans h1.2⟩
      · exact ⟨(h2 i h).1.le, (h2 i h).2.le⟩
    have h4 := lo_add_side (M := L * (c₁ - c₀)) (Nat.zero_le J)
    have h5 : lo J 0 = 2 * ((2 ^ 0 : ℕ) : ℤ) - 2 * ((2 ^ J : ℕ) : ℤ) := rfl
    rw [← hJ, pow_zero, Nat.cast_one] at h4 h5
    have h6 := hw i
    have h7 := hR.low
    rcases hi with hi | hi
    · have h8 : a i < L * (c₀ - 3) + L := lt_mul_of_div_le hL (by omega)
      have h9 : L * c₀ = L * (c₀ - 3) + L * 3 := by
        rw [← Nat.mul_add]
        congr 1
        omega
      push_cast at h3 h4
      omega
    · have h8 : L * (c₁ + 3) ≤ a i := mul_le_of_le_div hi
      rw [Nat.mul_add] at h8
      push_cast at h3 h4
      omega
  · unfold newFrames
    simp only [rel_pt y₀ (win_lt hR (by norm_num) hc), hc, ↓reduceIte]
  · unfold newFrames
    have h1 : rel y₀ y ∉ Win (c₀ - 3) (c₁ + 3) := fun h ↦ hy _ h (pt_rel y₀ y).symm
    simp only [h1, ↓reduceIte]
  · have hf : ∀ c ∈ Win (c₀ - 3) (c₁ + 3),
        frameAt L (newFrames L c₀ c₁ U' r y₀ w) y₀ w c = frameAt L r y₀ w c := fun c hc ↦ by
      have h1 : newFrames L c₀ c₁ U' r y₀ w (pt y₀ c, pt (blockBase L y₀) (spot L c w)) =
          combFrame U' (blockBase L y₀) (spot L c w) (frameAt L r y₀ w c)
            (pt (blockBase L y₀) (spot L c w)) := by
        unfold newFrames
        simp only [rel_pt y₀ (win_lt hR (by norm_num) hc), hc, ↓reduceIte]
      change newFrames L c₀ c₁ U' r y₀ w (pt y₀ c, pt (blockBase L y₀) (spot L c w)) = _
      rw [h1, combFrame_pt _ _ _ _ fun μ ↦ (Nat.lt_succ_self _).trans (hspot c hc μ), comb_self,
        inv_one, one_mul]
    have hN : ∀ μ, spot L c w μ < Nf μ := fun μ ↦ (Nat.lt_succ_self _).trans (hspot c hc μ)
    have hN' : spot L c w ν + L ≤ Nf ν := by
      have h1 := hspot _ hc' ν
      rw [← spot_next, Function.update_self] at h1
      omega
    have hrun : quat (axisHol U' (pt x₀ (spot L c w)) ν L) =
        edge (fieldAt x₀ (baseAt L c₀ w) U) (products L c₀ r V y₀ w) (L * (c₁ - c₀)) L
          (grid L c₀ c) ν := by
      rw [reads_run hU' hN ν L hN', intAt_spot]
      have h1 := hW.run_edge (grid L c₀ c) ν fun i ↦ by
        rw [← hJ]
        exact grid_dvd L c₀ c i
      rwa [← hJ] at h1
    rw [framedLine_spot, hf c hc, hf _ hc', ← hx₀]
    unfold slip
    unfold edge at hrun
    by_cases hact : Active (0 : Fin 4 → ℤ) (L * (c₁ - c₀)) L (grid L c₀ c) {ν}
    · simp only [hact, ↓reduceIte] at hrun ⊢
      unfold products at hrun
      rw [placeOf_grid hL] at hrun
      have h1 : axisHol U' (pt x₀ (spot L c w)) ν L = frameAt L r y₀ w c * V (pt y₀ c, ν) *
          (frameAt L r y₀ w (Function.update c ν (c ν + 1)))⁻¹ := quat_injective hrun
      rw [h1]
      have h2 : (frameAt L r y₀ w c)⁻¹ * (frameAt L r y₀ w c * V (pt y₀ c, ν) *
          (frameAt L r y₀ w (Function.update c ν (c ν + 1)))⁻¹) *
            frameAt L r y₀ w (Function.update c ν (c ν + 1)) = V (pt y₀ c, ν) := by group
      rw [h2, sub_self, norm_zero]
    · simp only [hact, ↓reduceIte] at hrun ⊢
      have h1 : axisHol U' (pt x₀ (spot L c w)) ν L = axisHol U (pt x₀ (spot L c w)) ν L :=
        quat_injective (hrun.trans (by rw [reads_run hold hN ν L hN', intAt_spot]))
      rw [h1, hx₀, ← framedLine_spot]

end Pair

/-! ## Section 4. The plaquettes and the frames of the new pair -/

section Planes

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L c₀ c₁ : ℕ}
  {U U' : Link4D Nf → SU2Group} {r r' : Site4D Nc × Site4D Nf → SU2Group}
  {V : Link4D Nc → SU2Group} {y₀ : Site4D Nc} {w : Fin 4 → ℕ} {W : Field4}

/-- **(4) `planeSum`.** The squares of the plaquettes of a field on the planes of the grid along the
    axes of `K`, in the region round the middle, times `L` for every axis of `K`. -/
def planeSum (L c₀ c₁ : ℕ) (W : Field4) (K : Finset (Fin 4)) : ℝ :=
  (L : ℝ) ^ K.card * fieldSum (onPlanes L K (region (L * (c₁ - c₀)) L)) W

theorem planeSum_nonneg (L c₀ c₁ : ℕ) (W : Field4) (K : Finset (Fin 4)) :
    0 ≤ planeSum L c₀ c₁ W K :=
  mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (fieldSum_nonneg _ _)

theorem box_subset_cube {c : Fin 4 → ℕ} (hc : ∀ μ, 1 ≤ c μ) {n : ℕ} (hn : n ≤ 2 * L) :
    boxN (blockCorner L c) n ⊆ boxN (cubeCorner L c) (3 * L) := by
  intro a ha
  refine mem_boxN.mpr fun μ ↦ ?_
  have h1 : L * c μ ≤ a μ ∧ a μ < L * c μ + n := mem_boxN.mp ha μ
  have h2 := mul_eq_pred_add L (hc μ)
  change L * (c μ - 1) ≤ a μ ∧ a μ < L * (c μ - 1) + 3 * L
  omega

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem win_one_le (hR : Room L Nf Nc c₀ c₁) {c : Fin 4 → ℕ} {i j : ℕ} (hi : i ≤ 6)
    (hc : c ∈ Win (c₀ - i) j) (μ : Fin 4) : 1 ≤ c μ := by
  have h1 := (mem_win.mp hc μ).1
  have h2 := hR.low
  omega

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- **(4) `pair_star_le`.** The plaquettes of the new field on the planes through the spots, in
    parts of the cubes round the middle, are plaquettes of the mesh on the planes of the grid, each
    used at most `81` times. -/
theorem pair_star_le (hR : Room L Nf Nc c₀ c₁) (hP : NewPair L c₀ c₁ U r V y₀ w W U' r')
    (hw : ∀ i, w i < L) {Z : Finset (Fin 4 → ℕ)} (hZ : Z ⊆ Win (c₀ - 3) (c₁ + 3))
    (K : Finset (Fin 4)) {l : (Fin 4 → ℕ) → Fin 4 → ℕ} {n : ℕ}
    (hl : ∀ c ∈ Z, boxN (l c) n ⊆ boxN (cubeCorner L c) (3 * L)) :
    (L : ℝ) ^ K.card * ∑ c ∈ Z, starSum quatHom U' (blockBase L y₀) (l c) n (spot L c w) K ≤
      81 * planeSum L c₀ c₁ W K := by
  have hL := hR.pos
  have h7 := hR.low
  have hlt := hR.lt
  have hone : ∀ c ∈ Z, ∀ μ, 1 ≤ c μ := fun c hc ↦ win_one_le hR (by norm_num) (hZ hc)
  obtain ⟨g, hg⟩ : ∃ g : (Fin 4 → ℤ) → ℝ, ∀ x, g x = ∑ α, ∑ β, defect W x α β ^ 2 :=
    ⟨_, fun _ ↦ rfl⟩
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ by
    rw [hg]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : ∀ c ∈ Z, starSum quatHom U' (blockBase L y₀) (l c) n (spot L c w) K =
      ∑ p ∈ (boxN (l c) n).filter (fun p ↦ ∀ m ∈ K, p m = spot L c w m),
        g (intAt p (baseAt L c₀ w)) := by
    intro c hc
    unfold starSum
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have h2 := near_of_mem_cube hL (hone c hc) (hl c hc (Finset.mem_filter.mp hp).1)
    have h3 : ∀ μ, p μ + 1 < Nf μ := fun μ ↦ room_place_lt hR (by
      have h4 := h2 μ
      have h5 := (mem_win.mp (hZ hc) μ).2
      omega)
    rw [hg]
    exact Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [reads_cell hP.reads (fun μ ↦ (Nat.lt_succ_self _).trans (h3 μ)) (h3 κ) (h3 i)]
  have h2 : ∑ c ∈ Z, starSum quatHom U' (blockBase L y₀) (l c) n (spot L c w) K ≤
      81 * ∑ x ∈ onPlanes L K (region (L * (c₁ - c₀)) L), g x := by
    rw [Finset.sum_congr rfl h1]
    refine sum_near_le hL hone (intAt_injective (baseAt L c₀ w))
      (S := fun c ↦ (boxN (l c) n).filter fun p ↦ ∀ m ∈ K, p m = spot L c w m)
      (fun c hc ↦ (Finset.filter_subset _ _).trans (hl c hc)) (fun c hc p hp ↦ ?_)
      fun x _ ↦ hg0 x
    obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hp
    refine mem_onPlanes.mpr ⟨mem_region.mpr fun i ↦ ?_, fun m hm ↦ ?_⟩
    · have h5 : L * (c i - 1) ≤ p i ∧ p i < L * (c i - 1) + 3 * L :=
        mem_boxN.mp (hl c hc h3) i
      have h6 := mem_win.mp (hZ hc) i
      have h8 := Nat.mul_le_mul_left L (show c₀ - 4 ≤ c i - 1 by omega)
      have h9 := Nat.mul_le_mul_left L (show c i - 1 ≤ c₁ + 2 by omega)
      have h10 : L * c₀ = L * (c₀ - 4) + L * 4 := by
        rw [← Nat.mul_add]
        congr 1
        omega
      have h11 : L * c₁ = L * c₀ + L * (c₁ - c₀) := by
        rw [← Nat.mul_add]
        congr 1
        omega
      rw [Nat.mul_add] at h9
      have h12 := hw i
      change -(5 * (L : ℤ)) ≤ (p i : ℤ) - ((L * c₀ + w i : ℕ) : ℤ) ∧
        (p i : ℤ) - ((L * c₀ + w i : ℕ) : ℤ) ≤ ((L * (c₁ - c₀) : ℕ) : ℤ) + 5 * (L : ℤ)
      omega
    · have h5 : intAt p (baseAt L c₀ w) m = grid L c₀ c m := by
        rw [← intAt_spot L c₀ c w]
        change (p m : ℤ) - baseAt L c₀ w m = (spot L c w m : ℤ) - baseAt L c₀ w m
        rw [h4 m hm]
      rw [h5]
      exact grid_dvd L c₀ c m
  unfold planeSum fieldSum
  simp only [← hg]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by ring))

/-- **(4) `pair_plaq_le`.** The plaquettes of the new field in the blocks round the middle. -/
theorem pair_plaq_le (hR : Room L Nf Nc c₀ c₁) (hP : NewPair L c₀ c₁ U r V y₀ w W U' r')
    (hw : ∀ i, w i < L) :
    ∑ c ∈ Win (c₀ - 3) (c₁ + 3), blockPlaq L U' (pt y₀ c) ≤ 81 * planeSum L c₀ c₁ W ∅ := by
  have h1 := pair_star_le hR hP hw (subset_refl (Win (c₀ - 3) (c₁ + 3))) ∅
    (l := blockCorner L) (n := L) fun c hc ↦ box_subset_cube (win_one_le hR (by norm_num) hc)
      (by omega)
  rw [Finset.card_empty, pow_zero, one_mul] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun c hc ↦ ?_)) h1
  rw [blockPlaq_pt hR.pos hR.fine y₀ (win_lt hR (by norm_num) hc) U']
  unfold starSum
  rw [Finset.filter_true_of_mem fun p _ m hm ↦ absurd hm (Finset.notMem_empty m)]

/-- **(4) `pair_frames_le`.** The energies of the new frames round the middle, over `L ^ 2`. -/
theorem pair_frames_le (hR : Room L Nf Nc c₀ c₁) (hP : NewPair L c₀ c₁ U r V y₀ w W U' r')
    (hw : ∀ i, w i < L) :
    ∑ c ∈ Win (c₀ - 3) (c₁ + 3), frameExcess L U' r' (pt y₀ c) / (L : ℝ) ^ 2 ≤
      59049 * ∑ κ, planeSum L c₀ c₁ W (above κ) := by
  have hL := hR.pos
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨S, hS⟩ : ∃ S : (Fin 4 → ℕ) → Fin 4 → ℝ, ∀ c κ, S c κ =
      starSum quatHom U' (blockBase L y₀) (cubeCorner L c) (3 * L) (spot L c w) (above κ) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hS0 : ∀ c κ, 0 ≤ S c κ := fun c κ ↦ by
    rw [hS]
    exact starSum_nonneg _ _ _ _ _ _ _
  have h1 : ∀ c ∈ Win (c₀ - 3) (c₁ + 3), frameExcess L U' r' (pt y₀ c) / (L : ℝ) ^ 2 ≤
      729 * ∑ κ, (L : ℝ) ^ (above κ).card * S c κ := by
    intro c hc
    have h2 := (frameExcess_le L U' r' (pt y₀ c)).trans (su2_comb_corner_le hL hR.fine y₀
      (win_one_le hR (by norm_num) hc) (fun μ ↦ by
        have h3 := (mem_win.mp hc μ).2
        have h4 := hR.high μ
        omega) U' (box_subset_cube (win_one_le hR (by norm_num) hc) (by omega) (spot_mem hw c))
      (frameAt L r y₀ w c) (hP.inner c hc))
    simp only [← hS] at h2
    have h3 : ∑ κ, ((3 * L : ℕ) : ℝ) ^ (above κ).card * S c κ ≤
        27 * ∑ κ, (L : ℝ) ^ (above κ).card * S c κ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun κ _ ↦ ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hS0 c κ)
      have h4 : (3 : ℝ) ^ (above κ).card ≤ 3 ^ 3 :=
        pow_le_pow_right₀ (by norm_num) (card_above_le κ)
      push_cast
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (h4.trans (by norm_num)) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 27 * (L : ℝ) ^ 2 by positivity)
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ κ ∈ (Finset.univ : Finset (Fin 4)), ∑ c ∈ Win (c₀ - 3) (c₁ + 3),
      (L : ℝ) ^ (above κ).card * S c κ ≤ 81 * planeSum L c₀ c₁ W (above κ) := fun κ _ ↦ by
    rw [← Finset.mul_sum]
    simp only [hS]
    exact pair_star_le hR hP hw (subset_refl _) (above κ) (l := cubeCorner L) fun _ _ ↦ subset_rfl
  have h3 := Finset.sum_le_sum h2
  rw [← Finset.mul_sum] at h3
  linarith

end Planes

/-! ## Section 5. The noise of the links of the new pair -/

section Links

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L c₀ c₁ : ℕ}
  {U U' : Link4D Nf → SU2Group} {r r' : Site4D Nc × Site4D Nf → SU2Group}
  {V : Link4D Nc → SU2Group} {y₀ : Site4D Nc} {w : Fin 4 → ℕ} {W : Field4}

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- The frame of a new pair at a place of the block of a coarse place near the middle. -/
theorem inner_frame (hP : NewPair L c₀ c₁ U r V y₀ w W U' r') {c : Fin 4 → ℕ}
    (hc : c ∈ Win (c₀ - 3) (c₁ + 3)) {a : Fin 4 → ℕ} (ha : ∀ μ, a μ < Nf μ) :
    r' (pt y₀ c, pt (blockBase L y₀) a) =
      (comb U' (blockBase L y₀) (spot L c w) a 4)⁻¹ * frameAt L r y₀ w c := by
  rw [hP.inner c hc, combFrame_pt _ _ _ _ ha]

theorem sq_add_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem sq_add_add_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

/-- **(5) `lineCost`.** The plaquettes on the planes through a spot that the lines of a coarse link
    against the line at the spot are paid with. -/
def lineCost (L : ℕ) (U' : Link4D Nf → SU2Group) (y₀ : Site4D Nc) (w c : Fin 4 → ℕ)
    (ν : Fin 4) : ℝ :=
  ∑ κ ∈ Finset.univ.filter (fun κ ↦ κ ≠ ν), (L : ℝ) ^ (aboveOff κ ν).card *
    starSum quatHom U' (blockBase L y₀) (blockCorner L c) (2 * L) (spot L c w) (aboveOff κ ν)

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem lineCost_nonneg (L : ℕ) (U' : Link4D Nf → SU2Group) (y₀ : Site4D Nc)
    (w c : Fin 4 → ℕ) (ν : Fin 4) : 0 ≤ lineCost L U' y₀ w c ν :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (starSum_nonneg _ _ _ _ _ _ _)

/-- **(5) `pair_noise_inner`.** THE NOISE OF A LINK BETWEEN TWO PLACES NEAR THE MIDDLE: the
    plaquettes on the planes through the spot and the square of the slip. -/
theorem pair_noise_inner (hR : Room L Nf Nc c₀ c₁) (hP : NewPair L c₀ c₁ U r V y₀ w W U' r')
    (hw : ∀ i, w i < L) {c : Fin 4 → ℕ} (hc : c ∈ Win (c₀ - 3) (c₁ + 3)) {ν : Fin 4}
    (hc' : Function.update c ν (c ν + 1) ∈ Win (c₀ - 3) (c₁ + 3)) :
    noise (stepMean L (blockWeight L) U' r' (pt y₀ c, ν)) (quat (V (pt y₀ c, ν))) ≤
      3 * lineCost L U' y₀ w c ν + slip L c₀ c₁ U r V y₀ w c ν ^ 2 := by
  have hL := hR.pos
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Site4D Nf, x₀ = blockBase L y₀ := ⟨_, rfl⟩
  obtain ⟨c', hcc⟩ : ∃ c', c' = Function.update c ν (c ν + 1) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = spot L c w := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : (Fin 4 → ℕ) → ℍ, ∀ a, m a =
      quat (framedLine L U' r' (pt y₀ c, ν) (pt x₀ a)) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : (Fin 4 → ℕ) → SU2Group, ∀ a, X a = comb U' x₀ q a 4 *
      axisHol U' (pt x₀ a) ν L * (comb U' x₀ (Function.update q ν (q ν + L))
        (Function.update a ν (a ν + L)) 4)⁻¹ := ⟨_, fun _ ↦ rfl⟩
  have hqS : q ∈ boxN (blockCorner L c) L := hq ▸ spot_mem hw c
  have hq' : Function.update q ν (q ν + L) = spot L c' w := by rw [hq, hcc, spot_next]
  have hbig : ∀ μ, c μ ≤ c₁ + 3 := fun μ ↦ (mem_win.mp hc μ).2
  have hin : ∀ a ∈ boxN (blockCorner L c) L, ∀ μ, a μ < Nf μ := fun a ha μ ↦
    (Nat.lt_succ_self _).trans (room_place_lt hR (by
      rw [(mem_block hL).mp ha μ]
      have h1 := hbig μ
      omega))
  have hin' : ∀ a ∈ boxN (blockCorner L c) L, ∀ μ, Function.update a ν (a ν + L) μ < Nf μ :=
    fun a ha μ ↦ by
      by_cases hμ : μ = ν
      · subst hμ
        rw [Function.update_self]
        refine (Nat.lt_succ_self _).trans (room_place_lt (a := fun _ ↦ a μ + L) hR ?_)
        rw [Nat.add_div_right _ hL, (mem_block hL).mp ha μ]
        have h1 := hbig μ
        omega
      · rw [Function.update_of_ne hμ]
        exact hin a ha μ
  -- the framed line at a place by the line through the comb paths
  have hline : ∀ a ∈ boxN (blockCorner L c) L, framedLine L U' r' (pt y₀ c, ν) (pt x₀ a) =
      (frameAt L r y₀ w c)⁻¹ * X a * frameAt L r y₀ w c' := by
    intro a ha
    have h1 : framedLine L U' r' (pt y₀ c, ν) (pt x₀ a) = (r' (pt y₀ c, pt x₀ a))⁻¹ *
        axisHol U' (pt x₀ a) ν L * r' (pt y₀ c', pt x₀ (Function.update a ν (a ν + L))) := by
      change (r' (pt y₀ c, pt x₀ a))⁻¹ * axisHol U' (pt x₀ a) ν L *
        r' (shiftSite4D (pt y₀ c) ν, along (pt x₀ a) ν L) = _
      rw [shift_pt, along_pt, hcc]
    rw [h1, hx₀, inner_frame hP hc (hin a ha), inner_frame hP (hcc ▸ hc') (hin' a ha), hX, hq',
      hq, hx₀]
    group
  have hsub : ∀ a ∈ boxN (blockCorner L c) L, ‖m a - m q‖ ≤
      ‖quatHom (X a) - quatHom (axisHol U' (pt x₀ q) ν L)‖ := by
    intro a ha
    have h1 : X q = axisHol U' (pt x₀ q) ν L := by
      rw [hX, comb_self, comb_self, one_mul, inv_one, mul_one]
    rw [hm, hm, hline a ha, hline q hqS, ← h1]
    exact norm_sub_mul_mul_le twoSided_quatHom _ _ _ _
  have hslip : ‖m q - quat (V (pt y₀ c, ν))‖ ≤ slip L c₀ c₁ U r V y₀ w c ν := by
    rw [hm, hq, hx₀]
    exact hP.edge c hc ν hc'
  have h1 := two_noise_le_mean_sq (S := boxN (blockCorner L c) L) ⟨q, hqS⟩
    (m := m) (fun a _ ↦ by rw [hm]; exact norm_quat _) (norm_quat (V (pt y₀ c, ν)))
  have h2 : stepMean L (blockWeight L) U' r' (pt y₀ c, ν) =
      ((boxN (blockCorner L c) L).card : ℝ)⁻¹ • ∑ a ∈ boxN (blockCorner L c) L, m a := by
    rw [stepMean_eq hL hR.fine y₀ (win_lt hR (by norm_num) hc) ν U' r', ← hx₀]
    simp only [hm]
  rw [← h2] at h1
  have h3 := sum_sq_lines_from_le twoSided_quatHom U' x₀ ν hqS
  simp only [← hX] at h3
  have h4 : ∑ a ∈ boxN (blockCorner L c) L, ‖m a - quat (V (pt y₀ c, ν))‖ ^ 2 ≤
      2 * (3 * (L : ℝ) ^ 4 * lineCost L U' y₀ w c ν) +
        (L : ℝ) ^ 4 * (2 * slip L c₀ c₁ U r V y₀ w c ν ^ 2) := by
    have h5 : ∑ a ∈ boxN (blockCorner L c) L, ‖m a - quat (V (pt y₀ c, ν))‖ ^ 2 ≤
        ∑ a ∈ boxN (blockCorner L c) L, (2 * ‖quatHom (X a) -
          quatHom (axisHol U' (pt x₀ q) ν L)‖ ^ 2 + 2 * slip L c₀ c₁ U r V y₀ w c ν ^ 2) := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have h6 := norm_sub_le_norm_sub_add_norm_sub (m a) (m q) (quat (V (pt y₀ c, ν)))
      have h7 := pow_le_pow_left₀ (norm_nonneg _)
        (h6.trans (add_le_add (hsub a ha) hslip)) 2
      exact h7.trans (sq_add_le _ _)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_boxN, nsmul_eq_mul] at h5
    refine h5.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) (le_of_eq (by
      push_cast
      ring)))
    refine h3.trans (le_of_eq ?_)
    unfold lineCost
    rw [← hx₀, ← hq]
  rw [card_boxN, Nat.cast_pow] at h1
  have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ ((L : ℝ) ^ 4)⁻¹ by positivity)
  have h6 : ((L : ℝ) ^ 4)⁻¹ * (2 * (3 * (L : ℝ) ^ 4 * lineCost L U' y₀ w c ν) +
      (L : ℝ) ^ 4 * (2 * slip L c₀ c₁ U r V y₀ w c ν ^ 2)) =
      6 * lineCost L U' y₀ w c ν + 2 * slip L c₀ c₁ U r V y₀ w c ν ^ 2 := by
    field_simp
    ring
  linarith

theorem shift_injective (ν : Fin 4) (n : ℕ) :
    Function.Injective fun a : Fin 4 → ℕ ↦ Function.update a ν (a ν + n) := fun a a' h ↦ by
  funext μ
  have h7 := congrFun h μ
  by_cases hμ : μ = ν
  · subst hμ
    simp only [Function.update_self] at h7
    omega
  · simp only [Function.update_of_ne hμ] at h7
    exact h7

/-- **(5) `frameSlip`.** The mean over the block of a coarse place of the squares of the distances
    of the old frames from the ones that the comb paths from the spot give. -/
def frameSlip (L : ℕ) (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group)
    (y₀ : Site4D Nc) (w c : Fin 4 → ℕ) : ℝ :=
  ((L : ℝ) ^ 4)⁻¹ * ∑ a ∈ boxN (blockCorner L c) L, offOne quatHom ((frameAt L r y₀ w c)⁻¹ *
    comb U (blockBase L y₀) (spot L c w) a 4 * r (pt y₀ c, pt (blockBase L y₀) a)) ^ 2

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem frameSlip_nonneg (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (y₀ : Site4D Nc) (w c : Fin 4 → ℕ) :
    0 ≤ frameSlip L U r y₀ w c :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- Outside the places near the middle the frames of a new pair are the old ones. -/
theorem outer_frame (hR : Room L Nf Nc c₀ c₁) (hP : NewPair L c₀ c₁ U r V y₀ w W U' r')
    {c : Fin 4 → ℕ} (hc : ∀ μ, c μ < Nc μ) (hc' : c ∉ Win (c₀ - 3) (c₁ + 3)) (z : Site4D Nf) :
    r' (pt y₀ c, z) = r (pt y₀ c, z) :=
  hP.outer _ (fun d hd h ↦ hc' ((pt_inj hc (win_lt hR (by norm_num) hd) h) ▸ hd)) z

/-- **(5) `pair_noise_rim`.** THE NOISE OF A LINK WITH AN END AWAY FROM THE MIDDLE: the spread of
    the old lines and the slips of the old frames at the two ends. -/
theorem pair_noise_rim (hR : Room L Nf Nc c₀ c₁) (hP : NewPair L c₀ c₁ U r V y₀ w W U' r')
    (hw : ∀ i, w i < L) {c : Fin 4 → ℕ} (hc : c ∈ Win (c₀ - 6) (c₁ + 6)) {ν : Fin 4}
    (hout : c ∉ Win (c₀ - 3) (c₁ + 3) ∨
      Function.update c ν (c ν + 1) ∉ Win (c₀ - 3) (c₁ + 3)) :
    noise (stepMean L (blockWeight L) U' r' (pt y₀ c, ν)) (quat (V (pt y₀ c, ν))) ≤
      2 * (lineSpread L U r V y₀ c ν + frameSlip L U r y₀ w c +
        frameSlip L U r y₀ w (Function.update c ν (c ν + 1))) := by
  have hL := hR.pos
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨c', hcc⟩ : ∃ c', c' = Function.update c ν (c ν + 1) := ⟨_, rfl⟩
  have hstep : ∀ i, c i ≤ c' i ∧ c' i ≤ c i + 1 := fun i ↦ by
    rw [hcc]
    by_cases hi : i = ν
    · subst hi
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne hi]
      omega
  have hbig : ∀ μ, c μ ≤ c₁ + 6 := fun μ ↦ (mem_win.mp hc μ).2
  have hbig' : ∀ μ, c' μ ≤ c₁ + 7 := fun μ ↦ by
    have h1 := hbig μ
    have h2 := hstep μ
    omega
  rw [← hcc] at hout ⊢
  have haxis : ∃ i, (c i + 3 ≤ c₀ ∧ c' i + 3 ≤ c₀) ∨ (c₁ + 3 ≤ c i ∧ c₁ + 3 ≤ c' i) := by
    have h7 := hR.low
    rcases hout with h | h
    · rw [mem_win] at h
      push Not at h
      obtain ⟨i, hi⟩ := h
      have h1 := hstep i
      refine ⟨i, ?_⟩
      by_cases h2 : c₀ - 3 ≤ c i
      · have h3 := hi h2
        omega
      · omega
    · rw [mem_win] at h
      push Not at h
      obtain ⟨i, hi⟩ := h
      have h1 := hstep i
      refine ⟨i, ?_⟩
      by_cases h2 : c₀ - 3 ≤ c' i
      · have h3 := hi h2
        omega
      · omega
  -- the new field is the old one along the lines and in the blocks of the two ends
  have hin : ∀ p : Fin 4 → ℕ, (∀ i, p i / L = c i ∨ p i / L = c' i) → ∀ μ, p μ < Nf μ :=
    fun p h μ ↦ (Nat.lt_succ_self _).trans (room_place_lt hR (by
      have h1 := hbig μ
      have h2 := hbig' μ
      rcases h μ with h3 | h3 <;> omega))
  have hsame : ∀ p : Fin 4 → ℕ, (∀ i, p i / L = c i ∨ p i / L = c' i) →
      ∀ κ, U' (pt (blockBase L y₀) p, κ) = U (pt (blockBase L y₀) p, κ) := by
    intro p h κ
    obtain ⟨i, hi⟩ := haxis
    refine hP.same p (hin p h) ⟨i, ?_⟩ κ
    rcases h i with h1 | h1 <;> omega
  have hblk : ∀ d, d = c ∨ d = c' → ∀ a ∈ boxN (blockCorner L d) L,
      ∀ i, a i / L = c i ∨ a i / L = c' i := by
    rintro d (rfl | rfl) a ha i
    · exact Or.inl ((mem_block hL).mp ha i)
    · exact Or.inr ((mem_block hL).mp ha i)
  have hax : ∀ a ∈ boxN (blockCorner L c) L, axisHol U' (pt (blockBase L y₀) a) ν L =
      axisHol U (pt (blockBase L y₀) a) ν L := by
    intro a ha
    refine axisHol_agree fun j hj ↦ ?_
    rw [along_pt]
    refine hsame _ (fun i ↦ ?_) ν
    by_cases hi : i = ν
    · subst hi
      rw [Function.update_self, hcc, Function.update_self]
      have h1 : L * c i ≤ a i ∧ a i < L * c i + L := mem_boxN.mp ha i
      have h2 : c i ≤ (a i + j) / L := (Nat.le_div_iff_mul_le hL).mpr (by
        rw [Nat.mul_comm]
        omega)
      have h3 : (a i + j) / L < c i + 2 := (Nat.div_lt_iff_lt_mul hL).mpr (by
        rw [Nat.add_mul, Nat.mul_comm (c i)]
        omega)
      omega
    · rw [Function.update_of_ne hi]
      exact Or.inl ((mem_block hL).mp ha i)
  -- the slips of the frames
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin 4 → ℕ) → (Fin 4 → ℕ) → ℝ, ∀ d a, ψ d a =
      offOne quatHom ((frameAt L r y₀ w d)⁻¹ * comb U (blockBase L y₀) (spot L d w) a 4 *
        r (pt y₀ d, pt (blockBase L y₀) a)) := ⟨_, fun _ _ ↦ rfl⟩
  have hturn : ∀ d, d = c ∨ d = c' → ∀ a ∈ boxN (blockCorner L d) L,
      offOne quatHom ((r' (pt y₀ d, pt (blockBase L y₀) a))⁻¹ *
        r (pt y₀ d, pt (blockBase L y₀) a)) ≤ ψ d a := by
    intro d hd a ha
    by_cases hdw : d ∈ Win (c₀ - 3) (c₁ + 3)
    · have h1 : comb U' (blockBase L y₀) (spot L d w) a 4 =
          comb U (blockBase L y₀) (spot L d w) a 4 :=
        comb_agree (fun p hp κ ↦ hsame p (hblk d hd p hp) κ) (spot_mem hw d) ha 4
      rw [inner_frame hP hdw (hin a (hblk d hd a ha)), h1, hψ, mul_inv_rev, inv_inv]
    · have h1 : ∀ μ, d μ < Nc μ := fun μ ↦ by
        have h2 := hbig μ
        have h3 := hbig' μ
        have h4 := hR.high μ
        rcases hd with rfl | rfl <;> omega
      rw [outer_frame hR hP h1 hdw, inv_mul_cancel, offOne_one, hψ]
      exact offOne_nonneg _ _
  obtain ⟨m, hm⟩ : ∃ m : (Fin 4 → ℕ) → ℍ, ∀ a, m a =
      quat (framedLine L U r (pt y₀ c, ν) (pt (blockBase L y₀) a)) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m' : (Fin 4 → ℕ) → ℍ, ∀ a, m' a =
      quat (framedLine L U' r' (pt y₀ c, ν) (pt (blockBase L y₀) a)) := ⟨_, fun _ ↦ rfl⟩
  have hnext : ∀ a ∈ boxN (blockCorner L c) L,
      Function.update a ν (a ν + L) ∈ boxN (blockCorner L c') L := fun a ha ↦
    (mem_block hL).mpr fun μ ↦ by
      rw [hcc]
      by_cases hμ : μ = ν
      · subst hμ
        rw [Function.update_self, Function.update_self, Nat.add_div_right _ hL,
          (mem_block hL).mp ha μ]
      · rw [Function.update_of_ne hμ, Function.update_of_ne hμ, (mem_block hL).mp ha μ]
  have hsub : ∀ a ∈ boxN (blockCorner L c) L,
      ‖m' a - m a‖ ≤ ψ c a + ψ c' (Function.update a ν (a ν + L)) := by
    intro a ha
    have h1 : ∀ (U₁ : Link4D Nf → SU2Group) (r₁ : Site4D Nc × Site4D Nf → SU2Group),
        framedLine L U₁ r₁ (pt y₀ c, ν) (pt (blockBase L y₀) a) =
          (r₁ (pt y₀ c, pt (blockBase L y₀) a))⁻¹ * axisHol U₁ (pt (blockBase L y₀) a) ν L *
            r₁ (pt y₀ c', pt (blockBase L y₀) (Function.update a ν (a ν + L))) := fun U₁ r₁ ↦ by
      change (r₁ (pt y₀ c, pt (blockBase L y₀) a))⁻¹ * axisHol U₁ (pt (blockBase L y₀) a) ν L *
        r₁ (shiftSite4D (pt y₀ c) ν, along (pt (blockBase L y₀) a) ν L) = _
      rw [shift_pt, along_pt, hcc]
    have h2 : framedLine L U' r' (pt y₀ c, ν) (pt (blockBase L y₀) a) =
        ((r' (pt y₀ c, pt (blockBase L y₀) a))⁻¹ * r (pt y₀ c, pt (blockBase L y₀) a)) *
          framedLine L U r (pt y₀ c, ν) (pt (blockBase L y₀) a) *
          ((r' (pt y₀ c', pt (blockBase L y₀) (Function.update a ν (a ν + L))))⁻¹ *
            r (pt y₀ c', pt (blockBase L y₀) (Function.update a ν (a ν + L))))⁻¹ := by
      rw [h1 U' r', h1 U r, hax a ha]
      group
    rw [hm', hm, h2]
    refine (norm_mul_mul_sub_le twoSided_quatHom _ _ _).trans (add_le_add
      (hturn c (Or.inl rfl) a ha) ?_)
    rw [offOne_inv_eq twoSided_quatHom]
    exact hturn c' (Or.inr rfl) _ (hnext a ha)
  have hne : (boxN (blockCorner L c) L).Nonempty := ⟨_, spot_mem hw c⟩
  have h1 := two_noise_le_mean_sq hne (m := m') (fun a _ ↦ by rw [hm']; exact norm_quat _)
    (norm_quat (V (pt y₀ c, ν)))
  have h2 : stepMean L (blockWeight L) U' r' (pt y₀ c, ν) =
      ((boxN (blockCorner L c) L).card : ℝ)⁻¹ • ∑ a ∈ boxN (blockCorner L c) L, m' a := by
    rw [stepMean_eq hL hR.fine y₀ (win_lt hR (by norm_num) hc) ν U' r']
    simp only [hm']
  rw [← h2, card_boxN, Nat.cast_pow] at h1
  have h3 : ∑ a ∈ boxN (blockCorner L c) L, ‖m' a - quat (V (pt y₀ c, ν))‖ ^ 2 ≤
      3 * ∑ a ∈ boxN (blockCorner L c) L, ‖m a - quat (V (pt y₀ c, ν))‖ ^ 2 +
        3 * ∑ a ∈ boxN (blockCorner L c) L, ψ c a ^ 2 +
        3 * ∑ a ∈ boxN (blockCorner L c') L, ψ c' a ^ 2 := by
    have h4 : ∑ a ∈ boxN (blockCorner L c) L, ψ c' (Function.update a ν (a ν + L)) ^ 2 ≤
        ∑ a ∈ boxN (blockCorner L c') L, ψ c' a ^ 2 :=
      sum_inj_le (shift_injective ν L) hnext (φ := fun a ↦ ψ c' a ^ 2) fun _ ↦ sq_nonneg _
    have h5 : ∑ a ∈ boxN (blockCorner L c) L, ‖m' a - quat (V (pt y₀ c, ν))‖ ^ 2 ≤
        ∑ a ∈ boxN (blockCorner L c) L, (3 * ‖m a - quat (V (pt y₀ c, ν))‖ ^ 2 +
          3 * ψ c a ^ 2 + 3 * ψ c' (Function.update a ν (a ν + L)) ^ 2) := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have h6 := norm_sub_le_norm_sub_add_norm_sub (m' a) (m a) (quat (V (pt y₀ c, ν)))
      have h7 : ‖m' a - quat (V (pt y₀ c, ν))‖ ≤ ‖m a - quat (V (pt y₀ c, ν))‖ + ψ c a +
          ψ c' (Function.update a ν (a ν + L)) := by
        have h8 := hsub a ha
        linarith
      exact (pow_le_pow_left₀ (norm_nonneg _) h7 2).trans (sq_add_add_le _ _ _)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum] at h5
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ ((L : ℝ) ^ 4)⁻¹ by positivity)
  have e1 : lineSpread L U r V y₀ c ν = ((L : ℝ) ^ 4)⁻¹ *
      ∑ a ∈ boxN (blockCorner L c) L, ‖m a - quat (V (pt y₀ c, ν))‖ ^ 2 := by
    unfold lineSpread
    rw [card_boxN, Nat.cast_pow]
    simp only [hm]
  have e2 : ∀ d, frameSlip L U r y₀ w d = ((L : ℝ) ^ 4)⁻¹ *
      ∑ a ∈ boxN (blockCorner L d) L, ψ d a ^ 2 := fun d ↦ by
    unfold frameSlip
    simp only [hψ]
  have e3 := lineSpread_nonneg L U r V y₀ c ν
  have e4 := frameSlip_nonneg L U r y₀ w c
  have e5 := frameSlip_nonneg L U r y₀ w c'
  rw [e1] at e3 ⊢
  rw [e2] at e4 e5
  rw [e2, e2]
  have h5 : ((L : ℝ) ^ 4)⁻¹ * (3 * ∑ a ∈ boxN (blockCorner L c) L,
      ‖m a - quat (V (pt y₀ c, ν))‖ ^ 2 + 3 * ∑ a ∈ boxN (blockCorner L c) L, ψ c a ^ 2 +
        3 * ∑ a ∈ boxN (blockCorner L c') L, ψ c' a ^ 2) =
      3 * (((L : ℝ) ^ 4)⁻¹ * ∑ a ∈ boxN (blockCorner L c) L,
        ‖m a - quat (V (pt y₀ c, ν))‖ ^ 2) +
      3 * (((L : ℝ) ^ 4)⁻¹ * ∑ a ∈ boxN (blockCorner L c) L, ψ c a ^ 2) +
      3 * (((L : ℝ) ^ 4)⁻¹ * ∑ a ∈ boxN (blockCorner L c') L, ψ c' a ^ 2) := by ring
  linarith

end Links

/-! ## Section 6. All energies of the window at one position -/

section Total

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L c₀ c₁ : ℕ}
  {U U' : Link4D Nf → SU2Group} {r r' : Site4D Nc × Site4D Nf → SU2Group}
  {V : Link4D Nc → SU2Group} {y₀ : Site4D Nc} {w : Fin 4 → ℕ} {W : Field4}

/-- **(6) `Shell`.** The coarse places at most `p` steps outside the middle that lie at most `q`
    steps inside its wall. -/
def Shell (c₀ c₁ p q : ℕ) : Finset (Fin 4 → ℕ) :=
  (Win (c₀ - p) (c₁ + p)).filter fun c ↦ ∃ i, c i ≤ c₀ + q ∨ c₁ ≤ c i + q

theorem mem_shell {p q : ℕ} {c : Fin 4 → ℕ} : c ∈ Shell c₀ c₁ p q ↔
    (∀ μ, c₀ - p ≤ c μ ∧ c μ ≤ c₁ + p) ∧ ∃ i, c i ≤ c₀ + q ∨ c₁ ≤ c i + q := by
  rw [Shell, Finset.mem_filter, mem_win]

/-- The new field is the old one near every coarse place away from the middle. -/
theorem same_near (hR : Room L Nf Nc c₀ c₁)
    (hP : NewPair L c₀ c₁ U r V y₀ w W U' r') {c : Fin 4 → ℕ} (hc : ∀ μ, c μ < Nc μ)
    (hc' : c ∉ Win (c₀ - 3) (c₁ + 3)) (z : Site4D Nf) (μ : Fin 4)
    (hz : NearBlock L (pt y₀ c) z) : U' (z, μ) = U (z, μ) := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, (∀ μ, a μ < Nf μ) ∧ z = pt (blockBase L y₀) a :=
    ⟨rel (blockBase L y₀) z, rel_lt _ z, (pt_rel _ z).symm⟩
  by_contra hne
  have h1 : ∀ i, c₀ ≤ a i / L + 2 ∧ a i / L ≤ c₁ + 2 := by
    intro i
    by_contra h
    refine hne (hP.same a ha ⟨i, ?_⟩ μ)
    omega
  have h2 : (coarseOf L (pt (blockBase L y₀ : Site4D Nf) a) : Site4D Nc) =
      pt y₀ fun i ↦ a i / L := funext fun i ↦ coarseOf_pt hR.pos hR.fine y₀ a i
  have h7 := hR.low
  obtain ⟨c', h3, h4⟩ := exists_place_near y₀ (fun i ↦ by
    have h5 := h1 i
    omega) hz h2
  have h5 : c = c' := pt_inj hc (fun i ↦ by
    have h5 := h4 i
    have h6 := h1 i
    have h8 := hR.high i
    omega) h3
  refine hc' (mem_win.mpr fun i ↦ ?_)
  rw [h5]
  have h6 := h4 i
  have h8 := h1 i
  omega

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- The links inside the middle have no slip. -/
theorem slip_inside (hR : Room L Nf Nc c₀ c₁) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) (y₀ : Site4D Nc)
    (w : Fin 4 → ℕ) {c : Fin 4 → ℕ} (hc : ∀ i, c₀ < c i ∧ c i < c₁) (ν : Fin 4) :
    slip L c₀ c₁ U r V y₀ w c ν = 0 := by
  have hact : Active (0 : Fin 4 → ℤ) (L * (c₁ - c₀)) L (grid L c₀ c) {ν} := by
    have hL1 : (1 : ℤ) ≤ L := by exact_mod_cast hR.pos
    have hM : ((L * (c₁ - c₀) : ℕ) : ℤ) = (L : ℤ) * ((c₁ : ℤ) - c₀) := by
      rw [Nat.cast_mul, Nat.cast_sub hR.lt.le]
    intro i
    have h8 := hc i
    have h9 : (c₀ : ℤ) + 1 ≤ c i := by omega
    have h10 : (c i : ℤ) + 1 ≤ c₁ := by omega
    change (i ∈ ({ν} : Finset (Fin 4)) → (0 : ℤ) ≤ (L : ℤ) * ((c i : ℤ) - c₀) ∧
      (L : ℤ) * ((c i : ℤ) - c₀) + L ≤ 0 + ((L * (c₁ - c₀) : ℕ) : ℤ)) ∧
      (i ∉ ({ν} : Finset (Fin 4)) → (0 : ℤ) < (L : ℤ) * ((c i : ℤ) - c₀) ∧
      (L : ℤ) * ((c i : ℤ) - c₀) < 0 + ((L * (c₁ - c₀) : ℕ) : ℤ))
    rw [hM]
    exact ⟨fun _ ↦ ⟨by nlinarith, by nlinarith⟩, fun _ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  unfold slip
  simp only [hact, ↓reduceIte]

/-- A sum of nonnegative numbers over a part of a set is at most the sum over the part. -/
theorem sum_ite_le {ι : Type*} [DecidableEq ι] {D I : Finset ι} {f : ι → ℝ} (hf : ∀ c, 0 ≤ f c) :
    ∑ c ∈ D, (if c ∈ I then f c else 0) ≤ ∑ c ∈ I, f c := by
  rw [Finset.sum_ite_mem]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun c _ _ ↦ hf c

/-- **(6) `pair_energy_le`.** ALL ENERGIES OF THE WINDOW FOR THE NEW PAIR AT ONE POSITION. They are
    at most the old energies of the sites near the wall of the middle, a constant times the squares
    of the plaquettes of the mesh on the planes of the grid, and `α₁` times the slips, the spreads
    of the lines and the slips of the frames at the links near the wall. -/
theorem pair_energy_le (hR : Room L Nf Nc c₀ c₁) (hP : NewPair L c₀ c₁ U r V y₀ w W U' r')
    (hw : ∀ i, w i < L) {α₁ α₂ : ℝ} (ha₁ : 0 ≤ α₁) (ha₂ : 0 ≤ α₂) :
    ∑ c ∈ Win (c₀ - 6) (c₁ + 6), siteEnergy α₁ α₂ L U' r' V (pt y₀ c) ≤
      ∑ c ∈ Shell c₀ c₁ 6 5, siteEnergy α₁ α₂ L U r V (pt y₀ c) +
        (81 + 2916 * α₁ + 236196 * α₂) * ∑ K, planeSum L c₀ c₁ W K +
        α₁ * ∑ c ∈ Shell c₀ c₁ 4 0, ∑ ν, (slip L c₀ c₁ U r V y₀ w c ν ^ 2 +
          2 * (lineSpread L U r V y₀ c ν + frameSlip L U r y₀ w c +
            frameSlip L U r y₀ w (Function.update c ν (c ν + 1)))) := by
  classical
  have h7 := hR.low
  have hlt := hR.lt
  obtain ⟨I, hI⟩ : ∃ I, I = Win (c₀ - 3) (c₁ + 3) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = Win (c₀ - 6) (c₁ + 6) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Shell c₀ c₁ 6 5 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = Shell c₀ c₁ 4 0 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : (Fin 4 → ℕ) → Fin 4 → ℝ, ∀ c ν, n c ν =
      noise (stepMean L (blockWeight L) U r (pt y₀ c, ν)) (quat (V (pt y₀ c, ν))) :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n' : (Fin 4 → ℕ) → Fin 4 → ℝ, ∀ c ν, n' c ν =
      noise (stepMean L (blockWeight L) U' r' (pt y₀ c, ν)) (quat (V (pt y₀ c, ν))) :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (Fin 4 → ℕ) → Fin 4 → ℝ, ∀ c ν, B c ν =
      slip L c₀ c₁ U r V y₀ w c ν ^ 2 + 2 * (lineSpread L U r V y₀ c ν +
        frameSlip L U r y₀ w c + frameSlip L U r y₀ w (Function.update c ν (c ν + 1))) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hn0 : ∀ c ν, 0 ≤ n c ν := fun c ν ↦ by
    rw [hn]
    exact noise_nonneg (norm_quat _)
  have hB1 : ∀ c ν, 0 ≤ 2 * (lineSpread L U r V y₀ c ν + frameSlip L U r y₀ w c +
      frameSlip L U r y₀ w (Function.update c ν (c ν + 1))) := fun c ν ↦ by
    have e3 := lineSpread_nonneg L U r V y₀ c ν
    have e4 := frameSlip_nonneg L U r y₀ w c
    have e5 := frameSlip_nonneg L U r y₀ w (Function.update c ν (c ν + 1))
    linarith
  have hB0 : ∀ c ν, 0 ≤ B c ν := fun c ν ↦ by
    rw [hB]
    exact add_nonneg (sq_nonneg _) (hB1 c ν)
  have hlc0 := fun c ν ↦ lineCost_nonneg L U' y₀ w c ν
  have hDN : ∀ c ∈ D, ∀ μ, c μ < Nc μ := fun c hc ↦ win_lt hR (by norm_num) (hD ▸ hc)
  have hDS : ∀ c ∈ D, c ∉ I → c ∈ S := fun c hc hcI ↦ by
    rw [hS, mem_shell]
    refine ⟨mem_win.mp (hD ▸ hc), ?_⟩
    by_contra h
    push Not at h
    refine hcI (hI ▸ mem_win.mpr fun i ↦ ?_)
    have h1 := h i
    omega
  -- the plaquettes and the frames of one coarse place
  have h1 : ∀ c ∈ D, blockPlaq L U' (pt y₀ c) ≤ (if c ∈ I then blockPlaq L U' (pt y₀ c) else 0) +
      if c ∈ S then blockPlaq L U (pt y₀ c) else 0 := by
    intro c hc
    have e1 := blockPlaq_nonneg L U (pt y₀ c)
    by_cases hcI : c ∈ I
    · simp only [hcI, ↓reduceIte]
      split_ifs <;> linarith
    · simp only [hcI, hDS c hc hcI, ↓reduceIte, zero_add]
      exact le_of_eq (blockPlaq_congr hR.pos hR.fine
        fun z μ hz ↦ same_near hR hP (hDN c hc) (hI ▸ hcI) z μ hz)
  have h2 : ∀ c ∈ D, frameExcess L U' r' (pt y₀ c) / (L : ℝ) ^ 2 ≤
      (if c ∈ I then frameExcess L U' r' (pt y₀ c) / (L : ℝ) ^ 2 else 0) +
        if c ∈ S then frameExcess L U r (pt y₀ c) / (L : ℝ) ^ 2 else 0 := by
    intro c hc
    have e1 := div_nonneg (frameExcess_nonneg L U r (pt y₀ c)) (sq_nonneg (L : ℝ))
    by_cases hcI : c ∈ I
    · simp only [hcI, ↓reduceIte]
      split_ifs <;> linarith
    · simp only [hcI, hDS c hc hcI, ↓reduceIte, zero_add]
      refine le_of_eq (congrArg (· / (L : ℝ) ^ 2) ?_)
      exact frameExcess_congr (fun z μ hz ↦ same_near hR hP (hDN c hc) (hI ▸ hcI) z μ hz)
        fun z ↦ outer_frame hR hP (hDN c hc) (hI ▸ hcI) z
  -- the noise of one link
  have h3 : ∀ c ∈ D, ∀ ν, n' c ν ≤ (if c ∈ I ∧ Function.update c ν (c ν + 1) ∈ I then
      3 * lineCost L U' y₀ w c ν else 0) + (if c ∈ T then B c ν else 0) +
        if c ∈ S then n c ν else 0 := by
    intro c hc ν
    have e1 := hn0 c ν
    have e2 := hB0 c ν
    have hcD := mem_win.mp (hD ▸ hc)
    have hstep : ∀ i, c i ≤ Function.update c ν (c ν + 1) i ∧
        Function.update c ν (c ν + 1) i ≤ c i + 1 := fun i ↦ by
      by_cases hi : i = ν
      · subst hi
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hi]
        omega
    by_cases hboth : c ∈ I ∧ Function.update c ν (c ν + 1) ∈ I
    · have h4 := pair_noise_inner hR hP hw (hI ▸ hboth.1) (hI ▸ hboth.2)
      rw [← hn'] at h4
      have h5 : slip L c₀ c₁ U r V y₀ w c ν ^ 2 ≤ if c ∈ T then B c ν else 0 := by
        by_cases hcT : c ∈ T
        · simp only [hcT, ↓reduceIte]
          rw [hB]
          linarith [hB1 c ν]
        · simp only [hcT, ↓reduceIte]
          rw [hT, mem_shell] at hcT
          push Not at hcT
          have hcI := mem_win.mp (hI ▸ hboth.1)
          have h6 := hcT fun μ ↦ by
            have h8 := hcI μ
            omega
          rw [slip_inside hR U r V y₀ w (fun i ↦ by
            have h8 := h6 i
            omega) ν, zero_pow two_ne_zero]
      have h6 : (0 : ℝ) ≤ if c ∈ S then n c ν else 0 := by split_ifs <;> linarith
      simp only [hboth, and_self, ↓reduceIte]
      linarith
    · have hout : c ∉ I ∨ Function.update c ν (c ν + 1) ∉ I := not_and_or.mp hboth
      simp only [hboth, ↓reduceIte, zero_add]
      by_cases hcT : c ∈ T
      · simp only [hcT, ↓reduceIte]
        have h4 := pair_noise_rim hR hP hw (hD ▸ hc) (ν := ν) (hI ▸ hout)
        rw [← hn'] at h4
        have h6 : (0 : ℝ) ≤ if c ∈ S then n c ν else 0 := by split_ifs <;> linarith
        have h8 : 2 * (lineSpread L U r V y₀ c ν + frameSlip L U r y₀ w c +
            frameSlip L U r y₀ w (Function.update c ν (c ν + 1))) ≤ B c ν := by
          rw [hB]
          linarith [sq_nonneg (slip L c₀ c₁ U r V y₀ w c ν)]
        linarith
      · -- both ends are away from the middle
        have hno : c ∉ I ∧ Function.update c ν (c ν + 1) ∉ I := by
          rw [hT, mem_shell, not_and_or] at hcT
          refine ⟨fun hcI ↦ ?_, fun hcI ↦ ?_⟩
          · have h4 := mem_win.mp (hI ▸ hcI)
            rcases hout with h | h
            · exact h hcI
            · rcases hcT with h5 | h5
              · refine h5 fun μ ↦ ?_
                have h6 := h4 μ
                omega
              · push Not at h5
                refine h (hI ▸ mem_win.mpr fun i ↦ ?_)
                have h6 := h5 i
                have h8 := hstep i
                omega
          · have h4 := mem_win.mp (hI ▸ hcI)
            rcases hcT with h5 | h5
            · refine h5 fun μ ↦ ?_
              have h6 := h4 μ
              have h8 := hstep μ
              omega
            · push Not at h5
              rcases hout with h | h
              · refine h (hI ▸ mem_win.mpr fun i ↦ ?_)
                have h6 := h5 i
                omega
              · exact h hcI
        simp only [hcT, hDS c hc hno.1, ↓reduceIte, zero_add]
        rw [hn, hn', stepMean_congr hR.pos hR.fine
          (fun z μ hz ↦ same_near hR hP (hDN c hc) (hI ▸ hno.1) z μ hz)
          (fun z ↦ outer_frame hR hP (hDN c hc) (hI ▸ hno.1) z) fun z ↦ ?_]
        rw [shift_pt]
        exact outer_frame hR hP (fun μ ↦ by
          have h4 := hstep μ
          have h5 := hcD μ
          have h6 := hR.high μ
          omega) (hI ▸ hno.2) z
  -- the plane sums
  obtain ⟨P, hPdef⟩ : ∃ P, P = ∑ K, planeSum L c₀ c₁ W K := ⟨_, rfl⟩
  have hK : ∀ K, planeSum L c₀ c₁ W K ≤ P := fun K ↦ by
    rw [hPdef]
    exact Finset.single_le_sum (fun K _ ↦ planeSum_nonneg L c₀ c₁ W K) (Finset.mem_univ K)
  have s1 : ∑ c ∈ D, blockPlaq L U' (pt y₀ c) ≤
      81 * P + ∑ c ∈ S, blockPlaq L U (pt y₀ c) := by
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ((sum_ite_le fun c ↦ blockPlaq_nonneg L U' (pt y₀ c)).trans ?_)
      (sum_ite_le fun c ↦ blockPlaq_nonneg L U (pt y₀ c))
    rw [hI]
    exact (pair_plaq_le hR hP hw).trans (mul_le_mul_of_nonneg_left (hK ∅) (by norm_num))
  have s2 : ∑ c ∈ D, frameExcess L U' r' (pt y₀ c) / (L : ℝ) ^ 2 ≤
      236196 * P + ∑ c ∈ S, frameExcess L U r (pt y₀ c) / (L : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ((sum_ite_le fun c ↦
      div_nonneg (frameExcess_nonneg L U' r' (pt y₀ c)) (sq_nonneg _)).trans ?_)
      (sum_ite_le fun c ↦ div_nonneg (frameExcess_nonneg L U r (pt y₀ c)) (sq_nonneg _))
    rw [hI]
    refine (pair_frames_le hR hP hw).trans ?_
    have h4 := Finset.sum_le_sum fun κ (_ : κ ∈ (Finset.univ : Finset (Fin 4))) ↦ hK (above κ)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    push_cast at h4
    linarith
  have s3 : ∑ c ∈ D, ∑ ν, n' c ν ≤ 2916 * P + ∑ c ∈ T, ∑ ν, B c ν + ∑ c ∈ S, ∑ ν, n c ν := by
    have h4 : ∀ c ∈ D, ∑ ν, n' c ν ≤ (if c ∈ I then ∑ ν, 3 * lineCost L U' y₀ w c ν else 0) +
        (if c ∈ T then ∑ ν, B c ν else 0) + if c ∈ S then ∑ ν, n c ν else 0 := by
      intro c hc
      refine (Finset.sum_le_sum fun ν _ ↦ h3 c hc ν).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      refine add_le_add (add_le_add ?_ (le_of_eq ?_)) (le_of_eq ?_)
      · by_cases hcI : c ∈ I
        · simp only [hcI, true_and, ↓reduceIte]
          refine Finset.sum_le_sum fun ν _ ↦ ?_
          have h5 := hlc0 c ν
          split_ifs <;> linarith
        · simp only [hcI, false_and, ↓reduceIte, Finset.sum_const_zero, le_refl]
      · split_ifs
        · rfl
        · exact Finset.sum_const_zero
      · split_ifs
        · rfl
        · exact Finset.sum_const_zero
    refine (Finset.sum_le_sum h4).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine add_le_add (add_le_add ((sum_ite_le fun c ↦ Finset.sum_nonneg fun ν _ ↦
      mul_nonneg (by norm_num) (hlc0 c ν)).trans ?_)
      (sum_ite_le fun c ↦ Finset.sum_nonneg fun ν _ ↦ hB0 c ν))
      (sum_ite_le fun c ↦ Finset.sum_nonneg fun ν _ ↦ hn0 c ν)
    rw [Finset.sum_comm]
    have h5 : ∀ ν ∈ (Finset.univ : Finset (Fin 4)),
        ∑ c ∈ I, 3 * lineCost L U' y₀ w c ν ≤ 729 * P := by
      intro ν _
      rw [← Finset.mul_sum]
      unfold lineCost
      rw [Finset.sum_comm]
      have h6 : ∀ κ ∈ Finset.univ.filter (fun κ : Fin 4 ↦ κ ≠ ν), ∑ c ∈ I,
          (L : ℝ) ^ (aboveOff κ ν).card * starSum quatHom U' (blockBase L y₀) (blockCorner L c)
            (2 * L) (spot L c w) (aboveOff κ ν) ≤ 81 * P := by
        intro κ _
        rw [← Finset.mul_sum, hI]
        exact (pair_star_le hR hP hw (subset_refl _) (aboveOff κ ν) (l := blockCorner L)
          fun c hc ↦ box_subset_cube (win_one_le hR (by norm_num) hc) le_rfl).trans
          (mul_le_mul_of_nonneg_left (hK _) (by norm_num))
      have h8 := Finset.sum_le_sum h6
      rw [Finset.sum_const, card_ne_eq, nsmul_eq_mul] at h8
      push_cast at h8
      linarith
    have h6 := Finset.sum_le_sum h5
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    push_cast at h6
    linarith
  -- together
  have e1 : ∀ (U₁ : Link4D Nf → SU2Group) (r₁ : Site4D Nc × Site4D Nf → SU2Group)
      (Z : Finset (Fin 4 → ℕ)), ∑ c ∈ Z, siteEnergy α₁ α₂ L U₁ r₁ V (pt y₀ c) =
        ∑ c ∈ Z, blockPlaq L U₁ (pt y₀ c) + α₁ * ∑ c ∈ Z, siteNoise L U₁ r₁ V (pt y₀ c) +
          α₂ * ∑ c ∈ Z, frameExcess L U₁ r₁ (pt y₀ c) / (L : ℝ) ^ 2 := fun U₁ r₁ Z ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rfl
  have e2 : ∑ c ∈ D, siteNoise L U' r' V (pt y₀ c) = ∑ c ∈ D, ∑ ν, n' c ν :=
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun ν _ ↦ (hn' c ν).symm
  have e3 : ∑ c ∈ S, siteNoise L U r V (pt y₀ c) = ∑ c ∈ S, ∑ ν, n c ν :=
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun ν _ ↦ (hn c ν).symm
  simp only [← hB]
  rw [← hD, ← hS, ← hT, ← hPdef, e1, e1, e2, e3]
  have t2 := mul_le_mul_of_nonneg_left s2 ha₂
  have t3 := mul_le_mul_of_nonneg_left s3 ha₁
  linarith

end Total

end

end Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D
