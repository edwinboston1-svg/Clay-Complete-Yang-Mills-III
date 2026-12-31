/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheChanceOfACellFarFromTheLeastPairIsBelowEveryPowerOfTheSide4D
import Aperanton.ThePotentialOfOneBlockStepHasAGapInChartsWhereItsCellsAreRegular4D
import Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D
import Aperanton.AChanceForABlockStepIsOneForTheCellsOfATowerOfOneStep4D
import Aperanton.TheSecondInputOfTheExchangeFromTheFinestLevelDownToTheCoarsest4D
import Aperanton.ATowerOfMatrixFieldsInExponentialChartsRoundReferenceValues4D
/-!
# The ball of a good cell of a block step is rarely rough at every outside

Namespace `Aperanton.TheBallOfAGoodCellOfABlockStepIsRarelyRoughAtEveryOutside4D`.

## What it binds

One framed block step of the side `L 0 = 2 ^ J` over Wilson's weight in SU(2), written as a tower of
one step with the cells of root 3087: one cell for the frames of a fine site and one for a fine
link. The coarse field `W` has small plaquettes off two sets `A` and `B` of coarse sites, and is any
field on them. The reference is a pair of a fine field and frames that saves nothing in the windows
off the two sets. A cell is clean when its value lies in the box of the exponential chart round the
value of the reference.

## What it proves

1. `site_mem_zone`, `coarse_notMem`: the small window round the block of a cell of a ball lies in
   the surroundings of the ball, and off the sets `A` and `B` when the cell of the ball is good.
2. `mem_cellBox_of_nearRef`: a configuration within `ε` of the reference in unit quaternions has its
   cells in the boxes of half side `3 ε`.
3. `exists_leastOff`: ONE REFERENCE SERVES ALL COARSE FIELDS THAT AGREE OFF ONE SET.
4. `chance_off_box`: ONE CELL OF THE BALL OF A GOOD CELL IS OFF ITS BOX WITH A CHANCE OF AT MOST
   `exp (- L)`, AT EVERY OUTSIDE, for `L ^ 106 ≤ κ ≤ exp L`.
5. `rareHere_one`: THE BALL OF A GOOD CELL IS RARELY ROUGH, AT EVERY OUTSIDE: the chance is at most
   the third power of `1 / L ^ (8 D + 17)` when a ball has at most `L ^ (4 D + 8) / 8` cells.
6. `rareHere_borel`: the same for every name of the Borel sets of SU(2).

## The proof

The chance that the variables of a small window are far from the least pair is below every power of
the side, at every outside, for the block step with its pulls on the own frames. It is used on the
window of four blocks a side round the block of each cell of the ball, with the surroundings of the
whole ball free. The chance passes to the cells of the tower, and the sum over the cells of the ball
costs their number, which the factor `exp (- L)` pays.

## The row

The first of the two inputs of the exchange of outsides across a clean layer (`RareHere`, root
3085), for one block step over Wilson's weight.

## The constants at the values the hypotheses force

At `J` from a number on that depends on `α₁`, `α₂` and `D`: the boxes have the half side
`3 / L ^ 33`, the coarse plaquettes are at most `1 / L ^ 44`, and the window of couplings from
`L ^ 106` to `exp L` holds every power `L ^ C` with `C ≥ 107`.

## The controls

A box round a value of the reference holds the value itself. The forged claim leaves out that the
half side of the box is three times the distance in unit quaternions: at a distance `ε` a box of the
half side `0` holds one value.

## The field it works towards

The exchange of outsides across a clean layer of the coarse field of one block step over Wilson's
weight (roots 2982, 3002), in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`three_blocks`; `dist_near_le`; `dist_pt_le`; `blockAt`; `dist_blockAt_le`; `dist_site_le`;
`dist_coarse_le`; `step_eq`; `spacing_radii`; `mem_zone_one`; `mem_ball_one`; `ball_subset_zone`;
`good_far`; `notMem_of_near`; `cornerAt`; `pt_cornerAt`; `site_mem_zone`; `coarse_notMem`;
`eq_one_of_quat`; `exists_chart_radius`; `norm_quat_mul_inv_sub_one`; `mem_expBoxAt_of_near`;
`near_coarseAt`; `mem_cellBox_of_nearRef`; `SmallOff`; `LeastOff`; `siteEnergy_coarse_congr`;
`exists_leastOff`; `isClosed_nearRef`; `measurableSet_off_reference`; `isCompact_expBoxAt`;
`isCompact_cellBox`; `measurableSet_off_box`; `cellsFrom_update`; `win_up_le`; `small_window`;
`inner_subset`; `touched_mem`; `chance_off_box`; `lmarginal_union_le`; `ball_number_le`;
`rareHere_one`; `rareHere_borel`.

## The domain of the statements

SU(2); every coarse torus with sides of at least `4 L + 4`; every pair of sets `A`, `B`; every
coarse field that is clean off them; every good cell and every outside.
-/

set_option autoImplicit false

namespace Aperanton.TheBallOfAGoodCellOfABlockStepIsRarelyRoughAtEveryOutside4D



noncomputable section

open MeasureTheory Function
open scoped ENNReal NNReal
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (cell)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt
  quatHom)
open Aperanton.LinkFieldsOnABox4D (Pt)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (coarseOf
  NearBlock cubeLinks)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (continuous_quat)
open Aperanton.LinksAndFramesOfATowerAsCells4D (blockOf Beside beside_self)
open Aperanton.TowerWithASideForEachStep4D
open Aperanton.OneCellForTheFramesOfASite4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D Cells
open Aperanton.CleanBallInCharts4D (RareHere)
open Aperanton.TwoLawsRevealedTogetherCellByCell4D (allClean)
open Aperanton.TowerWithWeightsForTheTurnsOfItsSites4D (coarseAt cellLaw TurnWeight
  isProbabilityMeasure_cellLaw)
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win)
open Aperanton.TheEnergyInsideAWindowOfABlockStepWithFramesThatCannotSaveDecaysFromItsWall4D
  (CannotSave)
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
  (StepCell fieldOf framesOf cellWeight innerCells mem_innerCells InnerCell)
open Aperanton.TheOwnFramesOfTheFineSitesAreReleasedOneByOneInTheLawOfABlockStep4D (pull ownFrame
  held TouchedBy)
open Aperanton.TheCellsOfABlockStepWithHeldFramesAreNearOneReferenceExceptWithASmallChance4D
  (NearRef innerSites mem_innerSites nearBlock_own exists_least_pair)
open Aperanton.ThePotentialOfOneBlockStepHasAGapInChartsWhereItsCellsAreRegular4D (own_link)
open Aperanton.TheChanceOfACellFarFromTheLeastPairIsBelowEveryPowerOfTheSide4D (exists_doublings
  side_pow_le_exp chance_far_in_powers)
open Aperanton.AChanceForABlockStepIsOneForTheCellsOfATowerOfOneStep4D
open Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D (mat
  two_mul_dist_sq Tangent2 chartE chartE_zero sq_dist_chartE_ge)
open Aperanton.SimpleLieMatrixReduction4D (frobNorm frobNorm_eq_zero)
open Aperanton.LieExpHaarJacobian4D
open Aperanton.SecondInputFromTheFinestLevelDown4D (Good)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D (siteEnergy
  siteNoise)
open Aperanton.ExponentialChartsOfCells4D
open Aperanton.TowerInExponentialCharts4D (cellBox cleanCells)

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## 1. Places in units of the coarse lattice -/

section Places

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

/-- Three blocks are three spacings of the coarse lattice. -/
theorem three_blocks : 3 * (L 0 : ℝ) / (scale L (0 + 1) : ℝ) = 3 := by
  have h : (0 : ℝ) < L 0 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  rw [scale_cast_succ, scale_zero, Nat.cast_one, one_mul]
  exact mul_div_cancel_right₀ 3 h.ne'

/-- A fine site is within three coarse spacings of every coarse site near it. -/
theorem dist_near_le {y : Site4D (side N L 0)} {z : Site4D (side N L (0 + 1))}
    (h : NearBlock (L 0) y z) : dist (place N L (0 + 1) z) (place N L 0 y) ≤ 3 := by
  have h' : Beside (L 0) y z := h
  exact (dist_window_le (window_beside h') (window_coarse y)).trans_eq three_blocks

/-- Two places of a window round one coarse site are at most the difference of their places
apart. -/
theorem dist_pt_le (y : Site4D (side N L 0)) {b b' : Pt} {n : ℝ} (hn : 0 ≤ n)
    (h : ∀ μ, |(b μ : ℝ) - b' μ| ≤ n) :
    dist (place N L 0 (pt y b)) (place N L 0 (pt y b')) ≤ n := by
  have e : ∀ (a : Pt) (μ : Fin 4),
      ((((y μ).val : ℤ) + (a μ : ℤ) : ℤ) : ZMod (side N L 0 μ)) = pt y a μ := by
    intro a μ
    rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
    rfl
  refine dist_place_le (pt y b) (pt y b') (e b) (e b') hn fun μ ↦ ?_
  have e2 : ((((y μ).val : ℤ) + (b μ : ℤ) : ℤ) : ℝ) / (scale L 0 : ℝ) -
      ((((y μ).val : ℤ) + (b' μ : ℤ) : ℤ) : ℝ) / (scale L 0 : ℝ) = (b μ : ℝ) - b' μ := by
    rw [scale_zero, Nat.cast_one, div_one, div_one, Int.cast_add, Int.cast_add, Int.cast_natCast,
      Int.cast_natCast, Int.cast_natCast]
    ring
  exact (congrArg abs e2).trans_le (h μ)

/-- The coarse site in whose block a cell of a tower of one step sits. -/
def blockAt (a : SiteCell N L 1) : Site4D (side N L 0) :=
  coarseOf (L 0) (siteOf (j := 0) (kindEquiv a))

theorem dist_blockAt_le (a : SiteCell N L 1) : dist a.pos (place N L 0 (blockAt a)) ≤ 3 := by
  rcases cell_cases a with ⟨z, rfl⟩ | ⟨e, rfl⟩
  · exact dist_near_le (nearBlock_own (L 0) z)
  · exact dist_near_le (nearBlock_own (L 0) e.1)

/-- THE FINE SITES OF A SMALL WINDOW round the block of a cell are near the cell. -/
theorem dist_site_le {a : SiteCell N L 1} {y₀ : Site4D (side N L 0)} {b₀ b : Pt}
    (ha : blockAt a = pt y₀ b₀) {n : ℝ} (hn : 0 ≤ n) (h : ∀ μ, |(b μ : ℝ) - b₀ μ| ≤ n)
    {z : Site4D (side N L (0 + 1))} (hz : NearBlock (L 0) (pt y₀ b) z) :
    dist (place N L (0 + 1) z) a.pos ≤ n + 6 := by
  have h1 := dist_near_le hz
  have h2 := dist_pt_le y₀ hn h
  have h3 := dist_blockAt_le a
  rw [ha, dist_comm] at h3
  have h4 := dist_triangle4 (place N L (0 + 1) z) (place N L 0 (pt y₀ b)) (place N L 0 (pt y₀ b₀))
    a.pos
  linarith only [h1, h2, h3, h4]

/-- THE COARSE SITES OF A SMALL WINDOW round the block of a cell are near the cell. -/
theorem dist_coarse_le {a : SiteCell N L 1} {y₀ : Site4D (side N L 0)} {b₀ b : Pt}
    (ha : blockAt a = pt y₀ b₀) {n : ℝ} (hn : 0 ≤ n) (h : ∀ μ, |(b μ : ℝ) - b₀ μ| ≤ n) :
    dist a.pos (place N L 0 (pt y₀ b)) ≤ n + 3 := by
  have h2 := dist_pt_le y₀ hn fun μ ↦ (abs_sub_comm _ _).trans_le (h μ)
  have h3 := dist_blockAt_le a
  rw [ha] at h3
  have h4 := dist_triangle a.pos (place N L 0 (pt y₀ b₀)) (place N L 0 (pt y₀ b))
  linarith only [h2, h3, h4]

end Places

/-! ## 2. The geometry of a tower of one step -/

section Geometry

variable {N : Fin 4 → ℕ} {L R : ℕ → ℕ} {w : ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]
  {A B : Finset (Site4D (side N L 0))} {a c : SiteCell N L 1}

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
theorem step_eq (c : SiteCell N L 1) : c.step = 0 := Nat.lt_one_iff.mp c.lt

omit [∀ μ, NeZero (N μ)] in
/-- The spacing of the first step is `w` coarse spacings for radii of `w` blocks. -/
theorem spacing_radii (hR : R 0 = w * L 0) : spacing L R 0 = w := by
  have h : (0 : ℝ) < L 0 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  rw [spacing_first, hR, Nat.cast_mul]
  exact mul_div_cancel_right₀ _ h.ne'

/-- The surroundings of a ball are all cells within three spacings. -/
theorem mem_zone_one (hR : R 0 = w * L 0) :
    a ∈ (siteTower R A B 2 3 : Cells (SiteCell N L 1)).zone c ↔ dist a c ≤ 3 * w := by
  have e : ((3 : ℕ) : ℝ) * spacing L R c.step = 3 * w := by
    rw [step_eq c, spacing_radii hR, Nat.cast_ofNat]
  rw [mem_zone]
  change c.step ≤ a.step ∧ dist a c ≤ ((3 : ℕ) : ℝ) * spacing L R c.step ↔ _
  rw [e, step_eq c, step_eq a]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_rfl, h⟩⟩

/-- A ball is all cells within two spacings. -/
theorem mem_ball_one (hR : R 0 = w * L 0) :
    a ∈ (siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c ↔ dist a c ≤ 2 * w := by
  have e : ((2 : ℕ) : ℝ) * spacing L R c.step = 2 * w := by
    rw [step_eq c, spacing_radii hR, Nat.cast_ofNat]
  rw [mem_ball]
  change a.step = c.step ∧ dist a c ≤ ((2 : ℕ) : ℝ) * spacing L R c.step ↔ _
  rw [e, step_eq c, step_eq a]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

theorem ball_subset_zone (hR : R 0 = w * L 0) :
    (siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c ⊆
      (siteTower R A B 2 3 : Cells (SiteCell N L 1)).zone c := fun a ha ↦ by
  have h1 := (mem_ball_one hR).mp ha
  have h2 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  exact (mem_zone_one hR).mpr (by linarith only [h1, h2])

omit [∀ μ, NeZero (N μ)] in
/-- A good cell is farther than four spacings from both sets. -/
theorem good_far (hR : R 0 = w * L 0) (h : Good (siteTower R A B 2 3) c) :
    4 * (w : ℝ) < Metric.infDist c.pos (place N L 0 '' (B : Set (Site4D (side N L 0)))) ∧
      4 * (w : ℝ) < Metric.infDist c.pos (place N L 0 '' (A : Set (Site4D (side N L 0)))) := by
  have e : ((3 : ℕ) : ℝ) * spacing L R 0 + ((1 : ℕ) : ℝ) * spacing L R 0 =
      4 * w := by
    rw [spacing_radii hR, Nat.cast_ofNat, Nat.cast_one]
    ring
  have h1 : ((3 : ℕ) : ℝ) * spacing L R c.step +
      ((1 : ℕ) : ℝ) * spacing L R 0 <
        Metric.infDist c.pos (place N L 0 '' (B : Set (Site4D (side N L 0)))) := h.1
  have h2 : ((3 : ℕ) : ℝ) * spacing L R 0 +
      ((1 : ℕ) : ℝ) * spacing L R 0 <
        Metric.infDist c.pos (place N L 0 '' (A : Set (Site4D (side N L 0)))) := h.2 (step_eq c)
  rw [step_eq c, e] at h1
  rw [e] at h2
  exact ⟨h1, h2⟩

omit [∀ μ, NeZero (N μ)] in
/-- A coarse site within four spacings of a good cell lies in neither set. -/
theorem notMem_of_near (hR : R 0 = w * L 0) (h : Good (siteTower R A B 2 3) c)
    {y : Site4D (side N L 0)} (hy : dist c.pos (place N L 0 y) ≤ 4 * w) : y ∉ A ∧ y ∉ B := by
  obtain ⟨h1, h2⟩ := good_far hR h
  constructor
  · intro hA
    have h3 := Metric.infDist_le_dist_of_mem (x := c.pos)
      (Set.mem_image_of_mem (place N L 0) (Finset.mem_coe.mpr hA))
    linarith only [h2, h3, hy]
  · intro hB
    have h3 := Metric.infDist_le_dist_of_mem (x := c.pos)
      (Set.mem_image_of_mem (place N L 0) (Finset.mem_coe.mpr hB))
    linarith only [h1, h3, hy]

/-- The corner of a window of `4 n` coarse sites a side with the block of the cell `a` at the place
`2 n` along every axis. -/
def cornerAt (n : ℕ) (a : SiteCell N L 1) : Site4D (side N L 0) :=
  fun μ ↦ blockAt a μ - ((2 * n : ℕ) : ZMod (side N L 0 μ))

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
theorem pt_cornerAt (n : ℕ) (a : SiteCell N L 1) :
    pt (cornerAt n a) (fun _ ↦ 2 * n) = blockAt a := funext fun _ ↦ sub_add_cancel _ _

/-- **THE VARIABLES OF A SMALL WINDOW ROUND A CELL OF THE BALL LIE IN THE SURROUNDINGS OF THE
BALL**: the fine sites near the coarse places up to `4 n + 1` of the window. -/
theorem site_mem_zone (hR : R 0 = w * L 0) {n : ℕ} (hw : 2 * n + 8 ≤ w)
    (ha : a ∈ (siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c) {b : Pt}
    (hb : ∀ μ, b μ ≤ 4 * n + 1) {z : Site4D (side N L (0 + 1))}
    (hz : NearBlock (L 0) (pt (cornerAt n a) b) z) :
    dist (place N L (0 + 1) z) c.pos + 1 ≤ 3 * w := by
  have h1 : ∀ μ, |(b μ : ℝ) - (((fun _ ↦ 2 * n : Pt) μ : ℕ) : ℝ)| ≤ 2 * n + 1 := fun μ ↦ by
    have h2 : (b μ : ℝ) ≤ 4 * n + 1 := by exact_mod_cast hb μ
    have h3 : (0 : ℝ) ≤ b μ := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    change |(b μ : ℝ) - ((2 * n : ℕ) : ℝ)| ≤ 2 * n + 1
    rw [Nat.cast_mul, Nat.cast_ofNat, abs_le]
    constructor <;> linarith only [h2, h3, h4]
  have h5 := dist_site_le (pt_cornerAt n a).symm (by positivity) h1 hz
  have h6 : dist a.pos c.pos ≤ 2 * w := (mem_ball_one hR).mp ha
  have h7 := dist_triangle (place N L (0 + 1) z) a.pos c.pos
  have h8 : (2 * (n : ℝ) + 8) ≤ w := by exact_mod_cast hw
  linarith only [h5, h6, h7, h8]

/-- **THE COARSE SITES OF A SMALL WINDOW ROUND A CELL OF THE BALL OF A GOOD CELL LIE IN NEITHER
SET.** -/
theorem coarse_notMem (hR : R 0 = w * L 0) {n : ℕ} (hw : 2 * n + 8 ≤ w)
    (hc : Good (siteTower R A B 2 3) c)
    (ha : a ∈ (siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c) {b : Pt}
    (hb : ∀ μ, b μ ≤ 4 * n + 1) :
    pt (cornerAt n a) b ∉ A ∧ pt (cornerAt n a) b ∉ B := by
  have h1 : ∀ μ, |(b μ : ℝ) - (((fun _ ↦ 2 * n : Pt) μ : ℕ) : ℝ)| ≤ 2 * n + 1 := fun μ ↦ by
    have h2 : (b μ : ℝ) ≤ 4 * n + 1 := by exact_mod_cast hb μ
    have h3 : (0 : ℝ) ≤ b μ := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    change |(b μ : ℝ) - ((2 * n : ℕ) : ℝ)| ≤ 2 * n + 1
    rw [Nat.cast_mul, Nat.cast_ofNat, abs_le]
    constructor <;> linarith only [h2, h3, h4]
  have h5 := dist_coarse_le (pt_cornerAt n a).symm (by positivity) h1
  have h6 : dist a.pos c.pos ≤ 2 * w := (mem_ball_one hR).mp ha
  have h7 := dist_triangle c.pos a.pos (place N L 0 (pt (cornerAt n a) b))
  have h8 : (2 * (n : ℝ) + 8) ≤ w := by exact_mod_cast hw
  rw [dist_comm c.pos a.pos] at h7
  exact notMem_of_near hR hc (by linarith only [h5, h6, h7, h8])

end Geometry

/-! ## 3. Elements near a reference lie in the box of the chart round it -/

section Boxes

theorem eq_one_of_quat {u : SU2Group} (h : quat u = 1) : u = 1 := by
  have h1 := two_mul_dist_sq u 1
  rw [h, quat_one, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at h1
  have h2 : mat u - mat 1 = 0 := frobNorm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1.symm)
  exact Subtype.ext (Subtype.ext (sub_eq_zero.mp h2))

/-- **AN ELEMENT OF SU(2) NEAR THE UNIT IS A VALUE OF THE EXPONENTIAL CHART**, within a fixed
distance. -/
theorem exists_chart_radius : ∃ δ : ℝ, 0 < δ ∧ ∀ v : SU2Group, ‖quat v - 1‖ < δ →
    v ∈ expBall su2Subgroup isClosed_su2Subgroup
      (haarChartRadius su2Subgroup isClosed_su2Subgroup) := by
  obtain ⟨O, hO⟩ : ∃ O : Set SU2Group, O = expBall su2Subgroup isClosed_su2Subgroup
      (haarChartRadius su2Subgroup isClosed_su2Subgroup) := ⟨_, rfl⟩
  have ho : IsOpen O := by
    rw [hO]
    exact isOpen_expBall su2Subgroup isClosed_su2Subgroup le_rfl
  have h1 : (1 : SU2Group) ∈ O := by
    rw [hO, ← expEucl_image_ball]
    exact ⟨0, Metric.mem_ball_self (haarChartRadius_pos su2Subgroup isClosed_su2Subgroup),
      expEucl_zero su2Subgroup isClosed_su2Subgroup⟩
  rw [← hO]
  have hK : IsCompact Oᶜ := ho.isClosed_compl.isCompact
  have hf : Continuous fun v : SU2Group ↦ ‖quat v - 1‖ :=
    (continuous_quat.sub continuous_const).norm
  by_cases hne : Oᶜ.Nonempty
  · obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
    refine ⟨‖quat u - 1‖, norm_pos_iff.mpr fun h ↦ hu ?_, fun v hv ↦ ?_⟩
    · rw [eq_one_of_quat (sub_eq_zero.mp h)]
      exact h1
    · by_contra hc
      exact absurd hv (not_lt.mpr (isMinOn_iff.mp hmin v hc))
  · exact ⟨1, one_pos, fun v _ ↦ by_contra fun h ↦ hne ⟨v, h⟩⟩

theorem norm_quat_mul_inv_sub_one (u p : SU2Group) :
    ‖quat (u * p⁻¹) - 1‖ = ‖quat u - quat p‖ := by
  have h1 : quat (u * p⁻¹) - 1 = (quat u - quat p) * quat p⁻¹ := by
    rw [sub_mul, ← quat_mul, ← quat_mul, mul_inv_cancel, quat_one]
  rw [h1, norm_mul, norm_quat, mul_one]

/-- **AN ELEMENT WITHIN `ε` OF A REFERENCE LIES IN THE BOX OF THE HALF SIDE `3 ε` ROUND IT.** -/
theorem mem_expBoxAt_of_near {δ ε ρ : ℝ} (hδ : ∀ v : SU2Group, ‖quat v - 1‖ < δ →
    v ∈ expBall su2Subgroup isClosed_su2Subgroup
      (haarChartRadius su2Subgroup isClosed_su2Subgroup)) (hε : ε < δ) (hρ : 3 * ε ≤ ρ)
    {u p : SU2Group} (h : ‖quat u - quat p‖ ≤ ε) :
    u ∈ expBoxAt su2Subgroup isClosed_su2Subgroup ρ p := by
  have h1 : ‖quat (u * p⁻¹) - 1‖ ≤ ε := (norm_quat_mul_inv_sub_one u p).trans_le h
  have h2 := hδ _ (h1.trans_lt hε)
  rw [← expEucl_image_ball] at h2
  obtain ⟨x, hx, hxu⟩ := h2
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans h
  have hx1 : ‖x‖ ≤ 1 / 10 := (mem_ball_zero_iff.mp hx).le.trans
    (haarChartRadius_le_tenth su2Subgroup isClosed_su2Subgroup)
  have h3 := sq_dist_chartE_ge hx1 (y := 0) (by rw [norm_zero]; norm_num)
  have e1 : chartE x = u * p⁻¹ := hxu
  rw [chartE_zero, quat_one, sub_zero, e1] at h3
  have h4 : ‖x‖ ≤ 3 * ε := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) ε0)
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h6 : 0 ≤ ε ^ 2 := sq_nonneg ε
    have e2 : (3 * ε) ^ 2 = 9 * ε ^ 2 := by ring
    rw [e2]
    linarith only [h3, h5, h6]
  rw [mem_expBoxAt]
  refine ⟨fun i ↦ x i, fun i ↦ ?_, ?_⟩
  · have h5 : |x i| ≤ ‖x‖ := by
      have h6 := PiLp.norm_apply_le x i
      rwa [Real.norm_eq_abs] at h6
    exact abs_le.mp (h5.trans (h4.trans hρ))
  · exact e1

end Boxes

/-! ## 4. A cell near the reference lies in its box -/

section NearBox

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
/-- A fine site is near the coarse sites at all its seats. -/
theorem near_coarseAt (z : Site4D (side N L (0 + 1))) (o : Seat) :
    NearBlock (L 0) (coarseAt 0 z o : Site4D (side N L 0)) z :=
  ⟨o, fun _ ↦ (sub_add_cancel _ _).symm⟩

/-- **A CELL WHOSE VARIABLES ARE NEAR THOSE OF THE REFERENCE LIES IN THE BOX ROUND ITS VALUE.** -/
theorem mem_cellBox_of_nearRef (h4 : ∀ μ, 4 ≤ side N L 0 μ) {δ ε : ℝ} {ρ : ℕ → ℝ}
    (hδ : ∀ v : SU2Group, ‖quat v - 1‖ < δ → v ∈ expBall su2Subgroup isClosed_su2Subgroup
      (haarChartRadius su2Subgroup isClosed_su2Subgroup)) (hε : ε < δ) (hρ : 3 * ε ≤ ρ 0)
    {y p : StepCell (side N L 1) (side N L 0) → SU2Group} {a : SiteCell N L 1}
    (h : NearRef (L 0) (blockAt a) ε y p) :
    cellsFrom y a ∈ cellBox isClosed_su2Subgroup ρ a (cellsFrom p a) := by
  rcases cell_cases a with ⟨z, rfl⟩ | ⟨e, rfl⟩
  · change cellsFrom y (siteAt z) ∈ Set.univ.pi fun o ↦
      expBoxAt su2Subgroup isClosed_su2Subgroup (ρ 0) (cellsFrom p (siteAt z) o)
    refine Set.mem_univ_pi.mpr fun o ↦ mem_expBoxAt_of_near hδ hε hρ ?_
    exact h.2 (coarseAt 0 z o) z (nearBlock_own (L 0) z) (near_coarseAt z o)
  · have he : e ∈ cubeLinks (L 0) (coarseOf (L 0) e.1 : Site4D (side N L 0)) :=
      own_link (Nat.pos_of_ne_zero (NeZero.ne _)) (fun μ ↦ side_succ N L 0 μ) h4 e
    change cellsFrom y (linkAt e) ∈ (fun (u : SU2Group) (_ : Seat) ↦ u) ''
      expBoxAt su2Subgroup isClosed_su2Subgroup (ρ 0) (cellsFrom p (linkAt e) fun _ ↦ 1)
    exact ⟨y (Sum.inl e), mem_expBoxAt_of_near hδ hε hρ (h.1 e he), rfl⟩

end NearBox

/-! ## 5. A reference for all coarse fields that agree off one set -/

section Least

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- A coarse field has plaquettes of at most `t` off two sets: wherever the links of the plaquette
start in neither. -/
def SmallOff (A B : Finset (Site4D Nc)) (W : Link4D Nc → SU2Group) (t : ℝ) : Prop :=
  ∀ y κ i, (y ∉ A ∧ y ∉ B) → (shiftSite4D y κ ∉ A ∧ shiftSite4D y κ ∉ B) →
    (shiftSite4D y i ∉ A ∧ shiftSite4D y i ∉ B) → cell quatHom W y κ i ≤ t

/-- A pair, written as one point, that saves nothing in every window whose coarse sites lie in
neither of two sets, and whose own frames are the unit. -/
def LeastOff (α₁ α₂ : ℝ) (L : ℕ) (A B : Finset (Site4D Nc)) (W : Link4D Nc → SU2Group)
    (p : StepCell Nf Nc → SU2Group) : Prop :=
  (∀ (y₀ : Site4D Nc) (m : ℕ) (δ : ℝ), (∀ μ, m + 4 ≤ Nc μ) → 0 ≤ δ →
    (∀ c ∈ Win 1 m, pt y₀ c ∉ A ∧ pt y₀ c ∉ B) →
      CannotSave α₁ α₂ L y₀ m δ (fieldOf p) (framesOf p) W) ∧ ∀ z, ownFrame L p z = 1

omit [∀ μ, NeZero (Nc μ)] in
/-- The energy of a coarse site reads the coarse field at the links from this site. -/
theorem siteEnergy_coarse_congr (α₁ α₂ : ℝ) (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) {W W' : Link4D Nc → SU2Group} {y : Site4D Nc}
    (h : ∀ ν, W (y, ν) = W' (y, ν)) :
    siteEnergy α₁ α₂ L U r W y = siteEnergy α₁ α₂ L U r W' y := by
  have e : siteNoise L U r W y = siteNoise L U r W' y := by
    unfold siteNoise
    exact Finset.sum_congr rfl fun ν _ ↦ by rw [h ν]
  unfold siteEnergy
  rw [e]

/-- **ONE REFERENCE SERVES ALL COARSE FIELDS THAT AGREE OFF ONE SET**: the least pair over one of
them saves nothing over any other, in the windows off the set. -/
theorem exists_leastOff (α₁ α₂ : ℝ) {L : ℕ} (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (A B : Finset (Site4D Nc)) (W : Link4D Nc → SU2Group) :
    ∃ p : StepCell Nf Nc → SU2Group, ∀ W' : Link4D Nc → SU2Group,
      (∀ ℓ : Link4D Nc, ℓ.1 ∉ B → W' ℓ = W ℓ) → LeastOff α₁ α₂ L A B W' p := by
  obtain ⟨p, hp, hp'⟩ := exists_least_pair α₁ α₂ hL hNf W
  refine ⟨p, fun W' hW ↦ ⟨fun y₀ m δ hm hδ hc ↦ ?_, hp'⟩⟩
  have e : ∀ (U : Link4D Nf → SU2Group) (r : Site4D Nc × Site4D Nf → SU2Group),
      ∑ c ∈ Win 1 m, siteEnergy α₁ α₂ L U r W' (pt y₀ c) =
        ∑ c ∈ Win 1 m, siteEnergy α₁ α₂ L U r W (pt y₀ c) := fun U r ↦
    Finset.sum_congr rfl fun c hcm ↦ siteEnergy_coarse_congr α₁ α₂ L U r fun ν ↦
      hW (pt y₀ c, ν) (hc c hcm).2
  intro U' r' h1 h2
  rw [e, e]
  exact hp y₀ m δ hm hδ U' r' h1 h2

omit [∀ μ, NeZero (Nc μ)] in
theorem isClosed_nearRef (L : ℕ) (y : Site4D Nc) (ε : ℝ) (p : StepCell Nf Nc → SU2Group) :
    IsClosed {x : StepCell Nf Nc → SU2Group | NearRef L y ε x p} := by
  have hc : ∀ i : StepCell Nf Nc, IsClosed {x : StepCell Nf Nc → SU2Group |
      ‖quat (x i) - quat (p i)‖ ≤ ε} := fun i ↦
    isClosed_le ((continuous_quat.comp (continuous_apply i)).sub continuous_const).norm
      continuous_const
  have e : {x : StepCell Nf Nc → SU2Group | NearRef L y ε x p} =
      (⋂ l, ⋂ (_ : l ∈ cubeLinks L y), {x : StepCell Nf Nc → SU2Group |
        ‖quat (x (Sum.inl l)) - quat (p (Sum.inl l))‖ ≤ ε}) ∩
      ⋂ y', ⋂ z, ⋂ (_ : NearBlock L y z), ⋂ (_ : NearBlock L y' z),
        {x : StepCell Nf Nc → SU2Group |
          ‖quat (x (Sum.inr (y', z))) - quat (p (Sum.inr (y', z)))‖ ≤ ε} :=
    Set.ext fun x ↦ ⟨fun h ↦ ⟨Set.mem_iInter.mpr fun l ↦ Set.mem_iInter.mpr fun hl ↦ h.1 l hl,
      Set.mem_iInter.mpr fun y' ↦ Set.mem_iInter.mpr fun z ↦ Set.mem_iInter.mpr fun h1 ↦
        Set.mem_iInter.mpr fun h2 ↦ h.2 y' z h1 h2⟩,
      fun h ↦ ⟨fun l hl ↦ Set.mem_iInter.mp (Set.mem_iInter.mp h.1 l) hl, fun y' z h1 h2 ↦
        Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp h.2 y') z)
          h1) h2⟩⟩
  rw [e]
  exact (isClosed_iInter fun l ↦ isClosed_iInter fun _ ↦ hc _).inter
    (isClosed_iInter fun y' ↦ isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ hc _)

/-- The event that some coarse place of a window is not near the reference is measurable. -/
theorem measurableSet_off_reference (L : ℕ) (y₀ : Site4D Nc) (S : Finset Pt) (ε : ℝ)
    (p : StepCell Nf Nc → SU2Group) : MeasurableSet {x : StepCell Nf Nc → SU2Group |
      ¬ ∀ c ∈ S, NearRef L (pt y₀ c) ε x p} := by
  have h : IsClosed {x : StepCell Nf Nc → SU2Group | ∀ c ∈ S, NearRef L (pt y₀ c) ε x p} := by
    have e : {x : StepCell Nf Nc → SU2Group | ∀ c ∈ S, NearRef L (pt y₀ c) ε x p} =
        ⋂ c, ⋂ (_ : c ∈ S), {x : StepCell Nf Nc → SU2Group | NearRef L (pt y₀ c) ε x p} :=
      Set.ext fun x ↦ ⟨fun h ↦ Set.mem_iInter.mpr fun c ↦ Set.mem_iInter.mpr fun hc ↦ h c hc,
        fun h c hc ↦ Set.mem_iInter.mp (Set.mem_iInter.mp h c) hc⟩
    rw [e]
    exact isClosed_iInter fun c ↦ isClosed_iInter fun _ ↦ isClosed_nearRef L (pt y₀ c) ε p
  exact h.measurableSet.compl

end Least

/-! ## 6. Boxes are measurable -/

section Measurable

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ}

theorem isCompact_expBoxAt (ρ : ℝ) (p : SU2Group) :
    IsCompact (expBoxAt su2Subgroup isClosed_su2Subgroup ρ p) :=
  ((isCompact_box _ _).image (continuous_expAt su2Subgroup isClosed_su2Subgroup)).image
    (continuous_mul_const p)

theorem isCompact_cellBox (ρ : ℕ → ℝ) (a : SiteCell N L 1) (p : Seat → SU2Group) :
    IsCompact (cellBox isClosed_su2Subgroup ρ a p) := by
  rcases cell_cases a with ⟨z, rfl⟩ | ⟨e, rfl⟩
  · exact isCompact_univ_pi fun o ↦ isCompact_expBoxAt (ρ 0) (p o)
  · exact (isCompact_expBoxAt (ρ 0) (p fun _ ↦ 1)).image (continuous_pi fun _ ↦ continuous_id)

theorem measurableSet_off_box (ρ : ℕ → ℝ) (a : SiteCell N L 1) (p : Seat → SU2Group) :
    MeasurableSet {X : SiteCell N L 1 → Seat → SU2Group |
      X a ∉ cellBox isClosed_su2Subgroup ρ a p} :=
  ((isCompact_cellBox ρ a p).isClosed.measurableSet.preimage (measurable_pi_apply a)).compl

end Measurable

/-! ## 7. One cell of the ball of a good cell is rarely off its box -/

section OneCell

variable {N : Fin 4 → ℕ} {L R : ℕ → ℕ} {w : ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]
  {A B : Finset (Site4D (side N L 0))} {b c : SiteCell N L 1}

/-- A cell of a set of cells reads the variables of the set. -/
theorem cellsFrom_update {Z : Finset (SiteCell N L 1)} (hb : b ∈ Z)
    (x' y : StepCell (side N L 1) (side N L 0) → SU2Group) :
    cellsFrom (updateFinset x' (stepSet Z) fun i ↦ y i) b = cellsFrom y b := by
  rcases cell_cases b with ⟨z, rfl⟩ | ⟨e, rfl⟩
  · funext o
    change updateFinset x' (stepSet Z) (fun i ↦ y i) (Sum.inr (coarseAt 0 z o, z)) =
      y (Sum.inr (coarseAt 0 z o, z))
    exact update_on (mem_stepSet_frame.mpr fun _ ↦ hb)
  · funext _
    change updateFinset x' (stepSet Z) (fun i ↦ y i) (Sum.inl e) = y (Sum.inl e)
    exact update_on (mem_stepSet_link.mpr hb)

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
theorem win_up_le {n : ℕ} {d : Pt} (hd : d ∈ Win 1 (4 * n)) (κ : Fin 4) :
    pt (cornerAt n b) (Function.update d κ (d κ + 1)) =
        shiftSite4D (pt (cornerAt n b) d) κ ∧
      ∀ μ, Function.update d κ (d κ + 1) μ ≤ 4 * n + 1 := by
  refine ⟨(FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D.shift_pt
    _ _ _).symm, fun μ ↦ ?_⟩
  have h := fun μ ↦ (mem_win.mp hd μ).2
  by_cases hμ : μ = κ
  · subst hμ
    rw [Function.update_self]
    exact Nat.add_le_add_right (h μ) 1
  · rw [Function.update_of_ne hμ]
    exact (h μ).trans (Nat.le_succ _)

/-- The plaquettes of a coarse field that is clean off the two sets are small in the small window
round every cell of the ball of a good cell. -/
theorem small_window (hR : R 0 = w * L 0) {n : ℕ} (hw : 2 * n + 8 ≤ w)
    (hc : Good (siteTower R A B 2 3) c)
    (hb : b ∈ (siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c)
    {W : Link4D (side N L 0) → SU2Group} {t : ℝ} (hW : SmallOff A B W t) {d : Pt}
    (hd : d ∈ Win 1 (4 * n)) (κ i : Fin 4) : cell quatHom W (pt (cornerAt n b) d) κ i ≤ t := by
  have h1 := coarse_notMem hR hw hc hb fun μ ↦ ((mem_win.mp hd μ).2).trans (Nat.le_succ _)
  have h2 : ∀ ν : Fin 4, shiftSite4D (pt (cornerAt n b) d) ν ∉ A ∧
      shiftSite4D (pt (cornerAt n b) d) ν ∉ B := fun ν ↦ by
    obtain ⟨e, h3⟩ := win_up_le (b := b) hd ν
    rw [← e]
    exact coarse_notMem hR hw hc hb h3
  exact hW _ κ i h1 (h2 κ) (h2 i)

/-- The inner variables of the small window round a cell of the ball belong to the surroundings of
the ball. -/
theorem inner_subset (hR : R 0 = w * L 0) {n : ℕ} (hw : 2 * n + 8 ≤ w)
    (hb : b ∈ (siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c) :
    innerCells (side N L 1) (L 0) (cornerAt n b) (4 * n) ⊆
      stepSet ((siteTower R A B 2 3 : Cells (SiteCell N L 1)).zone c) := by
  intro i hi
  have h0 := mem_innerCells.mp hi
  have h5 : ∀ d ∈ Win 2 (4 * n - 1), ∀ μ, d μ ≤ 4 * n + 1 := fun d hd μ ↦ by
    have h6 := (mem_win.mp hd μ).2
    omega
  rcases i with e | p
  · obtain ⟨d, hd, h1⟩ := h0
    refine mem_stepSet_link.mpr ((mem_zone_one hR).mpr ?_)
    have h2 : NearBlock (L 0) (pt (cornerAt n b) d) e.1 := by
      rw [← h1]
      exact nearBlock_own (L 0) e.1
    have h3 := site_mem_zone hR hw hb (h5 d hd) h2
    change dist (place N L (0 + 1) e.1) c.pos ≤ 3 * w
    linarith only [h3]
  · obtain ⟨d, hd, h1⟩ := h0
    refine mem_stepSet_frame.mpr fun h2 ↦ (mem_zone_one hR).mpr ?_
    rw [h1] at h2
    have h3 := site_mem_zone hR hw hb (h5 d hd) h2
    change dist (place N L (0 + 1) p.2) c.pos ≤ 3 * w
    linarith only [h3]

/-- What the turns of the inner fine sites touch belongs to the surroundings of the ball. -/
theorem touched_mem (hR : R 0 = w * L 0) {n : ℕ} (hw : 2 * n + 8 ≤ w)
    (hb : b ∈ (siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c) {z : Site4D (side N L 1)}
    (hz : z ∈ innerSites (side N L 1) (L 0) (cornerAt n b) (4 * n))
    {i : StepCell (side N L 1) (side N L 0)} (hi : TouchedBy z i) :
    i ∈ stepSet ((siteTower R A B 2 3 : Cells (SiteCell N L 1)).zone c) := by
  obtain ⟨d, hd, h1⟩ := mem_innerSites.mp hz
  have h2 : NearBlock (L 0) (pt (cornerAt n b) d) z := by
    rw [← h1]
    exact nearBlock_own (L 0) z
  have h5 : ∀ μ, d μ ≤ 4 * n + 1 := fun μ ↦ by
    have h6 := (mem_win.mp hd μ).2
    omega
  have h3 : dist (place N L (0 + 1) z) c.pos + 1 ≤ 3 * w := site_mem_zone hR hw hb h5 h2
  rcases i with e | p
  · refine mem_stepSet_link.mpr ((mem_zone_one hR).mpr ?_)
    change dist (place N L (0 + 1) e.1) c.pos ≤ 3 * w
    rcases hi with h | h
    · rw [h]
      linarith only [h3]
    · have h7 : dist (place N L (0 + 1) z) (place N L (0 + 1) e.1) ≤
          1 / (scale L (0 + 1) : ℝ) := by
        rw [← h]
        exact dist_shift_le (N := N) (L := L) (j := 0 + 1) e.1 e.2
      have h8 : 1 / (scale L (0 + 1) : ℝ) ≤ 1 := by
        rw [one_div]
        exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr
          (NeZero.ne _)))
      have h9 := dist_triangle_left (place N L (0 + 1) e.1) c.pos (place N L (0 + 1) z)
      linarith only [h3, h7, h8, h9]
  · refine mem_stepSet_frame.mpr fun _ ↦ (mem_zone_one hR).mpr ?_
    change dist (place N L (0 + 1) p.2) c.pos ≤ 3 * w
    have h : p.2 = z := hi
    rw [h]
    linarith only [h3]

end OneCell

section Chance

/-- **ONE CELL OF THE BALL OF A GOOD CELL IS RARELY OFF ITS BOX, AT EVERY OUTSIDE.** One framed
block step of the side `L 0 = 2 ^ J` over Wilson's weight in SU(2), with the coupling `κ` between
`L ^ 106` and `exp L`, over a coarse field `W` whose plaquettes off the two sets `A` and `B` are at
most `1 / L ^ 44`. The boxes have half sides of at least `3 / L ^ 33` round the values of a pair
that saves nothing in the windows off the two sets. -/
theorem chance_off_box {α₁ α₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) :
    ∃ J₀ : ℕ, ∀ (J : ℕ) (N : Fin 4 → ℕ) (L R : ℕ → ℕ) (w : ℕ) [∀ μ, NeZero (N μ)]
      [∀ i, NeZero (L i)] (A B : Finset (Site4D (side N L 0))) (κ : ℝ) (m a : ℕ → ℝ)
      (ψ : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → SU2Group) → ℝ≥0∞) (R₀ : ℝ≥0∞)
      (ρ : ℕ → ℝ) (W : Link4D (side N L 0) → SU2Group)
      (p : StepCell (side N L 1) (side N L 0) → SU2Group),
      J₀ ≤ J → (∀ i, L i = 2 ^ J) → R 0 = w * L 0 → 2 * 2 ^ J + 8 ≤ w →
      (∀ μ, 4 * 2 ^ J + 4 ≤ side N L 0 μ) → m 0 = α₂ * κ / (2 * (L 0 : ℝ) ^ 2) →
      a 0 = α₁ * κ / 4 → (∀ j z, TurnWeight (ψ j z)) → R₀ ≠ ∞ →
      (∀ z t, ψ 0 z t = R₀ * pull κ (t fun _ ↦ 1)) → (L 0 : ℝ) ^ 106 ≤ κ →
      κ ≤ Real.exp (L 0) → 3 * (L 0 : ℝ)⁻¹ ^ 33 ≤ ρ 0 → SmallOff A B W ((L 0 : ℝ)⁻¹ ^ 44) →
      LeastOff α₁ α₂ (L 0) A B W p →
      ∀ c : SiteCell N L 1, Good (siteTower R A B 2 3) c →
        ∀ b ∈ (siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c,
          ∀ x : SiteCell N L 1 → Seat → SU2Group,
        (∫⋯∫⁻_(siteTower R A B 2 3 : Cells (SiteCell N L 1)).zone c,
          {X : SiteCell N L 1 → Seat → SU2Group |
            X b ∉ cellBox isClosed_su2Subgroup ρ b (cellsFrom p b)}.indicator
              (siteWeight χ κ m a W) ∂cellLaw ψ) x ≤
          ENNReal.ofReal (Real.exp (-(L 0 : ℝ))) *
            (∫⋯∫⁻_(siteTower R A B 2 3 : Cells (SiteCell N L 1)).zone c,
              siteWeight χ κ m a W ∂cellLaw ψ) x := by
  obtain ⟨J₁, hJ₁⟩ := chance_far_in_powers a₁ a₂ 2
  obtain ⟨δ, δ0, hδ⟩ := exists_chart_radius
  obtain ⟨J₂, hJ₂⟩ := exists_doublings (1 / δ + 1) 0
  refine ⟨max (max J₁ J₂) 2, ?_⟩
  intro J N L R w _ _ A B κ m a ψ R₀ ρ W p hJ hL hR hw hN hm ha hψ h1 hR₀ hκ hκ' hρ hW hp
    c hc b hb x
  have j1 : J₁ ≤ J := (le_max_left J₁ J₂).trans ((le_max_left _ 2).trans hJ)
  have j2 : J₂ ≤ J := (le_max_right J₁ J₂).trans ((le_max_left _ 2).trans hJ)
  have j3 : 2 ≤ J := (le_max_right _ 2).trans hJ
  have hbig := hJ₂ J j2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ J := ⟨_, rfl⟩
  have hL0 : L 0 = n := (hL 0).trans hn.symm
  have n4 : 4 ≤ n := by
    rw [hn]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) j3
  have n4' : (4 : ℝ) ≤ n := by exact_mod_cast n4
  have n0 : (0 : ℝ) < n := by linarith only [n4']
  rw [pow_zero, mul_one, ← hn] at hbig
  -- the radius of the chance is below that of the chart
  have hε : (n : ℝ)⁻¹ ^ 33 < δ := by
    have e1 : (n : ℝ)⁻¹ ^ 33 ≤ (n : ℝ)⁻¹ := pow_le_of_le_one (inv_nonneg.mpr n0.le)
      (inv_le_one_of_one_le₀ (by linarith only [n4'])) (by norm_num)
    have e2 : (n : ℝ)⁻¹ < δ := by
      rw [inv_lt_comm₀ n0 δ0, ← one_div]
      linarith only [hbig]
    exact e1.trans_lt e2
  rw [hL0] at hm hκ hκ' hρ hW ⊢
  -- the window round the block of the cell
  have hw' : 2 * n + 8 ≤ w := by
    rw [hn]
    exact hw
  have hN' : ∀ μ, 4 * n + 4 ≤ side N L 0 μ := fun μ ↦ by
    rw [hn]
    exact hN μ
  have hN3 : ∀ μ, 3 ≤ side N L 0 μ := fun μ ↦ le_trans (by omega) (hN' μ)
  have hN4 : ∀ μ, 4 ≤ side N L 0 μ := fun μ ↦ le_trans (by omega) (hN' μ)
  have hNf : ∀ μ, side N L 1 μ = 2 ^ J * side N L 0 μ := fun μ ↦ by
    rw [← hL 0]
    exact side_succ N L 0 μ
  have hm4 : ((4 * n : ℕ) : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) ^ 2 := by
    rw [← hn, Nat.cast_mul, Nat.cast_ofNat, sq]
    exact mul_le_mul_of_nonneg_right n4' n0.le
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (siteTower R A B 2 3 : Cells (SiteCell N L 1)).zone c := ⟨_, rfl⟩
  have hbZ : b ∈ Z := by
    rw [hZ]
    exact ball_subset_zone hR hb
  have hoff : ∀ d ∈ Win 1 (4 * n), pt (cornerAt n b) d ∉ A ∧ pt (cornerAt n b) d ∉ B :=
    fun d hd ↦ coarse_notMem hR hw' hc hb fun μ ↦ ((mem_win.mp hd μ).2).trans (Nat.le_succ _)
  have hcs : CannotSave α₁ α₂ (2 ^ J) (cornerAt n b) (4 * n)
      (((2 ^ J : ℕ) : ℝ)⁻¹ ^ (4 * 2 + 80)) (fieldOf p) (framesOf p) W := by
    have h := hp.1 (cornerAt n b) (4 * n) (((2 ^ J : ℕ) : ℝ)⁻¹ ^ (4 * 2 + 80)) hN'
      (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _) hoff
    rwa [hL 0] at h
  have hown : ∀ z, ownFrame (2 ^ J) p z = 1 := fun z ↦ by
    have h := hp.2 z
    rwa [hL 0] at h
  have hinner : innerCells (side N L 1) (2 ^ J) (cornerAt n b) (4 * n) ⊆ stepSet Z := by
    have h := inner_subset hR hw' hb
    rwa [hL 0, ← hZ] at h
  have htouch : ∀ z ∈ innerSites (side N L 1) (2 ^ J) (cornerAt n b) (4 * n),
      ∀ i : StepCell (side N L 1) (side N L 0), TouchedBy z i → i ∈ stepSet Z := by
    intro z hz i hi
    rw [hZ]
    refine touched_mem hR hw' hb ?_ hi
    rw [hL 0]
    exact hz
  have hWs : ∀ d ∈ Win 1 (4 * n), ∀ κ' i, cell quatHom W (pt (cornerAt n b) d) κ' i ≤
      ((2 ^ J : ℕ) : ℝ)⁻¹ ^ (2 * 2 + 40) := fun d hd κ' i ↦ by
    rw [← hn]
    exact small_window hR hw' hc hb hW hd κ' i
  have main := hJ₁ J (4 * n) (side N L 1) (side N L 0) W (cornerAt n b) p κ (stepSet Z)
    (stepCells x) j1 (by omega) hm4 hNf hN' hWs hcs hown (by rw [← hn]; exact hκ)
    (by rw [← hn]; exact hκ') hinner htouch
  rw [← hZ]
  have hE := measurableSet_off_box ρ b (cellsFrom p b)
  have hE' := measurableSet_off_reference (Nf := side N L 1) (2 ^ J) (cornerAt n b)
    (Win (2 ^ J) (4 * n - 2 ^ J)) (((2 ^ J : ℕ) : ℝ)⁻¹ ^ 33) p
  have hm' : m 0 = α₂ * κ / (2 * (L 0 : ℝ) ^ 2) := by
    rw [hL0]
    exact hm
  refine chance_on_cells hm' ha hψ h1 hR₀ hN3 W Z x hE (E' := {y | ¬ ∀ d ∈
    Win (2 ^ J) (4 * n - 2 ^ J), NearRef (2 ^ J) (pt (cornerAt n b) d)
      (((2 ^ J : ℕ) : ℝ)⁻¹ ^ 33) y p}) (fun y hy hall ↦ hy ?_) hE' ?_
  · -- a cell of a configuration near the reference lies in its box
    have hd : (fun _ ↦ 2 * n : Pt) ∈ Win (2 ^ J) (4 * n - 2 ^ J) :=
      mem_win.mpr fun _ ↦ ⟨by omega, by omega⟩
    have h2 := hall _ hd
    rw [pt_cornerAt, ← hL 0] at h2
    have h3 := mem_cellBox_of_nearRef hN4 hδ (ρ := ρ) (by rw [hL0]; exact hε)
      (by rw [hL0]; exact hρ) h2
    rw [cellsFrom_update hbZ (stepCells x) y] at h3
    change updateFinset x Z (fun c ↦ cellsFrom y c) b ∈ _
    rw [update_on hbZ]
    exact h3
  · have e : (n : ℝ) = ((2 ^ J : ℕ) : ℝ) := by rw [hn]
    rw [hL 0, e]
    exact main

end Chance

/-! ## 8. The ball of a good cell is rarely rough -/

section Union

variable {δ : Type*} [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)}

/-- A marginal of the part of a weight on an event that finitely many events cover is at most the
sum of the marginals over these events. -/
theorem lmarginal_union_le {ι : Type*} (s : Finset ι) {E : ι → Set (∀ i, X i)}
    (hE : ∀ b ∈ s, MeasurableSet (E b)) {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f)
    {F : Set (∀ i, X i)} (hF : ∀ y ∈ F, ∃ b ∈ s, y ∈ E b) (Z : Finset δ) (x : ∀ i, X i) :
    (∫⋯∫⁻_Z, F.indicator f ∂μ) x ≤ ∑ b ∈ s, (∫⋯∫⁻_Z, (E b).indicator f ∂μ) x := by
  have h1 : ∀ y, F.indicator f y ≤ ∑ b ∈ s, (E b).indicator f y := fun y ↦ by
    by_cases hy : y ∈ F
    · obtain ⟨b, hb, hyb⟩ := hF y hy
      rw [Set.indicator_of_mem hy]
      refine (le_of_eq (Set.indicator_of_mem hyb f).symm).trans ?_
      exact Finset.single_le_sum (f := fun b ↦ (E b).indicator f y) (fun _ _ ↦ zero_le) hb
    · rw [Set.indicator_of_notMem hy]
      exact zero_le
  refine (lmarginal_mono h1 x).trans (le_of_eq ?_)
  change ∫⁻ z, ∑ b ∈ s, (E b).indicator f (updateFinset x Z z) ∂Measure.pi (fun i : Z ↦ μ i) = _
  have h2 : ∀ b ∈ s, Measurable fun z : ∀ i : Z, X i ↦ (E b).indicator f (updateFinset x Z z) :=
    fun b hb ↦ (hf.indicator (hE b hb)).comp measurable_updateFinset
  exact lintegral_finsetSum s h2

end Union

section Ball

/-- The number of the cells of a ball times the chance at one cell. -/
theorem ball_number_le {l : ℝ} {J D M : ℕ} (hl : l = ((2 ^ J : ℕ) : ℝ))
    (h : ((28 * D + 59 : ℕ) : ℝ) * J ≤ l) (hM : 8 * (M : ℝ) ≤ l ^ (4 * D + 8)) :
    (M : ℝ) * Real.exp (-l) ≤ (l ^ (8 * D + 17))⁻¹ ^ 3 := by
  have l0 : 0 < l := by
    rw [hl]
    exact Nat.cast_pos.mpr (pow_pos two_pos J)
  have h1 : l ^ (28 * D + 59) ≤ Real.exp l := by
    have h2 := (side_pow_le_exp J (28 * D + 59)).trans (Real.exp_le_exp.mpr h)
    rwa [← hl] at h2
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h2 : (M : ℝ) ≤ l ^ (4 * D + 8) := by linarith only [hM, M0]
  have h3 : 0 < l ^ (8 * D + 17) := pow_pos l0 _
  have E0 := Real.exp_pos (-l)
  rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos h3 3)]
  calc (M : ℝ) * Real.exp (-l) * (l ^ (8 * D + 17)) ^ 3 ≤
        l ^ (4 * D + 8) * Real.exp (-l) * (l ^ (8 * D + 17)) ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 E0.le) (pow_pos h3 3).le
    _ = l ^ (28 * D + 59) * Real.exp (-l) := by ring
    _ ≤ Real.exp l * Real.exp (-l) := mul_le_mul_of_nonneg_right h1 E0.le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- **THE BALL OF A GOOD CELL IS RARELY ROUGH, AT EVERY OUTSIDE.** One framed block step of the side
`L 0 = 2 ^ J` over Wilson's weight in SU(2), with the coupling `κ` between `L ^ 106` and `exp L`.
The coarse field `W` has plaquettes of at most `1 / L ^ 44` off the two sets `A` and `B`, and the
reference is a pair that saves nothing in the windows off these sets. A cell is clean when its value
lies in the box of the exponential chart round the value of the reference, with a half side of at
least `3 / L ^ 33`. If a ball has at most `L ^ (4 D + 8) / 8` cells, then the chance that some cell
of the ball of a good cell is not clean is at most `(1 / L ^ (8 D + 17)) ^ 3`. -/
theorem rareHere_one {α₁ α₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) (D : ℕ) :
    ∃ J₀ : ℕ, ∀ (J : ℕ) (N : Fin 4 → ℕ) (L R : ℕ → ℕ) (w : ℕ) [∀ μ, NeZero (N μ)]
      [∀ i, NeZero (L i)] (A B : Finset (Site4D (side N L 0))) (κ : ℝ) (m a : ℕ → ℝ)
      (ψ : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → SU2Group) → ℝ≥0∞) (R₀ : ℝ≥0∞)
      (ρ : ℕ → ℝ) (W : Link4D (side N L 0) → SU2Group)
      (p : StepCell (side N L 1) (side N L 0) → SU2Group),
      J₀ ≤ J → (∀ i, L i = 2 ^ J) → R 0 = w * L 0 → 2 * 2 ^ J + 8 ≤ w →
      (∀ μ, 4 * 2 ^ J + 4 ≤ side N L 0 μ) → m 0 = α₂ * κ / (2 * (L 0 : ℝ) ^ 2) →
      a 0 = α₁ * κ / 4 → (∀ j z, TurnWeight (ψ j z)) → R₀ ≠ ∞ →
      (∀ z t, ψ 0 z t = R₀ * pull κ (t fun _ ↦ 1)) → (L 0 : ℝ) ^ 106 ≤ κ →
      κ ≤ Real.exp (L 0) → 3 * (L 0 : ℝ)⁻¹ ^ 33 ≤ ρ 0 → SmallOff A B W ((L 0 : ℝ)⁻¹ ^ 44) →
      LeastOff α₁ α₂ (L 0) A B W p →
      (∀ c, 8 * ((siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c).card ≤
        L 0 ^ (4 * D + 8)) →
      ∀ c : SiteCell N L 1, Good (siteTower R A B 2 3) c →
        RareHere (X := fun _ : SiteCell N L 1 ↦ Seat → SU2Group) (siteTower R A B 2 3)
          (cellLaw ψ) (cleanCells isClosed_su2Subgroup ρ Set.univ fun c _ ↦ cellsFrom p c)
            (siteWeight χ κ m a W) c
              (((((L 0 : ℝ≥0) ^ (8 * D + 17))⁻¹ : ℝ≥0) : ℝ≥0∞) ^ 3) := by
  obtain ⟨J₁, hJ₁⟩ := chance_off_box a₁ a₂
  obtain ⟨J₂, hJ₂⟩ := exists_doublings ((28 * D + 59 : ℕ) : ℝ) 1
  refine ⟨max J₁ J₂, ?_⟩
  intro J N L R w _ _ A B κ m a ψ R₀ ρ W p hJ hL hR hw hN hm ha hψ h1 hR₀ hκ hκ' hρ hW hp hM
    c hc x _
  have hone := hJ₁ J N L R w A B κ m a ψ R₀ ρ W p ((le_max_left _ _).trans hJ) hL hR hw hN hm ha
    hψ h1 hR₀ hκ hκ' hρ hW hp c hc
  have hbig := hJ₂ J ((le_max_right _ _).trans hJ)
  have hL' : (L 0 : ℝ) = ((2 ^ J : ℕ) : ℝ) := by rw [hL 0]
  have hwm : Measurable (siteWeight χ κ m a W :
      (SiteCell N L 1 → Seat → SU2Group) → ℝ≥0∞) := by
    have h2 := continuous_siteDensity (N := N) (L := L) (T := 1)
      (continuous_charPlaq SU2Group su2FundRep) κ m a W
    exact h2.measurable.ennreal_ofReal
  refine (lmarginal_union_le ((siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c)
    (E := fun b ↦ {X : SiteCell N L 1 → Seat → SU2Group |
      X b ∉ cellBox isClosed_su2Subgroup ρ b (cellsFrom p b)})
    (fun b _ ↦ measurableSet_off_box ρ b (cellsFrom p b)) hwm (fun y hy ↦ ?_) _ x).trans ?_
  · by_contra hno
    refine hy fun b hb ↦ ⟨Set.mem_univ b, ?_⟩
    by_contra h2
    exact hno ⟨b, hb, h2⟩
  · refine (Finset.sum_le_sum fun b hb ↦ hone b hb x).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have e : ((((((L 0 : ℝ≥0) ^ (8 * D + 17))⁻¹ : ℝ≥0) : ℝ≥0∞) ^ 3).toReal) =
        ((L 0 : ℝ) ^ (8 * D + 17))⁻¹ ^ 3 := by
      rw [ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_pow,
        NNReal.coe_natCast]
    rw [e]
    refine ball_number_le hL' ?_ (by exact_mod_cast hM c)
    rw [pow_one, ← hL'] at hbig
    have h3 : ((28 * D + 59 : ℕ) : ℝ) * J ≤ ((28 * D + 59 : ℕ) : ℝ) * ((J : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (lt_add_one _).le (Nat.cast_nonneg _)
    exact h3.trans hbig

/-- The same for the measurable sets that SU(2) has as a group of matrices, or any other name of its
Borel sets. -/
theorem rareHere_borel {α₁ α₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) (D : ℕ) :
    ∃ J₀ : ℕ, ∀ (ms : MeasurableSpace SU2Group) (_ : @BorelSpace SU2Group _ ms) (J : ℕ)
      (N : Fin 4 → ℕ) (L R : ℕ → ℕ) (w : ℕ) [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]
      (A B : Finset (Site4D (side N L 0))) (κ : ℝ) (m a : ℕ → ℝ)
      (ψ : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → SU2Group) → ℝ≥0∞) (R₀ : ℝ≥0∞)
      (ρ : ℕ → ℝ) (W : Link4D (side N L 0) → SU2Group)
      (p : StepCell (side N L 1) (side N L 0) → SU2Group),
      J₀ ≤ J → (∀ i, L i = 2 ^ J) → R 0 = w * L 0 → 2 * 2 ^ J + 8 ≤ w →
      (∀ μ, 4 * 2 ^ J + 4 ≤ side N L 0 μ) → m 0 = α₂ * κ / (2 * (L 0 : ℝ) ^ 2) →
      a 0 = α₁ * κ / 4 → (∀ j z, TurnWeight (ψ j z)) → R₀ ≠ ∞ →
      (∀ z t, ψ 0 z t = R₀ * pull κ (t fun _ ↦ 1)) → (L 0 : ℝ) ^ 106 ≤ κ →
      κ ≤ Real.exp (L 0) → 3 * (L 0 : ℝ)⁻¹ ^ 33 ≤ ρ 0 → SmallOff A B W ((L 0 : ℝ)⁻¹ ^ 44) →
      LeastOff α₁ α₂ (L 0) A B W p →
      (∀ c, 8 * ((siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c).card ≤
        L 0 ^ (4 * D + 8)) →
      ∀ c : SiteCell N L 1, Good (siteTower R A B 2 3) c →
        RareHere (X := fun _ : SiteCell N L 1 ↦ Seat → SU2Group) (siteTower R A B 2 3)
          (cellLaw ψ) (cleanCells isClosed_su2Subgroup ρ Set.univ fun c _ ↦ cellsFrom p c)
            (siteWeight χ κ m a W) c
              (((((L 0 : ℝ≥0) ^ (8 * D + 17))⁻¹ : ℝ≥0) : ℝ≥0∞) ^ 3) := by
  obtain ⟨J₀, h⟩ := rareHere_one a₁ a₂ D
  refine ⟨J₀, fun ms hb ↦ ?_⟩
  have e : ms = instMeasurableSpaceSU2Group := hb.measurable_eq
  subst e
  exact h

end Ball

end

end Aperanton.TheBallOfAGoodCellOfABlockStepIsRarelyRoughAtEveryOutside4D
