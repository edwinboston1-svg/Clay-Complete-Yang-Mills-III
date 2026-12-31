/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheEffectiveWeightOfATowerSplitsFromAGapAndTheFallOfTheSecondDerivatives4D
import Aperanton.TheGapOfTheBlockPotentialNearTheLeastPairInPowersOfTheSide4D
import Aperanton.TheEffectivePotentialOfATowerOfOneStepIsTheBlockPotentialInCoordinates4D
/-!
# The ball of a good cell of a block step has a gap and falling rows at every outside

Namespace `Aperanton.TheBallOfAGoodCellOfABlockStepHasAGapAndFallingRowsAtEveryOutside4D`.

## What it binds

One framed block step of the side `L 0 = 2 ^ J` over Wilson's weight in SU(2), written as a tower of
one step with the cells of root 3087, in the exponential charts round a pair of a fine field and
frames that saves nothing in the windows off two sets `A` and `B` of coarse sites. The coarse field
has small plaquettes off the two sets, and is any field on them.

## What it proves

1. `exists_term_centre`, `dist_coord_le`: the cells that one term of the potential reads lie within
   four coarse spacings of one place.
2. `nearRef_of_boxes`: values in the boxes round the reference give a configuration near the
   reference in unit quaternions.
3. `exists_small_reference`: THE REFERENCE HAS SMALL DEFECTS AT ALL COARSE SITES NEAR A GOOD CELL.
4. `gapAndFall_one`: THE BALL OF A GOOD CELL HAS A GAP AND FALLING ROWS, AT EVERY OUTSIDE. Whatever
   cells of the ball are known, if they are clean, the effective potential has second derivatives of
   at least `κ / (8 L ^ 17)` in the directions that vanish beyond one spacing, and rows of at most
   `3 κ ^ 2 L ^ 13`, with a weight that grows with the distance.
5. `exists_tracePull_eq`: the pull of the own frame as a weight for the turns of a site.
6. `lawInPowers_one`: THE LAW OF ONE BLOCK STEP OVER WILSON'S WEIGHT HAS THE TWO PROPERTIES OF ONE
   BALL, a rare rough ball and a convex potential, in powers of the side.

## The proof

The effective potential of a ball is the potential of the block step in coordinates, up to a number.
A direction that vanishes beyond one spacing moves cells only near coarse sites that lie deep in the
ball. There every cell has its value in its box, a free one by the chart and a known one because it
is clean, so the configuration is near the reference, and the reference has small defects. The gap
of the potential near such a reference is known. The rows are bounded at every configuration, and
the cells that one term reads are near each other.

## The row

Both inputs of the exchange of outsides across a clean layer (roots 2982, 3002), for one block step
over Wilson's weight, over one coarse field.

## The constants at the values the hypotheses force

The gap is `κ / L ^ P` and the rows are at most `κ L ^ P` when `κ L ^ 14 ≤ L ^ P`, for a coupling
between `L ^ 106` and a power of the side. The side has to exceed a number of `α₁`, `α₂`, `D`.

## The controls

With all cells of the ball but one known the gap is that of one cell. The forged claim leaves out
that the distance from the reference is at least `3 / 2` times the diagonal of the box.

## The field it works towards

The exchange of outsides across a clean layer of the coarse field of one block step over Wilson's
weight (roots 2982, 3002), in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`fineSite`; `pos_of_coord`; `near_of_coord`; `dist_next_coarse`; `dist_next_fine`;
`exists_term_centre`; `dist_coord_le`; `exists_moving_coord`; `near_of_mem_box`; `nearRef_of_boxes`;
`reference_const`; `ball_in_boxes`; `exists_own_site`; `exists_small_reference`; `box_numbers`;
`gapAndFall_one`; `turnLog_single`; `exists_turnLog_single`; `exists_tracePull_eq`;
`lawInPowers_one`.

## The domain of the statements

SU(2); every coarse torus with sides of at least `4 L + 4`; every pair of sets `A`, `B`; every
coarse field that is clean off them; every good cell, every set of known cells and every outside
that is clean at them.
-/

set_option autoImplicit false

namespace Aperanton.TheBallOfAGoodCellOfABlockStepHasAGapAndFallingRowsAtEveryOutside4D



noncomputable section

open MeasureTheory Function
open scoped ENNReal NNReal
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (cell)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt
  quatHom)
open Aperanton.LinkFieldsOnABox4D (Pt)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (charPlaq_eq_two_sub)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (coarseOf
  NearBlock cubeLinks integral_pos_cont)
open Aperanton.LinksAndFramesOfATowerAsCells4D (blockOf Beside)
open Aperanton.TowerWithASideForEachStep4D
open Aperanton.OneCellForTheFramesOfASite4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D Cells
open Aperanton.TwistedSecondDerivative4D (hess MixedLe)
open Aperanton.FourFunctionsOfInterpolatedPoints4D (box)
open Aperanton.CleanBallInCharts4D (Coord)
open Aperanton.TowerWithWeightsForTheTurnsOfItsSites4D (coarseAt coarseAt_seat TurnWeight seatExp)
open Aperanton.TheOwnFramesOfTheFineSitesAreReleasedOneByOneInTheLawOfABlockStep4D (pull)
open Aperanton.TheEnergyOfANewPairOfFieldAndFramesInAWindowOfABlockStepIsPaidAtItsWall4D (Win
  mem_win)
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
  (StepCell fieldOf framesOf)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (cubeBase
  coarse_place)
open Aperanton.OneBlockStepWithItsNormalisersIsConvexInAllLinksAndFramesUpToItsDefects4D (nearFine
  mem_nearFine)
open Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D (Tangent2 chartE
  dist_chartE_mul_le)
open Aperanton.ThePotentialOfOneBlockStepHasAGapInChartsWhereItsCellsAreRegular4D (chartPoint Moves)
open Aperanton.TheGapAndTheRowsOfTheBlockPotentialInCoordinates4D (dim2 scatter scatter_eq_zero
  norm_scatter_le coordPot contDiffAt_coordPot StepTerm termCells cellsOf)
open Aperanton.AConfigurationOfABlockStepWithSmallDefectsIsRegularByTheVolumeOfSmallBalls4D
  (SmallSite)
open Aperanton.TheCellsOfABlockStepWithHeldFramesAreNearOneReferenceExceptWithASmallChance4D
  (NearRef nearBlock_own)
open Aperanton.TheGapOfTheBlockPotentialNearTheLeastPairInPowersOfTheSide4D (sideNumber
  sideNumber_parts mul_le_one_of_le gap_near_reference rows_everywhere)
open Aperanton.TheChanceOfACellFarFromTheLeastPairIsBelowEveryPowerOfTheSide4D
  (reference_in_powers exists_doublings)
open Aperanton.AChanceForABlockStepIsOneForTheCellsOfATowerOfOneStep4D
open Aperanton.TheBallOfAGoodCellOfABlockStepIsRarelyRoughAtEveryOutside4D
open Aperanton.TheEffectivePotentialOfATowerOfOneStepIsTheBlockPotentialInCoordinates4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.SecondInputFromTheFinestLevelDown4D (Good rimOf)
open Aperanton.ExponentialChartsOfCells4D
open Aperanton.TowerInExponentialCharts4D
open Aperanton.LogarithmOfTheWeightOfATowerIsLipschitz4D (card_siteBall_le)
open Aperanton.NumbersOfTheStepsFit4D (SlowSides radii rate)
open Aperanton.EffectiveWeightOfATowerOfSU2FromTwoRates4D (trace2 tracePull tracePull_weight
  matrixSets borelSpace_matrixSets)
open Aperanton.GapAndFallOfTheSecondDerivatives4D (GapAndFall LawInPowers)

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## 1. The places of the variables of the block step -/

section Places

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ}

/-- The fine site of a variable of the block step: the start of a link, the fine site of a frame. -/
def fineSite : StepCell (side N L 1) (side N L 0) → Site4D (side N L 1) :=
  Sum.elim (fun e ↦ e.1) fun q ↦ q.2

/-- A coordinate of a cell stands at the fine site of its variable. -/
theorem pos_of_coord {Y : Finset (SiteCell N L 1)} (q : Coord Y (CellCoord dim2)) :
    (q.1 : SiteCell N L 1).pos = place N L (0 + 1) (fineSite (coordEm Y q).1) := by
  rcases coordEm_cases q with ⟨y, o, k, -, h1, h2⟩ | ⟨e, k, -, h1, h2⟩ <;> rw [h1, h2] <;> rfl

/-- The frame of a coordinate is one that the block step reads. -/
theorem near_of_coord {Y : Finset (SiteCell N L 1)} (q : Coord Y (CellCoord dim2))
    {y : Site4D (side N L 0)} {z : Site4D (side N L 1)}
    (h : (coordEm Y q).1 = Sum.inr (y, z)) : NearBlock (L 0) y z := by
  rcases coordEm_cases q with ⟨y', o, k, -, -, h2⟩ | ⟨e, k, -, -, h2⟩
  · rw [h2] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
    exact near_coarseAt y' o
  · rw [h2] at h
    exact absurd h Sum.inl_ne_inr

variable [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

/-- Next coarse sites are at most one apart. -/
theorem dist_next_coarse (y : Site4D (side N L 0)) (ν : Fin 4) :
    dist (place N L 0 (shiftSite4D y ν)) (place N L 0 y) ≤ 1 := by
  have h := dist_shift_le (N := N) (L := L) (j := 0) y ν
  rwa [scale_zero, Nat.cast_one, div_one] at h

/-- Next fine sites are at most one apart. -/
theorem dist_next_fine (z : Site4D (side N L (0 + 1))) (ν : Fin 4) :
    dist (place N L (0 + 1) (shiftSite4D z ν)) (place N L (0 + 1) z) ≤ 1 := by
  refine (dist_shift_le (N := N) (L := L) (j := 0 + 1) z ν).trans ?_
  rw [one_div]
  exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)))

/-- **THE CELLS THAT ONE TERM OF THE POTENTIAL READS LIE WITHIN FOUR COARSE SPACINGS OF ONE
PLACE.** -/
theorem exists_term_centre (t : StepTerm (side N L 1) (side N L 0)) :
    ∃ P : (μ : Fin 4) → AddCircle (N μ : ℝ), ∀ i ∈ termCells (L 0) t,
      dist (place N L (0 + 1) (fineSite i)) P ≤ 4 := by
  -- the cells of one coarse site
  have hc : ∀ y : Site4D (side N L 0), ∀ i ∈ cellsOf (L 0) y,
      dist (place N L (0 + 1) (fineSite i)) (place N L 0 y) ≤ 3 := by
    intro y i hi
    unfold cellsOf at hi
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
      exact dist_near_le (mem_nearFine.mp hz)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      classical
      exact dist_near_le (Finset.mem_filter.mp he).2.1
  rcases t with p | y | ℓ | z | i
  · refine ⟨place N L (0 + 1) p.1, fun i hi ↦ ?_⟩
    have h0 : dist (place N L (0 + 1) p.1) (place N L (0 + 1) p.1) ≤ 4 := by
      rw [dist_self]
      norm_num
    have h1 : ∀ ν, dist (place N L (0 + 1) (shiftSite4D p.1 ν)) (place N L (0 + 1) p.1) ≤ 4 :=
      fun ν ↦ (dist_next_fine p.1 ν).trans (by norm_num)
    simp only [termCells, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1 _
    · exact h1 _
    · exact h0
  · exact ⟨place N L 0 y, fun i hi ↦ (hc y i hi).trans (by norm_num)⟩
  · refine ⟨place N L 0 ℓ.1, fun i hi ↦ ?_⟩
    rcases Finset.mem_union.mp hi with h | h
    · exact (hc _ i h).trans (by norm_num)
    · refine (dist_triangle _ (place N L 0 (shiftSite4D ℓ.1 ℓ.2)) _).trans ?_
      have h1 := hc _ i h
      have h2 := dist_next_coarse ℓ.1 ℓ.2
      linarith only [h1, h2]
  · refine ⟨place N L (0 + 1) z, fun i hi ↦ ?_⟩
    obtain rfl := Finset.mem_singleton.mp hi
    change dist (place N L (0 + 1) z) (place N L (0 + 1) z) ≤ 4
    rw [dist_self]
    norm_num
  · refine ⟨place N L (0 + 1) (fineSite i), fun i' hi ↦ ?_⟩
    obtain rfl := Finset.mem_singleton.mp hi
    rw [dist_self]
    norm_num

/-- Two coordinates whose cells one term reads are at most eight coarse spacings apart. -/
theorem dist_coord_le {Y : Finset (SiteCell N L 1)} (t : StepTerm (side N L 1) (side N L 0))
    (q q' : Coord Y (CellCoord dim2)) (h : (coordEm Y q).1 ∈ termCells (L 0) t)
    (h' : (coordEm Y q').1 ∈ termCells (L 0) t) :
    dist (q.1 : SiteCell N L 1) (q'.1 : SiteCell N L 1) ≤ 8 := by
  obtain ⟨P, hP⟩ := exists_term_centre t
  change dist (q.1 : SiteCell N L 1).pos (q'.1 : SiteCell N L 1).pos ≤ 8
  rw [pos_of_coord, pos_of_coord]
  have h1 := hP _ h
  have h2 := hP _ h'
  have h3 := dist_triangle_right (place N L (0 + 1) (fineSite (coordEm Y q).1))
    (place N L (0 + 1) (fineSite (coordEm Y q').1)) P
  linarith only [h1, h2, h3]

/-- A coarse site with a cell that a direction moves is within three coarse spacings of a coordinate
that moves. -/
theorem exists_moving_coord {Y : Finset (SiteCell N L 1)} {v : Coord Y (CellCoord dim2) → ℝ}
    {y : Site4D (side N L 0)} (h : Moves (L 0) (scatter (coordEm Y) v) y) :
    ∃ q : Coord Y (CellCoord dim2), v q ≠ 0 ∧
      dist (q.1 : SiteCell N L 1).pos (place N L 0 y) ≤ 3 := by
  have key : ∀ i : StepCell (side N L 1) (side N L 0), scatter (coordEm Y) v i ≠ 0 →
      NearBlock (L 0) y (fineSite i) → ∃ q : Coord Y (CellCoord dim2), v q ≠ 0 ∧
        dist (q.1 : SiteCell N L 1).pos (place N L 0 y) ≤ 3 := by
    intro i hi hn
    by_contra hno
    refine hi (scatter_eq_zero fun q hq ↦ ?_)
    by_contra h1
    refine hno ⟨q, h1, ?_⟩
    rw [pos_of_coord, hq]
    exact dist_near_le hn
  rcases h with ⟨z, hz, h1⟩ | ⟨e, he, h1⟩
  · exact key (Sum.inr (y, z)) h1 hz
  · classical
    exact key (Sum.inl e) h1 (Finset.mem_filter.mp he).2.1

end Places

/-! ## 2. Values in the boxes give a configuration near the reference -/

section Near

/-- An element in the box round a value is near it in unit quaternions. -/
theorem near_of_mem_box {r ε : ℝ} (ε0 : 0 ≤ ε) (hr : (dim2 : ℝ) * r ^ 2 ≤ (1 / 20) ^ 2)
    (hε : 9 / 4 * ((dim2 : ℝ) * r ^ 2) ≤ ε ^ 2) {u p : SU2Group}
    (h : u ∈ expBoxAt su2Subgroup isClosed_su2Subgroup r p) : ‖quat u - quat p‖ ≤ ε := by
  obtain ⟨v, ⟨w, hw, rfl⟩, rfl⟩ := h
  have h1 : ‖(WithLp.toLp 2 w : Tangent2)‖ ^ 2 ≤ (dim2 : ℝ) * r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h2 : ∀ k : Fin dim2, ((WithLp.toLp 2 w : Tangent2) k) ^ 2 ≤ r ^ 2 := fun k ↦
      sq_le_sq' (hw k).1 (hw k).2
    refine (Finset.sum_le_sum fun k _ ↦ h2 k).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : ‖(WithLp.toLp 2 w : Tangent2)‖ ≤ 1 / 10 :=
    le_of_sq_le_sq ((h1.trans hr).trans (by norm_num)) (by norm_num)
  have h4 : ‖quat (chartE (WithLp.toLp 2 w) * p) - quat p‖ ≤
      3 / 2 * ‖(WithLp.toLp 2 w : Tangent2)‖ := dist_chartE_mul_le h3 p
  have h5 : (3 / 2 * ‖(WithLp.toLp 2 w : Tangent2)‖) ^ 2 ≤ ε ^ 2 := by
    rw [mul_pow]
    linarith only [h1, hε]
  exact h4.trans (le_of_sq_le_sq h5 ε0)

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] {ρ : ℕ → ℝ}
  {p₀ : StepCell (side N L 1) (side N L 0) → SU2Group}

/-- **IF ALL CELLS NEAR A COARSE SITE HAVE THEIR VALUES IN THE BOXES ROUND THE REFERENCE, THE
CONFIGURATION IS NEAR THE REFERENCE AT THIS SITE.** -/
theorem nearRef_of_boxes {ε : ℝ} (ε0 : 0 ≤ ε) (hr : (dim2 : ℝ) * ρ 0 ^ 2 ≤ (1 / 20) ^ 2)
    (hε : 9 / 4 * ((dim2 : ℝ) * ρ 0 ^ 2) ≤ ε ^ 2) {X : SiteCell N L 1 → Seat → SU2Group}
    {y : Site4D (side N L 0)} (h : ∀ a : SiteCell N L 1, dist a.pos (place N L 0 y) ≤ 3 →
      X a ∈ cellBox isClosed_su2Subgroup ρ a (cellsFrom p₀ a)) :
    NearRef (L 0) y ε (stepCells X) p₀ := by
  classical
  refine ⟨fun l hl ↦ ?_, fun y' z hz hz' ↦ ?_⟩
  · have h1 := h (linkAt l) (dist_near_le (Finset.mem_filter.mp hl).2.1)
    obtain ⟨u, hu, h2⟩ : X (linkAt l) ∈ (fun (u : SU2Group) (_ : Seat) ↦ u) ''
      expBoxAt su2Subgroup isClosed_su2Subgroup (ρ 0) (cellsFrom p₀ (linkAt l) fun _ ↦ 1) := h1
    have h3 : stepCells X (Sum.inl l) = u := (congrFun h2 fun _ ↦ 1).symm
    change ‖quat (stepCells X (Sum.inl l)) - quat (p₀ (Sum.inl l))‖ ≤ ε
    rw [h3]
    exact near_of_mem_box ε0 hr hε hu
  · have h1 := h (siteAt z) (dist_near_le hz)
    have h2 : X (siteAt z) ∈ Set.univ.pi fun o ↦
      expBoxAt su2Subgroup isClosed_su2Subgroup (ρ 0) (cellsFrom p₀ (siteAt z) o) := h1
    have hb : Beside (L 0) y' z := hz'
    obtain ⟨o, ho⟩ : ∃ o : Seat, o = seat (⟨0, Nat.one_pos, Sum.inl ⟨(y', z), hb⟩⟩ :
      Cell N L 1) := ⟨_, rfl⟩
    have h3 : stepCells X (Sum.inr (y', z)) = X (siteAt z) o := by
      rw [ho]
      exact stepCells_frame X (p := (y', z)) hb
    have h4 : coarseAt 0 z o = y' := by
      rw [ho]
      exact coarseAt_seat Nat.one_pos ⟨(y', z), hb⟩
    have h5 := near_of_mem_box ε0 hr hε (Set.mem_univ_pi.mp h2 o)
    have h6 : cellsFrom p₀ (siteAt z) o = p₀ (Sum.inr (y', z)) := by
      change p₀ (Sum.inr (coarseAt 0 z o, z)) = p₀ (Sum.inr (y', z))
      rw [h4]
    change ‖quat (stepCells X (Sum.inr (y', z))) - quat (p₀ (Sum.inr (y', z)))‖ ≤ ε
    rw [h3, ← h6]
    exact h5

/-- Constant reference values read nothing. -/
theorem reference_const (C : Cells (SiteCell N L 1))
    (p₀ : StepCell (side N L 1) (side N L 0) → su2Subgroup) :
    Reference C fun (c : SiteCell N L 1) (_ : SiteCell N L 1 → Seat → su2Subgroup) ↦
      (cellsFrom p₀ c : Seat → su2Subgroup) :=
  ⟨fun _ _ ↦ measurable_const, fun _ _ _ _ ↦ rfl⟩

variable {u : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → su2Subgroup) → ℝ}
  {C : Cells (SiteCell N L 1)} {J : Set (SiteCell N L 1)} {c : SiteCell N L 1}
  {hρ : ∀ j, SmallSide su2Subgroup isClosed_su2Subgroup (ρ j)} {hu : ∀ j z, Continuous (u j z)}
  {hJ : ∀ j ∈ C.ball c, j ∈ J} {Q : Finset (SiteCell N L 1)}
  {x : SiteCell N L 1 → Seat → su2Subgroup}

/-- In a ball whose known cells are clean every cell has its value in its box. -/
theorem ball_in_boxes (hx : ∀ i ∈ Q, x ∈ cleanCells isClosed_su2Subgroup ρ J
      (fun c _ ↦ cellsFrom p₀ c) i) {z : Coord (C.ball c \ Q) (CellCoord dim2) → ℝ}
    (hz : z ∈ box (ballLower hρ hu (reference_const C p₀) hJ Q x)
      (ballUpper hρ hu (reference_const C p₀) hJ Q x)) {j : SiteCell N L 1}
    (hj : j ∈ C.ball c) : ballPoint hρ hu (reference_const C p₀) hJ Q x z j ∈
      cellBox isClosed_su2Subgroup ρ j (cellsFrom p₀ j) := by
  by_cases h : j ∈ C.ball c \ Q
  · exact ballPoint_mem hz h
  · rw [ballPoint_off h]
    have h1 : j ∈ Q := by
      by_contra h2
      exact h (Finset.mem_sdiff.mpr ⟨hj, h2⟩)
    exact (hx j h1).2

end Near

/-! ## 3. The reference is a small site near a good cell -/

section Small

/-- Every coarse site is the block of a fine site. -/
theorem exists_own_site {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {l : ℕ}
    (hl : 0 < l) (hNf : ∀ μ, Nf μ = l * Nc μ) (y : Site4D Nc) :
    ∃ z : Site4D Nf, (coarseOf l z : Site4D Nc) = y := by
  refine ⟨pt (cubeBase l y) fun _ ↦ l, funext fun μ ↦ ?_⟩
  have h := coarse_place hl hNf y (fun _ ↦ l) μ
  rw [Nat.div_self hl, Nat.cast_one] at h
  exact add_right_cancel h

/-- **THE REFERENCE HAS SMALL DEFECTS AT ALL COARSE SITES NEAR A GOOD CELL.** -/
theorem exists_small_reference {α₁ α₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) :
    ∃ J₀ : ℕ, ∀ (J : ℕ) (N : Fin 4 → ℕ) (L R : ℕ → ℕ) (w : ℕ) [∀ μ, NeZero (N μ)]
      [∀ i, NeZero (L i)] (A B : Finset (Site4D (side N L 0)))
      (W : Link4D (side N L 0) → SU2Group)
      (p₀ : StepCell (side N L 1) (side N L 0) → SU2Group), J₀ ≤ J → (∀ i, L i = 2 ^ J) →
        R 0 = w * L 0 → 2 * 2 ^ J + 8 ≤ w → (∀ μ, 4 * 2 ^ J + 4 ≤ side N L 0 μ) →
          SmallOff A B W ((L 0 : ℝ)⁻¹ ^ 44) → LeastOff α₁ α₂ (L 0) A B W p₀ →
            ∀ c : SiteCell N L 1, Good (siteTower R A B 2 3) c → ∀ y : Site4D (side N L 0),
              dist c.pos (place N L 0 y) ≤ w + 4 →
                SmallSite (L 0) W (fieldOf p₀) (framesOf p₀) ((L 0 : ℝ)⁻¹ ^ 30 / 2) y := by
  obtain ⟨J₁, hJ₁⟩ := reference_in_powers a₁ a₂ 2
  refine ⟨max J₁ 2, ?_⟩
  intro J N L R w _ _ A B W p₀ hJ hL hR hw hN hW hp c hc y hy
  have j1 : J₁ ≤ J := (le_max_left J₁ 2).trans hJ
  have j3 : 2 ≤ J := (le_max_right J₁ 2).trans hJ
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ J := ⟨_, rfl⟩
  have hL0 : L 0 = n := (hL 0).trans hn.symm
  have n4 : 4 ≤ n := by
    rw [hn]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) j3
  have n4' : (4 : ℝ) ≤ n := by exact_mod_cast n4
  have n0 : (0 : ℝ) < n := by linarith only [n4']
  have hw' : 2 * n + 8 ≤ w := by
    rw [hn]
    exact hw
  have hN' : ∀ μ, 4 * n + 4 ≤ side N L 0 μ := fun μ ↦ by
    rw [hn]
    exact hN μ
  have hNf : ∀ μ, side N L 1 μ = 2 ^ J * side N L 0 μ := fun μ ↦ by
    rw [← hL 0]
    exact side_succ N L 0 μ
  -- a cell of the ball in the block of the coarse site
  obtain ⟨z, hz⟩ : ∃ z : Site4D (side N L 1), (coarseOf (L 0) z : Site4D (side N L 0)) = y :=
    exists_own_site (Nat.pos_of_ne_zero (NeZero.ne (L 0))) (side_succ N L 0) y
  have hbz : blockAt (siteAt z) = y := hz
  have hb : siteAt z ∈ (siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c := by
    refine (mem_ball_one hR).mpr ?_
    change dist (place N L (0 + 1) z) c.pos ≤ 2 * w
    have h1 : dist (place N L (0 + 1) z) (place N L 0 y) ≤ 3 := by
      rw [← hz]
      exact dist_near_le (nearBlock_own (L 0) z)
    have h2 := dist_triangle_right (place N L (0 + 1) z) c.pos (place N L 0 y)
    have h3 : ((2 * n + 8 : ℕ) : ℝ) ≤ w := by exact_mod_cast hw'
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at h3
    linarith only [h1, h2, h3, hy, n4']
  have hm4 : ((4 * n : ℕ) : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) ^ 2 := by
    rw [← hn, Nat.cast_mul, Nat.cast_ofNat, sq]
    exact mul_le_mul_of_nonneg_right n4' n0.le
  have hoff : ∀ d ∈ Win 1 (4 * n), pt (cornerAt n (siteAt z)) d ∉ A ∧
      pt (cornerAt n (siteAt z)) d ∉ B := fun d hd ↦
    coarse_notMem hR hw' hc hb fun μ ↦ ((mem_win.mp hd μ).2).trans (Nat.le_succ _)
  have hcs := hp.1 (cornerAt n (siteAt z)) (4 * n) (((2 ^ J : ℕ) : ℝ)⁻¹ ^ (4 * 2 + 80)) hN'
    (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _) hoff
  rw [hL 0] at hcs
  have hown := hp.2
  rw [hL 0] at hown
  have hWs : ∀ d ∈ Win 1 (4 * n), ∀ κ' i, cell quatHom W (pt (cornerAt n (siteAt z)) d) κ' i ≤
      ((2 ^ J : ℕ) : ℝ)⁻¹ ^ (2 * 2 + 40) := fun d hd κ' i ↦ by
    rw [← hL 0]
    exact small_window hR hw' hc hb hW hd κ' i
  have hd : (fun _ ↦ 2 * n : Pt) ∈ Win (2 ^ J) (4 * n - 2 ^ J) :=
    mem_win.mpr fun _ ↦ ⟨by omega, by omega⟩
  have main := hJ₁ J (4 * n) (side N L 1) (side N L 0) W (cornerAt n (siteAt z)) p₀ j1 hm4 hNf
    hN' hWs hcs hown _ hd
  rw [pt_cornerAt, hbz] at main
  rw [hL 0]
  exact main

end Small

/-! ## 4. The ball of a good cell has a gap and falling rows -/

section Ball

/-- Boxes of the half side `3 / l ^ 33` are small in units of `1 / l ^ 32`. -/
theorem box_numbers {α₁ α₂ l v r : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) (hv : l * v = 1) (v0 : 0 < v)
    (hl : sideNumber α₁ α₂ ≤ l) (r0 : 0 ≤ r) (hr : r ≤ 3 * v ^ 33) :
    (dim2 : ℝ) * r ^ 2 ≤ (1 / 20) ^ 2 ∧ 9 / 4 * ((dim2 : ℝ) * r ^ 2) ≤ (v ^ 32) ^ 2 := by
  obtain ⟨h1, -, -, -, -, -, -, h2, -⟩ := sideNumber_parts a₁ a₂ hv v0 hl
  have h3 : (dim2 : ℝ) * v ≤ 1 := mul_le_one_of_le hv v0 h2
  have h4 : r ^ 2 ≤ (3 * v ^ 33) ^ 2 := pow_le_pow_left₀ r0 hr 2
  have d0 : (0 : ℝ) ≤ dim2 := Nat.cast_nonneg _
  have h5 : (dim2 : ℝ) * r ^ 2 ≤ 9 * v ^ 65 := by
    calc (dim2 : ℝ) * r ^ 2 ≤ dim2 * (3 * v ^ 33) ^ 2 := mul_le_mul_of_nonneg_left h4 d0
      _ = dim2 * v * (9 * v ^ 65) := by ring
      _ ≤ 1 * (9 * v ^ 65) :=
        mul_le_mul_of_nonneg_right h3 (mul_nonneg (by norm_num) (pow_nonneg v0.le _))
      _ = 9 * v ^ 65 := one_mul _
  have v1 : v ≤ 1 := by linarith only [h1, v0]
  have h6 : v ^ 65 ≤ v := pow_le_of_le_one v0.le v1 (by norm_num)
  have h7 : 0 ≤ v ^ 64 := pow_nonneg v0.le _
  refine ⟨h5.trans ?_, (mul_le_mul_of_nonneg_left h5 (by norm_num)).trans ?_⟩
  · linarith only [h6, h1]
  · have h8 : 81 / 4 * v * v ^ 64 ≤ 1 * v ^ 64 :=
      mul_le_mul_of_nonneg_right (by linarith only [h1, v0]) h7
    calc 9 / 4 * (9 * v ^ 65) = 81 / 4 * v * v ^ 64 := by ring
      _ ≤ 1 * v ^ 64 := h8
      _ = (v ^ 32) ^ 2 := by ring

/-- **THE BALL OF A GOOD CELL OF ONE BLOCK STEP HAS A GAP AND FALLING ROWS, AT EVERY OUTSIDE.** One
framed block step of the side `L 0 = 2 ^ J` over Wilson's weight in SU(2), with a coupling `κ`
between `L ^ 60` and `exp L`, over a coarse field `W` with plaquettes of at most `1 / L ^ 44` off
two sets. Whatever cells of the ball are known, if they are clean, the effective potential of the
ball has second derivatives of at least `κ / (8 L ^ 17)` in the directions that vanish beyond the
distance `w`, and rows of at most `3 κ ^ 2 L ^ 13` with a weight `exp (δ d)` for `8 δ ≤ 1`. -/
theorem gapAndFall_one {α₁ α₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) :
    ∃ J₀ : ℕ, ∀ (J : ℕ) (N : Fin 4 → ℕ) (L R : ℕ → ℕ) (w : ℕ) [∀ μ, NeZero (N μ)]
      [∀ i, NeZero (L i)] (A B : Finset (Site4D (side N L 0))) (κ c₀ : ℝ) (m a : ℕ → ℝ)
      (u : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → su2Subgroup) → ℝ) (ρ : ℕ → ℝ)
      (W : Link4D (side N L 0) → SU2Group) (p₀ : StepCell (side N L 1) (side N L 0) → SU2Group)
      (hρ : ∀ j, SmallSide su2Subgroup isClosed_su2Subgroup (ρ j))
      (hu : ∀ j z, Continuous (u j z)) (δ g₀ h₀ k₀ : ℝ),
      J₀ ≤ J → (∀ i, L i = 2 ^ J) → R 0 = w * L 0 → 2 * 2 ^ J + 8 ≤ w →
      (∀ μ, 4 * 2 ^ J + 4 ≤ side N L 0 μ) → m 0 = α₂ * κ / (2 * (L 0 : ℝ) ^ 2) →
      a 0 = α₁ * κ / 4 → (∀ y t, u 0 y t = κ * ‖quat (t fun _ ↦ 1) - 1‖ ^ 2 + c₀) →
      (L 0 : ℝ) ^ 60 ≤ κ → κ ≤ Real.exp (L 0) → ρ 0 ≤ 3 * (L 0 : ℝ)⁻¹ ^ 33 →
      SmallOff A B W ((L 0 : ℝ)⁻¹ ^ 44) → LeastOff α₁ α₂ (L 0) A B W p₀ → 0 ≤ δ → 8 * δ ≤ 1 →
      g₀ ≤ κ * (L 0 : ℝ)⁻¹ ^ 17 / 8 → 3 * (κ ^ 2 * (L 0 : ℝ) ^ 13) ≤ h₀ → 0 ≤ k₀ →
      ∀ c : SiteCell N L 1, Good (siteTower R A B 2 3) c →
        ∀ (hJ : ∀ j ∈ (siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c,
          j ∈ (Set.univ : Set (SiteCell N L 1))) (Q : Finset (SiteCell N L 1))
          (x : SiteCell N L 1 → Seat → su2Subgroup),
          (∀ i ∈ Q, x ∈ cleanCells isClosed_su2Subgroup ρ Set.univ
            (fun c _ ↦ cellsFrom p₀ c) i) →
          Nonempty (GapAndFall
            (ballPot hρ hu (reference_const (siteTower R A B 2 3) p₀) hJ χ κ m a W Q x)
            (ballLower hρ hu (reference_const (siteTower R A B 2 3) p₀) hJ Q x)
            (ballUpper hρ hu (reference_const (siteTower R A B 2 3) p₀) hJ Q x)
            (rimOf (siteTower R A B 2 3) c Q (CellCoord dim2) w)
            (fun i ↦ (i.1 : SiteCell N L 1)) δ g₀ h₀ k₀) := by
  obtain ⟨J₁, hJ₁⟩ := exists_small_reference a₁ a₂
  obtain ⟨J₂, hJ₂⟩ := exists_doublings (sideNumber α₁ α₂) 0
  refine ⟨max (max J₁ J₂) 2, ?_⟩
  intro J N L R w _ _ A B κ c₀ m a u ρ W p₀ hρ hu δ g₀ h₀ k₀ hJ hL hR hw hN hm ha hu0 hκ hκ' hr hW
    hp δ0 hδ hg hh hk c hc hJc Q x hx
  have j1 : J₁ ≤ J := (le_max_left J₁ J₂).trans ((le_max_left _ 2).trans hJ)
  have j2 : J₂ ≤ J := (le_max_right J₁ J₂).trans ((le_max_left _ 2).trans hJ)
  have j3 : 2 ≤ J := (le_max_right _ 2).trans hJ
  have hside : sideNumber α₁ α₂ ≤ (L 0 : ℝ) := by
    have h1 := hJ₂ J j2
    rw [pow_zero, mul_one] at h1
    rw [hL 0]
    exact h1
  have n4 : 4 ≤ 2 ^ J := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) j3
  have hw16 : (16 : ℝ) ≤ w := by
    have h1 : 16 ≤ w := le_trans (by omega) hw
    exact_mod_cast h1
  have hN3 : ∀ μ, 3 ≤ side N L 0 μ := fun μ ↦ le_trans (by omega) (hN μ)
  have hN4 : ∀ μ, 4 ≤ side N L 0 μ := fun μ ↦ le_trans (by omega) (hN μ)
  have hL0 : 0 < L 0 := Nat.pos_of_ne_zero (NeZero.ne (L 0))
  have hL0' : (0 : ℝ) < L 0 := Nat.cast_pos.mpr hL0
  have hNf : ∀ μ, side N L 1 μ = L 0 * side N L 0 μ := side_succ N L 0
  obtain ⟨b1, b2⟩ := box_numbers a₁ a₂ (mul_inv_cancel₀ hL0'.ne') (inv_pos.mpr hL0') hside
    (hρ 0).1.le hr
  have ε0 : (0 : ℝ) ≤ (L 0 : ℝ)⁻¹ ^ 32 := pow_nonneg (inv_nonneg.mpr hL0'.le) _
  -- a tower of one step has no finer cells
  have hf : (siteTower R A B 2 3 : Cells (SiteCell N L 1)).fine c = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun y hy ↦ ?_
    have h1 : c.step < y.step := (mem_fine.mp hy).1
    rw [step_eq, step_eq] at h1
    exact lt_irrefl 0 h1
  obtain ⟨e, he⟩ := ballPot_eq_coordPot (hρ := hρ) (hu := hu)
    (hp := reference_const (siteTower R A B 2 3) p₀) (hJ := hJc) (Q := Q) (x := x) hN3 hf hm ha
      hu0 W
  have hbox : ∀ z ∈ box
      (ballLower hρ hu (reference_const (siteTower R A B 2 3) p₀) hJc Q x)
      (ballUpper hρ hu (reference_const (siteTower R A B 2 3) p₀) hJc Q x),
      ∀ q, z q ∈ Set.Icc (-ρ 0) (ρ 0) := fun z hz q ↦ by
    have h1 := hz q
    rwa [(lower_ball q).1, (lower_ball q).2] at h1
  have hnorm : ∀ z ∈ box
      (ballLower hρ hu (reference_const (siteTower R A B 2 3) p₀) hJc Q x)
      (ballUpper hρ hu (reference_const (siteTower R A B 2 3) p₀) hJc Q x),
      ∀ i, ‖scatter (coordEm ((siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c \ Q)) z i‖ ≤
        1 / 20 := fun z hz ↦
    norm_scatter_le (coordEm_injective hN3 _) (fun j ↦ abs_le.mpr (hbox z hz j)) b1
  -- the configuration is near the reference at all coarse sites near the cell
  have hnr : ∀ z ∈ box
      (ballLower hρ hu (reference_const (siteTower R A B 2 3) p₀) hJc Q x)
      (ballUpper hρ hu (reference_const (siteTower R A B 2 3) p₀) hJc Q x),
      ∀ y : Site4D (side N L 0), dist c.pos (place N L 0 y) ≤ w + 5 →
        NearRef (L 0) y ((L 0 : ℝ)⁻¹ ^ 32) (chartPoint (ballBase (fun c _ ↦ cellsFrom p₀ c)
          ((siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c \ Q) x)
            (scatter (coordEm ((siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c \ Q)) z))
              p₀ := fun z hz y hy ↦ by
    rw [← stepCells_ballPoint (hρ := hρ) (hu := hu)
      (hp := reference_const (siteTower R A B 2 3) p₀) (hJ := hJc) hN3 z]
    refine nearRef_of_boxes ε0 b1 b2 fun a' ha' ↦ ball_in_boxes hx hz ((mem_ball_one hR).mpr ?_)
    change dist a'.pos c.pos ≤ 2 * w
    have h1 := dist_triangle_right a'.pos c.pos (place N L 0 y)
    linarith only [h1, ha', hy, hw16]
  refine ⟨{
    V := coordPot (L 0) κ (α₂ * κ / (2 * (L 0 : ℝ) ^ 2)) (α₁ * κ / 4) κ W
      (ballBase (fun c _ ↦ cellsFrom p₀ c)
        ((siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c \ Q) x)
      (slotsOf ((siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c \ Q))
      (coordEm ((siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c \ Q))
    G := fun _ ↦ e
    k := fun _ _ ↦ 0
    parts := fun z hz ↦ he z (hbox z hz)
    smooth := fun z hz ↦ contDiffAt_coordPot (hnorm z hz)
    gap := fun z hz v hv ↦ ?_
    fall := fun z hz i ↦ ?_
    table_nonneg := fun _ _ ↦ le_rfl
    table_symm := fun _ _ ↦ rfl
    mixed := fun _ _ s t _ _ _ _ _ ↦ le_of_eq (by simp)
    table_fall := fun _ ↦ by simpa using hk }⟩
  · -- the gap
    have hmove : ∀ y : Site4D (side N L 0),
        Moves (L 0) (scatter (coordEm ((siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c \ Q))
          v) y → dist c.pos (place N L 0 y) ≤ w + 3 := by
      intro y hy
      obtain ⟨q, hq, h1⟩ := exists_moving_coord hy
      have h2 : dist (q.1 : SiteCell N L 1) c ≤ w := by
        by_contra h3
        exact hq (hv q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, not_le.mp h3⟩))
      have h3 : dist (q.1 : SiteCell N L 1).pos c.pos ≤ w := h2
      have h4 := dist_triangle_left c.pos (place N L 0 y) (q.1 : SiteCell N L 1).pos
      linarith only [h1, h3, h4]
    have h1 := gap_near_reference (V := W) (p := p₀)
      (P := ballBase (fun c _ ↦ cellsFrom p₀ c)
        ((siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c \ Q) x)
      (A := slotsOf ((siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c \ Q))
      a₁ a₂ hL0 hNf hN4 hside hκ hκ' (coordEm_injective hN3 _)
      (fun j y z' h ↦ near_of_coord j h) (hnorm z hz) (u := v) fun y hy ↦ ?_
    · exact (mul_le_mul_of_nonneg_right hg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans h1
    · have h2 : dist c.pos (place N L 0 y) ≤ w + 4 := by
        rcases hy with h3 | ⟨ν, h3⟩
        · exact (hmove y h3).trans (by linarith only)
        · have h4 := hmove _ h3
          have h5 := dist_next_coarse y ν
          have h6 := dist_triangle c.pos (place N L 0 (shiftSite4D y ν)) (place N L 0 y)
          linarith only [h4, h5, h6]
      refine ⟨hJ₁ J N L R w A B W p₀ j1 hL hR hw hN hW hp c hc y h2,
        hnr z hz y (h2.trans (by linarith only)), fun ν ↦ hnr z hz _ ?_⟩
      have h5 := dist_next_coarse y ν
      have h6 := dist_triangle_right c.pos (place N L 0 (shiftSite4D y ν)) (place N L 0 y)
      linarith only [h2, h5, h6]
  · -- the rows
    have h1 := rows_everywhere (V := W)
      (P := ballBase (fun c _ ↦ cellsFrom p₀ c)
        ((siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c \ Q) x)
      (A := slotsOf ((siteTower R A B 2 3 : Cells (SiteCell N L 1)).ball c \ Q))
      a₁ a₂ hL0 hNf hN4 hside hκ (coordEm_injective hN3 _) (hnorm z hz)
      (x := fun q ↦ (q.1 : SiteCell N L 1)) δ0 (R := 8) dist_coord_le i
    refine h1.trans (le_trans ?_ hh)
    have h2 : Real.exp (δ * 8) ≤ 3 := by
      refine (Real.exp_le_exp.mpr (by linarith only [hδ] : δ * 8 ≤ 1)).trans ?_
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    have h3 : 0 ≤ κ ^ 2 * (L 0 : ℝ) ^ 13 := mul_nonneg (sq_nonneg _) (pow_nonneg hL0'.le _)
    rw [mul_comm 3]
    exact mul_le_mul_of_nonneg_left h2 h3

end Ball

/-! ## 5. The pulls of the own frames as weights for the turns of the sites -/

section Pulls

variable {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)} [CompactSpace H]

/-- THE PULL OF ONE SEAT, divided by its mean over all turns of the site: the mean is a number. -/
theorem turnLog_single {s : H → ℝ} (hs : Continuous s) (κ : ℝ) (o₀ : Seat) (t : Seat → H) :
    turnLog (seatExp s (Pi.single o₀ κ)) t =
      -(κ * s (t o₀)) + Real.log (∫ g : H, Real.exp (κ * s g) ∂probHaar H) := by
  have h1 : ∀ t : Seat → H, seatExp s (Pi.single o₀ κ) t = Real.exp (κ * s (t o₀)) := fun t ↦ by
    unfold seatExp
    refine congrArg Real.exp ((Finset.sum_eq_single o₀ (fun o _ h ↦ ?_) fun h ↦
      absurd (Finset.mem_univ o₀) h).trans ?_)
    · rw [Pi.single_eq_of_ne h, zero_mul]
    · rw [Pi.single_eq_same]
  have h2 : ∫ g : H, seatExp s (Pi.single o₀ κ) (fun o ↦ g * t o) ∂probHaar H =
      ∫ g : H, Real.exp (κ * s g) ∂probHaar H := by
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun g ↦ h1 _)) ?_
    exact integral_mul_right_eq_self (μ := probHaar H) (fun g ↦ Real.exp (κ * s g)) (t o₀)
  have h3 : 0 < ∫ g : H, Real.exp (κ * s g) ∂probHaar H :=
    integral_pos_cont (Real.continuous_exp.comp (continuous_const.mul hs)) fun _ ↦ Real.exp_pos _
  unfold turnLog
  rw [h1, h2, Real.log_div (Real.exp_pos _).ne' h3.ne', Real.log_exp]
  ring

/-- The pull of one seat is a multiple of the character of the frame at the seat, up to a number. -/
theorem exists_turnLog_single {s : H → ℝ} (hs : Continuous s) (κ : ℝ) (o₀ : Seat) :
    ∃ c : ℝ, ∀ t : Seat → H,
      turnLog (seatExp s (Pi.single o₀ κ)) t = -(κ * s (t o₀)) + c :=
  ⟨_, turnLog_single hs κ o₀⟩

/-- **THE PULL OF THE OWN FRAME OF A SITE OF SU(2)** is the sharpness times the square of its
distance from the unit, up to a number. -/
theorem exists_tracePull_eq (κ : ℝ) : ∃ c₀ : ℝ, ∀ t : Seat → su2Subgroup,
    tracePull (Pi.single (fun _ ↦ 1) κ) t = κ * ‖quat (t fun _ ↦ 1) - 1‖ ^ 2 + c₀ := by
  obtain ⟨c, hc⟩ := exists_turnLog_single (H := su2Subgroup) (s := trace2)
    (continuous_charPlaq SU2Group su2FundRep) κ fun _ ↦ 1
  refine ⟨c - κ * 2, fun t ↦ ?_⟩
  have h2 : trace2 (t fun _ ↦ 1) = 2 - ‖quat (t fun _ ↦ 1) - 1‖ ^ 2 := charPlaq_eq_two_sub _
  refine (hc t).trans ?_
  rw [h2]
  ring

end Pulls

/-! ## 6. The law of one block step in one ball, in powers of the side -/

section Law

/-- **THE LAW OF ONE BLOCK STEP OVER WILSON'S WEIGHT HAS THE TWO PROPERTIES OF ONE BALL.** One
framed block step of the side `L 0 = 2 ^ J` in SU(2) with radii of `w` blocks and a coupling `κ` of
at least `L ^ 106`. The power `P` pays the coupling: `κ L ^ 14 ≤ L ^ P`. The coarse field `W` has
plaquettes of at most `1 / L ^ 44` off two sets, and the reference is a pair that saves nothing in
the windows off the two sets. Then in every ball of a good cell, at every outside, the chance of a
rough ball is at most the third power of `1 / L ^ (8 D + 17)`, and whatever cells are known the
effective potential has the gap `κ / L ^ P` and rows of at most `κ L ^ P`. -/
theorem lawInPowers_one {α₁ α₂ : ℝ} (a₁ : 0 < α₁) (a₂ : 0 < α₂) (D P : ℕ) (hP : 18 ≤ P) :
    ∃ J₀ : ℕ, ∀ (J : ℕ) (N : Fin 4 → ℕ) (L w : ℕ → ℕ) [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]
      (A B : Finset (Site4D (side N L 0))) (κ c₀ : ℝ) (m a : ℕ → ℝ)
      (u : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → su2Subgroup) → ℝ) (ρ : ℕ → ℝ)
      (W : Link4D (side N L 0) → SU2Group) (p₀ : StepCell (side N L 1) (side N L 0) → SU2Group)
      (hρ : ∀ j, SmallSide su2Subgroup isClosed_su2Subgroup (ρ j))
      (hu : ∀ j z, Continuous (u j z)),
      J₀ ≤ J → (∀ i, L i = 2 ^ J) → SlowSides D L w → 2 * 2 ^ J + 8 ≤ w 0 →
      (∀ μ, 4 * 2 ^ J + 4 ≤ side N L 0 μ) → m 0 = α₂ * κ / (2 * (L 0 : ℝ) ^ 2) →
      a 0 = α₁ * κ / 4 → (∀ y t, u 0 y t = κ * ‖quat (t fun _ ↦ 1) - 1‖ ^ 2 + c₀) →
      (∀ j z, @TurnWeight su2Subgroup _ _ _ _ (matrixSets su2Subgroup)
        (borelSpace_matrixSets su2Subgroup) (turnDensity u j z)) →
      (L 0 : ℝ) ^ 106 ≤ κ → κ * (L 0 : ℝ) ^ 14 ≤ (L 0 : ℝ) ^ P → κ ≤ Real.exp (L 0) →
      ρ 0 = 3 * (L 0 : ℝ)⁻¹ ^ 33 → SmallOff A B W ((L 0 : ℝ)⁻¹ ^ 44) →
      LeastOff α₁ α₂ (L 0) A B W p₀ →
        LawInPowers (T := 1) (A := A) (B := B) (w := w) D P (fun _ ↦ κ) (J := Set.univ) hρ hu
          (reference_const (siteTower (radii L w) A B 2 3) p₀) (fun _ _ j _ ↦ Set.mem_univ j)
            trace2 κ m a W := by
  obtain ⟨J₁, hJ₁⟩ := rareHere_borel a₁ a₂ D
  obtain ⟨J₂, hJ₂⟩ := gapAndFall_one a₁ a₂
  refine ⟨max (max J₁ J₂) 3, ?_⟩
  intro J N L w _ _ A B κ c₀ m a u ρ W p₀ hρ hu hJ hL hslow hw hN hm ha hu0 hψ hκ hκP hκ' hr hW hp
  have j1 : J₁ ≤ J := (le_max_left J₁ J₂).trans ((le_max_left _ 3).trans hJ)
  have j2 : J₂ ≤ J := (le_max_right J₁ J₂).trans ((le_max_left _ 3).trans hJ)
  have j3 : 3 ≤ J := (le_max_right _ 3).trans hJ
  have l8 : (8 : ℝ) ≤ L 0 := by
    have h1 : 8 ≤ L 0 := by
      rw [hL 0]
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) j3
    exact_mod_cast h1
  have l0 : (0 : ℝ) < L 0 := by linarith only [l8]
  have l1 : (1 : ℝ) ≤ L 0 := by linarith only [l8]
  have hR : radii L w 0 = w 0 * L 0 := rfl
  have hκ0 : 0 < κ := (pow_pos l0 _).trans_le hκ
  have lP : (0 : ℝ) < (L 0 : ℝ) ^ P := pow_pos l0 P
  have hlev : ∀ c : SiteCell N L 1,
      (siteTower (radii L w) A B 2 3 : Cells (SiteCell N L 1)).lev c = 0 := step_eq
  refine ⟨fun y hy ↦ ?_, fun c hc Q hQ hcQ x hx ↦ ?_⟩
  · -- the chance of a rough ball
    have hR₀ : ∀ z t, turnDensity u 0 z t =
        ENNReal.ofReal (Real.exp (-c₀)) * pull κ (t fun _ ↦ 1) := fun z t ↦ by
      unfold turnDensity pull
      rw [hu0, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine congrArg ENNReal.ofReal (congrArg Real.exp ?_)
      ring
    have h1 := hJ₁ (matrixSets su2Subgroup) (borelSpace_matrixSets su2Subgroup) J N L (radii L w)
      (w 0) A B κ m a (turnDensity u) (ENNReal.ofReal (Real.exp (-c₀))) ρ W p₀ j1 hL hR hw hN hm
      ha hψ ENNReal.ofReal_ne_top hR₀ hκ hκ' hr.ge hW
      hp (fun c ↦ (Nat.mul_le_mul_left 8 ((card_siteBall_le (radii L w) A B (Nat.le_succ 2) c).trans
        (le_of_eq (congrArg (matesCount (radii L w) 3 1) (step_eq c))))).trans
          (hslow.eight_mates_le 0)) y hy
    rw [hlev y]
    exact h1
  · -- the gap and the rows
    have hinv : (L 0 : ℝ)⁻¹ ^ 17 = ((L 0 : ℝ) ^ 17)⁻¹ := inv_pow _ _
    have hP17 : 8 * (L 0 : ℝ) ^ 17 ≤ (L 0 : ℝ) ^ P := by
      calc 8 * (L 0 : ℝ) ^ 17 ≤ L 0 * (L 0 : ℝ) ^ 17 :=
            mul_le_mul_of_nonneg_right l8 (pow_nonneg l0.le _)
        _ = (L 0 : ℝ) ^ 18 := by ring
        _ ≤ (L 0 : ℝ) ^ P := pow_le_pow_right₀ l1 hP
    have hP1 : 8 ≤ (L 0 : ℝ) ^ P := by
      refine le_trans ?_ hP17
      have h1 : 1 ≤ (L 0 : ℝ) ^ 17 := one_le_pow₀ l1
      linarith only [h1]
    have h1 := hJ₂ J N L (radii L w) (w 0) A B κ c₀ m a u ρ W p₀ hρ hu (1 / (L 0 : ℝ) ^ P)
      (κ / (L 0 : ℝ) ^ P) (κ * (L 0 : ℝ) ^ P) (κ / (2 * (L 0 : ℝ) ^ P)) j2 hL hR hw hN hm ha hu0
      ((pow_le_pow_right₀ l1 (by norm_num)).trans hκ) hκ' hr.le hW hp
      (div_nonneg zero_le_one lP.le) (by rwa [mul_one_div, div_le_one lP]) (by
        rw [hinv, ← div_eq_mul_inv, div_div]
        refine div_le_div_of_nonneg_left hκ0.le (mul_pos (pow_pos l0 _) (by norm_num)) ?_
        rw [mul_comm]
        exact hP17) (by
        calc 3 * (κ ^ 2 * (L 0 : ℝ) ^ 13) ≤ L 0 * (κ ^ 2 * (L 0 : ℝ) ^ 13) :=
              mul_le_mul_of_nonneg_right (by linarith only [l8])
                (mul_nonneg (sq_nonneg _) (pow_nonneg l0.le _))
          _ = κ * (κ * (L 0 : ℝ) ^ 14) := by ring
          _ ≤ κ * (L 0 : ℝ) ^ P := mul_le_mul_of_nonneg_left hκP hκ0.le)
      (div_nonneg hκ0.le (mul_nonneg zero_le_two lP.le)) c hc (fun j _ ↦ Set.mem_univ j) Q x
      fun i hi ↦ hx i (Finset.mem_union_left _ hi)
    have h2 : spacing L (radii L w) 0 = w 0 := spacing_radii hR
    rw [hlev c]
    rw [← h2] at h1
    have h3 : ((scale L 0 : ℕ) : ℝ) / (L 0 : ℝ) ^ P = 1 / (L 0 : ℝ) ^ P := by
      rw [scale_zero, Nat.cast_one]
    change Nonempty (GapAndFall
      (ballPot hρ hu (reference_const (siteTower (radii L w) A B 2 3) p₀)
        (fun j _ ↦ Set.mem_univ j) χ κ m a W Q x) _ _ _ _ (((scale L 0 : ℕ) : ℝ) / (L 0 : ℝ) ^ P)
          _ _ _)
    rw [h3]
    exact h1

end Law

end

end Aperanton.TheBallOfAGoodCellOfABlockStepHasAGapAndFallingRowsAtEveryOutside4D
