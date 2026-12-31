/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheGapAndTheRowsOfTheBlockPotentialInCoordinates4D
import Aperanton.TheBallOfAGoodCellOfABlockStepIsRarelyRoughAtEveryOutside4D
/-!
# The effective potential of a tower of one step is the block potential in coordinates

Namespace `Aperanton.TheEffectivePotentialOfATowerOfOneStepIsTheBlockPotentialInCoordinates4D`.

## What it binds

One framed block step over Wilson's weight in SU(2), written as a tower of one step with the cells
of root 3087, in the exponential charts of the cells round reference values. For a ball of cells of
which some are known, the exchange of outsides reads the potential of the charts less the logarithm
of the weight integrated over the finer cells. The other side is the potential of the block step as
a function of all fine links and all frames, in the coordinates of the product of the charts.

## What it proves

1. `stepPot_eq_neg_log`: THE POTENTIAL OF A BLOCK STEP IS MINUS THE LOGARITHM OF ITS WEIGHT, with
   the energy that holds the own frames, up to a number.
2. `ballPot_eq`: a tower of one step has no finer cells, so the effective potential of a ball is the
   sum of the potentials of the charts less the logarithm of the density.
3. `coordEm_injective`: the coordinates of the cells stand at different places of the charts of the
   block step, on a coarse torus with sides of at least three.
4. `stepCells_ballPoint`: THE FIELD IN A BALL IS A POINT OF THE PRODUCT OF THE CHARTS OF THE BLOCK
   STEP, round the reference values at the free cells and the outside values at all others.
5. `ballPot_eq_coordPot`: THE EFFECTIVE POTENTIAL OF A BALL IS THE POTENTIAL OF THE BLOCK STEP IN
   COORDINATES, up to a number that depends on the outside alone.

## The proof

The frames at the seats of one fine site are those of different coarse sites, so every coordinate of
a cell is one coordinate of the chart of one variable of the block step. The pulls of the own frames
at the free sites stand in the measure of the cells, those at the other sites are numbers, and
together they are the energy that holds the own frames.

## The row

The gap and the rows of the second derivatives are proved for the potential of the block step in
coordinates. The second input of the exchange of outsides asks them of the effective potential of a
ball. This module makes the two one function up to a number.

## The constants at the values the hypotheses force

No constant enters. The number of `ballPot_eq_coordPot` drops out of all derivatives and of all
mixed differences.

## The controls

With no free cell the coordinates are none and both sides are numbers. The forged claim leaves out
that the sides of the coarse torus are at least three: on a coarse torus with one site a side all
seats of a fine site give one frame, and different coordinates stand at one place.

## The field it works towards

The exchange of outsides across a clean layer of the coarse field of one block step over Wilson's
weight (roots 2982, 3002), in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`log_wilson`; `log_frameDensity`; `stepPot_eq_neg_log`; `cellPot`; `cellPot_site`; `cellPot_link`;
`ballPoint`; `ballLower`; `ballUpper`; `cellDensity`; `sets_eq_borel`; `cellDensity_eq`; `ballPot`;
`ballPoint_site`; `ballPoint_link`; `ballPoint_off`; `lower_ball`; `ballPoint_mem`; `ballPot_eq`;
`coordSlot`; `coordEm`; `coordEm_cases`; `coordEm_injective`; `scatter_entry`; `scatter_site`;
`scatter_link`; `scatter_off_link`; `scatter_off_frame`; `stepCells_far`; `stepCells_own`;
`ballBase`; `stepCells_ballPoint`; `turnPart`; `sum_turnPart`; `slotsOf`; `sum_slotsOf`;
`neg_log_expDensity`; `cellPot_split`; `ballPot_eq_coordPot`.

## The domain of the statements

SU(2); every coarse torus with sides of at least three; every ball of cells, every set of known
cells, every outside; reference values that are read off coarser cells; every coarse field.
-/

set_option autoImplicit false

namespace Aperanton.TheEffectivePotentialOfATowerOfOneStepIsTheBlockPotentialInCoordinates4D



noncomputable section

open MeasureTheory Function
open scoped ENNReal
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (charPlaq_eq_two_sub)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (coarseOf
  NearBlock cubeLinks blockWeight frameDensity frameEnergy frameDensity_pos linkLaw linkLaw_pos)
open Aperanton.LinksAndFramesOfATowerAsCells4D (blockOf Beside beside_self)
open Aperanton.TowerWithASideForEachStep4D
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D (frames siteEnergy siteNorm
  siteNorm_pos integral_frames)
open Aperanton.OneCellForTheFramesOfASite4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D Cells
open Aperanton.FourFunctionsOfInterpolatedPoints4D (box)
open Aperanton.CleanBallInCharts4D (Coord cleanAt put put_mem put_off put_mem_set chartPot lower
  upper)
open Aperanton.FinerWeightInTheMiddleOfABall4D (expo finerLog prod_expo)
open Aperanton.TowerWithWeightsForTheTurnsOfItsSites4D (coarseAt coarseAt_seat cellLaw)
open Aperanton.EffectiveWeightOfATowerFromBowls4D (logFactor prod_expo_logFactor)
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
  (StepCell fieldOf framesOf cellWeight)
open Aperanton.TheWeightOfABlockStepWithFramesIsTheExponentialOfItsEnergiesUpToCountedNumbers4D
  (stepWeight)
open Aperanton.TheCellsOfABlockStepArePaidByTheirFramedLinksLinesAndOwnFramesOverThreeFields4D
  (framesAt)
open Aperanton.OneBlockStepWithItsNormalisersIsConvexInAllLinksAndFramesUpToItsDefects4D (stepPart)
open Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D (Tangent2 chartE
  chartE_zero)
open Aperanton.ThePotentialOfOneBlockStepHasAGapInChartsWhereItsCellsAreRegular4D (stepPot
  chartPoint)
open Aperanton.TheGapAndTheRowsOfTheBlockPotentialInCoordinates4D (dim2 scatter scatter_eq_zero
  coordPot)
open Aperanton.AChanceForABlockStepIsOneForTheCellsOfATowerOfOneStep4D
open Aperanton.TheBallOfAGoodCellOfABlockStepIsRarelyRoughAtEveryOutside4D (near_coarseAt)
open Aperanton.LieExpHaarJacobian4D
open Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
  (negLogJac)
open Aperanton.ExponentialChartsOfCells4D
open Aperanton.TowerInExponentialCharts4D

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## 1. The potential of a block step is the logarithm of its weight -/

section Logarithm

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- Wilson's weight of the fine field, as a sum of squares of defects. -/
theorem log_wilson (κ : ℝ) (U : Link4D Nf → SU2Group) : Real.log (wilsonBoltzmann4D χ κ U) =
    κ * ∑ _p : Plaquette4D Nf, (2 : ℝ) - κ * ∑ p, ‖quat (plaquetteHolonomy4D U p) - 1‖ ^ 2 := by
  unfold wilsonBoltzmann4D wilsonAction4D
  rw [Real.log_exp, ← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg (κ * ·) (Finset.sum_congr rfl fun p _ ↦ charPlaq_eq_two_sub _)

/-- The density of the frames and of the coarse field, as a sum over the coarse sites and links. -/
theorem log_frameDensity (m a : ℝ) (L : ℕ) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (V : Link4D Nc → SU2Group) :
    Real.log (frameDensity χ (cubeLinks L) m a L (blockWeight L) U r V) =
      -∑ y, (m * siteEnergy χ (cubeLinks L y) U (framesAt r y) +
        Real.log (siteNorm χ m (cubeLinks L y) U)) -
          ∑ ℓ, -Real.log (linkLaw χ a L (blockWeight L) U r ℓ (V ℓ)) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have q1 : ∀ ℓ, 0 < linkLaw χ a L (blockWeight L) U r ℓ (V ℓ) := fun ℓ ↦
    linkLaw_pos hs a L (blockWeight L) U r ℓ (V ℓ)
  have q2 : ∀ y : Site4D Nc, 0 < siteNorm χ m (cubeLinks L y) U := fun y ↦
    siteNorm_pos hs m (cubeLinks L y) U
  have p1 : 0 < ∏ ℓ, linkLaw χ a L (blockWeight L) U r ℓ (V ℓ) := Finset.prod_pos fun ℓ _ ↦ q1 ℓ
  have p2 : 0 < ∏ y : Site4D Nc, siteNorm χ m (cubeLinks L y) U := Finset.prod_pos fun y _ ↦ q2 y
  have l1 : Real.log (∏ ℓ, linkLaw χ a L (blockWeight L) U r ℓ (V ℓ)) =
      ∑ ℓ, Real.log (linkLaw χ a L (blockWeight L) U r ℓ (V ℓ)) :=
    Real.log_prod fun ℓ _ ↦ (q1 ℓ).ne'
  have l2 : Real.log (∏ y : Site4D Nc, siteNorm χ m (cubeLinks L y) U) =
      ∑ y : Site4D Nc, Real.log (siteNorm χ m (cubeLinks L y) U) :=
    Real.log_prod fun y _ ↦ (q2 y).ne'
  have e3 : frameEnergy χ (cubeLinks L) U r =
      ∑ y, siteEnergy χ (cubeLinks L y) U (framesAt r y) := rfl
  unfold frameDensity
  rw [integral_frames, Real.log_div (mul_pos (Real.exp_pos _) p1).ne' p2.ne',
    Real.log_mul (Real.exp_pos _).ne' p1.ne', Real.log_exp, l1, l2, e3, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_neg_distrib]
  ring

/-- **THE POTENTIAL OF A BLOCK STEP IS MINUS THE LOGARITHM OF ITS WEIGHT**, with the energy that
holds the own frames, up to a number. -/
theorem stepPot_eq_neg_log (α₁ α₂ κ b : ℝ) (L : ℕ) (V : Link4D Nc → SU2Group)
    (x : StepCell Nf Nc → SU2Group) :
    stepPot L κ (α₂ * κ / (2 * (L : ℝ) ^ 2)) (α₁ * κ / 4) b V x =
      -Real.log (cellWeight α₁ α₂ κ L V x) +
        b * ∑ z, ‖quat (framesOf x (coarseOf L z, z)) - 1‖ ^ 2 +
          κ * ∑ _p : Plaquette4D Nf, (2 : ℝ) := by
  have hs := continuous_charPlaq SU2Group su2FundRep
  have e1 : cellWeight α₁ α₂ κ L V x = wilsonBoltzmann4D χ κ (fieldOf x) *
      frameDensity χ (cubeLinks L) (α₂ * κ / (2 * (L : ℝ) ^ 2)) (α₁ * κ / 4) L (blockWeight L)
        (fieldOf x) (framesOf x) V := rfl
  have w1 : 0 < wilsonBoltzmann4D χ κ (fieldOf x) := Real.exp_pos _
  have w2 : 0 < frameDensity χ (cubeLinks L) (α₂ * κ / (2 * (L : ℝ) ^ 2)) (α₁ * κ / 4) L
      (blockWeight L) (fieldOf x) (framesOf x) V := frameDensity_pos hs _ _ _ _ _ _ _ _
  rw [e1, Real.log_mul w1.ne' w2.ne', log_wilson, log_frameDensity]
  unfold stepPot stepPart
  ring

end Logarithm

/-! ## 2. The charts of the cells of a tower of one step -/

section Charts

variable {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)} [CompactSpace H]
  {hc : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))} {N : Fin 4 → ℕ} {L : ℕ → ℕ}
  {ρ : ℕ → ℝ} {u : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → H) → ℝ}

/-- THE POTENTIAL OF THE CHART OF A CELL round the values `p`. -/
def cellPot (hρ : ∀ j, SmallSide H hc (ρ j)) (hu : ∀ j z, Continuous (u j z))
    (c : SiteCell N L 1) (p : Seat → H) (w : CellCoord (lieDimSubgroup H hc) c → ℝ) : ℝ :=
  (cellChart hρ hu c p).v w

/-- For a site: the Jacobians at all seats and the potential of the turns of the site. -/
theorem cellPot_site (hρ : ∀ j, SmallSide H hc (ρ j)) (hu : ∀ j z, Continuous (u j z))
    (z : Site4D (side N L 1)) (p : Seat → H)
    (w : (_ : Seat) × Fin (lieDimSubgroup H hc) → ℝ) :
    cellPot hρ hu (siteAt z) p w = ∑ o, -Real.log (expDensity H hc fun k ↦ w ⟨o, k⟩) +
      u 0 z fun o ↦ expAt H hc (fun k ↦ w ⟨o, k⟩) * p o := by
  have h1 : cellPot hρ hu (siteAt z) p w =
      (density (product fun o : Seat ↦ expChartAt (hρ 0) (p o)) (hu 0 z).measurable).v w := rfl
  have h2 : (density (product fun o : Seat ↦ expChartAt (hρ 0) (p o)) (hu 0 z).measurable).v w =
      (product fun o : Seat ↦ expChartAt (hρ 0) (p o)).v w +
        u 0 z ((product fun o : Seat ↦ expChartAt (hρ 0) (p o)).χ w) := rfl
  have h3 : (product fun o : Seat ↦ expChartAt (hρ 0) (p o)).v w =
      ∑ o, (expChartAt (hρ 0) (p o)).v fun k ↦ w ⟨o, k⟩ := rfl
  rw [h1, h2, h3]
  rfl

/-- For a link: one Jacobian. -/
theorem cellPot_link (hρ : ∀ j, SmallSide H hc (ρ j)) (hu : ∀ j z, Continuous (u j z))
    (e : Link4D (side N L 1)) (p : Seat → H) (w : Fin (lieDimSubgroup H hc) → ℝ) :
    cellPot hρ hu (linkAt e) p w = -Real.log (expDensity H hc w) := rfl

variable [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] {C : Cells (SiteCell N L 1)}
  {J : Set (SiteCell N L 1)} {p : SiteCell N L 1 → (SiteCell N L 1 → Seat → H) → Seat → H}
  {c : SiteCell N L 1}

/-- THE FIELD IN A BALL: the values of the charts at the cells of the ball that are not known, and
`x` at all other cells. -/
def ballPoint (hρ : ∀ j, SmallSide H hc (ρ j)) (hu : ∀ j z, Continuous (u j z))
    (hp : Reference C p) (hJ : ∀ j ∈ C.ball c, j ∈ J) (Q : Finset (SiteCell N L 1))
    (x : SiteCell N L 1 → Seat → H)
    (z : Coord (C.ball c \ Q) (CellCoord (lieDimSubgroup H hc)) → ℝ) :
    SiteCell N L 1 → Seat → H := put (ballCharts hρ hu hp hJ Q x) x z

/-- THE LOWER CORNER OF THE BOX OF A BALL. -/
def ballLower (hρ : ∀ j, SmallSide H hc (ρ j)) (hu : ∀ j z, Continuous (u j z))
    (hp : Reference C p) (hJ : ∀ j ∈ C.ball c, j ∈ J) (Q : Finset (SiteCell N L 1))
    (x : SiteCell N L 1 → Seat → H) :
    Coord (C.ball c \ Q) (CellCoord (lieDimSubgroup H hc)) → ℝ :=
  lower (ballCharts hρ hu hp hJ Q x)

/-- THE UPPER CORNER OF THE BOX OF A BALL. -/
def ballUpper (hρ : ∀ j, SmallSide H hc (ρ j)) (hu : ∀ j z, Continuous (u j z))
    (hp : Reference C p) (hJ : ∀ j ∈ C.ball c, j ∈ J) (Q : Finset (SiteCell N L 1))
    (x : SiteCell N L 1 → Seat → H) :
    Coord (C.ball c \ Q) (CellCoord (lieDimSubgroup H hc)) → ℝ :=
  upper (ballCharts hρ hu hp hJ Q x)

/-- THE DENSITY OF THE FIELDS OF THE CELLS, read with the measurable sets of the matrices. -/
def cellDensity (s : H → ℝ) (β : ℝ) (m a : ℕ → ℝ) (W : Link4D (side N L 0) → H)
    (X : SiteCell N L 1 → Seat → H) : ℝ := siteDensity s β m a W X

/-- The measurable sets of a group of matrices are those of its open sets. -/
theorem sets_eq_borel (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)) :
    (inferInstance : MeasurableSpace H) = borel H :=
  (inferInstance : BorelSpace H).measurable_eq

/-- The density reads the measurable sets through the open sets alone. -/
theorem cellDensity_eq {ms : MeasurableSpace H} (hb : @BorelSpace H _ ms)
    (s : H → ℝ) (β : ℝ) (m a : ℕ → ℝ) (W : Link4D (side N L 0) → H)
    (X : SiteCell N L 1 → Seat → H) :
    cellDensity s β m a W X = @siteDensity H _ _ _ _ ms hb N L 1 _ _ s β m a W X := by
  have e := hb.measurable_eq.trans (sets_eq_borel H).symm
  subst e
  rfl

/-- THE EFFECTIVE POTENTIAL OF A BALL: the potential of the charts less the logarithm of the weight
integrated over the finer cells. -/
def ballPot (hρ : ∀ j, SmallSide H hc (ρ j)) (hu : ∀ j z, Continuous (u j z))
    (hp : Reference C p) (hJ : ∀ j ∈ C.ball c, j ∈ J) (s : H → ℝ) (β : ℝ) (m a : ℕ → ℝ)
    (W : Link4D (side N L 0) → H) (Q : Finset (SiteCell N L 1)) (x : SiteCell N L 1 → Seat → H)
    (z : Coord (C.ball c \ Q) (CellCoord (lieDimSubgroup H hc)) → ℝ) : ℝ :=
  chartPot (ballCharts hρ hu hp hJ Q x) z -
    finerLog (X := fun _ : SiteCell N L 1 ↦ Seat → H) (cellLaw (turnDensity u))
      (logFactor s β m a W) (C.fine c) (put (ballCharts hρ hu hp hJ Q x) x z)

variable {hρ : ∀ j, SmallSide H hc (ρ j)} {hu : ∀ j z, Continuous (u j z)} {hp : Reference C p}
  {hJ : ∀ j ∈ C.ball c, j ∈ J} {Q : Finset (SiteCell N L 1)} {x : SiteCell N L 1 → Seat → H}
  {z : Coord (C.ball c \ Q) (CellCoord (lieDimSubgroup H hc)) → ℝ}

/-- A free cell of a site has the values of its charts. -/
theorem ballPoint_site {y : Site4D (side N L 1)} (h : siteAt y ∈ C.ball c \ Q) (o : Seat) :
    ballPoint hρ hu hp hJ Q x z (siteAt y) o = expAt H hc (fun k ↦ z ⟨⟨siteAt y, h⟩,
      (⟨o, k⟩ : (_ : Seat) × Fin (lieDimSubgroup H hc))⟩) * p (siteAt y) x o := by
  have e := put_mem (ballCharts hρ hu hp hJ Q x) x (z := z) ⟨siteAt y, h⟩
  exact congrFun e o

/-- A free cell of a link has the value of its chart on all seats. -/
theorem ballPoint_link {e : Link4D (side N L 1)} (h : linkAt e ∈ C.ball c \ Q) (o : Seat) :
    ballPoint hρ hu hp hJ Q x z (linkAt e) o = expAt H hc (fun k ↦ z ⟨⟨linkAt e, h⟩,
      (k : Fin (lieDimSubgroup H hc))⟩) * p (linkAt e) x fun _ ↦ 1 := by
  have e := put_mem (ballCharts hρ hu hp hJ Q x) x (z := z) ⟨linkAt e, h⟩
  exact congrFun e o

theorem ballPoint_off {i : SiteCell N L 1} (h : i ∉ C.ball c \ Q) :
    ballPoint hρ hu hp hJ Q x z i = x i := put_off (ballCharts hρ hu hp hJ Q x) x h

/-- The sides of the box are those of the first step. -/
theorem lower_ball (q : Coord (C.ball c \ Q) (CellCoord (lieDimSubgroup H hc))) :
    ballLower hρ hu hp hJ Q x q = -ρ 0 ∧ ballUpper hρ hu hp hJ Q x q = ρ 0 := by
  obtain ⟨⟨j, hj⟩, k⟩ := q
  rcases cell_cases j with ⟨y, rfl⟩ | ⟨e, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- The values in the box lie in the boxes round the reference values. -/
theorem ballPoint_mem (hz : z ∈ box (ballLower hρ hu hp hJ Q x) (ballUpper hρ hu hp hJ Q x))
    {j : SiteCell N L 1} (h : j ∈ C.ball c \ Q) :
    ballPoint hρ hu hp hJ Q x z j ∈ cellBox hc ρ j (p j x) := by
  have h1 := put_mem_set (ballCharts hρ hu hp hJ Q x) x hz ⟨j, h⟩
  rw [cleanAt_cleanCells hp (hJ j (Finset.mem_sdiff.mp h).1) x] at h1
  exact h1

/-- **THE EFFECTIVE POTENTIAL OF A BALL OF A TOWER OF ONE STEP** is the sum of the potentials of the
charts less the logarithm of the density: there are no finer cells. -/
theorem ballPot_eq (hf : C.fine c = ∅) {s : H → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (W : Link4D (side N L 0) → H) :
    ballPot hρ hu hp hJ s β m a W Q x z =
      ∑ j : ↥(C.ball c \ Q), cellPot hρ hu (j : SiteCell N L 1) (p j x) (fun k ↦ z ⟨j, k⟩) -
        Real.log (cellDensity s β m a W (ballPoint hρ hu hp hJ Q x z)) := by
  have e1 : finerLog (X := fun _ : SiteCell N L 1 ↦ Seat → H) (cellLaw (turnDensity u))
      (logFactor s β m a W) (C.fine c) (ballPoint hρ hu hp hJ Q x z) =
        Real.log (siteDensity s β m a W (ballPoint hρ hu hp hJ Q x z)) := by
    unfold finerLog
    rw [hf, lmarginal_empty]
    have h1 := congrFun (prod_expo_logFactor (T := 1) hs β m a W) (ballPoint hρ hu hp hJ Q x z)
    refine congrArg Real.log (Eq.trans (congrArg ENNReal.toReal h1) ?_)
    exact ENNReal.toReal_ofReal (siteDensity_pos hs β m a W _).le
  unfold ballPot
  exact congrArg (chartPot (ballCharts hρ hu hp hJ Q x) z - ·) e1

end Charts

/-! ## 3. The coordinates of the cells as coordinates of the variables of the block step -/

section Coordinates

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ}

/-- The variable of the block step, and the place in its chart, of a coordinate of a cell. -/
def coordSlot : ∀ c : SiteCell N L 1, CellCoord dim2 c →
    StepCell (side N L 1) (side N L 0) × Fin dim2
  | ⟨0, _, Sum.inl y⟩, q => (Sum.inr (coarseAt 0 y (Sigma.fst (β := fun _ : Seat ↦ Fin dim2) q), y),
      Sigma.snd (β := fun _ : Seat ↦ Fin dim2) q)
  | ⟨0, _, Sum.inr e⟩, k => (Sum.inl e, k)
  | ⟨_ + 1, h, _⟩, _ => absurd h (by omega)

/-- THE COORDINATES OF A SET OF CELLS as places in the charts of the variables of the block step. -/
def coordEm (Y : Finset (SiteCell N L 1)) (q : Coord Y (CellCoord dim2)) :
    StepCell (side N L 1) (side N L 0) × Fin dim2 := coordSlot q.1 q.2

variable {Y : Finset (SiteCell N L 1)}

/-- A coordinate belongs to a frame at a site of the set or to a link of the set. -/
theorem coordEm_cases (q : Coord Y (CellCoord dim2)) :
    (∃ y o k, siteAt y ∈ Y ∧ (q.1 : SiteCell N L 1) = siteAt y ∧
      coordEm Y q = (Sum.inr (coarseAt 0 y o, y), k)) ∨
    ∃ e k, linkAt e ∈ Y ∧ (q.1 : SiteCell N L 1) = linkAt e ∧ coordEm Y q = (Sum.inl e, k) := by
  obtain ⟨⟨c, hc⟩, k⟩ := q
  rcases cell_cases c with ⟨y, rfl⟩ | ⟨e, rfl⟩
  · exact Or.inl ⟨y, Sigma.fst (β := fun _ : Seat ↦ Fin dim2) k,
      Sigma.snd (β := fun _ : Seat ↦ Fin dim2) k, hc, rfl, rfl⟩
  · exact Or.inr ⟨e, k, hc, rfl, rfl⟩

theorem coordEm_injective (hN : ∀ μ, 3 ≤ side N L 0 μ) (Y : Finset (SiteCell N L 1)) :
    Injective (coordEm Y) := by
  rintro ⟨⟨c, hc⟩, k⟩ ⟨⟨c', hc'⟩, k'⟩ h
  rcases cell_cases c with ⟨y, rfl⟩ | ⟨e, rfl⟩ <;> rcases cell_cases c' with ⟨y', rfl⟩ | ⟨e', rfl⟩
  · obtain ⟨o, i⟩ := k
    obtain ⟨o', i'⟩ := k'
    have h1 : ((Sum.inr (coarseAt 0 y o, y), i) :
        StepCell (side N L 1) (side N L 0) × Fin dim2) = (Sum.inr (coarseAt 0 y' o', y'), i') := h
    obtain ⟨h2, rfl⟩ := Prod.mk.inj h1
    obtain ⟨h3, rfl⟩ := Prod.mk.inj (Sum.inr.inj h2)
    obtain rfl := coarseAt_injective hN y h3
    rfl
  · have h1 : (Sum.inr (coarseAt 0 y (Sigma.fst (β := fun _ : Seat ↦ Fin dim2) k), y) :
        StepCell (side N L 1) (side N L 0)) = Sum.inl e' := congrArg Prod.fst h
    exact absurd h1 Sum.inr_ne_inl
  · have h1 : (Sum.inl e : StepCell (side N L 1) (side N L 0)) =
        Sum.inr (coarseAt 0 y' (Sigma.fst (β := fun _ : Seat ↦ Fin dim2) k'), y') :=
      congrArg Prod.fst h
    exact absurd h1 Sum.inl_ne_inr
  · have h1 : ((Sum.inl e, k) : StepCell (side N L 1) (side N L 0) × Fin dim2) =
        (Sum.inl e', k') := h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    obtain rfl := Sum.inl.inj h2
    obtain rfl : k = k' := h3
    rfl

/-- The entry of the spread coordinates at the place of one coordinate is this coordinate. -/
theorem scatter_entry {Nf Nc : Fin 4 → ℕ} {ι : Type*} [Fintype ι]
    {em : ι → StepCell Nf Nc × Fin dim2} (hem : Injective em) (w : ι → ℝ) {j : ι}
    {i : StepCell Nf Nc} {k : Fin dim2} (h : em j = (i, k)) :
    (∑ j', if em j' = (i, k) then w j' else 0) = w j :=
  (Finset.sum_eq_single j (fun _ _ hj ↦ ite_eq_right fun h1 ↦ hj (hem (h1.trans h.symm)))
    fun h' ↦ absurd (Finset.mem_univ j) h').trans (ite_eq_left h)

/-- The coordinates of a frame at a site of the set. -/
theorem scatter_site (hN : ∀ μ, 3 ≤ side N L 0 μ) (w : Coord Y (CellCoord dim2) → ℝ)
    {y : Site4D (side N L 1)} (h : siteAt y ∈ Y) (o : Seat) :
    scatter (coordEm Y) w (Sum.inr (coarseAt 0 y o, y)) = WithLp.toLp 2 fun k ↦
      w ⟨⟨siteAt y, h⟩, (⟨o, k⟩ : (_ : Seat) × Fin dim2)⟩ := by
  unfold scatter
  exact congrArg (WithLp.toLp 2) (funext fun k ↦ scatter_entry (coordEm_injective hN Y) w rfl)

/-- The coordinates of a link of the set. -/
theorem scatter_link (hN : ∀ μ, 3 ≤ side N L 0 μ) (w : Coord Y (CellCoord dim2) → ℝ)
    {e : Link4D (side N L 1)} (h : linkAt e ∈ Y) :
    scatter (coordEm Y) w (Sum.inl e) = WithLp.toLp 2 fun k ↦
      w ⟨⟨linkAt e, h⟩, (k : Fin dim2)⟩ := by
  unfold scatter
  exact congrArg (WithLp.toLp 2) (funext fun k ↦ scatter_entry (coordEm_injective hN Y) w rfl)

/-- A link off the set has no coordinate. -/
theorem scatter_off_link (w : Coord Y (CellCoord dim2) → ℝ) {e : Link4D (side N L 1)}
    (h : linkAt e ∉ Y) : scatter (coordEm Y) w (Sum.inl e) = 0 := by
  refine scatter_eq_zero fun q hq ↦ absurd ?_ h
  rcases coordEm_cases q with ⟨y, o, k, -, -, h1⟩ | ⟨e', k, h2, -, h1⟩
  · rw [h1] at hq
    exact absurd hq Sum.inr_ne_inl
  · rw [h1] at hq
    obtain rfl := Sum.inl.inj hq
    exact h2

/-- A frame at a site off the set, or one that no factor reads, has no coordinate. -/
theorem scatter_off_frame (w : Coord Y (CellCoord dim2) → ℝ)
    {q : Site4D (side N L 0) × Site4D (side N L 1)}
    (h : siteAt q.2 ∉ Y ∨ ¬ Beside (L 0) q.1 q.2) :
    scatter (coordEm Y) w (Sum.inr q) = 0 := by
  refine scatter_eq_zero fun j hj ↦ absurd h (not_or.mpr ⟨not_not.mpr ?_, not_not.mpr ?_⟩)
  all_goals
    rcases coordEm_cases j with ⟨y, o, k, h2, -, h1⟩ | ⟨e, k, -, -, h1⟩
    · rw [h1] at hj
      obtain rfl := Sum.inr.inj hj
      first
        | exact h2
        | exact near_coarseAt y o
    · rw [h1] at hj
      exact absurd hj Sum.inl_ne_inr

end Coordinates

/-! ## 4. The field in a ball as a configuration of the block step in charts -/

section Configuration

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ}

/-- A frame that no factor reads is one. -/
theorem stepCells_far (X : SiteCell N L 1 → Seat → SU2Group)
    {q : Site4D (side N L 0) × Site4D (side N L 1)} (h : ¬ Beside (L 0) q.1 q.2) :
    stepCells X (Sum.inr q) = 1 := by
  change frames (spread X) 0 q = 1
  unfold frames
  exact dite_eq_right fun h1 ↦ h h1.2

/-- The own frame of a fine site is the value on the middle seat of its cell. -/
theorem stepCells_own (hN : ∀ μ, 3 ≤ side N L 0 μ) (X : SiteCell N L 1 → Seat → SU2Group)
    (y : Site4D (side N L 1)) :
    stepCells X (Sum.inr (coarseOf (L 0) y, y)) = X (siteAt y) fun _ ↦ 1 := by
  have hb : Beside (L 0) (coarseOf (L 0) y : Site4D (side N L 0)) y := beside_self (L 0) y
  have h1 := stepCells_frame X (p := (coarseOf (L 0) y, y)) hb
  have h2 : coarseAt 0 y (seat (⟨0, Nat.one_pos, Sum.inl ⟨(coarseOf (L 0) y, y), hb⟩⟩ :
      Cell N L 1)) = (coarseOf (L 0) y : Site4D (side N L 0)) :=
    coarseAt_seat Nat.one_pos ⟨(coarseOf (L 0) y, y), hb⟩
  rw [h1, coarseAt_injective hN y (h2.trans (coarseAt_mid y).symm)]

variable [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] {ρ : ℕ → ℝ}
  {u : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → su2Subgroup) → ℝ}
  {C : Cells (SiteCell N L 1)} {J : Set (SiteCell N L 1)}
  {p : SiteCell N L 1 → (SiteCell N L 1 → Seat → su2Subgroup) → Seat → su2Subgroup}
  {c : SiteCell N L 1} {hρ : ∀ j, SmallSide su2Subgroup isClosed_su2Subgroup (ρ j)}
  {hu : ∀ j z, Continuous (u j z)} {hp : Reference C p} {hJ : ∀ j ∈ C.ball c, j ∈ J}
  {Q : Finset (SiteCell N L 1)} {x : SiteCell N L 1 → Seat → su2Subgroup}

/-- THE BASE OF THE CHARTS OF A BALL: the reference values at the cells of the ball that are not
known, and `x` at all other cells, read as a configuration of the block step. -/
def ballBase (p : SiteCell N L 1 → (SiteCell N L 1 → Seat → su2Subgroup) → Seat → su2Subgroup)
    (Y : Finset (SiteCell N L 1)) (x : SiteCell N L 1 → Seat → su2Subgroup) :
    StepCell (side N L 1) (side N L 0) → SU2Group :=
  stepCells (updateFinset x Y fun j ↦ p j x)

/-- **THE FIELD IN A BALL IS A POINT OF THE PRODUCT OF THE CHARTS OF THE BLOCK STEP.** -/
theorem stepCells_ballPoint (hN : ∀ μ, 3 ≤ side N L 0 μ)
    (z : Coord (C.ball c \ Q) (CellCoord dim2) → ℝ) :
    stepCells (ballPoint hρ hu hp hJ Q x z) =
      chartPoint (ballBase p (C.ball c \ Q) x) (scatter (coordEm (C.ball c \ Q)) z) := by
  funext i
  rcases i with e | q
  · change ballPoint hρ hu hp hJ Q x z (linkAt e) (fun _ ↦ 1) =
      chartE (scatter (coordEm (C.ball c \ Q)) z (Sum.inl e)) *
        updateFinset x (C.ball c \ Q) (fun j ↦ p j x) (linkAt e) fun _ ↦ 1
    by_cases h : linkAt e ∈ C.ball c \ Q
    · rw [ballPoint_link h, scatter_link hN z h, update_on h]
      rfl
    · rw [ballPoint_off h, scatter_off_link z h, update_off h, chartE_zero, one_mul]
  · by_cases hb : Beside (L 0) q.1 q.2
    · obtain ⟨o, ho⟩ : ∃ o : Seat, o = seat (⟨0, Nat.one_pos, Sum.inl ⟨q, hb⟩⟩ : Cell N L 1) :=
        ⟨_, rfl⟩
      have h2 : coarseAt 0 q.2 o = q.1 := by
        rw [ho]
        exact coarseAt_seat Nat.one_pos ⟨q, hb⟩
      have h3 := stepCells_frame (ballPoint hρ hu hp hJ Q x z) hb
      have h4 := stepCells_frame (updateFinset x (C.ball c \ Q) fun j ↦ p j x) hb
      rw [← ho] at h3 h4
      change stepCells (ballPoint hρ hu hp hJ Q x z) (Sum.inr q) =
        chartE (scatter (coordEm (C.ball c \ Q)) z (Sum.inr q)) *
          stepCells (updateFinset x (C.ball c \ Q) fun j ↦ p j x) (Sum.inr q)
      rw [h3, h4]
      by_cases h : siteAt q.2 ∈ C.ball c \ Q
      · have h5 := scatter_site hN z h o
        rw [h2] at h5
        have h6 : scatter (coordEm (C.ball c \ Q)) z (Sum.inr q) = WithLp.toLp 2 fun k ↦
            z ⟨⟨siteAt q.2, h⟩, (⟨o, k⟩ : (_ : Seat) × Fin dim2)⟩ := h5
        rw [ballPoint_site h, h6, update_on h]
        rfl
      · rw [ballPoint_off h, scatter_off_frame z (Or.inl h), update_off h, chartE_zero, one_mul]
    · change stepCells (ballPoint hρ hu hp hJ Q x z) (Sum.inr q) =
        chartE (scatter (coordEm (C.ball c \ Q)) z (Sum.inr q)) *
          stepCells (updateFinset x (C.ball c \ Q) fun j ↦ p j x) (Sum.inr q)
      rw [stepCells_far _ hb, stepCells_far _ hb, scatter_off_frame z (Or.inr hb), chartE_zero,
        one_mul]

end Configuration

/-! ## 5. The effective potential of a ball is the potential of the block step in coordinates -/

section Potential

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] {ρ : ℕ → ℝ}
  {u : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → su2Subgroup) → ℝ}

/-- The energy that holds the own frame of the site of a cell; a link has none. -/
def turnPart (κ : ℝ) : SiteCell N L 1 → (Seat → SU2Group) → ℝ
  | ⟨_, _, Sum.inl _⟩, t => κ * ‖quat (t fun _ ↦ 1) - 1‖ ^ 2
  | ⟨_, _, Sum.inr _⟩, _ => 0

/-- The energies of all cells are those of the own frames of all fine sites. -/
theorem sum_turnPart (hN : ∀ μ, 3 ≤ side N L 0 μ) (κ : ℝ)
    (X : SiteCell N L 1 → Seat → SU2Group) : ∑ j, turnPart κ j (X j) =
      κ * ∑ y, ‖quat (framesOf (stepCells X) (coarseOf (L 0) y, y)) - 1‖ ^ 2 := by
  have h1 : ∑ j, turnPart κ j (X j) = ∑ k : Site4D (side N L 1) ⊕ Link4D (side N L 1),
      turnPart κ (kindEquiv.symm k) (X (kindEquiv.symm k)) :=
    (Equiv.sum_comp kindEquiv.symm fun j ↦ turnPart κ j (X j)).symm
  have h2 : ∑ e : Link4D (side N L 1), turnPart κ (kindEquiv.symm (Sum.inr e))
      (X (kindEquiv.symm (Sum.inr e))) = 0 := Finset.sum_eq_zero fun _ _ ↦ rfl
  rw [h1, Fintype.sum_sum_type, h2, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h3 : framesOf (stepCells X) (coarseOf (L 0) y, y) = X (siteAt y) fun _ ↦ 1 :=
    stepCells_own hN X y
  rw [h3]
  rfl

/-- THE VARIABLES OF THE BLOCK STEP AT THE PLACES OF A SET OF CELLS. -/
def slotsOf (Y : Finset (SiteCell N L 1)) : Finset (StepCell (side N L 1) (side N L 0)) :=
  (Finset.univ : Finset ((j : ↥Y) × Slot (j : SiteCell N L 1))).image fun q ↦ slotCell q.1 q.2

omit [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
theorem sum_slotsOf (hN : ∀ μ, 3 ≤ side N L 0 μ) (Y : Finset (SiteCell N L 1))
    (f : StepCell (side N L 1) (side N L 0) → ℝ) :
    ∑ i ∈ slotsOf Y, f i = ∑ j : ↥Y, ∑ s : Slot (j : SiteCell N L 1), f (slotCell j s) := by
  have h : Set.InjOn (fun q : (j : ↥Y) × Slot (j : SiteCell N L 1) ↦
      slotCell (q.1 : SiteCell N L 1) q.2)
      (Finset.univ : Finset ((j : ↥Y) × Slot (j : SiteCell N L 1))) := by
    rintro ⟨⟨a, ha⟩, s⟩ - ⟨⟨b, hb⟩, s'⟩ - h1
    have h2 := slotCell_injective hN (a₁ := ⟨a, s⟩) (a₂ := ⟨b, s'⟩) h1
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj h2
    obtain rfl := eq_of_heq h3
    rfl
  unfold slotsOf
  rw [Finset.sum_image h, Fintype.sum_sigma]

/-- Minus the logarithm of the density of the chart is a number plus that of the Jacobian. -/
theorem neg_log_expDensity {r : ℝ} (h : SmallSide su2Subgroup isClosed_su2Subgroup r)
    {w : Fin dim2 → ℝ} (hw : ∀ k, w k ∈ Set.Icc (-r) r) :
    -Real.log (expDensity su2Subgroup isClosed_su2Subgroup w) =
      negLogJac su2Subgroup isClosed_su2Subgroup (WithLp.toLp 2 w) +
        -Real.log (haarChartConst su2Subgroup isClosed_su2Subgroup) := by
  have h1 : 0 < haarChartConst su2Subgroup isClosed_su2Subgroup *
      jacEucl su2Subgroup isClosed_su2Subgroup (WithLp.toLp 2 w) := expDensity_pos h hw
  have h2 : Real.log (expDensity su2Subgroup isClosed_su2Subgroup w) =
      Real.log (haarChartConst su2Subgroup isClosed_su2Subgroup) +
        Real.log (jacEucl su2Subgroup isClosed_su2Subgroup (WithLp.toLp 2 w)) :=
    Real.log_mul (left_ne_zero_of_mul h1.ne') (right_ne_zero_of_mul h1.ne')
  rw [h2]
  unfold negLogJac
  ring

variable {C : Cells (SiteCell N L 1)} {J : Set (SiteCell N L 1)}
  {p : SiteCell N L 1 → (SiteCell N L 1 → Seat → su2Subgroup) → Seat → su2Subgroup}
  {c : SiteCell N L 1} {hρ : ∀ j, SmallSide su2Subgroup isClosed_su2Subgroup (ρ j)}
  {hu : ∀ j z, Continuous (u j z)} {hp : Reference C p} {hJ : ∀ j ∈ C.ball c, j ∈ J}
  {Q : Finset (SiteCell N L 1)} {x : SiteCell N L 1 → Seat → su2Subgroup}

/-- The potential of the chart of one free cell: the Jacobians at its places, the energy of its own
frame, and a number. -/
theorem cellPot_split (hN : ∀ μ, 3 ≤ side N L 0 μ) {κ c₀ : ℝ}
    (hu0 : ∀ y t, u 0 y t = κ * ‖quat (t fun _ ↦ 1) - 1‖ ^ 2 + c₀) (j : ↥(C.ball c \ Q)) :
    ∃ e : ℝ, ∀ z : Coord (C.ball c \ Q) (CellCoord dim2) → ℝ, (∀ q, z q ∈ Set.Icc (-ρ 0) (ρ 0)) →
      cellPot hρ hu (j : SiteCell N L 1) (p j x) (fun k ↦ z ⟨j, k⟩) =
        ∑ s : Slot (j : SiteCell N L 1), negLogJac su2Subgroup isClosed_su2Subgroup
          (scatter (coordEm (C.ball c \ Q)) z (slotCell j s)) +
            turnPart κ (j : SiteCell N L 1) (ballPoint hρ hu hp hJ Q x z j) + e := by
  obtain ⟨K, hK⟩ : ∃ K, K = -Real.log (haarChartConst su2Subgroup isClosed_su2Subgroup) :=
    ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := j
  rcases cell_cases j with ⟨y, rfl⟩ | ⟨e, rfl⟩
  · refine ⟨∑ _o : Seat, K + c₀, fun z hz ↦ ?_⟩
    have h1 := cellPot_site hρ hu y (p (siteAt y) x)
      fun k ↦ z ⟨⟨siteAt y, hj⟩, (k : (_ : Seat) × Fin dim2)⟩
    have h2 : ∑ o : Seat, -Real.log (expDensity su2Subgroup isClosed_su2Subgroup fun k ↦
        z ⟨⟨siteAt y, hj⟩, (⟨o, k⟩ : (_ : Seat) × Fin dim2)⟩) =
        ∑ o : Seat, negLogJac su2Subgroup isClosed_su2Subgroup
          (scatter (coordEm (C.ball c \ Q)) z (Sum.inr (coarseAt 0 y o, y))) +
            ∑ _o : Seat, K := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      rw [scatter_site hN z hj o, hK]
      exact neg_log_expDensity (hρ 0) fun k ↦ hz _
    have h3 : ballPoint hρ hu hp hJ Q x z (siteAt y) (fun _ ↦ 1) =
        expAt su2Subgroup isClosed_su2Subgroup (fun k ↦ z ⟨⟨siteAt y, hj⟩,
          (⟨fun _ ↦ 1, k⟩ : (_ : Seat) × Fin dim2)⟩) * p (siteAt y) x fun _ ↦ 1 :=
      ballPoint_site hj fun _ ↦ 1
    rw [hu0, h2, ← h3] at h1
    refine h1.trans ?_
    change _ = ∑ o : Seat, negLogJac su2Subgroup isClosed_su2Subgroup
      (scatter (coordEm (C.ball c \ Q)) z (Sum.inr (coarseAt 0 y o, y))) +
        κ * ‖quat (ballPoint hρ hu hp hJ Q x z (siteAt y) fun _ ↦ 1) - 1‖ ^ 2 +
          (∑ _o : Seat, K + c₀)
    ring
  · refine ⟨K, fun z hz ↦ ?_⟩
    have h1 := cellPot_link hρ hu e (p (linkAt e) x)
      fun k ↦ z ⟨⟨linkAt e, hj⟩, (k : Fin dim2)⟩
    refine h1.trans ?_
    change _ = ∑ _s : Unit, negLogJac su2Subgroup isClosed_su2Subgroup
      (scatter (coordEm (C.ball c \ Q)) z (Sum.inl e)) + 0 + K
    rw [Fintype.sum_unique, scatter_link hN z hj, add_zero, hK]
    exact neg_log_expDensity (hρ 0) fun k ↦ hz _

/-- **THE EFFECTIVE POTENTIAL OF A BALL OF A TOWER OF ONE STEP IS THE POTENTIAL OF THE BLOCK STEP IN
COORDINATES**, up to a number that depends on the outside alone. The turns of the sites are weighted
by the pulls of the own frames with the sharpness `κ` of the plaquettes. -/
theorem ballPot_eq_coordPot (hN : ∀ μ, 3 ≤ side N L 0 μ) (hf : C.fine c = ∅) {α₁ α₂ κ c₀ : ℝ}
    {m a : ℕ → ℝ} (hm : m 0 = α₂ * κ / (2 * (L 0 : ℝ) ^ 2)) (ha : a 0 = α₁ * κ / 4)
    (hu0 : ∀ y t, u 0 y t = κ * ‖quat (t fun _ ↦ 1) - 1‖ ^ 2 + c₀)
    (W : Link4D (side N L 0) → SU2Group) :
    ∃ e : ℝ, ∀ z : Coord (C.ball c \ Q) (CellCoord dim2) → ℝ, (∀ q, z q ∈ Set.Icc (-ρ 0) (ρ 0)) →
      ballPot hρ hu hp hJ χ κ m a W Q x z =
        coordPot (L 0) κ (α₂ * κ / (2 * (L 0 : ℝ) ^ 2)) (α₁ * κ / 4) κ W
          (ballBase p (C.ball c \ Q) x) (slotsOf (C.ball c \ Q)) (coordEm (C.ball c \ Q)) z +
            e := by
  choose E hE using cellPot_split (hρ := hρ) (hu := hu) (hp := hp) (hJ := hJ) (Q := Q) (x := x)
    hN hu0
  refine ⟨∑ j, E j - ∑ j ∈ (C.ball c \ Q)ᶜ, turnPart κ j (x j) -
    κ * ∑ _p : Plaquette4D (side N L 1), (2 : ℝ), fun z hz ↦ ?_⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ballPoint hρ hu hp hJ Q x z := ⟨_, rfl⟩
  have h1 : ballPot hρ hu hp hJ χ κ m a W Q x z =
      ∑ j : ↥(C.ball c \ Q), cellPot hρ hu (j : SiteCell N L 1) (p j x) (fun k ↦ z ⟨j, k⟩) -
        Real.log (cellDensity χ κ m a W X) := by
    rw [hX]
    exact ballPot_eq hf (continuous_charPlaq SU2Group su2FundRep) κ m a W
  have h2 : ∑ j : ↥(C.ball c \ Q), cellPot hρ hu (j : SiteCell N L 1) (p j x)
      (fun k ↦ z ⟨j, k⟩) = ∑ i ∈ slotsOf (C.ball c \ Q), negLogJac su2Subgroup
        isClosed_su2Subgroup (scatter (coordEm (C.ball c \ Q)) z i) +
          ∑ j ∈ C.ball c \ Q, turnPart κ j (X j) + ∑ j, E j := by
    rw [sum_slotsOf hN, ← Finset.sum_coe_sort (C.ball c \ Q) fun j ↦ turnPart κ j (X j),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hX]
    exact hE j z hz
  have h3 : ∑ j ∈ C.ball c \ Q, turnPart κ j (X j) + ∑ j ∈ (C.ball c \ Q)ᶜ, turnPart κ j (x j) =
      κ * ∑ y, ‖quat (framesOf (stepCells X) (coarseOf (L 0) y, y)) - 1‖ ^ 2 := by
    rw [← sum_turnPart hN κ X, ← Finset.sum_add_sum_compl (C.ball c \ Q)]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [hX, ballPoint_off (Finset.mem_compl.mp hj)]
  have h4 := stepPot_eq_neg_log α₁ α₂ κ κ (L 0) W (stepCells X)
  have h5 : stepCells X = chartPoint (ballBase p (C.ball c \ Q) x)
      (scatter (coordEm (C.ball c \ Q)) z) := by
    rw [hX]
    exact stepCells_ballPoint hN z
  have h6 : cellDensity χ κ m a W X = cellWeight α₁ α₂ κ (L 0) W (stepCells X) :=
    (cellDensity_eq (ms := instMeasurableSpaceSU2Group) instBorelSpaceSU2Group χ κ m a W X).trans
      (siteDensity_one hm ha W X)
  rw [h1, h2, h6]
  unfold coordPot
  rw [← h5, h4]
  linarith only [h3]

end Potential

end

end Aperanton.TheEffectivePotentialOfATowerOfOneStepIsTheBlockPotentialInCoordinates4D
