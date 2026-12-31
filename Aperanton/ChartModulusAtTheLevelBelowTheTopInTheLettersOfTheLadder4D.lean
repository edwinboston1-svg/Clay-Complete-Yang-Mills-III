/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
import Aperanton.LayerSchurModulusAndExteriorFadingRate4D
/-!
# The chart modulus at the level below the top, in the letters of the ladder

Namespace `Aperanton.ChartModulusAtTheLevelBelowTheTopInTheLettersOfTheLadder4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`towerLevelWeight` with `towerLevelWeight_step` and `towerLevelWeight_top` (root 845);
`stepStapledWeight` and `wilsonBoltzmann4D`; `stepChartPot` (root 2591); `MidConvexOn` (root
868); the boxes `scaleBox4D` of a ladder.

## What it proves

1. `towerLevelWeight_below_top_eq_stepStapledWeight` (every compact group, every plaquette
   function): for a ladder of `n + 1` steps the weight of the level `n` is
   `stepStapledWeight s (aSeq n) (wilsonBoltzmann4D s β)` on the lattices `scaleBox4D n Nc`
   and `scaleBox4D (n + 1) Nc`.
2. `midConvexOn_stepChartPot_towerLevelWeight_below_top`: for a ladder of `k + 1 + 1` steps
   whose top sharpness is `aSeq (k + 1) = a β`: a modulus `κ` on a box of the chart potential
   `stepChartPot` of the step between the levels `k + 1` and `k` at the fine weight
   `stepStapledWeight (carrierRange L) (matrixPlaq L) (a β) (wilsonBoltzmann4D (matrixPlaq L)
   β)` is a modulus `κ` of `stepChartPot` at the fine weight
   `towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β Nc (k + 1 + 1) (k + 1)`.

## The row

On file before this module: root 845 holds the two rules of `towerLevelWeight`; root 2592
holds statement 1 for SU(2) in the letters of the retained weight of root 1696
(`towerLevelWeight_below_top_eq_retainedWeight`); root 2645 holds the modulus `κ / 2` of
`stepChartPot` at the weight `stepStapledWeight (a β) (wilsonBoltzmann4D β)` of the first
block level; root 2593 (`ladderLevel_regChart_plaqDipole_cosh_centred_le`) takes a modulus of
`stepChartPot` at `towerLevelWeight … r (k + 1)`. Here the two are in the same letters: the
conclusion of root 2645 on the lattices `scaleBox4D k Nc`, `scaleBox4D (k + 1) Nc`,
`scaleBox4D (k + 1 + 1) Nc` is the hypothesis `hmid` of root 2593 at `r = k + 1 + 1`.

## The constants at the values the hypotheses force

Both statements are identities of the weight: the modulus and the box pass unchanged.

## The controls

Statement 1 at `n = 0`: the weight of the level `0` of a ladder of one step is the stapled
weight of Wilson's weight of the lattice `scaleBox4D 1 Nc`. Statement 2 with the weight of
the hypothesis written in the letters of the ladder is the identity.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts
(d1), (d2) of the rung theorem, the plan of the seven statements, section 3): at the level
below the top of a ladder of any depth at least two it is root 2645 read through statement
2. For the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`towerLevelWeight_below_top_eq_stepStapledWeight`;
`midConvexOn_stepChartPot_towerLevelWeight_below_top`.

## The proofs

(1) `towerLevelWeight_step` at `n < n + 1` and `towerLevelWeight_top`. (2) (1) at
`n = k + 1` and the equality of the top sharpness.

## The domain of the statements

Statement 1: every compact group with its Borel structure, every plaquette function, every
sequence of sharpnesses, every coupling, every coarsest lattice, every `n`. Statement 2:
every compact connected simple Lie group in the frame of the library, every region of the
lattice `scaleBox4D k Nc`.
-/

set_option autoImplicit false

namespace Aperanton.ChartModulusAtTheLevelBelowTheTopInTheLettersOfTheLadder4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

noncomputable section

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D (MidConvexOn)
open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepChartPot)

/-! ## Section 1. The weight of the level below the top of a ladder -/

/-- **THE WEIGHT OF THE LEVEL BELOW THE TOP OF A LADDER.** For a ladder of `n + 1` steps the
    weight of the level `n` is the stapled weight, at the sharpness `aSeq n`, of Wilson's
    weight of the finest level. -/
theorem towerLevelWeight_below_top_eq_stepStapledWeight (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (n : ℕ) :
    towerLevelWeight G s aSeq β Nc (n + 1) n =
      stepStapledWeight G (Nf := scaleBox4D (n + 1) Nc) (Nc := scaleBox4D n Nc) s (aSeq n)
        (wilsonBoltzmann4D s β) := by
  rw [towerLevelWeight_step G s aSeq β Nc (Nat.lt_succ_self n),
    towerLevelWeight_top G s aSeq β Nc (n + 1)]

/-! ## Section 2. A modulus at the first block level in the letters of the ladder -/

/-- **A MODULUS OF THE CHART POTENTIAL AT THE WEIGHT OF THE FIRST BLOCK LEVEL IS A MODULUS AT
    THE WEIGHT OF THE LEVEL BELOW THE TOP OF A LADDER.** For a ladder of `k + 1 + 1` steps
    whose top sharpness is `aSeq (k + 1) = a β`: a modulus `κ` on a box of the chart potential
    `stepChartPot` of the step between the levels `k + 1` and `k` at the fine weight
    `stepStapledWeight (a β) (wilsonBoltzmann4D β)` is a modulus `κ` of `stepChartPot` at the
    fine weight `towerLevelWeight … (k + 1 + 1) (k + 1)`: the hypothesis `hmid` of root 2593 at
    the depth `r = k + 1 + 1`. -/
theorem midConvexOn_stepChartPot_towerLevelWeight_below_top
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (k : ℕ) {a : ℝ} (ha : aSeq (k + 1) = a * β)
    (hNf : ∀ μ : Fin 4, scaleBox4D (k + 1) Nc μ = 2 * scaleBox4D k Nc μ)
    (Λ : Finset (Site4D (scaleBox4D k Nc))) (a2 : ℝ)
    (W_bg_Λ : NonTreeIn4D (scaleBox4D k Nc) (scaleBox4D (k + 1) Nc) hNf Λ → G)
    (W_out : NonTreeOut4D (scaleBox4D k Nc) (scaleBox4D (k + 1) Nc) hNf Λ → G)
    (Vc : Link4D (scaleBox4D k Nc) → G) {lo hi κ : ℝ}
    (h : MidConvexOn (regBlockFibreDim L hNf Λ) lo hi
      (stepChartPot L hNf Λ a2
        (stepStapledWeight (carrierRange L) (Nf := scaleBox4D (k + 1 + 1) Nc)
          (Nc := scaleBox4D (k + 1) Nc) (matrixPlaq L) (a * β)
          (wilsonBoltzmann4D (matrixPlaq L) β)) W_bg_Λ W_out Vc) κ) :
    MidConvexOn (regBlockFibreDim L hNf Λ) lo hi
      (stepChartPot L hNf Λ a2
        (towerLevelWeight (carrierRange L) (matrixPlaq L) aSeq β Nc (k + 1 + 1) (k + 1))
        W_bg_Λ W_out Vc) κ := by
  rw [towerLevelWeight_below_top_eq_stepStapledWeight (carrierRange L) (matrixPlaq L) aSeq β Nc
    (k + 1), ha]
  exact h

end

end Aperanton.ChartModulusAtTheLevelBelowTheTopInTheLettersOfTheLadder4D
