/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.StiffnessOfTheChartBoxesAndTheFibreIntegralOfSU2WithARemainderThatHoldsNoDial4D
import Aperanton.StiffnessOfTheFirstBlockWeightAtAnyOneOutsideWithAnErrorOfTheSecondOrder4D
import Aperanton.WeightOffTheChartOfARegionAtANearBackgroundAndAtAMovedCoarseField4D
import Aperanton.FirstBlockLevelMidpointClauseAtTheFieldsWithNoBadCellOnTheCollarAndTheirWeight4D
import Aperanton.EnvelopeOfTheClassicalLevelsOfTwoFramesAndTheirSecondDifferenceFromBothSides4D
/-!
# The stiffness of the whole weight of the first block level of SU(2) at one good fine field

Namespace `Aperanton.StiffnessOfTheWholeFirstBlockWeightOfSU2AtOneGoodFineField4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`exists_exactFrame_sharp` (root 2150); `frameCurve_of_regionCurve_points_decay` (root 2273);
`FrameCurve` (root 2205); `IsRegionCurve`, `regionSpeed`, `regionCurveSecondConst` (root 2255);
`frobNorm_oneParam_curve_sub_le` (root 2190); `movedBg` (root 2118); `movedBg_plaquette_le`,
`movedBg_aligned_le` (root 2121); `forceConst` (root 2124); `linkForceConst` (root 2247);
`classicalChain`, `RadiusNormaliserLaw`, `su2_radiusNormaliserLaw` (root 2115);
`SharpChartConvexity`, `su2_sharpChartConvexity` (root 2132); `AlignedOnActive` (root 2358);
`cellsBadSet`, `mem_regPatchedCollarEvent_of_no_bad_cell`,
`weightCondFluctExpect_cellsBadInd_le`, `exists_good_field_cut` (root 2627);
`regOffChartRatio` (root 911); `frobNorm_carrierOnto_sub_movedBg_le`,
`regOffChartRatio_le_of_near`, `regOffChartRatio_le_exp_mul_of_kernel_bounds` (root 2667);
`stapledBlockKer_triple_bounds` (root 2417); `stapledBlockKer_triple_mul_ge`,
`add_bounds_of_mul_bounds`, `relOsc`, `relProdOsc`,
`abs_neg_log_firstBlockWeight_secondDifference_sub_le_of_relative` (root 2672); `Relative`
(root 1704); `stepSetCondExpectW_true_eq`, `stepSetCondExpectW_const` (root 2604);
`su2_abs_fibreStiffness_sub_le`, `su2FrameRemainder` (root 2654); `su2ClassicalStiffness`,
`su2PeakSecondDiff` (root 2226); `su2FrameEta` (root 2231);
`su2FibreStiffness_eq_regFreeSecondDiff` (root 2613); `regFreeSecondDiff` (root 2253);
`regOutProj`, `regNonTreeLinkSet` (root 898); `lieDim_pos` (root 2166).

## What it proves

`Z V` is the weight of the first block level at the coarse field `V`: the weight of one block
step with the sharpness `a_ker κ` at Wilson's weight of the coupling `κ`. The region is a
punctured ring group (every inner radius, zero included). `Vc` is a curve of coarse fields
that moves the coarse links along the one-parameter subgroups of a field `X` of tangent
vectors. `eps = sqrt (6112 δ_f + 8 δ_w)` is the radius of the cells with the thresholds `δ_f`,
`δ_w`.

1. `exists_frameCurve_of_good_field`: AT ONE FINE FIELD WITH NO BAD CELL ON THE COLLAR EVERY
   CURVE OF COARSE FIELDS HAS ITS CURVE OF EXACT FRAMES, NEAR THE CANONICAL BACKGROUND. For
   every group with the two laws `SharpChartConvexity`, `RadiusNormaliserLaw`: at the outside
   of a fine field with no bad cell in the 3-collar of the region at `Vc 0` there is a curve
   of backgrounds `Bg` that is a `FrameCurve` with the constants of root 2256, and every
   member `Bg s`, `|s| ≤ t`, is within `2 (2 √m rA') + 2 (2 √m rB')` of the canonical
   background of `Vc 0` at the non-tree links of the region.
2. `regOffChartRatio_le_of_near_of_kernel_bounds`: the share off the chart at a second
   background within `δ` of the first, at a half side `rb ≥ 2 ((3/2) √m r1 + δ)` and at a
   coarse field whose kernel is within `exp (± K₁)` of the kernel at the first coarse field,
   is at most `exp (2 K₁)` times a bound of the first share.
3. `rep_inv_mul_eq_carrier`; `frobNorm_rep_regionCurve_sub_one_le`: along the curve
   `‖ρ ((Vc 0 ℓ)⁻¹ Vc s ℓ) - 1‖ ≤ 2 ‖X ℓ‖ |s|`; `rep_regionCurve_pair_eq_one`: the two factors
   at `s` and `-s` multiply to the unit; `stapledBlockKer_regionCurve_bounds`: THE KERNEL ALONG
   THE CURVE lies between `exp (-K₁)` and `exp K₁` times the kernel at `Vc 0`,
   `K₁ ≥ 2 |a| ‖1‖ |s| Σ ‖X ℓ‖`; `stapledBlockKer_regionCurve_pair_bounds`: the product of the
   kernels at `Vc s` and `Vc (-s)` lies between `exp (-2 K)` and `exp (2 K)` times the square
   of the kernel at `Vc 0`, `K ≥ 2 |a| ‖1‖ s² Σ ‖X ℓ‖²`. Both hold at every fine field.
4. `exists_zero_of_weightCondFluctExpect_lt_one`: at any continuous positive fine weight a
   function of the fine field with the values `0`, `1` and the one-step mean below one has a
   zero. `exists_good_fine_field`: A GOOD FINE FIELD EXISTS: for `a_ker ≤ 1 / (10¹⁷ d²)` and
   `256 δ_f < δ_w` there are `D₀`, `c_gain > 0`, `T_c_max > 0`, `β_c` such that for every
   region, a coarse field with pair deficits at most `T_c_max` on the `(D₀ + 4)`-collar of the
   3-collar, `β ≥ β_c` and `p0 > 0` with `(1 + 1 / p0) card (3-collar) exp (-(c_gain β / 4)) < 1`
   there is a fine field with no bad cell in the 3-collar whose share off the chart of the
   canonical background is at most `p0`. `linkForceConst_pos`.
5. `su2_firstBlockWeight_stiffness_of_good_field`: THE STIFFNESS OF THE WHOLE WEIGHT OF THE
   FIRST BLOCK LEVEL OF SU(2). At ONE good fine field `U₀`, under the relative form of root
   1704 at `Vc 0` on a ball inside the region: there is a curve of exact frames `Bg` at the
   outside of `U₀` with

       |(-log Z (Vc t) - log Z (Vc (-t)) + 2 log Z (Vc 0)) -
           (κ su2ClassicalStiffness - su2PeakSecondDiff κ)|
         ≤ su2FrameRemainder + 2 (-log (1 - δ)) + 2 (-log (1 - exp (2 K₁) p0))
           + relProdOsc J K₁ c0 cS exp (2 K) + exp (2 K₁) (relOsc J K₁ exp K₁)²,

   `c0 = 2 exp (-K)`, `cS = 2 exp K + (exp K₁ - exp (-K₁))² / 4`. THE COUPLING STANDS IN FRONT OF
   THE CLASSICAL STIFFNESS WITH THE COEFFICIENT ONE; `su2FrameRemainder` holds no coupling.

## The row

On file before this module, each read at its whole statement or with its proof on 2026-12-25
(the reading page `proofplan_1219/vf/READING_1225.md`, sections 21 to 27; the plan page of the
wall, section 24.75). Root 2654 holds the stiffness of the free energy of the region at ONE
outside and ONE coupling, from a curve of exact frames and the share off the chart at its
three frames. Root 2672 holds the passage from the free energy of the region at the outside of
ANY one fine field to the whole weight of the first block level, with an error of the second
order in the move. Root 2627 holds the cost of the bad cells and the cut of the good fields.
Root 2150 holds the exact frame of one coarse field at a clean outside, root 2273 the curve of
exact frames with its points. Root 2667 carries the share off the chart between backgrounds
and coarse fields. This module joins them: one good fine field gives the outside, the exact
frame at that outside gives the curve of frames, the distance of the frames to the canonical
background gives the share at the frames, and the kernel along the curve gives the numbers
`K₁`, `K` of the passage. Root 2645 holds a midpoint modulus of the same weight on the chart
box, at most `σ₂ / 4352` times the sharpness of the second step; statement 5 holds the
stiffness from both sides with the coefficient one of the coupling in front of the classical
stiffness.

## The constants at the values the hypotheses force

THE NUMERIC HYPOTHESES OF STATEMENT 5 HOLD TOGETHER (the script `op_numbers.cjs`, floating
point; 32 inequalities at each of five settings, all met). The chain: the boxes
`rA = rB = rC = rb` are `a_ker / 10¹⁸ / (40 √m)`; the radii of the outside are multiples of
`eps` (`r_plaq = 7/2 eps`, `r_align = 5 eps`, `r1 = 2 eps`); the exact frame moves by
`rA' = 64 · 10⁸ forceConst / a_ker`, a multiple of `eps` times the number of the plaquettes of
the collar over `a_ker`, so `eps` is taken small against `a_ker²` over that number; `r - 1` is
`a_ker / (32 · 10⁸)` over eight times `annulusCleanCrossConst`;
`R² = (4 / su2ModulusRate) (D log 2 + su2FrameEta + log (1 / δ))`; `κ₀` is the largest of
`4 / a_ker`, `(8 / c)²`, `(R / rb)²`; the half length `t` last. At `a_ker = 2.5e-18` (the
largest value `exists_good_fine_field` takes for `d = 2`), 400 plaquettes, 200 links and a
chart of dimension 600: `eps = 6.8e-73`, `rA' = 5.1e-41`, `rb = 3.6e-38`, `R = 2.6e15`,
`κ₀ = 5.3e105`, `t = 3.3e-90`, `K₁ = 1/4`.

AGAINST THE QUANTITY IT STANDS BESIDE. The left side is `κ` times a number of the order `t²`.
`su2FrameRemainder` is `t²` times a number of the region, the curve and the radius `R` of the
box, with no coupling. The two last terms are multiples of `t²`: with `k = a_ker κ ‖1‖`,
`K₁ = 2 k t Σ ‖X ℓ‖` and `K = 2 k t² Σ ‖X ℓ‖²` they are at most
`((1/2)^J (136 k Σ ‖X ℓ‖² + 256 k² (Σ ‖X ℓ‖)²) + 8220 (1/4)^J k² (Σ ‖X ℓ‖)²) t²` for
`K ≤ 1/8`, `K₁ ≤ 1/2` (root 2672), below `η κ t²` once `J` is of the order `log₂ κ`. THE TWO
TAILS are numbers with no factor `t²`: `δ` may be taken as small as
`exp (D log 2 + su2FrameEta - (su2ModulusRate / 4) R²)` with `R² ≤ rb² κ₀`, and `p0` as small
as `2 card (3-collar) exp (-(c_gain κ / 4))` (`exists_good_fine_field`): both are below
`η κ t²` for every `t` above a number that is exponentially small in the coupling. The steps
the statement serves with the leading coefficient are those between that number and
`1 / (4 k Σ ‖X ℓ‖)`.

## The controls

`X = 0`: `Vc` is constant, the left side is zero, `K₁ = K = 0`, both `relOsc` and `relProdOsc` are
zero and the statement reads that the stiffness of the frames is within the remainder and the
two tails of zero. Statement 3 at `s = 0`: `K₁ = K = 0`, the kernel between one and one times
itself. Statement 2 at one background, `δ = 0` and `V' = V`: the share at `rb ≥ 3 √m r1` is at most
the share at `r1`. Statement 4 at `χ = 0`: the mean is `0 < 1` and every field is a zero; at
`χ = 1` the mean is one and the hypothesis fails. Statement 1 at `t = 0`: one frame.

## The field it works towards

The stiffness of the whole weight of the first block level with its leading coefficient: the
links (W1) to (W5) of the plan page of the wall, section 24.75, at one coupling and one curve
of coarse fields of SU(2). The next statements read it: the constants chosen for every region
and every curve of bounded speed (`exists_good_fine_field` supplies the fine field); the
comparison of the second-difference quotients of `-log Z` at the steps `t` and `2 t`, which
carries the leading coefficient to every smaller step from the kernel alone; the classical
stiffness from below by the form of one block step (roots 2264, 2273, 2608). For the chart
modulus of the weight of every level (the ingredient (iii-a) of root 845; parts (d1), (d2) of
the rung theorem, the plan of the seven statements, section 3), the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`exists_frameCurve_of_good_field`; `regOffChartRatio_le_of_near_of_kernel_bounds`;
`rep_inv_mul_eq_carrier`; `frobNorm_rep_regionCurve_sub_one_le`; `rep_regionCurve_pair_eq_one`;
`stapledBlockKer_regionCurve_bounds`; `stapledBlockKer_regionCurve_pair_bounds`;
`exists_zero_of_weightCondFluctExpect_lt_one`; `exists_good_fine_field`; `linkForceConst_pos`;
`su2_firstBlockWeight_stiffness_of_good_field`.

## The domain of the statements

Statements 1 to 4: every compact connected simple Lie group in the frame of the library
(statement 1: with the two laws named there, which hold for SU(2)); lattices with `Nf = 2 Nc`;
statement 3: every sharpness, every pair of lattices. Statement 5: SU(2) as
`su2IsCompactConnectedSimpleLieGroup`, every punctured ring group of `n + 2` shells, every
inner radius `r_in` and hole set `H`, `0 < a_ker ≤ 1`, `4 ≤ a_ker κ₀`, every coupling
`κ ≥ κ₀`, every curve of coarse fields that moves the links of the region along one-parameter
subgroups, every fine field with no bad cell in the 3-collar and a share off the chart at most
`p0`.
-/

set_option autoImplicit false

namespace Aperanton.StiffnessOfTheWholeFirstBlockWeightOfSU2AtOneGoodFineField4D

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
open Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D

noncomputable section

open Aperanton.FirstBlockLevelMidpointClauseAtTheFieldsWithNoBadCellOnTheCollarAndTheirWeight4D
  (cellsBadSet cellsBadInd mem_regPatchedCollarEvent_of_no_bad_cell
  weightCondFluctExpect_cellsBadInd_le exists_good_field_cut)
open Aperanton.JointMidpointOfTheRegionalChartPotentialAtThreeCoarseFieldsWithItsFormModulus4D
  (AlignedOnActive)
open Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D
  (movedBg)
open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
  (movedBg_plaquette_le movedBg_aligned_le)
open Aperanton.ExactFramesOfTheClassicalChainAndOfAStencilOfCoarseFieldsAtSharpnessOne4D
  (exists_exactFrame_sharp)
open Aperanton.EnvelopeOfTheClassicalLevelsOfTwoFramesAndTheirSecondDifferenceFromBothSides4D
  (frameCurve_of_regionCurve_points_decay)
open Aperanton.CurveOfExactFramesWithMovesOfTheFirstOrderFromACurveOfCoarseFieldsAtOneLink4D
  (FrameCurve)
open Aperanton.FramesAndMovesOfACurveOfCoarseFieldsThatMovesEveryLinkOfARingGroup4D
  (IsRegionCurve regionSpeed regionSpeed_nonneg regionCurveSecondConst)
open Aperanton.FramesAndMovesOfACurveOfCoarseFieldsAtOneInnermostLink4D
  (frobNorm_oneParam_curve_sub_le)
open Aperanton.ClassicalChainOfARingGroupAtCoarseFieldsThatDifferOnEveryShellForcesAndSources4D
  (linkForceConst linkForceConst_nonneg)
open Aperanton.ForceOfABackgroundOnTheClassicalChainAndTheClassicalPointInsideTheBox4D
  (forceConst forceConst_nonneg)
open Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D (radBall)
open Aperanton.RadiusOfThePathsOfACoarseLinkAtAMovedFrameAsATermOfTheDoubledChart4D (radBallDbl)
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
  (cleanCollarPathRadius annulusCleanCrossConst)
open Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D (linkShell)
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
  (puncturedAnnulus4D puncturedChartEquivFlatDim puncturedShellDim4D)
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D (flatDim)
open Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
  (classicalChain RadiusNormaliserLaw su2_radiusNormaliserLaw)
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
  (SharpChartConvexity su2_sharpChartConvexity)
open Aperanton.KillingBasisForceIdentity4D (rangeTangent oneParam oneParam_zero oneParam_add)
open Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D (regOffChartRatio)
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D (regOutProj regNonTreeLinkSet)
open Aperanton.DialDerivativesOfTheRegionalPartitionIntegralOfTheStapledStepAsFibreMeans4D
  (regFreeSecondDiff)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (stapledBlockKer_triple_bounds)
open Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D (Relative)
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D (concentricBlockBall4D)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
  (stepSetCondExpectW_true_eq stepSetCondExpectW_const)
open Aperanton.WeightOfTheFirstBlockLevelFromTheRegionalFreeEnergiesAtTheOutsides4D
  (su2FibreStiffness_eq_regFreeSecondDiff)
open Aperanton.StiffnessOfTheFirstBlockWeightAtAnyOneOutsideWithAnErrorOfTheSecondOrder4D
open Aperanton.WeightOffTheChartOfARegionAtANearBackgroundAndAtAMovedCoarseField4D
open Aperanton.StiffnessInTheDialOfTheIntegratedChartBoxesOfSU2AlongACurveOfExactFrames4D
  (su2ClassicalStiffness su2PeakSecondDiff)
open Aperanton.StiffnessOfTheWholeChartBoxesOfSU2InTheDialAlongACurveOfExactFrames4D
  (su2FrameEta)
open Aperanton.LawInTheDialOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D (su2ModulusRate)
open Aperanton.StiffnessOfTheChartBoxesAndTheFibreIntegralOfSU2WithARemainderThatHoldsNoDial4D
  (su2FrameRemainder su2_abs_fibreStiffness_sub_le)
open Aperanton.WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D
  (traceNorm)
open Aperanton.MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D (lieDim_pos)
open Aperanton.QuotientCoverAndUVEquiv4D (carrierRangeRep_apply_carrierOnto)
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D (pairDeficit)

/-! ## Section 1. The frames of a curve of coarse fields at one good fine field -/

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

set_option maxHeartbeats 1600000 in
-- The statements of roots 2150 and 2273 are unified with the hypotheses of this statement; the
-- elaboration exceeds the default limit.
/-- **AT ONE FINE FIELD WITH NO BAD CELL ON THE COLLAR EVERY CURVE OF COARSE FIELDS OF A REGION HAS
    ITS CURVE OF EXACT FRAMES, NEAR THE CANONICAL BACKGROUND.** Under the law of the radius
    there is `r_0 > 0`, `r_0 ≤ 1 / 4032`, such that for a punctured ring group and a fine
    field `U₀` with no bad cell in its `3`-collar at the middle member `Vc 0` of a curve that
    moves the coarse links along their one-parameter subgroups: at the outside of `U₀` there
    is a curve of backgrounds `Bg` that is a `FrameCurve` with the constants of root 2256, and
    every member `Bg s`, `|s| ≤ t`, is within `2 (2 √m rA') + 2 (2 √m rB')` of the canonical
    background of `Vc 0` at the non-tree links of the region. The radii: `r_plaq`, `r_align`
    of the canonical background from the thresholds of the cells, `rA'` the half side of the
    exact frame of `Vc 0` (root 2150), `rB'` that of the frames of the curve (root 2273). -/
theorem exists_frameCurve_of_good_field (L : IsCompactConnectedSimpleLieGroup G)
    (hS : SharpChartConvexity L) (hlaw : RadiusNormaliserLaw L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker δ_f δ_w r1 r_plaq r_align rA rA' rB rB' rC r_al t E Ew C₂ r κ₂ rp ra : ℝ}
        (U₀ : Link4D Nf → G) (v : Link4D Nc → carrierRange L)
        (X : Link4D Nc → rangeTangent L) (Vc : ℝ → Link4D Nc → G) (ρ : ℕ),
        0 < δ_f → 0 < δ_w →
        Real.sqrt (6112 * δ_f + 8 * δ_w) <
          frobLogRadius (carrierRange L) (isClosed_carrierRange L) →
        2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r1 →
        7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq →
        5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align →
        U₀ ∉ cellsBadSet L hNf δ_f δ_w (Vc 0)
          (regCollarBlocks Nc 3 (puncturedAnnulus4D z₀ r_in (n + 1) H)) →
        0 < a_ker → a_ker ≤ 1 → 0 < rA → 0 < rB →
        Real.sqrt (blockFibreLieDim L : ℝ) * rA ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * rB ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * rA + r_plaq + r_align ≤ a_ker / 10 ^ 18 →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * rA ≤
          cleanCollarPathRadius L →
        4 * forceConst L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker r_plaq r_align /
          (a_ker / (16 * 10 ^ 8)) ≤ rA' →
        rA' < rA →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * rB +
            (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * rA')) +
            (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * rA')) ≤
          a_ker / 10 ^ 18 →
        2 * (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * rA')) +
            15 * Real.sqrt (blockFibreLieDim L : ℝ) * rB ≤ cleanCollarPathRadius L →
        0 ≤ t → 0 ≤ E → (∀ ℓ : Link4D Nc, frobNorm (X ℓ).1 ≤ E) → t * E ≤ 1 / 4 →
        rB' < rB → 0 < rC →
        r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * rA') + E * t ≤ r_al →
        Real.sqrt (blockFibreLieDim L : ℝ) * rC ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * (2 * rC) ≤ radBall L.repDim / 24 →
        6 * (Real.sqrt (blockFibreLieDim L : ℝ) * rB') ≤ rB →
        6 * (Real.sqrt (blockFibreLieDim L : ℝ) * rB') ≤ rC →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * rB +
            (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * rA')) + r_al ≤
          a_ker / 10 ^ 18 →
        2 * r_al + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * rB ≤ cleanCollarPathRadius L →
        rp = r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * rA') +
          3 * (Real.sqrt (blockFibreLieDim L : ℝ) * rB') →
        ra = r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * rB') →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * rC + rp + ra ≤ a_ker / 10 ^ 18 →
        2 * ra + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * rC ≤ cleanCollarPathRadius L →
        IsRegionCurve L v X Vc →
        (∀ ℓ : Link4D Nc, ρ < linkShell z₀ r_in ℓ → frobNorm (X ℓ).1 = 0) →
        1 < r →
        κ₂ = a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) →
        0 < κ₂ →
        regionSpeed L z₀ r_in n H X r ≤ Ew →
        2 * linkForceConst L a_ker * Ew * t / κ₂ ≤ rB' →
        0 ≤ C₂ → regionCurveSecondConst L a_ker E Ew κ₂ r ≤ C₂ →
        ∃ Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G,
          FrameCurve L hNf z₀ r_in (n + 1) H a_ker Bg
            (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀) Vc t rp ra r⁻¹
            (8 * linkForceConst L a_ker * Ew / κ₂) (2 * linkForceConst L a_ker * Ew / κ₂)
            (2 * E * r ^ ρ) (4 * C₂ / κ₂) (C₂ / κ₂) (4 * E ^ 2 * r ^ ρ) ∧
          ∀ s : ℝ, |s| ≤ t →
            ∀ u : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H),
              frobNorm ((carrierOnto L (canonicalCoarseBg hNf (Vc 0) u.1)).1.1 -
                  (carrierOnto L (Bg s u)).1.1) ≤
                2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * rA') +
                  2 * (2 * Real.sqrt (blockFibreLieDim L : ℝ) * rB') := by
  obtain ⟨r_a, hra0, hra_lt, hra_le, hex⟩ := exists_exactFrame_sharp L hS hlaw
  obtain ⟨r_b, hrb0, -, -, hfr⟩ := frameCurve_of_regionCurve_points_decay L hS hlaw
  refine ⟨min r_a r_b, lt_min hra0 hrb0, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker δ_f δ_w r1 r_plaq r_align rA rA' rB rB' rC r_al t E Ew
    C₂ r κ₂ rp ra U₀ v X Vc ρ hδf hδw hdel hr1 hrplaq hralign hgood ha0 ha1 hrA hrB hmA hmB
    hcapA hcolA hforce hrA'lt hcapB hcolB ht0 hE0 hEX htE hrB'lt hrC hral hmC hrad h6B h6C
    hcapC hcolC hrp hra hcapD hcolD hcurve hsupp hr hκ₂ hκ₂0 hEw hrB' hC₂0 hC₂
  have hsq0 : 0 ≤ Real.sqrt (6112 * δ_f + 8 * δ_w) := Real.sqrt_nonneg _
  have hrplaq0 : 0 ≤ r_plaq := by linarith only [hrplaq, hsq0]
  have hralign0 : 0 ≤ r_align := by linarith only [hralign, hsq0]
  have hm0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) := Real.sqrt_nonneg _
  have hκ0 : 0 < a_ker / (16 * 10 ^ 8) := div_pos ha0 (by norm_num)
  have hrA'0 : 0 ≤ rA' := (div_nonneg (mul_nonneg (by norm_num)
    (forceConst_nonneg L hNf _ ha0.le hrplaq0 hralign0)) hκ0.le).trans hforce
  have hEw0 : 0 ≤ Ew :=
    (regionSpeed_nonneg L z₀ r_in n H X (zero_le_one.trans hr.le)).trans hEw
  have hrB'0 : 0 ≤ rB' := (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (linkForceConst_nonneg L a_ker)) hEw0) ht0) hκ₂0.le).trans hrB'
  have hmA1 : Real.sqrt (blockFibreLieDim L : ℝ) * rA ≤ 1 / 4032 :=
    hmA.trans ((min_le_left _ _).trans hra_le)
  have hmB1 : Real.sqrt (blockFibreLieDim L : ℝ) * rB ≤ 1 / 4032 :=
    hmB.trans ((min_le_left _ _).trans hra_le)
  have hmA' : Real.sqrt (blockFibreLieDim L : ℝ) * rA' ≤ 1 / 4032 :=
    (mul_le_mul_of_nonneg_left hrA'lt.le hm0).trans hmA1
  have hmB' : Real.sqrt (blockFibreLieDim L : ℝ) * rB' ≤ 1 / 4032 :=
    (mul_le_mul_of_nonneg_left hrB'lt.le hm0).trans hmB1
  -- the canonical background at the outside of the good field: a clean collar, aligned
  have h1 := mem_regPatchedCollarEvent_of_no_bad_cell L hNf
    (puncturedAnnulus4D z₀ r_in (n + 1) H) hδf hδw hdel hr1 hrplaq hralign
    (Finset.Subset.refl _) hgood
  have h1' : U₀ ∈ regNonTreeChartEvent4D L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
        (fun u ↦ canonicalCoarseBg hNf (Vc 0) u.1) r1 ∧
      (fun w : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) ↦
          treeGaugeFixedNonTree hNf U₀ w.1) ∈
        regExteriorCollarSet L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) r_plaq r_align
          (Vc 0) := h1
  have hcol : (∀ p : Plaquette4D Nf,
        fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
        frobNorm ((plaquetteHolonomy4D
          (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
            (fun u ↦ canonicalCoarseBg hNf (Vc 0) u.1)
            (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀))) p).1.1 - 1) ≤
          2 * r_plaq) ∧
      AlignedOnActive L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
        (fun u ↦ canonicalCoarseBg hNf (Vc 0) u.1)
        (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀) r_align (Vc 0) := h1'.2
  -- the exact frame of the middle coarse field: the canonical background moved to `xs`
  obtain ⟨xs, hxs, -, -, hgrow⟩ := hex hNf z₀ r_in n H
    (fun u ↦ canonicalCoarseBg hNf (Vc 0) u.1)
    (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀) (Vc 0) ha0 ha1 hrA hrB hrplaq0
    hralign0 (hmA.trans (min_le_left _ _)) (hmB.trans (min_le_left _ _)) hcapA hcolA hcol.1
    hcol.2 hforce hrA'lt hcapB hcolB
  obtain ⟨W₁, hW₁⟩ : ∃ W₁ : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G,
      W₁ = movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
        (fun u ↦ canonicalCoarseBg hNf (Vc 0) u.1)
        (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀)
        (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) := ⟨_, rfl⟩
  have hxsI : ∀ i, (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) i ∈
      Set.Icc (-rA') rA' := fun i ↦ abs_le.mp (hxs _)
  have hplaq₁ : ∀ p : Plaquette4D Nf,
      fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
      frobNorm ((plaquetteHolonomy4D
        (nonTreeBgToGroupField L (patchNonTree hNf
          (puncturedAnnulus4D z₀ r_in (n + 1) H) W₁
          (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀))) p).1.1 - 1) ≤
        2 * (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * rA')) := fun p hp ↦ by
    rw [hW₁]
    exact movedBg_plaquette_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
      (fun u ↦ canonicalCoarseBg hNf (Vc 0) u.1)
      (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀) hrA'0
      (hmA'.trans (by norm_num)) _ hxsI p (hcol.1 p hp)
  have halign₁ : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
      ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
        frobNorm ((((stapledPathHolonomy
          (nonTreeBgToGroupField L (patchNonTree hNf
            (puncturedAnnulus4D z₀ r_in (n + 1) H) W₁
            (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀))) ℓ η σ)⁻¹ *
          carrierOnto L (Vc 0 ℓ)).1.1) - 1) ≤
          2 * (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * rA')) :=
    fun ℓ hℓ η hη σ ↦ by
      rw [hW₁]
      exact movedBg_aligned_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
        (fun u ↦ canonicalCoarseBg hNf (Vc 0) u.1)
        (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀) hrA'0
        (hmA'.trans (by norm_num)) _ hxsI ℓ η σ (carrierOnto L (Vc 0 ℓ)) (hcol.2 ℓ hℓ η hη σ)
  have hgrow₁ : ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
      (∀ i, z i ∈ Set.Icc (-rB) rB) →
      classicalChain L hNf z₀ r_in (n + 1) H a_ker W₁
            (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀) (Vc 0) 0 +
          a_ker / (16 * 10 ^ 8) / 4 *
            ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
              (n + 1)) → ℝ) i) ^ 2 ≤
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W₁
          (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀) (Vc 0) z := by
    rw [hW₁]
    exact hgrow
  -- the frames of the curve: the exact frame moved to the points `Xc s`
  have hδ : annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2 := by
    rw [hκ₂] at hκ₂0
    linarith only [hκ₂0]
  have hrB'form : 2 * linkForceConst L a_ker * Ew * t /
      (a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) ≤ rB' := by
    rw [← hκ₂]
    exact hrB'
  have hC₂form : regionCurveSecondConst L a_ker E Ew
      (a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) r ≤ C₂ := by
    rw [← hκ₂]
    exact hC₂
  have hrplaq₁0 : 0 ≤ r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * rA') :=
    add_nonneg hrplaq0 (mul_nonneg (by norm_num) (mul_nonneg hm0 hrA'0))
  have hralign₁0 : 0 ≤ r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * rA') :=
    add_nonneg hralign0 (mul_nonneg (by norm_num) (mul_nonneg hm0 hrA'0))
  rw [hrp, hra] at hcapD
  rw [hra] at hcolD
  obtain ⟨Xc, hXc, hBg⟩ := hfr hNf z₀ r_in n H W₁
    (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀) v X Vc ρ ha0 ha1 ht0 hE0 hEX htE
    hrB'lt hrC hrplaq₁0 hralign₁0 hral (hmB.trans (min_le_right _ _))
    (hmC.trans (min_le_right _ _)) hrad h6B h6C hcapC hcolC hcapD hcolD hplaq₁ halign₁ hcurve
    hsupp hgrow₁ r hr hδ hEw hrB'form hC₂0 hC₂form
  refine ⟨fun s ↦ movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W₁
    (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀)
    (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)), ?_, ?_⟩
  · have h := hBg (fun s ↦ movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W₁
      (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀)
      (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) (fun _ ↦ rfl)
    rw [← hκ₂] at h
    rw [hrp, hra]
    exact h
  · intro s hs u
    have hd1 := frobNorm_carrierOnto_sub_movedBg_le L hNf
      (puncturedAnnulus4D z₀ r_in (n + 1) H) hrA'0 (by linarith only [hmA'])
      (fun u ↦ canonicalCoarseBg hNf (Vc 0) u.1)
      (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀)
      (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) hxsI u
    rw [← hW₁] at hd1
    have hXI : ∀ i, (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) i ∈
        Set.Icc (-rB') rB' := fun i ↦ abs_le.mp ((hXc s hs).1 _)
    have hd2 := frobNorm_carrierOnto_sub_movedBg_le L hNf
      (puncturedAnnulus4D z₀ r_in (n + 1) H) hrB'0 (by linarith only [hmB']) W₁
      (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀)
      (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) hXI u
    have h3 := (frobNorm_add_le
      ((carrierOnto L (canonicalCoarseBg hNf (Vc 0) u.1)).1.1 - (carrierOnto L (W₁ u)).1.1)
      ((carrierOnto L (W₁ u)).1.1 -
        (carrierOnto L (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W₁
          (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀)
          (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) u)).1.1)).trans
      (add_le_add hd1 hd2)
    rw [sub_add_sub_cancel] at h3
    exact h3

/-! ## Section 2. The weight off the chart at a near background and another coarse field -/

/-- **THE SHARE OFF THE CHART AT A NEAR BACKGROUND AND ANOTHER COARSE FIELD.** If the share of
    the first background at the half side `r1` at the coarse field `V` is at most `p0`, the
    second background is within `δ` of the first at the non-tree links of the region,
    `rb ≥ 2 ((3/2) √m r1 + δ)`, and the kernel at `V'` lies between `exp (-K₁)` and `exp K₁`
    times the kernel at `V` at every fine field: the share of the second background at the
    half side `rb` at the coarse field `V'` is at most `exp (2 K₁) p0`. -/
theorem regOffChartRatio_le_of_near_of_kernel_bounds (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg W_bg' : NonTreeIn4D Nc Nf hNf Λ → G) {r1 rb δ K₁ p0 : ℝ} (hr1 : 0 < r1)
    (hrb0 : 0 < rb)
    (hc1 : Real.sqrt (blockFibreLieDim L : ℝ) * r1 <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hcb : Real.sqrt (blockFibreLieDim L : ℝ) * rb <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hnear : ∀ u : NonTreeIn4D Nc Nf hNf Λ,
      frobNorm ((carrierOnto L (W_bg u)).1.1 - (carrierOnto L (W_bg' u)).1.1) ≤ δ)
    (hsm1 : Real.sqrt (blockFibreLieDim L : ℝ) * r1 ≤ 1 / 10)
    (hsm2 : 3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r1) + δ <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L))
    (hrb : 2 * (3 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r1) + δ) ≤ rb)
    (V V' : Link4D Nc → G)
    (hk : ∀ U' : Link4D Nf → G,
      Real.exp (-K₁) *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U' V ≤
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U' V' ∧
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U' V' ≤
          Real.exp K₁ *
            stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U' V)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (hshare : regOffChartRatio L hNf Λ a β W_bg r1 V W_out ≤ p0) :
    regOffChartRatio L hNf Λ a β W_bg' rb V' W_out ≤ Real.exp (2 * K₁) * p0 :=
  (regOffChartRatio_le_of_near L hNf Λ a β W_bg W_bg' hr1 hrb0 hc1 hcb hnear hsm1 hsm2 hrb V'
      W_out).trans
    ((regOffChartRatio_le_exp_mul_of_kernel_bounds L hNf Λ a β W_bg hr1 hc1 V V' hk
        W_out).trans (mul_le_mul_of_nonneg_left hshare (Real.exp_pos _).le))

/-! ## Section 3. The kernel along a curve that moves the coarse links along their one-parameter
subgroups -/

/-- The representation of `g0⁻¹ gp` read in the carrier. -/
theorem rep_inv_mul_eq_carrier (L : IsCompactConnectedSimpleLieGroup G) (g0 gp : G) :
    L.carrier.rep.ρ (g0⁻¹ * gp) =
      ((carrierOnto L g0)⁻¹).1.1 * (carrierOnto L gp).1.1 := by
  rw [← carrierRangeRep_apply_carrierOnto L (g0⁻¹ * gp), map_mul, map_inv]
  rfl

/-- **THE FIRST FACTOR ALONG A CURVE.** Along a curve that moves a coarse link along the
    one-parameter subgroup of `X ℓ`: `‖ρ ((Vc 0 ℓ)⁻¹ Vc s ℓ) - 1‖ ≤ 2 ‖X ℓ‖ |s|`, for
    `|s| ‖X ℓ‖ ≤ 1 / 2`. -/
theorem frobNorm_rep_regionCurve_sub_one_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} {v : Link4D Nc → carrierRange L} {X : Link4D Nc → rangeTangent L}
    {Vc : ℝ → Link4D Nc → G} (hc : IsRegionCurve L v X Vc) (s : ℝ) (ℓ : Link4D Nc)
    (hs : |s| * frobNorm (X ℓ).1 ≤ 1 / 2) :
    frobNorm (L.carrier.rep.ρ ((Vc 0 ℓ)⁻¹ * Vc s ℓ) - 1) ≤ 2 * frobNorm (X ℓ).1 * |s| := by
  have hinv : ((carrierOnto L (Vc 0 ℓ))⁻¹).1.1 * (carrierOnto L (Vc 0 ℓ)).1.1 = 1 := by
    have h : (carrierOnto L (Vc 0 ℓ))⁻¹ * carrierOnto L (Vc 0 ℓ) = 1 := inv_mul_cancel _
    have h' := congrArg (fun c : carrierRange L ↦ c.1.1) h
    exact h'
  have e : L.carrier.rep.ρ ((Vc 0 ℓ)⁻¹ * Vc s ℓ) - 1 =
      ((carrierOnto L (Vc 0 ℓ))⁻¹).1.1 *
        ((carrierOnto L (Vc s ℓ)).1.1 - (carrierOnto L (Vc 0 ℓ)).1.1) := by
    rw [mul_sub, hinv, rep_inv_mul_eq_carrier]
  rw [e, frobNorm_unitary_mul_left ((carrierOnto L (Vc 0 ℓ))⁻¹).1, hc s ℓ, hc 0 ℓ]
  have hs' : |s - 0| * frobNorm (X ℓ).1 ≤ 1 / 2 := by
    rw [sub_zero]
    exact hs
  have h := frobNorm_oneParam_curve_sub_le L (v ℓ) (X ℓ) 0 s hs'
  rw [sub_zero] at h
  exact h

/-- **THE TWO FACTORS ALONG A CURVE MULTIPLY TO THE UNIT**: `ρ` of
    `(Vc 0 ℓ)⁻¹ Vc s ℓ (Vc 0 ℓ)⁻¹ Vc (-s) ℓ` is the unit matrix. -/
theorem rep_regionCurve_pair_eq_one (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} {v : Link4D Nc → carrierRange L} {X : Link4D Nc → rangeTangent L}
    {Vc : ℝ → Link4D Nc → G} (hc : IsRegionCurve L v X Vc) (s : ℝ) (ℓ : Link4D Nc) :
    L.carrier.rep.ρ ((Vc 0 ℓ)⁻¹ * Vc s ℓ * ((Vc 0 ℓ)⁻¹ * Vc (-s) ℓ)) = 1 := by
  have hcar : carrierOnto L ((Vc 0 ℓ)⁻¹ * Vc s ℓ * ((Vc 0 ℓ)⁻¹ * Vc (-s) ℓ)) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, hc s ℓ, hc (-s) ℓ, hc 0 ℓ, oneParam_zero, mul_one,
      inv_mul_cancel_left, inv_mul_cancel_left, ← oneParam_add, add_neg_cancel, oneParam_zero]
  rw [← carrierRangeRep_apply_carrierOnto L, hcar]
  exact (carrierRangeRep L).ρ_one

/-- **THE KERNEL ALONG A CURVE OF COARSE FIELDS.** For a curve that moves the coarse links along
    their one-parameter subgroups, `|s| ‖X ℓ‖ ≤ 1 / 2` at every link and `K₁` at least
    `2 |a| ‖1‖ |s| Σ ‖X ℓ‖`: at every fine field the kernel at `Vc s` lies between
    `exp (-K₁)` and `exp K₁` times the kernel at `Vc 0`. -/
theorem stapledBlockKer_regionCurve_bounds (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {v : Link4D Nc → carrierRange L}
    {X : Link4D Nc → rangeTangent L} {Vc : ℝ → Link4D Nc → G}
    (hc : IsRegionCurve L v X Vc) (a s : ℝ)
    (hs : ∀ ℓ : Link4D Nc, |s| * frobNorm (X ℓ).1 ≤ 1 / 2) {K₁ : ℝ}
    (hK₁ : 2 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) * |s| *
      (∑ ℓ : Link4D Nc, frobNorm (X ℓ).1) ≤ K₁)
    (U : Link4D Nf → G) :
    Real.exp (-K₁) * stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U (Vc 0) ≤
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U (Vc s) ∧
      stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U (Vc s) ≤
        Real.exp K₁ *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U (Vc 0) := by
  have hN1 : 0 ≤ frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) := frobNorm_nonneg _
  have h1 : ∑ ℓ : Link4D Nc,
      |a| * (frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        frobNorm (L.carrier.rep.ρ ((Vc 0 ℓ)⁻¹ * Vc s ℓ) - 1)) ≤ K₁ := by
    refine (Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (frobNorm_rep_regionCurve_sub_one_le L hc s ℓ (hs ℓ)) hN1)
      (abs_nonneg a)).trans ?_
    have e : ∑ ℓ : Link4D Nc, |a| *
        (frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
          (2 * frobNorm (X ℓ).1 * |s|)) =
        2 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) * |s| *
          (∑ ℓ : Link4D Nc, frobNorm (X ℓ).1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [e]
    exact hK₁
  have h := stapledBlockKer_triple_bounds L.carrier.rep a U (Vc 0) (Vc s) (Vc s) h1
    (le_refl _) (le_refl _)
  exact ⟨h.1, h.2.1⟩

/-- **THE PRODUCT OF THE KERNELS AT `Vc s` AND `Vc (-s)`, FROM BOTH SIDES.** Along such a curve,
    with `|s| ‖X ℓ‖ ≤ 1 / 2` at every link and `K` at least `2 |a| ‖1‖ s² Σ ‖X ℓ‖²`: at every
    fine field the product of the kernels at `Vc s` and `Vc (-s)` lies between `exp (-2 K)`
    and `exp (2 K)` times the square of the kernel at `Vc 0`. -/
theorem stapledBlockKer_regionCurve_pair_bounds (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {v : Link4D Nc → carrierRange L}
    {X : Link4D Nc → rangeTangent L} {Vc : ℝ → Link4D Nc → G}
    (hc : IsRegionCurve L v X Vc) (a s : ℝ)
    (hs : ∀ ℓ : Link4D Nc, |s| * frobNorm (X ℓ).1 ≤ 1 / 2) {K : ℝ}
    (hK : 2 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) * s ^ 2 *
      (∑ ℓ : Link4D Nc, frobNorm (X ℓ).1 ^ 2) ≤ K)
    (U : Link4D Nf → G) :
    Real.exp (-(2 * K)) *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U (Vc 0) ^ 2 ≤
        stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U (Vc s) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U (Vc (-s)) ∧
      stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U (Vc s) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U (Vc (-s)) ≤
        Real.exp (2 * K) *
          stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U (Vc 0) ^ 2 := by
  have hN1 : 0 ≤ frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) := frobNorm_nonneg _
  have h2 : ∑ ℓ : Link4D Nc,
      |a| * (frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        frobNorm (L.carrier.rep.ρ ((Vc 0 ℓ)⁻¹ * Vc s ℓ) - 1) ^ 2) ≤ 2 * K := by
    refine (Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobNorm_nonneg _)
        (frobNorm_rep_regionCurve_sub_one_le L hc s ℓ (hs ℓ)) 2) hN1)
      (abs_nonneg a)).trans ?_
    have e : ∑ ℓ : Link4D Nc, |a| *
        (frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
          (2 * frobNorm (X ℓ).1 * |s|) ^ 2) =
        2 * (2 * |a| * frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) * s ^ 2 *
          (∑ ℓ : Link4D Nc, frobNorm (X ℓ).1 ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [mul_pow, sq_abs]
      ring
    rw [e]
    linarith only [hK]
  have h3 : ∑ ℓ : Link4D Nc,
      |a| * (frobNorm (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
        frobNorm (L.carrier.rep.ρ ((Vc 0 ℓ)⁻¹ * Vc s ℓ * ((Vc 0 ℓ)⁻¹ * Vc (-s) ℓ)) - 1)) ≤
        0 := by
    refine le_of_eq (Finset.sum_eq_zero fun ℓ _ ↦ ?_)
    rw [rep_regionCurve_pair_eq_one L hc s ℓ, sub_self, frobNorm_zero, mul_zero, mul_zero]
  have hlo := stapledBlockKer_triple_mul_ge L.carrier.rep a U (Vc 0) (Vc s) (Vc (-s)) h2 h3
  have hhi := (stapledBlockKer_triple_bounds L.carrier.rep a U (Vc 0) (Vc s) (Vc (-s))
    (le_refl _) h2 h3).2.2
  rw [add_zero] at hlo hhi
  exact ⟨hlo, hhi⟩

/-! ## Section 4. A fine field with a clean collar and a small share off the chart exists -/

/-- A measurable function of the fine field with the values `0` and `1` whose mean under one
    step at a fine weight is below one has a zero. -/
theorem exists_zero_of_weightCondFluctExpect_lt_one {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    {χ : (Link4D Nf → G) → ℝ} (h01 : ∀ U, χ U = 0 ∨ χ U = 1) (V : Link4D Nc → G)
    (h : weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W χ V < 1) :
    ∃ U : Link4D Nf → G, χ U = 0 := by
  by_contra hne
  have hχ : χ = fun _ ↦ (1 : ℝ) := funext fun U ↦
    (h01 U).resolve_left fun h0 ↦ hne ⟨U, h0⟩
  rw [hχ, ← stepSetCondExpectW_true_eq G hs a W (fun _ ↦ (1 : ℝ)) V (fun _ ↦ (1 : G)),
    stepSetCondExpectW_const G hs a hW hWpos (fun _ : Link4D Nf ↦ True) 1 V
      (fun _ ↦ (1 : G))] at h
  exact lt_irrefl _ h

/-- **A GOOD FINE FIELD EXISTS.** For `0 < a_ker ≤ 1 / (10¹⁷ d²)` and thresholds with
    `256 δ_f < δ_w` there are `D₀`, `c_gain > 0`, `T_c_max > 0`, `β_c ≥ 1` such that for every
    region `Λ`, a coarse field `V` with pair deficits at most `T_c ≤ T_c_max` on the
    `(D₀ + 4)`-collar of the `3`-collar of `Λ`, `β ≥ β_c`, a radius `r1` above twice the
    radius of the cells, and `p0 > 0` with
    `(1 + 1 / p0) card (3-collar) exp (-(c_gain β / 4)) < 1`: there is a fine field with no bad
    cell in the `3`-collar of `Λ` whose share off the chart of the canonical background of `V`
    at the half side `r1` is at most `p0`. -/
theorem exists_good_fine_field (L : IsCompactConnectedSimpleLieGroup G) {a_ker : ℝ}
    (ha_pos : 0 < a_ker) (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2))
    {δ_f δ_w : ℝ} (hδf : 0 < δ_f) (hgap : 256 * δ_f < δ_w) :
    ∃ (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
        (V : Link4D Nc → G) {T_c r1 p0 β : ℝ},
        0 ≤ T_c → T_c ≤ T_c_max →
        (∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3 Λ) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D V P_c) ≤ T_c) →
        Real.sqrt (6112 * δ_f + 8 * δ_w) <
          frobLogRadius (carrierRange L) (isClosed_carrierRange L) →
        2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r1 →
        Real.sqrt (blockFibreLieDim L : ℝ) * r1 <
          haarChartRadius (carrierRange L) (isClosed_carrierRange L) →
        0 < p0 → β_c ≤ β →
        (1 + 1 / p0) *
          (((regCollarBlocks Nc 3 Λ).card : ℝ) * Real.exp (-(c_gain * β / 4))) < 1 →
        ∃ U₀ : Link4D Nf → G,
          U₀ ∉ cellsBadSet L hNf δ_f δ_w V (regCollarBlocks Nc 3 Λ) ∧
          regOffChartRatio L hNf Λ (a_ker * β) β (fun u ↦ canonicalCoarseBg hNf V u.1) r1 V
            (regOutProj hNf Λ U₀) ≤ p0 := by
  have hδw : 0 < δ_w := by linarith only [hδf, hgap]
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀, hcg, hTc, hβc, hcost⟩ :=
    weightCondFluctExpect_cellsBadInd_le L ha_pos ha_max hδf hgap
  refine ⟨D₀, c_gain, T_c_max, β_c, hD₀, hcg, hTc, hβc, ?_⟩
  intro Nc Nf _ _ hNf Λ V T_c r1 p0 β hTc0 hTc1 hV hdel hr1 hhaar hp0 hβ hlt
  have hsq : 0 < Real.sqrt (6112 * δ_f + 8 * δ_w) :=
    Real.sqrt_pos.mpr (by linarith only [hδf, hδw])
  have hr10 : 0 < r1 := by linarith only [hsq, hr1]
  have hP := hcost hNf (regCollarBlocks Nc 3 Λ) V hTc0 hTc1 hV hβ
  obtain ⟨χ, -, h01, hmean, hgood⟩ := exists_good_field_cut L hNf Λ (regCollarBlocks Nc 3 Λ)
    (Finset.Subset.refl _) hδf hδw hdel hr1 hr10 hhaar hp0 V hP
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  obtain ⟨U₀, hU₀⟩ := exists_zero_of_weightCondFluctExpect_lt_one hs (a_ker * β)
    (continuous_wilsonBoltzmann4D G (N := Nf) hs β)
    (fun U ↦ wilsonBoltzmann4D_pos L.carrier.wilsonPlaq β U) h01 V (hmean.trans_lt hlt)
  exact ⟨U₀, hgood U₀ hU₀⟩

/-- The constant of the first difference of a link action is positive at a positive
    sharpness. -/
theorem linkForceConst_pos (L : IsCompactConnectedSimpleLieGroup G) {a : ℝ} (ha : 0 < a) :
    0 < linkForceConst L a := by
  have h1 : 0 < traceNorm L.repDim := by
    have hne : Nonempty (Fin L.repDim) := ⟨⟨0, lt_of_lt_of_le two_pos L.hrepDim⟩⟩
    unfold traceNorm
    exact mul_pos two_pos (norm_pos_iff.mpr one_ne_zero)
  have h2 : 0 < Real.sqrt (blockFibreLieDim L : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lieDim_pos L))
  have h3 : 0 < |a| := abs_pos.mpr ha.ne'
  unfold linkForceConst
  positivity

end General

/-! ## Section 5. The stiffness of the whole weight of the first block level of SU(2) -/

section SU2

local notation "su2L" => su2IsCompactConnectedSimpleLieGroup
local notation "su2d" => su2IsCompactConnectedSimpleLieGroup.repDim

set_option maxHeartbeats 3200000 in
-- Section 1 at SU(2), the closing statement of root 2654 and the statement at one outside of
-- root 2672 are unified with the hypotheses of this statement; the elaboration exceeds the
-- default limit.
/-- **THE STIFFNESS OF THE WHOLE WEIGHT OF THE FIRST BLOCK LEVEL OF SU(2) FROM ONE GOOD FINE
    FIELD.** There is `r_0 > 0`, at most `1 / 4032`, such that for a punctured ring group, a
    curve `Vc` that moves the coarse links along their one-parameter subgroups, a dial
    `κ ≥ κ₀` with the coupling `κ` and the sharpness `a_ker κ`, and ONE fine field `U₀` with no
    bad cell in the `3`-collar of the region at `Vc 0` and a share off the chart of the
    canonical background of `Vc 0` at most `p0`: under the conditions on the radii, the
    constants of the curve and the box, and the relative form of root 1704 at `Vc 0` on a ball
    inside the region, there is a curve of exact frames `Bg` at the outside of `U₀`, and with
    `Z V` the whole weight of the first block level at the coarse field `V`

        |(-log Z (Vc t) - log Z (Vc (-t)) + 2 log Z (Vc 0)) -
            (κ su2ClassicalStiffness - su2PeakSecondDiff κ)|
          ≤ su2FrameRemainder + 2 (-log (1 - δ)) + 2 (-log (1 - exp (2 K₁) p0))
            + relProdOsc J K₁ c0 cS exp (2 K) + exp (2 K₁) (relOsc J K₁ exp K₁)²,

    the classical stiffness and the peaks read at the frames `Bg` and at the outside of `U₀`,
    `K₁` at least `2 |a_ker κ| ‖1‖ t Σ ‖X ℓ‖`, `K` at least `2 |a_ker κ| ‖1‖ t² Σ ‖X ℓ‖²`,
    `c0 = 2 exp (-K)`, `cS = 2 exp K + (exp K₁ - exp (-K₁))² / 4`. No mean over the fine
    field and no other outside enters: the outside is screened. -/
theorem su2_firstBlockWeight_stiffness_of_good_field :
    ∃ r_0 : ℝ, 0 < r_0 ∧ r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker κ₀ κ c R rb δ p0 K₁ K δ_f δ_w r1 r_plaq r_align rA rA' rB rB' rC r_al t E Ew C₂ r
          κ₂ rp ra bP bL b₂P b₂L : ℝ} {z : Site4D Nc} {I RJ J : ℕ}
        (U₀ : Link4D Nf → SU2Group) (v : Link4D Nc → carrierRange su2L)
        (X : Link4D Nc → rangeTangent su2L) (Vc : ℝ → Link4D Nc → SU2Group) (ρ : ℕ),
        0 < δ_f → 0 < δ_w →
        Real.sqrt (6112 * δ_f + 8 * δ_w) <
          frobLogRadius (carrierRange su2L) (isClosed_carrierRange su2L) →
        2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r1 →
        7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq →
        5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align →
        U₀ ∉ cellsBadSet su2L hNf δ_f δ_w (Vc 0)
          (regCollarBlocks Nc 3 (puncturedAnnulus4D z₀ r_in (n + 1) H)) →
        0 < a_ker → a_ker ≤ 1 → 0 < rA → 0 < rB →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * rA ≤ r_0 →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * rB ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rA + r_plaq + r_align ≤ a_ker / 10 ^ 18 →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rA ≤
          cleanCollarPathRadius su2L →
        4 * forceConst su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker r_plaq r_align /
          (a_ker / (16 * 10 ^ 8)) ≤ rA' →
        rA' < rA →
        2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rB +
            (r_plaq + 3 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * rA')) +
            (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * rA')) ≤
          a_ker / 10 ^ 18 →
        2 * (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * rA')) +
            15 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rB ≤ cleanCollarPathRadius su2L →
        0 < t → 0 ≤ E → (∀ ℓ : Link4D Nc, frobNorm (X ℓ).1 ≤ E) → t * E ≤ 1 / 4 →
        rB' < rB → 0 < rC →
        r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * rA') + E * t ≤ r_al →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * rC ≤ r_0 →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * (2 * rC) ≤ radBall su2d / 24 →
        6 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * rB') ≤ rB →
        6 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * rB') ≤ rC →
        2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rB +
            (r_plaq + 3 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * rA')) + r_al ≤
          a_ker / 10 ^ 18 →
        2 * r_al + 15 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rB ≤
          cleanCollarPathRadius su2L →
        rp = r_plaq + 3 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * rA') +
          3 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * rB') →
        ra = r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * rB') →
        2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rC + rp + ra ≤ a_ker / 10 ^ 18 →
        2 * ra + 15 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rC ≤
          cleanCollarPathRadius su2L →
        IsRegionCurve su2L v X Vc →
        (∀ ℓ : Link4D Nc, ρ < linkShell z₀ r_in ℓ → frobNorm (X ℓ).1 = 0) →
        1 < r →
        κ₂ = a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst su2L a_ker 1 * (r - r⁻¹) →
        0 < κ₂ →
        0 < Ew → regionSpeed su2L z₀ r_in n H X r ≤ Ew →
        2 * linkForceConst su2L a_ker * Ew * t / κ₂ ≤ rB' →
        0 < C₂ → regionCurveSecondConst su2L a_ker E Ew κ₂ r ≤ C₂ →
        -- the share off the chart
        2 * (3 / 2 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r1) +
            (2 * (2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rA') +
              2 * (2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rB'))) ≤ rb →
        3 / 2 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r1) +
            (2 * (2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rA') +
              2 * (2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rB')) <
          frobLogRadius (carrierRange su2L) (isClosed_carrierRange su2L) →
        regOffChartRatio su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) (a_ker * κ) κ
          (fun u ↦ canonicalCoarseBg hNf (Vc 0) u.1) r1 (Vc 0)
          (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀) ≤ p0 →
        Real.exp (2 * K₁) * p0 < 1 →
        -- the box of the fluctuations and the dial
        4 ≤ a_ker * κ₀ → 0 < R →
        bP = 8 * linkForceConst su2L a_ker * Ew / κ₂ →
        bL = 2 * linkForceConst su2L a_ker * Ew / κ₂ →
        b₂P = 4 * C₂ / κ₂ → b₂L = C₂ / κ₂ →
        16 * (t * bP) ≤ 1 → 8 * (t ^ 2 * b₂P) ≤ 1 →
        8 * (t * bL) ≤ radBallDbl su2d → 4 * (t ^ 2 * b₂L) ≤ radBallDbl su2d →
        0 < c → 8 ≤ c * Real.sqrt κ₀ →
        c * (Real.sqrt (blockFibreLieDim su2L : ℝ) * R) ≤ 1 / 161280 →
        R / Real.sqrt κ₀ ≤ rb →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * rb ≤ r_0 →
        Real.sqrt (blockFibreLieDim su2L : ℝ) * rb <
          haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L) →
        2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rb + rp + ra ≤ a_ker / 10 ^ 18 →
        2 * ra + 15 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rb ≤
          cleanCollarPathRadius su2L →
        (2 : ℝ) ^ (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)) *
            Real.exp (su2FrameEta Nc (puncturedAnnulus4D z₀ r_in (n + 1) H) -
              su2ModulusRate a_ker * R ^ 2 / 4) ≤ δ →
        δ < 1 → κ₀ ≤ κ →
        -- the links at rest
        (∀ s : ℝ, ∀ ℓ : Link4D Nc, frobNorm (X ℓ).1 = 0 → Vc s ℓ = Vc 0 ℓ) →
        (∀ ℓ ∈ (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H))ᶜ,
          frobNorm (X ℓ).1 = 0) →
        (∀ ℓ : Link4D Nc, I + 2 < siteInfDist z ℓ.1 → frobNorm (X ℓ).1 = 0) →
        -- the relative form and the size of the move
        Relative su2L a_ker κ hNf z I RJ J (Vc 0) →
        (∀ e : Link4D Nf, regNonTreeLinkSet hNf (concentricBlockBall4D z RJ) e →
          regNonTreeLinkSet hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) e) →
        2 * |a_ker * κ| * frobNorm (1 : Matrix (Fin su2d) (Fin su2d) ℂ) * t *
          (∑ ℓ : Link4D Nc, frobNorm (X ℓ).1) ≤ K₁ →
        2 * |a_ker * κ| * frobNorm (1 : Matrix (Fin su2d) (Fin su2d) ℂ) * t ^ 2 *
          (∑ ℓ : Link4D Nc, frobNorm (X ℓ).1 ^ 2) ≤ K →
        ∃ Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → SU2Group,
          FrameCurve su2L hNf z₀ r_in (n + 1) H a_ker Bg
            (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀) Vc t rp ra r⁻¹ bP bL
            (2 * E * r ^ ρ) b₂P b₂L (4 * E ^ 2 * r ^ ρ) ∧
          |(-Real.log (stepStapledWeight SU2Group (Nf := Nf) (Nc := Nc) (su2L).carrier.wilsonPlaq
                  (a_ker * κ) (wilsonBoltzmann4D (su2L).carrier.wilsonPlaq κ) (Vc t)) +
                -Real.log (stepStapledWeight SU2Group (Nf := Nf) (Nc := Nc)
                  (su2L).carrier.wilsonPlaq (a_ker * κ)
                  (wilsonBoltzmann4D (su2L).carrier.wilsonPlaq κ) (Vc (-t))) -
                2 * -Real.log (stepStapledWeight SU2Group (Nf := Nf) (Nc := Nc)
                  (su2L).carrier.wilsonPlaq (a_ker * κ)
                  (wilsonBoltzmann4D (su2L).carrier.wilsonPlaq κ) (Vc 0))) -
              (κ * su2ClassicalStiffness hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker Bg
                  (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀) Vc t -
                su2PeakSecondDiff hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker κ Bg
                  (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀) t)| ≤
            (su2FrameRemainder a_ker c R t r⁻¹ bP bL (2 * E * r ^ ρ) b₂P b₂L
                  (4 * E ^ 2 * r ^ ρ) r_in
                  (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)) +
                2 * (-Real.log (1 - δ)) + 2 * (-Real.log (1 - Real.exp (2 * K₁) * p0))) +
              (relProdOsc J K₁ (2 * Real.exp (-K))
                  (2 * Real.exp K + (Real.exp K₁ - Real.exp (-K₁)) ^ 2 / 4) *
                  Real.exp (2 * K) +
                Real.exp (2 * K₁) / 2 *
                  ((relOsc J K₁ * Real.exp K₁) ^ 2 + (relOsc J K₁ * Real.exp K₁) ^ 2)) := by
  obtain ⟨r_a, hra0, -, hra_le, hframes⟩ :=
    exists_frameCurve_of_good_field su2L su2_sharpChartConvexity su2_radiusNormaliserLaw
  obtain ⟨r_b, hrb0, -, hfib⟩ := su2_abs_fibreStiffness_sub_le
  refine ⟨min r_a r_b, lt_min hra0 hrb0, (min_le_left _ _).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker κ₀ κ c R rb δ p0 K₁ K δ_f δ_w r1 r_plaq r_align rA rA'
    rB rB' rC r_al t E Ew C₂ r κ₂ rp ra bP bL b₂P b₂L z I RJ J U₀ v X Vc ρ hδf hδw hdel hr1
    hrplaq hralign hgood ha0 ha1 hrA hrB hmA hmB hcapA hcolA hforce hrA'lt hcapB hcolB ht hE0
    hEX htE hrB'lt hrC hral hmC hrad h6B h6C hcapC hcolC hrp hra hcapD hcolD hcurve hsupp hr
    hκ₂ hκ₂0 hEw0 hEw hrB' hC₂0 hC₂ hrbge hlog hshare hε h4 hR hbP hbL hb₂P hb₂L hs1 hs2 hs3
    hs4 hc hc8 hcR hRrb hmrb hhaar hcaprb hcolrb hδtail hδ1 hκ hrest hoffX hfarX hrel hball hK₁
    hK
  -- the curve of exact frames at the outside of the good field
  obtain ⟨Bg, hF, hdist⟩ := hframes hNf z₀ r_in n H U₀ v X Vc ρ hδf hδw hdel hr1 hrplaq hralign
    hgood ha0 ha1 hrA hrB (hmA.trans (min_le_left _ _)) (hmB.trans (min_le_left _ _)) hcapA
    hcolA hforce hrA'lt hcapB hcolB ht.le hE0 hEX htE hrB'lt hrC hral
    (hmC.trans (min_le_left _ _)) hrad h6B h6C hcapC hcolC hrp hra hcapD hcolD hcurve hsupp hr
    hκ₂ hκ₂0 hEw hrB' hC₂0.le hC₂
  rw [← hbP, ← hbL, ← hb₂P, ← hb₂L] at hF
  -- signs
  have hsq : 0 < Real.sqrt (6112 * δ_f + 8 * δ_w) :=
    Real.sqrt_pos.mpr (by linarith only [hδf, hδw])
  have hr10 : 0 < r1 := by linarith only [hsq, hr1]
  have hrplaq0 : 0 ≤ r_plaq := by linarith only [hrplaq, hsq]
  have hralign0 : 0 ≤ r_align := by linarith only [hralign, hsq]
  have hm0 : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) := Real.sqrt_nonneg _
  have hm1 : 1 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) := by
    rw [Real.one_le_sqrt]
    exact Nat.one_le_cast.mpr (lieDim_pos su2L)
  have hκa0 : 0 < a_ker / (16 * 10 ^ 8) := div_pos ha0 (by norm_num)
  have hrA'0 : 0 ≤ rA' := (div_nonneg (mul_nonneg (by norm_num)
    (forceConst_nonneg su2L hNf _ ha0.le hrplaq0 hralign0)) hκa0.le).trans hforce
  have hf0 : 0 < linkForceConst su2L a_ker := linkForceConst_pos su2L ha0
  have hrB'0 : 0 ≤ rB' := (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    hf0.le) hEw0.le) ht.le) hκ₂0.le).trans hrB'
  have hmr1 : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * r1 := mul_nonneg hm0 hr10.le
  have hmA' : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * rA' := mul_nonneg hm0 hrA'0
  have hmB' : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * rB' := mul_nonneg hm0 hrB'0
  have hr1m : r1 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * r1 := by
    have h := mul_le_mul_of_nonneg_right hm1 hr10.le
    rw [one_mul] at h
    exact h
  have hr1rb : r1 ≤ rb := by linarith only [hrbge, hr1m, hmA', hmB', hmr1]
  have hrbp : 0 < rb := lt_of_lt_of_le hr10 hr1rb
  have hlog20 : frobLogRadius (carrierRange su2L) (isClosed_carrierRange su2L) ≤ 1 / 20 :=
    min_le_right _ _
  have hsm1 : Real.sqrt (blockFibreLieDim su2L : ℝ) * r1 ≤ 1 / 10 := by
    linarith only [hlog, hlog20, hmA', hmB', hmr1]
  have hc1 : Real.sqrt (blockFibreLieDim su2L : ℝ) * r1 <
      haarChartRadius (carrierRange su2L) (isClosed_carrierRange su2L) :=
    (mul_le_mul_of_nonneg_left hr1rb hm0).trans_lt hhaar
  have hral0 : 0 ≤ r_al := by
    have h := mul_nonneg hE0 ht.le
    linarith only [hral, hralign0, hmA', h]
  have hrp0 : 0 ≤ rp := by linarith only [hrp, hrplaq0, hmA', hmB']
  have hra00 : 0 ≤ ra := by linarith only [hra, hral0, hmB']
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hϑ0 : 0 < r⁻¹ := inv_pos.mpr hr0
  have hϑ1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hbP0 : 0 < bP := by
    rw [hbP]
    exact div_pos (mul_pos (mul_pos (by norm_num) hf0) hEw0) hκ₂0
  have hbL0 : 0 < bL := by
    rw [hbL]
    exact div_pos (mul_pos (mul_pos (by norm_num) hf0) hEw0) hκ₂0
  have hb₂P0 : 0 < b₂P := by
    rw [hb₂P]
    exact div_pos (mul_pos (by norm_num) hC₂0) hκ₂0
  have hb₂L0 : 0 < b₂L := by
    rw [hb₂L]
    exact div_pos hC₂0 hκ₂0
  have hpow0 : 0 ≤ r ^ ρ := pow_nonneg hr0.le ρ
  have he₁ : 0 ≤ 2 * E * r ^ ρ := mul_nonneg (mul_nonneg (by norm_num) hE0) hpow0
  have he₂ : 0 ≤ 4 * E ^ 2 * r ^ ρ := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg E)) hpow0
  -- the kernel along the curve
  have hN1 : 0 ≤ frobNorm (1 : Matrix (Fin su2d) (Fin su2d) ℂ) := frobNorm_nonneg _
  have hX0 : 0 ≤ ∑ ℓ : Link4D Nc, frobNorm (X ℓ).1 := Finset.sum_nonneg fun ℓ _ ↦
    frobNorm_nonneg _
  have hX20 : 0 ≤ ∑ ℓ : Link4D Nc, frobNorm (X ℓ).1 ^ 2 := Finset.sum_nonneg fun ℓ _ ↦
    sq_nonneg _
  have hA0 : 0 ≤ 2 * |a_ker * κ| * frobNorm (1 : Matrix (Fin su2d) (Fin su2d) ℂ) :=
    mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) hN1
  have hK₁0 : 0 ≤ K₁ := (mul_nonneg (mul_nonneg hA0 ht.le) hX0).trans hK₁
  have hK0 : 0 ≤ K := (mul_nonneg (mul_nonneg hA0 (sq_nonneg t)) hX20).trans hK
  have hsX : ∀ s : ℝ, |s| ≤ t → ∀ ℓ : Link4D Nc, |s| * frobNorm (X ℓ).1 ≤ 1 / 2 :=
    fun s hs ℓ ↦ by
      have h1 := mul_le_mul hs (hEX ℓ) (frobNorm_nonneg _) ht.le
      linarith only [h1, htE]
  have hkcurve : ∀ s : ℝ, |s| ≤ t → ∀ U' : Link4D Nf → SU2Group,
      Real.exp (-K₁) * stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) (su2L).carrier.wilsonPlaq
            (a_ker * κ) U' (Vc 0) ≤
          stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) (su2L).carrier.wilsonPlaq (a_ker * κ) U'
            (Vc s) ∧
        stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) (su2L).carrier.wilsonPlaq (a_ker * κ) U'
            (Vc s) ≤
          Real.exp K₁ * stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) (su2L).carrier.wilsonPlaq
            (a_ker * κ) U' (Vc 0) := fun s hs U' ↦ by
    have hKs : 2 * |a_ker * κ| * frobNorm (1 : Matrix (Fin su2d) (Fin su2d) ℂ) * |s| *
        (∑ ℓ : Link4D Nc, frobNorm (X ℓ).1) ≤ K₁ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hA0) hX0).trans hK₁
    exact stapledBlockKer_regionCurve_bounds su2L hcurve (a_ker * κ) s (hsX s hs) hKs U'
  have htt : |t| ≤ t := le_of_eq (abs_of_pos ht)
  have hmt : |-t| ≤ t := le_of_eq (by rw [abs_neg, abs_of_pos ht])
  have hpair : ∀ U' : Link4D Nf → SU2Group,
      Real.exp (-(2 * K)) * stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc)
          (su2L).carrier.wilsonPlaq (a_ker * κ) U' (Vc 0) ^ 2 ≤
          stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) (su2L).carrier.wilsonPlaq (a_ker * κ) U'
              (Vc t) *
            stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) (su2L).carrier.wilsonPlaq (a_ker * κ)
              U' (Vc (-t)) ∧
        stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) (su2L).carrier.wilsonPlaq (a_ker * κ) U'
              (Vc t) *
            stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) (su2L).carrier.wilsonPlaq (a_ker * κ)
              U' (Vc (-t)) ≤
          Real.exp (2 * K) * stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc)
            (su2L).carrier.wilsonPlaq (a_ker * κ) U' (Vc 0) ^ 2 := fun U' ↦
    stapledBlockKer_regionCurve_pair_bounds su2L hcurve (a_ker * κ) t (hsX t htt) hK U'
  have hkpos : ∀ U' : Link4D Nf → SU2Group,
      0 < stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) (su2L).carrier.wilsonPlaq (a_ker * κ) U'
        (Vc 0) := fun U' ↦
    stapledBlockKer_pos SU2Group (su2L).carrier.continuous_wilsonPlaq (a_ker * κ) U' (Vc 0)
  have hsum : ∀ U' : Link4D Nf → SU2Group,
      2 * Real.exp (-K) * stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc)
            (su2L).carrier.wilsonPlaq (a_ker * κ) U' (Vc 0) ≤
          stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) (su2L).carrier.wilsonPlaq (a_ker * κ) U'
              (Vc t) +
            stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) (su2L).carrier.wilsonPlaq (a_ker * κ)
              U' (Vc (-t)) ∧
        stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) (su2L).carrier.wilsonPlaq (a_ker * κ) U'
              (Vc t) +
            stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) (su2L).carrier.wilsonPlaq (a_ker * κ)
              U' (Vc (-t)) ≤
          (2 * Real.exp K + (Real.exp K₁ - Real.exp (-K₁)) ^ 2 / 4) *
            stapledBlockKer SU2Group (Nf := Nf) (Nc := Nc) (su2L).carrier.wilsonPlaq (a_ker * κ)
              U' (Vc 0) := fun U' ↦
    add_bounds_of_mul_bounds (hkpos U') hK0 (hkcurve t htt U') (hkcurve (-t) hmt U')
      (hpair U').1 (hpair U').2
  have hc0S : 2 * Real.exp (-K) ≤ 2 * Real.exp K + (Real.exp K₁ - Real.exp (-K₁)) ^ 2 / 4 := by
    have h1 : Real.exp (-K) ≤ Real.exp K :=
      Real.exp_le_exp.mpr (by linarith only [hK0])
    have h2 := sq_nonneg (Real.exp K₁ - Real.exp (-K₁))
    linarith only [h1, h2]
  -- the weight off the chart at the three frames
  have hshares : ∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t →
      regOffChartRatio su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) (a_ker * κ) κ (Bg s) rb
        (Vc s) (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀) ≤
        Real.exp (2 * K₁) * p0 := fun s hs ↦ by
    have hst : |s| ≤ t := by
      rcases hs with h | h | h
      · rw [h]
        exact hmt
      · rw [h, abs_zero]
        exact ht.le
      · rw [h]
        exact htt
    exact regOffChartRatio_le_of_near_of_kernel_bounds su2L hNf
      (puncturedAnnulus4D z₀ r_in (n + 1) H) (a_ker * κ) κ
      (fun u ↦ canonicalCoarseBg hNf (Vc 0) u.1) (Bg s) hr10 hrbp hc1 hhaar (hdist s hst) hsm1
      hlog hrbge (Vc 0) (Vc s) (hkcurve s hst)
      (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀) hshare
  -- the stiffness of the region at the outside of the good field
  have hreg := hfib hNf z₀ r_in n H Bg
    (regOutProj hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) U₀) Vc hF ha0 ha1 h4 hR ht hrp0 hra00
    hϑ0 hϑ1 hbP0 hbL0 hb₂P0 hb₂L0 he₁ he₂ hs1 hs2 hs3 hs4 hc hc8 hcR hRrb
    (hmrb.trans (min_le_right _ _)) hhaar hcaprb hcolrb hδtail hδ1 hε hshares
    (fun s ℓ hℓ ↦ hrest s ℓ (hoffX ℓ hℓ)) hκ
  rw [su2FibreStiffness_eq_regFreeSecondDiff] at hreg
  -- the whole weight at that one outside
  have hwhole := abs_neg_log_firstBlockWeight_secondDifference_sub_le_of_relative su2L hNf
    (puncturedAnnulus4D z₀ r_in (n + 1) H) hrel hball
    (fun ℓ hℓ ↦ hrest t ℓ (hfarX ℓ hℓ)) (fun ℓ hℓ ↦ hrest (-t) ℓ (hfarX ℓ hℓ)) hK₁0 hc0S
    (hkcurve t htt) (hkcurve (-t) hmt) hsum (fun U' ↦ (hpair U').1) U₀
  refine ⟨Bg, hF, ?_⟩
  exact (abs_sub_le _ _ _).trans
    ((add_le_add hwhole hreg).trans (le_of_eq (add_comm _ _)))

end SU2

end

end Aperanton.StiffnessOfTheWholeFirstBlockWeightOfSU2AtOneGoodFineField4D
