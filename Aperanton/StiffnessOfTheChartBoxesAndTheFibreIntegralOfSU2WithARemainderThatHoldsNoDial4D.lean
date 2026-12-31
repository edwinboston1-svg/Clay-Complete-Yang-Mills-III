/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SlopeInTheDialOfTheFibreIntegralOfTheStapledStepOfSU2AlongACurveOfFrames4D
import Aperanton.GapFromTheOneSidedFormsAtADepthAndTheFallOfTheirLossWithTheDepth4D
/-!
# The stiffness of the chart boxes and of the fibre integral of SU(2) with a dial-free remainder

Namespace
`Aperanton.StiffnessOfTheChartBoxesAndTheFibreIntegralOfSU2WithARemainderThatHoldsNoDial4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`boxFreeEnergy`, `boxProbExpect_exp_neg_ge` (root 866); `boxProbExpect` and its rules (roots
639, 865, 1995); `exp_le_one_add_add_sq_mul_exp_abs` (root 1460); `LipOnBox`,
`sum_shell_weights_le`, `shellConst` (root 2164); `LipOnBox.abs_sub_zero_le` (root 2200);
`FrameCurve` (root 2205); `su2_potential_step_of_frameCurve`, `frameCurve_pairMean` (root
2214); `step_constants_in_the_dial` (root 2221); `natFreeSecondDiffFam` (root 2066),
`regPotentialFam` (root 2116), `potIndex`, `potShell`, `card_potIndex_shell_le` (root 2203);
`su2BoxStiffness`, `su2ClassicalStiffness`, `su2PeakSecondDiff`, `su2_centre_secondDiff`,
`freeSecondDiffFam_eq_nat_add` (root 2226); `su2RayDialU`, `su2RayDialU2`, `su2RayDialB`,
`su2RayDial_signs` (root 2228); `su2FibreStiffness` (root 2236);
`su2_abs_fibreStiffness_sub_boxStiffness_le` (root 2240).

## What it proves

1. `boxFreeEnergy_sub_sub_eq_neg_log`: for two continuous potentials on a box and a number
   `c`: `F W' - F W - c = -log E_W [exp (-(W' - W - c))]`.
2. `neg_log_boxProbExpect_exp_neg_bounds`: for a continuous `g` with `|g| ≤ δ` on the box:
   `E g - δ ^ 2 exp δ ≤ -log E [exp (-g)] ≤ E g`, for every `δ`.
3. `abs_boxFreeEnergy_secondDiff_sub_le`: THREE POTENTIALS ON ONE BOX. If `Wp - W₀` is within
   `δ` of a number `cp` on the box, `Wm - W₀` within `δ` of `cm`, and the sum of the two
   remainders is at most `m₂` in absolute value:
   `|F Wp + F Wm - 2 F W₀ - (cp + cm)| ≤ m₂ + 2 δ ^ 2 exp δ`.
4. `abs_boxFreeEnergy_secondDiff_sub_le_of_terms`: the same for three potentials that are
   minus sums of terms over one index set, plus constants, plus one common function, whose
   changes are Lipschitz on the box of the radius `r` with `τ (Lu ϑ ^ d q)` and whose second
   differences with `τ ^ 2 (Lu₂ ϑ ^ d q)`: the second difference of the free energies less the
   second difference of the values at the centre is at most
   `τ ^ 2 ℓ₂ + 2 (τ ℓ₁) ^ 2 exp (τ ℓ₁)`, `ℓ₁ = Lu (sqrt D r) (N' shellConst P' ϑ)`,
   `ℓ₂ = Lu₂ (sqrt D r) (N' shellConst P' ϑ)`.
5. `su2FrameChange`, `su2FrameChange2`, `su2FrameRemainder`, `su2FrameRemainder_nonneg`,
   `su2FrameRemainder_zero`: the remainder
   `t ^ 2 su2FrameChange2 + 2 (t su2FrameChange) ^ 2 exp (t su2FrameChange)`, with
   `su2FrameChange = su2RayDialU (sqrt D R) (100 (2 r_in + 3) ^ 4 shellConst 4 ϑ)` and
   `su2FrameChange2` the same with `su2RayDialU2`.
6. `su2_abs_natFreeSecondDiffFam_le`: along a curve of exact frames of SU(2) with moves of the
   first order, at EVERY dial `κ ≥ κ₀`: the second difference `natFreeSecondDiffFam` of the
   three regional potential families at `-t`, `0`, `t` on the boxes of the radius
   `R / sqrt κ` is at most `su2FrameRemainder` in absolute value.
7. `su2_abs_boxStiffness_sub_le`: at every dial `κ ≥ κ₀`:
   `|su2BoxStiffness κ - (κ su2ClassicalStiffness - su2PeakSecondDiff κ)| ≤ su2FrameRemainder`.
8. `su2_abs_fibreStiffness_sub_le`: THE STIFFNESS OF THE FIBRE INTEGRAL AT ONE DIAL. With the
   clean exterior on a chart box of a radius `rb ≥ R / sqrt κ₀`, the tail `δ < 1` and the
   weight of the complement of the chart event at the three frames at most `ε < 1` at the one
   dial `κ ≥ κ₀`:
   `|su2FibreStiffness κ - (κ su2ClassicalStiffness - su2PeakSecondDiff κ)| ≤
     su2FrameRemainder + 2 (-log (1 - δ)) + 2 (-log (1 - ε))`.

## The row

Root 2228 (`su2_boxStiffness_in_the_dial_ray`) holds: there is a number `Gl` with
`|su2BoxStiffness κ - (κ su2ClassicalStiffness - su2PeakSecondDiff κ + Gl)| ≤
2 su2RayLawConst / sqrt κ` at every dial `κ ≥ κ₀`; `Gl` is the limit at the infinite dial of
`natFreeSecondDiffFam` (root 2223), given by the Cauchy criterion (root 2155). Root 2236 holds
the same for `su2FibreStiffness` with the weight off the chart asked at every dial `κ ≥ κ₀`.
Root 2240 (`su2_abs_fibreStiffness_sub_boxStiffness_le`) compares the two stiffnesses at one
dial. Root 2214 (`su2_potential_step_of_frameCurve`) holds the chart potentials of the frames
at `s`, `s + τ`, `s - τ` on one box as minus sums of terms with the Lipschitz constants of
their changes in the statement; root 2221 holds those constants at a coupling in the dial.
Root 866 holds the sandwich `E_W' (W' - W) ≤ F W' - F W ≤ E_W (W' - W)`; root 2074 holds
`|F (Q + T) - F Q - E_Q T| ≤ 24 b ^ 2` for `|T| ≤ b ≤ 1 / 8`; root 2279 holds
`|F (Q + T) - F Q - c₀| ≤ a` for `T` within `a` of `c₀`. Statements 2 and 3 are of the second
order with the constant one and with no smallness of `δ`. Statements 6, 7 and 8 are the
statements of roots 2228 and 2236 with the number `Gl` replaced by the bound
`su2FrameRemainder` of its distance to zero, and statement 8 reads the weight off the chart
at one dial. Searched on 2026-12-25: the 51 statements of the library whose names hold
`boxFreeEnergy` or a second difference of free energies: those on `natFreeSecondDiffFam`
(roots 2066, 2155) are its differences between two dials and its limit.

## The constants at the values the hypotheses force

`su2RayDialU R` is, by its definition (roots 2208, 2221, 2228),
`(8 Pd bP + 8 Lb bL + |a_ker| pd e₁) / c ^ 2` plus the part of the normaliser
`8 a_ker M bL / (r₀ c ^ 2) + 3 Ml bL / r₀ + (2 peakLip M + 4 peakMix M ^ 2) bL / (a_ker r₀)`
plus `R`, with `Pd = plaqDblBound`, `Lb = linkActBound a_ker`, `pd = pathDblBound`,
`M = radDblBound 2 = 5 / 2`, `Ml = logRadDblBound 2 = 57 / 8`, `r₀ = radBallDbl 2 = 1 / 4032`;
`peakLip` and `peakMix` are the two constants of the part of the peak of root 2114. It is of
the first degree in the gauges `bP`, `bL`, `e₁` of the moves; `su2RayDialU2` is of the first
degree in `b₂P`, `b₂L`, `e₂` and of the second in `bP`, `bL`, `e₁`. At the largest ray
parameter the hypotheses admit, `c = 1 / (161280 sqrt m R)`: `1 / c ^ 2 = 161280 ^ 2 m R ^ 2`,
about `7.8 * 10 ^ 10 R ^ 2` at `m = 3`. The tail of statement 8 asks
`su2ModulusRate R ^ 2 / 4 ≥ D log 2 + su2FrameEta + log (1 / δ)`, so `R ^ 2` is at least
`6.4 * 10 ^ 9 (D log 2 + su2FrameEta + log (1 / δ)) / a_ker`: with it `su2FrameChange` is of
the order `sqrt D R ^ 2` times the gauges, and the remainder of the order `t ^ 2 D R ^ 4`
times their squares where `t su2FrameChange ≤ 1`. THE REMAINDER AGAINST THE LEADING TERM: the
leading term `κ su2ClassicalStiffness` is `κ t ^ 2` times the classical stiffness of the unit
step; the remainder is `t ^ 2` times a number of the region (its dimension `D`, its inner
radius, the gauges of the moves, the box `R`) that holds no dial, no number of the shells
beyond the counts, and no side of a lattice. The quotient of the remainder by the leading
term falls like `1 / κ`.

## The controls

Three equal potentials: `cp = cm = 0`, `δ = 0`, `m₂ = 0`, and statement 3 reads `0 ≤ 0`. The
half length `t = 0`: the three frames are one frame and the remainder is zero
(`su2FrameRemainder_zero`). A potential `k x ^ 2 / 2` of one coordinate on `[-r, r]` with the
changes `± e x`: `cp = cm = 0`, `m₂ = 0`, `δ = e r`, and the second difference of the free
energies is `-2 log E [exp (e x)]`, about minus `e ^ 2` times the variance, at most
`e ^ 2 r ^ 2` in absolute value: inside the bound `2 (e r) ^ 2 exp (e r)` of statement 3. Root
2228's statement gives statement 7 with `2 su2RayLawConst / sqrt κ + |Gl|` in the place of
the remainder; the remainder here is a number of the hypotheses.

## The field it works towards

The stiffness of the whole weight of the first block level with its leading coefficient (S3
of the order of the chart modulus of the weight of every level: the plan page of the wall,
sections 24.67, 24.71, 24.74): at a fine field with no bad cell on the collar the regional
second difference `regFreeSecondDiff` is `su2FibreStiffness` (root 2613), and the passage of
root 2613 over the outsides takes one number below it; the cut of root 2627 is taken at one
dial, the dial of the weight. For the chart modulus of the weight of every level (the
ingredient (iii-a) of root 845; parts (d1), (d2) of the rung theorem, the plan of the seven
statements, section 3), the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the
second premise of `complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`boxFreeEnergy_sub_sub_eq_neg_log`; `neg_log_boxProbExpect_exp_neg_bounds`;
`abs_boxFreeEnergy_secondDiff_sub_le`; `abs_boxFreeEnergy_secondDiff_sub_le_of_terms`;
`su2FrameChange`; `su2FrameChange2`; `su2FrameRemainder`; `su2FrameRemainder_nonneg`;
`su2FrameRemainder_zero`; `su2_abs_natFreeSecondDiffFam_le`; `su2_abs_boxStiffness_sub_le`;
`su2_abs_fibreStiffness_sub_le`.

## The proofs

(1) the box mean under `W` of `exp (-(W' - W))` is the quotient of the two partition
integrals (inside the proof of `boxFreeEnergy_sub_le` of root 866), and a constant comes out
of the mean. (2) from above: Jensen (`boxProbExpect_exp_neg_ge`); from below:
`exp u ≤ 1 + u + u ^ 2 exp |u|` (root 1460) under the mean and `log y ≤ y - 1`. (3) (1) and
(2) at the two changes, and the mean of the sum of the two remainders. (4) the terms against
their values at the centre: a function that is Lipschitz on the box with `c ϑ ^ d q` is
within `c ϑ ^ d q (sqrt D r)` of its value at the centre, and the weights `ϑ ^ d q` sum to at
most `N' shellConst P' ϑ`; then (3). (6) the potential side of the step of root 2214 from the
frame at `0` to the frames at `t`, `-t`, at the coupling `κ` of the dial itself, with the
constants `sqrt κ su2RayDialU`, `sqrt κ su2RayDialU2` of root 2221 at the dilation one; (4)
on the box of the radius `R / sqrt κ`, where the factors `sqrt κ` cancel. (7) (6) and the
second difference of the centre values (root 2226). (8) (7) and root 2240 at the one dial.

## The domain of the statements

Statements 1 to 4: every dimension of the box; 4: every index type. Statements 5 to 8: SU(2),
every pair of lattices with `Nf = 2 Nc`, every punctured ring group (8: of `n + 2` shells,
every inner radius), every curve of exact frames with moves of the first order, `t > 0`.
-/

set_option autoImplicit false

namespace Aperanton.StiffnessOfTheChartBoxesAndTheFibreIntegralOfSU2WithARemainderThatHoldsNoDial4D

open Aperanton.SlopeInTheDialOfTheFibreIntegralOfTheStapledStepOfSU2AlongACurveOfFrames4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D
open Aperanton.SupremumOfTheDefectAtAFrameOfTheClassicalChainAndTheThreeFamiliesOfAStencil4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D hiding flatLayerProj
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.BoxMeanExpansionWithARemainderFreeOfTheDimension4D
open Aperanton.ConvexityOfAFlatChainUnderATermOfTheOutermostLayer4D
open Aperanton.PuncturedPotentialsAtTwoCoarseFields4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.SecondDifferencesOfAPlaquetteTermOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open scoped Matrix.Norms.Frobenius
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D
open Aperanton.WordsOfConstantMatricesAndExponentialsOnAComplexChartAndTheirDilationDefect4D
open Aperanton.PlaquetteTermOfTheChartFieldAsTheTraceOfAWordOnTheComplexifiedChart4D
open Aperanton.LinkActionOfTheKernelAsTracesOfWords4D
open Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D
open Aperanton.NormaliserOfSU2InTheDial4D
open Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
open Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D
open Aperanton.DilationDefectOfTheRegionalChartPotentialAsWordsNormalisersAndJacobians4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D
open Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
open Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D
open Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D
open Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D
open Aperanton.TermsOnADoubledChartAndTheirDifferencesOverFramesByCauchyEstimates4D
open Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.RealBoundsOfATermOfTheDoubledChartOverTwoAndThreeFrames4D
open Aperanton.MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D
open Aperanton.LinkActionOfTheKernelAtAMovedFrameAsATermOfTheDoubledChart4D
open Aperanton.RadiusOfThePathsOfACoarseLinkAtAMovedFrameAsATermOfTheDoubledChart4D
open Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D
open Aperanton.LipschitzOnABoxOfTheRealFunctionalsOfATermAndOfADoubledTermOverFrames4D
open Aperanton.LinkActionOfACoarseLinkOverOneTwoAndThreeFramesOnTheRegionalBox4D
open Aperanton.SlopesOfThePartOfPeakInTheRadiusAndTheDialAndTheirCompositesOnABox4D
open Aperanton.NormaliserModelWithARadiusTermItsLogarithmAndThePartOfPeakOverFramesOnABox4D
open Aperanton.NormaliserOfACoarseLinkOfSU2OverOneTwoAndThreeFramesOnTheRegionalBox4D
open Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D
open Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D
open Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D
open Aperanton.CovarianceOfTwoFunctionsOfTheChartByTheirShellWindowsOnACleanRingGroup4D
open Aperanton.WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D
open Aperanton.ChangesOfThePlaquetteTermsBetweenFramesAsLocalTermsOfARingGroup4D
open Aperanton.JacobianTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.LocalDataOfAStepOfACurveFromTheTermsOfThreeFramesAndFamiliesOverASum4D
open Aperanton.RegionalChartPotentialAndItsDilationDefectAtAnExactFrameAsSumsOfTerms4D
open Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
open Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D
open Aperanton.MixedSecondAndThirdDifferencesOfATermOnAComplexChartByCauchyEstimates4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.MixedThirdDifferenceOfTheClassicalPartOfTheChartWithAConstantFreeOfTheLattice4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtSharpnessOne4D
open Aperanton.PointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFieldsAtSharpnessOne4D
open Aperanton.FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFields4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
open Aperanton.ShellCouplingsOfTheClassicalChainAndItsChangeWithTheInnermostCoarseLinks4D
open Aperanton.SecondDifferenceOfThreePointsOfMinimumOfALayeredEnergyAsASystemOverTheLayers4D
open Aperanton.LayerForcesOfTheSecondDifferenceOfAChainEnergyAndThreeGrowthPointsOfAChain4D
open Aperanton.SecondDifferenceOfThreeGrowthPointsOfALayeredEnergyFromFunctionValues4D
open Aperanton.HeadSourceOfTheSecondDifferenceOfTheClassicalFramesAtThreeCoarseFields4D
open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
open Aperanton.ExactFrameOfTheClassicalChainAtTheBackgroundMovedToItsPointOfMinimum4D
open Aperanton.StencilOfCoarseFieldsAtAnExactFrameAndTheFramesOfItsClassicalPoints4D
open Aperanton.ExactFramesOfTheClassicalChainAndOfAStencilOfCoarseFieldsAtSharpnessOne4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.FramesOfTwoCoarseFieldsAsMovesOfOneAnotherByTheClassicalPointsOfTheirCharts4D
open Aperanton.SecondDifferenceOfTheClassicalFramesOfACleanRingGroupAtThreeCoarseFields4D
open Aperanton.ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D
open Aperanton.MovesBetweenTheFramesOfThreeCoarseFieldsAndTheirSecondDifference4D
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
open Aperanton.FramesAndMovesOfACurveOfCoarseFieldsAtOneInnermostLink4D
open Aperanton.SlicesOfAPointOfTheChainAtTheLinksOfAShellAndTheGaugesOfAMoveOfTheFrame4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupFromTheCentredPotentials4D
open Aperanton.ForceOfABackgroundOnTheClassicalChainAndTheClassicalPointInsideTheBox4D
open Aperanton.CurveOfExactFramesWithMovesOfTheFirstOrderFromACurveOfCoarseFieldsAtOneLink4D
open Aperanton.ConstantsOfAStepOfACurveOfFramesAndTheirScalingInTheStep4D
open Aperanton.LocalStepDataOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D
open Aperanton.LimitAtTheInfiniteDialOfTheSecondDifferenceOfTheFreeEnergiesOfThreeFamilies4D
open Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D
open Aperanton.ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D
open Aperanton.LawInTheDialOfACurveOfFramesOfACleanRingGroupFromItsLocalStepData4D
open Aperanton.LawInTheDialFromLocalStepDataWithOneRadiusForEveryCountableIndexType4D
open Aperanton.VolumeFreeRemainderOfALocalTiltByCauchyEstimates4D
open Aperanton.DecayOfTheSecondResponseOfAMeanToADistantTerm4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.CovarianceOfTwoSumsOfLocalTermsOverTheShellsHoldsNoSizeOfTheRegion4D
open Aperanton.CovarianceOfASumOfLocalTermsWithTheSquareOfASumOverTheShellsHoldsNoSize4D
open Aperanton.CovariancesOfSumsOfLocalTermsOfTheChartOfACleanRingGroupOverItsShells4D
open Aperanton.SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D
open Aperanton.SecondDifferenceOfThreeMeansAlongACurveInAMovingFrameWithNoCubicRemainder4D
open Aperanton.ScalingInTheDialOfTheConstantsOfAStepAndOfTheConstantOfTheStepLaw4D
open Aperanton.LawInTheDialOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.StiffnessInTheDialOfTheIntegratedChartBoxesOfSU2AlongACurveOfExactFrames4D
open Aperanton.LawAndStiffnessInTheDialOfSU2WithAConstantFreeOfTheFirstDial4D
open scoped BigOperators Matrix Pointwise
open MeasureTheory Set
open Aperanton.SecondDifferenceOfABoxMeanInTheCovarianceAndTheBracket4D
open Aperanton.SecondDifferenceOfABoxMeanInAFrameThatMovesWithTheParameter4D
open Aperanton.ExcessEnergyOfABoxLawByTheVirialIdentityInEveryCoordinate4D
open Aperanton.ErrorOfTheShareOfARungInAMovingFrameFromCovariancesOnTheBox4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.BoxMeanResponseAndGaussianKernelStiffnessSandwich4D
open Aperanton.DialDerivativeOfTheBoxFreeEnergyAndItsSecondDifferenceOverThreeEnergies4D
open scoped Pointwise
open Aperanton.DilationOfABoxAndTheLawInTheDialOfTheFreeEnergiesWithNoDerivative4D
open Aperanton.TailOfABoxLawOutsideASmallerBoxAndTheFreeEnergiesOfTheTwoBoxes4D
open Filter Topology
open Aperanton.StiffnessOfTheWholeChartBoxesOfSU2InTheDialAlongACurveOfExactFrames4D
open scoped BigOperators
open Aperanton.ContinuumO4Restoration4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.BadCellSetAtomInclusionAndJointPolymerWeight4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.SU2FreeVarianceProxyAndTentL2BrascampLiebDipole4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.CurvedIntegratedSliceWeightConvexityAndCleanOffBoxTower4D
open Aperanton.SliceInteriorTreeGaugeReductionAndStepSetChartPullback4D
open Aperanton.StiffnessInTheDialOfTheFibreIntegralOfTheStapledStepOfSU2AlongACurveOfFrames4D
open Aperanton.GapFromTheOneSidedFormsAtADepthAndTheFallOfTheirLossWithTheDepth4D
  (exp_le_one_add_add_sq_mul_exp_abs)

/-! ## Section 1. The free energy of a box under a change of its potential -/

section Box

variable {D : ℕ} {lo hi : ℝ}

/-- **The difference of the free energies of two potentials on a box, less a number**, is minus
    the logarithm of the box mean, under the first potential, of the exponential of minus the
    difference of the two potentials less that number. -/
theorem boxFreeEnergy_sub_sub_eq_neg_log (hlt : lo < hi) {W W' : (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hW' : Continuous W') (c : ℝ) :
    boxFreeEnergy D lo hi W' - boxFreeEnergy D lo hi W - c =
      -Real.log (boxProbExpect D lo hi W (fun x ↦ Real.exp (-(W' x - W x - c)))) := by
  have hZ := boxPartition_pos hlt hW
  have hZ' := boxPartition_pos hlt hW'
  have hq : boxProbExpect D lo hi W (fun x ↦ Real.exp (-(W' x - W x))) =
      boxIterIntegral D lo hi (fun x ↦ Real.exp (-W' x)) /
        boxIterIntegral D lo hi (fun x ↦ Real.exp (-W x)) := by
    unfold boxProbExpect
    have h2 : (fun x : Fin D → ℝ ↦ Real.exp (-(W' x - W x)) * Real.exp (-W x)) =
        fun x ↦ Real.exp (-W' x) := by
      funext x
      have e : -(W' x - W x) + -W x = -W' x := by ring
      rw [← Real.exp_add, e]
    rw [h2]
  have he : (fun x : Fin D → ℝ ↦ Real.exp (-(W' x - W x - c))) =
      fun x ↦ Real.exp c * Real.exp (-(W' x - W x)) := by
    funext x
    have e : -(W' x - W x - c) = c + -(W' x - W x) := by ring
    rw [e, Real.exp_add]
  have hcont : Continuous fun x : Fin D → ℝ ↦ Real.exp (-(W' x - W x)) :=
    Real.continuous_exp.comp (hW'.sub hW).neg
  rw [he, boxProbExpect_const_mul (φ := fun x ↦ Real.exp (-(W' x - W x))) hW hcont
      (Real.exp c), hq, Real.log_mul (Real.exp_pos c).ne' (div_pos hZ' hZ).ne', Real.log_exp,
    Real.log_div hZ'.ne' hZ.ne']
  unfold boxFreeEnergy
  ring

/-- **Minus the logarithm of a box mean of an exponential, from both sides, with no smallness.**
    For a continuous `g` with `|g| ≤ δ` on the box: minus the logarithm of the box mean of
    `exp (-g)` is at most the box mean of `g`, and at least that mean less `δ ^ 2 exp δ`. -/
theorem neg_log_boxProbExpect_exp_neg_bounds (hlt : lo < hi) {W g : (Fin D → ℝ) → ℝ}
    (hW : Continuous W) (hg : Continuous g) {δ : ℝ}
    (hδ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc lo hi) → |g x| ≤ δ) :
    boxProbExpect D lo hi W g - δ ^ 2 * Real.exp δ ≤
        -Real.log (boxProbExpect D lo hi W (fun x ↦ Real.exp (-g x))) ∧
      -Real.log (boxProbExpect D lo hi W (fun x ↦ Real.exp (-g x))) ≤
        boxProbExpect D lo hi W g := by
  have hjen := boxProbExpect_exp_neg_ge hlt hW hg
  have hpos : 0 < boxProbExpect D lo hi W (fun x ↦ Real.exp (-g x)) :=
    lt_of_lt_of_le (Real.exp_pos _) hjen
  have hexp : Continuous fun x : Fin D → ℝ ↦ Real.exp (-g x) :=
    Real.continuous_exp.comp hg.neg
  have hmono : boxProbExpect D lo hi W (fun x ↦ Real.exp (-g x)) ≤
      boxProbExpect D lo hi W (fun x ↦ (1 + δ ^ 2 * Real.exp δ) + (-1) * g x) :=
    boxProbExpect_mono hlt hW hexp (continuous_const.add (continuous_const.mul hg))
    (fun x hx ↦ by
      have hb := abs_le.mp (hδ x hx)
      have h1 := exp_le_one_add_add_sq_mul_exp_abs (-g x)
      have h2 : (-g x) ^ 2 ≤ δ ^ 2 := by
        rw [neg_sq]
        exact sq_le_sq' hb.1 hb.2
      have h3 : Real.exp |-g x| ≤ Real.exp δ := by
        rw [abs_neg]
        exact Real.exp_le_exp.mpr (hδ x hx)
      have h4 : (-g x) ^ 2 * Real.exp |-g x| ≤ δ ^ 2 * Real.exp δ :=
        mul_le_mul h2 h3 (Real.exp_pos _).le (sq_nonneg δ)
      have h5 : Real.exp (-g x) ≤ (1 + δ ^ 2 * Real.exp δ) + (-1) * g x := by
        linarith only [h1, h4]
      exact h5)
  rw [boxProbExpect_add (φ := fun _ ↦ 1 + δ ^ 2 * Real.exp δ) (ψ := fun x ↦ (-1) * g x) hW
      continuous_const (continuous_const.mul hg),
    boxProbExpect_const hlt hW, boxProbExpect_const_mul (φ := g) hW hg (-1)] at hmono
  have hY := lt_of_lt_of_le hpos hmono
  have hlog := (Real.log_le_log hpos hmono).trans (Real.log_le_sub_one_of_pos hY)
  have hjl := (Real.le_log_iff_exp_le hpos).mpr hjen
  constructor
  · linarith only [hlog]
  · linarith only [hjl]

/-- **THE SECOND DIFFERENCE OF THE FREE ENERGIES OF THREE POTENTIALS ON ONE BOX.** For three
    continuous potentials `W₀`, `Wp`, `Wm` on a box and numbers `cp`, `cm`: if on the box
    `Wp - W₀` is within `δ` of `cp`, `Wm - W₀` is within `δ` of `cm`, and the sum of the two
    remainders is at most `m₂` in absolute value, then the second difference of the three free
    energies is within `m₂ + 2 δ ^ 2 exp δ` of `cp + cm`. No smallness of `δ` is asked. -/
theorem abs_boxFreeEnergy_secondDiff_sub_le (hlt : lo < hi) {W₀ Wp Wm : (Fin D → ℝ) → ℝ}
    (hW₀ : Continuous W₀) (hWp : Continuous Wp) (hWm : Continuous Wm) {cp cm δ m₂ : ℝ}
    (hp : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc lo hi) → |Wp x - W₀ x - cp| ≤ δ)
    (hm : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc lo hi) → |Wm x - W₀ x - cm| ≤ δ)
    (h2 : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc lo hi) →
      |(Wp x - W₀ x - cp) + (Wm x - W₀ x - cm)| ≤ m₂) :
    |boxFreeEnergy D lo hi Wp + boxFreeEnergy D lo hi Wm - 2 * boxFreeEnergy D lo hi W₀ -
        (cp + cm)| ≤ m₂ + 2 * (δ ^ 2 * Real.exp δ) := by
  have hgp : Continuous fun x : Fin D → ℝ ↦ Wp x - W₀ x - cp :=
    (hWp.sub hW₀).sub continuous_const
  have hgm : Continuous fun x : Fin D → ℝ ↦ Wm x - W₀ x - cm :=
    (hWm.sub hW₀).sub continuous_const
  have ep := boxFreeEnergy_sub_sub_eq_neg_log hlt hW₀ hWp cp
  have em := boxFreeEnergy_sub_sub_eq_neg_log hlt hW₀ hWm cm
  obtain ⟨hpl, hpu⟩ := neg_log_boxProbExpect_exp_neg_bounds hlt hW₀ hgp hp
  obtain ⟨hml, hmu⟩ := neg_log_boxProbExpect_exp_neg_bounds hlt hW₀ hgm hm
  have hsum : boxProbExpect D lo hi W₀
        (fun x ↦ (Wp x - W₀ x - cp) + (Wm x - W₀ x - cm)) =
      boxProbExpect D lo hi W₀ (fun x ↦ Wp x - W₀ x - cp) +
        boxProbExpect D lo hi W₀ (fun x ↦ Wm x - W₀ x - cm) :=
    boxProbExpect_add (φ := fun x ↦ Wp x - W₀ x - cp) (ψ := fun x ↦ Wm x - W₀ x - cm) hW₀
      hgp hgm
  have hmean : |boxProbExpect D lo hi W₀
      (fun x ↦ (Wp x - W₀ x - cp) + (Wm x - W₀ x - cm))| ≤ m₂ :=
    abs_boxProbExpect_le_of_abs_le hlt hW₀ (hgp.add hgm)
      (fun x hx ↦ h2 x (Set.mem_univ_pi.mp hx))
  have hme := abs_le.mp hmean
  have hE0 : 0 ≤ δ ^ 2 * Real.exp δ := mul_nonneg (sq_nonneg δ) (Real.exp_pos δ).le
  rw [abs_le]
  constructor
  · linarith only [ep, em, hpl, hml, hsum, hme.1, hE0]
  · linarith only [ep, em, hpu, hmu, hsum, hme.2, hE0]

/-- **THE SECOND DIFFERENCE OF THE FREE ENERGIES OF THREE POTENTIALS THAT ARE SUMS OF TERMS.**
    Three continuous potentials on the box of the radius `r` are minus sums of terms over one
    index set, plus constants, plus one common function. If the changes of the terms between
    the first potential and each of the two others are Lipschitz on the box with
    `τ (Lu ϑ ^ d q)`, their second differences with `τ ^ 2 (Lu₂ ϑ ^ d q)`, and the indices of the
    shell `k` are at most `N' (k + 1) ^ P'`, then the second difference of the three free
    energies, less the second difference of the three values at the centre, is at most
    `τ ^ 2 ℓ₂ + 2 (τ ℓ₁) ^ 2 exp (τ ℓ₁)` in absolute value, with
    `ℓ₁ = Lu (sqrt D r) (N' shellConst P' ϑ)` and `ℓ₂` the same with `Lu₂`. -/
theorem abs_boxFreeEnergy_secondDiff_sub_le_of_terms {ι : Type*} (S : Finset ι) (d : ι → ℕ)
    {r τ Lu Lu₂ ϑ N' : ℝ} {P' : ℕ} (hr : 0 < r) (hτ : 0 ≤ τ) (hLu : 0 ≤ Lu) (hLu₂ : 0 ≤ Lu₂)
    (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hN' : 0 ≤ N')
    {T₀ Tp Tm : ι → (Fin D → ℝ) → ℝ} {J W₀ Wp Wm : (Fin D → ℝ) → ℝ} {K₀ Kp Km : ℝ}
    (hW₀ : Continuous W₀) (hWp : Continuous Wp) (hWm : Continuous Wm)
    (h₀ : ∀ x, W₀ x = -(∑ q ∈ S, T₀ q x) + K₀ + J x)
    (hp : ∀ x, Wp x = -(∑ q ∈ S, Tp q x) + Kp + J x)
    (hm : ∀ x, Wm x = -(∑ q ∈ S, Tm q x) + Km + J x)
    (hL : ∀ q ∈ S, LipOnBox D r (fun x ↦ Tp q x - T₀ q x) (τ * (Lu * ϑ ^ d q)) ∧
      LipOnBox D r (fun x ↦ Tm q x - T₀ q x) (τ * (Lu * ϑ ^ d q)) ∧
      LipOnBox D r (fun x ↦ Tp q x + Tm q x - 2 * T₀ q x) (τ ^ 2 * (Lu₂ * ϑ ^ d q)))
    (hcard : ∀ k : ℕ, ((S.filter fun q ↦ d q = k).card : ℝ) ≤ N' * ((k : ℝ) + 1) ^ P') :
    |boxFreeEnergy D (-r) r Wp + boxFreeEnergy D (-r) r Wm - 2 * boxFreeEnergy D (-r) r W₀ -
        (Wp 0 + Wm 0 - 2 * W₀ 0)| ≤
      τ ^ 2 * (Lu₂ * (Real.sqrt (D : ℝ) * r) * (N' * shellConst P' ϑ)) +
        2 * ((τ * (Lu * (Real.sqrt (D : ℝ) * r) * (N' * shellConst P' ϑ))) ^ 2 *
          Real.exp (τ * (Lu * (Real.sqrt (D : ℝ) * r) * (N' * shellConst P' ϑ)))) := by
  have hlt : -r < r := by linarith only [hr]
  have hsum : ∑ q ∈ S, ϑ ^ d q ≤ 1 * N' * shellConst P' ϑ :=
    sum_shell_weights_le S d (fun q ↦ ϑ ^ d q) zero_le_one hN' hϑ0 hϑ1
      (fun q _ ↦ le_of_eq (one_mul _).symm) hcard
  rw [one_mul] at hsum
  have hDr : 0 ≤ Real.sqrt (D : ℝ) * r := mul_nonneg (Real.sqrt_nonneg _) hr.le
  -- a sum of terms, each Lipschitz on the box, against its value at the centre
  have key : ∀ (f : ι → (Fin D → ℝ) → ℝ) (c : ℝ), 0 ≤ c →
      (∀ q ∈ S, LipOnBox D r (f q) (c * ϑ ^ d q)) →
      ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
        |∑ q ∈ S, (f q x - f q 0)| ≤
          c * (Real.sqrt (D : ℝ) * r) * (N' * shellConst P' ϑ) := by
    intro f c hc hf x hx
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ q ∈ S, |f q x - f q 0| ≤ c * (Real.sqrt (D : ℝ) * r) * ϑ ^ d q := by
      intro q hq
      have h := LipOnBox.abs_sub_zero_le (hf q hq) hr.le (mul_nonneg hc (pow_nonneg hϑ0 _)) x
        hx
      have e : c * ϑ ^ d q * (Real.sqrt (D : ℝ) * r) =
          c * (Real.sqrt (D : ℝ) * r) * ϑ ^ d q := by ring
      rw [e] at h
      exact h
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hc hDr)
  have hp1 := key (fun q x ↦ Tp q x - T₀ q x) (τ * Lu) (mul_nonneg hτ hLu)
    (fun q hq ↦ LipOnBox.mono (hL q hq).1 (le_of_eq (by ring)))
  have hm1 := key (fun q x ↦ Tm q x - T₀ q x) (τ * Lu) (mul_nonneg hτ hLu)
    (fun q hq ↦ LipOnBox.mono (hL q hq).2.1 (le_of_eq (by ring)))
  have h21 := key (fun q x ↦ Tp q x + Tm q x - 2 * T₀ q x) (τ ^ 2 * Lu₂)
    (mul_nonneg (sq_nonneg τ) hLu₂)
    (fun q hq ↦ LipOnBox.mono (hL q hq).2.2 (le_of_eq (by ring)))
  -- the three potentials against their values at the centre
  have e1 : ∀ x : Fin D → ℝ, Wp x - W₀ x - (Wp 0 - W₀ 0) =
      -(∑ q ∈ S, ((Tp q x - T₀ q x) - (Tp q 0 - T₀ q 0))) := by
    intro x
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp x, h₀ x,
      hp 0, h₀ 0]
    ring
  have e1m : ∀ x : Fin D → ℝ, Wm x - W₀ x - (Wm 0 - W₀ 0) =
      -(∑ q ∈ S, ((Tm q x - T₀ q x) - (Tm q 0 - T₀ q 0))) := by
    intro x
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hm x, h₀ x,
      hm 0, h₀ 0]
    ring
  have e2 : ∀ x : Fin D → ℝ,
      ∑ q ∈ S, ((Tp q x + Tm q x - 2 * T₀ q x) - (Tp q 0 + Tm q 0 - 2 * T₀ q 0)) =
        ∑ q ∈ S, ((Tp q x - T₀ q x) - (Tp q 0 - T₀ q 0)) +
          ∑ q ∈ S, ((Tm q x - T₀ q x) - (Tm q 0 - T₀ q 0)) := by
    intro x
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hpb : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |Wp x - W₀ x - (Wp 0 - W₀ 0)| ≤
        τ * (Lu * (Real.sqrt (D : ℝ) * r) * (N' * shellConst P' ϑ)) := by
    intro x hx
    rw [e1 x, abs_neg]
    refine (hp1 x hx).trans (le_of_eq ?_)
    ring
  have hmb : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |Wm x - W₀ x - (Wm 0 - W₀ 0)| ≤
        τ * (Lu * (Real.sqrt (D : ℝ) * r) * (N' * shellConst P' ϑ)) := by
    intro x hx
    rw [e1m x, abs_neg]
    refine (hm1 x hx).trans (le_of_eq ?_)
    ring
  have h2b : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |(Wp x - W₀ x - (Wp 0 - W₀ 0)) + (Wm x - W₀ x - (Wm 0 - W₀ 0))| ≤
        τ ^ 2 * (Lu₂ * (Real.sqrt (D : ℝ) * r) * (N' * shellConst P' ϑ)) := by
    intro x hx
    have e : (Wp x - W₀ x - (Wp 0 - W₀ 0)) + (Wm x - W₀ x - (Wm 0 - W₀ 0)) =
        -(∑ q ∈ S, ((Tp q x + Tm q x - 2 * T₀ q x) - (Tp q 0 + Tm q 0 - 2 * T₀ q 0))) := by
      rw [e2 x, e1 x, e1m x]
      ring
    rw [e, abs_neg]
    refine (h21 x hx).trans (le_of_eq ?_)
    ring
  have hA := abs_boxFreeEnergy_secondDiff_sub_le hlt hW₀ hWp hWm hpb hmb h2b
  have e : boxFreeEnergy D (-r) r Wp + boxFreeEnergy D (-r) r Wm -
        2 * boxFreeEnergy D (-r) r W₀ - (Wp 0 + Wm 0 - 2 * W₀ 0) =
      boxFreeEnergy D (-r) r Wp + boxFreeEnergy D (-r) r Wm -
        2 * boxFreeEnergy D (-r) r W₀ - ((Wp 0 - W₀ 0) + (Wm 0 - W₀ 0)) := by ring
  rw [e]
  exact hA

end Box

/-! ## Section 2. SU(2): the remainder of the stiffness along a curve of exact frames -/

section SU2

local notation "su2L" => su2IsCompactConnectedSimpleLieGroup
local notation "su2d" => su2IsCompactConnectedSimpleLieGroup.repDim

/-- The bound, over the step `t`, of the change of the centred chart potential between two
    frames of a curve of exact frames of SU(2), on the box of the radius `R / sqrt κ` of a
    chart of the dimension `D`: the constant `su2RayDialU` of the dial one times `sqrt D R`
    times the count of the terms over the shells. It holds no dial. -/
def su2FrameChange (a_ker c R ϑ bP bL e₁ : ℝ) (r_in D : ℕ) : ℝ :=
  su2RayDialU a_ker c R bP bL e₁ * (Real.sqrt (D : ℝ) * R) *
    (100 * (2 * (r_in : ℝ) + 3) ^ 4 * shellConst 4 ϑ)

/-- The bound, over the square of the step `t`, of the second difference of the centred chart
    potentials of three frames of a curve of exact frames of SU(2) on that box. It holds no
    dial. -/
def su2FrameChange2 (a_ker c R ϑ bP bL b₂P b₂L e₁ e₂ : ℝ) (r_in D : ℕ) : ℝ :=
  su2RayDialU2 a_ker c R bP bL b₂P b₂L e₁ e₂ * (Real.sqrt (D : ℝ) * R) *
    (100 * (2 * (r_in : ℝ) + 3) ^ 4 * shellConst 4 ϑ)

/-- **The remainder of the stiffness along a curve of exact frames of SU(2)**:
    `t ^ 2 su2FrameChange2 + 2 (t su2FrameChange) ^ 2 exp (t su2FrameChange)`. It holds the
    sharpness `a_ker`, the ray parameter `c`, the box `R`, the half length `t`, the gauges of
    the moves, the inner radius and the dimension of the chart; it holds no dial. -/
def su2FrameRemainder (a_ker c R t ϑ bP bL e₁ b₂P b₂L e₂ : ℝ) (r_in D : ℕ) : ℝ :=
  t ^ 2 * su2FrameChange2 a_ker c R ϑ bP bL b₂P b₂L e₁ e₂ r_in D +
    2 * ((t * su2FrameChange a_ker c R ϑ bP bL e₁ r_in D) ^ 2 *
      Real.exp (t * su2FrameChange a_ker c R ϑ bP bL e₁ r_in D))

/-- The remainder is not negative. -/
theorem su2FrameRemainder_nonneg {a_ker c R t ϑ bP bL e₁ b₂P b₂L e₂ : ℝ} (r_in D : ℕ)
    (ha0 : 0 < a_ker) (hc : 0 < c) (hR : 0 < R) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hbP : 0 ≤ bP)
    (hbL : 0 ≤ bL) (hb₂P : 0 ≤ b₂P) (hb₂L : 0 ≤ b₂L) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) :
    0 ≤ su2FrameRemainder a_ker c R t ϑ bP bL e₁ b₂P b₂L e₂ r_in D := by
  obtain ⟨-, -, hU₂, -, -, -⟩ :=
    su2RayDial_signs r_in ha0 hc hR hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂
  have hS : 0 ≤ shellConst 4 ϑ := zero_le_one.trans (one_le_shellConst 4 hϑ0 hϑ1)
  have h2 : 0 ≤ su2FrameChange2 a_ker c R ϑ bP bL b₂P b₂L e₁ e₂ r_in D := by
    unfold su2FrameChange2
    exact mul_nonneg (mul_nonneg hU₂.le (mul_nonneg (Real.sqrt_nonneg _) hR.le))
      (mul_nonneg (by positivity) hS)
  unfold su2FrameRemainder
  exact add_nonneg (mul_nonneg (sq_nonneg t) h2)
    (mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))

/-- At the half length zero the remainder is zero. -/
theorem su2FrameRemainder_zero (a_ker c R ϑ bP bL e₁ b₂P b₂L e₂ : ℝ) (r_in D : ℕ) :
    su2FrameRemainder a_ker c R 0 ϑ bP bL e₁ b₂P b₂L e₂ r_in D = 0 := by
  unfold su2FrameRemainder
  ring

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

set_option maxHeartbeats 800000 in
-- The potential side of a step of root 2214 is unified with the three frames of the curve
-- and with the statement on sums of terms; the elaboration exceeds the default limit.
/-- **THE SECOND DIFFERENCE IN THE DIAL OF THE CENTRED FREE ENERGIES OF THREE EXACT FRAMES OF
    SU(2) IS AT MOST A NUMBER THAT HOLDS NO DIAL.** For a curve of exact frames with moves of
    the first order, `0 < a_ker ≤ 1`, `a_ker κ₀ ≥ 4`, the gauges of the moves over the half
    length `t > 0` small, a ray parameter `c > 0` with `8 ≤ c sqrt κ₀` and
    `c sqrt m R ≤ 1 / 161280`: at every dial `κ ≥ κ₀` the second difference
    `natFreeSecondDiffFam` of the three regional potential families at `-t`, `0`, `t`, on
    the boxes of the radius `R / sqrt κ`, is at most `su2FrameRemainder` in absolute value. -/
theorem su2_abs_natFreeSecondDiffFam_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    {a_ker κ₀ c R t rp ra ϑ bP bL e₁ b₂P b₂L e₂ κ : ℝ}
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (Vc : ℝ → Link4D Nc → SU2Group)
    (hF : FrameCurve su2L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂)
    (ha0 : 0 < a_ker) (ha1 : a_ker ≤ 1) (h4 : 4 ≤ a_ker * κ₀) (hR : 0 < R) (ht : 0 < t)
    (hra : 0 ≤ ra) (hra4 : ra ≤ 1 / 4) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hbP : 0 < bP) (hbL : 0 < bL) (hb₂P : 0 < b₂P) (hb₂L : 0 < b₂L) (he₁ : 0 ≤ e₁)
    (he₂ : 0 ≤ e₂)
    (hsm1 : 16 * (t * bP) ≤ 1) (hsm2 : 8 * (t ^ 2 * b₂P) ≤ 1)
    (hsm3 : 8 * (t * bL) ≤ radBallDbl su2d) (hsm4 : 4 * (t ^ 2 * b₂L) ≤ radBallDbl su2d)
    (hc : 0 < c) (hc8 : 8 ≤ c * Real.sqrt κ₀)
    (hcR : c * (Real.sqrt (blockFibreLieDim su2L : ℝ) * R) ≤ 1 / 161280)
    (hκ : κ₀ ≤ κ) :
    |natFreeSecondDiffFam (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) R
        (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg (-t)) W_out
          (Vc (-t)))
        (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg 0) W_out (Vc 0))
        (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg t) W_out (Vc t))
        κ| ≤
      su2FrameRemainder a_ker c R t ϑ bP bL e₁ b₂P b₂L e₂ r_in
        (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) := by
  -- the dial
  have hκ₀0 : 0 < κ₀ := by
    by_contra hneg
    have h1 : a_ker * κ₀ ≤ a_ker * 0 := mul_le_mul_of_nonneg_left (not_lt.mp hneg) ha0.le
    rw [mul_zero] at h1
    linarith only [h1, h4]
  have hκ₀4 : 4 ≤ κ₀ := by
    have h1 : a_ker * κ₀ ≤ 1 * κ₀ := mul_le_mul_of_nonneg_right ha1 hκ₀0.le
    linarith only [h1, h4]
  have hκ0 : 0 < κ := lt_of_lt_of_le hκ₀0 hκ
  have hσ2 : κ = Real.sqrt κ ^ 2 := (Real.sq_sqrt hκ0.le).symm
  have hσ1 : 1 ≤ Real.sqrt κ := by
    rw [Real.one_le_sqrt]
    linarith only [hκ₀4, hκ]
  have hσ0 : 0 < Real.sqrt κ := lt_of_lt_of_le one_pos hσ1
  have hσ2σ : Real.sqrt κ ≤ 2 * Real.sqrt κ := by linarith only [hσ0]
  have hr : 0 < R / Real.sqrt κ := div_pos hR hσ0
  have hRr2 : 2 ≤ c * Real.sqrt κ := by
    have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hκ) hc.le
    linarith only [h, hc8]
  have hboxR : c * Real.sqrt κ *
      (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ))) ≤
        radBallDbl su2d / 2 := by
    have e : c * Real.sqrt κ *
        (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * (R / Real.sqrt κ))) =
          20 * (c * (Real.sqrt (blockFibreLieDim su2L : ℝ) * R)) := by
      field_simp
    rw [e, radBallDbl_su2]
    linarith only [hcR]
  have haκ : 1 ≤ a_ker * κ := by
    have h := mul_le_mul_of_nonneg_left hκ ha0.le
    linarith only [h, h4]
  -- the constants of the group
  have hT : 0 ≤ traceNorm su2d * (2 ^ 4 * ‖(1 : Matrix (Fin su2d) (Fin su2d) ℂ)‖) :=
    mul_nonneg (traceNorm_nonneg _) (by positivity)
  have hPd := plaqDblBound_nonneg su2L
  have hM := radDblBound_nonneg su2d
  have hMl := logRadDblBound_nonneg su2d
  have hr₀ : 0 < radBallDbl su2d := by
    rw [radBallDbl_su2]
    norm_num
  have hLb := linkActBound_nonneg su2L a_ker
  have hpd := pathDblBound_nonneg su2L
  have hJ : 0 ≤ jacFormConst (carrierRange su2L) (isClosed_carrierRange su2L) :=
    jacFormConst_nonneg _ _
  have hm : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) := Real.sqrt_nonneg _
  have hnP : (0 : ℝ) ≤ 96 * (2 * (r_in : ℝ) + 3) ^ 4 := by positivity
  have hnL : (0 : ℝ) ≤ 4 * (2 * (r_in : ℝ) + 3) ^ 4 := by positivity
  have hS : 0 ≤ shellConst 4 ϑ := zero_le_one.trans (one_le_shellConst 4 hϑ0.le hϑ1)
  -- the bounds of the potential side of a step, at the dial itself
  obtain ⟨-, -, -, u1, u2, b1, b2, v1, v2, -, -⟩ :=
    step_constants_in_the_dial (μ := 1) hσ2 hσ2 hT hPd hM hMl hr₀ hLb (abs_nonneg a_ker) hpd
      hJ hm ha0 (le_refl (1 : ℝ)) (show (1 : ℝ) ≤ 2 by norm_num) hc hR hσ1 (le_refl _) hσ2σ
      hbP.le hbL.le hb₂P.le hb₂L.le he₁ he₂ hnP hnL hS
  obtain ⟨-, hU, hU₂, -, -, -⟩ :=
    su2RayDial_signs r_in ha0 hc hR hϑ0.le hϑ1 hbP.le hbL.le hb₂P.le hb₂L.le he₁ he₂
  -- the potential side of the step from the frame at zero to the frames at `t` and `-t`
  have hsτ : |(0 : ℝ)| + t ≤ t := le_of_eq (by rw [abs_zero, zero_add])
  obtain ⟨hQ0, hQp, hQm, -, hTL⟩ := su2_potential_step_of_frameCurve hNf z₀ r_in M H
    (s := 0) (τ := t) (Lu := Real.sqrt κ * su2RayDialU a_ker c R bP bL e₁)
    (Lu₂ := Real.sqrt κ * su2RayDialU2 a_ker c R bP bL b₂P b₂L e₁ e₂)
    (bu := su2RayDialB a_ker c bP bL e₁) Bg W_out Vc hF hκ0 haκ hr hRr2 hboxR hra hra4 hϑ0
    hϑ1.le hbP hbL hb₂P hb₂L he₁ hsm1 hsm2 hsm3 hsm4 ht hsτ u1 u2 b1 b2 v1 v2
  rw [zero_add] at hQp hTL
  rw [zero_sub] at hQm hTL
  -- the three potentials as sums of terms on one box
  have hA := abs_boxFreeEnergy_secondDiff_sub_le_of_terms (potIndex hNf z₀ r_in M H)
    (potShell hNf z₀ r_in) (N' := 100 * (2 * (r_in : ℝ) + 3) ^ 4) (P' := 4) hr ht.le
    (mul_nonneg hσ0.le hU.le) (mul_nonneg hσ0.le hU₂.le) hϑ0.le hϑ1 (by positivity)
    (continuous_regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg 0) W_out
      (Vc 0) κ)
    (continuous_regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg t) W_out
      (Vc t) κ)
    (continuous_regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg (-t))
      W_out (Vc (-t)) κ)
    hQ0 hQp hQm (fun q hq ↦ ⟨(hTL q hq).1, (hTL q hq).2.1, (hTL q hq).2.2.1⟩)
    (card_potIndex_shell_le hNf z₀ r_in M H)
  have es : ∀ y w : ℝ, Real.sqrt κ * y * (w * (R / Real.sqrt κ)) = y * (w * R) := by
    intro y w
    field_simp
  rw [es, es] at hA
  unfold natFreeSecondDiffFam freeSecondDiffFam su2FrameRemainder su2FrameChange
    su2FrameChange2
  exact hA

set_option maxHeartbeats 800000 in
-- The identity of the values at the centres of root 2226 is unified with the three frames;
-- the elaboration exceeds the default limit.
/-- **THE STIFFNESS OF THE CHART BOXES OF SU(2) IS THE DIAL TIMES THE CLASSICAL STIFFNESS, LESS
    THE SECOND DIFFERENCE OF THE PEAKS, UP TO A NUMBER THAT HOLDS NO DIAL.** Under the
    hypotheses of `su2_abs_natFreeSecondDiffFam_le`, for coarse fields that agree on the
    coarse links that are not active: at every dial `κ ≥ κ₀` the second difference
    `su2BoxStiffness` of the free energies of the three chart boxes of the radius
    `R / sqrt κ` is within `su2FrameRemainder` of
    `κ su2ClassicalStiffness - su2PeakSecondDiff κ`. -/
theorem su2_abs_boxStiffness_sub_le (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    {a_ker κ₀ c R t rp ra ϑ bP bL e₁ b₂P b₂L e₂ κ : ℝ}
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (Vc : ℝ → Link4D Nc → SU2Group)
    (hF : FrameCurve su2L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂)
    (ha0 : 0 < a_ker) (ha1 : a_ker ≤ 1) (h4 : 4 ≤ a_ker * κ₀) (hR : 0 < R) (ht : 0 < t)
    (hra : 0 ≤ ra) (hra4 : ra ≤ 1 / 4) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hbP : 0 < bP) (hbL : 0 < bL) (hb₂P : 0 < b₂P) (hb₂L : 0 < b₂L) (he₁ : 0 ≤ e₁)
    (he₂ : 0 ≤ e₂)
    (hsm1 : 16 * (t * bP) ≤ 1) (hsm2 : 8 * (t ^ 2 * b₂P) ≤ 1)
    (hsm3 : 8 * (t * bL) ≤ radBallDbl su2d) (hsm4 : 4 * (t ^ 2 * b₂L) ≤ radBallDbl su2d)
    (hc : 0 < c) (hc8 : 8 ≤ c * Real.sqrt κ₀)
    (hcR : c * (Real.sqrt (blockFibreLieDim su2L : ℝ) * R) ≤ 1 / 161280)
    (hoff : ∀ s : ℝ, ∀ ℓ ∈ (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H))ᶜ,
      Vc s ℓ = Vc 0 ℓ)
    (hκ : κ₀ ≤ κ) :
    |su2BoxStiffness hNf z₀ r_in M H a_ker R t Bg W_out Vc κ -
        (κ * su2ClassicalStiffness hNf (puncturedAnnulus4D z₀ r_in M H) a_ker Bg W_out Vc t -
          su2PeakSecondDiff hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ Bg W_out t)| ≤
      su2FrameRemainder a_ker c R t ϑ bP bL e₁ b₂P b₂L e₂ r_in
        (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) := by
  have habs3 : ∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t → |s| ≤ t := by
    intro s hs
    rcases hs with rfl | rfl | rfl
    · rw [abs_neg, abs_of_nonneg ht.le]
    · rw [abs_zero]
      exact ht.le
    · rw [abs_of_nonneg ht.le]
  have hfree : su2BoxStiffness hNf z₀ r_in M H a_ker R t Bg W_out Vc κ =
      natFreeSecondDiffFam (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) R
          (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg (-t)) W_out
            (Vc (-t)))
          (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg 0) W_out (Vc 0))
          (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg t) W_out (Vc t))
          κ +
        (κ * su2ClassicalStiffness hNf (puncturedAnnulus4D z₀ r_in M H) a_ker Bg W_out Vc t -
          su2PeakSecondDiff hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ Bg W_out t) := by
    unfold su2BoxStiffness
    rw [freeSecondDiffFam_eq_nat_add, su2_centre_secondDiff hNf
      (puncturedAnnulus4D z₀ r_in M H) a_ker κ t Bg W_out Vc
      (fun s hs ↦ frameCurve_pairMean su2L hNf z₀ r_in M H Bg W_out Vc hF hra hra4
        (habs3 s hs)) hoff]
  have e : ∀ n X : ℝ, n + X - X = n := fun n X ↦ by ring
  rw [hfree, e]
  exact su2_abs_natFreeSecondDiffFam_le hNf z₀ r_in M H Bg W_out Vc hF ha0 ha1 h4 hR ht hra
    hra4 hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3 hsm4 hc hc8 hcR hκ

set_option maxHeartbeats 800000 in
-- The statement of root 2240 at one dial and the statement above are unified with the
-- hypotheses of this statement; the elaboration exceeds the default limit.
/-- **THE STIFFNESS OF THE FIBRE INTEGRAL OF THE STAPLED STEP OF SU(2) AT ONE DIAL IS THE DIAL
    TIMES THE CLASSICAL STIFFNESS, LESS THE SECOND DIFFERENCE OF THE PEAKS, UP TO NUMBERS THAT
    HOLD NO DIAL.** There is `r_0 > 0`, at most `1 / 4032`, such that for every punctured ring
    group of `n + 2` shells and every curve of exact frames with moves of the first order,
    with the clean exterior on the chart box of a radius `rb ≥ R / sqrt κ₀`,
    `2 ^ D exp (su2FrameEta - su2ModulusRate R ^ 2 / 4) ≤ δ < 1`, coarse fields that agree on
    the coarse links that are not active, and the weight of the complement of the chart event
    at the three frames at most `ε < 1` AT THE ONE DIAL `κ ≥ κ₀`: `su2FibreStiffness κ` is
    within `su2FrameRemainder + 2 (-log (1 - δ)) + 2 (-log (1 - ε))` of
    `κ su2ClassicalStiffness - su2PeakSecondDiff κ`. No hypothesis is asked at another
    dial, and the statement holds no number that is given only as a limit. -/
theorem su2_abs_fibreStiffness_sub_le :
    ∃ r_0 : ℝ, 0 < r_0 ∧ r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker κ₀ c R rb δ ε t rp ra ϑ bP bL e₁ b₂P b₂L e₂ κ : ℝ}
        (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → SU2Group)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → SU2Group)
        (Vc : ℝ → Link4D Nc → SU2Group),
        FrameCurve su2L hNf z₀ r_in (n + 1) H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L
          e₂ →
        0 < a_ker → a_ker ≤ 1 → 4 ≤ a_ker * κ₀ → 0 < R → 0 < t → 0 ≤ rp → 0 ≤ ra →
        0 < ϑ → ϑ < 1 → 0 < bP → 0 < bL → 0 < b₂P → 0 < b₂L → 0 ≤ e₁ → 0 ≤ e₂ →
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
        δ < 1 → ε < 1 →
        (∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t →
          regOffChartRatio su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) (a_ker * κ) κ (Bg s)
            rb (Vc s) W_out ≤ ε) →
        (∀ s : ℝ, ∀ ℓ ∈ (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H))ᶜ,
          Vc s ℓ = Vc 0 ℓ) →
        κ₀ ≤ κ →
        |su2FibreStiffness hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker κ t Vc W_out -
            (κ * su2ClassicalStiffness hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker Bg
                W_out Vc t -
              su2PeakSecondDiff hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker κ Bg W_out
                t)| ≤
          su2FrameRemainder a_ker c R t ϑ bP bL e₁ b₂P b₂L e₂ r_in
              (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)) +
            2 * (-Real.log (1 - δ)) + 2 * (-Real.log (1 - ε)) := by
  obtain ⟨r2, hr2, hr2le, hmain⟩ := su2_abs_fibreStiffness_sub_boxStiffness_le
  refine ⟨r2, hr2, hr2le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker κ₀ c R rb δ ε t rp ra ϑ bP bL e₁ b₂P b₂L e₂ κ Bg
    W_out Vc hF ha0 ha1 h4 hR ht hrp hra hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3
    hsm4 hc hc8 hcR hRrb hc1 hlt hc2 hc3 hδ hδ1 hε1 hεs hoff hκ
  have hκ₀0 : 0 < κ₀ := by
    by_contra hneg
    have h1 : a_ker * κ₀ ≤ a_ker * 0 := mul_le_mul_of_nonneg_left (not_lt.mp hneg) ha0.le
    rw [mul_zero] at h1
    linarith only [h1, h4]
  have hs₀ : 0 < Real.sqrt κ₀ := Real.sqrt_pos.mpr hκ₀0
  have hrb : 0 < rb := lt_of_lt_of_le (div_pos hR hs₀) hRrb
  have hra4 : ra ≤ 1 / 4 := by
    have h18 : a_ker / 10 ^ 18 ≤ 1 / 4 :=
      (div_le_div_of_nonneg_right ha1 (by positivity)).trans (by norm_num)
    have hm0 : 0 ≤ 2 * Real.sqrt (blockFibreLieDim su2L : ℝ) * rb := by positivity
    linarith only [h18, hm0, hc2, hrp]
  have h1 := hmain hNf z₀ r_in n H Bg W_out Vc hF ha0 ha1 h4 hR ht.le hrp hra hRrb hc1 hlt
    hc2 hc3 hδ hδ1 hε1 hεs hκ
  have h2 := su2_abs_boxStiffness_sub_le hNf z₀ r_in (n + 1) H Bg W_out Vc hF ha0 ha1 h4 hR
    ht hra hra4 hϑ0 hϑ1 hbP hbL hb₂P hb₂L he₁ he₂ hsm1 hsm2 hsm3 hsm4 hc hc8 hcR hoff hκ
  have h3 := abs_sub_le
    (su2FibreStiffness hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker κ t Vc W_out)
    (su2BoxStiffness hNf z₀ r_in (n + 1) H a_ker R t Bg W_out Vc κ)
    (κ * su2ClassicalStiffness hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker Bg W_out Vc t -
      su2PeakSecondDiff hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker κ Bg W_out t)
  linarith only [h1, h2, h3]

end SU2

end

end Aperanton.StiffnessOfTheChartBoxesAndTheFibreIntegralOfSU2WithARemainderThatHoldsNoDial4D
