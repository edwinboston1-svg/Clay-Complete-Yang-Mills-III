/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MovesBetweenTheFramesOfThreeCoarseFieldsThatDifferOnEveryShell4D
import Aperanton.FramesAndMovesOfACurveOfCoarseFieldsAtOneInnermostLink4D
/-!
# The frames and the moves of a curve of coarse fields that moves every link of a ring group

Namespace `Aperanton.FramesAndMovesOfACurveOfCoarseFieldsThatMovesEveryLinkOfARingGroup4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`frame_moves_of_three_coarse_fields_shells`, `exists_frame_points_of_family_shells`,
`shellSource_mono` (root 2251); `shellCrossConst`, `shellCrossConst_le_sum` (root 2249);
`shellForce`, `shellSource`, `linkForceConst`, `LinkEndAt` (root 2247);
`frobNorm_oneParam_curve_sub_le`, `frobNorm_oneParam_curve_second_diff_le` (root 2190);
`oneParam`, `rangeTangent` (root 2008's module of the Killing basis); `liftFromCarrier`
(root 929); `movedBg`, `movedBg_plaquette_le`, `movedBg_aligned_le` (roots 2118, 2121); the
proof of `frames_of_shellCurve_sharp` (root 2234).

## What it proves

1. `IsRegionCurve L v X Vc`: at every coarse link `ℓ` the member at `s` has the carrier matrix
   `v ℓ exp (s X ℓ)`; `exists_isRegionCurve`. `regionSpeed L z₀ r_in n H X r`: the sum over the
   shells `j` of `r ^ j` times the sum of the norms of the vectors of the active coarse links
   with an end at the shell distance `r_in + j`; `regionSpeed_nonneg`.
2. `shellCrossConst_regionCurve_le` (at most `2 linkForceConst regionSpeed |s' - s|`),
   `regionCurve_aligned_le`, `link_source_arith`, `sum_shellSource_regionCurve_le` (the
   weighted sources of three members at `s`, `s ± τ` are at most
   `|a_ker| traceNorm d 2 ^ 10 sqrt m (120 (4 E τ ^ 2) + 7200 sqrt m Hs (4 τ)) regionSpeed`).
3. `regionCurveSecondConst`, `frames_of_regionCurve`: THE FRAMES OF A CURVE OF COARSE FIELDS
   THAT MOVES EVERY LINK, AND THE MOVES BETWEEN THEM. At an exact frame of the member at zero,
   with `E` a bound of the speed of every link, `t E ≤ 1 / 4`, and `Ew` a bound of the
   weighted speed: there are points `Xc s` of the chain such that for `|s| ≤ t` the
   classical part at `Vc s` grows from `Xc s`, on the `m`-th shell `Xc s` is at most
   `2 linkForceConst Ew |s| / (κ₂ r ^ m)`, the background moved to `Xc s` has a clean collar
   and is aligned with `Vc s`, and for `τ > 0` with `|s| + τ ≤ t` the frames at `s ± τ` are
   the frame at `s` moved by two points `dp`, `dm` at most
   `2 linkForceConst Ew τ / (κ₂ r ^ m)` on the `m`-th shell, with `dp + dm` at most
   `regionCurveSecondConst L a_ker E Ew κ₂ r τ ^ 2 / (κ₂ r ^ m)` there.

## The field it works towards

The hypothesis `FrameCurve` (root 2205) of the laws in the dial (roots 2223 to 2240): the
points `Xc s` with the backgrounds `Bg s = movedBg W (Xc s)` are a curve of exact frames
whose moves are of the first order in the step and whose sums are of the second order, for a
curve of coarse fields that moves the links of a region of any radius, with `r_in = 0`
allowed (no block is frozen at the centre). Root 2234 holds this for a curve that moves the
links of the innermost shell alone. Part (d1) of the rung asks the stiffness of the
integrated slice in every direction of the coarse chart of a region.

## The constant at the values its hypotheses force

For a curve that moves the links with ends on the shells up to `ρ` at speeds of the sum
`Σ`, `regionSpeed ≤ 2 r ^ ρ Σ` (a link has two ends), so `Ew = 2 r ^ ρ Σ` serves. The moves
are at most `2 linkForceConst Ew τ / κ₂`: at SU(2), `a_ker = 1`,
`κ₂ = 1 / (64 * 10 ^ 8)`: about `1.5 * 10 ^ 16 r ^ ρ Σ τ`. The second constant holds
`Ew ^ 2 / κ₂ ^ 2`: of the order `10 ^ 32 r ^ (2 ρ) Σ ^ 2` times `classicalThirdConst`. No
number of shells, no side of the lattice and no coupling enters; the laws in the dial ask
the step `t` times the first number small, and `t` is free.

## Domain of the theorems

1 and 2: every compact connected simple group, every ring group, every field of tangent
vectors. 3: groups with `SharpChartConvexity` and the law of the radius (SU(2) has both);
punctured ring groups of `n + 2` shells with a clean collar; `0 < a_ker ≤ 1`; `r > 1`.
-/

set_option autoImplicit false

namespace Aperanton.FramesAndMovesOfACurveOfCoarseFieldsThatMovesEveryLinkOfARingGroup4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton.SlicesOfAPointOfTheChainAtTheLinksOfAShellAndTheGaugesOfAMoveOfTheFrame4D
open Aperanton.ClassicalChainOfARingGroupAtCoarseFieldsThatDifferOnEveryShellForcesAndSources4D
open Aperanton.FramesOfTwoCoarseFieldsThatDifferOnEveryShellAsMovesOfOneAnother4D
open Aperanton.MovesBetweenTheFramesOfThreeCoarseFieldsThatDifferOnEveryShell4D

noncomputable section


open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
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
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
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
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D

open Aperanton.SupremumOfTheDilationDefectOfTheRegionalChartPotentialAtAnExactFrameOnABox4D
open Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
open Aperanton.SecondDifferencesOfTheWilsonActionOfTheChartFieldAtOneAndAtTwoBackgrounds4D

open Aperanton.MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D
open Aperanton.MixedSecondAndThirdDifferencesOfATermOnAComplexChartByCauchyEstimates4D
open Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D

open Aperanton.MixedThirdDifferenceOfTheClassicalPartOfTheChartWithAConstantFreeOfTheLattice4D
open Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtSharpnessOne4D
open Aperanton.PointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFieldsAtSharpnessOne4D
open Aperanton.FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFields4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D

open Aperanton.ShellCouplingsOfTheClassicalChainAndItsChangeWithTheInnermostCoarseLinks4D
open Aperanton.SecondDifferenceOfThreePointsOfMinimumOfALayeredEnergyAsASystemOverTheLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D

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
open Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D
open Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D
open Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D

open private puncturedOuterShells4D puncturedOuterShells4D_top puncturedOuterPairToFlatEquiv
  puncturedOuterPairEquiv_reads_flatLayerProj flatLayerProj_succ_pos_pasr
  flatLayerProj_succ_neg_pasr from
  Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D

open Aperanton.DisplacementAndSecondDifferenceOfGrowthPointsOfAChainWithForcesOnEveryLayer4D
open Aperanton.ClassicalChainOfARingGroupAtCoarseFieldsThatDifferOnEveryShellForcesAndSources4D
open Aperanton.FramesOfTwoCoarseFieldsThatDifferOnEveryShellAsMovesOfOneAnother4D
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
open Aperanton.FramesAndMovesOfACurveOfCoarseFieldsAtOneInnermostLink4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. A curve of coarse fields that moves every coarse link -/

/-- **A curve of coarse fields that moves every coarse link along its own one-parameter
    subgroup**: at every link `ℓ` the member at `s` has the carrier matrix
    `v ℓ exp (s X ℓ)`. A link with `X ℓ = 0` is at rest. -/
def IsRegionCurve (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    (v : Link4D Nc → carrierRange L) (X : Link4D Nc → rangeTangent L)
    (Vc : ℝ → Link4D Nc → G) : Prop :=
  ∀ s : ℝ, ∀ ℓ : Link4D Nc, carrierOnto L (Vc s ℓ) = v ℓ * oneParam L (X ℓ) s

/-- Every coarse field is, on its carrier matrices, the member at zero of a curve that moves
    every coarse link along the one-parameter subgroup of any field of tangent vectors. -/
theorem exists_isRegionCurve (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    (V : Link4D Nc → G) (X : Link4D Nc → rangeTangent L) :
    ∃ Vc : ℝ → Link4D Nc → G,
      IsRegionCurve L (fun ℓ ↦ carrierOnto L (V ℓ)) X Vc ∧
      ∀ ℓ : Link4D Nc, carrierOnto L (Vc 0 ℓ) = carrierOnto L (V ℓ) :=
  ⟨fun s ℓ ↦ liftFromCarrier L (carrierOnto L (V ℓ) * oneParam L (X ℓ) s),
    fun s ℓ ↦ (liftFromCarrier_laws L).2 _,
    fun ℓ ↦ ((liftFromCarrier_laws L).2 _).trans (by rw [oneParam_zero, mul_one])⟩

/-- **The weighted speed of a field of tangent vectors on a ring group of `n + 2` shells**:
    the sum over the shells `j` of `r ^ j` times the sum of the Frobenius norms of the vectors
    of the active coarse links with an end at the shell distance `r_in + j`. -/
def regionSpeed (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (X : Link4D Nc → rangeTangent L) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1 + 1), r ^ j *
    ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
      if LinkEndAt z₀ r_in ℓ j then frobNorm (X ℓ).1 else 0

theorem regionSpeed_nonneg (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (X : Link4D Nc → rangeTangent L) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ regionSpeed L z₀ r_in n H X r :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hr j)
    (Finset.sum_nonneg fun ℓ _ ↦ by
      by_cases h : LinkEndAt z₀ r_in ℓ j
      · rw [ite_eq_left h]
        exact frobNorm_nonneg _
      · exact le_of_eq (ite_eq_right h).symm)

/-- **The weighted force of two members of a curve that moves every link** is at most
    `2 linkForceConst regionSpeed |s' - s|`, for `|s' - s| E ≤ 1 / 2`, `E` a bound of the
    speed of every link. -/
theorem shellCrossConst_regionCurve_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a : ℝ) {v : Link4D Nc → carrierRange L}
    {X : Link4D Nc → rangeTangent L} {Vc : ℝ → Link4D Nc → G}
    (hc : IsRegionCurve L v X Vc) {E : ℝ} (hE : ∀ ℓ : Link4D Nc, frobNorm (X ℓ).1 ≤ E)
    {r : ℝ} (hr : 0 ≤ r) (s s' : ℝ) (h : |s' - s| * E ≤ 1 / 2) :
    shellCrossConst L z₀ r_in n H a (Vc s) (Vc s') r ≤
      2 * linkForceConst L a * regionSpeed L z₀ r_in n H X r * |s' - s| := by
  refine (shellCrossConst_le_sum L z₀ r_in n H a (Vc s) (Vc s') hr).trans ?_
  unfold regionSpeed
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsf : shellForce L z₀ r_in a
        (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) (Vc s) (Vc s') j ≤
      2 * linkForceConst L a *
          (∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            if LinkEndAt z₀ r_in ℓ j then frobNorm (X ℓ).1 else 0) * |s' - s| := by
    unfold shellForce
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    by_cases hQ : LinkEndAt z₀ r_in ℓ j
    · rw [ite_eq_left hQ, ite_eq_left hQ, hc s' ℓ, hc s ℓ, ← frobNorm_eq_frob]
      have h1 := frobNorm_oneParam_curve_sub_le L (v ℓ) (X ℓ) s s'
        ((mul_le_mul_of_nonneg_left (hE ℓ) (abs_nonneg _)).trans h)
      have h2 := mul_le_mul_of_nonneg_left h1 (linkForceConst_nonneg L a)
      exact h2.trans (le_of_eq (by ring))
    · rw [ite_eq_right hQ, ite_eq_right hQ, mul_zero, zero_mul]
  have h3 := mul_le_mul_of_nonneg_left hsf (pow_nonneg hr j)
  exact h3.trans (le_of_eq (by ring))

/-- **The alignment of the members of a curve that moves every link.** Where the member at
    zero is aligned with a path holonomy `P` within `r_align`, the member at `s` is aligned
    with it within `r_align + E |s|`, `E` a bound of the speed of every link. -/
theorem regionCurve_aligned_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} {v : Link4D Nc → carrierRange L} {X : Link4D Nc → rangeTangent L}
    {Vc : ℝ → Link4D Nc → G} (hc : IsRegionCurve L v X Vc) {E : ℝ}
    (hE : ∀ ℓ : Link4D Nc, frobNorm (X ℓ).1 ≤ E) (s : ℝ) (hs : |s| * E ≤ 1 / 2)
    (ℓ : Link4D Nc) (P : carrierRange L) {r_align : ℝ}
    (h : frobNorm ((P⁻¹ * carrierOnto L (Vc 0 ℓ)).1.1 - 1) ≤ 2 * r_align) :
    frobNorm ((P⁻¹ * carrierOnto L (Vc s ℓ)).1.1 - 1) ≤ 2 * (r_align + E * |s|) := by
  have hXℓ : frobNorm (X ℓ).1 ≤ E := hE ℓ
  rw [hc 0 ℓ, oneParam_zero, mul_one] at h
  rw [hc s ℓ]
  have hE1 := frobNorm_oneParam_curve_sub_le L 1 (X ℓ) 0 s (by
    rw [sub_zero]
    exact (mul_le_mul_of_nonneg_left hXℓ (abs_nonneg _)).trans hs)
  rw [one_mul, one_mul, oneParam_zero, sub_zero] at hE1
  have hE2 : frobNorm ((oneParam L (X ℓ) s).1.1 - 1) ≤ 2 * frobNorm (X ℓ).1 * |s| := hE1
  have hsplit : (P⁻¹ * (v ℓ * oneParam L (X ℓ) s)).1.1 - 1 =
      ((P⁻¹ * v ℓ).1.1 - 1) * (oneParam L (X ℓ) s).1.1 +
        ((oneParam L (X ℓ) s).1.1 - 1) := by
    change P⁻¹.1.1 * ((v ℓ).1.1 * (oneParam L (X ℓ) s).1.1) - 1 =
      (P⁻¹.1.1 * (v ℓ).1.1 - 1) * (oneParam L (X ℓ) s).1.1 +
        ((oneParam L (X ℓ) s).1.1 - 1)
    rw [sub_mul, one_mul, Matrix.mul_assoc]
    abel
  rw [hsplit]
  refine (frobNorm_add_le _ _).trans ?_
  rw [frobNorm_mul_unitary L.repDim _ (oneParam L (X ℓ) s).1]
  have hm : frobNorm (X ℓ).1 * |s| ≤ E * |s| :=
    mul_le_mul_of_nonneg_right hXℓ (abs_nonneg _)
  linarith

/-- The arithmetic of the source of one link. -/
theorem link_source_arith {K x E τ Hs q F1 F2 : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) (hxE : x ≤ E)
    (hHs : 0 ≤ Hs) (hq : 0 ≤ q) (h1 : F1 ≤ 4 * x ^ 2 * τ ^ 2) (h2 : F2 ≤ 4 * x * τ) :
    K * (120 * F1) + K * (7200 * q * F2) * Hs ≤
      K * (120 * (4 * E * τ ^ 2) + 7200 * q * Hs * (4 * τ)) * x := by
  have hsq : x ^ 2 ≤ E * x := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hxE hx
  have hF1 : F1 ≤ 4 * (E * x) * τ ^ 2 :=
    h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
      (sq_nonneg τ))
  have h7 : 0 ≤ 7200 * q * Hs := mul_nonneg (mul_nonneg (by norm_num) hq) hHs
  have a1 := mul_le_mul_of_nonneg_left hF1 (by norm_num : (0 : ℝ) ≤ 120)
  have a2 := mul_le_mul_of_nonneg_left h2 h7
  have hin : 120 * F1 + 7200 * q * F2 * Hs ≤
      (120 * (4 * E * τ ^ 2) + 7200 * q * Hs * (4 * τ)) * x := by linarith
  have h := mul_le_mul_of_nonneg_left hin hK
  linarith

/-- **The weighted sources of three members of a curve that moves every link** are together at
    most `|a_ker| (traceNorm d 2 ^ 10) sqrt m (120 (4 E τ ^ 2) + 7200 sqrt m Hs (4 τ))` times
    the weighted speed, for `τ E ≤ 1 / 2`, `E` a bound of the speed of every link. -/
theorem sum_shellSource_regionCurve_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ) {v : Link4D Nc → carrierRange L}
    {X : Link4D Nc → rangeTangent L} {Vc : ℝ → Link4D Nc → G}
    (hc : IsRegionCurve L v X Vc) {E : ℝ}
    (hE : ∀ ℓ : Link4D Nc, frobNorm (X ℓ).1 ≤ E) {r : ℝ} (hr : 0 ≤ r)
    (s τ : ℝ) (hτ : 0 < τ) (hX : τ * E ≤ 1 / 2) {Hs : ℝ} (hHs : 0 ≤ Hs) :
    ∑ j ∈ Finset.range (n + 1 + 1), r ^ j * shellSource L z₀ r_in a_ker
        (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H))
        (Vc s) (Vc (s + τ)) (Vc (s - τ)) Hs j ≤
      |a_ker| * (traceNorm L.repDim * 2 ^ 10) * Real.sqrt (blockFibreLieDim L : ℝ) *
          (120 * (4 * E * τ ^ 2) +
            7200 * Real.sqrt (blockFibreLieDim L : ℝ) * Hs * (4 * τ)) *
        regionSpeed L z₀ r_in n H X r := by
  have hK0 : 0 ≤ |a_ker| * (traceNorm L.repDim * 2 ^ 10) *
      Real.sqrt (blockFibreLieDim L : ℝ) :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (traceNorm_nonneg _) (by positivity)))
      (Real.sqrt_nonneg _)
  unfold regionSpeed
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hss : shellSource L z₀ r_in a_ker
        (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H))
        (Vc s) (Vc (s + τ)) (Vc (s - τ)) Hs j ≤
      |a_ker| * (traceNorm L.repDim * 2 ^ 10) * Real.sqrt (blockFibreLieDim L : ℝ) *
          (120 * (4 * E * τ ^ 2) +
            7200 * Real.sqrt (blockFibreLieDim L : ℝ) * Hs * (4 * τ)) *
        ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
          if LinkEndAt z₀ r_in ℓ j then frobNorm (X ℓ).1 else 0 := by
    unfold shellSource
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    by_cases hQ : LinkEndAt z₀ r_in ℓ j
    · rw [ite_eq_left hQ, ite_eq_left hQ]
      obtain ⟨h1, h2⟩ := frobNorm_oneParam_curve_second_diff_le L (v ℓ) (X ℓ) s τ hτ
        ((mul_le_mul_of_nonneg_left (hE ℓ) hτ.le).trans hX)
      unfold linkSourceOne linkSourceTwo
      rw [hc (s + τ) ℓ, hc (s - τ) ℓ, hc s ℓ, ← frobNorm_eq_frob, ← frobNorm_eq_frob]
      refine (le_of_eq ?_).trans ((link_source_arith hK0 (frobNorm_nonneg (X ℓ).1) (hE ℓ)
        hHs (Real.sqrt_nonneg (blockFibreLieDim L : ℝ)) h1 h2).trans (le_of_eq ?_))
      · ring
      · ring
    · rw [ite_eq_right hQ, ite_eq_right hQ, mul_zero]
  have h3 := mul_le_mul_of_nonneg_left hss (pow_nonneg hr j)
  exact h3.trans (le_of_eq (by ring))

/-! ## Section 2. The frames of a curve that moves every link, and the moves between them -/

/-- The constant of the second difference of the moves of the frames along a curve that moves
    every link: the sum of the two moves over a step `τ` is at most this constant times
    `τ ^ 2 / (κ₂ r ^ m)` on the `m`-th shell. `E` bounds the speed of every link and `Ew` the
    weighted speed. -/
def regionCurveSecondConst (L : IsCompactConnectedSimpleLieGroup G) (a_ker E Ew κ₂ r : ℝ) :
    ℝ :=
  a_ker * (traceNorm L.repDim * 2 ^ 10) * Real.sqrt (blockFibreLieDim L : ℝ) *
      (120 * (4 * E) + 7200 * Real.sqrt (blockFibreLieDim L : ℝ) *
        (2 * (2 * linkForceConst L a_ker * Ew) / κ₂ * (r / (r - 1))) * 4) * Ew +
    classicalThirdConst L a_ker * (2 * linkForceConst L a_ker * Ew / κ₂) ^ 2 * (r ^ 2 + 2) *
      (r / (r - 1))

/-- **THE FRAMES OF A CURVE OF COARSE FIELDS THAT MOVES EVERY LINK, AND THE MOVES BETWEEN THEM.**
    Under the law of the radius there is `r_0 > 0`, `r_0 ≤ 1 / 4032`, such that: for a
    punctured ring group with a clean collar at a background that is an exact frame of the
    member at zero of a curve `Vc` that moves every coarse link along its own one-parameter
    subgroup, a bound `E` of the speed of every link with `t E ≤ 1 / 4` and a bound `Ew` of
    the weighted speed: there are points `Xc s` of the chain such that for `|s| ≤ t` the
    classical part at `Vc s` grows from `Xc s`, on the `m`-th shell `Xc s` is at most
    `2 linkForceConst Ew |s| / (κ₂ r ^ m)`, the background moved to `Xc s` has a clean collar
    and is aligned with `Vc s`, and for `τ > 0` with `|s| + τ ≤ t` the frames at `s + τ` and
    `s - τ` are the frame at `s` moved by two points `dp`, `dm` that are at most
    `2 linkForceConst Ew τ / (κ₂ r ^ m)` on the `m`-th shell, with `dp + dm` at most
    `regionCurveSecondConst L a_ker E Ew κ₂ r τ ^ 2 / (κ₂ r ^ m)` there. -/
theorem frames_of_regionCurve (L : IsCompactConnectedSimpleLieGroup G)
    (hS : SharpChartConvexity L) (hlaw : RadiusNormaliserLaw L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker r_sf r' r_s r_plaq r_align r_al t E Ew : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (v : Link4D Nc → carrierRange L) (X : Link4D Nc → rangeTangent L)
        (Vc : ℝ → Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 →
        0 ≤ t → 0 ≤ E → (∀ ℓ : Link4D Nc, frobNorm (X ℓ).1 ≤ E) → t * E ≤ 1 / 4 →
        r' < r_sf → 0 < r_s → 0 ≤ r_plaq → 0 ≤ r_align →
        r_align + E * t ≤ r_al →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * (2 * r_s) ≤ radBall L.repDim / 24 →
        6 * (Real.sqrt (blockFibreLieDim L : ℝ) * r') ≤ r_sf →
        6 * (Real.sqrt (blockFibreLieDim L : ℝ) * r') ≤ r_s →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_al ≤ a_ker / 10 ^ 18 →
        2 * r_al + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s +
            (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) ≤
          a_ker / 10 ^ 18 →
        2 * (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (Vc 0 ℓ)).1.1) - 1) ≤ 2 * r_align) →
        IsRegionCurve L v X Vc →
        (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc 0) 0 +
              a_ker / (16 * 10 ^ 8) / 4 *
                ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                  (n + 1)) → ℝ) i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc 0) z) →
        ∀ r : ℝ, 1 < r →
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2 →
          regionSpeed L z₀ r_in n H X r ≤ Ew →
          2 * linkForceConst L a_ker * Ew * t /
              (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) ≤ r' →
          ∃ Xc : ℝ → Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            ∀ s : ℝ, |s| ≤ t →
              (∀ i, |Xc s i| ≤ r') ∧
              (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
                (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
                classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) (Xc s) +
                    a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - Xc s i) ^ 2 ≤
                  classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) z) ∧
              (∀ m ≤ n + 1,
                layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                    (n + 1 - m) (Xc s) ≤
                  2 * linkForceConst L a_ker * Ew * |s| /
                    ((a_ker / (16 * 10 ^ 8) / 2 -
                      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
              (∀ p : Plaquette4D Nf,
                fineBlock4D hNf p.1 ∈
                  regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
                frobNorm ((plaquetteHolonomy4D
                  (nonTreeBgToGroupField L (patchNonTree hNf
                    (puncturedAnnulus4D z₀ r_in (n + 1) H)
                    (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                      (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                    W_out)) p).1.1 - 1) ≤
                  2 * (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r'))) ∧
              (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
                ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
                  frobNorm ((((stapledPathHolonomy
                    (nonTreeBgToGroupField L (patchNonTree hNf
                      (puncturedAnnulus4D z₀ r_in (n + 1) H)
                      (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                        (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                      W_out)) ℓ η σ)⁻¹ *
                    carrierOnto L (Vc s ℓ)).1.1) - 1) ≤
                    2 * (r_al + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r'))) ∧
              ∀ τ : ℝ, 0 < τ → |s| + τ ≤ t →
                ∃ dp dm : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                    (n + 1)) → ℝ,
                  movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
                      (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                        (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                      W_out
                      (fun i ↦ dp (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) =
                    movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                      (fun i ↦ Xc (s + τ)
                        (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) ∧
                  movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
                      (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                        (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                      W_out
                      (fun i ↦ dm (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) =
                    movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                      (fun i ↦ Xc (s - τ)
                        (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) ∧
                  (∀ m ≤ n + 1,
                    layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                        (n + 1 - m) dp ≤
                      2 * linkForceConst L a_ker * Ew * τ /
                        ((a_ker / (16 * 10 ^ 8) / 2 -
                          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
                  (∀ m ≤ n + 1,
                    layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                        (n + 1 - m) dm ≤
                      2 * linkForceConst L a_ker * Ew * τ /
                        ((a_ker / (16 * 10 ^ 8) / 2 -
                          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
                  ∀ m ≤ n + 1,
                    layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                        (n + 1 - m) (fun i ↦ dp i + dm i) ≤
                      regionCurveSecondConst L a_ker E Ew
                          (a_ker / (16 * 10 ^ 8) / 2 -
                            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) r * τ ^ 2 /
                        ((a_ker / (16 * 10 ^ 8) / 2 -
                          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hfam⟩ := exists_frame_points_of_family_shells L hS hlaw
  obtain ⟨r_b, hrb_pos, -, -, hmov⟩ := frame_moves_of_three_coarse_fields_shells L hS hlaw
  refine ⟨min r_a r_b, lt_min hra_pos hrb_pos, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_s r_plaq r_align r_al t E Ew W_bg W_out v
    X Vc ha_pos ha_max ht0 hE0 hEX htX hr'sf hrs_pos hrplaq hralign hral hrm_sf hrm_s hrad
    h6sf h6s hcap1 hcol1 hcap2 hcol2 hplaq_col halign0 hc hzero r hr hδ hEw hr'
  have hr0 : 0 ≤ r := by linarith
  have hEw0 : 0 ≤ Ew := (regionSpeed_nonneg L z₀ r_in n H X hr0).trans hEw
  have hκ : 0 < a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) := by
    linarith
  have hm1 := one_le_sqrt_lieDim L
  have h30 : 0 ≤ 2 * linkForceConst L a_ker * Ew :=
    mul_nonneg (mul_nonneg (by norm_num) (linkForceConst_nonneg L a_ker)) hEw0
  have hr'0 : 0 ≤ r' := le_trans (div_nonneg (mul_nonneg h30 ht0) hκ.le) hr'
  have hrsf_pos : 0 < r_sf := lt_of_le_of_lt hr'0 hr'sf
  have hral0 : 0 ≤ r_al := le_trans (add_nonneg hralign (mul_nonneg hE0 ht0)) hral
  have hr'10 : Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤ 1 / 10 := by
    have h1 : r_s ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r_s :=
      le_mul_of_one_le_left hrs_pos.le hm1
    have h2 : Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_a := hrm_s.trans (min_le_left _ _)
    linarith
  have hclamp : ∀ s : ℝ, |s| ≤ t → max (-t) (min t s) = s := fun s hs ↦ by
    rw [min_eq_right (le_of_abs_le hs), max_eq_right (neg_le_of_abs_le hs)]
  have hcl_abs : ∀ s : ℝ, |max (-t) (min t s)| ≤ t := fun s ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have halign_all : ∀ s : ℝ, |s| ≤ t →
      ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
        ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
          frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L (patchNonTree hNf
              (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
            carrierOnto L (Vc s ℓ)).1.1) - 1) ≤ 2 * r_al := by
    intro s hs ℓ hℓ η hη σ
    have hsX : |s| * E ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hs hE0
      linarith
    have h := regionCurve_aligned_le L hc hEX s hsX ℓ _ (halign0 ℓ hℓ η hη σ)
    have h2 : E * |s| ≤ E * t := mul_le_mul_of_nonneg_left hs hE0
    linarith
  have hicc : ∀ s s' : ℝ, |s' - s| ≤ t →
      shellCrossConst L z₀ r_in n H a_ker (Vc s) (Vc s') r ≤
        2 * linkForceConst L a_ker * Ew * |s' - s| := by
    intro s s' hss
    have hsX : |s' - s| * E ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hss hE0
      linarith
    have h := shellCrossConst_regionCurve_le L z₀ r_in n H a_ker hc hEX hr0 s s' hsX
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEw
      (mul_nonneg (by norm_num) (linkForceConst_nonneg L a_ker))) (abs_nonneg _))
  obtain ⟨Xc, hXc⟩ := hfam hNf z₀ r_in n H W_bg W_out (Vc 0)
    (fun s : ℝ ↦ Vc (max (-t) (min t s))) ha_pos ha_max hrsf_pos hrplaq hral0
    (hrm_sf.trans (min_le_left _ _)) hcap1 hcol1 hplaq_col
    (halign_all 0 (by rw [abs_zero]; exact ht0))
    (fun s ↦ halign_all _ (hcl_abs s))
    hzero r hr.le hδ
    (fun s ↦ by
      have h := hicc 0 (max (-t) (min t s)) (by rw [sub_zero]; exact hcl_abs s)
      rw [sub_zero] at h
      have h2 : 2 * linkForceConst L a_ker * Ew * |max (-t) (min t s)| ≤
          2 * linkForceConst L a_ker * Ew * t := mul_le_mul_of_nonneg_left (hcl_abs s) h30
      exact (div_le_div_of_nonneg_right (h.trans h2) hκ.le).trans hr')
  have hpt : ∀ s : ℝ, |s| ≤ t →
      (∀ i, |Xc s i| ≤ r') ∧
      (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
        (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) (Xc s) +
            a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - Xc s i) ^ 2 ≤
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) z) ∧
      ∀ m ≤ n + 1,
        layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
            (n + 1 - m) (Xc s) 0 ≤
          shellCrossConst L z₀ r_in n H a_ker (Vc 0) (Vc s) r /
            ((a_ker / (16 * 10 ^ 8) / 2 -
              annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) := by
    intro s hs
    have h := hXc s
    beta_reduce at h
    rw [hclamp s hs] at h
    exact h
  refine ⟨Xc, fun s hs ↦ ?_⟩
  obtain ⟨hXs, hgs, hls⟩ := hpt s hs
  have hxbox : ∀ i, (fun i ↦ Xc s (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) i ∈
      Set.Icc (-r') r' := fun i ↦ abs_le.mp (hXs _)
  refine ⟨hXs, hgs, fun m hm ↦ ?_, fun p hp ↦ ?_, fun ℓ hℓ η hη σ ↦ ?_, fun τ hτ hsτ ↦ ?_⟩
  · have hi := hicc 0 s (by rw [sub_zero]; exact hs)
    rw [sub_zero] at hi
    exact (hls m hm).trans
      (div_le_div_of_nonneg_right hi (mul_nonneg hκ.le (pow_nonneg hr0 m)))
  · exact movedBg_plaquette_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
      hr'0 hr'10 _ hxbox p (hplaq_col p hp)
  · exact movedBg_aligned_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
      hr'0 hr'10 _ hxbox ℓ η σ (carrierOnto L (Vc s ℓ)) (halign_all s hs ℓ hℓ η hη σ)
  · have hsa := abs_le.mp (le_refl |s|)
    have hsp : |s + τ| ≤ t := abs_le.mpr ⟨by linarith [hsa.1], by linarith [hsa.2]⟩
    have hsm : |s - τ| ≤ t := abs_le.mpr ⟨by linarith [hsa.1], by linarith [hsa.2]⟩
    have hτt : τ ≤ t := by linarith [abs_nonneg s]
    obtain ⟨hXp, hgp, -⟩ := hpt (s + τ) hsp
    obtain ⟨hXm, hgm, -⟩ := hpt (s - τ) hsm
    have eτp : |s + τ - s| = τ := by rw [add_sub_cancel_left, abs_of_pos hτ]
    have eτm : |s - τ - s| = τ := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hτ]
    have hip := hicc s (s + τ) (by rw [eτp]; exact hτt)
    rw [eτp] at hip
    have him := hicc s (s - τ) (by rw [eτm]; exact hτt)
    rw [eτm] at him
    have hBt : 2 * linkForceConst L a_ker * Ew * τ ≤ 2 * linkForceConst L a_ker * Ew * t :=
      mul_le_mul_of_nonneg_left hτt h30
    obtain ⟨dp, dm, hmp, hmm, hlp, hlm, hsum, -, -⟩ := hmov hNf z₀ r_in n H W_bg W_out
      (Vc s) (Vc (s + τ)) (Vc (s - τ)) ha_pos ha_max hr'0 hr'sf hrs_pos hrplaq hral0
      (hrm_sf.trans (min_le_right _ _)) (hrm_s.trans (min_le_right _ _)) hrad h6sf h6s
      hcap2 hcol2 hplaq_col (halign_all s hs) (halign_all _ hsp) (halign_all _ hsm)
      (Xc s) (Xc (s + τ)) (Xc (s - τ)) hXs hXp hXm hgs hgp hgm r hr hδ
      ((div_le_div_of_nonneg_right (hip.trans hBt) hκ.le).trans hr')
      ((div_le_div_of_nonneg_right (him.trans hBt) hκ.le).trans hr')
    have hden : ∀ m : ℕ, 0 ≤ (a_ker / (16 * 10 ^ 8) / 2 -
        annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m :=
      fun m ↦ mul_nonneg hκ.le (pow_nonneg hr0 m)
    refine ⟨dp, dm, hmp, hmm,
      fun m hm ↦ (hlp m hm).trans (div_le_div_of_nonneg_right hip (hden m)),
      fun m hm ↦ (hlm m hm).trans (div_le_div_of_nonneg_right him (hden m)),
      fun m hm ↦ (hsum m hm).trans (div_le_div_of_nonneg_right ?_ (hden m))⟩
    have hI0 : 0 ≤ shellCrossConst L z₀ r_in n H a_ker (Vc s) (Vc (s + τ)) r +
        shellCrossConst L z₀ r_in n H a_ker (Vc s) (Vc (s - τ)) r :=
      add_nonneg (shellCrossConst_nonneg L z₀ r_in n H a_ker _ _ r)
        (shellCrossConst_nonneg L z₀ r_in n H a_ker _ _ r)
    have hI : shellCrossConst L z₀ r_in n H a_ker (Vc s) (Vc (s + τ)) r +
        shellCrossConst L z₀ r_in n H a_ker (Vc s) (Vc (s - τ)) r ≤
        2 * (2 * linkForceConst L a_ker * Ew) * τ := by linarith
    have h60 : 0 ≤ 2 * (2 * linkForceConst L a_ker * Ew) * τ :=
      mul_nonneg (mul_nonneg (by norm_num) h30) hτ.le
    have hrr : 0 ≤ r / (r - 1) := div_nonneg hr0 (by linarith)
    have hHs := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hI hκ.le) hrr
    have hHs0 : 0 ≤ 2 * (2 * linkForceConst L a_ker * Ew) * τ /
        (a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) *
        (r / (r - 1)) := mul_nonneg (div_nonneg h60 hκ.le) hrr
    have hτX : τ * E ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hτt hE0
      linarith
    have hA1 : ∑ j ∈ Finset.range (n + 1 + 1), r ^ j * shellSource L z₀ r_in a_ker
          (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H))
          (Vc s) (Vc (s + τ)) (Vc (s - τ))
          ((shellCrossConst L z₀ r_in n H a_ker (Vc s) (Vc (s + τ)) r +
              shellCrossConst L z₀ r_in n H a_ker (Vc s) (Vc (s - τ)) r) /
            (a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) *
            (r / (r - 1))) j ≤
        ∑ j ∈ Finset.range (n + 1 + 1), r ^ j * shellSource L z₀ r_in a_ker
          (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H))
          (Vc s) (Vc (s + τ)) (Vc (s - τ))
          (2 * (2 * linkForceConst L a_ker * Ew) * τ /
            (a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) *
            (r / (r - 1))) j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (shellSource_mono L z₀ r_in a_ker _ _ _ _ hHs j) (pow_nonneg hr0 j)
    have hA2 := sum_shellSource_regionCurve_le L z₀ r_in n H a_ker hc hEX hr0 s τ hτ hτX hHs0
    have hc0 : 0 ≤ |a_ker| * (traceNorm L.repDim * 2 ^ 10) *
        Real.sqrt (blockFibreLieDim L : ℝ) *
        (120 * (4 * E * τ ^ 2) + 7200 * Real.sqrt (blockFibreLieDim L : ℝ) *
          (2 * (2 * linkForceConst L a_ker * Ew) * τ /
            (a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) *
            (r / (r - 1))) * (4 * τ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _)
        (mul_nonneg (traceNorm_nonneg _) (by positivity))) (Real.sqrt_nonneg _))
        (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hE0)
          (sq_nonneg τ)))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hHs0)
            (mul_nonneg (by norm_num) hτ.le)))
    have hA3 := mul_le_mul_of_nonneg_left hEw hc0
    have hhalf : (shellCrossConst L z₀ r_in n H a_ker (Vc s) (Vc (s + τ)) r +
        shellCrossConst L z₀ r_in n H a_ker (Vc s) (Vc (s - τ)) r) /
          (a_ker / (16 * 10 ^ 8) / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) / 2 ≤
        2 * linkForceConst L a_ker * Ew * τ /
          (a_ker / (16 * 10 ^ 8) / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) := by
      have h := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hI hκ.le)
        (by norm_num : (0 : ℝ) ≤ 2)
      exact h.trans (le_of_eq (by ring))
    have hsq := pow_le_pow_left₀
      (div_nonneg (div_nonneg hI0 hκ.le) (by norm_num : (0 : ℝ) ≤ 2)) hhalf 2
    have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (classicalThirdConst_nonneg L a_ker))
      (by positivity : (0 : ℝ) ≤ r ^ 2 + 2)) hrr
    refine (add_le_add (hA1.trans (hA2.trans hA3)) hB).trans (le_of_eq ?_)
    unfold regionCurveSecondConst
    rw [abs_of_pos ha_pos]
    ring

end

end Aperanton.FramesAndMovesOfACurveOfCoarseFieldsThatMovesEveryLinkOfARingGroup4D
