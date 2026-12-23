/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FramesAndMovesOfACurveOfCoarseFieldsAtOneInnermostLink4D
/-!
# The frames of a curve of coarse fields that moves the links of the innermost shell

Namespace
`Aperanton.FramesAndMovesOfACurveOfCoarseFieldsThatMovesTheLinksOfTheInnermostShell4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`frobNorm_oneParam_curve_sub_le`, `frobNorm_oneParam_curve_second_diff_le` and
`linkCurveSecondConst` (root 2190); `innerCoarseCrossConst` (root 2099), a sum over the coarse
links of the innermost shell; `headSourceConst`, `headSourceConst_mono` (roots 2176, 2183), a
sum over a set of coarse links; `exists_frame_points_of_family_sharp` and
`frame_moves_of_three_coarse_fields_sharp` (root 2183), which take coarse fields that agree
off the innermost shell; `movedBg_plaquette_le`, `movedBg_aligned_le` (root 2121);
`liftFromCarrier` (root 929); `oneParam` (root 456).

## What it proves

1. `shellSpeed L z₀ r_in X`: the sum over the coarse links of the greatest shell distance
   `r_in` of the Frobenius norms of a field `X` of tangent vectors; `shellSpeed_nonneg`,
   `frobNorm_le_shellSpeed`.
2. `IsShellCurve L z₀ r_in v X Vc`: a curve of coarse fields whose members agree off the
   links of the innermost shell and have the carrier matrix `v ℓ exp (s X ℓ)` at each link
   `ℓ` of it. `exists_isShellCurve`: every coarse field is, on its carrier matrices, the
   member at zero of such a curve along every field of tangent vectors.
3. With `E` a bound of the speed: `innerCoarseCrossConst_shellCurve_le`
   (`15 |a| (2 E |s' - s|)`), `headSourceConst_shellCurve_le`
   (`|a_ker| (traceNorm d 2 ^ 10) sqrt m (120 (4 E ^ 2 τ ^ 2) + 7200 sqrt m Hs (4 E τ))`),
   `shellCurve_aligned_le` (the member at `s` is aligned within `r_align + E |s|` where the
   member at zero is aligned within `r_align`).
4. `frames_of_shellCurve_sharp`: THE FRAMES OF A CURVE OF THE INNERMOST SHELL. The statement
   of `frames_of_linkCurve_sharp` (root 2190) for a curve that moves every link of the
   innermost shell, with the bound `E` of its speed in the place of the norm of the one
   tangent vector: the points `Xc s` of the chain with `|Xc s i| ≤ r'`, the growth of the
   classical part from `Xc s`, `layerNorm (n + 1 - m) (Xc s) ≤ 30 a_ker E |s| / (κ₂ r ^ m)`,
   the clean collar and the alignment of the background moved to `Xc s`, and for a step `τ`
   the two moves `dp`, `dm` of the frame, at most `30 a_ker E τ / (κ₂ r ^ m)` on the `m`-th
   shell, with `dp + dm` at most `linkCurveSecondConst L a_ker E κ₂ r τ ^ 2 / (κ₂ r ^ m)`.

## The field it works towards

The structure `FrameCurve` (root 2205), which the law in the dial and the stiffness of the
integrated chart boxes take (`su2_lawInTheDial_of_frameCurve_ray_rate_two`,
`su2_boxStiffness_in_the_dial_ray`, root 2228): its fields `locmin`, `collar`, `aligned` and
`moves` are read from the four conclusions of statement 4 as `frameCurve_of_linkCurve`
(root 2205) reads them from root 2190. With it the second difference of the free energy of
the chart boxes is held along every direction of the innermost shell, so between every two
of its links: the entries of the form of the stiffness of the integrated slice that the rung
below the top reads as the second differences of its fine potential.

## The constant at the values its hypotheses force

The constants are those of root 2190 with `E` in the place of the norm of `X`: at SU(2)
(`d = 2`, `m = 3`), `a_ker = 1`, `ℓ₁ (r - r⁻¹) = κ₀ / 4`: `κ₂ = 1 / (64 · 10 ^ 8)`; the first
order is `30 E / κ₂ = 1.92 · 10 ^ 11 E`. `E` is a sum over the links of the shell: for a
direction of unit Euclidean length over `n_s` links it is at most `sqrt n_s`. No number of
shells, no side of the lattice and no coupling enters.

## Domain of the theorems

1, 2, 3: every compact connected simple group. 4: every such group with
`SharpChartConvexity` and `RadiusNormaliserLaw`, every punctured ring group of `n + 2` shells,
every curve of the innermost shell.
-/

set_option autoImplicit false

namespace Aperanton.FramesAndMovesOfACurveOfCoarseFieldsThatMovesTheLinksOfTheInnermostShell4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton.FramesAndMovesOfACurveOfCoarseFieldsAtOneInnermostLink4D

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

open Aperanton.KillingBasisForceIdentity4D
open Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. A curve of coarse fields that moves the links of the innermost shell -/

/-- **The speed of a field of tangent vectors on the innermost shell**: the sum over the coarse
    links of the greatest shell distance `r_in` of the Frobenius norms of the vectors. -/
def shellSpeed (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in : ℕ) (X : Link4D Nc → rangeTangent L) : ℝ :=
  ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Link4D Nc ↦ coarseLinkMaxShellDist z₀ ℓ = r_in),
    frobNorm (X ℓ).1

/-- The speed is not negative. -/
theorem shellSpeed_nonneg (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in : ℕ) (X : Link4D Nc → rangeTangent L) :
    0 ≤ shellSpeed L z₀ r_in X :=
  Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _

/-- The norm of the vector of one link of the innermost shell is at most the speed. -/
theorem frobNorm_le_shellSpeed (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in : ℕ) (X : Link4D Nc → rangeTangent L)
    {ℓ : Link4D Nc} (hℓ : coarseLinkMaxShellDist z₀ ℓ = r_in) :
    frobNorm (X ℓ).1 ≤ shellSpeed L z₀ r_in X := by
  unfold shellSpeed
  exact Finset.single_le_sum (f := fun ℓ : Link4D Nc ↦ frobNorm (X ℓ).1)
    (fun _ _ ↦ frobNorm_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ⟩)

/-- **A curve of coarse fields that moves the links of the innermost shell along one-parameter
    subgroups.** Off the coarse links of the greatest shell distance `r_in` every member is the
    member at zero, and at such a link `ℓ` the member at `s` has the carrier matrix
    `v ℓ exp (s X ℓ)`. -/
def IsShellCurve (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    (z₀ : Site4D Nc) (r_in : ℕ) (v : Link4D Nc → carrierRange L)
    (X : Link4D Nc → rangeTangent L) (Vc : ℝ → Link4D Nc → G) : Prop :=
  (∀ s : ℝ, ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → Vc s ℓ = Vc 0 ℓ) ∧
    ∀ s : ℝ, ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ = r_in →
      carrierOnto L (Vc s ℓ) = v ℓ * oneParam L (X ℓ) s

/-- Every coarse field is, on its carrier matrices, the member at zero of a curve that moves
    the links of the innermost shell along the one-parameter subgroups of any field of tangent
    vectors. -/
theorem exists_isShellCurve (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    (z₀ : Site4D Nc) (r_in : ℕ) (V : Link4D Nc → G) (X : Link4D Nc → rangeTangent L) :
    ∃ Vc : ℝ → Link4D Nc → G,
      IsShellCurve L z₀ r_in (fun ℓ ↦ carrierOnto L (V ℓ)) X Vc ∧
      ∀ ℓ : Link4D Nc, carrierOnto L (Vc 0 ℓ) = carrierOnto L (V ℓ) := by
  refine ⟨fun s ℓ ↦ if coarseLinkMaxShellDist z₀ ℓ = r_in then
    liftFromCarrier L (carrierOnto L (V ℓ) * oneParam L (X ℓ) s) else V ℓ, ?_, fun ℓ ↦ ?_⟩
  · unfold IsShellCurve
    refine ⟨fun s ℓ hℓ ↦ ?_, fun s ℓ hℓ ↦ ?_⟩
    · beta_reduce
      rw [ite_eq_right hℓ, ite_eq_right hℓ]
    · beta_reduce
      rw [ite_eq_left hℓ, (liftFromCarrier_laws L).2]
  · beta_reduce
    by_cases hℓ : coarseLinkMaxShellDist z₀ ℓ = r_in
    · rw [ite_eq_left hℓ, (liftFromCarrier_laws L).2, oneParam_zero, mul_one]
    · rw [ite_eq_right hℓ]

/-- **The crossing constant of two members of a curve of the innermost shell** is at most
    `15 |a| (2 E |s' - s|)`, `E` a bound of the speed, for `|s' - s| E ≤ 1 / 2`. -/
theorem innerCoarseCrossConst_shellCurve_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in : ℕ) (a : ℝ)
    {v : Link4D Nc → carrierRange L} {X : Link4D Nc → rangeTangent L}
    {Vc : ℝ → Link4D Nc → G} (hc : IsShellCurve L z₀ r_in v X Vc) {E : ℝ}
    (hE : shellSpeed L z₀ r_in X ≤ E) (s s' : ℝ) (h : |s' - s| * E ≤ 1 / 2) :
    innerCoarseCrossConst L z₀ r_in a (Vc s) (Vc s') ≤ 15 * |a| * (2 * E * |s' - s|) := by
  unfold innerCoarseCrossConst
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (abs_nonneg a))
  have hterm : ∀ ℓ ∈ Finset.univ.filter
      (fun ℓ : Link4D Nc ↦ coarseLinkMaxShellDist z₀ ℓ = r_in),
      frobNorm ((carrierOnto L (Vc s' ℓ)).1.1 - (carrierOnto L (Vc s ℓ)).1.1) ≤
        2 * frobNorm (X ℓ).1 * |s' - s| := by
    intro ℓ hℓ
    have hℓ' : coarseLinkMaxShellDist z₀ ℓ = r_in := (Finset.mem_filter.mp hℓ).2
    have hXℓ : frobNorm (X ℓ).1 ≤ E := (frobNorm_le_shellSpeed L z₀ r_in X hℓ').trans hE
    rw [hc.2 s' ℓ hℓ', hc.2 s ℓ hℓ']
    exact frobNorm_oneParam_curve_sub_le L (v ℓ) (X ℓ) s s'
      ((mul_le_mul_of_nonneg_left hXℓ (abs_nonneg _)).trans h)
  have hsum : ∑ ℓ ∈ Finset.univ.filter
      (fun ℓ : Link4D Nc ↦ coarseLinkMaxShellDist z₀ ℓ = r_in),
      2 * frobNorm (X ℓ).1 * |s' - s| = 2 * shellSpeed L z₀ r_in X * |s' - s| := by
    unfold shellSpeed
    rw [Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_le_sum hterm).trans (hsum.le.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num))
    (abs_nonneg _)

/-- **The constant of the head source at three members of a curve of the innermost shell** is
    at most `|a_ker| (traceNorm d 2 ^ 10) sqrt m (120 (4 E ^ 2 τ ^ 2) + 7200 sqrt m Hs (4 E τ))`,
    `E` a bound of the speed, for `τ E ≤ 1 / 2`. -/
theorem headSourceConst_shellCurve_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in : ℕ) (a_ker : ℝ)
    (S : Finset (Link4D Nc)) {v : Link4D Nc → carrierRange L}
    {X : Link4D Nc → rangeTangent L} {Vc : ℝ → Link4D Nc → G}
    (hc : IsShellCurve L z₀ r_in v X Vc) {E : ℝ} (hE : shellSpeed L z₀ r_in X ≤ E)
    (s τ : ℝ) (hτ : 0 < τ) (hX : τ * E ≤ 1 / 2) {Hs : ℝ} (hHs : 0 ≤ Hs) :
    headSourceConst L a_ker S (Vc s) (Vc (s + τ)) (Vc (s - τ)) Hs ≤
      |a_ker| * (traceNorm L.repDim * 2 ^ 10) * Real.sqrt (blockFibreLieDim L : ℝ) *
        (120 * (4 * E ^ 2 * τ ^ 2) +
          7200 * Real.sqrt (blockFibreLieDim L : ℝ) * Hs * (4 * E * τ)) := by
  unfold headSourceConst
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (traceNorm_nonneg _) (by positivity)))
      (Real.sqrt_nonneg _))
  have hE0 : 0 ≤ E := (shellSpeed_nonneg L z₀ r_in X).trans hE
  have h7200 : 0 ≤ 7200 * Real.sqrt (blockFibreLieDim L : ℝ) * Hs :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hHs
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 120 * (4 * E * τ ^ 2) +
      7200 * Real.sqrt (blockFibreLieDim L : ℝ) * Hs * (4 * τ) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hE0)
      (sq_nonneg τ))) (mul_nonneg h7200 (mul_nonneg (by norm_num) hτ.le))
  refine (Finset.sum_le_sum (g := fun ℓ : Link4D Nc ↦
    if coarseLinkMaxShellDist z₀ ℓ = r_in then c₁ * frobNorm (X ℓ).1 else 0)
    fun ℓ _ ↦ ?_).trans ?_
  · -- the bound of one link
    by_cases hℓ : coarseLinkMaxShellDist z₀ ℓ = r_in
    · have hXℓ : frobNorm (X ℓ).1 ≤ E := (frobNorm_le_shellSpeed L z₀ r_in X hℓ).trans hE
      obtain ⟨h1, h2⟩ := frobNorm_oneParam_curve_second_diff_le L (v ℓ) (X ℓ) s τ hτ
        ((mul_le_mul_of_nonneg_left hXℓ hτ.le).trans hX)
      rw [ite_eq_left hℓ, hc.2 (s + τ) ℓ hℓ, hc.2 (s - τ) ℓ hℓ, hc.2 s ℓ hℓ,
        ← frobNorm_eq_frob, ← frobNorm_eq_frob]
      refine (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
        (mul_le_mul_of_nonneg_left h2 h7200)).trans ?_
      have hsq : frobNorm (X ℓ).1 ^ 2 ≤ E * frobNorm (X ℓ).1 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hXℓ (frobNorm_nonneg _)
      have h480 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 480 * τ ^ 2)
      rw [hc₁]
      nlinarith [h480]
    · rw [ite_eq_right hℓ, hc.1 (s + τ) ℓ hℓ, hc.1 (s - τ) ℓ hℓ, hc.1 s ℓ hℓ]
      simp
  · -- the sum of the bounds
    have h2 : ∑ ℓ ∈ S, (if coarseLinkMaxShellDist z₀ ℓ = r_in then
          c₁ * frobNorm (X ℓ).1 else 0) ≤
        ∑ ℓ : Link4D Nc, (if coarseLinkMaxShellDist z₀ ℓ = r_in then
          c₁ * frobNorm (X ℓ).1 else 0) :=
      Finset.sum_le_univ_sum_of_nonneg fun ℓ ↦ by
        by_cases hℓ : coarseLinkMaxShellDist z₀ ℓ = r_in
        · rw [ite_eq_left hℓ]
          exact mul_nonneg hc₁0 (frobNorm_nonneg _)
        · rw [ite_eq_right hℓ]
    have h3 : ∑ ℓ : Link4D Nc, (if coarseLinkMaxShellDist z₀ ℓ = r_in then
        c₁ * frobNorm (X ℓ).1 else 0) = c₁ * shellSpeed L z₀ r_in X := by
      unfold shellSpeed
      rw [Finset.mul_sum, Finset.sum_filter]
    refine h2.trans (h3.le.trans ((mul_le_mul_of_nonneg_left hE hc₁0).trans (le_of_eq ?_)))
    rw [hc₁]
    ring

/-- **The alignment of the members of a curve of the innermost shell.** Where the member at
    zero is aligned with a path holonomy `P` within `r_align`, the member at `s` is aligned
    with it within `r_align + E |s|`, `E` a bound of the speed. -/
theorem shellCurve_aligned_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {z₀ : Site4D Nc} {r_in : ℕ}
    {v : Link4D Nc → carrierRange L} {X : Link4D Nc → rangeTangent L}
    {Vc : ℝ → Link4D Nc → G} (hc : IsShellCurve L z₀ r_in v X Vc) {E : ℝ}
    (hE : shellSpeed L z₀ r_in X ≤ E) (s : ℝ) (hs : |s| * E ≤ 1 / 2) (ℓ : Link4D Nc)
    (P : carrierRange L) {r_align : ℝ}
    (h : frobNorm ((P⁻¹ * carrierOnto L (Vc 0 ℓ)).1.1 - 1) ≤ 2 * r_align) :
    frobNorm ((P⁻¹ * carrierOnto L (Vc s ℓ)).1.1 - 1) ≤ 2 * (r_align + E * |s|) := by
  have hE0 : 0 ≤ E := (shellSpeed_nonneg L z₀ r_in X).trans hE
  have hEs : 0 ≤ E * |s| := mul_nonneg hE0 (abs_nonneg _)
  by_cases hℓ : coarseLinkMaxShellDist z₀ ℓ = r_in
  · have hXℓ : frobNorm (X ℓ).1 ≤ E := (frobNorm_le_shellSpeed L z₀ r_in X hℓ).trans hE
    rw [hc.2 0 ℓ hℓ, oneParam_zero, mul_one] at h
    rw [hc.2 s ℓ hℓ]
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
  · rw [hc.1 s ℓ hℓ]
    linarith

/-! ## Section 2. The frames of a curve of the innermost shell and the moves between them -/

/-- **THE FRAMES OF A CURVE OF COARSE FIELDS THAT MOVES THE LINKS OF THE INNERMOST SHELL, AND
    THE MOVES BETWEEN THEM.** Under the law of the radius there is `r_0 > 0`, `r_0 ≤ 1 / 4032`,
    such that: for a punctured ring group with a clean collar at a background that is an exact
    frame of the member at zero of a curve `Vc` that moves every coarse link of the innermost
    shell along its own one-parameter subgroup, a bound `E` of the speed of the curve and
    `t E ≤ 1 / 4`: there are points `Xc s` of the chain such that for `|s| ≤ t` the classical
    part at `Vc s` grows from `Xc s`, on the `m`-th shell `Xc s` is at most
    `30 a_ker E |s| / (κ₂ r ^ m)`, the background moved to `Xc s` has a clean collar and is
    aligned with `Vc s`, and for `τ > 0` with `|s| + τ ≤ t` the frames at `s + τ` and `s - τ`
    are the frame at `s` moved by two points `dp`, `dm` that are at most
    `30 a_ker E τ / (κ₂ r ^ m)` on the `m`-th shell, with `dp + dm` at most
    `linkCurveSecondConst L a_ker E κ₂ r τ ^ 2 / (κ₂ r ^ m)` there. -/
theorem frames_of_shellCurve_sharp (L : IsCompactConnectedSimpleLieGroup G)
    (hS : SharpChartConvexity L) (hlaw : RadiusNormaliserLaw L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker r_sf r' r_s r_plaq r_align r_al t E : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (v : Link4D Nc → carrierRange L) (X : Link4D Nc → rangeTangent L)
        (Vc : ℝ → Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 →
        0 ≤ t → shellSpeed L z₀ r_in X ≤ E → t * E ≤ 1 / 4 →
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
        IsShellCurve L z₀ r_in v X Vc →
        (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc 0) 0 +
              a_ker / (16 * 10 ^ 8) / 4 *
                ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                  (n + 1)) → ℝ) i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc 0) z) →
        ∀ r : ℝ, 1 < r →
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2 →
          30 * a_ker * E * t /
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
                  30 * a_ker * E * |s| /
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
                      30 * a_ker * E * τ /
                        ((a_ker / (16 * 10 ^ 8) / 2 -
                          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
                  (∀ m ≤ n + 1,
                    layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                        (n + 1 - m) dm ≤
                      30 * a_ker * E * τ /
                        ((a_ker / (16 * 10 ^ 8) / 2 -
                          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
                  ∀ m ≤ n + 1,
                    layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                        (n + 1 - m) (fun i ↦ dp i + dm i) ≤
                      linkCurveSecondConst L a_ker (E)
                          (a_ker / (16 * 10 ^ 8) / 2 -
                            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) r * τ ^ 2 /
                        ((a_ker / (16 * 10 ^ 8) / 2 -
                          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hfam⟩ := exists_frame_points_of_family_sharp L hS hlaw
  obtain ⟨r_b, hrb_pos, -, -, hmov⟩ := frame_moves_of_three_coarse_fields_sharp L hS hlaw
  refine ⟨min r_a r_b, lt_min hra_pos hrb_pos, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_s r_plaq r_align r_al t E W_bg W_out v X Vc
    ha_pos ha_max ht0 hEX htX hr'sf hrs_pos hrplaq hralign hral hrm_sf hrm_s hrad h6sf h6s
    hcap1 hcol1 hcap2 hcol2 hplaq_col halign0 hc hzero r hr hδ hr'
  have hE0 : 0 ≤ E := (shellSpeed_nonneg L z₀ r_in X).trans hEX
  have hr0 : 0 ≤ r := by linarith
  have hκ : 0 < a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) := by
    linarith
  have hm1 := one_le_sqrt_lieDim L
  have h30 : 0 ≤ 30 * a_ker * E :=
    mul_nonneg (mul_nonneg (by norm_num) ha_pos.le) hE0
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
    have h := shellCurve_aligned_le L hc hEX s hsX ℓ _ (halign0 ℓ hℓ η hη σ)
    have h2 : E * |s| ≤ E * t := mul_le_mul_of_nonneg_left hs hE0
    linarith
  have hicc : ∀ s s' : ℝ, |s' - s| ≤ t →
      innerCoarseCrossConst L z₀ r_in a_ker (Vc s) (Vc s') ≤
        30 * a_ker * E * |s' - s| := by
    intro s s' hss
    have hsX : |s' - s| * E ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hss hE0
      linarith
    have h := innerCoarseCrossConst_shellCurve_le L z₀ r_in a_ker hc hEX s s' hsX
    rw [abs_of_pos ha_pos] at h
    exact h.trans (le_of_eq (by ring))
  obtain ⟨Xc, hXc⟩ := hfam hNf z₀ r_in n H W_bg W_out (Vc 0)
    (fun s : ℝ ↦ Vc (max (-t) (min t s))) ha_pos ha_max hrsf_pos hrplaq hral0
    (hrm_sf.trans (min_le_left _ _)) hcap1 hcol1 hplaq_col
    (halign_all 0 (by rw [abs_zero]; exact ht0))
    (fun s ↦ halign_all _ (hcl_abs s))
    (fun s ℓ hℓ ↦ hc.1 _ ℓ hℓ)
    hzero r hr.le hδ
    (fun s ↦ by
      have h := hicc 0 (max (-t) (min t s)) (by rw [sub_zero]; exact hcl_abs s)
      rw [sub_zero] at h
      have h2 : 30 * a_ker * E * |max (-t) (min t s)| ≤
          30 * a_ker * E * t := mul_le_mul_of_nonneg_left (hcl_abs s) h30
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
          innerCoarseCrossConst L z₀ r_in a_ker (Vc 0) (Vc s) /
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
    have hBt : 30 * a_ker * E * τ ≤ 30 * a_ker * E * t :=
      mul_le_mul_of_nonneg_left hτt h30
    obtain ⟨dp, dm, hmp, hmm, hlp, hlm, hsum, -, -⟩ := hmov hNf z₀ r_in n H W_bg W_out
      (Vc s) (Vc (s + τ)) (Vc (s - τ)) ha_pos ha_max hr'0 hr'sf hrs_pos hrplaq hral0
      (hrm_sf.trans (min_le_right _ _)) (hrm_s.trans (min_le_right _ _)) hrad h6sf h6s
      hcap2 hcol2 hplaq_col (halign_all s hs) (halign_all _ hsp) (halign_all _ hsm)
      (fun ℓ hℓ ↦ (hc.1 (s + τ) ℓ hℓ).trans (hc.1 s ℓ hℓ).symm)
      (fun ℓ hℓ ↦ (hc.1 (s - τ) ℓ hℓ).trans (hc.1 s ℓ hℓ).symm)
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
    have hI0 : 0 ≤ innerCoarseCrossConst L z₀ r_in a_ker (Vc s) (Vc (s + τ)) +
        innerCoarseCrossConst L z₀ r_in a_ker (Vc s) (Vc (s - τ)) :=
      add_nonneg (innerCoarseCrossConst_nonneg L z₀ r_in a_ker _ _)
        (innerCoarseCrossConst_nonneg L z₀ r_in a_ker _ _)
    have hI : innerCoarseCrossConst L z₀ r_in a_ker (Vc s) (Vc (s + τ)) +
        innerCoarseCrossConst L z₀ r_in a_ker (Vc s) (Vc (s - τ)) ≤
        60 * a_ker * E * τ := by linarith
    have h60 : 0 ≤ 60 * a_ker * E * τ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha_pos.le) hE0) hτ.le
    have hHs := div_le_div_of_nonneg_right hI hκ.le
    have hτX : τ * E ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hτt hE0
      linarith
    have hA := (headSourceConst_mono L a_ker
      (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H))
      (Vc s) (Vc (s + τ)) (Vc (s - τ)) hHs).trans
      (headSourceConst_shellCurve_le L z₀ r_in a_ker
        (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) hc hEX s τ hτ hτX
        (div_nonneg h60 hκ.le))
    rw [abs_of_pos ha_pos] at hA
    have hhalf : (innerCoarseCrossConst L z₀ r_in a_ker (Vc s) (Vc (s + τ)) +
        innerCoarseCrossConst L z₀ r_in a_ker (Vc s) (Vc (s - τ))) /
          (a_ker / (16 * 10 ^ 8) / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) / 2 ≤
        30 * a_ker * E * τ /
          (a_ker / (16 * 10 ^ 8) / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) := by
      have h := div_le_div_of_nonneg_right hHs (by norm_num : (0 : ℝ) ≤ 2)
      exact h.trans (le_of_eq (by ring))
    have hsq := pow_le_pow_left₀
      (div_nonneg (div_nonneg hI0 hκ.le) (by norm_num : (0 : ℝ) ≤ 2)) hhalf 2
    have hrr : 0 ≤ r / (r - 1) := div_nonneg hr0 (by linarith)
    have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (classicalThirdConst_nonneg L a_ker))
      (by positivity : (0 : ℝ) ≤ r ^ 2 + 2)) hrr
    refine (add_le_add hA hB).trans (le_of_eq ?_)
    unfold linkCurveSecondConst
    ring

end

end Aperanton.FramesAndMovesOfACurveOfCoarseFieldsThatMovesTheLinksOfTheInnermostShell4D
