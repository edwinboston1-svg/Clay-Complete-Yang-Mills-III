/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RegionalChartPotentialAndItsDilationDefectAtAnExactFrameAsSumsOfTerms4D
import Aperanton.CurveOfExactFramesWithMovesOfTheFirstOrderFromACurveOfCoarseFieldsAtOneLink4D
import Aperanton.ConstantsOfAStepOfACurveOfFramesAndTheirScalingInTheStep4D
import Aperanton.SupremumOfTheDefectAtAFrameOfTheClassicalChainAndTheThreeFamiliesOfAStencil4D

/-!
# The local step data of the chart potentials of SU(2) along a curve of exact frames

Namespace
`Aperanton.LocalStepDataOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

A curve of exact frames `FrameCurve` (root 2205) of a punctured ring group for SU(2); the
regional chart potential at the sharpness `a_ker β` and the coupling `β` and its centred
dilation defect, as sums of the terms `potTerm`, `defTerm` (root 2203); the bounds of the terms
over one, two and three frames (roots 2168, 2173, 2186, 2194, 2196); the constants of a step
`stepGP`, …, `stepML` (root 2208); `LocalStepData` (root 2164) through
`localStepData_of_frame_terms` (root 2200).

## What it proves

1. Scalar steps (`abs_mul_sub_le`, `abs_lin_sub_le`, `abs_neg_mul_second_le`,
   `abs_sub_mul_second_le`); `bracketT_zero`, `linkActDefect_zero`, `defTerm_zero` (the terms
   of the defect vanish at the centre of the chart); `shellWeight`, `sum_shellWeight_le`;
   `frameField`, `frameValue` (the background field and the carrier values of a frame of a
   curve); `frameCurve_pairMean`, `frameCurve_frame` (at a frame of a `FrameCurve` the pair
   means at the active coarse links are at least one and the linear parts sum to zero at
   every regional chart vector).
2. THE TERMS OVER THE FRAMES OF A MOVE: `plaq_pot_move`, `plaq_def_move` (every group),
   `su2_link_pot_move`, `su2_link_def_move` (SU(2)): the changes of the terms of the potential
   and of the defect at a plaquette and at a coarse link, for a move whose gauges are
   `τ (b θ)`, `τ ^ 2 (b₂ θ)`, with the constants of a step times `τ θ` and `τ ^ 2 θ`.
3. `su2_potential_step_of_frameCurve`: THE POTENTIAL SIDE OF A STEP. At a base point `s` and a
   step `τ` of a `FrameCurve`: the three identities of the potential at `s`, `s + τ`, `s - τ`
   with the terms `potTerm`, the constant `frameConst` and minus the Jacobian sum; the shells,
   the continuity and the locality of the changes of the terms; their Lipschitz constants
   `τ (Lu ϑ ^ shell)`, `τ ^ 2 (Lu₂ ϑ ^ shell)` and suprema `τ (bu ϑ ^ shell)`. It holds no
   statement on the function whose mean is taken: every family of terms of a function at the
   three frames can be joined to it by `localStepData_of_frame_terms`.
4. `su2_defect_step_of_frameCurve`: THE SIDE OF THE DILATION DEFECT: the terms `defTerm` at the
   three frames, their identities with `famDefect`, their Lipschitz constant `Lg`, the changes
   with the weights `stepDP`, `stepDL` and the second differences with `stepMP`, `stepML`.
5. `su2_localStepData_of_frameCurve`: THE LOCAL STEP DATA OF SU(2) ALONG A CURVE OF EXACT
   FRAMES, for the chart potentials at the coupling `μ ^ 2 κ` and their centred dilation
   defects at the dials `κ`, `μ ^ 2 κ`, with constants `Lg`, `Lu`, `Lu₂`, `bu`, `Lδ`, `m₂` that
   dominate the constants of a step.

## The fields it works towards

The local step data in the hypothesis of `lawInTheDial_of_localStepData` (root 2195), at every
dial and every dilation above one; through it `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

Sections 1 and 2 (plaquettes): every compact connected simple group. The coarse links and the
three assembled statements: SU(2), every pair of lattices with `Nf = 2 Nc`, every punctured
ring group, every curve of exact frames, every base point and step inside the curve.
-/

set_option autoImplicit false

namespace Aperanton.LocalStepDataOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D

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

/-! ## Section 1. Scalar steps -/

theorem abs_mul_sub_le {β A A' K : ℝ} (hβ : 0 < β) (h : |A - A'| ≤ K) :
    |β * A - β * A'| ≤ β * K := by
  rw [← mul_sub, abs_mul, abs_of_pos hβ]
  exact mul_le_mul_of_nonneg_left h hβ.le

theorem abs_lin_sub_le {β A A' B B' KA KB : ℝ} (hβ : 0 < β) (hA : |A - A'| ≤ KA)
    (hB : |B - B'| ≤ KB) : |β * A - B - (β * A' - B')| ≤ β * KA + KB := by
  have e : β * A - B - (β * A' - B') = β * (A - A') - (B - B') := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos hβ]
  exact add_le_add (mul_le_mul_of_nonneg_left hA hβ.le) hB

theorem abs_neg_mul_second_le {κ A B C K : ℝ} (hκ : 0 < κ) (h : |A + B - 2 * C| ≤ K) :
    |-κ * A + -κ * B - 2 * (-κ * C)| ≤ κ * K := by
  have e : -κ * A + -κ * B - 2 * (-κ * C) = -κ * (A + B - 2 * C) := by ring
  rw [e, abs_mul, abs_neg, abs_of_pos hκ]
  exact mul_le_mul_of_nonneg_left h hκ.le

theorem abs_sub_mul_second_le {κ B₁ B₂ B₀ E₁ E₂ E₀ KB KE : ℝ} (hκ : 0 < κ)
    (hB : |B₁ + B₂ - 2 * B₀| ≤ KB) (hE : |E₁ + E₂ - 2 * E₀| ≤ KE) :
    |B₁ - κ * E₁ + (B₂ - κ * E₂) - 2 * (B₀ - κ * E₀)| ≤ KB + κ * KE := by
  have e : B₁ - κ * E₁ + (B₂ - κ * E₂) - 2 * (B₀ - κ * E₀) =
      (B₁ + B₂ - 2 * B₀) - κ * (E₁ + E₂ - 2 * E₀) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos hκ]
  exact add_le_add hB (mul_le_mul_of_nonneg_left hE hκ.le)

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. The terms of the defect at the centre, the weights of the shells, the frames -/

theorem bracketT_zero (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V : Link4D Nf → carrierRange L) (a μ : ℝ)
    (ℓ : Link4D Nc) : bracketT L Nc Nf V a μ ℓ 0 = 0 := by
  unfold bracketT normBracket
  rw [smul_zero, ofReal_zero_chart, map_zero, Complex.zero_re]
  ring

theorem linkActDefect_zero (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (v : carrierRange L) (μ : ℝ) : linkActDefect L Nc Nf V a ℓ v μ 0 = 0 := by
  have h0 : linkActLinear L Nc Nf V a ℓ v 0 = 0 := by
    rw [← re_fderiv_linkActHol_zero, ofReal_zero_chart, map_zero, Complex.zero_re]
  unfold linkActDefect
  rw [smul_zero, h0]
  ring

/-- **The terms of the defect vanish at the centre of the chart.** -/
theorem defTerm_zero (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (a_ker κ μ : ℝ) (V₀ : Link4D Nf → carrierRange L)
    (v : Link4D Nc → carrierRange L) (q : Plaquette4D Nf ⊕ (Link4D Nc ⊕ NonTreeLink4D Nc Nf)) :
    defTerm L hNf Λ a_ker κ μ V₀ v q 0 = 0 := by
  rcases q with p | ℓ | w
  · change -κ * plaqDefectTerm L Nc Nf V₀ p μ (embedRegChartVec L hNf Λ 0) = 0
    rw [embedRegChartVec_zero, plaqDefectTerm_zero, mul_zero]
  · change bracketT L Nc Nf V₀ (a_ker * κ) μ ℓ (embedRegChartVec L hNf Λ 0) -
      κ * linkActDefect L Nc Nf V₀ a_ker ℓ (v ℓ) μ (embedRegChartVec L hNf Λ 0) = 0
    rw [embedRegChartVec_zero, bracketT_zero, linkActDefect_zero, mul_zero, sub_zero]
  · change jacTerm L Nc Nf μ (nonTreeIndexEquiv Nc Nf w) (embedRegChartVec L hNf Λ 0) = 0
    rw [embedRegChartVec_zero, jacTerm_zero]

/-- The weights of the terms of the defect over the shells: a constant times `ϑ ^ shell` at a
    plaquette and at a coarse link, zero at a non-tree link. -/
def shellWeight {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in : ℕ) (ϑ cP cL : ℝ) :
    Plaquette4D Nf ⊕ (Link4D Nc ⊕ NonTreeLink4D Nc Nf) → ℝ :=
  Sum.elim (fun p ↦ cP * ϑ ^ plaqShell hNf z₀ r_in p)
    (Sum.elim (fun ℓ ↦ cL * ϑ ^ linkShell z₀ r_in ℓ) (fun _ ↦ 0))

/-- **The sum of the weights over the index set of the defect holds no size of the region.** -/
theorem sum_shellWeight_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) {ϑ cP cL : ℝ} (hcP : 0 ≤ cP) (hcL : 0 ≤ cL) (hϑ0 : 0 ≤ ϑ)
    (hϑ1 : ϑ < 1) :
    ∑ q ∈ defIndex hNf z₀ r_in M H, shellWeight hNf z₀ r_in ϑ cP cL q ≤
      cP * (96 * (2 * (r_in : ℝ) + 3) ^ 4) * shellConst 4 ϑ +
        cL * (4 * (2 * (r_in : ℝ) + 3) ^ 4) * shellConst 4 ϑ := by
  have e : ∑ q ∈ defIndex hNf z₀ r_in M H, shellWeight hNf z₀ r_in ϑ cP cL q =
      (∑ p ∈ ringPlaquettes hNf z₀ r_in M, cP * ϑ ^ plaqShell hNf z₀ r_in p) +
        ((∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H),
            cL * ϑ ^ linkShell z₀ r_in ℓ) +
          ∑ _w ∈ ringNonTree hNf z₀ r_in M, (0 : ℝ)) := by
    unfold defIndex shellWeight
    rw [Finset.sum_disjSum, Finset.sum_disjSum]
    rfl
  have h1 : ∑ p ∈ ringPlaquettes hNf z₀ r_in M, cP * ϑ ^ plaqShell hNf z₀ r_in p ≤
      cP * (96 * (2 * (r_in : ℝ) + 3) ^ 4) * shellConst 4 ϑ :=
    sum_shell_weights_le (ringPlaquettes hNf z₀ r_in M) (plaqShell hNf z₀ r_in)
      (fun p ↦ cP * ϑ ^ plaqShell hNf z₀ r_in p) hcP (by positivity) hϑ0 hϑ1
      (fun p _ ↦ le_rfl) (fun k ↦ card_ringPlaquettes_shell_le hNf z₀ r_in M k)
  have h2 : ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H),
        cL * ϑ ^ linkShell z₀ r_in ℓ ≤
      cL * (4 * (2 * (r_in : ℝ) + 3) ^ 4) * shellConst 4 ϑ :=
    sum_shell_weights_le (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H))
      (linkShell z₀ r_in) (fun ℓ ↦ cL * ϑ ^ linkShell z₀ r_in ℓ) hcL (by positivity) hϑ0 hϑ1
      (fun ℓ _ ↦ le_rfl) (fun k ↦ card_activeLinks_shell_le z₀ r_in M k H)
  rw [e, Finset.sum_const_zero, add_zero]
  exact add_le_add h1 h2

/-- The background field of the frame at `s` of a curve of backgrounds. -/
def frameField (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (Bg : ℝ → NonTreeIn4D Nc Nf hNf Λ → G)
    (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (s : ℝ) : Link4D Nf → carrierRange L :=
  nonTreeBgToGroupField L (patchNonTree hNf Λ (Bg s) W_out)

/-- The carrier values of the coarse field at `s` of a curve of coarse fields. -/
def frameValue (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    (Vc : ℝ → Link4D Nc → G) (s : ℝ) : Link4D Nc → carrierRange L :=
  fun ℓ ↦ carrierOnto L (Vc s ℓ)

/-- At a frame of a curve of exact frames the pair means of the background at the active
    coarse links are at least one. -/
theorem frameCurve_pairMean (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    {a_ker t rp ra ϑ bP bL e₁ b₂P b₂L e₂ : ℝ}
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
    (Vc : ℝ → Link4D Nc → G)
    (hF : FrameCurve L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂)
    (hra0 : 0 ≤ ra) (hra : ra ≤ 1 / 4) {s : ℝ} (hs : |s| ≤ t) :
    ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H),
      1 ≤ pathPairMean (matrixPlaq L) (nonTreeBgToGroupField L
        (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H) (Bg s) W_out)) ℓ :=
  fun ℓ hℓ ↦ one_le_pathPairMean_of_aligned L _ ℓ (carrierOnto L (Vc s ℓ)) hra0 hra
    (hF.aligned s hs ℓ hℓ)

/-- At a frame of a curve of exact frames the linear parts of the plaquette terms, of the link
    actions and of `2 a_ker` times the radii sum to zero at every regional chart vector. -/
theorem frameCurve_frame (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    {a_ker t rp ra ϑ bP bL e₁ b₂P b₂L e₂ : ℝ}
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
    (Vc : ℝ → Link4D Nc → G)
    (hF : FrameCurve L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂)
    (hra0 : 0 ≤ ra) (hra : ra ≤ 1 / 4) {s : ℝ} (hs : |s| ≤ t)
    (x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) :
    (∑ p : Plaquette4D Nf, plaqLinear L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
            (Bg s) W_out)) p
          (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) +
        (∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H), linkActLinear L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
            (Bg s) W_out)) a_ker ℓ
          (carrierOnto L (Vc s ℓ))
          (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) -
        2 * a_ker * (∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H),
          (fderiv ℂ (radHol L Nc Nf (nonTreeBgToGroupField L
            (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H) (Bg s) W_out)) ℓ) 0
            (fun i ↦ ((embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x i : ℝ) :
              ℂ))).re) = 0 :=
  frame_regional_of_isLocalMin L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg s) W_out
    (Vc s) (frameCurve_pairMean L hNf z₀ r_in M H Bg W_out Vc hF hra0 hra hs)
    (isLocalMin_classicalChart_of_classicalChain L hNf z₀ r_in M H a_ker (Bg s) W_out (Vc s)
      (hF.locmin s hs)) x

/-! ## Section 3. The plaquette terms over the frames of a move -/

/-- **THE PLAQUETTE TERM OF THE POTENTIAL OVER THE FRAMES OF A MOVE.** For fields `Vp`, `Vm`
    that are the chart fields of `V` at chart vectors `dp`, `dm` whose plaquette gauges at
    `p` are at most `τ (bP θ)`, with a sum of at most `τ ^ 2 (b₂P θ)`:
    the changes of `β plaqTaylor2` are Lipschitz with `τ (Lu θ)` and at most `τ (bu θ)` on the
    box, the second difference is Lipschitz with `τ ^ 2 (Lu₂ θ)`. -/
theorem plaq_pot_move (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V Vp Vm : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    {β τ θ bP b₂P Rr r Lu Lu₂ bu : ℝ} (dp dm : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hVp : Vp = blockFibreGroupField L Nc Nf V dp)
    (hVm : Vm = blockFibreGroupField L Nc Nf V dm)
    (hβ : 0 < β) (hτ : 0 < τ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hbP : 0 < bP) (hb₂P : 0 < b₂P)
    (hsm1 : 16 * (τ * bP) ≤ 1) (hsm2 : 8 * (τ ^ 2 * b₂P) ≤ 1)
    (hp : plaqGauge L Nc Nf p (fun i ↦ ((dp i : ℝ) : ℂ)) ≤ τ * (bP * θ))
    (hm : plaqGauge L Nc Nf p (fun i ↦ ((dm i : ℝ) : ℂ)) ≤ τ * (bP * θ))
    (h2 : plaqGauge L Nc Nf p (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ τ ^ 2 * (b₂P * θ))
    (hRr : 2 ≤ Rr) (hr : 0 < r)
    (hbox : Rr * (20 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4)
    (hLu : stepUP (plaqDblBound L) β bP Rr r ≤ Lu)
    (hLu₂ : stepU2P (plaqDblBound L) β bP b₂P Rr r ≤ Lu₂)
    (hbu : stepBP (plaqDblBound L) β bP Rr ≤ bu) :
    LipOnBox (regBlockFibreDim L hNf Λ) r
        (fun x ↦ β * plaqTaylor2 L Nc Nf Vp p
            (embedRegChartVec L hNf Λ x) -
          β * plaqTaylor2 L Nc Nf V p (embedRegChartVec L hNf Λ x)) (τ * (Lu * θ)) ∧
      LipOnBox (regBlockFibreDim L hNf Λ) r
        (fun x ↦ β * plaqTaylor2 L Nc Nf Vm p
            (embedRegChartVec L hNf Λ x) -
          β * plaqTaylor2 L Nc Nf V p (embedRegChartVec L hNf Λ x)) (τ * (Lu * θ)) ∧
      LipOnBox (regBlockFibreDim L hNf Λ) r
        (fun x ↦ β * plaqTaylor2 L Nc Nf Vp p
            (embedRegChartVec L hNf Λ x) +
          β * plaqTaylor2 L Nc Nf Vm p
            (embedRegChartVec L hNf Λ x) -
          2 * (β * plaqTaylor2 L Nc Nf V p (embedRegChartVec L hNf Λ x)))
        (τ ^ 2 * (Lu₂ * θ)) ∧
      (∀ x : Fin (regBlockFibreDim L hNf Λ) → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
        |β * plaqTaylor2 L Nc Nf Vp p
            (embedRegChartVec L hNf Λ x) -
          β * plaqTaylor2 L Nc Nf V p (embedRegChartVec L hNf Λ x)| ≤ τ * (bu * θ)) ∧
      ∀ x : Fin (regBlockFibreDim L hNf Λ) → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
        |β * plaqTaylor2 L Nc Nf Vm p
            (embedRegChartVec L hNf Λ x) -
          β * plaqTaylor2 L Nc Nf V p (embedRegChartVec L hNf Λ x)| ≤ τ * (bu * θ) := by
  subst hVp hVm
  have hθτ : τ * (bP * θ) ≤ τ * bP :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hbP.le hθ1) hτ.le
  have hθτ2 : τ ^ 2 * (b₂P * θ) ≤ τ ^ 2 * b₂P :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hb₂P.le hθ1) (sq_nonneg τ)
  have ha : 0 < τ * (bP * θ) := mul_pos hτ (mul_pos hbP hθ0)
  have ha₂ : 0 < τ ^ 2 * (b₂P * θ) := mul_pos (pow_pos hτ 2) (mul_pos hb₂P hθ0)
  have ha16 : 16 * (τ * (bP * θ)) ≤ 1 := by linarith only [hθτ, hsm1]
  have ha8 : 8 * (τ * (bP * θ)) ≤ 1 := by linarith only [ha16, ha]
  have ha₂8 : 8 * (τ ^ 2 * (b₂P * θ)) ≤ 1 := by linarith only [hθτ2, hsm2]
  have hRr0 : 0 ≤ Rr := by linarith only [hRr]
  have hm0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr.le
  have hbox4 : Rr * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hm0]) hRr0).trans hbox
  have hPd := plaqDblBound_nonneg L
  have h1 := lipOnBox_plaqTaylor2_moved_sub_embed L hNf Λ V p ha ha8 dp hp hRr hr hbox
  have h1m := lipOnBox_plaqTaylor2_moved_sub_embed L hNf Λ V p ha ha8 dm hm hRr hr hbox
  have h3 := lipOnBox_plaqTaylor2_moved_add_sub_two_embed L hNf Λ V p ha ha16 ha₂ ha₂8 dp dm
    hp hm h2 hRr hr hbox
  have hc1 : |β| * (2 * (8 * plaqDblBound L * (τ * (bP * θ))) / Rr ^ 2 / (2 * r)) ≤
      τ * (Lu * θ) := by
    rw [abs_of_pos hβ, stepUP_scale]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLu hθ0.le) hτ.le
  have hc3 : |β| * (2 * (8 * plaqDblBound L * (τ ^ 2 * (b₂P * θ)) +
      256 * plaqDblBound L * (τ * (bP * θ)) ^ 2) / Rr ^ 2 / (2 * r)) ≤ τ ^ 2 * (Lu₂ * θ) := by
    rw [abs_of_pos hβ]
    exact (stepU2P_scale_le hPd hβ.le hr.le hθ0.le hθ1).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLu₂ hθ0.le) (sq_nonneg τ))
  have hsup : ∀ (dv : Fin (blockFibreDim L Nc Nf) → ℝ),
      plaqGauge L Nc Nf p (fun i ↦ ((dv i : ℝ) : ℂ)) ≤ τ * (bP * θ) →
      ∀ x : Fin (regBlockFibreDim L hNf Λ) → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
        |β * plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V dv) p
            (embedRegChartVec L hNf Λ x) -
          β * plaqTaylor2 L Nc Nf V p (embedRegChartVec L hNf Λ x)| ≤ τ * (bu * θ) := by
    intro dv hdv x hx
    have h := abs_plaqTaylor2_moved_sub_embed_le L hNf Λ V p ha ha8 dv hdv hRr hr.le hbox4 x
      hx
    refine (abs_mul_sub_le hβ h).trans ?_
    rw [stepBP_scale]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbu hθ0.le) hτ.le
  refine ⟨?_, ?_, ?_, hsup dp hp, hsup dm hm⟩
  · exact LipOnBox.congr_on_box (LipOnBox.mono (LipOnBox.const_mul h1 β) hc1)
      (fun x _ ↦ (mul_sub β _ _).symm)
  · exact LipOnBox.congr_on_box (LipOnBox.mono (LipOnBox.const_mul h1m β) hc1)
      (fun x _ ↦ (mul_sub β _ _).symm)
  · exact LipOnBox.congr_on_box (LipOnBox.mono (LipOnBox.const_mul h3 β) hc3)
      (fun x _ ↦ by ring)

/-- **THE PLAQUETTE TERM OF THE DEFECT OVER THE FRAMES OF A MOVE.** For fields `Vp`, `Vm`
    that are the chart fields of `V` at chart vectors `dp`, `dm` as above: the term
    `-κ plaqDefectTerm` is Lipschitz with `Lg` at one frame; its changes between two frames
    are Lipschitz with `τ (stepDP θ)`, and its second difference over three frames is at most
    `τ ^ 2 (stepMP θ)` on the box. -/
theorem plaq_def_move (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V Vp Vm : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    {κ μ μ₀ τ θ bP b₂P Rr r Lg : ℝ} (dp dm : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hVp : Vp = blockFibreGroupField L Nc Nf V dp)
    (hVm : Vm = blockFibreGroupField L Nc Nf V dm)
    (hκ : 0 < κ) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hτ : 0 < τ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hbP : 0 < bP) (hb₂P : 0 < b₂P) (hsm1 : 16 * (τ * bP) ≤ 1)
    (hsm2 : 8 * (τ ^ 2 * b₂P) ≤ 1)
    (hp : plaqGauge L Nc Nf p (fun i ↦ ((dp i : ℝ) : ℂ)) ≤ τ * (bP * θ))
    (hm : plaqGauge L Nc Nf p (fun i ↦ ((dm i : ℝ) : ℂ)) ≤ τ * (bP * θ))
    (h2 : plaqGauge L Nc Nf p (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ τ ^ 2 * (b₂P * θ))
    (hRr : 4 * μ₀ ≤ Rr) (hr : 0 < r)
    (hbox : Rr * (20 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4)
    (hLg : stepGP (traceNorm L.repDim *
      (2 ^ 4 * ‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖)) κ μ μ₀ Rr r ≤ Lg) :
    LipOnBox (regBlockFibreDim L hNf Λ) r
        (fun x ↦ -κ * plaqDefectTerm L Nc Nf V p μ (embedRegChartVec L hNf Λ x)) Lg ∧
      LipOnBox (regBlockFibreDim L hNf Λ) r
        (fun x ↦ -κ * plaqDefectTerm L Nc Nf Vp p μ
            (embedRegChartVec L hNf Λ x) -
          -κ * plaqDefectTerm L Nc Nf V p μ (embedRegChartVec L hNf Λ x))
        (τ * (stepDP (plaqDblBound L) κ μ μ₀ bP Rr r * θ)) ∧
      LipOnBox (regBlockFibreDim L hNf Λ) r
        (fun x ↦ -κ * plaqDefectTerm L Nc Nf Vm p μ
            (embedRegChartVec L hNf Λ x) -
          -κ * plaqDefectTerm L Nc Nf V p μ (embedRegChartVec L hNf Λ x))
        (τ * (stepDP (plaqDblBound L) κ μ μ₀ bP Rr r * θ)) ∧
      ∀ x : Fin (regBlockFibreDim L hNf Λ) → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
        |-κ * plaqDefectTerm L Nc Nf Vp p μ
            (embedRegChartVec L hNf Λ x) +
          -κ * plaqDefectTerm L Nc Nf Vm p μ
            (embedRegChartVec L hNf Λ x) -
          2 * (-κ * plaqDefectTerm L Nc Nf V p μ (embedRegChartVec L hNf Λ x))| ≤
          τ ^ 2 * (stepMP (plaqDblBound L) κ μ μ₀ bP b₂P Rr * θ) := by
  subst hVp hVm
  have hμ₀1 : 1 ≤ μ₀ := hμ.trans hμ₀
  have hRr0 : 0 ≤ Rr := by linarith only [hRr, hμ₀1]
  have hθτ : τ * (bP * θ) ≤ τ * bP :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hbP.le hθ1) hτ.le
  have hθτ2 : τ ^ 2 * (b₂P * θ) ≤ τ ^ 2 * b₂P :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hb₂P.le hθ1) (sq_nonneg τ)
  have ha : 0 < τ * (bP * θ) := mul_pos hτ (mul_pos hbP hθ0)
  have ha₂ : 0 < τ ^ 2 * (b₂P * θ) := mul_pos (pow_pos hτ 2) (mul_pos hb₂P hθ0)
  have ha16 : 16 * (τ * (bP * θ)) ≤ 1 := by linarith only [hθτ, hsm1]
  have ha8 : 8 * (τ * (bP * θ)) ≤ 1 := by linarith only [ha16, ha]
  have ha₂8 : 8 * (τ ^ 2 * (b₂P * θ)) ≤ 1 := by linarith only [hθτ2, hsm2]
  have hm0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr.le
  have hbox4 : Rr * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hm0]) hRr0).trans hbox
  have hbox5 : Rr * (5 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 2 := by
    have h := (mul_le_mul_of_nonneg_left
      (show 5 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) ≤
        20 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) by linarith only [hm0]) hRr0).trans hbox
    linarith only [h]
  have hPd := plaqDblBound_nonneg L
  have h4 := lipOnBox_plaqDefectTerm_embed L hNf Λ V p hμ hμ₀ hRr hr hbox5
  have h5 := lipOnBox_plaqDefectTerm_moved_sub_embed L hNf Λ V p ha ha8 dp hp hμ hμ₀ hRr hr
    hbox
  have h5m := lipOnBox_plaqDefectTerm_moved_sub_embed L hNf Λ V p ha ha8 dm hm hμ hμ₀ hRr hr
    hbox
  have hc4 : |-κ| * ((μ - 1) * (2 * (traceNorm L.repDim *
      (2 ^ 4 * ‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖)) * μ₀ ^ 2 / Rr ^ 3) /
        (2 * r)) ≤ Lg := by
    rw [abs_neg, abs_of_pos hκ]
    exact hLg
  have hc5 : |-κ| * ((μ - 1) * (2 * (8 * plaqDblBound L * (τ * (bP * θ))) * μ₀ ^ 2 /
      Rr ^ 3) / (2 * r)) ≤ τ * (stepDP (plaqDblBound L) κ μ μ₀ bP Rr r * θ) := by
    rw [abs_neg, abs_of_pos hκ, stepDP_scale]
  refine ⟨LipOnBox.mono (LipOnBox.const_mul h4 (-κ)) hc4, ?_, ?_, ?_⟩
  · exact LipOnBox.congr_on_box (LipOnBox.mono (LipOnBox.const_mul h5 (-κ)) hc5)
      (fun x _ ↦ (mul_sub (-κ) _ _).symm)
  · exact LipOnBox.congr_on_box (LipOnBox.mono (LipOnBox.const_mul h5m (-κ)) hc5)
      (fun x _ ↦ (mul_sub (-κ) _ _).symm)
  · intro x hx
    have h6 := abs_plaqDefectTerm_moved_add_sub_two_embed_le L hNf Λ V p ha ha16 ha₂ ha₂8 dp
      dm hp hm h2 hμ hμ₀ hRr hr.le hbox4 x hx
    exact (abs_neg_mul_second_le hκ h6).trans
      (stepMP_scale_le hPd hκ.le hμ hRr0 hθ0.le hθ1)

end General

/-! ## Section 4. SU(2): the terms of a coarse link over the frames of a move -/

section SU2

local notation "su2L" => su2IsCompactConnectedSimpleLieGroup
local notation "su2d" => su2IsCompactConnectedSimpleLieGroup.repDim

variable {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]

theorem radDblBound_nonneg (d : ℕ) : 0 ≤ radDblBound d := by
  unfold radDblBound
  exact Real.sqrt_nonneg _

theorem logRadDblBound_nonneg (d : ℕ) : 0 ≤ logRadDblBound d := by
  unfold logRadDblBound
  positivity

/-- **THE TERM OF A COARSE LINK OF THE POTENTIAL OF SU(2) OVER THE FRAMES OF A MOVE.** For
    fields `Vp`, `Vm` that are the chart fields of `V` at chart vectors `dp`, `dm`
    whose masked link gauges at `ℓ` are at most `τ (bL θ)`, with a sum of at most
    `τ ^ 2 (b₂L θ)`, whose link gauge is at most `τ bL`, and carrier values that move by at
    most `τ (e₁ θ)`, with a second difference of at most `τ ^ 2 (e₂ θ)`: the changes of
    `β linkActT2 - normT2` are Lipschitz with `τ (Lu θ)` and at most `τ (bu θ)` on the box, the
    second difference is Lipschitz with `τ ^ 2 (Lu₂ θ)`. -/
theorem su2_link_pot_move (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V Vp Vm : Link4D Nf → carrierRange su2L) (ℓ : Link4D Nc) (v0 vp vm : carrierRange su2L)
    {a_ker β τ θ bL b₂L e₁ e₂ Rr r Lu Lu₂ bu : ℝ}
    (dp dm : Fin (blockFibreDim su2L Nc Nf) → ℝ)
    (hVp : Vp = blockFibreGroupField su2L Nc Nf V dp)
    (hVm : Vm = blockFibreGroupField su2L Nc Nf V dm)
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) V ℓ)
    (hbgp : 1 ≤ pathPairMean (matrixPlaq su2L) Vp ℓ)
    (hbgm : 1 ≤ pathPairMean (matrixPlaq su2L) Vm ℓ)
    (hβ : 0 < β) (haβ : 1 ≤ a_ker * β) (hτ : 0 < τ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hbL : 0 < bL) (hb₂L : 0 < b₂L) (he₁ : 0 ≤ e₁)
    (hsm3 : 8 * (τ * bL) ≤ radBallDbl su2d) (hsm4 : 4 * (τ ^ 2 * b₂L) ≤ radBallDbl su2d)
    (hmp : linkGauge su2L Nc Nf
      (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) dp i : ℝ) : ℂ)) ≤ τ * (bL * θ))
    (hmm : linkGauge su2L Nc Nf
      (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) dm i : ℝ) : ℂ)) ≤ τ * (bL * θ))
    (hm2 : linkGauge su2L Nc Nf
      (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) (dp + dm) i : ℝ) : ℂ)) ≤
        τ ^ 2 * (b₂L * θ))
    (hfp : linkGauge su2L Nc Nf (fun i ↦ ((dp i : ℝ) : ℂ)) ≤ τ * bL)
    (hfm : linkGauge su2L Nc Nf (fun i ↦ ((dm i : ℝ) : ℂ)) ≤ τ * bL)
    (hvp : ‖(vp.1.1 : Matrix (Fin su2d) (Fin su2d) ℂ) - v0.1.1‖ ≤ τ * (e₁ * θ))
    (hvm : ‖(vm.1.1 : Matrix (Fin su2d) (Fin su2d) ℂ) - v0.1.1‖ ≤ τ * (e₁ * θ))
    (hv2 : ‖((vp.1.1 : Matrix (Fin su2d) (Fin su2d) ℂ) - v0.1.1) + (vm.1.1 - v0.1.1)‖ ≤
      τ ^ 2 * (e₂ * θ))
    (hRr : 2 ≤ Rr) (hr : 0 < r)
    (hbox : Rr * (5 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ radBallDbl su2d / 2)
    (hLu : stepUL (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
      (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) β (a_ker * β) bL e₁ Rr r ≤ Lu)
    (hLu₂ : stepU2L (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
      (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) β (a_ker * β) bL b₂L e₁ e₂ Rr r ≤
        Lu₂)
    (hbu : stepBL (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
      (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) β (a_ker * β) bL e₁ Rr ≤ bu) :
    LipOnBox (regBlockFibreDim su2L hNf Λ) r
        (fun x ↦ β * linkActT2 su2L Nc Nf Vp a_ker ℓ vp
              (embedRegChartVec su2L hNf Λ x) -
            normT2 su2L Nc Nf Vp (a_ker * β) ℓ
              (embedRegChartVec su2L hNf Λ x) -
          (β * linkActT2 su2L Nc Nf V a_ker ℓ v0 (embedRegChartVec su2L hNf Λ x) -
            normT2 su2L Nc Nf V (a_ker * β) ℓ (embedRegChartVec su2L hNf Λ x)))
        (τ * (Lu * θ)) ∧
      LipOnBox (regBlockFibreDim su2L hNf Λ) r
        (fun x ↦ β * linkActT2 su2L Nc Nf Vm a_ker ℓ vm
              (embedRegChartVec su2L hNf Λ x) -
            normT2 su2L Nc Nf Vm (a_ker * β) ℓ
              (embedRegChartVec su2L hNf Λ x) -
          (β * linkActT2 su2L Nc Nf V a_ker ℓ v0 (embedRegChartVec su2L hNf Λ x) -
            normT2 su2L Nc Nf V (a_ker * β) ℓ (embedRegChartVec su2L hNf Λ x)))
        (τ * (Lu * θ)) ∧
      LipOnBox (regBlockFibreDim su2L hNf Λ) r
        (fun x ↦ β * linkActT2 su2L Nc Nf Vp a_ker ℓ vp
              (embedRegChartVec su2L hNf Λ x) -
            normT2 su2L Nc Nf Vp (a_ker * β) ℓ
              (embedRegChartVec su2L hNf Λ x) +
          (β * linkActT2 su2L Nc Nf Vm a_ker ℓ vm
              (embedRegChartVec su2L hNf Λ x) -
            normT2 su2L Nc Nf Vm (a_ker * β) ℓ
              (embedRegChartVec su2L hNf Λ x)) -
          2 * (β * linkActT2 su2L Nc Nf V a_ker ℓ v0 (embedRegChartVec su2L hNf Λ x) -
            normT2 su2L Nc Nf V (a_ker * β) ℓ (embedRegChartVec su2L hNf Λ x)))
        (τ ^ 2 * (Lu₂ * θ)) ∧
      (∀ x : Fin (regBlockFibreDim su2L hNf Λ) → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
        |β * linkActT2 su2L Nc Nf Vp a_ker ℓ vp
              (embedRegChartVec su2L hNf Λ x) -
            normT2 su2L Nc Nf Vp (a_ker * β) ℓ
              (embedRegChartVec su2L hNf Λ x) -
          (β * linkActT2 su2L Nc Nf V a_ker ℓ v0 (embedRegChartVec su2L hNf Λ x) -
            normT2 su2L Nc Nf V (a_ker * β) ℓ (embedRegChartVec su2L hNf Λ x))| ≤
          τ * (bu * θ)) ∧
      ∀ x : Fin (regBlockFibreDim su2L hNf Λ) → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
        |β * linkActT2 su2L Nc Nf Vm a_ker ℓ vm
              (embedRegChartVec su2L hNf Λ x) -
            normT2 su2L Nc Nf Vm (a_ker * β) ℓ
              (embedRegChartVec su2L hNf Λ x) -
          (β * linkActT2 su2L Nc Nf V a_ker ℓ v0 (embedRegChartVec su2L hNf Λ x) -
            normT2 su2L Nc Nf V (a_ker * β) ℓ (embedRegChartVec su2L hNf Λ x))| ≤
          τ * (bu * θ) := by
  subst hVp hVm
  have hr0e : radBallDbl su2d = 1 / 4032 := radBallDbl_su2
  have hM0 := radDblBound_nonneg su2d
  have hMl0 := logRadDblBound_nonneg su2d
  have hr00 : 0 ≤ radBallDbl su2d := by
    rw [hr0e]
    norm_num
  have hLb0 := linkActBound_nonneg su2L a_ker
  have hpd0 := pathDblBound_nonneg su2L
  have haβ0 : 0 ≤ a_ker * β := by linarith only [haβ]
  have hθτ : τ * (bL * θ) ≤ τ * bL :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hbL.le hθ1) hτ.le
  have hθτ2 : τ ^ 2 * (b₂L * θ) ≤ τ ^ 2 * b₂L :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hb₂L.le hθ1) (sq_nonneg τ)
  have ham : 0 < τ * (bL * θ) := mul_pos hτ (mul_pos hbL hθ0)
  have ha₂ : 0 < τ ^ 2 * (b₂L * θ) := mul_pos (pow_pos hτ 2) (mul_pos hb₂L hθ0)
  have hτb : 0 < τ * bL := mul_pos hτ hbL
  have ham8r : 8 * (τ * (bL * θ)) ≤ radBallDbl su2d := by linarith only [hθτ, hsm3]
  have ham4r : 4 * (τ * (bL * θ)) ≤ radBallDbl su2d := by linarith only [ham8r, ham]
  have ham16 : 16 * (τ * (bL * θ)) ≤ 1 := by
    have h := ham8r
    rw [hr0e] at h
    linarith only [h]
  have ham8 : 8 * (τ * (bL * θ)) ≤ 1 := by linarith only [ham16, ham]
  have ha₂4 : 4 * (τ ^ 2 * (b₂L * θ)) ≤ radBallDbl su2d := by linarith only [hθτ2, hsm4]
  have ha₂8 : 8 * (τ ^ 2 * (b₂L * θ)) ≤ 1 := by
    have h := ha₂4
    rw [hr0e] at h
    linarith only [h]
  have hfp' : linkGauge su2L Nc Nf (fun i ↦ ((dp i : ℝ) : ℂ)) ≤ radBallDbl su2d / 2 := by
    linarith only [hfp, hsm3, hτb]
  have hfm' : linkGauge su2L Nc Nf (fun i ↦ ((dm i : ℝ) : ℂ)) ≤ radBallDbl su2d / 2 := by
    linarith only [hfm, hsm3, hτb]
  have hbg' : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V 0) ℓ := by
    rw [blockFibreGroupField_zero su2L hNf]
    exact hbg
  have hbgp' : 1 ≤ pathPairMean (matrixPlaq su2L)
      (blockFibreGroupField su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dp) 0) ℓ := by
    rw [blockFibreGroupField_zero su2L hNf]
    exact hbgp
  have hbgm' : 1 ≤ pathPairMean (matrixPlaq su2L)
      (blockFibreGroupField su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dm) 0) ℓ := by
    rw [blockFibreGroupField_zero su2L hNf]
    exact hbgm
  have hRr0 : 0 ≤ Rr := by linarith only [hRr]
  have hm0 : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr.le
  have hb5q : Rr * (5 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ 1 / 4 := by
    have h := hbox
    rw [hr0e] at h
    linarith only [h]
  have hb1r : Rr * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ radBallDbl su2d / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hm0]) hRr0).trans hbox
  have hb1q : Rr * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ 1 / 4 := by
    have h := hb1r
    rw [hr0e] at h
    linarith only [h]
  have hA := lipOnBox_linkActT2_frame_sub_embed su2L hNf Λ V a_ker ℓ vp v0 ham ham8 dp hmp hvp
    hr hRr hb5q
  have hAm := lipOnBox_linkActT2_frame_sub_embed su2L hNf Λ V a_ker ℓ vm v0 ham ham8 dm hmm
    hvm hr hRr hb5q
  have hN := su2_lipOnBox_normT2_frame_sub_embed hNf Λ V ℓ hbg' dp hbgp' haβ ham ham4r hfp'
    hmp hr hRr hbox
  have hNm := su2_lipOnBox_normT2_frame_sub_embed hNf Λ V ℓ hbg' dm hbgm' haβ ham ham4r hfm'
    hmm hr hRr hbox
  have hA3 := lipOnBox_linkActT2_frame_add_sub_two_embed su2L hNf Λ V a_ker ℓ vp vm v0 ham
    ham16 ha₂ ha₂8 dp dm hmp hmm hm2 hvp hvm hv2 hr hRr hb5q
  have hN3 := su2_lipOnBox_normT2_frame_add_sub_two_embed hNf Λ V ℓ hbg' dp dm hbgp' hbgm' haβ
    ham ham8r ha₂ ha₂4 hfp' hfm' hmp hmm hm2 hr hRr hbox
  have hc : |β| * ((2 * (8 * linkActBound su2L a_ker * (τ * (bL * θ))) / Rr ^ 2 +
        2 * (|a_ker| * (pathDblBound su2L * (τ * (e₁ * θ)))) / Rr ^ 2) / (2 * r)) +
      normFrameLip (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d) (a_ker * β)
        (τ * (bL * θ)) Rr r ≤ τ * (Lu * θ) := by
    rw [abs_of_pos hβ, stepUL_scale]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLu hθ0.le) hτ.le
  have hc3 : |β| * ((2 * (8 * linkActBound su2L a_ker * (τ ^ 2 * (b₂L * θ)) +
          256 * linkActBound su2L a_ker * (τ * (bL * θ)) ^ 2) / Rr ^ 2 +
        2 * (2 * (8 * (|a_ker| * (pathDblBound su2L * (τ * (e₁ * θ)))) * (τ * (bL * θ))) /
          Rr ^ 2) +
        2 * (|a_ker| * (pathDblBound su2L * (τ ^ 2 * (e₂ * θ)))) / Rr ^ 2) / (2 * r)) +
      normSecondLip (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d) (a_ker * β)
        (τ * (bL * θ)) (τ ^ 2 * (b₂L * θ)) Rr r ≤ τ ^ 2 * (Lu₂ * θ) := by
    rw [abs_of_pos hβ]
    exact (stepU2L_scale_le hM0 hMl0 hr00 hLb0 (abs_nonneg a_ker) hpd0 hβ.le haβ0 hbL.le he₁
      hr.le hθ0.le hθ1).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLu₂ hθ0.le) (sq_nonneg τ))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact LipOnBox.congr_on_box
      (LipOnBox.mono (LipOnBox.sub (LipOnBox.const_mul hA β) hN) hc) (fun x _ ↦ by ring)
  · exact LipOnBox.congr_on_box
      (LipOnBox.mono (LipOnBox.sub (LipOnBox.const_mul hAm β) hNm) hc) (fun x _ ↦ by ring)
  · exact LipOnBox.congr_on_box
      (LipOnBox.mono (LipOnBox.sub (LipOnBox.const_mul hA3 β) hN3) hc3) (fun x _ ↦ by ring)
  · intro x hx
    have hA2 := abs_linkActT2_frame_sub_embed_le su2L hNf Λ V a_ker ℓ vp v0 ham ham8 dp hmp
      hvp hr.le hRr hb1q x hx
    have hN2 := su2_abs_normT2_frame_sub_embed_le hNf Λ V ℓ hbg' dp hbgp' haβ ham ham4r hfp'
      hmp hr.le hRr hb1r x hx
    refine (abs_lin_sub_le hβ hA2 hN2).trans ?_
    rw [stepBL_scale]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbu hθ0.le) hτ.le
  · intro x hx
    have hA2 := abs_linkActT2_frame_sub_embed_le su2L hNf Λ V a_ker ℓ vm v0 ham ham8 dm hmm
      hvm hr.le hRr hb1q x hx
    have hN2 := su2_abs_normT2_frame_sub_embed_le hNf Λ V ℓ hbg' dm hbgm' haβ ham ham4r hfm'
      hmm hr.le hRr hb1r x hx
    refine (abs_lin_sub_le hβ hA2 hN2).trans ?_
    rw [stepBL_scale]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbu hθ0.le) hτ.le

/-- **THE TERM OF A COARSE LINK OF THE DEFECT OF SU(2) OVER THE FRAMES OF A MOVE.** For
    fields `Vp`, `Vm` that are the chart fields of `V` at `dp`, `dm` as above: the term
    `bracketT - κ linkActDefect` is Lipschitz with `Lg` at one frame; its changes between two
    frames are Lipschitz with `τ (stepDL θ)`, and its second difference over three frames is
    at most `τ ^ 2 (stepML θ)` on the box. -/
theorem su2_link_def_move (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V Vp Vm : Link4D Nf → carrierRange su2L) (ℓ : Link4D Nc) (v0 vp vm : carrierRange su2L)
    {a_ker κ μ μ₀ τ θ bL b₂L e₁ e₂ Rr r Lg : ℝ}
    (dp dm : Fin (blockFibreDim su2L Nc Nf) → ℝ)
    (hVp : Vp = blockFibreGroupField su2L Nc Nf V dp)
    (hVm : Vm = blockFibreGroupField su2L Nc Nf V dm)
    (hbg : 1 ≤ pathPairMean (matrixPlaq su2L) V ℓ)
    (hbgp : 1 ≤ pathPairMean (matrixPlaq su2L) Vp ℓ)
    (hbgm : 1 ≤ pathPairMean (matrixPlaq su2L) Vm ℓ)
    (hκ : 0 < κ) (haκ : 1 ≤ a_ker * κ) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hτ : 0 < τ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hbL : 0 < bL) (hb₂L : 0 < b₂L) (he₁ : 0 ≤ e₁)
    (hsm3 : 8 * (τ * bL) ≤ radBallDbl su2d) (hsm4 : 4 * (τ ^ 2 * b₂L) ≤ radBallDbl su2d)
    (hmp : linkGauge su2L Nc Nf
      (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) dp i : ℝ) : ℂ)) ≤ τ * (bL * θ))
    (hmm : linkGauge su2L Nc Nf
      (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) dm i : ℝ) : ℂ)) ≤ τ * (bL * θ))
    (hm2 : linkGauge su2L Nc Nf
      (fun i ↦ ((maskChart su2L Nc Nf (TwoBlock hNf ℓ) (dp + dm) i : ℝ) : ℂ)) ≤
        τ ^ 2 * (b₂L * θ))
    (hfp : linkGauge su2L Nc Nf (fun i ↦ ((dp i : ℝ) : ℂ)) ≤ τ * bL)
    (hfm : linkGauge su2L Nc Nf (fun i ↦ ((dm i : ℝ) : ℂ)) ≤ τ * bL)
    (hvp : ‖(vp.1.1 : Matrix (Fin su2d) (Fin su2d) ℂ) - v0.1.1‖ ≤ τ * (e₁ * θ))
    (hvm : ‖(vm.1.1 : Matrix (Fin su2d) (Fin su2d) ℂ) - v0.1.1‖ ≤ τ * (e₁ * θ))
    (hv2 : ‖((vp.1.1 : Matrix (Fin su2d) (Fin su2d) ℂ) - v0.1.1) + (vm.1.1 - v0.1.1)‖ ≤
      τ ^ 2 * (e₂ * θ))
    (hRr : 4 * μ₀ ≤ Rr) (hr : 0 < r)
    (hbox : Rr * (5 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ radBallDbl su2d / 2)
    (hLg : stepGL (radDblBound su2d) (logRadDblBound su2d) (linkActBound su2L a_ker)
      (a_ker * κ) κ μ μ₀ Rr r ≤ Lg) :
    LipOnBox (regBlockFibreDim su2L hNf Λ) r
        (fun x ↦ bracketT su2L Nc Nf V (a_ker * κ) μ ℓ (embedRegChartVec su2L hNf Λ x) -
          κ * linkActDefect su2L Nc Nf V a_ker ℓ v0 μ (embedRegChartVec su2L hNf Λ x)) Lg ∧
      LipOnBox (regBlockFibreDim su2L hNf Λ) r
        (fun x ↦ bracketT su2L Nc Nf Vp (a_ker * κ) μ ℓ
              (embedRegChartVec su2L hNf Λ x) -
            κ * linkActDefect su2L Nc Nf Vp a_ker ℓ vp μ
              (embedRegChartVec su2L hNf Λ x) -
          (bracketT su2L Nc Nf V (a_ker * κ) μ ℓ (embedRegChartVec su2L hNf Λ x) -
            κ * linkActDefect su2L Nc Nf V a_ker ℓ v0 μ (embedRegChartVec su2L hNf Λ x)))
        (τ * (stepDL (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
          (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) (a_ker * κ) κ μ μ₀ bL e₁ Rr r *
            θ)) ∧
      LipOnBox (regBlockFibreDim su2L hNf Λ) r
        (fun x ↦ bracketT su2L Nc Nf Vm (a_ker * κ) μ ℓ
              (embedRegChartVec su2L hNf Λ x) -
            κ * linkActDefect su2L Nc Nf Vm a_ker ℓ vm μ
              (embedRegChartVec su2L hNf Λ x) -
          (bracketT su2L Nc Nf V (a_ker * κ) μ ℓ (embedRegChartVec su2L hNf Λ x) -
            κ * linkActDefect su2L Nc Nf V a_ker ℓ v0 μ (embedRegChartVec su2L hNf Λ x)))
        (τ * (stepDL (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
          (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) (a_ker * κ) κ μ μ₀ bL e₁ Rr r *
            θ)) ∧
      ∀ x : Fin (regBlockFibreDim su2L hNf Λ) → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
        |bracketT su2L Nc Nf Vp (a_ker * κ) μ ℓ
              (embedRegChartVec su2L hNf Λ x) -
            κ * linkActDefect su2L Nc Nf Vp a_ker ℓ vp μ
              (embedRegChartVec su2L hNf Λ x) +
          (bracketT su2L Nc Nf Vm (a_ker * κ) μ ℓ
              (embedRegChartVec su2L hNf Λ x) -
            κ * linkActDefect su2L Nc Nf Vm a_ker ℓ vm μ
              (embedRegChartVec su2L hNf Λ x)) -
          2 * (bracketT su2L Nc Nf V (a_ker * κ) μ ℓ (embedRegChartVec su2L hNf Λ x) -
            κ * linkActDefect su2L Nc Nf V a_ker ℓ v0 μ (embedRegChartVec su2L hNf Λ x))| ≤
          τ ^ 2 * (stepML (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
            (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) (a_ker * κ) κ μ μ₀ bL b₂L e₁
            e₂ Rr * θ) := by
  subst hVp hVm
  have hr0e : radBallDbl su2d = 1 / 4032 := radBallDbl_su2
  have hM0 := radDblBound_nonneg su2d
  have hMl0 := logRadDblBound_nonneg su2d
  have hr00 : 0 ≤ radBallDbl su2d := by
    rw [hr0e]
    norm_num
  have hLb0 := linkActBound_nonneg su2L a_ker
  have hpd0 := pathDblBound_nonneg su2L
  have haκ0 : 0 ≤ a_ker * κ := by linarith only [haκ]
  have hμ₀1 : 1 ≤ μ₀ := hμ.trans hμ₀
  have hRr0 : 0 ≤ Rr := by linarith only [hRr, hμ₀1]
  have hθτ : τ * (bL * θ) ≤ τ * bL :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hbL.le hθ1) hτ.le
  have hθτ2 : τ ^ 2 * (b₂L * θ) ≤ τ ^ 2 * b₂L :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hb₂L.le hθ1) (sq_nonneg τ)
  have ham : 0 < τ * (bL * θ) := mul_pos hτ (mul_pos hbL hθ0)
  have ha₂ : 0 < τ ^ 2 * (b₂L * θ) := mul_pos (pow_pos hτ 2) (mul_pos hb₂L hθ0)
  have hτb : 0 < τ * bL := mul_pos hτ hbL
  have ham8r : 8 * (τ * (bL * θ)) ≤ radBallDbl su2d := by linarith only [hθτ, hsm3]
  have ham4r : 4 * (τ * (bL * θ)) ≤ radBallDbl su2d := by linarith only [ham8r, ham]
  have ham16 : 16 * (τ * (bL * θ)) ≤ 1 := by
    have h := ham8r
    rw [hr0e] at h
    linarith only [h]
  have ham8 : 8 * (τ * (bL * θ)) ≤ 1 := by linarith only [ham16, ham]
  have ha₂4 : 4 * (τ ^ 2 * (b₂L * θ)) ≤ radBallDbl su2d := by linarith only [hθτ2, hsm4]
  have ha₂8 : 8 * (τ ^ 2 * (b₂L * θ)) ≤ 1 := by
    have h := ha₂4
    rw [hr0e] at h
    linarith only [h]
  have hfp' : linkGauge su2L Nc Nf (fun i ↦ ((dp i : ℝ) : ℂ)) ≤ radBallDbl su2d / 2 := by
    linarith only [hfp, hsm3, hτb]
  have hfm' : linkGauge su2L Nc Nf (fun i ↦ ((dm i : ℝ) : ℂ)) ≤ radBallDbl su2d / 2 := by
    linarith only [hfm, hsm3, hτb]
  have hbg' : 1 ≤ pathPairMean (matrixPlaq su2L) (blockFibreGroupField su2L Nc Nf V 0) ℓ := by
    rw [blockFibreGroupField_zero su2L hNf]
    exact hbg
  have hbgp' : 1 ≤ pathPairMean (matrixPlaq su2L)
      (blockFibreGroupField su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dp) 0) ℓ := by
    rw [blockFibreGroupField_zero su2L hNf]
    exact hbgp
  have hbgm' : 1 ≤ pathPairMean (matrixPlaq su2L)
      (blockFibreGroupField su2L Nc Nf (blockFibreGroupField su2L Nc Nf V dm) 0) ℓ := by
    rw [blockFibreGroupField_zero su2L hNf]
    exact hbgm
  have hm0 : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr.le
  have hb5q : Rr * (5 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ 1 / 4 := by
    have h := hbox
    rw [hr0e] at h
    linarith only [h]
  have hb5h : Rr * (5 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ 1 / 2 := by
    linarith only [hb5q]
  have hb1r : Rr * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ radBallDbl su2d / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hm0]) hRr0).trans hbox
  have hb1q : Rr * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ 1 / 4 := by
    have h := hb1r
    rw [hr0e] at h
    linarith only [h]
  have hN4 := su2_lipOnBox_bracketT_embed hNf Λ V ℓ hbg' haκ hμ hμ₀ hRr hr hbox
  have hA4 := lipOnBox_linkActDefect_embed su2L hNf Λ V a_ker ℓ v0 hμ hμ₀ hRr hr hb5h
  have hN5 := su2_lipOnBox_bracketT_frame_sub_embed hNf Λ V ℓ hbg' dp hbgp' haκ ham ham4r hfp'
    hmp hμ hμ₀ hRr hr hbox
  have hN5m := su2_lipOnBox_bracketT_frame_sub_embed hNf Λ V ℓ hbg' dm hbgm' haκ ham ham4r
    hfm' hmm hμ hμ₀ hRr hr hbox
  have hA5 := lipOnBox_linkActDefect_frame_sub_embed su2L hNf Λ V a_ker ℓ vp v0 ham ham8 dp
    hmp hvp hμ hμ₀ hRr hr hb5q
  have hA5m := lipOnBox_linkActDefect_frame_sub_embed su2L hNf Λ V a_ker ℓ vm v0 ham ham8 dm
    hmm hvm hμ hμ₀ hRr hr hb5q
  have hc4 : (μ - 1) * bracketLip (radDblBound su2d) (logRadDblBound su2d) (a_ker * κ) μ₀ Rr
        r +
      |κ| * ((μ - 1) * (2 * linkActBound su2L a_ker * μ₀ ^ 2 / Rr ^ 3) / (2 * r)) ≤ Lg := by
    rw [abs_of_pos hκ]
    exact hLg
  have hc5 : (μ - 1) * bracketFrameLip (radDblBound su2d) (logRadDblBound su2d)
        (radBallDbl su2d) (a_ker * κ) (τ * (bL * θ)) μ₀ Rr r +
      |κ| * (((μ - 1) * (2 * (8 * linkActBound su2L a_ker * (τ * (bL * θ))) * μ₀ ^ 2 /
          Rr ^ 3) +
        (μ - 1) * (2 * (|a_ker| * (pathDblBound su2L * (τ * (e₁ * θ)))) * μ₀ ^ 2 / Rr ^ 3)) /
          (2 * r)) ≤
      τ * (stepDL (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
        (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) (a_ker * κ) κ μ μ₀ bL e₁ Rr r *
          θ) := by
    rw [abs_of_pos hκ, stepDL_scale]
  refine ⟨LipOnBox.mono (LipOnBox.sub hN4 (LipOnBox.const_mul hA4 κ)) hc4, ?_, ?_, ?_⟩
  · exact LipOnBox.congr_on_box
      (LipOnBox.mono (LipOnBox.sub hN5 (LipOnBox.const_mul hA5 κ)) hc5) (fun x _ ↦ by ring)
  · exact LipOnBox.congr_on_box
      (LipOnBox.mono (LipOnBox.sub hN5m (LipOnBox.const_mul hA5m κ)) hc5) (fun x _ ↦ by ring)
  · intro x hx
    have hN6 := su2_abs_bracketT_frame_add_sub_two_embed_le hNf Λ V ℓ hbg' dp dm hbgp' hbgm'
      haκ ham ham8r ha₂ ha₂4 hfp' hfm' hmp hmm hm2 hμ hμ₀ hRr hr.le hb1r x hx
    have hA6 := abs_linkActDefect_frame_add_sub_two_embed_le su2L hNf Λ V a_ker ℓ vp vm v0 ham
      ham16 ha₂ ha₂8 dp dm hmp hmm hm2 hvp hvm hv2 hμ hμ₀ hRr hr.le hb1q x hx
    exact (abs_sub_mul_second_le hκ hN6 hA6).trans
      (stepML_scale_le hM0 hMl0 hr00 hLb0 (abs_nonneg a_ker) hpd0 haκ0 hκ.le hμ hμ₀1 hbL.le
        he₁ hRr0 hθ0.le hθ1)

/-! ## Section 5. The two sides of a step of a curve of exact frames, and the local step
data -/

set_option maxHeartbeats 800000 in
-- The statement joins the three identities of the regional potential with the bounds of its
-- terms at every index; the elaboration at the three frames exceeds the default limit.
/-- **THE POTENTIAL SIDE OF A STEP OF A CURVE OF EXACT FRAMES OF SU(2).** At a base point `s`
    and a step `τ > 0` with `|s| + τ ≤ t`: the regional chart potentials at `s`, `s + τ`,
    `s - τ` are minus the sums of their terms `potTerm`, plus the constants `frameConst`,
    minus the Jacobian sum; the shells of the terms are at most `M`, the terms are continuous
    and their changes read the shells of their index; the changes are Lipschitz with
    `τ (Lu ϑ ^ shell)` and at most `τ (bu ϑ ^ shell)` on the box, the second differences
    Lipschitz with `τ ^ 2 (Lu₂ ϑ ^ shell)`. -/
theorem su2_potential_step_of_frameCurve (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    {a_ker β r Rr t rp ra ϑ bP bL e₁ b₂P b₂L e₂ Lu Lu₂ bu s τ : ℝ}
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (Vc : ℝ → Link4D Nc → SU2Group)
    (hF : FrameCurve su2L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂)
    (hβ : 0 < β) (haβ : 1 ≤ a_ker * β) (hr : 0 < r) (hRr : 2 ≤ Rr)
    (hbox : Rr * (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ radBallDbl su2d / 2)
    (hra0 : 0 ≤ ra) (hra : ra ≤ 1 / 4) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (hbP : 0 < bP) (hbL : 0 < bL) (hb₂P : 0 < b₂P) (hb₂L : 0 < b₂L) (he₁ : 0 ≤ e₁)
    (hsm1 : 16 * (t * bP) ≤ 1) (hsm2 : 8 * (t ^ 2 * b₂P) ≤ 1)
    (hsm3 : 8 * (t * bL) ≤ radBallDbl su2d) (hsm4 : 4 * (t ^ 2 * b₂L) ≤ radBallDbl su2d)
    (hτ : 0 < τ) (hsτ : |s| + τ ≤ t)
    (hu1 : stepUP (plaqDblBound su2L) β bP Rr r ≤ Lu)
    (hu2 : stepUL (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
      (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) β (a_ker * β) bL e₁ Rr r ≤ Lu)
    (hb1 : stepBP (plaqDblBound su2L) β bP Rr ≤ bu)
    (hb2 : stepBL (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
      (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) β (a_ker * β) bL e₁ Rr ≤ bu)
    (hv1 : stepU2P (plaqDblBound su2L) β bP b₂P Rr r ≤ Lu₂)
    (hv2 : stepU2L (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
      (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) β (a_ker * β) bL b₂L e₁ e₂ Rr r ≤
        Lu₂) :
    (∀ x, regStapledChartNegLogDensity su2L hNf (puncturedAnnulus4D z₀ r_in M H) (a_ker * β) β
        (Bg s) W_out (Vc s) x =
      -(∑ q ∈ potIndex hNf z₀ r_in M H,
          potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s)
            (frameValue su2L Vc s) q x) +
        frameConst su2L Nc Nf (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H)) a_ker β
          (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s)
          (frameValue su2L Vc s) +
        -haarJacobianChartSum su2L Nc Nf
          (embedRegChartVec su2L hNf (puncturedAnnulus4D z₀ r_in M H) x)) ∧
    (∀ x, regStapledChartNegLogDensity su2L hNf (puncturedAnnulus4D z₀ r_in M H) (a_ker * β) β
        (Bg (s + τ)) W_out (Vc (s + τ)) x =
      -(∑ q ∈ potIndex hNf z₀ r_in M H,
          potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s + τ))
            (frameValue su2L Vc (s + τ)) q x) +
        frameConst su2L Nc Nf (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H)) a_ker β
          (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s + τ))
          (frameValue su2L Vc (s + τ)) +
        -haarJacobianChartSum su2L Nc Nf
          (embedRegChartVec su2L hNf (puncturedAnnulus4D z₀ r_in M H) x)) ∧
    (∀ x, regStapledChartNegLogDensity su2L hNf (puncturedAnnulus4D z₀ r_in M H) (a_ker * β) β
        (Bg (s - τ)) W_out (Vc (s - τ)) x =
      -(∑ q ∈ potIndex hNf z₀ r_in M H,
          potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s - τ))
            (frameValue su2L Vc (s - τ)) q x) +
        frameConst su2L Nc Nf (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H)) a_ker β
          (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s - τ))
          (frameValue su2L Vc (s - τ)) +
        -haarJacobianChartSum su2L Nc Nf
          (embedRegChartVec su2L hNf (puncturedAnnulus4D z₀ r_in M H) x)) ∧
    (∀ q ∈ potIndex hNf z₀ r_in M H, potShell hNf z₀ r_in q ≤ M ∧
      Continuous (potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
        (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s)
        (frameValue su2L Vc s) q) ∧
      Continuous (potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
        (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s + τ))
        (frameValue su2L Vc (s + τ)) q) ∧
      Continuous (potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
        (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s - τ))
        (frameValue su2L Vc (s - τ)) q) ∧
      ReadsShells su2L hNf z₀ r_in M H (potShell hNf z₀ r_in q) (potShell hNf z₀ r_in q + 2)
        (fun x ↦ potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s + τ))
            (frameValue su2L Vc (s + τ)) q x -
          potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s)
            (frameValue su2L Vc s) q x) ∧
      ReadsShells su2L hNf z₀ r_in M H (potShell hNf z₀ r_in q) (potShell hNf z₀ r_in q + 2)
        (fun x ↦ potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s - τ))
            (frameValue su2L Vc (s - τ)) q x -
          potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s)
            (frameValue su2L Vc s) q x)) ∧
    ∀ q ∈ potIndex hNf z₀ r_in M H,
      LipOnBox (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) r
        (fun x ↦ potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s + τ))
            (frameValue su2L Vc (s + τ)) q x -
          potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s)
            (frameValue su2L Vc s) q x) (τ * (Lu * ϑ ^ potShell hNf z₀ r_in q)) ∧
      LipOnBox (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) r
        (fun x ↦ potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s - τ))
            (frameValue su2L Vc (s - τ)) q x -
          potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s)
            (frameValue su2L Vc s) q x) (τ * (Lu * ϑ ^ potShell hNf z₀ r_in q)) ∧
      LipOnBox (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) r
        (fun x ↦ potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s + τ))
            (frameValue su2L Vc (s + τ)) q x +
          potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s - τ))
            (frameValue su2L Vc (s - τ)) q x -
          2 * potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s)
            (frameValue su2L Vc s) q x) (τ ^ 2 * (Lu₂ * ϑ ^ potShell hNf z₀ r_in q)) ∧
      (∀ x : Fin (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r) r) →
        |potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s + τ))
            (frameValue su2L Vc (s + τ)) q x -
          potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s)
            (frameValue su2L Vc s) q x| ≤ τ * (bu * ϑ ^ potShell hNf z₀ r_in q)) ∧
      ∀ x : Fin (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r) r) →
        |potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s - τ))
            (frameValue su2L Vc (s - τ)) q x -
          potTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s)
            (frameValue su2L Vc s) q x| ≤ τ * (bu * ϑ ^ potShell hNf z₀ r_in q) := by
  obtain ⟨dp, dm, eVp, eVm, hPp, hPm, hP2, hLp, hLm, hL2, hfp, hfm, hvp, hvm, hv2'⟩ :=
    hF.moves s τ hτ hsτ
  have hr0e : radBallDbl su2d = 1 / 4032 := radBallDbl_su2
  have hs0 : |s| ≤ t := by linarith only [hsτ, hτ]
  have hsp : |s + τ| ≤ t := (abs_add_le s τ).trans (by rw [abs_of_pos hτ]; exact hsτ)
  have hsm : |s - τ| ≤ t := (abs_sub s τ).trans (by rw [abs_of_pos hτ]; exact hsτ)
  have hτt : τ ≤ t := by linarith only [hsτ, abs_nonneg s]
  have hτ2 : τ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hτ.le hτt 2
  have h1τ : 16 * (τ * bP) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hτt hbP.le
    linarith only [h, hsm1]
  have h2τ : 8 * (τ ^ 2 * b₂P) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hτ2 hb₂P.le
    linarith only [h, hsm2]
  have h3τ : 8 * (τ * bL) ≤ radBallDbl su2d := by
    have h := mul_le_mul_of_nonneg_right hτt hbL.le
    linarith only [h, hsm3]
  have h4τ : 4 * (τ ^ 2 * b₂L) ≤ radBallDbl su2d := by
    have h := mul_le_mul_of_nonneg_right hτ2 hb₂L.le
    linarith only [h, hsm4]
  have hRr0 : 0 ≤ Rr := by linarith only [hRr]
  have hm0 : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr.le
  have hb20q : Rr * (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ 1 / 4 := by
    have h := hbox
    rw [hr0e] at h
    linarith only [h]
  have hb5r : Rr * (5 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ radBallDbl su2d / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hm0]) hRr0).trans hbox
  have hbg0 := frameCurve_pairMean su2L hNf z₀ r_in M H Bg W_out Vc hF hra0 hra hs0
  have hbgp := frameCurve_pairMean su2L hNf z₀ r_in M H Bg W_out Vc hF hra0 hra hsp
  have hbgm := frameCurve_pairMean su2L hNf z₀ r_in M H Bg W_out Vc hF hra0 hra hsm
  unfold frameField frameValue
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · exact regPotential_eq_sum_potTerm su2L hNf z₀ r_in M H a_ker β (Bg s) W_out (Vc s) x
      (frameCurve_frame su2L hNf z₀ r_in M H Bg W_out Vc hF hra0 hra hs0 x)
  · exact regPotential_eq_sum_potTerm su2L hNf z₀ r_in M H a_ker β (Bg (s + τ)) W_out
      (Vc (s + τ)) x (frameCurve_frame su2L hNf z₀ r_in M H Bg W_out Vc hF hra0 hra hsp x)
  · exact regPotential_eq_sum_potTerm su2L hNf z₀ r_in M H a_ker β (Bg (s - τ)) W_out
      (Vc (s - τ)) x (frameCurve_frame su2L hNf z₀ r_in M H Bg W_out Vc hF hra0 hra hsm x)
  · have f0 := potTerm_facts su2L hNf z₀ r_in M H a_ker β
      (nonTreeBgToGroupField su2L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
        (Bg s) W_out)) (fun ℓ ↦ carrierOnto su2L (Vc s ℓ))
      (fun ℓ hℓ ↦ by
        rw [blockFibreGroupField_zero su2L hNf]
        exact hbg0 ℓ hℓ) q hq
    have fp := potTerm_facts su2L hNf z₀ r_in M H a_ker β
      (nonTreeBgToGroupField su2L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
        (Bg (s + τ)) W_out)) (fun ℓ ↦ carrierOnto su2L (Vc (s + τ) ℓ))
      (fun ℓ hℓ ↦ by
        rw [blockFibreGroupField_zero su2L hNf]
        exact hbgp ℓ hℓ) q hq
    have fm := potTerm_facts su2L hNf z₀ r_in M H a_ker β
      (nonTreeBgToGroupField su2L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
        (Bg (s - τ)) W_out)) (fun ℓ ↦ carrierOnto su2L (Vc (s - τ) ℓ))
      (fun ℓ hℓ ↦ by
        rw [blockFibreGroupField_zero su2L hNf]
        exact hbgm ℓ hℓ) q hq
    exact ⟨f0.1, f0.2.1, fp.2.1, fm.2.1,
      readsShells_sub su2L hNf z₀ r_in M H fp.2.2 f0.2.2,
      readsShells_sub su2L hNf z₀ r_in M H fm.2.2 f0.2.2⟩
  · unfold potIndex at hq
    rcases q with p | ℓ
    · exact plaq_pot_move su2L hNf (puncturedAnnulus4D z₀ r_in M H) _ _ _ p dp dm eVp eVm hβ
        hτ (pow_pos hϑ0 _) (pow_le_one₀ hϑ0.le hϑ1) hbP hb₂P h1τ h2τ (hPp p) (hPm p) (hP2 p)
        hRr hr hb20q hu1 hv1 hb1
    · have hℓ := Finset.inr_mem_disjSum.mp hq
      exact su2_link_pot_move hNf (puncturedAnnulus4D z₀ r_in M H) _ _ _ ℓ
        (carrierOnto su2L (Vc s ℓ)) (carrierOnto su2L (Vc (s + τ) ℓ))
        (carrierOnto su2L (Vc (s - τ) ℓ)) dp dm eVp eVm (hbg0 ℓ hℓ) (hbgp ℓ hℓ) (hbgm ℓ hℓ)
        hβ haβ hτ (pow_pos hϑ0 _) (pow_le_one₀ hϑ0.le hϑ1) hbL hb₂L he₁ h3τ h4τ (hLp ℓ)
        (hLm ℓ) (hL2 ℓ) hfp hfm (hvp ℓ) (hvm ℓ) (hv2' ℓ) hRr hr hb5r hu2 hv2 hb2

set_option maxHeartbeats 800000 in
-- The statement joins the three identities of the defect with the bounds of its terms at
-- every index; the elaboration at the three frames exceeds the default limit.
/-- **THE SIDE OF THE DILATION DEFECT OF A STEP OF A CURVE OF EXACT FRAMES OF SU(2).** At a base
    point `s` and a step `τ > 0` with `|s| + τ ≤ t`: the terms `defTerm` of the frame at `s`
    are a family of local terms, Lipschitz with `Lg`; the centred dilation defects at `s`,
    `s + τ`, `s - τ` are the sums of their terms; the terms at `s ± τ` are continuous; the
    changes of the terms are Lipschitz with `τ` times the weights of `stepDP`, `stepDL`, and
    the second differences are at most `τ ^ 2` times the weights of `stepMP`, `stepML` on the
    box. -/
theorem su2_defect_step_of_frameCurve (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    {a_ker κ μ μ₀ r Rr t rp ra ϑ bP bL e₁ b₂P b₂L e₂ Lg s τ : ℝ}
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (Vc : ℝ → Link4D Nc → SU2Group)
    (hF : FrameCurve su2L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂)
    (hκ : 0 < κ) (haκ : 1 ≤ a_ker * κ) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hr : 0 < r)
    (hRr : 4 * μ₀ ≤ Rr)
    (hbox : Rr * (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ radBallDbl su2d / 2)
    (hra0 : 0 ≤ ra) (hra : ra ≤ 1 / 4) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (hbP : 0 < bP) (hbL : 0 < bL) (hb₂P : 0 < b₂P) (hb₂L : 0 < b₂L) (he₁ : 0 ≤ e₁)
    (hsm1 : 16 * (t * bP) ≤ 1) (hsm2 : 8 * (t ^ 2 * b₂P) ≤ 1)
    (hsm3 : 8 * (t * bL) ≤ radBallDbl su2d) (hsm4 : 4 * (t ^ 2 * b₂L) ≤ radBallDbl su2d)
    (hτ : 0 < τ) (hsτ : |s| + τ ≤ t)
    (hg1 : stepGP (traceNorm su2d * (2 ^ 4 * ‖(1 : Matrix (Fin su2d) (Fin su2d) ℂ)‖)) κ μ μ₀
      Rr r ≤ Lg)
    (hg2 : stepGL (radDblBound su2d) (logRadDblBound su2d) (linkActBound su2L a_ker)
      (a_ker * κ) κ μ μ₀ Rr r ≤ Lg)
    (hg3 : stepGJ (jacFormConst (carrierRange su2L) (isClosed_carrierRange su2L))
      (Real.sqrt (blockFibreLieDim su2L : ℝ)) μ μ₀ r ≤ Lg) :
    ShellTerms su2L hNf z₀ r_in M H 2 (defIndex hNf z₀ r_in M H) (defShell hNf z₀ r_in)
        (defTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ
          (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s)
          (frameValue su2L Vc s)) (164 * (2 * (r_in : ℝ) + 3) ^ 4) 4 ∧
    (∀ x, famDefect (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker (Bg s)
        W_out (Vc s)) κ μ x =
      ∑ q ∈ defIndex hNf z₀ r_in M H,
        defTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ
          (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s)
          (frameValue su2L Vc s) q x) ∧
    (∀ x, famDefect (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
        (Bg (s + τ)) W_out (Vc (s + τ))) κ μ x =
      ∑ q ∈ defIndex hNf z₀ r_in M H,
        defTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ
          (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s + τ))
          (frameValue su2L Vc (s + τ)) q x) ∧
    (∀ x, famDefect (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
        (Bg (s - τ)) W_out (Vc (s - τ))) κ μ x =
      ∑ q ∈ defIndex hNf z₀ r_in M H,
        defTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ
          (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s - τ))
          (frameValue su2L Vc (s - τ)) q x) ∧
    (∀ q ∈ defIndex hNf z₀ r_in M H,
      Continuous (defTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ
        (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s + τ))
        (frameValue su2L Vc (s + τ)) q) ∧
      Continuous (defTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ
        (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s - τ))
        (frameValue su2L Vc (s - τ)) q)) ∧
    ∀ q ∈ defIndex hNf z₀ r_in M H,
      LipOnBox (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) r
        (defTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ
          (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s)
          (frameValue su2L Vc s) q) Lg ∧
      LipOnBox (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) r
        (fun x ↦ defTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s + τ))
            (frameValue su2L Vc (s + τ)) q x -
          defTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s)
            (frameValue su2L Vc s) q x)
        (τ * shellWeight hNf z₀ r_in ϑ (stepDP (plaqDblBound su2L) κ μ μ₀ bP Rr r)
          (stepDL (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
            (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) (a_ker * κ) κ μ μ₀ bL e₁ Rr
            r) q) ∧
      LipOnBox (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) r
        (fun x ↦ defTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s - τ))
            (frameValue su2L Vc (s - τ)) q x -
          defTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s)
            (frameValue su2L Vc s) q x)
        (τ * shellWeight hNf z₀ r_in ϑ (stepDP (plaqDblBound su2L) κ μ μ₀ bP Rr r)
          (stepDL (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
            (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) (a_ker * κ) κ μ μ₀ bL e₁ Rr
            r) q) ∧
      ∀ x : Fin (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r) r) →
        |defTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s + τ))
            (frameValue su2L Vc (s + τ)) q x +
          defTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out (s - τ))
            (frameValue su2L Vc (s - τ)) q x -
          2 * defTerm su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ
            (frameField su2L hNf (puncturedAnnulus4D z₀ r_in M H) Bg W_out s)
            (frameValue su2L Vc s) q x| ≤
          τ ^ 2 * shellWeight hNf z₀ r_in ϑ (stepMP (plaqDblBound su2L) κ μ μ₀ bP b₂P Rr)
            (stepML (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
              (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) (a_ker * κ) κ μ μ₀ bL b₂L
              e₁ e₂ Rr) q := by
  obtain ⟨dp, dm, eVp, eVm, hPp, hPm, hP2, hLp, hLm, hL2, hfp, hfm, hvp, hvm, hv2'⟩ :=
    hF.moves s τ hτ hsτ
  have hr0e : radBallDbl su2d = 1 / 4032 := radBallDbl_su2
  have hμ₀1 : 1 ≤ μ₀ := hμ.trans hμ₀
  have hs0 : |s| ≤ t := by linarith only [hsτ, hτ]
  have hsp : |s + τ| ≤ t := (abs_add_le s τ).trans (by rw [abs_of_pos hτ]; exact hsτ)
  have hsm : |s - τ| ≤ t := (abs_sub s τ).trans (by rw [abs_of_pos hτ]; exact hsτ)
  have hτt : τ ≤ t := by linarith only [hsτ, abs_nonneg s]
  have hτ2 : τ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hτ.le hτt 2
  have h1τ : 16 * (τ * bP) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hτt hbP.le
    linarith only [h, hsm1]
  have h2τ : 8 * (τ ^ 2 * b₂P) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hτ2 hb₂P.le
    linarith only [h, hsm2]
  have h3τ : 8 * (τ * bL) ≤ radBallDbl su2d := by
    have h := mul_le_mul_of_nonneg_right hτt hbL.le
    linarith only [h, hsm3]
  have h4τ : 4 * (τ ^ 2 * b₂L) ≤ radBallDbl su2d := by
    have h := mul_le_mul_of_nonneg_right hτ2 hb₂L.le
    linarith only [h, hsm4]
  have hRr0 : 0 ≤ Rr := by linarith only [hRr, hμ₀1]
  have hm0 : 0 ≤ Real.sqrt (blockFibreLieDim su2L : ℝ) * r :=
    mul_nonneg (Real.sqrt_nonneg _) hr.le
  have hb20q : Rr * (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ 1 / 4 := by
    have h := hbox
    rw [hr0e] at h
    linarith only [h]
  have hb5r : Rr * (5 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ radBallDbl su2d / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hm0]) hRr0).trans hbox
  have hjac : (μ₀ + 2) * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤ 1 / 10 := by
    have h1 : (μ₀ + 2) * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤
        Rr * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) :=
      mul_le_mul_of_nonneg_right (by linarith only [hRr, hμ₀1]) hm0
    have h2 : Rr * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r) ≤
        Rr * (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm0]) hRr0
    have h3 : Rr * (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ 1 / 8064 := by
      have h := hbox
      rw [hr0e] at h
      linarith only [h]
    linarith only [h1, h2, h3]
  have hbg0 := frameCurve_pairMean su2L hNf z₀ r_in M H Bg W_out Vc hF hra0 hra hs0
  have hbgp := frameCurve_pairMean su2L hNf z₀ r_in M H Bg W_out Vc hF hra0 hra hsp
  have hbgm := frameCurve_pairMean su2L hNf z₀ r_in M H Bg W_out Vc hF hra0 hra hsm
  have hST := fun (s' : ℝ) (hb : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H),
      1 ≤ pathPairMean (matrixPlaq su2L) (nonTreeBgToGroupField su2L
        (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H) (Bg s') W_out)) ℓ) ↦
    shellTerms_defTerm su2L hNf z₀ r_in M H a_ker κ μ
      (nonTreeBgToGroupField su2L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
        (Bg s') W_out)) (fun ℓ ↦ carrierOnto su2L (Vc s' ℓ))
      (fun ℓ hℓ ↦ by
        rw [blockFibreGroupField_zero su2L hNf]
        exact hb ℓ hℓ)
  unfold frameField frameValue
  refine ⟨hST s hbg0, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_,
    fun q hq ↦ ⟨((hST (s + τ) hbgp).1 q hq).2.1, ((hST (s - τ) hbgm).1 q hq).2.1⟩,
    fun q hq ↦ ?_⟩
  · exact famDefect_eq_sum_defTerm su2L hNf z₀ r_in M H a_ker κ μ (Bg s) W_out (Vc s) x
      (frameCurve_frame su2L hNf z₀ r_in M H Bg W_out Vc hF hra0 hra hs0 x)
  · exact famDefect_eq_sum_defTerm su2L hNf z₀ r_in M H a_ker κ μ (Bg (s + τ)) W_out
      (Vc (s + τ)) x (frameCurve_frame su2L hNf z₀ r_in M H Bg W_out Vc hF hra0 hra hsp x)
  · exact famDefect_eq_sum_defTerm su2L hNf z₀ r_in M H a_ker κ μ (Bg (s - τ)) W_out
      (Vc (s - τ)) x (frameCurve_frame su2L hNf z₀ r_in M H Bg W_out Vc hF hra0 hra hsm x)
  · unfold defIndex at hq
    rcases q with p | ℓ | w
    · exact plaq_def_move su2L hNf (puncturedAnnulus4D z₀ r_in M H) _ _ _ p dp dm eVp eVm hκ hμ
        hμ₀ hτ (pow_pos hϑ0 _) (pow_le_one₀ hϑ0.le hϑ1) hbP hb₂P h1τ h2τ (hPp p) (hPm p)
        (hP2 p) hRr hr hb20q hg1
    · have hℓ := Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq)
      exact su2_link_def_move hNf (puncturedAnnulus4D z₀ r_in M H) _ _ _ ℓ
        (carrierOnto su2L (Vc s ℓ)) (carrierOnto su2L (Vc (s + τ) ℓ))
        (carrierOnto su2L (Vc (s - τ) ℓ)) dp dm eVp eVm (hbg0 ℓ hℓ) (hbgp ℓ hℓ) (hbgm ℓ hℓ)
        hκ haκ hμ hμ₀ hτ (pow_pos hϑ0 _) (pow_le_one₀ hϑ0.le hϑ1) hbL hb₂L he₁ h3τ h4τ
        (hLp ℓ) (hLm ℓ) (hL2 ℓ) hfp hfm (hvp ℓ) (hvm ℓ) (hv2' ℓ) hRr hr hb5r hg2
    · have hz : LipOnBox (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) r
          (fun x ↦ jacTerm su2L Nc Nf μ (nonTreeIndexEquiv Nc Nf w)
              (embedRegChartVec su2L hNf (puncturedAnnulus4D z₀ r_in M H) x) -
            jacTerm su2L Nc Nf μ (nonTreeIndexEquiv Nc Nf w)
              (embedRegChartVec su2L hNf (puncturedAnnulus4D z₀ r_in M H) x)) (τ * 0) :=
        LipOnBox.congr_on_box (lipOnBox_zero_fun (le_of_eq (mul_zero τ).symm))
          (fun x _ ↦ sub_self _)
      have hz2 : ∀ x : Fin (regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ,
          (∀ i, x i ∈ Set.Icc (-r) r) →
          |jacTerm su2L Nc Nf μ (nonTreeIndexEquiv Nc Nf w)
                (embedRegChartVec su2L hNf (puncturedAnnulus4D z₀ r_in M H) x) +
              jacTerm su2L Nc Nf μ (nonTreeIndexEquiv Nc Nf w)
                (embedRegChartVec su2L hNf (puncturedAnnulus4D z₀ r_in M H) x) -
              2 * jacTerm su2L Nc Nf μ (nonTreeIndexEquiv Nc Nf w)
                (embedRegChartVec su2L hNf (puncturedAnnulus4D z₀ r_in M H) x)| ≤ τ ^ 2 * 0 := by
        intro x _
        have e : jacTerm su2L Nc Nf μ (nonTreeIndexEquiv Nc Nf w)
              (embedRegChartVec su2L hNf (puncturedAnnulus4D z₀ r_in M H) x) +
            jacTerm su2L Nc Nf μ (nonTreeIndexEquiv Nc Nf w)
              (embedRegChartVec su2L hNf (puncturedAnnulus4D z₀ r_in M H) x) -
            2 * jacTerm su2L Nc Nf μ (nonTreeIndexEquiv Nc Nf w)
              (embedRegChartVec su2L hNf (puncturedAnnulus4D z₀ r_in M H) x) = 0 := by ring
        rw [e, abs_zero, mul_zero]
      exact ⟨LipOnBox.mono (lipOnBox_jacTerm_embed su2L hNf (puncturedAnnulus4D z₀ r_in M H)
        (nonTreeIndexEquiv Nc Nf w) hμ hμ₀ hr.le hjac) hg3, hz, hz, hz2⟩

set_option maxHeartbeats 800000 in
-- The two sides of the step are joined through `localStepData_of_frame_terms`; the
-- unification of its families with the terms at the three frames exceeds the default limit.
/-- **THE LOCAL STEP DATA OF THE CHART POTENTIALS OF SU(2) ALONG A CURVE OF EXACT FRAMES.** For
    a curve of exact frames with moves of the first order, a dial `κ > 0` with `a_ker κ ≥ 1`,
    a dilation `1 ≤ μ ≤ μ₀`, a box of the radius `r` and a ray parameter `Rr ≥ 4 μ₀` with
    `Rr (20 sqrt m r) ≤ radBallDbl / 2`, a base point `s` and a step `τ > 0` with
    `|s| + τ ≤ t`, and constants `Lg`, `Lu`, `Lu₂`, `bu`, `Lδ`, `m₂` that dominate the
    constants of a step: the regional chart potentials at the coupling `μ ^ 2 κ` and their
    centred dilation defects at the dials `κ`, `μ ^ 2 κ` have the local data of the step. -/
theorem su2_localStepData_of_frameCurve (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
    {a_ker κ μ μ₀ r Rr t rp ra ϑ bP bL e₁ b₂P b₂L e₂ Lg Lu Lu₂ bu Lδ m₂ s τ : ℝ}
    (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → SU2Group)
    (Vc : ℝ → Link4D Nc → SU2Group)
    (hF : FrameCurve su2L hNf z₀ r_in M H a_ker Bg W_out Vc t rp ra ϑ bP bL e₁ b₂P b₂L e₂)
    (hκ : 0 < κ) (haκ : 1 ≤ a_ker * κ) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀)
    (hr : 0 < r) (hRr : 4 * μ₀ ≤ Rr)
    (hbox : Rr * (20 * (Real.sqrt (blockFibreLieDim su2L : ℝ) * r)) ≤ radBallDbl su2d / 2)
    (hra0 : 0 ≤ ra) (hra : ra ≤ 1 / 4) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1)
    (hbP : 0 < bP) (hbL : 0 < bL) (hb₂P : 0 < b₂P) (hb₂L : 0 < b₂L) (he₁ : 0 ≤ e₁)
    (he₂ : 0 ≤ e₂)
    (hsm1 : 16 * (t * bP) ≤ 1) (hsm2 : 8 * (t ^ 2 * b₂P) ≤ 1)
    (hsm3 : 8 * (t * bL) ≤ radBallDbl su2d) (hsm4 : 4 * (t ^ 2 * b₂L) ≤ radBallDbl su2d)
    (hτ : 0 < τ) (hsτ : |s| + τ ≤ t)
    (hg1 : stepGP (traceNorm su2d * (2 ^ 4 * ‖(1 : Matrix (Fin su2d) (Fin su2d) ℂ)‖)) κ μ μ₀
      Rr r ≤ Lg)
    (hg2 : stepGL (radDblBound su2d) (logRadDblBound su2d) (linkActBound su2L a_ker)
      (a_ker * κ) κ μ μ₀ Rr r ≤ Lg)
    (hg3 : stepGJ (jacFormConst (carrierRange su2L) (isClosed_carrierRange su2L))
      (Real.sqrt (blockFibreLieDim su2L : ℝ)) μ μ₀ r ≤ Lg)
    (hu1 : stepUP (plaqDblBound su2L) (μ ^ 2 * κ) bP Rr r ≤ Lu)
    (hu2 : stepUL (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
      (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) (μ ^ 2 * κ) (a_ker * (μ ^ 2 * κ))
      bL e₁ Rr r ≤ Lu)
    (hb1 : stepBP (plaqDblBound su2L) (μ ^ 2 * κ) bP Rr ≤ bu)
    (hb2 : stepBL (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
      (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) (μ ^ 2 * κ) (a_ker * (μ ^ 2 * κ))
      bL e₁ Rr ≤ bu)
    (hv1 : stepU2P (plaqDblBound su2L) (μ ^ 2 * κ) bP b₂P Rr r ≤ Lu₂)
    (hv2 : stepU2L (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
      (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) (μ ^ 2 * κ) (a_ker * (μ ^ 2 * κ))
      bL b₂L e₁ e₂ Rr r ≤ Lu₂)
    (hLδ : 0 ≤ Lδ)
    (hd : stepDP (plaqDblBound su2L) κ μ μ₀ bP Rr r * (96 * (2 * (r_in : ℝ) + 3) ^ 4) *
        shellConst 4 ϑ +
      stepDL (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
        (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) (a_ker * κ) κ μ μ₀ bL e₁ Rr r *
        (4 * (2 * (r_in : ℝ) + 3) ^ 4) * shellConst 4 ϑ ≤ Lδ)
    (hmm : stepMP (plaqDblBound su2L) κ μ μ₀ bP b₂P Rr * (96 * (2 * (r_in : ℝ) + 3) ^ 4) *
        shellConst 4 ϑ +
      stepML (radDblBound su2d) (logRadDblBound su2d) (radBallDbl su2d)
        (linkActBound su2L a_ker) |a_ker| (pathDblBound su2L) (a_ker * κ) κ μ μ₀ bL b₂L e₁ e₂
        Rr * (4 * (2 * (r_in : ℝ) + 3) ^ 4) * shellConst 4 ϑ ≤ m₂) :
    LocalStepData su2L hNf z₀ r_in M H r 2 (defIndex hNf z₀ r_in M H)
      (potIndex hNf z₀ r_in M H)
      (fun s' ↦ regStapledChartNegLogDensity su2L hNf (puncturedAnnulus4D z₀ r_in M H)
        (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ) (Bg s') W_out (Vc s'))
      (fun s' ↦ famDefect (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
        (Bg s') W_out (Vc s')) κ μ)
      s τ Lg Lu Lu₂ bu Lδ
      (Lδ * (Real.sqrt ((regBlockFibreDim su2L hNf (puncturedAnnulus4D z₀ r_in M H) : ℕ) : ℝ) *
        r)) m₂ ϑ (164 * (2 * (r_in : ℝ) + 3) ^ 4) (100 * (2 * (r_in : ℝ) + 3) ^ 4) 4 4 := by
  have hr0e : radBallDbl su2d = 1 / 4032 := radBallDbl_su2
  have hμ₀1 : 1 ≤ μ₀ := hμ.trans hμ₀
  have hμ2 : 1 ≤ μ ^ 2 := one_le_pow₀ hμ
  have hβ : 0 < μ ^ 2 * κ := mul_pos (by linarith only [hμ2]) hκ
  have haβ : 1 ≤ a_ker * (μ ^ 2 * κ) := by
    have haκ0 : 0 ≤ a_ker * κ := by linarith only [haκ]
    have h := mul_le_mul_of_nonneg_right hμ2 haκ0
    have e : a_ker * (μ ^ 2 * κ) = μ ^ 2 * (a_ker * κ) := by ring
    rw [e]
    linarith only [h, haκ]
  have hRr2 : 2 ≤ Rr := by linarith only [hRr, hμ₀1]
  have hRr0 : 0 ≤ Rr := by linarith only [hRr2]
  have hM0 := radDblBound_nonneg su2d
  have hMl0 := logRadDblBound_nonneg su2d
  have hr00 : 0 ≤ radBallDbl su2d := by
    rw [hr0e]
    norm_num
  have hLb0 := linkActBound_nonneg su2L a_ker
  have hpd0 := pathDblBound_nonneg su2L
  have hPd := plaqDblBound_nonneg su2L
  have haκ0 : 0 ≤ a_ker * κ := by linarith only [haκ]
  obtain ⟨hQ0, hQp, hQm, hT, hTL⟩ := su2_potential_step_of_frameCurve hNf z₀ r_in M H Bg W_out
    Vc hF hβ haβ hr hRr2 hbox hra0 hra hϑ0 hϑ1.le hbP hbL hb₂P hb₂L he₁ hsm1 hsm2 hsm3 hsm4 hτ
    hsτ hu1 hu2 hb1 hb2 hv1 hv2
  obtain ⟨hg, hφ0, hφp, hφm, hgc, hkey⟩ := su2_defect_step_of_frameCurve hNf z₀ r_in M
    H Bg W_out Vc hF hκ haκ hμ hμ₀ hr hRr hbox hra0 hra hϑ0 hϑ1.le hbP hbL hb₂P hb₂L he₁ hsm1
    hsm2 hsm3 hsm4 hτ hsτ hg1 hg2 hg3
  have hδsum := (sum_shellWeight_le hNf z₀ r_in M H
    (stepDP_nonneg hPd hκ.le hμ hbP.le hRr0 hr.le)
    (stepDL_nonneg hM0 hMl0 hr00 hLb0 (abs_nonneg a_ker) hpd0 haκ0 hκ.le hμ hμ₀1 hbL.le he₁
      hRr0 hr.le) hϑ0.le hϑ1).trans hd
  have h2sum := (sum_shellWeight_le hNf z₀ r_in M H
    (stepMP_nonneg hPd hκ.le hμ hb₂P.le hRr0)
    (stepML_nonneg hM0 hMl0 hr00 hLb0 (abs_nonneg a_ker) hpd0 haκ0 hκ.le hμ hμ₀1 hbL.le
      hb₂L.le he₁ he₂ hRr0) hϑ0.le hϑ1).trans hmm
  exact localStepData_of_frame_terms su2L hNf z₀ r_in M H (defIndex hNf z₀ r_in M H)
    (potIndex hNf z₀ r_in M H)
    (fun s' ↦ regStapledChartNegLogDensity su2L hNf (puncturedAnnulus4D z₀ r_in M H)
      (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ) (Bg s') W_out (Vc s'))
    (fun s' ↦ famDefect (regPotentialFam su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
      (Bg s') W_out (Vc s')) κ μ)
    hτ hr.le (defShell hNf z₀ r_in) (potShell hNf z₀ r_in)
    _ _ _ _ _ _ _ _ _ _ _ _ hg (fun q hq ↦ (hkey q hq).1) hφ0 hφp hφm hQ0 hQp hQm hT
    (card_potIndex_shell_le hNf z₀ r_in M H) hTL hgc
    (fun q hq ↦ ⟨(hkey q hq).2.1, (hkey q hq).2.2.1⟩) hδsum hLδ
    (fun q _ ↦ ⟨(defTerm_zero su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ _ _ q).trans
        (defTerm_zero su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ _ _ q).symm,
      (defTerm_zero su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ _ _ q).trans
        (defTerm_zero su2L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ _ _ q).symm⟩)
    (fun q hq ↦ (hkey q hq).2.2.2) h2sum

end SU2

end

end Aperanton.LocalStepDataOfTheChartPotentialsOfSU2AlongACurveOfExactFrames4D
