/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LawInTheDialOfACurveOfFramesOfACleanRingGroupFromItsLocalStepData4D

/-!
# The law in the dial from local step data, with one radius for every countable index type

Namespace
`Aperanton.LawInTheDialFromLocalStepDataWithOneRadiusForEveryCountableIndexType4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

`ShellTerms` and `LocalStepData` (root 2164) at index sets `S : Finset ι`, `T : Finset ι'`;
`lawInTheDial_of_localStepData` (root 2195), in which the two index types are fixed before the
radius `r_0` of the clean exterior.

## What it proves

1. `shellTerms_map`, `localStepData_map`: a family of local terms over an index set `S`, and
   the local data of a step over index sets `S`, `T`, pass to the index sets `S.map e`,
   `T.map e'` for injections `e : ι ↪ κ`, `e' : ι' ↪ κ'`, with the same constants; the
   families over the new index types are the extensions by zero along the injections.
2. `lawInTheDial_of_localStepData_countable`: THE STATEMENT OF ROOT 2195 WITH ONE RADIUS: there
   is one `r_0 > 0`, below the radius of the Haar chart and at most `1 / 100`, such that the
   statement of root 2195 holds at every pair of lattices, every punctured ring group and
   every pair of countable index types `ι`, `ι'` of every universe. The radius is the radius
   of root 2195 at the index types `ℕ`, `ℕ`.

## The field it works towards

`hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066): the index
sets of the terms of a regional chart potential and of its dilation defect are sets of
plaquettes and links of a lattice (root 2203), so their types change with the lattice; the box
of the chart law is bounded by `r_0`. With one radius the box is chosen once for every lattice.

## Domain of the theorems

Every compact connected simple group; in the second statement the hypotheses
`SharpChartConvexity` and `DialBracketLaw` of root 2195, and countable index types.
-/

set_option autoImplicit false

namespace Aperanton.LawInTheDialFromLocalStepDataWithOneRadiusForEveryCountableIndexType4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix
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
open Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D
open Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D
open Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D
open Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D
open Aperanton.SupremumOfTheDefectAtAFrameOfTheClassicalChainAndTheThreeFamiliesOfAStencil4D
open Aperanton.LimitAtTheInfiniteDialOfTheSecondDifferenceOfTheFreeEnergiesOfThreeFamilies4D
open Aperanton.ShareOfARungInTheDialForThreeFamiliesOfPotentialsOnOneBox4D
open Aperanton.CovarianceOfTwoFunctionsOfTheChartByTheirShellWindowsOnACleanRingGroup4D
open Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D
open Aperanton.ErrorOfTheShareWithChangesOfMeanZeroAndCovariancesOfSumsOfLocalTermsOnABox4D
open Aperanton.LawInTheDialOfACurveOfFramesOfACleanRingGroupFromItsLocalStepData4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The index sets under injections -/

/-- **A family of local terms over an index set passes to the image of the set under an
    injection**: the shells and the terms are extended by zero along the injection, the
    count and the power are kept. -/
theorem shellTerms_map (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) {w : ℕ} {ι κι : Type*} (e : ι ↪ κι) {S : Finset ι} {d : ι → ℕ}
    {g : ι → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ}
    {N : ℝ} {P : ℕ} (h : ShellTerms L hNf z₀ r_in M H w S d g N P) :
    ShellTerms L hNf z₀ r_in M H w (S.map e) (Function.extend e d fun _ ↦ 0)
      (Function.extend e g fun _ _ ↦ 0) N P := by
  refine ⟨fun p hp ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_map.mp hp
    simp only [e.injective.extend_apply]
    exact h.1 p₀ hp₀
  · have e1 : ((S.map e).filter fun q ↦ Function.extend e d (fun _ ↦ 0) q = k) =
        (S.filter fun p ↦ d p = k).map e := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hk⟩
        rw [e.injective.extend_apply] at hk
        exact ⟨p, ⟨hp, hk⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hk⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, by rw [e.injective.extend_apply]; exact hk⟩
    rw [e1, Finset.card_map]
    exact h.2 k

/-- **THE LOCAL DATA OF A STEP PASS TO THE IMAGES OF THE INDEX SETS UNDER INJECTIONS**, with
    the same constants. -/
theorem localStepData_map (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) {r_sf : ℝ} {w : ℕ} {ι ι' κι κι' : Type*} (e : ι ↪ κι)
    (e' : ι' ↪ κι') {S : Finset ι} {T : Finset ι'}
    {Q φ : ℝ → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ}
    {s τ Lg Lu Lu₂ bu Lδ a₁ m₂ ϑ N N' : ℝ} {P P' : ℕ}
    (h : LocalStepData L hNf z₀ r_in M H r_sf w S T Q φ s τ Lg Lu Lu₂ bu Lδ a₁ m₂ ϑ N N' P
      P') :
    LocalStepData L hNf z₀ r_in M H r_sf w (S.map e) (T.map e') Q φ s τ Lg Lu Lu₂ bu Lδ a₁ m₂
      ϑ N N' P P' := by
  obtain ⟨dS, dT, g, up, um, u2, kp, km, δp, δm, φ₂, hg, hgL, hφ, hup, hum, hu2, hT, hQp, hQm,
    rest⟩ := h
  refine ⟨Function.extend e dS fun _ ↦ 0, Function.extend e' dT fun _ ↦ 0,
    Function.extend e g fun _ _ ↦ 0, Function.extend e' up fun _ _ ↦ 0,
    Function.extend e' um fun _ _ ↦ 0, Function.extend e' u2 fun _ _ ↦ 0, kp, km, δp, δm, φ₂,
    shellTerms_map L hNf z₀ r_in M H e hg, fun p hp ↦ ?_, fun x ↦ ?_,
    shellTerms_map L hNf z₀ r_in M H e' hup, shellTerms_map L hNf z₀ r_in M H e' hum,
    shellTerms_map L hNf z₀ r_in M H e' hu2, fun q hq ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, rest⟩
  · obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_map.mp hp
    rw [e.injective.extend_apply]
    exact hgL p₀ hp₀
  · rw [Finset.sum_map]
    simp only [e.injective.extend_apply]
    exact hφ x
  · obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_map.mp hq
    simp only [e'.injective.extend_apply]
    exact hT q₀ hq₀
  · rw [Finset.sum_map]
    simp only [e'.injective.extend_apply]
    exact hQp x
  · rw [Finset.sum_map]
    simp only [e'.injective.extend_apply]
    exact hQm x

/-! ## Section 2. The law in the dial with one radius -/

/-- **THE LAW IN THE DIAL OF A CURVE OF FRAMES FROM ITS LOCAL STEP DATA, WITH ONE RADIUS FOR
    EVERY LATTICE AND EVERY PAIR OF COUNTABLE INDEX TYPES.** The statement of
    `lawInTheDial_of_localStepData` with the index types of the terms taken after the
    radius. -/
theorem lawInTheDial_of_localStepData_countable
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L)
    {Cb : ℝ} (hbr : DialBracketLaw L Cb) (hCb : 0 ≤ Cb) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc))
        {a_ker κ₀ μ₀ R A B K t r_plaq r_align c₀ : ℝ} {w P P' : ℕ}
        (Bg : ℝ → NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
        (Vc : ℝ → Link4D Nc → G) {ι ι' : Type*} [Countable ι] [Countable ι']
        (S : Finset ι) (T : Finset ι'),
        0 < κ₀ → 1 < μ₀ → μ₀ ≤ 2 → 0 < R → 0 ≤ A → 0 ≤ B → 0 ≤ K →
        (μ₀ - 1) * K ≤ 1 / 8 → 0 ≤ t →
        0 < c₀ → c₀ ≤ 1 / 2016 → c₀ ≤ radBall L.repDim →
        8 * (Real.sqrt (blockFibreLieDim L : ℝ) * R) ≤ c₀ * Real.sqrt κ₀ →
        (∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t →
          IsLocalMin (classicalChain L hNf z₀ r_in M H a_ker (Bg s) W_out (Vc s)) 0) →
        (∀ s : ℝ, s = -t ∨ s = 0 ∨ s = t →
          dialSupConst L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
              (Bg s) W_out))
            (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H))
            (fun ℓ ↦ carrierOnto L (Vc s ℓ)) a_ker Cb κ₀
            (Real.sqrt (blockFibreLieDim L : ℝ) * R) c₀ ≤ K) →
        (∀ κ μ : ℝ, κ₀ ≤ κ → 1 < μ → μ ≤ μ₀ →
          ∃ θ ϑ Lg Lu Lu₂ bu Lδ a a₁ m₂ N N' : ℝ,
            (∀ s : ℝ, |s| ≤ t → CleanSharpExterior L hNf (puncturedAnnulus4D z₀ r_in M H)
              a_ker (μ ^ 2 * κ) (R / Real.sqrt (μ ^ 2 * κ)) r_plaq r_align r_0 (Bg s) W_out
              (Vc s)) ∧
            0 < θ ∧ θ < 1 ∧
            Real.sqrt (annulusCleanCrossConst L (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ) ^ 2 /
              (annulusCleanCrossConst L (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ) ^ 2 +
                kappaSharpChart L a_ker (μ ^ 2 * κ) ^ 2)) ≤ θ ∧
            0 < ϑ ∧ ϑ < 1 ∧ 0 < Lg ∧ 0 < Lu ∧ 0 < Lu₂ ∧ 0 < bu ∧ 0 < Lδ ∧ 0 ≤ N ∧ 0 < N' ∧
            (∀ s : ℝ, |s| ≤ t →
              ∀ x ∈ boxSet (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H))
                  (-(R / Real.sqrt (μ ^ 2 * κ))) (R / Real.sqrt (μ ^ 2 * κ)),
                |famDefect (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                  (Bg s) W_out (Vc s)) κ μ x| ≤ a) ∧
            (∀ s τ : ℝ, 0 < τ → τ ≤ 1 / (8 * (bu * N' * shellConst P' ϑ)) → |s| + τ ≤ t →
              LocalStepData L hNf z₀ r_in M H (R / Real.sqrt (μ ^ 2 * κ)) w S T
                (fun s' ↦ regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H)
                  (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ) (Bg s') W_out (Vc s'))
                (fun s' ↦ famDefect (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H)
                  a_ker (Bg s') W_out (Vc s')) κ μ)
                s τ Lg Lu Lu₂ bu Lδ a₁ m₂ ϑ N N' P P') ∧
            localStepConst (kappaSharpChart L a_ker (μ ^ 2 * κ))
                (annulusCleanCrossConst L (a_ker * (μ ^ 2 * κ)) (μ ^ 2 * κ)) θ ϑ Lg Lu Lu₂ bu Lδ
                m₂ N N' w P P' * t ^ 2 ≤
              (μ - 1) * (A / Real.sqrt κ) + (μ - 1) ^ 2 * B) →
        (∃ Gl : ℝ,
          Filter.Tendsto
            (natFreeSecondDiffFam (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) R
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg (-t)) W_out (Vc (-t)))
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg 0) W_out (Vc 0))
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg t) W_out (Vc t))) Filter.atTop (nhds Gl) ∧
          ∀ κ : ℝ, κ₀ ≤ κ →
            |Gl - natFreeSecondDiffFam
                (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) R
                (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                  (Bg (-t)) W_out (Vc (-t)))
                (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                  (Bg 0) W_out (Vc 0))
                (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                  (Bg t) W_out (Vc t)) κ| ≤ μ₀ * A / Real.sqrt κ) ∧
        ∀ κ κ₁ : ℝ, κ₀ ≤ κ → κ ≤ κ₁ →
          |natFreeSecondDiffFam (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) R
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg (-t)) W_out (Vc (-t)))
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg 0) W_out (Vc 0))
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg t) W_out (Vc t)) κ₁ -
            natFreeSecondDiffFam (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) R
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg (-t)) W_out (Vc (-t)))
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg 0) W_out (Vc 0))
              (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker
                (Bg t) W_out (Vc t)) κ| ≤
            μ₀ * A / Real.sqrt κ - μ₀ * A / Real.sqrt κ₁ := by
  obtain ⟨r_0, hr0, hr0lt, hr0100, hmain⟩ :=
    lawInTheDial_of_localStepData (ι := ℕ) (ι' := ℕ) L hS hbr hCb
  refine ⟨r_0, hr0, hr0lt, hr0100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in M H a_ker κ₀ μ₀ R A B K t r_plaq r_align c₀ w P P' Bg W_out Vc
    ι ι' _ _ S T hκ₀ hμ₀ hμ₀2 hR hA hB hK hK8 ht hc₀ hc1 hc2 hbox hloc hKs hdata
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  obtain ⟨e', he'⟩ := Countable.exists_injective_nat ι'
  refine hmain (r_plaq := r_plaq) (r_align := r_align) (w := w) (P := P) (P' := P') hNf z₀
    r_in M H Bg W_out Vc (S.map ⟨e, he⟩) (T.map ⟨e', he'⟩) hκ₀ hμ₀ hμ₀2 hR hA hB hK hK8 ht hc₀
    hc1 hc2 hbox hloc hKs ?_
  intro κ μ hκ hμ hμ'
  obtain ⟨θ, ϑ, Lg, Lu, Lu₂, bu, Lδ, a, a₁, m₂, N, N', hclean, hθ, hθ1, hθθ, hϑ, hϑ1, hLg,
    hLu, hLu₂, hbu, hLδ, hN, hN', ha, hld, hconst⟩ := hdata κ μ hκ hμ hμ'
  exact ⟨θ, ϑ, Lg, Lu, Lu₂, bu, Lδ, a, a₁, m₂, N, N', hclean, hθ, hθ1, hθθ, hϑ, hϑ1, hLg, hLu,
    hLu₂, hbu, hLδ, hN, hN', ha,
    fun s τ hτ hττ hsτ ↦ localStepData_map L hNf z₀ r_in M H ⟨e, he⟩ ⟨e', he'⟩
      (hld s τ hτ hττ hsτ), hconst⟩

end

end Aperanton.LawInTheDialFromLocalStepDataWithOneRadiusForEveryCountableIndexType4D
