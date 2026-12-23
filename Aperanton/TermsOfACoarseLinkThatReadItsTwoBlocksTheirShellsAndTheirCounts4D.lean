/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RadiusOfThePathsOfACoarseLinkAtAMovedFrameAsATermOfTheDoubledChart4D

/-!
# The terms of a coarse link that read its two blocks, their shells and their counts

Namespace
`Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The link action `stapledLinkAct` and the normaliser `stapledLinkNorm` of the stapled kernel
at the chart field of a background, the mean over the pairs of the paths `pathPairMean`
(root 2109), the radius of the paths `chartPathRadius` and `radHol` (root 2111),
`linkActLinear`, `linkActDefect` (root 2104) and `linkActHol` (root 2178), the two blocks of a
coarse link `TwoBlock` (root 2166), `ReadsShells` (root 2160), `ShellTerms` and `LipOnBox`
(root 2164), the active coarse links of a region `regActiveCoarseLinks`.

## What it proves

1. `LipOnBox.add`, `LipOnBox.sub`: the sum and the difference of two functions that are
   Lipschitz on a box.
2. `ReadsTwoBlocks L hNf ℓ T`: a function `T` of the chart vector of the whole lattice takes
   one value at two chart vectors with the same slices at the non-tree links of the two blocks
   of the coarse link `ℓ`. `readsTwoBlocks_const`, `ReadsTwoBlocks.add`, `.sub`,
   `.const_mul`, `.comp`, `.smul_arg`.
3. `blockFibreGroupField_congr_twoBlock`, `readsTwoBlocks_stapledLinkAct`,
   `readsTwoBlocks_log_stapledLinkNorm`, `readsTwoBlocks_pathPairMean`,
   `readsTwoBlocks_chartPathRadius`: THE LINK ACTION, THE LOGARITHM OF THE NORMALISER, THE
   MEAN OVER THE PAIRS AND THE RADIUS OF THE PATHS OF A COARSE LINK AT THE CHART FIELD READ
   THE TWO BLOCKS OF THE LINK, at every background.
4. `eventually_linkGauge_smul_le`, `readsTwoBlocks_re_fderiv_zero` (the real linear part at
   the centre of a term whose real part on the real rays near the centre is a function that
   reads the two blocks reads the two blocks), `readsTwoBlocks_linkActLinear`,
   `readsTwoBlocks_linkActDefect`, `readsTwoBlocks_re_fderiv_radHol`.
5. `linkShell z₀ r_in ℓ` (the least distance of the two blocks of `ℓ` from the centre, less
   the inner radius), `readsShells_of_readsTwoBlocks` (on the regional chart of a punctured
   ring group a function that reads the two blocks of `ℓ` reads the shells `linkShell` and
   `linkShell + 1`), `linkShell_le_of_mem_active`, `card_activeLinks_shell_le` (at most
   `4 (2 r_in + 3) ^ 4 (k + 1) ^ 4` active coarse links have the shell `k`),
   `shellTerms_activeLinks`: A FAMILY, OVER THE ACTIVE COARSE LINKS, OF CONTINUOUS FUNCTIONS
   THAT READ THE TWO BLOCKS OF THEIR LINKS IS A FAMILY OF LOCAL TERMS `ShellTerms` WITH EVERY
   WINDOW `w ≥ 1`, THE COUNT `4 (2 r_in + 3) ^ 4` AND THE POWER `4`.

## The fields it works towards

The families `S`, `T` of `LocalStepData` (root 2164) for the terms of the active coarse links
of the regional chart potential: their shells `dS`, `dT`, their windows and their counts.
Through root 2164 the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

Every compact connected simple group `L`, every pair of lattices with `Nf = 2 Nc`, every
background, every coarse link, every punctured ring group.
-/

set_option autoImplicit false

namespace Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D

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
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D
open Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D
open Aperanton.SecondVariationAtACoarseLinkOfTheDeficitsOfThePlaquettesFarFromTheLink4D
open Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D
open Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D
open Aperanton.CovarianceOfTwoFunctionsOfTheChartByTheirShellWindowsOnACleanRingGroup4D
open Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D
open Aperanton.TermsOnADoubledChartAndTheirDifferencesOverFramesByCauchyEstimates4D
open Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D
open Aperanton.ChangesOfThePlaquetteTermsBetweenFramesAsLocalTermsOfARingGroup4D
open Aperanton.RealBoundsOfATermOfTheDoubledChartOverTwoAndThreeFrames4D
open Aperanton.MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D
open Aperanton.LinkActionOfTheKernelAtAMovedFrameAsATermOfTheDoubledChart4D
open Aperanton.RadiusOfThePathsOfACoarseLinkAtAMovedFrameAsATermOfTheDoubledChart4D

/-! ## Section 1. Sums of functions that are Lipschitz on a box -/

theorem LipOnBox.add {D : ℕ} {r c c' : ℝ} {f f' : (Fin D → ℝ) → ℝ} (h : LipOnBox D r f c)
    (h' : LipOnBox D r f' c') : LipOnBox D r (fun x ↦ f x + f' x) (c + c') := by
  intro x x' hx hx'
  have e : f x + f' x - (f x' + f' x') = (f x - f x') + (f' x - f' x') := by ring
  change |f x + f' x - (f x' + f' x')| ≤ _
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h x x' hx hx') (h' x x' hx hx'))

theorem LipOnBox.sub {D : ℕ} {r c c' : ℝ} {f f' : (Fin D → ℝ) → ℝ} (h : LipOnBox D r f c)
    (h' : LipOnBox D r f' c') : LipOnBox D r (fun x ↦ f x - f' x) (c + c') := by
  intro x x' hx hx'
  have e : f x - f' x - (f x' - f' x') = (f x - f x') + (f' x' - f' x) := by ring
  change |f x - f' x - (f x' - f' x')| ≤ _
  rw [e, add_mul]
  have h2 := h' x x' hx hx'
  rw [abs_sub_comm] at h2
  exact (abs_add_le _ _).trans (add_le_add (h x x' hx hx') h2)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. Functions of the chart that read the two blocks of a coarse link -/

/-- **A function of the chart vector of the whole lattice reads the two blocks of a coarse
    link**: it takes one value at two chart vectors with the same slices at the non-tree links
    of the two blocks of the link. -/
def ReadsTwoBlocks (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ℓ : Link4D Nc)
    (T : (Fin (blockFibreDim L Nc Nf) → ℝ) → ℝ) : Prop :=
  ∀ y y' : Fin (blockFibreDim L Nc Nf) → ℝ,
    (∀ w : NonTreeLink4D Nc Nf, TwoBlock hNf ℓ w →
      coordBlockSlice y (nonTreeIndexEquiv Nc Nf w) =
        coordBlockSlice y' (nonTreeIndexEquiv Nc Nf w)) → T y = T y'

section Closure

variable (L : IsCompactConnectedSimpleLieGroup G)
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
  (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ℓ : Link4D Nc)

theorem readsTwoBlocks_const (c : ℝ) :
    ReadsTwoBlocks L hNf ℓ (fun _ : Fin (blockFibreDim L Nc Nf) → ℝ ↦ c) :=
  fun _ _ _ ↦ rfl

variable {L hNf ℓ} {T T' : (Fin (blockFibreDim L Nc Nf) → ℝ) → ℝ}

theorem ReadsTwoBlocks.add (h : ReadsTwoBlocks L hNf ℓ T) (h' : ReadsTwoBlocks L hNf ℓ T') :
    ReadsTwoBlocks L hNf ℓ (fun y ↦ T y + T' y) := fun y y' hy ↦ by
  change T y + T' y = T y' + T' y'
  rw [h y y' hy, h' y y' hy]

theorem ReadsTwoBlocks.sub (h : ReadsTwoBlocks L hNf ℓ T) (h' : ReadsTwoBlocks L hNf ℓ T') :
    ReadsTwoBlocks L hNf ℓ (fun y ↦ T y - T' y) := fun y y' hy ↦ by
  change T y - T' y = T y' - T' y'
  rw [h y y' hy, h' y y' hy]

theorem ReadsTwoBlocks.const_mul (h : ReadsTwoBlocks L hNf ℓ T) (c : ℝ) :
    ReadsTwoBlocks L hNf ℓ (fun y ↦ c * T y) := fun y y' hy ↦ by
  change c * T y = c * T y'
  rw [h y y' hy]

theorem ReadsTwoBlocks.comp (h : ReadsTwoBlocks L hNf ℓ T) (g : ℝ → ℝ) :
    ReadsTwoBlocks L hNf ℓ (fun y ↦ g (T y)) := fun y y' hy ↦ by
  change g (T y) = g (T y')
  rw [h y y' hy]

theorem ReadsTwoBlocks.smul_arg (h : ReadsTwoBlocks L hNf ℓ T) (μ : ℝ) :
    ReadsTwoBlocks L hNf ℓ (fun y ↦ T (μ • y)) := fun y y' hy ↦
  h (μ • y) (μ • y') fun w hw ↦ by
    rw [coordBlockSlice_smul, coordBlockSlice_smul, hy w hw]

end Closure

/-! ## Section 3. The terms of a coarse link at the chart field read its two blocks -/

/-- The chart field at a link of the two blocks of a coarse link reads the slices of the two
    blocks. -/
theorem blockFibreGroupField_congr_twoBlock (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (y y' : Fin (blockFibreDim L Nc Nf) → ℝ)
    (h : ∀ w : NonTreeLink4D Nc Nf, TwoBlock hNf ℓ w →
      coordBlockSlice y (nonTreeIndexEquiv Nc Nf w) =
        coordBlockSlice y' (nonTreeIndexEquiv Nc Nf w))
    (e : Link4D Nf)
    (he : fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) :
    blockFibreGroupField L Nc Nf V_bg y e = blockFibreGroupField L Nc Nf V_bg y' e :=
  blockFibreGroupField_congr_of_slice L Nc Nf V_bg y y' e fun w hw ↦ h w (by
    change fineBlock4D hNf w.1.1 = ℓ.1 ∨ fineBlock4D hNf w.1.1 = shiftSite4D ℓ.1 ℓ.2
    rw [hw]
    exact he)

/-- **The link action of a coarse link at the chart field reads its two blocks.** -/
theorem readsTwoBlocks_stapledLinkAct (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (r : carrierRange L → ℝ) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L) :
    ReadsTwoBlocks L hNf ℓ
      (fun y ↦ stapledLinkAct r a (blockFibreGroupField L Nc Nf V_bg y) ℓ v) :=
  fun y y' h ↦ stapledLinkAct_congr_of_twoBlocks hNf r a ℓ
    (fun e he ↦ blockFibreGroupField_congr_twoBlock L hNf V_bg ℓ y y' h e he) v

/-- **The logarithm of the normaliser of a coarse link at the chart field reads its two
    blocks.** -/
theorem readsTwoBlocks_log_stapledLinkNorm (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (r : carrierRange L → ℝ) (a : ℝ) (ℓ : Link4D Nc) :
    ReadsTwoBlocks L hNf ℓ (fun y ↦ Real.log
      (stapledLinkNorm (carrierRange L) r a (blockFibreGroupField L Nc Nf V_bg y) ℓ)) := by
  intro y y' h
  have hv : ∀ v : carrierRange L,
      stapledLinkAct r a (blockFibreGroupField L Nc Nf V_bg y) ℓ v =
        stapledLinkAct r a (blockFibreGroupField L Nc Nf V_bg y') ℓ v :=
    fun v ↦ readsTwoBlocks_stapledLinkAct L hNf V_bg r a ℓ v y y' h
  have hfun : (fun v : carrierRange L ↦
        Real.exp (stapledLinkAct r a (blockFibreGroupField L Nc Nf V_bg y) ℓ v)) =
      fun v : carrierRange L ↦
        Real.exp (stapledLinkAct r a (blockFibreGroupField L Nc Nf V_bg y') ℓ v) :=
    funext fun v ↦ by rw [hv v]
  change Real.log
      (stapledLinkNorm (carrierRange L) r a (blockFibreGroupField L Nc Nf V_bg y) ℓ) =
    Real.log (stapledLinkNorm (carrierRange L) r a (blockFibreGroupField L Nc Nf V_bg y') ℓ)
  unfold stapledLinkNorm
  rw [hfun]

/-- **The mean over the pairs of the paths of a coarse link at the chart field reads its two
    blocks.** -/
theorem readsTwoBlocks_pathPairMean (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc) :
    ReadsTwoBlocks L hNf ℓ
      (fun y ↦ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg y) ℓ) := by
  intro y y' h
  have hU : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
      blockFibreGroupField L Nc Nf V_bg y e = blockFibreGroupField L Nc Nf V_bg y' e :=
    fun e he ↦ blockFibreGroupField_congr_twoBlock L hNf V_bg ℓ y y' h e he
  change pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg y) ℓ =
    pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg y') ℓ
  unfold pathPairMean
  refine congrArg (fun s : ℝ ↦ 1 / 192 ^ 2 * s) ?_
  refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦
    Finset.sum_congr rfl fun η' hη' ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
  rw [stapledPathHolonomy_congr_pair hNf ℓ hU hη σ,
    stapledPathHolonomy_congr_pair hNf ℓ hU hη' σ']

/-- **The radius of the paths of a coarse link at the chart field reads its two blocks.** -/
theorem readsTwoBlocks_chartPathRadius (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc) : ReadsTwoBlocks L hNf ℓ (chartPathRadius L Nc Nf V_bg ℓ) := by
  intro y y' h
  have e : pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg y) ℓ =
      pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg y') ℓ :=
    readsTwoBlocks_pathPairMean L hNf V_bg ℓ y y' h
  unfold chartPathRadius rangePathRadius
  rw [e]

/-! ## Section 4. The real linear parts read the two blocks -/

/-- For every real chart vector the gauge of the links of its small multiples is small. -/
theorem eventually_linkGauge_smul_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (y : Fin (blockFibreDim L Nc Nf) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, linkGauge L Nc Nf (fun i ↦ (((t • y) i : ℝ) : ℂ)) ≤ ε := by
  have hG0 : 0 ≤ linkGauge L Nc Nf (fun i ↦ (y i : ℂ)) := linkGauge_nonneg L Nc Nf _
  have hne : linkGauge L Nc Nf (fun i ↦ (y i : ℂ)) + 1 ≠ 0 := by linarith
  have hε' : 0 < ε / (linkGauge L Nc Nf (fun i ↦ (y i : ℂ)) + 1) :=
    div_pos hε (by linarith)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε'] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  rw [ofReal_smul_chart, linkGauge_smul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |t| * linkGauge L Nc Nf (fun i ↦ (y i : ℂ)) ≤
      ε / (linkGauge L Nc Nf (fun i ↦ (y i : ℂ)) + 1) *
        (linkGauge L Nc Nf (fun i ↦ (y i : ℂ)) + 1) :=
    mul_le_mul ht.le (by linarith) hG0 hε'.le
  have h2 : ε / (linkGauge L Nc Nf (fun i ↦ (y i : ℂ)) + 1) *
      (linkGauge L Nc Nf (fun i ↦ (y i : ℂ)) + 1) = ε := div_mul_cancel₀ ε hne
  linarith

/-- **THE REAL LINEAR PART OF A TERM WHOSE REAL PART READS THE TWO BLOCKS READS THE TWO
    BLOCKS.** For `W` differentiable at the centre and a function `T` that reads the two
    blocks of `ℓ` and is the real part of `W` on every real ray near the centre. -/
theorem readsTwoBlocks_re_fderiv_zero (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (ℓ : Link4D Nc)
    {W : (Fin (blockFibreDim L Nc Nf) → ℂ) → ℂ} (hW : DifferentiableAt ℂ W 0)
    {T : (Fin (blockFibreDim L Nc Nf) → ℝ) → ℝ} (hT : ReadsTwoBlocks L hNf ℓ T)
    (hre : ∀ y : Fin (blockFibreDim L Nc Nf) → ℝ, ∀ᶠ t : ℝ in 𝓝 0,
      (W (fun i ↦ (((t • y) i : ℝ) : ℂ))).re = T (t • y)) :
    ReadsTwoBlocks L hNf ℓ (fun y ↦ (fderiv ℂ W 0 (fun i ↦ (y i : ℂ))).re) := by
  intro y y' h
  refine re_fderiv_zero_congr hW y y' ?_
  filter_upwards [hre y, hre y'] with t h1 h2
  rw [h1, h2]
  exact hT.smul_arg t y y' h

/-- **The linear part of the link action of a coarse link reads its two blocks.** -/
theorem readsTwoBlocks_linkActLinear (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (v : carrierRange L) :
    ReadsTwoBlocks L hNf ℓ (linkActLinear L Nc Nf V_bg a ℓ v) := by
  have h := readsTwoBlocks_re_fderiv_zero L hNf ℓ
    (differentiable_linkActHol L Nc Nf V_bg a ℓ v 0)
    (readsTwoBlocks_stapledLinkAct L hNf V_bg (matrixPlaq L) a ℓ v)
    (fun y ↦ Filter.Eventually.of_forall fun t ↦
      re_linkActHol_ofReal L Nc Nf V_bg a ℓ v (t • y))
  intro y y' hy
  rw [← re_fderiv_linkActHol_zero, ← re_fderiv_linkActHol_zero]
  exact h y y' hy

/-- **The dilation defect of the link action of a coarse link reads its two blocks.** -/
theorem readsTwoBlocks_linkActDefect (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (v : carrierRange L) (μ : ℝ) :
    ReadsTwoBlocks L hNf ℓ (linkActDefect L Nc Nf V_bg a ℓ v μ) := by
  intro y y' hy
  have hA := readsTwoBlocks_stapledLinkAct L hNf V_bg (matrixPlaq L) a ℓ v
  have h1 : stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg (μ • y)) ℓ v =
      stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg (μ • y')) ℓ v :=
    hA.smul_arg μ y y' hy
  have h2 : stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg y) ℓ v =
      stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg y') ℓ v :=
    hA y y' hy
  have h3 : linkActLinear L Nc Nf V_bg a ℓ v y = linkActLinear L Nc Nf V_bg a ℓ v y' :=
    readsTwoBlocks_linkActLinear L hNf V_bg a ℓ v y y' hy
  unfold linkActDefect
  rw [h1, h2, h3]

/-- **The real linear part of the radius of the paths of a coarse link reads its two
    blocks**, at a background whose mean over the pairs of the paths is at least one. -/
theorem readsTwoBlocks_re_fderiv_radHol (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ) :
    ReadsTwoBlocks L hNf ℓ
      (fun y ↦ (fderiv ℂ (radHol L Nc Nf V_bg ℓ) 0 (fun i ↦ (y i : ℂ))).re) := by
  have h0 : linkGauge L Nc Nf (0 : Fin (blockFibreDim L Nc Nf) → ℂ) ≤ radBall L.repDim := by
    rw [gauge_zero (linkGauge_smul L Nc Nf)]
    exact (radBall_pos L.hrepDim).le
  refine readsTwoBlocks_re_fderiv_zero L hNf ℓ
    (differentiableAt_radHol L Nc Nf V_bg ℓ hbg 0 h0)
    (readsTwoBlocks_chartPathRadius L hNf V_bg ℓ) fun y ↦ ?_
  filter_upwards [eventually_linkGauge_smul_le L Nc Nf y (radBall_pos L.hrepDim)] with t ht
  rw [radHol_real L Nc Nf V_bg ℓ hbg (t • y) ht, Complex.ofReal_re]

/-! ## Section 5. The shells of the active coarse links of a ring group and their counts -/

/-- The shell of a coarse link in a ring group, counted from the inside: the least distance of
    its two blocks from the centre, less the inner radius. -/
def linkShell {Nc : Fin 4 → ℕ} (z₀ : Site4D Nc) (r_in : ℕ) (ℓ : Link4D Nc) : ℕ :=
  coarseLinkMinShellDist z₀ ℓ - r_in

/-- **A FUNCTION THAT READS THE TWO BLOCKS OF A COARSE LINK READS TWO SHELLS OF THE RING
    GROUP.** On the regional chart of a punctured ring group it reads the coordinates of the
    links of the shells `linkShell` and `linkShell + 1` alone. -/
theorem readsShells_of_readsTwoBlocks (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (ℓ : Link4D Nc)
    {T : (Fin (blockFibreDim L Nc Nf) → ℝ) → ℝ} (hT : ReadsTwoBlocks L hNf ℓ T) :
    ReadsShells L hNf z₀ r_in M H (linkShell z₀ r_in ℓ) (linkShell z₀ r_in ℓ + 1)
      (fun x ↦ T (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) := by
  intro x x' h
  refine regionalTerm_congr_of_slices L hNf (puncturedAnnulus4D z₀ r_in M H) T
    (TwoBlock hNf ℓ) hT x x' fun u hu r ↦ ?_
  obtain ⟨hr1, -, -⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in M H u.2
  have hmm := coarseLinkMaxShellDist_le_min_add_one z₀ ℓ
  have hu' : fineBlock4D hNf u.1.1.1 = ℓ.1 ∨ fineBlock4D hNf u.1.1.1 = shiftSite4D ℓ.1 ℓ.2 :=
    hu
  have hd : coarseLinkMinShellDist z₀ ℓ ≤ siteInfDist z₀ (fineBlock4D hNf u.1.1.1) ∧
      siteInfDist z₀ (fineBlock4D hNf u.1.1.1) ≤ coarseLinkMaxShellDist z₀ ℓ := by
    unfold coarseLinkMinShellDist coarseLinkMaxShellDist
    rcases hu' with h1 | h1
    · rw [h1]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    · rw [h1]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
  refine h u ?_ ?_ r
  · unfold linkShell
    omega
  · unfold linkShell
    omega

/-- The shell of an active coarse link of a punctured ring group of the shells `0, …, M` is at
    most `M`. -/
theorem linkShell_le_of_mem_active {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc)
    (r_in M : ℕ) (H : Finset (Site4D Nc)) {ℓ : Link4D Nc}
    (hℓ : ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H)) :
    linkShell z₀ r_in ℓ ≤ M := by
  unfold regActiveCoarseLinks at hℓ
  rw [Finset.mem_filter] at hℓ
  have h1 := min_le_left (siteInfDist z₀ ℓ.1) (siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2))
  have h2 := min_le_right (siteInfDist z₀ ℓ.1) (siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2))
  unfold linkShell coarseLinkMinShellDist
  rcases hℓ.2 with h | h
  · obtain ⟨-, h3, -⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in M H h
    omega
  · obtain ⟨-, h3, -⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in M H h
    omega

/-- **At most `4 (2 r_in + 3) ^ 4 (k + 1) ^ 4` active coarse links of a ring group have the
    shell `k`.** -/
theorem card_activeLinks_shell_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc)
    (r_in M k : ℕ) (H : Finset (Site4D Nc)) :
    ((((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H)).filter
      fun ℓ ↦ linkShell z₀ r_in ℓ = k).card : ℕ) : ℝ) ≤
      4 * (2 * (r_in : ℝ) + 3) ^ 4 * ((k : ℝ) + 1) ^ 4 := by
  have hsub : ((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H)).filter
      fun ℓ ↦ linkShell z₀ r_in ℓ = k) ⊆
      (Finset.univ.filter fun w : Site4D Nc ↦ siteInfDist z₀ w ≤ r_in + k + 1) ×ˢ
        (Finset.univ : Finset (Fin 4)) := fun ℓ hℓ ↦ by
    obtain ⟨-, hk⟩ := Finset.mem_filter.mp hℓ
    have hmm := coarseLinkMaxShellDist_le_min_add_one z₀ ℓ
    unfold linkShell at hk
    unfold coarseLinkMinShellDist coarseLinkMaxShellDist at hmm
    unfold coarseLinkMinShellDist at hk
    have h1 := le_max_left (siteInfDist z₀ ℓ.1) (siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2))
    rw [Finset.mem_product]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, Finset.mem_univ _⟩
  have h1 : ((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H)).filter
      fun ℓ ↦ linkShell z₀ r_in ℓ = k).card ≤ (2 * (r_in + k + 1) + 1) ^ 4 * 4 := by
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right 4 (card_ball_siteInfDist_le z₀ (r_in + k + 1))
  have h0 : 2 * (r_in + k + 1) + 1 ≤ (2 * r_in + 3) * (k + 1) := by
    nlinarith [Nat.zero_le (r_in * k)]
  have h2 : (2 * (r_in + k + 1) + 1) ^ 4 * 4 ≤ ((2 * r_in + 3) * (k + 1)) ^ 4 * 4 :=
    Nat.mul_le_mul_right 4 (Nat.pow_le_pow_left h0 4)
  have h4 := h1.trans h2
  have h5 : ((((2 * r_in + 3) * (k + 1)) ^ 4 * 4 : ℕ) : ℝ) =
      4 * (2 * (r_in : ℝ) + 3) ^ 4 * ((k : ℝ) + 1) ^ 4 := by
    push_cast
    ring
  rw [← h5]
  exact_mod_cast h4

/-- **A FAMILY OF TERMS OF THE ACTIVE COARSE LINKS THAT READ THEIR TWO BLOCKS IS A FAMILY OF
    LOCAL TERMS.** With the shells `linkShell`, every window `w ≥ 1`, the count
    `4 (2 r_in + 3) ^ 4` and the power `4`. -/
theorem shellTerms_activeLinks (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) {w : ℕ} (hw : 1 ≤ w)
    (T : Link4D Nc → (Fin (blockFibreDim L Nc Nf) → ℝ) → ℝ)
    (hT : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H),
      ReadsTwoBlocks L hNf ℓ (T ℓ))
    (hc : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H),
      Continuous fun x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ ↦
        T ℓ (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) :
    ShellTerms L hNf z₀ r_in M H w (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H))
      (linkShell z₀ r_in)
      (fun ℓ x ↦ T ℓ (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x))
      (4 * (2 * (r_in : ℝ) + 3) ^ 4) 4 :=
  ⟨fun ℓ hℓ ↦ ⟨linkShell_le_of_mem_active z₀ r_in M H hℓ, hc ℓ hℓ,
      readsShells_mono L hNf z₀ r_in M H le_rfl (by omega)
        (readsShells_of_readsTwoBlocks L hNf z₀ r_in M H ℓ (hT ℓ hℓ))⟩,
    fun k ↦ card_activeLinks_shell_le z₀ r_in M k H⟩

end

end Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D
