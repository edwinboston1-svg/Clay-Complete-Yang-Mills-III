/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LocalDataOfAStepOfACurveFromTheTermsOfThreeFramesAndFamiliesOverASum4D
import Aperanton.NormaliserOfACoarseLinkOfSU2OverOneTwoAndThreeFramesOnTheRegionalBox4D
import Aperanton.ChangesOfThePlaquetteTermsBetweenFramesAsLocalTermsOfARingGroup4D

/-!
# The regional chart potential and its dilation defect at an exact frame as sums of terms

Namespace
`Aperanton.RegionalChartPotentialAndItsDilationDefectAtAnExactFrameAsSumsOfTerms4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The regional chart potential `regStapledChartNegLogDensity` of a punctured ring group at the
sharpness `a_ker β` and the coupling `β` (its form in the dial, root 2113), its centred
dilation defect `famDefect` of the family `regPotentialFam` (root 2141), the plaquette terms
`plaqTaylor2`, `plaqDefectTerm` (roots 2170, 2141), the link actions `linkActT2`,
`linkActDefect` (root 2186), the terms `normT2`, `bracketT` of the normalisers (root 2194),
the Jacobian terms `jacTerm` (root 2196), `ShellTerms` (root 2164).

## What it proves

1. `readsShells_sub`, `ShellTerms.congr`.
2. `frameConst` (the constant of the chart potential at a frame),
   `dialPotential_eq_terms`: ON THE CHART OF THE WHOLE LATTICE, AT A VECTOR WHERE THE LINEAR
   PARTS OF THE PLAQUETTE TERMS, OF THE LINK ACTIONS AND OF `2 a_ker` TIMES THE RADII SUM TO
   ZERO, the potential in the dial is minus the sum of `β plaqTaylor2` over the plaquettes and
   of `β linkActT2 - normT2` over the links, plus the constant, minus the two terms that do
   not move.
3. `potTerm`, `potIndex`, `potShell` (the terms of the potential over the plaquettes of the
   ring and the active coarse links), `sum_potIndex`, `regPotential_eq_sum_potTerm`: THE
   REGIONAL CHART POTENTIAL AT AN EXACT FRAME IS MINUS THE SUM OF ITS TERMS, PLUS THE CONSTANT
   OF THE FRAME, MINUS THE JACOBIAN SUM.
4. `defTerm`, `defIndex`, `defShell` (the terms of the defect over the plaquettes of the ring,
   the active coarse links and the non-tree links of the ring), `sum_defIndex`,
   `famDefect_eq_sum_defTerm`: THE CENTRED DILATION DEFECT AT AN EXACT FRAME IS THE SUM OF ITS
   TERMS.
5. `shellTerms_defTerm` (the terms of the defect are `ShellTerms` with the window `2`, the
   count `164 (2 r_in + 3) ^ 4` and the power `4`), `potTerm_facts` (the shell of a term of
   the potential is at most `M`, the term is continuous and reads the shells of its index),
   `card_potIndex_shell_le` (at most `100 (2 r_in + 3) ^ 4 (k + 1) ^ 4` terms of the potential
   have the shell `k`).

## The fields it works towards

The hypotheses `hQ0`, `hQp`, `hQm`, `hφ0`, `hφp`, `hφm`, `hg`, `hT`, `hTcard` of
`localStepData_of_frame_terms` (root 2200) at the three frames of a step of a curve, and
through it the local step data that `lawInTheDial_of_localStepData` (root 2195) takes.

## Domain of the theorems

Every compact connected simple group, every pair of lattices with `Nf = 2 Nc`, every punctured
ring group, every background and coarse field; the frame enters as the one identity of the
linear parts, and as the pair means of the background at the active coarse links for the
locality of the terms of the normalisers.
-/

set_option autoImplicit false

namespace Aperanton.RegionalChartPotentialAndItsDilationDefectAtAnExactFrameAsSumsOfTerms4D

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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. Two closure statements -/

/-- The difference of two functions that read a window of shells reads it. -/
theorem readsShells_sub (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) {lo hi : ℕ}
    {f f' : (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ}
    (h : ReadsShells L hNf z₀ r_in M H lo hi f) (h' : ReadsShells L hNf z₀ r_in M H lo hi f') :
    ReadsShells L hNf z₀ r_in M H lo hi (fun x ↦ f x - f' x) := by
  intro x x' hx
  change f x - f' x = f x' - f' x'
  rw [h x x' hx, h' x x' hx]

/-- A family of local terms with the same terms on its index set. -/
theorem ShellTerms.congr {L : IsCompactConnectedSimpleLieGroup G}
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {z₀ : Site4D Nc} {r_in M : ℕ}
    {H : Finset (Site4D Nc)} {w : ℕ} {ι : Type*} {S : Finset ι} {d : ι → ℕ}
    {g g' : ι → (Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) → ℝ}
    {N : ℝ} {P : ℕ} (h : ShellTerms L hNf z₀ r_in M H w S d g N P)
    (hgg : ∀ p ∈ S, g' p = g p) : ShellTerms L hNf z₀ r_in M H w S d g' N P :=
  ⟨fun p hp ↦ by
    rw [hgg p hp]
    exact h.1 p hp, h.2⟩

/-! ## Section 2. The potential in the dial at a vector of the frame -/

/-- The constant of the chart potential at a frame: minus `β` times the plaquette terms and
    the link actions at the centre of the chart, plus the logarithms of the normalisers there,
    minus the logarithms of the link kernels of the other coarse links. -/
def frameConst (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (S : Finset (Link4D Nc)) (a_ker β : ℝ)
    (V₀ : Link4D Nf → carrierRange L) (v : Link4D Nc → carrierRange L) : ℝ :=
  -(β * ∑ p : Plaquette4D Nf,
      matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V₀ 0) p)) -
    β * (∑ ℓ ∈ S,
      stapledLinkAct (matrixPlaq L) a_ker (blockFibreGroupField L Nc Nf V₀ 0) ℓ (v ℓ)) +
    (∑ ℓ ∈ S, Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
      (blockFibreGroupField L Nc Nf V₀ 0) ℓ)) -
    ∑ ℓ ∈ Sᶜ, Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) (a_ker * β) V₀ ℓ (v ℓ))

/-- **THE POTENTIAL IN THE DIAL AT A VECTOR OF THE FRAME.** On the chart of the whole lattice,
    at a chart vector `y` where the linear parts of the plaquette terms, of the link actions
    and of `2 a_ker` times the radii sum to zero: `β` times (minus Wilson's action at the
    coupling one, minus the link actions), plus the logarithms of the normalisers, is minus the
    sum of `β plaqTaylor2` over the plaquettes and of `β linkActT2 - normT2` over the links,
    plus the values at the centre of the chart. -/
theorem dialPotential_eq_terms (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (S : Finset (Link4D Nc)) (a_ker β : ℝ)
    (V₀ : Link4D Nf → carrierRange L) (v : Link4D Nc → carrierRange L) (K J : ℝ)
    (y : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hframe : (∑ p : Plaquette4D Nf, plaqLinear L Nc Nf V₀ p y) +
        (∑ ℓ ∈ S, linkActLinear L Nc Nf V₀ a_ker ℓ (v ℓ) y) -
        2 * a_ker * (∑ ℓ ∈ S,
          (fderiv ℂ (radHol L Nc Nf V₀ ℓ) 0 (fun i ↦ ((y i : ℝ) : ℂ))).re) = 0) :
    β * (-wilsonAction4D (matrixPlaq L) 1 (blockFibreGroupField L Nc Nf V₀ y) -
          ∑ ℓ ∈ S, stapledLinkAct (matrixPlaq L) a_ker (blockFibreGroupField L Nc Nf V₀ y) ℓ
            (v ℓ)) +
        ∑ ℓ ∈ S, Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
          (blockFibreGroupField L Nc Nf V₀ y) ℓ) - K - J =
      -((∑ p : Plaquette4D Nf, β * plaqTaylor2 L Nc Nf V₀ p y) +
          ∑ ℓ ∈ S, (β * linkActT2 L Nc Nf V₀ a_ker ℓ (v ℓ) y -
            normT2 L Nc Nf V₀ (a_ker * β) ℓ y)) +
        (-(β * ∑ p : Plaquette4D Nf,
            matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V₀ 0) p)) -
          β * (∑ ℓ ∈ S,
            stapledLinkAct (matrixPlaq L) a_ker (blockFibreGroupField L Nc Nf V₀ 0) ℓ (v ℓ)) +
          (∑ ℓ ∈ S, Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
            (blockFibreGroupField L Nc Nf V₀ 0) ℓ)) - K) + -J := by
  have eP : wilsonAction4D (matrixPlaq L) 1 (blockFibreGroupField L Nc Nf V₀ y) =
      (∑ p : Plaquette4D Nf, plaqTaylor2 L Nc Nf V₀ p y) +
        (∑ p : Plaquette4D Nf,
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V₀ 0) p)) +
        ∑ p : Plaquette4D Nf, plaqLinear L Nc Nf V₀ p y := by
    unfold wilsonAction4D
    rw [one_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold plaqTaylor2
    ring
  have eL : ∑ ℓ ∈ S, stapledLinkAct (matrixPlaq L) a_ker (blockFibreGroupField L Nc Nf V₀ y) ℓ
        (v ℓ) =
      (∑ ℓ ∈ S, linkActT2 L Nc Nf V₀ a_ker ℓ (v ℓ) y) +
        (∑ ℓ ∈ S,
          stapledLinkAct (matrixPlaq L) a_ker (blockFibreGroupField L Nc Nf V₀ 0) ℓ (v ℓ)) +
        ∑ ℓ ∈ S, linkActLinear L Nc Nf V₀ a_ker ℓ (v ℓ) y := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    unfold linkActT2
    ring
  have eN : ∑ ℓ ∈ S, Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
        (blockFibreGroupField L Nc Nf V₀ y) ℓ) =
      (∑ ℓ ∈ S, normT2 L Nc Nf V₀ (a_ker * β) ℓ y) +
        (∑ ℓ ∈ S, Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
          (blockFibreGroupField L Nc Nf V₀ 0) ℓ)) +
        2 * (a_ker * β) * ∑ ℓ ∈ S,
          (fderiv ℂ (radHol L Nc Nf V₀ ℓ) 0 (fun i ↦ ((y i : ℝ) : ℂ))).re := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    unfold normT2
    ring
  have eS1 : ∑ p : Plaquette4D Nf, β * plaqTaylor2 L Nc Nf V₀ p y =
      β * ∑ p : Plaquette4D Nf, plaqTaylor2 L Nc Nf V₀ p y := (Finset.mul_sum _ _ _).symm
  have eS2 : ∑ ℓ ∈ S, (β * linkActT2 L Nc Nf V₀ a_ker ℓ (v ℓ) y -
        normT2 L Nc Nf V₀ (a_ker * β) ℓ y) =
      β * (∑ ℓ ∈ S, linkActT2 L Nc Nf V₀ a_ker ℓ (v ℓ) y) -
        ∑ ℓ ∈ S, normT2 L Nc Nf V₀ (a_ker * β) ℓ y := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [eP, eL, eN, eS1, eS2]
  linear_combination (-β) * hframe

/-! ## Section 3. The terms of the potential of a ring group at a frame -/

/-- The terms of the chart potential at a frame over the plaquettes and the coarse links:
    `β plaqTaylor2` at a plaquette, `β linkActT2 - normT2` at a coarse link. -/
def potTerm (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (a_ker β : ℝ) (V₀ : Link4D Nf → carrierRange L)
    (v : Link4D Nc → carrierRange L) :
    Plaquette4D Nf ⊕ Link4D Nc → (Fin (regBlockFibreDim L hNf Λ) → ℝ) → ℝ :=
  Sum.elim
    (fun p x ↦ β * plaqTaylor2 L Nc Nf V₀ p (embedRegChartVec L hNf Λ x))
    (fun ℓ x ↦ β * linkActT2 L Nc Nf V₀ a_ker ℓ (v ℓ) (embedRegChartVec L hNf Λ x) -
      normT2 L Nc Nf V₀ (a_ker * β) ℓ (embedRegChartVec L hNf Λ x))

/-- The index set of the terms of the potential of a ring group: the plaquettes of the ring
    and the active coarse links. -/
def potIndex {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) : Finset (Plaquette4D Nf ⊕ Link4D Nc) :=
  (ringPlaquettes hNf z₀ r_in M).disjSum
    (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H))

/-- The shell of a term of the potential. -/
def potShell {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in : ℕ) :
    Plaquette4D Nf ⊕ Link4D Nc → ℕ :=
  Sum.elim (plaqShell hNf z₀ r_in) (linkShell z₀ r_in)

/-- The sum of the terms of the potential over its index set. -/
theorem sum_potIndex (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc)) (a_ker β : ℝ)
    (V₀ : Link4D Nf → carrierRange L) (v : Link4D Nc → carrierRange L)
    (x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) :
    ∑ q ∈ potIndex hNf z₀ r_in M H,
        potTerm L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β V₀ v q x =
      (∑ p ∈ ringPlaquettes hNf z₀ r_in M, β * plaqTaylor2 L Nc Nf V₀ p
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) +
      ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H),
        (β * linkActT2 L Nc Nf V₀ a_ker ℓ (v ℓ)
            (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) -
          normT2 L Nc Nf V₀ (a_ker * β) ℓ
            (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) := by
  unfold potIndex potTerm
  rw [Finset.sum_disjSum]
  rfl

/-- **THE REGIONAL CHART POTENTIAL AT AN EXACT FRAME IS MINUS THE SUM OF ITS TERMS, PLUS THE
    CONSTANT OF THE FRAME, MINUS THE JACOBIAN SUM.** At a regional chart vector where the
    linear parts of the plaquette terms, of the link actions and of `2 a_ker` times the radii
    sum to zero. -/
theorem regPotential_eq_sum_potTerm (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (a_ker β : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G) (V : Link4D Nc → G)
    (x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ)
    (hframe : (∑ p : Plaquette4D Nf, plaqLinear L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
            W_bg W_out)) p
          (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) +
        (∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H), linkActLinear L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
            W_bg W_out)) a_ker ℓ
          (carrierOnto L (V ℓ)) (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) -
        2 * a_ker * (∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H),
          (fderiv ℂ (radHol L Nc Nf (nonTreeBgToGroupField L
            (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H) W_bg W_out)) ℓ) 0
            (fun i ↦ ((embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x i : ℝ) :
              ℂ))).re) = 0) :
    regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in M H) (a_ker * β) β
        W_bg W_out V x =
      -(∑ q ∈ potIndex hNf z₀ r_in M H,
          potTerm L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β
            (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
              W_bg W_out)) (fun ℓ ↦ carrierOnto L (V ℓ)) q x) +
        frameConst L Nc Nf (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H)) a_ker β
          (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
            W_bg W_out)) (fun ℓ ↦ carrierOnto L (V ℓ)) +
        -haarJacobianChartSum L Nc Nf
          (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) := by
  have hfield : regChartField L hNf (puncturedAnnulus4D z₀ r_in M H) W_bg W_out x =
      blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
          W_bg W_out)) (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) := rfl
  have eR : ∑ p ∈ ringPlaquettes hNf z₀ r_in M, β * plaqTaylor2 L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
          W_bg W_out)) p (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) =
      ∑ p : Plaquette4D Nf, β * plaqTaylor2 L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
          W_bg W_out)) p (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_plaqTaylor2_embed_eq L hNf z₀ r_in M H]
  rw [regStapledChartNegLogDensity_eq_dial, hfield, sum_potIndex, eR]
  unfold frameConst
  exact dialPotential_eq_terms L Nc Nf
    (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H)) a_ker β
    (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H) W_bg W_out))
    (fun ℓ ↦ carrierOnto L (V ℓ)) _ _
    (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) hframe

/-! ## Section 4. The terms of the dilation defect of a ring group at a frame -/

/-- The terms of the centred dilation defect at a frame: `-κ plaqDefectTerm` at a plaquette,
    `bracketT - κ linkActDefect` at a coarse link, `jacTerm` at a non-tree link. -/
def defTerm (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ : Finset (Site4D Nc)) (a_ker κ μ : ℝ) (V₀ : Link4D Nf → carrierRange L)
    (v : Link4D Nc → carrierRange L) :
    Plaquette4D Nf ⊕ (Link4D Nc ⊕ NonTreeLink4D Nc Nf) →
      (Fin (regBlockFibreDim L hNf Λ) → ℝ) → ℝ :=
  Sum.elim
    (fun p x ↦ -κ * plaqDefectTerm L Nc Nf V₀ p μ (embedRegChartVec L hNf Λ x))
    (Sum.elim
      (fun ℓ x ↦ bracketT L Nc Nf V₀ (a_ker * κ) μ ℓ (embedRegChartVec L hNf Λ x) -
        κ * linkActDefect L Nc Nf V₀ a_ker ℓ (v ℓ) μ (embedRegChartVec L hNf Λ x))
      (fun w x ↦ jacTerm L Nc Nf μ (nonTreeIndexEquiv Nc Nf w) (embedRegChartVec L hNf Λ x)))

/-- The index set of the terms of the defect of a ring group: the plaquettes of the ring, the
    active coarse links and the non-tree links of the ring. -/
def defIndex {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) :
    Finset (Plaquette4D Nf ⊕ (Link4D Nc ⊕ NonTreeLink4D Nc Nf)) :=
  (ringPlaquettes hNf z₀ r_in M).disjSum
    ((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H)).disjSum
      (ringNonTree hNf z₀ r_in M))

/-- The shell of a term of the defect. -/
def defShell {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in : ℕ) :
    Plaquette4D Nf ⊕ (Link4D Nc ⊕ NonTreeLink4D Nc Nf) → ℕ :=
  Sum.elim (plaqShell hNf z₀ r_in) (Sum.elim (linkShell z₀ r_in) (ntShell hNf z₀ r_in))

/-- The sum of the terms of the defect over its index set. -/
theorem sum_defIndex (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in M : ℕ) (H : Finset (Site4D Nc)) (a_ker κ μ : ℝ)
    (V₀ : Link4D Nf → carrierRange L) (v : Link4D Nc → carrierRange L)
    (x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) :
    ∑ q ∈ defIndex hNf z₀ r_in M H,
        defTerm L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ V₀ v q x =
      (∑ p ∈ ringPlaquettes hNf z₀ r_in M, -κ * plaqDefectTerm L Nc Nf V₀ p μ
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) +
      ((∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H),
        (bracketT L Nc Nf V₀ (a_ker * κ) μ ℓ
            (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) -
          κ * linkActDefect L Nc Nf V₀ a_ker ℓ (v ℓ) μ
            (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x))) +
        ∑ w ∈ ringNonTree hNf z₀ r_in M, jacTerm L Nc Nf μ (nonTreeIndexEquiv Nc Nf w)
          (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) := by
  unfold defIndex defTerm
  rw [Finset.sum_disjSum, Finset.sum_disjSum]
  rfl

/-- **THE CENTRED DILATION DEFECT OF THE REGIONAL CHART POTENTIAL AT AN EXACT FRAME IS THE SUM
    OF ITS TERMS** over the plaquettes of the ring, the active coarse links and the non-tree
    links of the ring. -/
theorem famDefect_eq_sum_defTerm (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (a_ker κ μ : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H) → G) (V : Link4D Nc → G)
    (x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ)
    (hframe : (∑ p : Plaquette4D Nf, plaqLinear L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
            W_bg W_out)) p
          (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) +
        (∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H), linkActLinear L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
            W_bg W_out)) a_ker ℓ
          (carrierOnto L (V ℓ)) (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) -
        2 * a_ker * (∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H),
          (fderiv ℂ (radHol L Nc Nf (nonTreeBgToGroupField L
            (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H) W_bg W_out)) ℓ) 0
            (fun i ↦ ((embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x i : ℝ) :
              ℂ))).re) = 0) :
    famDefect (regPotentialFam L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker W_bg W_out V)
        κ μ x =
      ∑ q ∈ defIndex hNf z₀ r_in M H,
        defTerm L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ
          (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
            W_bg W_out)) (fun ℓ ↦ carrierOnto L (V ℓ)) q x := by
  have e1 := sum_plaqDefectTerm_embed_eq L hNf z₀ r_in M H
    (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H) W_bg W_out))
    μ x
  have e3 := neg_jacobianSum_smul_sub_embed_eq L hNf z₀ r_in M H μ x
  have e2 : ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H),
        (normBracket L Nc Nf (nonTreeBgToGroupField L
              (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H) W_bg W_out))
              (a_ker * κ) μ ℓ (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) -
            κ * linkActDefect L Nc Nf (nonTreeBgToGroupField L
              (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H) W_bg W_out))
              a_ker ℓ (carrierOnto L (V ℓ)) μ
              (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) +
            2 * (a_ker * κ) * (μ * (μ - 1)) *
              (fderiv ℂ (radHol L Nc Nf (nonTreeBgToGroupField L
                (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H) W_bg W_out)) ℓ) 0
                (fun i ↦ ((embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x i : ℝ) :
                  ℂ))).re) =
      ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H),
        (bracketT L Nc Nf (nonTreeBgToGroupField L
              (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H) W_bg W_out))
              (a_ker * κ) μ ℓ (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) -
          κ * linkActDefect L Nc Nf (nonTreeBgToGroupField L
              (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H) W_bg W_out))
              a_ker ℓ (carrierOnto L (V ℓ)) μ
              (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    unfold bracketT
    ring
  have e4 : ∑ p ∈ ringPlaquettes hNf z₀ r_in M, -κ * plaqDefectTerm L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
          W_bg W_out)) p μ (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) =
      -(κ * ∑ p ∈ ringPlaquettes hNf z₀ r_in M, plaqDefectTerm L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in M H)
          W_bg W_out)) p μ (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) := by
    rw [← Finset.mul_sum]
    ring
  rw [famDefect_regPotentialFam_eq_local_terms L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ
    μ W_bg W_out V x hframe, sum_defIndex, e1, e2, e4, ← e3]
  ring

/-! ## Section 5. The families of the terms: shells, continuity, counts -/

/-- **THE TERMS OF THE DEFECT AT A FRAME ARE A FAMILY OF LOCAL TERMS**, with the window `2`,
    the count `164 (2 r_in + 3) ^ 4` and the power `4`, where the pair means of the background
    at the active coarse links are at least one. -/
theorem shellTerms_defTerm (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (a_ker κ μ : ℝ) (V₀ : Link4D Nf → carrierRange L)
    (v : Link4D Nc → carrierRange L)
    (hbg : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H),
      1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V₀ 0) ℓ) :
    ShellTerms L hNf z₀ r_in M H 2 (defIndex hNf z₀ r_in M H) (defShell hNf z₀ r_in)
      (defTerm L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker κ μ V₀ v)
      (164 * (2 * (r_in : ℝ) + 3) ^ 4) 4 := by
  have hp := shellTerms_plaqDefect L hNf z₀ r_in M H V₀ (-κ) μ
  have hl := shellTerms_activeLinks L hNf z₀ r_in M H (w := 2) (by norm_num)
    (fun ℓ y ↦ bracketT L Nc Nf V₀ (a_ker * κ) μ ℓ y -
      κ * linkActDefect L Nc Nf V₀ a_ker ℓ (v ℓ) μ y)
    (fun ℓ hℓ ↦ ReadsTwoBlocks.sub (readsTwoBlocks_bracketT L hNf V₀ (a_ker * κ) μ ℓ
        (hbg ℓ hℓ))
      (ReadsTwoBlocks.const_mul (readsTwoBlocks_linkActDefect L hNf V₀ a_ker ℓ (v ℓ) μ) κ))
    (fun ℓ _ ↦ (continuous_bracketT_embed L hNf (puncturedAnnulus4D z₀ r_in M H) V₀
        (a_ker * κ) μ ℓ).sub
      (continuous_const.mul (continuous_linkActDefect_embed L hNf
        (puncturedAnnulus4D z₀ r_in M H) V₀ a_ker ℓ (v ℓ) μ)))
  have hj := ShellTerms.congr (shellTerms_jacTerm L hNf z₀ r_in M H 2 1 μ)
    (g' := fun w x ↦ jacTerm L Nc Nf μ (nonTreeIndexEquiv Nc Nf w)
      (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x))
    (fun w _ ↦ funext fun x ↦ (one_mul _).symm)
  have hall := ShellTerms.disjSum hp (ShellTerms.disjSum hl hj)
  have h0 : (0 : ℝ) ≤ 96 * (2 * (r_in : ℝ) + 3) ^ 4 +
      (4 * (2 * (r_in : ℝ) + 3) ^ 4 + 64 * (2 * (r_in : ℝ) + 3) ^ 4) := by positivity
  exact ShellTerms.mono hall h0 (le_of_eq (by ring)) le_rfl

/-- **The terms of the potential at a frame**: the shell of a term is at most `M`, the term is
    continuous, and it reads the shells of its index, where the pair means of the background
    at the active coarse links are at least one. -/
theorem potTerm_facts (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (a_ker β : ℝ) (V₀ : Link4D Nf → carrierRange L)
    (v : Link4D Nc → carrierRange L)
    (hbg : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in M H),
      1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V₀ 0) ℓ) :
    ∀ q ∈ potIndex hNf z₀ r_in M H, potShell hNf z₀ r_in q ≤ M ∧
      Continuous (potTerm L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β V₀ v q) ∧
      ReadsShells L hNf z₀ r_in M H (potShell hNf z₀ r_in q) (potShell hNf z₀ r_in q + 2)
        (potTerm L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β V₀ v q) := by
  unfold potIndex
  refine forall_mem_disjSum
    (C := fun q ↦ potShell hNf z₀ r_in q ≤ M ∧
      Continuous (potTerm L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β V₀ v q) ∧
      ReadsShells L hNf z₀ r_in M H (potShell hNf z₀ r_in q) (potShell hNf z₀ r_in q + 2)
        (potTerm L hNf (puncturedAnnulus4D z₀ r_in M H) a_ker β V₀ v q))
    (fun p hp ↦ ?_) (fun ℓ hℓ ↦ ?_)
  · refine ⟨?_, ?_, ?_⟩
    · unfold ringPlaquettes at hp
      obtain ⟨-, -, h2⟩ := Finset.mem_filter.mp hp
      change plaqShell hNf z₀ r_in p ≤ M
      unfold plaqShell
      omega
    · change Continuous fun x : Fin (regBlockFibreDim L hNf
          (puncturedAnnulus4D z₀ r_in M H)) → ℝ ↦ β * plaqTaylor2 L Nc Nf V₀ p
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)
      exact continuous_const.mul
        (continuous_plaqTaylor2_embed L hNf (puncturedAnnulus4D z₀ r_in M H) V₀ p)
    · intro x x' h
      have h' : plaqTaylor2 L Nc Nf V₀ p
          (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) =
          plaqTaylor2 L Nc Nf V₀ p
            (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x') :=
        readsShells_plaqTaylor2 L hNf z₀ r_in M H V₀ p x x' h
      change β * _ = β * _
      rw [h']
  · refine ⟨linkShell_le_of_mem_active z₀ r_in M H hℓ, ?_, ?_⟩
    · change Continuous fun x : Fin (regBlockFibreDim L hNf
          (puncturedAnnulus4D z₀ r_in M H)) → ℝ ↦
        β * linkActT2 L Nc Nf V₀ a_ker ℓ (v ℓ)
            (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) -
          normT2 L Nc Nf V₀ (a_ker * β) ℓ
            (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)
      exact (continuous_const.mul (continuous_linkActT2_embed L hNf
        (puncturedAnnulus4D z₀ r_in M H) V₀ a_ker ℓ (v ℓ))).sub
        (continuous_normT2_embed L hNf (puncturedAnnulus4D z₀ r_in M H) V₀ (a_ker * β) ℓ)
    · exact readsShells_mono L hNf z₀ r_in M H le_rfl (Nat.add_le_add_left (by norm_num) _)
        (readsShells_of_readsTwoBlocks L hNf z₀ r_in M H ℓ
          (ReadsTwoBlocks.sub
            (ReadsTwoBlocks.const_mul (readsTwoBlocks_linkActT2 L hNf V₀ a_ker ℓ (v ℓ)) β)
            (readsTwoBlocks_normT2 L hNf V₀ (a_ker * β) ℓ (hbg ℓ hℓ))))

/-- At most `100 (2 r_in + 3) ^ 4 (k + 1) ^ 4` terms of the potential have the shell `k`. -/
theorem card_potIndex_shell_le {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc)
    (r_in M : ℕ) (H : Finset (Site4D Nc)) (k : ℕ) :
    (((potIndex hNf z₀ r_in M H).filter fun q ↦ potShell hNf z₀ r_in q = k).card : ℝ) ≤
      100 * (2 * (r_in : ℝ) + 3) ^ 4 * ((k : ℝ) + 1) ^ 4 := by
  unfold potIndex potShell
  rw [filter_elim_disjSum, Finset.card_disjSum, Nat.cast_add]
  have h1 := card_ringPlaquettes_shell_le hNf z₀ r_in M k
  have h2 := card_activeLinks_shell_le z₀ r_in M k H
  have e : (100 : ℝ) * (2 * (r_in : ℝ) + 3) ^ 4 * ((k : ℝ) + 1) ^ 4 =
      96 * (2 * (r_in : ℝ) + 3) ^ 4 * ((k : ℝ) + 1) ^ 4 +
        4 * (2 * (r_in : ℝ) + 3) ^ 4 * ((k : ℝ) + 1) ^ 4 := by ring
  rw [e]
  exact add_le_add h1 h2

end

end Aperanton.RegionalChartPotentialAndItsDilationDefectAtAnExactFrameAsSumsOfTerms4D
