/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
import Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D
import Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
import Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
/-!
# The dilation defect of the regional chart potential: words, normalisers and Jacobians

Namespace
`Aperanton.DilationDefectOfTheRegionalChartPotentialAsWordsNormalisersAndJacobians4D`.

## What it binds

`regStapledChartNegLogDensity_eq_dial`, `classicalChart`, `regChartField` of root 2113;
`famDefect` of root 2066; `negLogJac_eq_chartTerm`, `jacDefect` of root 2105;
`haarJacobianChartSum`.

## What it proves

For every compact connected simple Lie group in its carrier and every region:

1. `wordsChart`: the part of the regional chart potential that the words of the chart field
   carry, at the coupling one: minus Wilson's action, minus the link actions of the active
   coarse links at the sharpness `a_ker`. `classicalChart_eq_wordsChart_add`: the classical
   part is `wordsChart` plus the sum of the terms `g ℓ`.
2. `regPotentialFam`: the regional chart potential as a family in the dial, the coupling `κ`
   and the sharpness `a_ker κ`.
3. `famDefect_regPotentialFam`: THE CENTRED DILATION DEFECT OF THE REGIONAL CHART POTENTIAL at
   the dials `κ` and `μ ^ 2 κ` is
   `κ (wordsChart (μ x) - μ ^ 2 wordsChart x - (1 - μ ^ 2) wordsChart 0)`, plus the sum over
   the active coarse links of
   `log N (a_ker κ) (μ x) - log N (a_ker μ ^ 2 κ) x - (the same at 0)`, minus
   `J (μ x) - J x`. The link kernels of the coarse links that are not active leave in the
   centring.
4. `haarJacobianChartSum_smul_sub`: the change of the Jacobian sum along a ray is minus the
   sum over the links of `jacDefect 0 μ` of the slice of the link.

## The field it works towards

The hypotheses `hsup` and `hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root
2066) read `famDefect` of three families of potentials. (3) writes it for the regional chart
potential as three sums of local terms: the words (roots 2090, 2104: their dilation defects
and the changes of those along a line), the normalisers (root 2114 for SU(2): the bracket of
one link at `a = a_ker κ`), the Jacobians (root 2105 through (4)).

## Domain of the theorems

Every compact connected simple Lie group; every region; every `a_ker`, `κ`, `μ`. (4): chart
vectors whose slices and their multiples by `μ` are within `1 / 10`.
-/

set_option autoImplicit false

namespace Aperanton.DilationDefectOfTheRegionalChartPotentialAsWordsNormalisersAndJacobians4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.LawInTheDialOnTheBoxesOfTheFluctuationsForThreeFamiliesWithAMajorant4D
open Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D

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
open Aperanton.RegionalChartPairDeficitMeanAtAFreeHole4D

/-! ## Section 1. A sum of four centred terms -/

/-- A sum of differences of differences, as the sums of its four parts. -/
theorem sum_four_split {ι : Type*} (s : Finset ι) (a b c d : ι → ℝ) :
    ∑ i ∈ s, (a i - b i - (c i - d i)) =
      (∑ i ∈ s, a i) - (∑ i ∈ s, b i) - ((∑ i ∈ s, c i) - (∑ i ∈ s, d i)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. The centred dilation defect of the regional chart potential -/

/-- The part of the regional chart potential that the words of the chart field carry, at the
    coupling one: minus Wilson's action, minus the link actions of the active coarse links at
    the sharpness `a_ker`. -/
def wordsChart (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) : ℝ :=
  -wilsonAction4D (matrixPlaq L) 1 (regChartField L hNf Λ W_bg W_out x) -
    ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
      stapledLinkAct (matrixPlaq L) a_ker (regChartField L hNf Λ W_bg W_out x) ℓ
        (carrierOnto L (V ℓ))

/-- The classical part of the regional chart potential is the part of the words plus the sum
    over the active coarse links of the terms `g ℓ`. -/
theorem classicalChart_eq_wordsChart_add (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker : ℝ)
    (g : Link4D Nc → (Fin (regBlockFibreDim L hNf Λ) → ℝ) → ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    classicalChart L hNf Λ a_ker g W_bg W_out V x =
      wordsChart L hNf Λ a_ker W_bg W_out V x + ∑ ℓ ∈ regActiveCoarseLinks Nc Λ, g ℓ x := by
  unfold classicalChart wordsChart
  rw [Finset.sum_sub_distrib]
  ring

/-- The regional chart potential as a family in the dial: at the dial `κ` the coupling is `κ`
    and the sharpness of the kernel is `a_ker κ`. -/
def regPotentialFam (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) : ℝ → (Fin (regBlockFibreDim L hNf Λ) → ℝ) → ℝ :=
  fun κ x ↦ regStapledChartNegLogDensity L hNf Λ (a_ker * κ) κ W_bg W_out V x

/-- **THE CENTRED DILATION DEFECT OF THE REGIONAL CHART POTENTIAL.** At the dials `κ` and
    `μ ^ 2 κ`: `κ` times the defect of the part of the words, plus the sum over the active
    coarse links of the centred difference of the logarithms of the normalisers at the
    sharpnesses `a_ker κ` and `a_ker (μ ^ 2 κ)`, minus the change of the Jacobian sum along
    the ray. The logarithms of the link kernels of the coarse links that are not active leave
    in the centring. -/
theorem famDefect_regPotentialFam (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a_ker κ μ : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V : Link4D Nc → G) (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    famDefect (regPotentialFam L hNf Λ a_ker W_bg W_out V) κ μ x =
      κ * (wordsChart L hNf Λ a_ker W_bg W_out V (μ • x) -
          μ ^ 2 * wordsChart L hNf Λ a_ker W_bg W_out V x -
          (1 - μ ^ 2) * wordsChart L hNf Λ a_ker W_bg W_out V 0) +
        ∑ ℓ ∈ regActiveCoarseLinks Nc Λ,
          (Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * κ)
              (regChartField L hNf Λ W_bg W_out (μ • x)) ℓ) -
            Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * (μ ^ 2 * κ))
              (regChartField L hNf Λ W_bg W_out x) ℓ) -
            (Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * κ)
                (regChartField L hNf Λ W_bg W_out 0) ℓ) -
              Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L)
                (a_ker * (μ ^ 2 * κ)) (regChartField L hNf Λ W_bg W_out 0) ℓ))) -
        (haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ (μ • x)) -
          haarJacobianChartSum L Nc Nf (embedRegChartVec L hNf Λ x)) := by
  have e1 := regStapledChartNegLogDensity_eq_dial L hNf Λ a_ker κ W_bg W_out V (μ • x)
  have e2 := regStapledChartNegLogDensity_eq_dial L hNf Λ a_ker (μ ^ 2 * κ) W_bg W_out V x
  have e3 := regStapledChartNegLogDensity_eq_dial L hNf Λ a_ker κ W_bg W_out V 0
  have e4 := regStapledChartNegLogDensity_eq_dial L hNf Λ a_ker (μ ^ 2 * κ) W_bg W_out V 0
  rw [sum_four_split]
  unfold famDefect regPotentialFam wordsChart
  rw [e1, e2, e3, e4]
  ring

/-! ## Section 3. The Jacobian sum along a ray -/

/-- **THE CHANGE OF THE JACOBIAN SUM ALONG A RAY IS MINUS THE SUM OF THE DILATION DEFECTS OF THE
    TERMS OF THE LINKS.** For a chart vector whose slices and their multiples by `μ` have
    norms at most `1 / 10`. -/
theorem haarJacobianChartSum_smul_sub (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (μ : ℝ)
    (v : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hv : ∀ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
      ‖(WithLp.toLp 2 (coordBlockSlice v k) :
        EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ ≤ 1 / 10)
    (hμv : ∀ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
      ‖μ • (WithLp.toLp 2 (coordBlockSlice v k) :
        EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ ≤ 1 / 10) :
    haarJacobianChartSum L Nc Nf (μ • v) - haarJacobianChartSum L Nc Nf v =
      -∑ k : Fin (Fintype.card (NonTreeLink4D Nc Nf)),
        jacDefect (carrierRange L) (isClosed_carrierRange L) 0 μ
          (WithLp.toLp 2 (coordBlockSlice v k)) := by
  unfold haarJacobianChartSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have e : (WithLp.toLp 2 (coordBlockSlice (μ • v) k) :
      EuclideanSpace ℝ (Fin (blockFibreLieDim L))) =
      μ • (WithLp.toLp 2 (coordBlockSlice v k) :
        EuclideanSpace ℝ (Fin (blockFibreLieDim L))) := rfl
  have h1 := negLogJac_eq_chartTerm (carrierRange L) (isClosed_carrierRange L) (hμv k)
  have h2 := negLogJac_eq_chartTerm (carrierRange L) (isClosed_carrierRange L) (hv k)
  unfold jacDefect
  rw [zero_add, zero_add, ← h1, ← h2, e]
  ring

end Carrier

end

end Aperanton.DilationDefectOfTheRegionalChartPotentialAsWordsNormalisersAndJacobians4D
