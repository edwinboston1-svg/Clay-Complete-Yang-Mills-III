/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LinkActionOfTheKernelAtAMovedFrameAsATermOfTheDoubledChart4D
import Aperanton.RadiusOfThePathsOfACoarseLinkAndItsLogarithmOverOneTwoAndThreeBackgrounds4D

/-!
# The radius of the paths of a coarse link at a moved frame as a term of the doubled chart

Namespace
`Aperanton.RadiusOfThePathsOfACoarseLinkAtAMovedFrameAsATermOfTheDoubledChart4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The mean over the pairs of the paths of a coarse link `pathPairMean` with the plaquette
function `matrixPlaq L` of the carrier and the words of the pairs of the paths (root 2109),
the radius of the paths `chartPathRadius` and `radHol` (root 2111), at the chart field of a
background that is itself the chart field of a background at a real chart vector (the frame
moved by that vector); the letters of the doubled chart for the paths (roots 2170, 2178), the
root of half and its logarithm on a disc (root 2126), the mask of a chart vector by the two
blocks of a coarse link (root 2166), the real functionals of a term (root 2175).

## What it proves

1. `re_fderiv_zero_congr_fun_ev`: two terms with one real part on a real ray near the centre
   have one real linear part along it. `dblGauge` (the sum of the gauges of the links of the
   two parts of a point of the doubled chart), `dblGauge_nonneg`, `dblGauge_smul`,
   `dblGauge_add_le`.
2. `dblFwdPathCore` (twenty letters), `chartWordVal_fwdPathLetters_moved`,
   `dblPairLetters` (forty letters), `length_dblPairLetters`,
   `chartWordVal_pairLetters_moved`: THE WORD OF A PAIR OF PATHS AT A MOVED FRAME IS A WORD
   OF FORTY LETTERS OF THE DOUBLED CHART; `doubledLetter_dblFwdPathCore`,
   `doubledLetter_dblPairLetters`.
3. `pairMeanDbl` (the mean over the pairs at a moved frame, on the doubled chart),
   `pairMeanDbl_ofReal_move`, `differentiable_pairMeanDbl`, `norm_dblPairWordTrace_le`,
   `norm_pairMeanDbl_le` (`pairBound d = 6 d` where `dblGauge ≤ 1 / 84`),
   `pairMeanDbl_zero`, `radBallDbl d = 1 / (2016 d)`, `radBallDbl_pos`, `radBallDbl_le`,
   `norm_pairMeanDbl_sub_centre_le` (within `1 / 2` of its value at the centre where
   `dblGauge ≤ radBallDbl d`).
4. `radDbl`, `logRadDbl` (the radius of the paths at a moved frame and its logarithm, on the
   doubled chart), `radDbl_ofReal_move`, `logRadDbl_ofReal_move` (their slices at a real move
   are `radHol` and `logRadHol` of root 2111 at the moved frame), `radDblBound`,
   `logRadDblBound`, `radDbl_ball`, `logRadDbl_ball`: FOR A BACKGROUND WHOSE PAIR MEAN IS AT
   LEAST ONE, WHERE THE GAUGES OF THE LINKS OF THE MOVE AND OF THE CHART VECTOR SUM TO AT
   MOST `radBallDbl d`, BOTH ARE DIFFERENTIABLE AND AT MOST `sqrt ((6 d + 1 / 2) / 2)` AND
   `((6 d + 1 / 2) / 2 + 8) / 2`; `radDbl_real`, `logRadDbl_real`: at a real move and a real
   chart vector they are the radius of the paths at the moved frame and its logarithm.
5. THE MOVE IS READ AT THE TWO BLOCKS OF THE COARSE LINK: `chartPathRadius_moved_mask`,
   `reVal_radDbl_mask`, `reVal_logRadDbl_mask`, `frameSlice_radDbl_eq`,
   `re_fderiv_radDbl_mask` (the real linear part of the slice of `radDbl` at the masked move
   is that of `radHol` at the moved frame), `frameSlice_radDbl_zero`,
   `frameSlice_dblLinkAct_zero`.

## The fields it works towards

The local terms `u±`, `u2`, `δ±`, `φ₂` of `LocalStepData` (root 2164) for the radii of the
paths of the active coarse links and their logarithms in the regional chart potential, by the
bounds of root 2175 at the gauge of the links on the ball `r₀ = radBallDbl d`. Through root
2164 the hypothesis `hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt`
(root 2066).

## Domain of the theorems

Every compact connected simple group `L`, every pair of lattices with `Nf = 2 Nc` where the
centre of the chart is named, every background whose pair mean at the coarse link is at least
one, every coarse link.
-/

set_option autoImplicit false

namespace Aperanton.RadiusOfThePathsOfACoarseLinkAtAMovedFrameAsATermOfTheDoubledChart4D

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
open Aperanton.TermsOnADoubledChartAndTheirDifferencesOverFramesByCauchyEstimates4D
open Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D
open Aperanton.ChangesOfThePlaquetteTermsBetweenFramesAsLocalTermsOfARingGroup4D
open Aperanton.RealBoundsOfATermOfTheDoubledChartOverTwoAndThreeFrames4D
open Aperanton.MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D
open Aperanton.LinkActionOfTheKernelAtAMovedFrameAsATermOfTheDoubledChart4D
open Aperanton.RadiusOfThePathsOverSeveralBackgrounds4D (rootHalf logRootHalf rootHalf_disc
  rootHalf_ofReal logRootHalf_ofReal)

/-! ## Section 1. A real linear part from a ray near the centre, and the doubled gauge -/

/-- **Two terms with one real part on a real ray near the centre have one real linear part
    along it.** -/
theorem re_fderiv_zero_congr_fun_ev {D : ℕ} {W W' : (Fin D → ℂ) → ℂ}
    (hW : DifferentiableAt ℂ W 0) (hW' : DifferentiableAt ℂ W' 0) (y : Fin D → ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, (W (fun i ↦ (((t • y) i : ℝ) : ℂ))).re =
      (W' (fun i ↦ (((t • y) i : ℝ) : ℂ))).re) :
    (fderiv ℂ W 0 (fun i ↦ (y i : ℂ))).re = (fderiv ℂ W' 0 (fun i ↦ (y i : ℂ))).re :=
  (hasDerivAt_re_ray hW y).unique ((hasDerivAt_re_ray hW' y).congr_of_eventuallyEq h)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The gauge of a point of the doubled chart: the sum of the gauges of the links of its two
    parts. -/
def dblGauge (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (p : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ)) : ℝ :=
  linkGauge L Nc Nf p.1 + linkGauge L Nc Nf p.2

theorem dblGauge_nonneg (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (p : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ)) :
    0 ≤ dblGauge L Nc Nf p :=
  add_nonneg (linkGauge_nonneg L Nc Nf _) (linkGauge_nonneg L Nc Nf _)

theorem dblGauge_smul (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (z : ℂ)
    (p : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ)) :
    dblGauge L Nc Nf (z • p) = ‖z‖ * dblGauge L Nc Nf p := by
  unfold dblGauge
  rw [Prod.smul_fst, Prod.smul_snd, linkGauge_smul, linkGauge_smul]
  ring

theorem dblGauge_add_le (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (p q : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ)) :
    dblGauge L Nc Nf (p + q) ≤ dblGauge L Nc Nf p + dblGauge L Nc Nf q := by
  unfold dblGauge
  rw [Prod.fst_add, Prod.snd_add]
  linarith [linkGauge_add_le L Nc Nf p.1 q.1, linkGauge_add_le L Nc Nf p.2 q.2]

/-! ## Section 2. The word of a pair of paths at a moved frame -/

/-- The twenty letters, on the doubled chart, of the stapled path of a coarse link at a moved
    frame. -/
def dblFwdPathCore (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    List (ChartLetter L.repDim
      ((Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ))) :=
  dblFwdTrans L Nc Nf V_bg (dblSite4D ℓ.1) η σ ++
    (movedLeft (fwdLetter L Nc Nf V_bg ((blockSite4D ℓ.1 η : Site4D Nf), ℓ.2)) ++
      (movedLeft (fwdLetter L Nc Nf V_bg
          (shiftSite4D (blockSite4D ℓ.1 η : Site4D Nf) ℓ.2, ℓ.2)) ++
        dblAdjTrans L Nc Nf V_bg (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ))

/-- The word of the stapled path at a moved frame is a word of the doubled chart. -/
theorem chartWordVal_fwdPathLetters_moved (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartWordVal (fwdPathLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) ℓ η σ) w =
      chartWordVal (dblFwdPathCore L Nc Nf V_bg ℓ η σ) ((fun i ↦ (dv i : ℂ)), w) := by
  unfold fwdPathLetters
  rw [chartWordVal_append, chartWordVal_append, chartWordVal_fwdTransLetters_moved,
    chartWordVal_adjTransLetters_moved, chartWordVal_cons, chartWordVal_cons, chartWordVal_nil,
    chartLetterVal_fwdLetter_moved, chartLetterVal_fwdLetter_moved, Matrix.mul_one]
  unfold dblFwdPathCore
  rw [chartWordVal_append, chartWordVal_append, chartWordVal_append]
  simp only [Matrix.mul_assoc]

theorem doubledLetter_dblFwdPathCore (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    ∀ l ∈ dblFwdPathCore L Nc Nf V_bg ℓ η σ, DoubledLetter (linkGauge L Nc Nf) l := by
  unfold dblFwdPathCore
  exact List.forall_mem_append.mpr ⟨doubledLetter_dblFwdTrans L Nc Nf V_bg _ η σ,
    List.forall_mem_append.mpr ⟨doubledLetter_movedLeft_fwd L Nc Nf V_bg _,
      List.forall_mem_append.mpr ⟨doubledLetter_movedLeft_fwd L Nc Nf V_bg _,
        doubledLetter_dblAdjTrans L Nc Nf V_bg _ η σ⟩⟩⟩

/-- The forty letters, on the doubled chart, of a pair of paths at a moved frame. -/
def dblPairLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (η' : Fin 4 → Bool) (σ' : Equiv.Perm (Fin 4)) :
    List (ChartLetter L.repDim
      ((Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ))) :=
  dblPathCore L Nc Nf V_bg ℓ η σ ++ dblFwdPathCore L Nc Nf V_bg ℓ η' σ'

theorem length_dblPairLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (η' : Fin 4 → Bool) (σ' : Equiv.Perm (Fin 4)) :
    (dblPairLetters L Nc Nf V_bg ℓ η σ η' σ').length = 40 := by
  unfold dblPairLetters dblPathCore dblFwdPathCore dblFwdTrans dblAdjTrans movedLeft
    movedRight
  rfl

/-- **THE WORD OF A PAIR OF PATHS AT A MOVED FRAME.** -/
theorem chartWordVal_pairLetters_moved (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (η' : Fin 4 → Bool) (σ' : Equiv.Perm (Fin 4))
    (dv : Fin (blockFibreDim L Nc Nf) → ℝ) (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartWordVal
        (pairLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) ℓ η σ η' σ') w =
      chartWordVal (dblPairLetters L Nc Nf V_bg ℓ η σ η' σ') ((fun i ↦ (dv i : ℂ)), w) := by
  have h1 : (((1 : carrierRange L).1.1) : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = 1 := rfl
  unfold pairLetters dblPairLetters
  rw [chartWordVal_append, chartWordVal_append, chartWordVal_pathLetters_moved,
    chartWordVal_fwdPathLetters_moved, h1, Matrix.mul_one]

theorem doubledLetter_dblPairLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (η' : Fin 4 → Bool) (σ' : Equiv.Perm (Fin 4)) :
    ∀ l ∈ dblPairLetters L Nc Nf V_bg ℓ η σ η' σ', DoubledLetter (linkGauge L Nc Nf) l := by
  unfold dblPairLetters
  exact List.forall_mem_append.mpr ⟨doubledLetter_dblPathCore L Nc Nf V_bg ℓ η σ,
    doubledLetter_dblFwdPathCore L Nc Nf V_bg ℓ η' σ'⟩

/-! ## Section 3. The mean over the pairs of the paths at a moved frame -/

/-- The mean over the pairs of the paths of a coarse link at a moved frame, on the doubled
    chart. -/
def pairMeanDbl (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (p : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ)) : ℂ :=
  ((1 / 192 ^ 2 : ℝ) : ℂ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    ∑ η' ∈ faceOffsets4D ℓ.2, ∑ σ' : Equiv.Perm (Fin 4),
      chartWordTrace (dblPairLetters L Nc Nf V_bg ℓ η σ η' σ') p

/-- **The slice of `pairMeanDbl` at a real move is the mean over the pairs at the moved
    frame.** -/
theorem pairMeanDbl_ofReal_move (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (dv : Fin (blockFibreDim L Nc Nf) → ℝ) (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    pairMeanDbl L Nc Nf V_bg ℓ ((fun i ↦ (dv i : ℂ)), w) =
      pairMeanHol L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) ℓ w := by
  unfold pairMeanDbl pairMeanHol
  refine congrArg (fun s : ℂ ↦ ((1 / 192 ^ 2 : ℝ) : ℂ) * s)
    (Finset.sum_congr rfl fun η _ ↦ Finset.sum_congr rfl fun σ _ ↦
      Finset.sum_congr rfl fun η' _ ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_)
  unfold chartWordTrace
  rw [chartWordVal_pairLetters_moved]

theorem differentiable_pairMeanDbl (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) :
    Differentiable ℂ (pairMeanDbl L Nc Nf V_bg ℓ) := by
  intro p
  unfold pairMeanDbl
  exact (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun η _ ↦
    DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.fun_sum fun η' _ ↦
      DifferentiableAt.fun_sum fun σ' _ ↦ differentiable_chartWordTrace _ p)

/-- Where the doubled gauge is at most `1 / 84` the trace of the doubled word of a pair of
    paths is at most `pairBound`. -/
theorem norm_dblPairWordTrace_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (η' : Fin 4 → Bool) (σ' : Equiv.Perm (Fin 4))
    (p : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ))
    (hp : dblGauge L Nc Nf p ≤ 1 / 84) :
    ‖chartWordTrace (dblPairLetters L Nc Nf V_bg ℓ η σ η' σ') p‖ ≤ pairBound L.repDim := by
  have hg0 : 0 ≤ dblGauge L Nc Nf p := dblGauge_nonneg L Nc Nf p
  have hl := doubledLetter_dblPairLetters L Nc Nf V_bg ℓ η σ η' σ'
  have hX : ∀ l ∈ dblPairLetters L Nc Nf V_bg ℓ η σ η' σ', ‖l.X p‖ ≤ dblGauge L Nc Nf p :=
    fun l hl' ↦ (hl l hl').2 p.1 p.2
  have h := norm_chartWordTrace_le_of_unitary (dblPairLetters L Nc Nf V_bg ℓ η σ η' σ')
    (fun l hl' ↦ (hl l hl').1) p hg0 (hp.trans (by norm_num)) hX
  rw [length_dblPairLetters] at h
  have hpow : (1 + 2 * dblGauge L Nc Nf p) ^ 40 ≤ 3 := by
    have h1 : 1 + 2 * dblGauge L Nc Nf p ≤ 43 / 42 := by linarith
    have h2 : (1 + 2 * dblGauge L Nc Nf p) ^ 40 ≤ (43 / 42 : ℝ) ^ 40 :=
      pow_le_pow_left₀ (by linarith) h1 40
    exact h2.trans (by norm_num)
  refine h.trans ?_
  unfold pairBound
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
    (traceNorm_nonneg _)

/-- **The bound of the mean over the pairs at a moved frame.** -/
theorem norm_pairMeanDbl_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (p : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ))
    (hp : dblGauge L Nc Nf p ≤ 1 / 84) :
    ‖pairMeanDbl L Nc Nf V_bg ℓ p‖ ≤ pairBound L.repDim := by
  unfold pairMeanDbl
  exact norm_pairAverage_le ℓ.2 _ fun η σ η' σ' ↦
    norm_dblPairWordTrace_le L Nc Nf V_bg ℓ η σ η' σ' p hp

/-- At the centre of the doubled chart `pairMeanDbl` is the mean over the pairs of the paths
    of the background. -/
theorem pairMeanDbl_zero (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc) :
    pairMeanDbl L Nc Nf V_bg ℓ 0 =
      ((pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ : ℝ) : ℂ) := by
  have h := pairMeanDbl_ofReal_move L Nc Nf V_bg ℓ (0 : Fin (blockFibreDim L Nc Nf) → ℝ) 0
  rw [ofReal_zero_chart, blockFibreGroupField_zero L hNf, pairMeanHol_zero] at h
  exact h

/-- The radius of the ball of the doubled gauge on which the radius of the paths at a moved
    frame is a term. -/
def radBallDbl (d : ℕ) : ℝ := 1 / (2016 * (d : ℝ))

theorem radBallDbl_pos {d : ℕ} (hd : 2 ≤ d) : 0 < radBallDbl d := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold radBallDbl
  exact one_div_pos.mpr (by linarith)

theorem radBallDbl_le {d : ℕ} (hd : 2 ≤ d) : radBallDbl d ≤ 1 / 84 := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold radBallDbl
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- On the ball of the doubled gauge of the radius `radBallDbl d` the mean over the pairs is
    within `1 / 2` of its value at the centre. -/
theorem norm_pairMeanDbl_sub_centre_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (p : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ))
    (hp : dblGauge L Nc Nf p ≤ radBallDbl L.repDim) :
    ‖pairMeanDbl L Nc Nf V_bg ℓ p - pairMeanDbl L Nc Nf V_bg ℓ 0‖ ≤ 1 / 2 := by
  have hd2 : (2 : ℝ) ≤ L.repDim := by exact_mod_cast L.hrepDim
  have hd0 : (0 : ℝ) < 2016 * (L.repDim : ℝ) := by linarith
  have h0 : dblGauge L Nc Nf
      (0 : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ)) = 0 :=
    gauge_zero (dblGauge_smul L Nc Nf)
  have h2016 : dblGauge L Nc Nf p * (2016 * (L.repDim : ℝ)) ≤ 1 := by
    unfold radBallDbl at hp
    exact (le_div_iff₀ hd0).mp hp
  have hxv : dblGauge L Nc Nf
      (0 : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ)) +
      24 * (L.repDim : ℝ) * dblGauge L Nc Nf p ≤ 1 / 84 := by
    rw [h0, zero_add]
    nlinarith [h2016]
  have key := norm_sub_le_of_gauge (W := pairMeanDbl L Nc Nf V_bg ℓ)
    (N := dblGauge L Nc Nf) (dblGauge_smul L Nc Nf) (dblGauge_nonneg L Nc Nf)
    (dblGauge_add_le L Nc Nf) (r₀ := 1 / 84) (M := pairBound L.repDim)
    (fun q _ ↦ differentiable_pairMeanDbl L Nc Nf V_bg ℓ q)
    (fun q hq ↦ norm_pairMeanDbl_le L Nc Nf V_bg ℓ q hq)
    (by linarith : (2 : ℝ) ≤ 24 * (L.repDim : ℝ)) 0 p hxv
  have hd24 : (24 * (L.repDim : ℝ)) ≠ 0 := by
    have h : (0 : ℝ) < 24 * (L.repDim : ℝ) := by linarith
    exact h.ne'
  have e : 2 * pairBound L.repDim / (24 * (L.repDim : ℝ)) = 1 / 2 := by
    rw [pairBound_eq, div_eq_iff hd24]
    ring
  rw [zero_add, e] at key
  exact key

/-! ## Section 4. The radius of the paths at a moved frame and its logarithm -/

/-- The radius of the paths of a coarse link at a moved frame, on the doubled chart. -/
def radDbl (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (p : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ)) : ℂ :=
  rootHalf (pairMeanDbl L Nc Nf V_bg ℓ p)

/-- The logarithm of the radius of the paths of a coarse link at a moved frame, on the doubled
    chart. -/
def logRadDbl (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (p : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ)) : ℂ :=
  logRootHalf (pairMeanDbl L Nc Nf V_bg ℓ p)

/-- **The slice of `radDbl` at a real move is `radHol` at the moved frame.** -/
theorem radDbl_ofReal_move (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (dv : Fin (blockFibreDim L Nc Nf) → ℝ) (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    radDbl L Nc Nf V_bg ℓ ((fun i ↦ (dv i : ℂ)), w) =
      radHol L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) ℓ w := by
  unfold radDbl
  rw [pairMeanDbl_ofReal_move]
  rfl

/-- **The slice of `logRadDbl` at a real move is `logRadHol` at the moved frame.** -/
theorem logRadDbl_ofReal_move (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (dv : Fin (blockFibreDim L Nc Nf) → ℝ) (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    logRadDbl L Nc Nf V_bg ℓ ((fun i ↦ (dv i : ℂ)), w) =
      logRadHol L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) ℓ w := by
  unfold logRadDbl
  rw [pairMeanDbl_ofReal_move]
  rfl

/-- The bound of the radius of the paths at a moved frame on the ball of the doubled gauge. -/
def radDblBound (d : ℕ) : ℝ := Real.sqrt ((6 * (d : ℝ) + 1 / 2) / 2)

/-- The bound of the logarithm of the radius of the paths at a moved frame on the ball of the
    doubled gauge. -/
def logRadDblBound (d : ℕ) : ℝ := ((6 * (d : ℝ) + 1 / 2) / 2 + 8) / 2

/-- The centre value of the mean over the pairs is at most `pairBound`. -/
theorem pathPairMean_centre_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc) :
    pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ ≤
      6 * (L.repDim : ℝ) := by
  have h0 : dblGauge L Nc Nf
      (0 : (Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ)) = 0 :=
    gauge_zero (dblGauge_smul L Nc Nf)
  have h := norm_pairMeanDbl_le L Nc Nf V_bg ℓ 0 (by rw [h0]; norm_num)
  rw [pairMeanDbl_zero L hNf, Complex.norm_real, Real.norm_eq_abs, pairBound_eq] at h
  exact (le_abs_self _).trans h

/-- **THE RADIUS OF THE PATHS AT A MOVED FRAME ON THE BALL OF THE DOUBLED GAUGE.** For a
    background whose mean over the pairs of the paths is at least `1`, where the gauges of the
    links of the move and of the chart vector sum to at most `radBallDbl d`: `radDbl` is
    differentiable and at most `radDblBound d`. -/
theorem radDbl_ball (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (D w : Fin (blockFibreDim L Nc Nf) → ℂ)
    (h : linkGauge L Nc Nf D + linkGauge L Nc Nf w ≤ radBallDbl L.repDim) :
    DifferentiableAt ℂ (radDbl L Nc Nf V_bg ℓ) (D, w) ∧
      ‖radDbl L Nc Nf V_bg ℓ (D, w)‖ ≤ radDblBound L.repDim := by
  have hc := norm_pairMeanDbl_sub_centre_le L Nc Nf V_bg ℓ (D, w) h
  rw [pairMeanDbl_zero L hNf] at hc
  obtain ⟨⟨hd, hb⟩, -⟩ := rootHalf_disc hbg (pathPairMean_centre_le L hNf V_bg ℓ) hc
  refine ⟨?_, hb⟩
  have e : radDbl L Nc Nf V_bg ℓ = fun p ↦ rootHalf (pairMeanDbl L Nc Nf V_bg ℓ p) := rfl
  rw [e]
  exact hd.comp (D, w) (differentiable_pairMeanDbl L Nc Nf V_bg ℓ (D, w))

/-- **THE LOGARITHM OF THE RADIUS OF THE PATHS AT A MOVED FRAME ON THE BALL OF THE DOUBLED
    GAUGE**: differentiable and at most `logRadDblBound d`. -/
theorem logRadDbl_ball (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (D w : Fin (blockFibreDim L Nc Nf) → ℂ)
    (h : linkGauge L Nc Nf D + linkGauge L Nc Nf w ≤ radBallDbl L.repDim) :
    DifferentiableAt ℂ (logRadDbl L Nc Nf V_bg ℓ) (D, w) ∧
      ‖logRadDbl L Nc Nf V_bg ℓ (D, w)‖ ≤ logRadDblBound L.repDim := by
  have hc := norm_pairMeanDbl_sub_centre_le L Nc Nf V_bg ℓ (D, w) h
  rw [pairMeanDbl_zero L hNf] at hc
  obtain ⟨-, ⟨hd, hb⟩⟩ := rootHalf_disc hbg (pathPairMean_centre_le L hNf V_bg ℓ) hc
  refine ⟨?_, hb⟩
  have e : logRadDbl L Nc Nf V_bg ℓ =
      fun p ↦ logRootHalf (pairMeanDbl L Nc Nf V_bg ℓ p) := rfl
  rw [e]
  exact hd.comp (D, w) (differentiable_pairMeanDbl L Nc Nf V_bg ℓ (D, w))

/-- At a real move and a real chart vector of the ball of the doubled gauge the mean over the
    pairs of the paths at the moved frame is at least `1 / 2`. -/
theorem pathPairMean_moved_ge (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (dv x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (h : linkGauge L Nc Nf (fun i ↦ (dv i : ℂ)) + linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) ≤
      radBallDbl L.repDim) :
    1 / 2 ≤ pathPairMean (matrixPlaq L)
      (blockFibreGroupField L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) x) ℓ := by
  have hc := norm_pairMeanDbl_sub_centre_le L Nc Nf V_bg ℓ
    ((fun i ↦ (dv i : ℂ)), fun i ↦ (x i : ℂ)) h
  have hre := (Complex.abs_re_le_norm _).trans hc
  rw [Complex.sub_re, pairMeanDbl_zero L hNf, Complex.ofReal_re, pairMeanDbl_ofReal_move,
    pairMeanHol_ofReal, Complex.ofReal_re] at hre
  linarith [(abs_le.mp hre).1]

/-- **THE REAL VALUE OF `radDbl`.** At a real move and a real chart vector of the ball of the
    doubled gauge it is the radius of the paths at the moved frame. -/
theorem radDbl_real (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (dv x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (h : linkGauge L Nc Nf (fun i ↦ (dv i : ℂ)) + linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) ≤
      radBallDbl L.repDim) :
    radDbl L Nc Nf V_bg ℓ ((fun i ↦ (dv i : ℂ)), fun i ↦ (x i : ℂ)) =
      ((chartPathRadius L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) ℓ x : ℝ) : ℂ) := by
  have hg := pathPairMean_moved_ge L hNf V_bg ℓ hbg dv x h
  unfold radDbl
  rw [pairMeanDbl_ofReal_move, pairMeanHol_ofReal, rootHalf_ofReal (by linarith)]
  rfl

/-- **THE REAL VALUE OF `logRadDbl`.** At a real move and a real chart vector of the ball of
    the doubled gauge it is the logarithm of the radius of the paths at the moved frame. -/
theorem logRadDbl_real (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (dv x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (h : linkGauge L Nc Nf (fun i ↦ (dv i : ℂ)) + linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) ≤
      radBallDbl L.repDim) :
    logRadDbl L Nc Nf V_bg ℓ ((fun i ↦ (dv i : ℂ)), fun i ↦ (x i : ℂ)) =
      ((Real.log (chartPathRadius L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) ℓ x) : ℝ) :
        ℂ) := by
  have hg := pathPairMean_moved_ge L hNf V_bg ℓ hbg dv x h
  unfold logRadDbl
  rw [pairMeanDbl_ofReal_move, pairMeanHol_ofReal, logRootHalf_ofReal (by linarith)]
  rfl

/-! ## Section 5. The move is read at the two blocks of the coarse link -/

/-- The radius of the paths at the frame moved by the mask of a move by the two blocks of the
    coarse link is the radius at the frame moved by the move. -/
theorem chartPathRadius_moved_mask (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (dv x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    chartPathRadius L Nc Nf
        (blockFibreGroupField L Nc Nf V_bg (maskChart L Nc Nf (TwoBlock hNf ℓ) dv)) ℓ x =
      chartPathRadius L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) ℓ x := by
  have hU : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
      blockFibreGroupField L Nc Nf
          (blockFibreGroupField L Nc Nf V_bg (maskChart L Nc Nf (TwoBlock hNf ℓ) dv)) x e =
        blockFibreGroupField L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) x e :=
    fun e he ↦ blockFibreGroupField_congr_bg L Nc Nf _ _ x e
      (blockFibreGroupField_maskChart L Nc Nf V_bg (TwoBlock hNf ℓ) dv e (fun _ ↦ he))
  have h : pathPairMean (matrixPlaq L)
        (blockFibreGroupField L Nc Nf
          (blockFibreGroupField L Nc Nf V_bg (maskChart L Nc Nf (TwoBlock hNf ℓ) dv)) x) ℓ =
      pathPairMean (matrixPlaq L)
        (blockFibreGroupField L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) x) ℓ := by
    unfold pathPairMean
    refine congrArg (fun s : ℝ ↦ 1 / 192 ^ 2 * s) ?_
    refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦
      Finset.sum_congr rfl fun η' hη' ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
    rw [stapledPathHolonomy_congr_pair hNf ℓ hU hη σ,
      stapledPathHolonomy_congr_pair hNf ℓ hU hη' σ']
  unfold chartPathRadius rangePathRadius
  rw [h]

/-- **THE VALUE OF THE RADIUS AT THE MASKED MOVE.** -/
theorem reVal_radDbl_mask (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (dv x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (h : linkGauge L Nc Nf
          (fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ) dv i : ℝ) : ℂ)) +
        linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) ≤ radBallDbl L.repDim) :
    reVal (frameSlice (radDbl L Nc Nf V_bg ℓ) (maskChart L Nc Nf (TwoBlock hNf ℓ) dv)) x =
      chartPathRadius L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) ℓ x := by
  have h1 := radDbl_real L hNf V_bg ℓ hbg (maskChart L Nc Nf (TwoBlock hNf ℓ) dv) x h
  have e : reVal (frameSlice (radDbl L Nc Nf V_bg ℓ)
        (maskChart L Nc Nf (TwoBlock hNf ℓ) dv)) x =
      (radDbl L Nc Nf V_bg ℓ
        ((fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ) dv i : ℝ) : ℂ)),
          fun i ↦ (x i : ℂ))).re := rfl
  rw [e, h1, Complex.ofReal_re, chartPathRadius_moved_mask]

/-- **THE VALUE OF THE LOGARITHM OF THE RADIUS AT THE MASKED MOVE.** -/
theorem reVal_logRadDbl_mask (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (dv x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (h : linkGauge L Nc Nf
          (fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ) dv i : ℝ) : ℂ)) +
        linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) ≤ radBallDbl L.repDim) :
    reVal (frameSlice (logRadDbl L Nc Nf V_bg ℓ) (maskChart L Nc Nf (TwoBlock hNf ℓ) dv)) x =
      Real.log (chartPathRadius L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) ℓ x) := by
  have h1 := logRadDbl_real L hNf V_bg ℓ hbg (maskChart L Nc Nf (TwoBlock hNf ℓ) dv) x h
  have e : reVal (frameSlice (logRadDbl L Nc Nf V_bg ℓ)
        (maskChart L Nc Nf (TwoBlock hNf ℓ) dv)) x =
      (logRadDbl L Nc Nf V_bg ℓ
        ((fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ) dv i : ℝ) : ℂ)),
          fun i ↦ (x i : ℂ))).re := rfl
  rw [e, h1, Complex.ofReal_re, chartPathRadius_moved_mask]

/-- The slice of `radDbl` at a real move is `radHol` at the moved frame, as a function. -/
theorem frameSlice_radDbl_eq (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (dv : Fin (blockFibreDim L Nc Nf) → ℝ) :
    frameSlice (radDbl L Nc Nf V_bg ℓ) dv =
      radHol L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) ℓ := by
  funext w
  exact radDbl_ofReal_move L Nc Nf V_bg ℓ dv w

/-- The slice of `radDbl` at the move zero is `radHol` at the frame. -/
theorem frameSlice_radDbl_zero (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc) :
    frameSlice (radDbl L Nc Nf V_bg ℓ) 0 = radHol L Nc Nf V_bg ℓ := by
  have h := frameSlice_radDbl_eq L Nc Nf V_bg ℓ 0
  rw [blockFibreGroupField_zero L hNf] at h
  exact h

/-- The slice of `dblLinkAct` at the move zero is `linkActHol` at the frame. -/
theorem frameSlice_dblLinkAct_zero (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L) (a : ℝ)
    (ℓ : Link4D Nc) (v : carrierRange L) :
    frameSlice (dblLinkAct L Nc Nf V_bg a ℓ v.1.1) 0 = linkActHol L Nc Nf V_bg a ℓ v := by
  funext w
  have h := dblLinkAct_ofReal_move L Nc Nf V_bg a ℓ v 0 w
  rw [blockFibreGroupField_zero L hNf] at h
  exact h

/-- **THE REAL LINEAR PART OF THE RADIUS AT THE MASKED MOVE** is that of `radHol` at the moved
    frame, for a move and a mask of the gauge of the links at most `radBallDbl d / 2`. -/
theorem re_fderiv_radDbl_mask (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    (dv x : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hm : linkGauge L Nc Nf
        (fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ) dv i : ℝ) : ℂ)) ≤
      radBallDbl L.repDim / 2)
    (hd : linkGauge L Nc Nf (fun i ↦ (dv i : ℂ)) ≤ radBallDbl L.repDim / 2) :
    (fderiv ℂ (frameSlice (radDbl L Nc Nf V_bg ℓ) (maskChart L Nc Nf (TwoBlock hNf ℓ) dv)) 0
        (fun i ↦ (x i : ℂ))).re =
      (fderiv ℂ (radHol L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) ℓ) 0
        (fun i ↦ (x i : ℂ))).re := by
  have hR := radBallDbl_pos L.hrepDim
  have hW : ∀ D' w : Fin (blockFibreDim L Nc Nf) → ℂ,
      linkGauge L Nc Nf D' + linkGauge L Nc Nf w ≤ radBallDbl L.repDim →
      DifferentiableAt ℂ (radDbl L Nc Nf V_bg ℓ) (D', w) :=
    fun D' w h ↦ (radDbl_ball L hNf V_bg ℓ hbg D' w h).1
  have hd1 : DifferentiableAt ℂ
      (frameSlice (radDbl L Nc Nf V_bg ℓ) (maskChart L Nc Nf (TwoBlock hNf ℓ) dv)) 0 :=
    differentiableAt_frameSlice_zero (linkGauge_smul L Nc Nf) hW (by linarith)
  have hd2 : DifferentiableAt ℂ (frameSlice (radDbl L Nc Nf V_bg ℓ) dv) 0 :=
    differentiableAt_frameSlice_zero (linkGauge_smul L Nc Nf) hW (by linarith)
  rw [← frameSlice_radDbl_eq]
  refine re_fderiv_zero_congr_fun_ev hd1 hd2 x ?_
  have hG0 : 0 ≤ linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) := linkGauge_nonneg L Nc Nf _
  have hne : linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) + 1 ≠ 0 := by linarith
  have hε : 0 < radBallDbl L.repDim / (2 * (linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) + 1)) :=
    div_pos hR (by linarith)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have hsmall : |t| * linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) ≤ radBallDbl L.repDim / 2 := by
    have h1 : |t| * linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) ≤
        radBallDbl L.repDim / (2 * (linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) + 1)) *
          (linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) + 1) :=
      mul_le_mul ht.le (by linarith) hG0 hε.le
    have h2 : radBallDbl L.repDim / (2 * (linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) + 1)) *
        (linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) + 1) = radBallDbl L.repDim / 2 := by
      field_simp
    linarith
  have hgt : linkGauge L Nc Nf (fun i ↦ (((t • x) i : ℝ) : ℂ)) =
      |t| * linkGauge L Nc Nf (fun i ↦ (x i : ℂ)) := by
    rw [ofReal_smul_chart, linkGauge_smul, Complex.norm_real, Real.norm_eq_abs]
  have e1 := reVal_radDbl_mask L hNf V_bg ℓ hbg dv (t • x) (by rw [hgt]; linarith)
  have e2 := radDbl_real L hNf V_bg ℓ hbg dv (t • x) (by rw [hgt]; linarith)
  have e3 : (frameSlice (radDbl L Nc Nf V_bg ℓ) dv (fun i ↦ (((t • x) i : ℝ) : ℂ))).re =
      chartPathRadius L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) ℓ (t • x) := by
    change (radDbl L Nc Nf V_bg ℓ
      ((fun i ↦ (dv i : ℂ)), fun i ↦ (((t • x) i : ℝ) : ℂ))).re = _
    rw [e2, Complex.ofReal_re]
  exact e1.trans e3.symm

end

end Aperanton.RadiusOfThePathsOfACoarseLinkAtAMovedFrameAsATermOfTheDoubledChart4D
