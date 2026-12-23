/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
import Aperanton.TermsOnADoubledChartAndTheirDifferencesOverFramesByCauchyEstimates4D

/-!
# The word of a plaquette at a moved frame as a word of the doubled chart

Namespace
`Aperanton.WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

Letters and words on a complex chart (`ChartLetter`, `chartWordVal`, `chartWordTrace`,
root 2086) and the bound of a word of unitary letters (`UnitaryLetter`,
`norm_chartWordTrace_le_of_unitary`, root 2109); the letters `fwdLetter`, `adjLetter` of a
link of the chart field (root 2104) and the letters `plaqLetters` of a plaquette (root 2090);
`taylor2`, `frameDiff` and `frameDiff2` (root 2169).

## What it proves

1. `movedLeft l`, `movedRight l`: THE TWO LETTERS OF A LETTER AT A MOVED FRAME, on the doubled
   chart of the pairs (move of the frame, chart vector): `A exp (X D)`, `exp (X w) B` and
   `A exp (X w)`, `exp (X D) B`. `chartWordVal_movedLeft`, `chartWordVal_movedRight`, and at
   the move zero `chartWordVal_movedLeft_zero`, `chartWordVal_movedRight_zero`.
2. `DoubledLetter N l`: a letter of the doubled chart with unitary constant matrices whose
   exponent at `(D, w)` is at most `N D + N w`. `doubledLetter_movedLeft`,
   `doubledLetter_movedRight`; `norm_doubledWordTrace_le`: the trace of a word of such
   letters is at most `traceNorm d (2 ^ length ‖1‖)` where `N D + N w ≤ 1 / 2`.
3. `chartLetterVal_fwdLetter_moved`, `chartLetterVal_adjLetter_moved`: the letter of a link
   (of its adjoint) at the background `blockFibreGroupField V dv`, the chart field of the
   background `V` at the real chart vector `dv`, is the word `movedLeft` (`movedRight`) of
   the letter at `V`, at the point `(dv, w)` of the doubled chart.
4. `dblPlaqLetters`, `chartWordVal_plaqLetters_moved`, `chartWordVal_dblPlaqLetters_zero`,
   `chartWordTrace_plaqLetters_moved`, `chartWordTrace_dblPlaqLetters_zero`: THE WORD OF A
   PLAQUETTE AT A MOVED FRAME IS A WORD OF EIGHT LETTERS OF THE DOUBLED CHART, and at the move
   zero it is the word of the plaquette.
5. `plaqGauge`, `plaqGauge_smul`, `plaqGauge_nonneg`, `plaqGauge_add_le`,
   `plaqGauge_ofReal`, `plaqGauge_ofReal_le`: the gauge of a plaquette, the sum of the norms
   of the complexified chart vectors of its four links; at a real chart vector it is the sum
   of the norms of the chart vectors of the four links, at most `4 sqrt m r` on the box.
6. `doubledLetter_dblPlaqLetters`, `norm_dblPlaqTrace_le`: where
   `plaqGauge D + plaqGauge w ≤ 1 / 2` the trace of the doubled word of a plaquette is at
   most `traceNorm d (2 ^ 8 ‖1‖)`, a number that holds no background.
7. `plaqTaylor2`, `plaqTaylor2_eq_re_taylor2`, `plaqTaylor2_moved_sub`,
   `plaqDefectTerm_moved_sub`, `plaqTaylor2_moved_add_sub_two`,
   `plaqDefectTerm_moved_add_sub_two`: THE CHANGES OF A PLAQUETTE TERM BETWEEN FRAMES AS TERMS
   OF THE DOUBLED CHART. With `plaqTaylor2` the plaquette term less its value and its linear
   part at the centre of the chart: its change between the frame moved by `dv` and the frame
   is the real part of `taylor2 (frameDiff W₂ dv)`, the change of the dilation defect is the
   real part of `chartDefect (frameDiff W₂ dv) μ`, and the second differences over the frames
   moved by `dp`, `dm` and the frame are those of `frameDiff2 W₂ dp dm`,
   `W₂ = chartWordTrace (dblPlaqLetters V p)`.

## The fields it works towards

The local terms `u±`, `u2` of the changes of the potential and the changes `δ±`, `φ₂` of the
dilation defect in `LocalStepData` (root 2164), for the plaquette part of the regional chart
potential: with the bounds of root 2169 on `frameDiff` and `frameDiff2` at the gauge
`plaqGauge` (which reads the move of the frame at the four links of the plaquette alone)
and the bound of statement 6. Through root 2164 the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

1, 2: square complex matrices of every size and every complex chart. 3 to 7: compact
connected simple Lie groups in their carrier, every background with values in the matrix
range, every real chart vector as the move of the frame.
-/

set_option autoImplicit false

namespace Aperanton.WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D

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

/-! ## Section 1. The letters of a letter at a moved frame -/

section Abstract

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The two letters, on the doubled chart, of a letter whose frame is moved on the left of its
    exponential: `A exp (X D)` and `exp (X w) B`. -/
def movedLeft (l : ChartLetter d E) : List (ChartLetter d (E × E)) :=
  [⟨l.A, l.X.comp (ContinuousLinearMap.fst ℂ E E), 1⟩,
    ⟨1, l.X.comp (ContinuousLinearMap.snd ℂ E E), l.B⟩]

/-- The two letters, on the doubled chart, of a letter whose frame is moved on the right of
    its exponential: `A exp (X w)` and `exp (X D) B`. -/
def movedRight (l : ChartLetter d E) : List (ChartLetter d (E × E)) :=
  [⟨l.A, l.X.comp (ContinuousLinearMap.snd ℂ E E), 1⟩,
    ⟨1, l.X.comp (ContinuousLinearMap.fst ℂ E E), l.B⟩]

theorem chartWordVal_movedLeft (l : ChartLetter d E) (D w : E) :
    chartWordVal (movedLeft l) (D, w) =
      l.A * NormedSpace.exp (l.X D) * NormedSpace.exp (l.X w) * l.B := by
  unfold movedLeft
  rw [chartWordVal_cons, chartWordVal_cons, chartWordVal_nil]
  change l.A * NormedSpace.exp (l.X D) * 1 * (1 * NormedSpace.exp (l.X w) * l.B * 1) = _
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

theorem chartWordVal_movedRight (l : ChartLetter d E) (D w : E) :
    chartWordVal (movedRight l) (D, w) =
      l.A * NormedSpace.exp (l.X w) * NormedSpace.exp (l.X D) * l.B := by
  unfold movedRight
  rw [chartWordVal_cons, chartWordVal_cons, chartWordVal_nil]
  change l.A * NormedSpace.exp (l.X w) * 1 * (1 * NormedSpace.exp (l.X D) * l.B * 1) = _
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

/-- At the move zero the two letters of a letter are the letter. -/
theorem chartWordVal_movedLeft_zero (l : ChartLetter d E) (w : E) :
    chartWordVal (movedLeft l) ((0 : E), w) = chartLetterVal l w := by
  rw [chartWordVal_movedLeft, map_zero, NormedSpace.exp_zero, Matrix.mul_one]
  rfl

theorem chartWordVal_movedRight_zero (l : ChartLetter d E) (w : E) :
    chartWordVal (movedRight l) ((0 : E), w) = chartLetterVal l w := by
  rw [chartWordVal_movedRight, map_zero, NormedSpace.exp_zero, Matrix.mul_one]
  rfl

/-- A letter of the doubled chart with unitary constant matrices whose exponent at `(D, w)` is
    at most `N D + N w`. -/
def DoubledLetter (N : E → ℝ) (l : ChartLetter d (E × E)) : Prop :=
  UnitaryLetter l ∧ ∀ D w : E, ‖l.X (D, w)‖ ≤ N D + N w

theorem doubledLetter_movedLeft {N : E → ℝ} (hN0 : ∀ y : E, 0 ≤ N y) (l : ChartLetter d E)
    (hl : UnitaryLetter l) (hX : ∀ y : E, ‖l.X y‖ ≤ N y) :
    ∀ l₂ ∈ movedLeft l, DoubledLetter N l₂ := by
  unfold movedLeft
  refine List.forall_mem_cons.mpr ⟨⟨⟨hl.1, (Matrix.unitaryGroup (Fin d) ℂ).one_mem⟩,
    fun D w ↦ ?_⟩, List.forall_mem_cons.mpr ⟨⟨⟨(Matrix.unitaryGroup (Fin d) ℂ).one_mem, hl.2⟩,
      fun D w ↦ ?_⟩, fun _ h ↦ by simp at h⟩⟩
  · change ‖l.X D‖ ≤ N D + N w
    linarith [hX D, hN0 w]
  · change ‖l.X w‖ ≤ N D + N w
    linarith [hX w, hN0 D]

theorem doubledLetter_movedRight {N : E → ℝ} (hN0 : ∀ y : E, 0 ≤ N y) (l : ChartLetter d E)
    (hl : UnitaryLetter l) (hX : ∀ y : E, ‖l.X y‖ ≤ N y) :
    ∀ l₂ ∈ movedRight l, DoubledLetter N l₂ := by
  unfold movedRight
  refine List.forall_mem_cons.mpr ⟨⟨⟨hl.1, (Matrix.unitaryGroup (Fin d) ℂ).one_mem⟩,
    fun D w ↦ ?_⟩, List.forall_mem_cons.mpr ⟨⟨⟨(Matrix.unitaryGroup (Fin d) ℂ).one_mem, hl.2⟩,
      fun D w ↦ ?_⟩, fun _ h ↦ by simp at h⟩⟩
  · change ‖l.X w‖ ≤ N D + N w
    linarith [hX w, hN0 D]
  · change ‖l.X D‖ ≤ N D + N w
    linarith [hX D, hN0 w]

/-- **The trace of a word of letters of a doubled chart**, where `N D + N w ≤ 1 / 2`: at most
    `traceNorm d (2 ^ length ‖1‖)`. -/
theorem norm_doubledWordTrace_le {N : E → ℝ} (hN0 : ∀ y : E, 0 ≤ N y)
    (w₂ : List (ChartLetter d (E × E))) (hw : ∀ l ∈ w₂, DoubledLetter N l) (D w : E)
    (h : N D + N w ≤ 1 / 2) :
    ‖chartWordTrace w₂ (D, w)‖ ≤
      traceNorm d * (2 ^ w₂.length * ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖) := by
  have hn0 : 0 ≤ N D + N w := add_nonneg (hN0 D) (hN0 w)
  have h1 := norm_chartWordTrace_le_of_unitary w₂ (fun l hl ↦ (hw l hl).1) (D, w) hn0 h
    (fun l hl ↦ (hw l hl).2 D w)
  refine h1.trans ?_
  have hpow : (1 + 2 * (N D + N w)) ^ w₂.length ≤ 2 ^ w₂.length :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
    (traceNorm_nonneg _)

end Abstract

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. The letters of a link at a moved frame -/

/-- **The letter of a link at a moved frame.** At the background that is the chart field of
    `V_bg` at the real chart vector `dv`, the letter of a link is the word `movedLeft` of the
    letter at `V_bg`, at the point `(dv, w)` of the doubled chart. -/
theorem chartLetterVal_fwdLetter_moved (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (e : Link4D Nf) (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartLetterVal (fwdLetter L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) e) w =
      chartWordVal (movedLeft (fwdLetter L Nc Nf V_bg e)) ((fun i ↦ (dv i : ℂ)), w) := by
  rw [chartWordVal_movedLeft]
  change ((blockFibreGroupField L Nc Nf V_bg dv e).1.1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
      NormedSpace.exp (cplxExt (chartVecLin L Nc Nf e) w) * 1 =
    (V_bg e).1.1 * NormedSpace.exp (cplxExt (chartVecLin L Nc Nf e) (fun i ↦ (dv i : ℂ))) *
      NormedSpace.exp (cplxExt (chartVecLin L Nc Nf e) w) * 1
  rw [cplxExt_ofReal, chartField_link_matrix]

/-- **The letter of the adjoint of a link at a moved frame.** -/
theorem chartLetterVal_adjLetter_moved (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (e : Link4D Nf) (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartLetterVal (adjLetter L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) e) w =
      chartWordVal (movedRight (adjLetter L Nc Nf V_bg e)) ((fun i ↦ (dv i : ℂ)), w) := by
  rw [chartWordVal_movedRight]
  change 1 * NormedSpace.exp ((-cplxExt (chartVecLin L Nc Nf e)) w) *
      ((blockFibreGroupField L Nc Nf V_bg dv e).1.1 :
        Matrix (Fin L.repDim) (Fin L.repDim) ℂ)ᴴ =
    1 * NormedSpace.exp ((-cplxExt (chartVecLin L Nc Nf e)) w) *
      NormedSpace.exp (-(cplxExt (chartVecLin L Nc Nf e) (fun i ↦ (dv i : ℂ)))) *
      ((V_bg e).1.1)ᴴ
  rw [cplxExt_ofReal, chartField_link_matrix_conjTranspose]
  simp only [Matrix.mul_assoc]

/-! ## Section 3. The word of a plaquette at a moved frame -/

/-- The eight letters, on the doubled chart, of a plaquette at a moved frame. -/
def dblPlaqLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) :
    List (ChartLetter L.repDim
      ((Fin (blockFibreDim L Nc Nf) → ℂ) × (Fin (blockFibreDim L Nc Nf) → ℂ))) :=
  movedLeft (fwdLetter L Nc Nf V_bg (p.1, p.2.1.1)) ++
    (movedLeft (fwdLetter L Nc Nf V_bg (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ++
      (movedRight (adjLetter L Nc Nf V_bg (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ++
        movedRight (adjLetter L Nc Nf V_bg (p.1, p.2.1.2))))

/-- The letters of a plaquette are the letters of its two forward links and of the adjoints of
    its two backward links. -/
theorem plaqLetters_eq (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) :
    plaqLetters L Nc Nf V_bg p =
      [fwdLetter L Nc Nf V_bg (p.1, p.2.1.1),
        fwdLetter L Nc Nf V_bg (shiftSite4D p.1 p.2.1.1, p.2.1.2),
        adjLetter L Nc Nf V_bg (shiftSite4D p.1 p.2.1.2, p.2.1.1),
        adjLetter L Nc Nf V_bg (p.1, p.2.1.2)] := rfl

/-- **THE WORD OF A PLAQUETTE AT A MOVED FRAME IS A WORD OF THE DOUBLED CHART.** -/
theorem chartWordVal_plaqLetters_moved (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (dv : Fin (blockFibreDim L Nc Nf) → ℝ) (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartWordVal (plaqLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p) w =
      chartWordVal (dblPlaqLetters L Nc Nf V_bg p) ((fun i ↦ (dv i : ℂ)), w) := by
  rw [plaqLetters_eq, chartWordVal_cons, chartWordVal_cons, chartWordVal_cons,
    chartWordVal_cons, chartWordVal_nil, Matrix.mul_one]
  unfold dblPlaqLetters
  rw [chartWordVal_append, chartWordVal_append, chartWordVal_append,
    chartLetterVal_fwdLetter_moved, chartLetterVal_fwdLetter_moved,
    chartLetterVal_adjLetter_moved, chartLetterVal_adjLetter_moved]

/-- At the move zero the doubled word of a plaquette is the word of the plaquette. -/
theorem chartWordVal_dblPlaqLetters_zero (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartWordVal (dblPlaqLetters L Nc Nf V_bg p)
        ((0 : Fin (blockFibreDim L Nc Nf) → ℂ), w) =
      chartWordVal (plaqLetters L Nc Nf V_bg p) w := by
  rw [plaqLetters_eq, chartWordVal_cons, chartWordVal_cons, chartWordVal_cons,
    chartWordVal_cons, chartWordVal_nil, Matrix.mul_one]
  unfold dblPlaqLetters
  rw [chartWordVal_append, chartWordVal_append, chartWordVal_append,
    chartWordVal_movedLeft_zero, chartWordVal_movedLeft_zero, chartWordVal_movedRight_zero,
    chartWordVal_movedRight_zero]

theorem chartWordTrace_plaqLetters_moved (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (dv : Fin (blockFibreDim L Nc Nf) → ℝ) (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartWordTrace (plaqLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p) w =
      chartWordTrace (dblPlaqLetters L Nc Nf V_bg p) ((fun i ↦ (dv i : ℂ)), w) := by
  unfold chartWordTrace
  rw [chartWordVal_plaqLetters_moved]

theorem chartWordTrace_dblPlaqLetters_zero (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (w : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartWordTrace (dblPlaqLetters L Nc Nf V_bg p)
        ((0 : Fin (blockFibreDim L Nc Nf) → ℂ), w) =
      chartWordTrace (plaqLetters L Nc Nf V_bg p) w := by
  unfold chartWordTrace
  rw [chartWordVal_dblPlaqLetters_zero]

/-! ## Section 4. The gauge of a plaquette and the bound of its doubled word -/

/-- The gauge of a plaquette at a point of the complexified chart: the sum of the norms of the
    complexified chart vectors of its four links. -/
def plaqGauge (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (p : Plaquette4D Nf)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) : ℝ :=
  ‖cplxExt (chartVecLin L Nc Nf (p.1, p.2.1.1)) y‖ +
    ‖cplxExt (chartVecLin L Nc Nf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) y‖ +
    ‖cplxExt (chartVecLin L Nc Nf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) y‖ +
    ‖cplxExt (chartVecLin L Nc Nf (p.1, p.2.1.2)) y‖

theorem plaqGauge_nonneg (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (p : Plaquette4D Nf)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) : 0 ≤ plaqGauge L Nc Nf p y := by
  unfold plaqGauge
  positivity

theorem plaqGauge_smul (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (p : Plaquette4D Nf) (z : ℂ)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) :
    plaqGauge L Nc Nf p (z • y) = ‖z‖ * plaqGauge L Nc Nf p y := by
  unfold plaqGauge
  rw [map_smul, map_smul, map_smul, map_smul, norm_smul, norm_smul, norm_smul, norm_smul]
  ring

theorem plaqGauge_add_le (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (p : Plaquette4D Nf)
    (y y' : Fin (blockFibreDim L Nc Nf) → ℂ) :
    plaqGauge L Nc Nf p (y + y') ≤ plaqGauge L Nc Nf p y + plaqGauge L Nc Nf p y' := by
  unfold plaqGauge
  rw [map_add, map_add, map_add, map_add]
  linarith [norm_add_le (cplxExt (chartVecLin L Nc Nf (p.1, p.2.1.1)) y)
      (cplxExt (chartVecLin L Nc Nf (p.1, p.2.1.1)) y'),
    norm_add_le (cplxExt (chartVecLin L Nc Nf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) y)
      (cplxExt (chartVecLin L Nc Nf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) y'),
    norm_add_le (cplxExt (chartVecLin L Nc Nf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) y)
      (cplxExt (chartVecLin L Nc Nf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) y'),
    norm_add_le (cplxExt (chartVecLin L Nc Nf (p.1, p.2.1.2)) y)
      (cplxExt (chartVecLin L Nc Nf (p.1, p.2.1.2)) y')]

/-- At a real chart vector the gauge of a plaquette is the sum of the norms of the chart
    vectors of its four links. -/
theorem plaqGauge_ofReal (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (p : Plaquette4D Nf)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    plaqGauge L Nc Nf p (fun i ↦ (x i : ℂ)) =
      ‖blockFibreEuclField L Nc Nf x (p.1, p.2.1.1)‖ +
        ‖blockFibreEuclField L Nc Nf x (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖ +
        ‖blockFibreEuclField L Nc Nf x (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖ +
        ‖blockFibreEuclField L Nc Nf x (p.1, p.2.1.2)‖ := by
  unfold plaqGauge
  rw [cplxExt_ofReal, cplxExt_ofReal, cplxExt_ofReal, cplxExt_ofReal, norm_chartVecLin,
    norm_chartVecLin, norm_chartVecLin, norm_chartVecLin]

/-- On the box of the radius `r` the gauge of a plaquette is at most `4 sqrt m r`. -/
theorem plaqGauge_ofReal_le (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (p : Plaquette4D Nf) {r : ℝ} (hr0 : 0 ≤ r)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) :
    plaqGauge L Nc Nf p (fun i ↦ (x i : ℂ)) ≤
      4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) := by
  rw [plaqGauge_ofReal]
  have h1 := norm_blockFibreEuclField_le L Nc Nf x hr0 hx (p.1, p.2.1.1)
  have h2 := norm_blockFibreEuclField_le L Nc Nf x hr0 hx (shiftSite4D p.1 p.2.1.1, p.2.1.2)
  have h3 := norm_blockFibreEuclField_le L Nc Nf x hr0 hx (shiftSite4D p.1 p.2.1.2, p.2.1.1)
  have h4 := norm_blockFibreEuclField_le L Nc Nf x hr0 hx (p.1, p.2.1.2)
  linarith

/-- The eight letters of the doubled word of a plaquette are letters of the doubled chart at
    the gauge of the plaquette. -/
theorem doubledLetter_dblPlaqLetters (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) :
    ∀ l ∈ dblPlaqLetters L Nc Nf V_bg p, DoubledLetter (plaqGauge L Nc Nf p) l := by
  have hN0 := plaqGauge_nonneg L Nc Nf p
  have hu : ∀ e : Link4D Nf, UnitaryLetter (fwdLetter L Nc Nf V_bg e) := fun e ↦
    (linkLetter_fwdLetter L Nc Nf V_bg 0 e).1
  have hua : ∀ e : Link4D Nf, UnitaryLetter (adjLetter L Nc Nf V_bg e) := fun e ↦
    (linkLetter_adjLetter L Nc Nf V_bg 0 e).1
  have h1 : ∀ y : Fin (blockFibreDim L Nc Nf) → ℂ,
      ‖(fwdLetter L Nc Nf V_bg (p.1, p.2.1.1)).X y‖ ≤ plaqGauge L Nc Nf p y := by
    intro y
    change ‖cplxExt (chartVecLin L Nc Nf (p.1, p.2.1.1)) y‖ ≤ _
    unfold plaqGauge
    linarith [norm_nonneg (cplxExt (chartVecLin L Nc Nf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) y),
      norm_nonneg (cplxExt (chartVecLin L Nc Nf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) y),
      norm_nonneg (cplxExt (chartVecLin L Nc Nf (p.1, p.2.1.2)) y)]
  have h2 : ∀ y : Fin (blockFibreDim L Nc Nf) → ℂ,
      ‖(fwdLetter L Nc Nf V_bg (shiftSite4D p.1 p.2.1.1, p.2.1.2)).X y‖ ≤
        plaqGauge L Nc Nf p y := by
    intro y
    change ‖cplxExt (chartVecLin L Nc Nf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) y‖ ≤ _
    unfold plaqGauge
    linarith [norm_nonneg (cplxExt (chartVecLin L Nc Nf (p.1, p.2.1.1)) y),
      norm_nonneg (cplxExt (chartVecLin L Nc Nf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) y),
      norm_nonneg (cplxExt (chartVecLin L Nc Nf (p.1, p.2.1.2)) y)]
  have h3 : ∀ y : Fin (blockFibreDim L Nc Nf) → ℂ,
      ‖(adjLetter L Nc Nf V_bg (shiftSite4D p.1 p.2.1.2, p.2.1.1)).X y‖ ≤
        plaqGauge L Nc Nf p y := by
    intro y
    change ‖-(cplxExt (chartVecLin L Nc Nf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) y)‖ ≤ _
    rw [norm_neg]
    unfold plaqGauge
    linarith [norm_nonneg (cplxExt (chartVecLin L Nc Nf (p.1, p.2.1.1)) y),
      norm_nonneg (cplxExt (chartVecLin L Nc Nf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) y),
      norm_nonneg (cplxExt (chartVecLin L Nc Nf (p.1, p.2.1.2)) y)]
  have h4 : ∀ y : Fin (blockFibreDim L Nc Nf) → ℂ,
      ‖(adjLetter L Nc Nf V_bg (p.1, p.2.1.2)).X y‖ ≤ plaqGauge L Nc Nf p y := by
    intro y
    change ‖-(cplxExt (chartVecLin L Nc Nf (p.1, p.2.1.2)) y)‖ ≤ _
    rw [norm_neg]
    unfold plaqGauge
    linarith [norm_nonneg (cplxExt (chartVecLin L Nc Nf (p.1, p.2.1.1)) y),
      norm_nonneg (cplxExt (chartVecLin L Nc Nf (shiftSite4D p.1 p.2.1.1, p.2.1.2)) y),
      norm_nonneg (cplxExt (chartVecLin L Nc Nf (shiftSite4D p.1 p.2.1.2, p.2.1.1)) y)]
  unfold dblPlaqLetters
  exact List.forall_mem_append.mpr ⟨doubledLetter_movedLeft hN0 _ (hu _) h1,
    List.forall_mem_append.mpr ⟨doubledLetter_movedLeft hN0 _ (hu _) h2,
      List.forall_mem_append.mpr ⟨doubledLetter_movedRight hN0 _ (hua _) h3,
        doubledLetter_movedRight hN0 _ (hua _) h4⟩⟩⟩

/-- **THE BOUND OF THE DOUBLED WORD OF A PLAQUETTE.** Where the gauges of the plaquette at the
    move of the frame and at the chart vector sum to at most `1 / 2`, the trace of the doubled
    word is at most `traceNorm d (2 ^ 8 ‖1‖)`. -/
theorem norm_dblPlaqTrace_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (D w : Fin (blockFibreDim L Nc Nf) → ℂ)
    (h : plaqGauge L Nc Nf p D + plaqGauge L Nc Nf p w ≤ 1 / 2) :
    ‖chartWordTrace (dblPlaqLetters L Nc Nf V_bg p) (D, w)‖ ≤
      traceNorm L.repDim * (2 ^ 8 * ‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖) := by
  have key := norm_doubledWordTrace_le (plaqGauge_nonneg L Nc Nf p)
    (dblPlaqLetters L Nc Nf V_bg p) (doubledLetter_dblPlaqLetters L Nc Nf V_bg p) D w h
  have hlen : (dblPlaqLetters L Nc Nf V_bg p).length = 8 := rfl
  rw [hlen] at key
  exact key

/-! ## Section 5. The changes of a plaquette term between frames -/

/-- The plaquette term of the chart field less its value and its linear part at the centre of
    the chart. -/
def plaqTaylor2 (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (p : Plaquette4D Nf) (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p) -
    matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg 0) p) -
    plaqLinear L Nc Nf V_bg p x

/-- The plaquette term with no linear part is the real part of the remainder of the second
    order of the trace of the word of the plaquette. -/
theorem plaqTaylor2_eq_re_taylor2 (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    plaqTaylor2 L Nc Nf V_bg p x =
      (taylor2 (chartWordTrace (plaqLetters L Nc Nf V_bg p)) (fun i ↦ (x i : ℂ))).re := by
  have w2 := matrixPlaq_chartField_eq_re_chartWordTrace L Nc Nf V_bg x p
  have w3 := matrixPlaq_chartField_eq_re_chartWordTrace L Nc Nf V_bg 0 p
  rw [ofReal_zero_chart] at w3
  unfold plaqTaylor2 taylor2 plaqLinear
  rw [Complex.sub_re, Complex.sub_re, w2, w3]

/-- The slices of the trace of the doubled word of a plaquette: at the move `dv` the trace of
    the word at the moved frame, at the move zero the trace of the word. -/
theorem dblPlaqTrace_slice (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (dv : Fin (blockFibreDim L Nc Nf) → ℝ) :
    (fun w : Fin (blockFibreDim L Nc Nf) → ℂ ↦
        chartWordTrace (dblPlaqLetters L Nc Nf V_bg p) ((fun i ↦ (dv i : ℂ)), w)) =
      chartWordTrace (plaqLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p) := by
  funext w
  exact (chartWordTrace_plaqLetters_moved L Nc Nf V_bg p dv w).symm

theorem dblPlaqTrace_slice_zero (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) :
    (fun w : Fin (blockFibreDim L Nc Nf) → ℂ ↦
        chartWordTrace (dblPlaqLetters L Nc Nf V_bg p)
          ((0 : Fin (blockFibreDim L Nc Nf) → ℂ), w)) =
      chartWordTrace (plaqLetters L Nc Nf V_bg p) := by
  funext w
  exact chartWordTrace_dblPlaqLetters_zero L Nc Nf V_bg p w

/-- **THE CHANGE BETWEEN TWO FRAMES OF A PLAQUETTE TERM WITH NO LINEAR PART** is the real part of
    the remainder of the second order of the first difference over frames of the doubled
    word. -/
theorem plaqTaylor2_moved_sub (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (dv x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p x -
        plaqTaylor2 L Nc Nf V_bg p x =
      (taylor2 (frameDiff (chartWordTrace (dblPlaqLetters L Nc Nf V_bg p))
        (fun i ↦ (dv i : ℂ))) (fun i ↦ (x i : ℂ))).re := by
  have h1 := (differentiable_chartWordTrace
    (plaqLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p)) 0
  have h2 := (differentiable_chartWordTrace (plaqLetters L Nc Nf V_bg p)) 0
  have key := taylor2_sub h1 h2 (fun i ↦ (x i : ℂ))
  have e : frameDiff (chartWordTrace (dblPlaqLetters L Nc Nf V_bg p)) (fun i ↦ (dv i : ℂ)) =
      fun w ↦ chartWordTrace (plaqLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p) w -
        chartWordTrace (plaqLetters L Nc Nf V_bg p) w := by
    funext w
    unfold frameDiff
    rw [chartWordTrace_plaqLetters_moved, chartWordTrace_dblPlaqLetters_zero]
  rw [e, key, Complex.sub_re, plaqTaylor2_eq_re_taylor2, plaqTaylor2_eq_re_taylor2]

/-- **THE CHANGE BETWEEN TWO FRAMES OF THE DILATION DEFECT OF A PLAQUETTE TERM** is the real
    part of the dilation defect of the first difference over frames of the doubled word. -/
theorem plaqDefectTerm_moved_sub (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) (μ : ℝ)
    (dv x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    plaqDefectTerm L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p μ x -
        plaqDefectTerm L Nc Nf V_bg p μ x =
      (chartDefect (frameDiff (chartWordTrace (dblPlaqLetters L Nc Nf V_bg p))
        (fun i ↦ (dv i : ℂ))) μ (fun i ↦ (x i : ℂ))).re := by
  have h1 := (differentiable_chartWordTrace
    (plaqLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p)) 0
  have h2 := (differentiable_chartWordTrace (plaqLetters L Nc Nf V_bg p)) 0
  have key := chartDefect_sub h1 h2 μ (fun i ↦ (x i : ℂ))
  have e : frameDiff (chartWordTrace (dblPlaqLetters L Nc Nf V_bg p)) (fun i ↦ (dv i : ℂ)) =
      fun w ↦ chartWordTrace (plaqLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p) w -
        chartWordTrace (plaqLetters L Nc Nf V_bg p) w := by
    funext w
    unfold frameDiff
    rw [chartWordTrace_plaqLetters_moved, chartWordTrace_dblPlaqLetters_zero]
  rw [e, key, Complex.sub_re, plaqDefectTerm_eq_re_chartDefect,
    plaqDefectTerm_eq_re_chartDefect]

/-- **THE SECOND DIFFERENCE OVER THREE FRAMES OF A PLAQUETTE TERM WITH NO LINEAR PART** is the
    real part of the remainder of the second order of the second difference over frames of
    the doubled word. -/
theorem plaqTaylor2_moved_add_sub_two (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (dp dm x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V_bg dp) p x +
        plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V_bg dm) p x -
        2 * plaqTaylor2 L Nc Nf V_bg p x =
      (taylor2 (frameDiff2 (chartWordTrace (dblPlaqLetters L Nc Nf V_bg p))
        (fun i ↦ (dp i : ℂ)) (fun i ↦ (dm i : ℂ))) (fun i ↦ (x i : ℂ))).re := by
  have h1 := (differentiable_chartWordTrace
    (plaqLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dp) p)) 0
  have h2 := (differentiable_chartWordTrace
    (plaqLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dm) p)) 0
  have h0 := (differentiable_chartWordTrace (plaqLetters L Nc Nf V_bg p)) 0
  have key := taylor2_add_sub_two h1 h2 h0 (fun i ↦ (x i : ℂ))
  have e : frameDiff2 (chartWordTrace (dblPlaqLetters L Nc Nf V_bg p)) (fun i ↦ (dp i : ℂ))
      (fun i ↦ (dm i : ℂ)) =
      fun w ↦ chartWordTrace (plaqLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dp) p) w +
        chartWordTrace (plaqLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dm) p) w -
        2 * chartWordTrace (plaqLetters L Nc Nf V_bg p) w := by
    funext w
    unfold frameDiff2
    rw [chartWordTrace_plaqLetters_moved, chartWordTrace_plaqLetters_moved,
      chartWordTrace_dblPlaqLetters_zero]
  have e2 : ((2 : ℂ) * taylor2 (chartWordTrace (plaqLetters L Nc Nf V_bg p))
      (fun i ↦ (x i : ℂ))).re =
      2 * (taylor2 (chartWordTrace (plaqLetters L Nc Nf V_bg p)) (fun i ↦ (x i : ℂ))).re := by
    have e3 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [e3, Complex.re_ofReal_mul]
  rw [e, key, Complex.sub_re, Complex.add_re, e2, plaqTaylor2_eq_re_taylor2,
    plaqTaylor2_eq_re_taylor2, plaqTaylor2_eq_re_taylor2]

/-- **THE SECOND DIFFERENCE OVER THREE FRAMES OF THE DILATION DEFECT OF A PLAQUETTE TERM** is the
    real part of the dilation defect of the second difference over frames of the doubled
    word. -/
theorem plaqDefectTerm_moved_add_sub_two (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) (μ : ℝ)
    (dp dm x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    plaqDefectTerm L Nc Nf (blockFibreGroupField L Nc Nf V_bg dp) p μ x +
        plaqDefectTerm L Nc Nf (blockFibreGroupField L Nc Nf V_bg dm) p μ x -
        2 * plaqDefectTerm L Nc Nf V_bg p μ x =
      (chartDefect (frameDiff2 (chartWordTrace (dblPlaqLetters L Nc Nf V_bg p))
        (fun i ↦ (dp i : ℂ)) (fun i ↦ (dm i : ℂ))) μ (fun i ↦ (x i : ℂ))).re := by
  have h1 := (differentiable_chartWordTrace
    (plaqLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dp) p)) 0
  have h2 := (differentiable_chartWordTrace
    (plaqLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dm) p)) 0
  have h0 := (differentiable_chartWordTrace (plaqLetters L Nc Nf V_bg p)) 0
  have key := chartDefect_add_sub_two h1 h2 h0 μ (fun i ↦ (x i : ℂ))
  have e : frameDiff2 (chartWordTrace (dblPlaqLetters L Nc Nf V_bg p)) (fun i ↦ (dp i : ℂ))
      (fun i ↦ (dm i : ℂ)) =
      fun w ↦ chartWordTrace (plaqLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dp) p) w +
        chartWordTrace (plaqLetters L Nc Nf (blockFibreGroupField L Nc Nf V_bg dm) p) w -
        2 * chartWordTrace (plaqLetters L Nc Nf V_bg p) w := by
    funext w
    unfold frameDiff2
    rw [chartWordTrace_plaqLetters_moved, chartWordTrace_plaqLetters_moved,
      chartWordTrace_dblPlaqLetters_zero]
  have e2 : ((2 : ℂ) * chartDefect (chartWordTrace (plaqLetters L Nc Nf V_bg p)) μ
      (fun i ↦ (x i : ℂ))).re =
      2 * (chartDefect (chartWordTrace (plaqLetters L Nc Nf V_bg p)) μ
        (fun i ↦ (x i : ℂ))).re := by
    have e3 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [e3, Complex.re_ofReal_mul]
  rw [e, key, Complex.sub_re, Complex.add_re, e2, plaqDefectTerm_eq_re_chartDefect,
    plaqDefectTerm_eq_re_chartDefect, plaqDefectTerm_eq_re_chartDefect]

end

end Aperanton.WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D
