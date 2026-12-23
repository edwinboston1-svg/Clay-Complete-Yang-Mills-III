/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D

/-!
# The changes of the plaquette terms between frames as local terms of the chart of a ring group

Namespace
`Aperanton.ChangesOfThePlaquetteTermsBetweenFramesAsLocalTermsOfARingGroup4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The word of a plaquette at a moved frame as a word of the doubled chart, its gauge
`plaqGauge`, its bound, `plaqTaylor2` and the four identities of the changes of a plaquette
term over two and three frames (root 2170); `taylor2`, `frameDiff`, `frameDiff2` with their
bounds on a gauge ball (root 2169); the dilation defect on a gauge ball with its change along
a line (root 2106); `LipOnBox`, `ShellTerms` (root 2164); `ReadsShells` (root 2160); the
shells and the counts of the plaquettes of a ring group and the passage from a bound of the
change along a line to a Lipschitz constant (root 2168).

## What it proves

1. `abs_re_taylor2_le_real`, `abs_re_taylor2_sub_le_real`, `abs_re_chartDefect_le_real`,
   `abs_re_chartDefect_sub_le_real`: the bounds of roots 2169 and 2106 for a term of a gauge
   ball, read at real chart vectors.
2. `plaqDblBound`, `plaqFrameDiff_ball`, `plaqFrameDiff2_ball`: for a move `dv` of the frame
   with `plaqGauge dv ≤ a`, `0 < a`, `8 a ≤ 1`, the first difference over frames of the
   doubled word of a plaquette is a term on the ball `plaqGauge ≤ 1 / 4` at most
   `8 plaqDblBound a`; for two moves with `plaqGauge ≤ a`, `16 a ≤ 1` and
   `plaqGauge (dp + dm) ≤ a₂`, `0 < a₂`, `8 a₂ ≤ 1`, the second difference is at most
   `8 plaqDblBound a₂ + 256 plaqDblBound a ^ 2`.
3. `abs_plaqTaylor2_moved_sub_le`, `abs_plaqTaylor2_moved_sub_line`,
   `abs_plaqTaylor2_moved_add_sub_two_line`, `abs_plaqDefectTerm_moved_sub_line`,
   `abs_plaqDefectTerm_moved_add_sub_two_le`: THE FIVE BOUNDS A STEP ASKS OF THE PLAQUETTE
   PART. The change between two frames of the plaquette term with no linear part is at most
   `2 (8 M a) / ρ ^ 2` on the box and changes along a line by at most
   `2 (2 (8 M a) / R ^ 2) / ρ`; its second difference over three frames changes along a line
   by at most `2 (2 (8 M a₂ + 256 M a ^ 2) / R ^ 2) / ρ`; the change between two frames of the
   dilation defect changes along a line by at most
   `2 ((μ - 1) (2 (8 M a) μ₀ ^ 2 / R ^ 3)) / ρ`; the second difference over three frames of
   the dilation defect is at most `(μ - 1) (2 (8 M a₂ + 256 M a ^ 2) μ₀ ^ 2 / R ^ 3)`,
   `M = plaqDblBound`.
4. `plaqLinear_congr_of_slices`, `plaqTaylor2_congr_of_slices`, `plaqTaylor2_zero`,
   `readsShells_plaqTaylor2`, `plaqTaylor2_embed_eq_zero`, `sum_plaqTaylor2_embed_eq`,
   `continuous_plaqTaylor2_embed`: at every background the plaquette term with no linear part
   reads the slices of the four links of the plaquette, is zero at the centre, reads three
   shells of a ring group, is zero for the plaquettes with no link in the ring group and is
   continuous on the regional chart.
5. `lipOnBox_plaqTaylor2_moved_sub_embed`, `abs_plaqTaylor2_moved_sub_embed_le`,
   `lipOnBox_plaqTaylor2_moved_add_sub_two_embed`, `lipOnBox_plaqDefectTerm_moved_sub_embed`,
   `abs_plaqDefectTerm_moved_add_sub_two_embed_le`: the five bounds on the box of the radius
   `r` of the regional chart, with Lipschitz constants in the Euclidean distance.

## The constant at the values its hypotheses force

With `R = 1 / (80 sqrt m r)` (the largest that `R (20 sqrt m r) ≤ 1 / 4` admits) the Lipschitz
constant of the change of one plaquette term between two frames is
`8 M a (80 sqrt m) ^ 2 r`, and with `ρ = 1 / (16 sqrt m r)` its supremum is
`16 M a (16 sqrt m) ^ 2 r ^ 2`. With the coefficient `β / τ` of a step, the box
`r = R_b / sqrt β` and a move with `plaqGauge ≤ A τ ϑ ^ k` at the shell `k`: the supremum is
`4096 M m A R_b ^ 2 ϑ ^ k` and the Lipschitz constant `51200 M m A sqrt β R_b ϑ ^ k`, the
orders `bu` and `Lu` of root 2164. The change of the dilation defect has the Lipschitz
constant `(μ - 1) 8 M a μ₀ ^ 2 (80 sqrt m) ^ 3 r ^ 2`, of the order `(μ - 1) R_b ^ 2 ϑ ^ k`
with the coefficient `κ / τ`.

## The fields it works towards

The local terms `u±`, `u2` and the changes `δ±`, `φ₂` of `LocalStepData` (root 2164) for the
plaquette part of the regional chart potential; through root 2164 the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

1: every complex chart `Fin D → ℂ` and every gauge. 2 to 5: compact connected simple Lie
groups in their carrier, every background with values in the matrix range, every real chart
vector as a move of the frame; 4 and 5 on punctured ring groups and on every region.
-/

set_option autoImplicit false

namespace Aperanton.ChangesOfThePlaquetteTermsBetweenFramesAsLocalTermsOfARingGroup4D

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

/-! ## Section 1. A term of a gauge ball at real chart vectors -/

section Real

variable {D : ℕ} {F : (Fin D → ℂ) → ℂ} {N : (Fin D → ℂ) → ℝ} {r₁ M : ℝ}

theorem abs_re_taylor2_le_real (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hF : ∀ y : Fin D → ℂ, N y ≤ r₁ → DifferentiableAt ℂ F y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₁ → ‖F y‖ ≤ M) {ρ : ℝ} (hρ : 2 ≤ ρ) (x : Fin D → ℝ)
    (hx : ρ * N (fun i ↦ (x i : ℂ)) ≤ r₁) :
    |(taylor2 F (fun i ↦ (x i : ℂ))).re| ≤ 2 * M / ρ ^ 2 :=
  (Complex.abs_re_le_norm _).trans (norm_taylor2_le_of_gauge hN hN0 hF hM hρ _ hx)

theorem abs_re_taylor2_sub_le_real (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y) (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hF : ∀ y : Fin D → ℂ, N y ≤ r₁ → DifferentiableAt ℂ F y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₁ → ‖F y‖ ≤ M) {R ρ : ℝ} (hR : 2 ≤ R) (hρ : 2 ≤ ρ)
    (x u : Fin D → ℝ)
    (hxu : R * (N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ))) ≤ r₁) :
    |(taylor2 F (fun i ↦ (((x + u) i : ℝ) : ℂ))).re - (taylor2 F (fun i ↦ (x i : ℂ))).re| ≤
      2 * (2 * M / R ^ 2) / ρ := by
  rw [ofReal_add_chart, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    (norm_taylor2_sub_le_of_gauge hN hN0 hNadd hF hM hR hρ _ _ hxu)

theorem abs_re_chartDefect_le_real (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    (hF : ∀ y : Fin D → ℂ, N y ≤ r₁ → DifferentiableAt ℂ F y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₁ → ‖F y‖ ≤ M) {μ μ₀ R : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀)
    (hR : 4 * μ₀ ≤ R) (x : Fin D → ℝ) (hx : R * N (fun i ↦ (x i : ℂ)) ≤ r₁) :
    |(chartDefect F μ (fun i ↦ (x i : ℂ))).re| ≤ (μ - 1) * (2 * M * μ₀ ^ 2 / R ^ 3) :=
  (Complex.abs_re_le_norm _).trans
    (norm_chartDefect_le_of_gauge hN hN0 hF hM hμ hμ₀ hR _ hx)

theorem abs_re_chartDefect_sub_le_real
    (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y) (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    (hF : ∀ y : Fin D → ℂ, N y ≤ r₁ → DifferentiableAt ℂ F y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₁ → ‖F y‖ ≤ M) {μ μ₀ R ρ : ℝ} (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀)
    (hR : 4 * μ₀ ≤ R) (hρ : 2 ≤ ρ) (x u : Fin D → ℝ)
    (hxu : R * (N (fun i ↦ (x i : ℂ)) + ρ * N (fun i ↦ (u i : ℂ))) ≤ r₁) :
    |(chartDefect F μ (fun i ↦ (((x + u) i : ℝ) : ℂ))).re -
        (chartDefect F μ (fun i ↦ (x i : ℂ))).re| ≤
      2 * ((μ - 1) * (2 * M * μ₀ ^ 2 / R ^ 3)) / ρ := by
  rw [ofReal_add_chart, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans
    (norm_chartDefect_sub_le_of_gauge hN hN0 hNadd hF hM hμ hμ₀ hR hρ _ _ hxu)

end Real

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. The differences over frames of the doubled word of a plaquette -/

/-- The bound of the trace of the doubled word of a plaquette. -/
def plaqDblBound (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  traceNorm L.repDim * (2 ^ 8 * ‖(1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)‖)

theorem plaqDblBound_nonneg (L : IsCompactConnectedSimpleLieGroup G) : 0 ≤ plaqDblBound L :=
  mul_nonneg (traceNorm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))

/-- **The first difference over frames of the doubled word of a plaquette is a term on the
    ball `plaqGauge ≤ 1 / 4`**, at most `8 plaqDblBound a` for a move with `plaqGauge ≤ a`. -/
theorem plaqFrameDiff_ball (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (p : Plaquette4D Nf) {a : ℝ} (ha : 0 < a) (ha8 : 8 * a ≤ 1)
    (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hd : plaqGauge L Nc Nf p (fun i ↦ (dv i : ℂ)) ≤ a) :
    (∀ w : Fin (blockFibreDim L Nc Nf) → ℂ, plaqGauge L Nc Nf p w ≤ 1 / 4 →
        DifferentiableAt ℂ (frameDiff (chartWordTrace (dblPlaqLetters L Nc Nf V_bg p))
          (fun i ↦ (dv i : ℂ))) w) ∧
      ∀ w : Fin (blockFibreDim L Nc Nf) → ℂ, plaqGauge L Nc Nf p w ≤ 1 / 4 →
        ‖frameDiff (chartWordTrace (dblPlaqLetters L Nc Nf V_bg p)) (fun i ↦ (dv i : ℂ)) w‖ ≤
          8 * plaqDblBound L * a := by
  have h := frameDiff_ball (W₂ := chartWordTrace (dblPlaqLetters L Nc Nf V_bg p))
    (N := plaqGauge L Nc Nf p) (r₀ := 1 / 2) (M := plaqDblBound L)
    (plaqGauge_smul L Nc Nf p) (plaqGauge_nonneg L Nc Nf p) (plaqGauge_add_le L Nc Nf p)
    (fun D w _ ↦ (differentiable_chartWordTrace _) (D, w))
    (fun D w hDw ↦ norm_dblPlaqTrace_le L Nc Nf V_bg p D w hDw) ha (by linarith) hd
  refine ⟨fun w hw ↦ h.1 w (by linarith), fun w hw ↦
    (h.2 w (by linarith)).trans (le_of_eq ?_)⟩
  ring

/-- **The second difference over frames of the doubled word of a plaquette is a term on the
    ball `plaqGauge ≤ 1 / 4`**, at most `8 plaqDblBound a₂ + 256 plaqDblBound a ^ 2`. -/
theorem plaqFrameDiff2_ball (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (p : Plaquette4D Nf) {a a₂ : ℝ} (ha : 0 < a) (ha16 : 16 * a ≤ 1) (ha₂ : 0 < a₂)
    (ha₂8 : 8 * a₂ ≤ 1) (dp dm : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hdp : plaqGauge L Nc Nf p (fun i ↦ (dp i : ℂ)) ≤ a)
    (hdm : plaqGauge L Nc Nf p (fun i ↦ (dm i : ℂ)) ≤ a)
    (hsum : plaqGauge L Nc Nf p (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) :
    (∀ w : Fin (blockFibreDim L Nc Nf) → ℂ, plaqGauge L Nc Nf p w ≤ 1 / 4 →
        DifferentiableAt ℂ (frameDiff2 (chartWordTrace (dblPlaqLetters L Nc Nf V_bg p))
          (fun i ↦ (dp i : ℂ)) (fun i ↦ (dm i : ℂ))) w) ∧
      ∀ w : Fin (blockFibreDim L Nc Nf) → ℂ, plaqGauge L Nc Nf p w ≤ 1 / 4 →
        ‖frameDiff2 (chartWordTrace (dblPlaqLetters L Nc Nf V_bg p)) (fun i ↦ (dp i : ℂ))
          (fun i ↦ (dm i : ℂ)) w‖ ≤
          8 * plaqDblBound L * a₂ + 256 * plaqDblBound L * a ^ 2 := by
  rw [ofReal_add_chart] at hsum
  have h := frameDiff2_ball (W₂ := chartWordTrace (dblPlaqLetters L Nc Nf V_bg p))
    (N := plaqGauge L Nc Nf p) (r₀ := 1 / 2) (M := plaqDblBound L)
    (plaqGauge_smul L Nc Nf p) (plaqGauge_nonneg L Nc Nf p) (plaqGauge_add_le L Nc Nf p)
    (fun D w _ ↦ (differentiable_chartWordTrace _) (D, w))
    (fun D w hDw ↦ norm_dblPlaqTrace_le L Nc Nf V_bg p D w hDw) ha (by linarith) ha₂
    (by linarith) hdp hdm hsum
  refine ⟨fun w hw ↦ h.1 w (by linarith), fun w hw ↦
    (h.2 w (by linarith)).trans (le_of_eq ?_)⟩
  ring

/-! ## Section 3. The five bounds at real chart vectors -/

/-- The gauge of a plaquette along a line of real chart vectors of two boxes. -/
theorem plaqGauge_line_le (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (p : Plaquette4D Nf) {R ρ r s c : ℝ}
    (hR0 : 0 ≤ R) (hρ0 : 0 ≤ ρ) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hRr : R * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) +
      ρ * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * s))) ≤ c)
    (x u : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s) :
    R * (plaqGauge L Nc Nf p (fun i ↦ (x i : ℂ)) +
      ρ * plaqGauge L Nc Nf p (fun i ↦ (u i : ℂ))) ≤ c :=
  (mul_le_mul_of_nonneg_left (add_le_add (plaqGauge_ofReal_le L Nc Nf p hr0 x hx)
    (mul_le_mul_of_nonneg_left (plaqGauge_ofReal_le L Nc Nf p hs0 u hu) hρ0)) hR0).trans hRr

/-- **The change between two frames of a plaquette term with no linear part, on the box.** -/
theorem abs_plaqTaylor2_moved_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {a ρ r : ℝ} (ha : 0 < a)
    (ha8 : 8 * a ≤ 1) (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hd : plaqGauge L Nc Nf p (fun i ↦ (dv i : ℂ)) ≤ a) (hρ : 2 ≤ ρ) (hr0 : 0 ≤ r)
    (hρr : ρ * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) :
    |plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p x -
        plaqTaylor2 L Nc Nf V_bg p x| ≤ 2 * (8 * plaqDblBound L * a) / ρ ^ 2 := by
  obtain ⟨hF, hM⟩ := plaqFrameDiff_ball L Nc Nf V_bg p ha ha8 dv hd
  have hgx : ρ * plaqGauge L Nc Nf p (fun i ↦ (x i : ℂ)) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (plaqGauge_ofReal_le L Nc Nf p hr0 x hx)
      (by linarith)).trans hρr
  rw [plaqTaylor2_moved_sub]
  exact abs_re_taylor2_le_real (plaqGauge_smul L Nc Nf p) (plaqGauge_nonneg L Nc Nf p) hF hM
    hρ x hgx

/-- **The change along a line of the change between two frames of a plaquette term with no
    linear part.** -/
theorem abs_plaqTaylor2_moved_sub_line (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {a R ρ r s : ℝ} (ha : 0 < a)
    (ha8 : 8 * a ≤ 1) (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hd : plaqGauge L Nc Nf p (fun i ↦ (dv i : ℂ)) ≤ a) (hR : 2 ≤ R) (hρ : 2 ≤ ρ)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hRr : R * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) +
      ρ * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * s))) ≤ 1 / 4)
    (x u : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s) :
    |(plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p (x + u) -
          plaqTaylor2 L Nc Nf V_bg p (x + u)) -
        (plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p x -
          plaqTaylor2 L Nc Nf V_bg p x)| ≤
      2 * (2 * (8 * plaqDblBound L * a) / R ^ 2) / ρ := by
  obtain ⟨hF, hM⟩ := plaqFrameDiff_ball L Nc Nf V_bg p ha ha8 dv hd
  have hxu := plaqGauge_line_le L Nc Nf p (by linarith : (0 : ℝ) ≤ R)
    (by linarith : (0 : ℝ) ≤ ρ) hr0 hs0 hRr x u hx hu
  rw [plaqTaylor2_moved_sub, plaqTaylor2_moved_sub]
  exact abs_re_taylor2_sub_le_real (plaqGauge_smul L Nc Nf p) (plaqGauge_nonneg L Nc Nf p)
    (plaqGauge_add_le L Nc Nf p) hF hM hR hρ x u hxu

/-- **The change along a line of the second difference over three frames of a plaquette term
    with no linear part.** -/
theorem abs_plaqTaylor2_moved_add_sub_two_line (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {a a₂ R ρ r s : ℝ} (ha : 0 < a)
    (ha16 : 16 * a ≤ 1) (ha₂ : 0 < a₂) (ha₂8 : 8 * a₂ ≤ 1)
    (dp dm : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hdp : plaqGauge L Nc Nf p (fun i ↦ (dp i : ℂ)) ≤ a)
    (hdm : plaqGauge L Nc Nf p (fun i ↦ (dm i : ℂ)) ≤ a)
    (hsum : plaqGauge L Nc Nf p (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) (hR : 2 ≤ R)
    (hρ : 2 ≤ ρ) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hRr : R * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) +
      ρ * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * s))) ≤ 1 / 4)
    (x u : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s) :
    |(plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V_bg dp) p (x + u) +
          plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V_bg dm) p (x + u) -
          2 * plaqTaylor2 L Nc Nf V_bg p (x + u)) -
        (plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V_bg dp) p x +
          plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V_bg dm) p x -
          2 * plaqTaylor2 L Nc Nf V_bg p x)| ≤
      2 * (2 * (8 * plaqDblBound L * a₂ + 256 * plaqDblBound L * a ^ 2) / R ^ 2) / ρ := by
  obtain ⟨hF, hM⟩ := plaqFrameDiff2_ball L Nc Nf V_bg p ha ha16 ha₂ ha₂8 dp dm hdp hdm hsum
  have hxu := plaqGauge_line_le L Nc Nf p (by linarith : (0 : ℝ) ≤ R)
    (by linarith : (0 : ℝ) ≤ ρ) hr0 hs0 hRr x u hx hu
  rw [plaqTaylor2_moved_add_sub_two, plaqTaylor2_moved_add_sub_two]
  exact abs_re_taylor2_sub_le_real (plaqGauge_smul L Nc Nf p) (plaqGauge_nonneg L Nc Nf p)
    (plaqGauge_add_le L Nc Nf p) hF hM hR hρ x u hxu

/-- **The change along a line of the change between two frames of the dilation defect of a
    plaquette term.** -/
theorem abs_plaqDefectTerm_moved_sub_line (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {a μ μ₀ R ρ r s : ℝ}
    (ha : 0 < a) (ha8 : 8 * a ≤ 1) (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hd : plaqGauge L Nc Nf p (fun i ↦ (dv i : ℂ)) ≤ a) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀)
    (hR : 4 * μ₀ ≤ R) (hρ : 2 ≤ ρ) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hRr : R * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) +
      ρ * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * s))) ≤ 1 / 4)
    (x u : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) (hu : ∀ j, |u j| ≤ s) :
    |(plaqDefectTerm L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p μ (x + u) -
          plaqDefectTerm L Nc Nf V_bg p μ (x + u)) -
        (plaqDefectTerm L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p μ x -
          plaqDefectTerm L Nc Nf V_bg p μ x)| ≤
      2 * ((μ - 1) * (2 * (8 * plaqDblBound L * a) * μ₀ ^ 2 / R ^ 3)) / ρ := by
  obtain ⟨hF, hM⟩ := plaqFrameDiff_ball L Nc Nf V_bg p ha ha8 dv hd
  have hxu := plaqGauge_line_le L Nc Nf p (by linarith : (0 : ℝ) ≤ R)
    (by linarith : (0 : ℝ) ≤ ρ) hr0 hs0 hRr x u hx hu
  rw [plaqDefectTerm_moved_sub, plaqDefectTerm_moved_sub]
  exact abs_re_chartDefect_sub_le_real (plaqGauge_smul L Nc Nf p)
    (plaqGauge_nonneg L Nc Nf p) (plaqGauge_add_le L Nc Nf p) hF hM hμ hμ₀ hR hρ x u hxu

/-- **The second difference over three frames of the dilation defect of a plaquette term, on
    the box.** -/
theorem abs_plaqDefectTerm_moved_add_sub_two_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {a a₂ μ μ₀ R r : ℝ}
    (ha : 0 < a) (ha16 : 16 * a ≤ 1) (ha₂ : 0 < a₂) (ha₂8 : 8 * a₂ ≤ 1)
    (dp dm : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hdp : plaqGauge L Nc Nf p (fun i ↦ (dp i : ℂ)) ≤ a)
    (hdm : plaqGauge L Nc Nf p (fun i ↦ (dm i : ℂ)) ≤ a)
    (hsum : plaqGauge L Nc Nf p (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) (hμ : 1 ≤ μ)
    (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hRr : R * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) :
    |plaqDefectTerm L Nc Nf (blockFibreGroupField L Nc Nf V_bg dp) p μ x +
        plaqDefectTerm L Nc Nf (blockFibreGroupField L Nc Nf V_bg dm) p μ x -
        2 * plaqDefectTerm L Nc Nf V_bg p μ x| ≤
      (μ - 1) * (2 * (8 * plaqDblBound L * a₂ + 256 * plaqDblBound L * a ^ 2) *
        μ₀ ^ 2 / R ^ 3) := by
  obtain ⟨hF, hM⟩ := plaqFrameDiff2_ball L Nc Nf V_bg p ha ha16 ha₂ ha₂8 dp dm hdp hdm hsum
  have hgx : R * plaqGauge L Nc Nf p (fun i ↦ (x i : ℂ)) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (plaqGauge_ofReal_le L Nc Nf p hr0 x hx)
      (by linarith)).trans hRr
  rw [plaqDefectTerm_moved_add_sub_two]
  exact abs_re_chartDefect_le_real (plaqGauge_smul L Nc Nf p) (plaqGauge_nonneg L Nc Nf p) hF
    hM hμ hμ₀ hR x hgx

/-! ## Section 4. The plaquette term with no linear part on the regional chart -/

/-- The linear part of a plaquette term reads the slices of the four links of the
    plaquette. -/
theorem plaqLinear_congr_of_slices (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (y y' : Fin (blockFibreDim L Nc Nf) → ℝ)
    (h : ∀ w : NonTreeLink4D Nc Nf, OnPlaquette p w.1 →
      coordBlockSlice y (nonTreeIndexEquiv Nc Nf w) =
        coordBlockSlice y' (nonTreeIndexEquiv Nc Nf w)) :
    plaqLinear L Nc Nf V_bg p y = plaqLinear L Nc Nf V_bg p y' := by
  have hh : ∀ c : ℝ, plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg (c • y)) p =
      plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg (c • y')) p := fun c ↦
    plaquetteHolonomy4D_chartField_congr L Nc Nf V_bg p (c • y) (c • y') fun w hw ↦ by
      rw [coordBlockSlice_smul, coordBlockSlice_smul, h w hw]
  unfold plaqLinear
  refine re_fderiv_zero_congr ((differentiable_chartWordTrace _) 0) y y'
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [← matrixPlaq_chartField_eq_re_chartWordTrace L Nc Nf V_bg (t • y) p,
    ← matrixPlaq_chartField_eq_re_chartWordTrace L Nc Nf V_bg (t • y') p, hh t]

/-- The plaquette term with no linear part reads the slices of the four links of the
    plaquette. -/
theorem plaqTaylor2_congr_of_slices (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (y y' : Fin (blockFibreDim L Nc Nf) → ℝ)
    (h : ∀ w : NonTreeLink4D Nc Nf, OnPlaquette p w.1 →
      coordBlockSlice y (nonTreeIndexEquiv Nc Nf w) =
        coordBlockSlice y' (nonTreeIndexEquiv Nc Nf w)) :
    plaqTaylor2 L Nc Nf V_bg p y = plaqTaylor2 L Nc Nf V_bg p y' := by
  unfold plaqTaylor2
  rw [plaquetteHolonomy4D_chartField_congr L Nc Nf V_bg p y y' h,
    plaqLinear_congr_of_slices L Nc Nf V_bg p y y' h]

/-- The plaquette term with no linear part is zero at the centre of the chart. -/
theorem plaqTaylor2_zero (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (p : Plaquette4D Nf) : plaqTaylor2 L Nc Nf V_bg p 0 = 0 := by
  unfold plaqTaylor2 plaqLinear
  rw [ofReal_zero_chart, map_zero, Complex.zero_re]
  ring

/-- On the regional chart of a punctured ring group the plaquette term with no linear part
    reads the three shells from the shell of the plaquette on. -/
theorem readsShells_plaqTaylor2 (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) :
    ReadsShells L hNf z₀ r_in M H (plaqShell hNf z₀ r_in p) (plaqShell hNf z₀ r_in p + 2)
      (fun x ↦ plaqTaylor2 L Nc Nf V_bg p
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x)) := by
  intro x x' h
  refine regionalTerm_congr_of_slices L hNf (puncturedAnnulus4D z₀ r_in M H)
    (plaqTaylor2 L Nc Nf V_bg p) (fun w ↦ OnPlaquette p w.1)
    (fun y y' hy ↦ plaqTaylor2_congr_of_slices L Nc Nf V_bg p y y' hy) x x'
    fun u hu r ↦ ?_
  obtain ⟨hr1, hr2, -⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in M H u.2
  have hnear := onPlaquette_blockDist_near hNf z₀ p u.1.1 hu
  refine h u ?_ ?_ r
  · unfold plaqShell
    omega
  · unfold plaqShell
    omega

/-- The plaquette term with no linear part of a plaquette with no link in the ring group is
    zero. -/
theorem plaqTaylor2_embed_eq_zero (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (hp : p ∉ ringPlaquettes hNf z₀ r_in M)
    (x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) :
    plaqTaylor2 L Nc Nf V_bg p
      (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) = 0 := by
  have h0 : embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H)
      (0 : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) = 0 := by
    obtain ⟨-, -, hsmul, -, -, -⟩ := embedRegChartVec_laws L hNf (puncturedAnnulus4D z₀ r_in M H)
    have h1 := hsmul 0 0
    rw [zero_smul, zero_smul] at h1
    exact h1
  have hloc : ∀ u : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in M H),
      OnPlaquette p u.1.1 → False := by
    intro u hu
    obtain ⟨hr1, hr2, -⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in M H u.2
    have hnear := onPlaquette_blockDist_near hNf z₀ p u.1.1 hu
    apply hp
    unfold ringPlaquettes
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ p, by omega, by omega⟩
  have key := regionalTerm_congr_of_slices L hNf (puncturedAnnulus4D z₀ r_in M H)
    (plaqTaylor2 L Nc Nf V_bg p) (fun w ↦ OnPlaquette p w.1)
    (fun y y' hy ↦ plaqTaylor2_congr_of_slices L Nc Nf V_bg p y y' hy) x 0
    (fun u hu _ ↦ (hloc u hu).elim)
  rw [key, h0, plaqTaylor2_zero]

/-- The sum over all the plaquettes of the lattice of the plaquette terms with no linear part
    is the sum over the plaquettes of the ring group. -/
theorem sum_plaqTaylor2_embed_eq (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in M : ℕ)
    (H : Finset (Site4D Nc)) (V_bg : Link4D Nf → carrierRange L)
    (x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in M H)) → ℝ) :
    ∑ p : Plaquette4D Nf, plaqTaylor2 L Nc Nf V_bg p
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) =
      ∑ p ∈ ringPlaquettes hNf z₀ r_in M, plaqTaylor2 L Nc Nf V_bg p
        (embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in M H) x) := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
  exact plaqTaylor2_embed_eq_zero L hNf z₀ r_in M H V_bg p hp x

/-- The plaquette term with no linear part is continuous on the regional chart. -/
theorem continuous_plaqTaylor2_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) :
    Continuous fun x : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦
      plaqTaylor2 L Nc Nf V_bg p (embedRegChartVec L hNf Λ x) := by
  obtain ⟨hemb, -, -, -, -, -⟩ := embedRegChartVec_laws L hNf Λ
  have hWc := (differentiable_chartWordTrace (plaqLetters L Nc Nf V_bg p)).continuous
  have hc : Continuous fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦
      (fun i ↦ (y i : ℂ) : Fin (blockFibreDim L Nc Nf) → ℂ) :=
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
  have ht : Continuous (taylor2 (chartWordTrace (plaqLetters L Nc Nf V_bg p))) := by
    unfold taylor2
    exact (hWc.sub continuous_const).sub
      (fderiv ℂ (chartWordTrace (plaqLetters L Nc Nf V_bg p)) 0).continuous
  have e : (fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦ plaqTaylor2 L Nc Nf V_bg p y) =
      fun y ↦ (taylor2 (chartWordTrace (plaqLetters L Nc Nf V_bg p))
        (fun i ↦ (y i : ℂ))).re := by
    funext y
    exact plaqTaylor2_eq_re_taylor2 L Nc Nf V_bg p y
  have hreal : Continuous fun y : Fin (blockFibreDim L Nc Nf) → ℝ ↦
      plaqTaylor2 L Nc Nf V_bg p y := by
    rw [e]
    exact Complex.continuous_re.comp (ht.comp hc)
  exact hreal.comp hemb

/-! ## Section 5. The five bounds on the box of the regional chart -/

/-- The radius of the gauge of a plaquette along the lines of a box. -/
theorem plaq_line_radius_le {m R ρ r s c : ℝ} (hm : 0 ≤ m) (hR0 : 0 ≤ R) (hρs : ρ * s ≤ 4 * r)
    (hRr : R * (20 * (m * r)) ≤ c) : R * (4 * (m * r) + ρ * (4 * (m * s))) ≤ c := by
  refine (mul_le_mul_of_nonneg_left ?_ hR0).trans hRr
  have h4 := mul_le_mul_of_nonneg_left hρs hm
  have e : 4 * (m * r) + ρ * (4 * (m * s)) = 4 * (m * r) + 4 * (m * (ρ * s)) := by ring
  rw [e]
  linarith

/-- **THE LIPSCHITZ CONSTANT OF THE CHANGE OF A PLAQUETTE TERM BETWEEN TWO FRAMES.** For a move
    with `plaqGauge ≤ a`, `0 < a`, `8 a ≤ 1`, `R ≥ 2` and `R (20 sqrt m r) ≤ 1 / 4`: on the box
    of the radius `r` of the regional chart the change of the plaquette term with no linear
    part is Lipschitz with the constant `2 (8 plaqDblBound a) / R ^ 2 / (2 r)`. -/
theorem lipOnBox_plaqTaylor2_moved_sub_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {a R r : ℝ} (ha : 0 < a)
    (ha8 : 8 * a ≤ 1) (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hd : plaqGauge L Nc Nf p (fun i ↦ (dv i : ℂ)) ≤ a) (hR : 2 ≤ R) (hr : 0 < r)
    (hRr : R * (20 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4) :
    LipOnBox (regBlockFibreDim L hNf Λ) r
      (fun x ↦ plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p
          (embedRegChartVec L hNf Λ x) -
        plaqTaylor2 L Nc Nf V_bg p (embedRegChartVec L hNf Λ x))
      (2 * (8 * plaqDblBound L * a) / R ^ 2 / (2 * r)) := by
  have hR0 : 0 ≤ R := by linarith
  have hBd : 0 ≤ 2 * (8 * plaqDblBound L * a) / R ^ 2 :=
    div_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (by norm_num)
      (plaqDblBound_nonneg L)) ha.le)) (sq_nonneg R)
  exact lipOnBox_embed_of_line_bound L hNf Λ hr hBd
    (τ := fun y ↦ plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p y -
      plaqTaylor2 L Nc Nf V_bg p y)
    fun ρ s hρ hs hρs y v hy hv _ ↦
      abs_plaqTaylor2_moved_sub_line L Nc Nf V_bg p ha ha8 dv hd hR hρ hr.le hs
        (plaq_line_radius_le (Real.sqrt_nonneg _) hR0 hρs hRr) y v hy hv

/-- **The supremum of the change of a plaquette term between two frames on the regional
    box.** -/
theorem abs_plaqTaylor2_moved_sub_embed_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {a ρ r : ℝ} (ha : 0 < a)
    (ha8 : 8 * a ≤ 1) (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hd : plaqGauge L Nc Nf p (fun i ↦ (dv i : ℂ)) ≤ a) (hρ : 2 ≤ ρ) (hr0 : 0 ≤ r)
    (hρr : ρ * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r) r) :
    |plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p
          (embedRegChartVec L hNf Λ x) -
        plaqTaylor2 L Nc Nf V_bg p (embedRegChartVec L hNf Λ x)| ≤
      2 * (8 * plaqDblBound L * a) / ρ ^ 2 := by
  obtain ⟨-, -, -, hbox, -, -⟩ := embedRegChartVec_laws L hNf Λ
  exact abs_plaqTaylor2_moved_sub_le L Nc Nf V_bg p ha ha8 dv hd hρ hr0 hρr _
    fun j ↦ abs_le.mpr (hbox hr0 x hx j)

/-- **THE LIPSCHITZ CONSTANT OF THE SECOND DIFFERENCE OVER THREE FRAMES OF A PLAQUETTE TERM.** -/
theorem lipOnBox_plaqTaylor2_moved_add_sub_two_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {a a₂ R r : ℝ} (ha : 0 < a)
    (ha16 : 16 * a ≤ 1) (ha₂ : 0 < a₂) (ha₂8 : 8 * a₂ ≤ 1)
    (dp dm : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hdp : plaqGauge L Nc Nf p (fun i ↦ (dp i : ℂ)) ≤ a)
    (hdm : plaqGauge L Nc Nf p (fun i ↦ (dm i : ℂ)) ≤ a)
    (hsum : plaqGauge L Nc Nf p (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) (hR : 2 ≤ R)
    (hr : 0 < r) (hRr : R * (20 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4) :
    LipOnBox (regBlockFibreDim L hNf Λ) r
      (fun x ↦ plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V_bg dp) p
          (embedRegChartVec L hNf Λ x) +
        plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V_bg dm) p
          (embedRegChartVec L hNf Λ x) -
        2 * plaqTaylor2 L Nc Nf V_bg p (embedRegChartVec L hNf Λ x))
      (2 * (8 * plaqDblBound L * a₂ + 256 * plaqDblBound L * a ^ 2) / R ^ 2 / (2 * r)) := by
  have hR0 : 0 ≤ R := by linarith
  have hM0 := plaqDblBound_nonneg L
  have hBd : 0 ≤ 2 * (8 * plaqDblBound L * a₂ + 256 * plaqDblBound L * a ^ 2) / R ^ 2 :=
    div_nonneg (mul_nonneg zero_le_two (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0)
      ha₂.le) (mul_nonneg (mul_nonneg (by norm_num) hM0) (sq_nonneg a)))) (sq_nonneg R)
  exact lipOnBox_embed_of_line_bound L hNf Λ hr hBd
    (τ := fun y ↦ plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V_bg dp) p y +
      plaqTaylor2 L Nc Nf (blockFibreGroupField L Nc Nf V_bg dm) p y -
      2 * plaqTaylor2 L Nc Nf V_bg p y)
    fun ρ s hρ hs hρs y v hy hv _ ↦
      abs_plaqTaylor2_moved_add_sub_two_line L Nc Nf V_bg p ha ha16 ha₂ ha₂8 dp dm hdp hdm
        hsum hR hρ hr.le hs (plaq_line_radius_le (Real.sqrt_nonneg _) hR0 hρs hRr) y v hy hv

/-- **THE LIPSCHITZ CONSTANT OF THE CHANGE BETWEEN TWO FRAMES OF THE DILATION DEFECT OF A
    PLAQUETTE TERM.** -/
theorem lipOnBox_plaqDefectTerm_moved_sub_embed (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {a μ μ₀ R r : ℝ} (ha : 0 < a)
    (ha8 : 8 * a ≤ 1) (dv : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hd : plaqGauge L Nc Nf p (fun i ↦ (dv i : ℂ)) ≤ a) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀)
    (hR : 4 * μ₀ ≤ R) (hr : 0 < r)
    (hRr : R * (20 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4) :
    LipOnBox (regBlockFibreDim L hNf Λ) r
      (fun x ↦ plaqDefectTerm L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p μ
          (embedRegChartVec L hNf Λ x) -
        plaqDefectTerm L Nc Nf V_bg p μ (embedRegChartVec L hNf Λ x))
      ((μ - 1) * (2 * (8 * plaqDblBound L * a) * μ₀ ^ 2 / R ^ 3) / (2 * r)) := by
  have hR0 : 0 ≤ R := by linarith
  have hBd : 0 ≤ (μ - 1) * (2 * (8 * plaqDblBound L * a) * μ₀ ^ 2 / R ^ 3) :=
    mul_nonneg (by linarith) (div_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (mul_nonneg (mul_nonneg (by norm_num) (plaqDblBound_nonneg L)) ha.le)) (sq_nonneg _))
      (pow_nonneg hR0 3))
  exact lipOnBox_embed_of_line_bound L hNf Λ hr hBd
    (τ := fun y ↦ plaqDefectTerm L Nc Nf (blockFibreGroupField L Nc Nf V_bg dv) p μ y -
      plaqDefectTerm L Nc Nf V_bg p μ y)
    fun ρ s hρ hs hρs y v hy hv _ ↦
      abs_plaqDefectTerm_moved_sub_line L Nc Nf V_bg p ha ha8 dv hd hμ hμ₀ hR hρ hr.le hs
        (plaq_line_radius_le (Real.sqrt_nonneg _) hR0 hρs hRr) y v hy hv

/-- **The supremum on the regional box of the second difference over three frames of the
    dilation defect of a plaquette term.** -/
theorem abs_plaqDefectTerm_moved_add_sub_two_embed_le
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf) {a a₂ μ μ₀ R r : ℝ}
    (ha : 0 < a) (ha16 : 16 * a ≤ 1) (ha₂ : 0 < a₂) (ha₂8 : 8 * a₂ ≤ 1)
    (dp dm : Fin (blockFibreDim L Nc Nf) → ℝ)
    (hdp : plaqGauge L Nc Nf p (fun i ↦ (dp i : ℂ)) ≤ a)
    (hdm : plaqGauge L Nc Nf p (fun i ↦ (dm i : ℂ)) ≤ a)
    (hsum : plaqGauge L Nc Nf p (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) (hμ : 1 ≤ μ)
    (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r)
    (hRr : R * (4 * (Real.sqrt (blockFibreLieDim L : ℝ) * r)) ≤ 1 / 4)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) (hx : ∀ i, x i ∈ Set.Icc (-r) r) :
    |plaqDefectTerm L Nc Nf (blockFibreGroupField L Nc Nf V_bg dp) p μ
          (embedRegChartVec L hNf Λ x) +
        plaqDefectTerm L Nc Nf (blockFibreGroupField L Nc Nf V_bg dm) p μ
          (embedRegChartVec L hNf Λ x) -
        2 * plaqDefectTerm L Nc Nf V_bg p μ (embedRegChartVec L hNf Λ x)| ≤
      (μ - 1) * (2 * (8 * plaqDblBound L * a₂ + 256 * plaqDblBound L * a ^ 2) *
        μ₀ ^ 2 / R ^ 3) := by
  obtain ⟨-, -, -, hbox, -, -⟩ := embedRegChartVec_laws L hNf Λ
  exact abs_plaqDefectTerm_moved_add_sub_two_le L Nc Nf V_bg p ha ha16 ha₂ ha₂8 dp dm hdp hdm
    hsum hμ hμ₀ hR hr0 hRr _ fun j ↦ abs_le.mpr (hbox hr0 x hx j)

end

end Aperanton.ChangesOfThePlaquetteTermsBetweenFramesAsLocalTermsOfARingGroup4D
