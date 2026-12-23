/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ShellCouplingsOfTheClassicalChainAndItsChangeWithTheInnermostCoarseLinks4D
import Aperanton.LayerForcesOfTheSecondDifferenceOfAChainEnergyAndThreeGrowthPointsOfAChain4D
/-!
# The head source of the second difference of the classical frames at three coarse fields

Namespace
`Aperanton.HeadSourceOfTheSecondDifferenceOfTheClassicalFramesAtThreeCoarseFields4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`norm_sub_le_of_gauge` (root 2109); `norm_mixedSecondDiff_le_gauge`,
`le_of_forall_pos_le_shift` (root 2163); the words of the paths of a coarse link
(`pathLetters`, `fwdTransLetters`, `adjTransLetters`, `constLetter`,
`stapledLinkAct_chartField_eq`, `chartWordGauge_pathLetters_le`, root 2104;
`norm_chartWordVal_mul_le`, `linkLetter_pathLetters`, root 2109); `classicalChain`,
`classicalChain_eq_fullClassical`, `chainToFull` (root 2171);
`classicalChain_sub_congr_head` (root 2174); `layerNorm` (root 2088), `revLay` (root 2102),
`flatLay`, `flatHead` (root 2098).

## What it proves

1. `norm_firstDiff_le_of_gauge_bounds`: for a term differentiable where a gauge is at most
   `r₀` and at most `M` there, `N u ≤ r₀ / 3`, `N h ≤ a ≤ r₀ / 12`:
   `‖W (u + h) - W u‖ ≤ 6 M a / r₀`. `abs_matrix_combination_le`, `abs_pathSum_le`.
2. `pathPrefix`, `pathWordM`, `pathLetters_eq_pathWordM`, `chartWordVal_pathWordM`,
   `chartWordTrace_pathWordM_add`, `chartWordTrace_pathWordM_sub`,
   `norm_chartWordTrace_pathWordM_le`: the word of a path of a coarse link with a matrix `M`
   in the place of the coarse element; its trace is additive in `M` and at most
   `traceNorm d * (2 ^ 10 * ‖M‖)` where the gauge of its ten letters is at most `1 / 2`.
   `pathRe`, `abs_pathRe_firstDiff_le`, `abs_pathRe_mixedSecond_le`: the first and the mixed
   second difference of its real part at real chart vectors.
3. `linkActM`, `stapledLinkAct_eq_linkActM`, `linkActM_add`, `linkActM_sub`,
   `abs_linkActM_firstDiff_le`, `abs_linkActM_mixedSecond_le`,
   `abs_sum_linkActM_combination_le`: the link action with a matrix in the place of the
   coarse element, additive in the matrix, with first differences at most
   `|a| (120 traceNorm d 2 ^ 10 sqrt m ρ) ‖M‖` and mixed second differences at most
   `|a| (14400 traceNorm d 2 ^ 10 (sqrt m) ^ 2 ρs ρt) ‖M‖`.
   `classicalChain_sub_eq_linkActM`: the difference of the classical chains at two coarse
   fields is minus the sum of the link actions with the differences of the coarse matrices,
   plus a constant.
4. `headPart`, `sum_sq_headPart`, `flatHead_congr_of_layer`: the head part of a point of a
   chain.
5. `headSourceConst`, `classicalChain_head_source`: for three coarse fields `V`, `Vp`, `Vm`
   that agree off the innermost shell distance and three points `x0`, `xp`, `xm` of the box
   of the chain (`sqrt m (3 r_sf) ≤ 1 / 240`), with `gp = cc Vp - cc V`, `gm = cc Vm - cc V`
   and `h = (xp - xm) / 2`:
   `(gp (x0 + h) - gp xp) + (gm (x0 - h) - gm xm) ≤ 1 / 2 (γ ‖xp + xm - 2 x0‖_head)`,
   `γ = |a_ker| traceNorm d 2 ^ 10 sqrt m ∑ (120 ‖(Vp - V) + (Vm - V)‖ +
   7200 sqrt m ‖xp - xm‖_head ‖(Vp - V) - (Vm - V)‖)`, the sum over the active coarse links
   and the norms those of the matrices of the coarse elements. No hypothesis on the
   background.

## The field it works towards

`classicalChain_head_source` concludes the hypothesis `hγ` of
`second_difference_of_chain_growth_points` (root 2162) for the classical chain at three coarse
fields, in the layers counted from the head, with `γ = headSourceConst`. Through root 2162 it
works towards the second differences of the frames of three coarse fields and the hypothesis
`hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## The constant at the values its hypotheses force

`traceNorm d 2 ^ 10 = 2048 sqrt d`. For a curve of coarse fields with the step `τ`, the norm
of `(Vp - V) + (Vm - V)` is of the order `τ ^ 2` and the norms of `Vp - Vm` and of
`xp - xm` on the head of the order `τ`, so `γ` is of the order `τ ^ 2`; at SU(2)
(`d = 2`, `m = 3`) the two numbers in front are `|a_ker|` times about `6 * 10 ^ 5` and
`6.3 * 10 ^ 7`, summed over the active coarse links at which the fields differ (the innermost
ones), and `γ` holds no number of shells and no coupling.

## Domain of the theorems

1: every normed space over the complex numbers. 2 to 4: every compact connected simple Lie
group with its faithful representation, every coarse and fine torus. 5: punctured ring groups
of `n + 2` shells, every background, every `a_ker`.
-/

set_option autoImplicit false

namespace Aperanton.HeadSourceOfTheSecondDifferenceOfTheClassicalFramesAtThreeCoarseFields4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D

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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The first difference of a term on a gauge ball, with a bound of the gauge -/

section GaugeFirst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **THE FIRST DIFFERENCE WITH A BOUND OF THE GAUGE.** For `W` differentiable where the gauge
    is at most `r₀ > 0` and at most `M` there: if `N u ≤ r₀ / 3`, `N h ≤ a` and
    `a ≤ r₀ / 12`, then `‖W (u + h) - W u‖ ≤ 6 M a / r₀`. -/
theorem norm_firstDiff_le_of_gauge_bounds {W : E → ℂ} {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : E, 0 ≤ N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ M : ℝ} (hr₀ : 0 < r₀)
    (hW : ∀ y : E, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) (u h : E) {a : ℝ}
    (hu : N u ≤ r₀ / 3) (ha : N h ≤ a) (ha' : a ≤ r₀ / 12) :
    ‖W (u + h) - W u‖ ≤ 6 * M * a / r₀ := by
  have hNh := hN0 h
  have hstep : ∀ ε : ℝ, 0 < ε → ε ≤ r₀ / 12 →
      ‖W (u + h) - W u‖ ≤ 6 * M * (a + ε) / r₀ := by
    intro ε hε hε'
    have ha0 : 0 < a + ε := by linarith
    have hρ : 2 ≤ r₀ / (3 * (a + ε)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have e1 : r₀ / (3 * (a + ε)) * (a + ε) = r₀ / 3 := by
      field_simp
    have h1 : r₀ / (3 * (a + ε)) * N h ≤ r₀ / 3 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have key := norm_sub_le_of_gauge hN hN0 hNadd hW hM hρ u h (by linarith)
    have e3 : 2 * M / (r₀ / (3 * (a + ε))) = 6 * M * (a + ε) / r₀ := by
      rw [div_div_eq_mul_div]
      ring
    rw [e3] at key
    exact key
  have hfin := le_of_forall_pos_le_shift (div_pos hr₀ (by norm_num : (0 : ℝ) < 12))
    (f := fun ε : ℝ ↦ 6 * M * (a + ε) / r₀) (by fun_prop) hstep
  simp only [add_zero] at hfin
  exact hfin

/-- **The combination of the changes of a function that is additive in a matrix.** For a
    function `Λ M x` additive in the matrix `M`, four points `p0`, `p1`, `p2`, `p3` at which
    its first differences `p2 → p3` and `p0 → p1` are at most `cF ‖M‖` and its mixed second
    difference at most `cS ‖M‖`: for two matrices `δp`, `δm`,
    `|(Λ δp p3 - Λ δp p2) + (Λ δm p1 - Λ δm p0)| ≤ cF ‖δp + δm‖ + cS / 2 ‖δp - δm‖`. -/
theorem abs_matrix_combination_le {ι : Type*} {d : ℕ}
    (Λ : Matrix (Fin d) (Fin d) ℂ → (ι → ℝ) → ℝ)
    (hadd : ∀ M₁ M₂ x, Λ (M₁ + M₂) x = Λ M₁ x + Λ M₂ x)
    (hsub : ∀ M₁ M₂ x, Λ (M₁ - M₂) x = Λ M₁ x - Λ M₂ x)
    (p0 p1 p2 p3 : ι → ℝ) {cF cS : ℝ}
    (hF1 : ∀ M, |Λ M p3 - Λ M p2| ≤ cF * ‖M‖) (hF2 : ∀ M, |Λ M p1 - Λ M p0| ≤ cF * ‖M‖)
    (hS : ∀ M, |(Λ M p3 - Λ M p1) - (Λ M p2 - Λ M p0)| ≤ cS * ‖M‖)
    (δp δm : Matrix (Fin d) (Fin d) ℂ) :
    |(Λ δp p3 - Λ δp p2) + (Λ δm p1 - Λ δm p0)| ≤
      cF * ‖δp + δm‖ + cS / 2 * ‖δp - δm‖ := by
  have a1 := abs_le.mp (hF1 (δp + δm))
  have a2 := abs_le.mp (hF2 (δp + δm))
  have a3 := abs_le.mp (hS (δp - δm))
  simp only [hadd, hsub] at a1 a2 a3
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- The sum over the face offsets and the permutations, with the weight `a / 192`, of numbers
    of size at most `B` has the size at most `|a| B`. -/
theorem abs_pathSum_le (a : ℝ) (ν : Fin 4) (x : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → ℝ)
    {B : ℝ} (hx : ∀ η σ, |x η σ| ≤ B) :
    |a / 192 * ∑ η ∈ faceOffsets4D ν, ∑ σ : Equiv.Perm (Fin 4), x η σ| ≤ |a| * B := by
  have h24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hX : |∑ η ∈ faceOffsets4D ν, ∑ σ : Equiv.Perm (Fin 4), x η σ| ≤ 192 * B := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun σ _ ↦ hx η σ))).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.sum_const, card_faceOffsets4D, Finset.card_univ, h24,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 192)]
  calc |a| / 192 * _ ≤ |a| / 192 * (192 * B) :=
        mul_le_mul_of_nonneg_left hX (div_nonneg (abs_nonneg _) (by norm_num))
    _ = |a| * B := by ring

end GaugeFirst

/-! ## Section 2. The word of a path with a matrix in the place of the coarse element -/

section PathWord

variable (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
  [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
  (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4))

/-- The ten letters of a path of a coarse link before its constant letter. -/
def pathPrefix : List (ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ)) :=
  fwdTransLetters L Nc Nf V_bg (dblSite4D (shiftSite4D ℓ.1 ℓ.2)) η σ ++
    ([adjLetter L Nc Nf V_bg (shiftSite4D (blockSite4D ℓ.1 η : Site4D Nf) ℓ.2, ℓ.2),
        adjLetter L Nc Nf V_bg ((blockSite4D ℓ.1 η : Site4D Nf), ℓ.2)] ++
      adjTransLetters L Nc Nf V_bg (dblSite4D ℓ.1) η σ)

/-- The word of a path of a coarse link with a matrix in the place of the coarse element. -/
def pathWordM (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) :
    List (ChartLetter L.repDim (Fin (blockFibreDim L Nc Nf) → ℂ)) :=
  pathPrefix L Nc Nf V_bg ℓ η σ ++ [constLetter M]

/-- The word of a path at a coarse element is the word with the matrix of the element. -/
theorem pathLetters_eq_pathWordM (v : carrierRange L) :
    pathLetters L Nc Nf V_bg ℓ η σ v = pathWordM L Nc Nf V_bg ℓ η σ v.1.1 := by
  unfold pathLetters pathWordM pathPrefix
  simp only [List.append_assoc]

theorem length_pathPrefix : (pathPrefix L Nc Nf V_bg ℓ η σ).length = 10 := by
  unfold pathPrefix fwdTransLetters adjTransLetters
  rfl

theorem pathPrefix_unitary : ∀ l ∈ pathPrefix L Nc Nf V_bg ℓ η σ, UnitaryLetter l := by
  intro l hl
  have h := linkLetter_pathLetters L Nc Nf V_bg 0 ℓ η σ 1 l (by
    rw [pathLetters_eq_pathWordM]
    exact List.mem_append_left _ hl)
  exact h.1

/-- The matrix of the word with a matrix is the matrix of the ten letters times the matrix. -/
theorem chartWordVal_pathWordM (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartWordVal (pathWordM L Nc Nf V_bg ℓ η σ M) y =
      chartWordVal (pathPrefix L Nc Nf V_bg ℓ η σ) y * M := by
  unfold pathWordM
  rw [chartWordVal_append, chartWordVal_cons, chartWordVal_nil, chartLetterVal_constLetter,
    Matrix.mul_one]

theorem chartWordGauge_pathWordM (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartWordGauge (pathWordM L Nc Nf V_bg ℓ η σ M) y =
      chartWordGauge (pathPrefix L Nc Nf V_bg ℓ η σ) y := by
  unfold pathWordM
  rw [chartWordGauge_append, chartWordGauge_cons, chartWordGauge_nil, norm_X_constLetter,
    add_zero, add_zero]

/-- The trace of the word with a matrix is additive in the matrix. -/
theorem chartWordTrace_pathWordM_add (M₁ M₂ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ (M₁ + M₂)) y =
      chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ M₁) y +
        chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ M₂) y := by
  unfold chartWordTrace
  rw [chartWordVal_pathWordM, chartWordVal_pathWordM, chartWordVal_pathWordM, Matrix.mul_add,
    Matrix.trace_add]

theorem chartWordTrace_pathWordM_sub (M₁ M₂ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ) :
    chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ (M₁ - M₂)) y =
      chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ M₁) y -
        chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ M₂) y := by
  unfold chartWordTrace
  rw [chartWordVal_pathWordM, chartWordVal_pathWordM, chartWordVal_pathWordM, Matrix.mul_sub,
    Matrix.trace_sub]

/-- **The bound of the trace of the word with a matrix.** Where the gauge of the ten letters
    is at most `1 / 2`: `‖trace‖ ≤ traceNorm d * (2 ^ 10 * ‖M‖)`. -/
theorem norm_chartWordTrace_pathWordM_le (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (y : Fin (blockFibreDim L Nc Nf) → ℂ)
    (hy : chartWordGauge (pathPrefix L Nc Nf V_bg ℓ η σ) y ≤ 1 / 2) :
    ‖chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ M) y‖ ≤
      traceNorm L.repDim * (2 ^ 10 * ‖M‖) := by
  have h1 := norm_chartWordVal_mul_le (pathPrefix L Nc Nf V_bg ℓ η σ)
    (pathPrefix_unitary L Nc Nf V_bg ℓ η σ) y (n := 1 / 2) (by norm_num) le_rfl
    (norm_le_of_chartWordGauge_le _ y hy) M
  rw [length_pathPrefix] at h1
  have e2 : (1 + 2 * (1 / 2 : ℝ)) = 2 := by norm_num
  rw [e2] at h1
  unfold chartWordTrace
  rw [chartWordVal_pathWordM]
  exact (norm_trace_le_traceNorm _).trans (mul_le_mul_of_nonneg_left h1 (traceNorm_nonneg _))

/-- On the box of the radius `r` the gauge of the ten letters is at most `10 sqrt m r`. -/
theorem chartWordGauge_pathPrefix_le {r : ℝ} (hr0 : 0 ≤ r)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) (hx : ∀ j, |x j| ≤ r) :
    chartWordGauge (pathPrefix L Nc Nf V_bg ℓ η σ) (fun i ↦ (x i : ℂ)) ≤
      10 * (Real.sqrt (blockFibreLieDim L : ℝ) * r) := by
  have h := chartWordGauge_pathLetters_le L Nc Nf V_bg ℓ η σ 1 hr0 x hx
  rwa [pathLetters_eq_pathWordM, chartWordGauge_pathWordM] at h

/-- The real part of the trace of the word of a path with a matrix, at a real chart vector. -/
def pathRe (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  (chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ M) (fun i ↦ (x i : ℂ))).re

/-- **The first difference of the real part of the trace of the word with a matrix.** On the
    box of the radius `r`, `sqrt m r ≤ 1 / 240`: at most `12 traceNorm d 2 ^ 10 ‖M‖` times the
    gauge of the ten letters at the step. -/
theorem abs_pathRe_firstDiff_le (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (u t : Fin (blockFibreDim L Nc Nf) → ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 240) (hu : ∀ j, |u j| ≤ r)
    (ht : ∀ j, |t j| ≤ r) :
    |pathRe L Nc Nf V_bg ℓ η σ M (u + t) - pathRe L Nc Nf V_bg ℓ η σ M u| ≤
      12 * (traceNorm L.repDim * (2 ^ 10 * ‖M‖)) *
        chartWordGauge (pathPrefix L Nc Nf V_bg ℓ η σ) (fun i ↦ (t i : ℂ)) := by
  have gu := chartWordGauge_pathPrefix_le L Nc Nf V_bg ℓ η σ hr0 u hu
  have gt := chartWordGauge_pathPrefix_le L Nc Nf V_bg ℓ η σ hr0 t ht
  have hM : ∀ y : Fin (blockFibreDim L Nc Nf) → ℂ,
      chartWordGauge (pathWordM L Nc Nf V_bg ℓ η σ M) y ≤ 1 / 2 →
      ‖chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ M) y‖ ≤
        traceNorm L.repDim * (2 ^ 10 * ‖M‖) := fun y hy ↦
    norm_chartWordTrace_pathWordM_le L Nc Nf V_bg ℓ η σ M y
      (by rwa [chartWordGauge_pathWordM] at hy)
  have key := norm_firstDiff_le_of_gauge_bounds
    (chartWordGauge_smul (pathWordM L Nc Nf V_bg ℓ η σ M))
    (chartWordGauge_nonneg (pathWordM L Nc Nf V_bg ℓ η σ M))
    (chartWordGauge_add_le (pathWordM L Nc Nf V_bg ℓ η σ M)) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun y _ ↦ differentiable_chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ M) y) hM
    (fun i ↦ (u i : ℂ)) (fun i ↦ (t i : ℂ))
    (a := chartWordGauge (pathPrefix L Nc Nf V_bg ℓ η σ) (fun i ↦ (t i : ℂ)))
    (by rw [chartWordGauge_pathWordM]; linarith)
    (le_of_eq (chartWordGauge_pathWordM L Nc Nf V_bg ℓ η σ M _)) (by linarith)
  have e : pathRe L Nc Nf V_bg ℓ η σ M (u + t) - pathRe L Nc Nf V_bg ℓ η σ M u =
      (chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ M)
          ((fun i ↦ (u i : ℂ)) + fun i ↦ (t i : ℂ)) -
        chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ M) (fun i ↦ (u i : ℂ))).re := by
    unfold pathRe
    rw [ofReal_add_chart u t, Complex.sub_re]
  rw [e]
  refine (Complex.abs_re_le_norm _).trans (key.trans (le_of_eq ?_))
  ring

/-- **The mixed second difference of the real part of the trace of the word with a matrix.**
    On the box of the radius `r`, `sqrt m r ≤ 1 / 240`: at most
    `144 traceNorm d 2 ^ 10 ‖M‖` times the gauges of the ten letters at the two steps. -/
theorem abs_pathRe_mixedSecond_le (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (u s t : Fin (blockFibreDim L Nc Nf) → ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 240) (hu : ∀ j, |u j| ≤ r)
    (hs : ∀ j, |s j| ≤ r) (ht : ∀ j, |t j| ≤ r) :
    |(pathRe L Nc Nf V_bg ℓ η σ M (u + s + t) - pathRe L Nc Nf V_bg ℓ η σ M (u + t)) -
        (pathRe L Nc Nf V_bg ℓ η σ M (u + s) - pathRe L Nc Nf V_bg ℓ η σ M u)| ≤
      144 * (traceNorm L.repDim * (2 ^ 10 * ‖M‖)) *
        chartWordGauge (pathPrefix L Nc Nf V_bg ℓ η σ) (fun i ↦ (s i : ℂ)) *
        chartWordGauge (pathPrefix L Nc Nf V_bg ℓ η σ) (fun i ↦ (t i : ℂ)) := by
  have gu := chartWordGauge_pathPrefix_le L Nc Nf V_bg ℓ η σ hr0 u hu
  have gs := chartWordGauge_pathPrefix_le L Nc Nf V_bg ℓ η σ hr0 s hs
  have gt := chartWordGauge_pathPrefix_le L Nc Nf V_bg ℓ η σ hr0 t ht
  have hM : ∀ y : Fin (blockFibreDim L Nc Nf) → ℂ,
      chartWordGauge (pathWordM L Nc Nf V_bg ℓ η σ M) y ≤ 1 / 2 →
      ‖chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ M) y‖ ≤
        traceNorm L.repDim * (2 ^ 10 * ‖M‖) := fun y hy ↦
    norm_chartWordTrace_pathWordM_le L Nc Nf V_bg ℓ η σ M y
      (by rwa [chartWordGauge_pathWordM] at hy)
  have key := norm_mixedSecondDiff_le_gauge
    (differentiable_chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ M))
    (chartWordGauge_smul (pathWordM L Nc Nf V_bg ℓ η σ M))
    (chartWordGauge_add_le (pathWordM L Nc Nf V_bg ℓ η σ M)) (by norm_num : (0 : ℝ) < 1 / 2)
    hM (fun i ↦ (u i : ℂ)) (fun i ↦ (s i : ℂ)) (fun i ↦ (t i : ℂ))
    (a := chartWordGauge (pathPrefix L Nc Nf V_bg ℓ η σ) (fun i ↦ (s i : ℂ)))
    (b := chartWordGauge (pathPrefix L Nc Nf V_bg ℓ η σ) (fun i ↦ (t i : ℂ)))
    (by rw [chartWordGauge_pathWordM]; linarith)
    (le_of_eq (chartWordGauge_pathWordM L Nc Nf V_bg ℓ η σ M _)) (by linarith)
    (le_of_eq (chartWordGauge_pathWordM L Nc Nf V_bg ℓ η σ M _)) (by linarith)
  have e : (pathRe L Nc Nf V_bg ℓ η σ M (u + s + t) - pathRe L Nc Nf V_bg ℓ η σ M (u + t)) -
        (pathRe L Nc Nf V_bg ℓ η σ M (u + s) - pathRe L Nc Nf V_bg ℓ η σ M u) =
      ((chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ M)
            ((fun i ↦ (u i : ℂ)) + (fun i ↦ (s i : ℂ)) + fun i ↦ (t i : ℂ)) -
          chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ M)
            ((fun i ↦ (u i : ℂ)) + fun i ↦ (t i : ℂ))) -
        (chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ M)
            ((fun i ↦ (u i : ℂ)) + fun i ↦ (s i : ℂ)) -
          chartWordTrace (pathWordM L Nc Nf V_bg ℓ η σ M) (fun i ↦ (u i : ℂ)))).re := by
    unfold pathRe
    rw [ofReal_add_chart (u + s) t, ofReal_add_chart u s, ofReal_add_chart u t]
    simp only [Complex.sub_re]
  rw [e]
  refine (Complex.abs_re_le_norm _).trans (key.trans (le_of_eq ?_))
  ring

end PathWord

/-! ## Section 3. The link action with a matrix in the place of the coarse element -/

/-- The link action of a coarse link at the chart field, with a matrix in the place of the
    coarse element: additive in the matrix. -/
def linkActM (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc) (a : ℝ) (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) : ℝ :=
  a / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    pathRe L Nc Nf V_bg ℓ η σ M x

/-- The link action at a coarse element is the link action with the matrix of the element. -/
theorem stapledLinkAct_eq_linkActM (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc) (a : ℝ) (v : carrierRange L) (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg x) ℓ v =
      linkActM L Nc Nf V_bg ℓ a v.1.1 x := by
  rw [stapledLinkAct_chartField_eq]
  unfold linkActM pathRe
  simp only [pathLetters_eq_pathWordM]

theorem linkActM_add (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc) (a : ℝ) (M₁ M₂ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    linkActM L Nc Nf V_bg ℓ a (M₁ + M₂) x =
      linkActM L Nc Nf V_bg ℓ a M₁ x + linkActM L Nc Nf V_bg ℓ a M₂ x := by
  unfold linkActM pathRe
  simp only [chartWordTrace_pathWordM_add, Complex.add_re, Finset.sum_add_distrib]
  ring

theorem linkActM_sub (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc) (a : ℝ) (M₁ M₂ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    linkActM L Nc Nf V_bg ℓ a (M₁ - M₂) x =
      linkActM L Nc Nf V_bg ℓ a M₁ x - linkActM L Nc Nf V_bg ℓ a M₂ x := by
  unfold linkActM pathRe
  simp only [chartWordTrace_pathWordM_sub, Complex.sub_re, Finset.sum_sub_distrib]
  ring

/-- **The first difference of the link action with a matrix.** On the box of the radius `r`,
    `sqrt m r ≤ 1 / 240`, for a step whose coordinates are at most `ρ`:
    `|a| (120 traceNorm d 2 ^ 10 sqrt m ρ) ‖M‖`. -/
theorem abs_linkActM_firstDiff_le (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc) (a : ℝ) (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (u t : Fin (blockFibreDim L Nc Nf) → ℝ) {r ρ : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 240) (hu : ∀ j, |u j| ≤ r)
    (ht : ∀ j, |t j| ≤ r) (hρ0 : 0 ≤ ρ) (htρ : ∀ j, |t j| ≤ ρ) :
    |linkActM L Nc Nf V_bg ℓ a M (u + t) - linkActM L Nc Nf V_bg ℓ a M u| ≤
      |a| * (120 * traceNorm L.repDim * 2 ^ 10 * Real.sqrt (blockFibreLieDim L : ℝ) * ρ) *
        ‖M‖ := by
  have e : linkActM L Nc Nf V_bg ℓ a M (u + t) - linkActM L Nc Nf V_bg ℓ a M u =
      a / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (pathRe L Nc Nf V_bg ℓ η σ M (u + t) - pathRe L Nc Nf V_bg ℓ η σ M u) := by
    unfold linkActM
    simp only [Finset.sum_sub_distrib]
    ring
  rw [e]
  have hK : 0 ≤ 12 * (traceNorm L.repDim * (2 ^ 10 * ‖M‖)) :=
    mul_nonneg (by norm_num)
      (mul_nonneg (traceNorm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)))
  refine (abs_pathSum_le a ℓ.2 _
    (B := 12 * (traceNorm L.repDim * (2 ^ 10 * ‖M‖)) *
      (10 * (Real.sqrt (blockFibreLieDim L : ℝ) * ρ))) fun η σ ↦ ?_).trans (le_of_eq (by ring))
  exact (abs_pathRe_firstDiff_le L Nc Nf V_bg ℓ η σ M u t hr0 hr hu ht).trans
    (mul_le_mul_of_nonneg_left (chartWordGauge_pathPrefix_le L Nc Nf V_bg ℓ η σ hρ0 t htρ) hK)

/-- **The mixed second difference of the link action with a matrix.** On the box of the radius
    `r`, `sqrt m r ≤ 1 / 240`, for steps whose coordinates are at most `ρs` and `ρt`:
    `|a| (14400 traceNorm d 2 ^ 10 (sqrt m) ^ 2 ρs ρt) ‖M‖`. -/
theorem abs_linkActM_mixedSecond_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (a : ℝ)
    (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (u s t : Fin (blockFibreDim L Nc Nf) → ℝ) {r ρs ρt : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 240) (hu : ∀ j, |u j| ≤ r)
    (hs : ∀ j, |s j| ≤ r) (ht : ∀ j, |t j| ≤ r) (hρs0 : 0 ≤ ρs) (hsρ : ∀ j, |s j| ≤ ρs)
    (hρt0 : 0 ≤ ρt) (htρ : ∀ j, |t j| ≤ ρt) :
    |(linkActM L Nc Nf V_bg ℓ a M (u + s + t) - linkActM L Nc Nf V_bg ℓ a M (u + t)) -
        (linkActM L Nc Nf V_bg ℓ a M (u + s) - linkActM L Nc Nf V_bg ℓ a M u)| ≤
      |a| * (14400 * traceNorm L.repDim * 2 ^ 10 * Real.sqrt (blockFibreLieDim L : ℝ) ^ 2 *
        ρs * ρt) * ‖M‖ := by
  have e : (linkActM L Nc Nf V_bg ℓ a M (u + s + t) - linkActM L Nc Nf V_bg ℓ a M (u + t)) -
        (linkActM L Nc Nf V_bg ℓ a M (u + s) - linkActM L Nc Nf V_bg ℓ a M u) =
      a / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        ((pathRe L Nc Nf V_bg ℓ η σ M (u + s + t) - pathRe L Nc Nf V_bg ℓ η σ M (u + t)) -
          (pathRe L Nc Nf V_bg ℓ η σ M (u + s) - pathRe L Nc Nf V_bg ℓ η σ M u)) := by
    unfold linkActM
    simp only [Finset.sum_sub_distrib]
    ring
  rw [e]
  have hK : 0 ≤ 144 * (traceNorm L.repDim * (2 ^ 10 * ‖M‖)) :=
    mul_nonneg (by norm_num)
      (mul_nonneg (traceNorm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)))
  refine (abs_pathSum_le a ℓ.2 _
    (B := 144 * (traceNorm L.repDim * (2 ^ 10 * ‖M‖)) *
      (10 * (Real.sqrt (blockFibreLieDim L : ℝ) * ρs)) *
      (10 * (Real.sqrt (blockFibreLieDim L : ℝ) * ρt))) fun η σ ↦ ?_).trans
    (le_of_eq (by ring))
  refine (abs_pathRe_mixedSecond_le L Nc Nf V_bg ℓ η σ M u s t hr0 hr hu hs ht).trans ?_
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (chartWordGauge_pathPrefix_le L Nc Nf V_bg ℓ η σ hρs0 s hsρ) hK)
    (chartWordGauge_pathPrefix_le L Nc Nf V_bg ℓ η σ hρt0 t htρ) (chartWordGauge_nonneg _ _)
    (mul_nonneg hK (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hρs0)))

/-- **The combination of the changes of the link actions of a set of coarse links at two
    families of matrices.** -/
theorem abs_sum_linkActM_combination_le (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (S : Finset (Link4D Nc)) (a : ℝ)
    (δp δm : Link4D Nc → Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
    (u s t : Fin (blockFibreDim L Nc Nf) → ℝ) {r ρs ρt : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 240) (hu : ∀ j, |u j| ≤ r)
    (hus : ∀ j, |(u + s) j| ≤ r) (hs : ∀ j, |s j| ≤ r) (ht : ∀ j, |t j| ≤ r)
    (hρs0 : 0 ≤ ρs) (hsρ : ∀ j, |s j| ≤ ρs) (hρt0 : 0 ≤ ρt) (htρ : ∀ j, |t j| ≤ ρt) :
    |∑ ℓ ∈ S, ((linkActM L Nc Nf V_bg ℓ a (δp ℓ) (u + s + t) -
            linkActM L Nc Nf V_bg ℓ a (δp ℓ) (u + s)) +
          (linkActM L Nc Nf V_bg ℓ a (δm ℓ) (u + t) - linkActM L Nc Nf V_bg ℓ a (δm ℓ) u))| ≤
      ∑ ℓ ∈ S, (|a| * (120 * traceNorm L.repDim * 2 ^ 10 *
            Real.sqrt (blockFibreLieDim L : ℝ) * ρt) * ‖δp ℓ + δm ℓ‖ +
          |a| * (14400 * traceNorm L.repDim * 2 ^ 10 *
            Real.sqrt (blockFibreLieDim L : ℝ) ^ 2 * ρs * ρt) / 2 * ‖δp ℓ - δm ℓ‖) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  exact abs_matrix_combination_le (linkActM L Nc Nf V_bg ℓ a)
    (linkActM_add L Nc Nf V_bg ℓ a) (linkActM_sub L Nc Nf V_bg ℓ a) u (u + t) (u + s)
    (u + s + t)
    (fun M ↦ abs_linkActM_firstDiff_le L Nc Nf V_bg ℓ a M (u + s) t hr0 hr hus ht hρt0 htρ)
    (fun M ↦ abs_linkActM_firstDiff_le L Nc Nf V_bg ℓ a M u t hr0 hr hu ht hρt0 htρ)
    (fun M ↦ abs_linkActM_mixedSecond_le L Nc Nf V_bg ℓ a M u s t hr0 hr hu hs ht hρs0 hsρ
      hρt0 htρ)
    (δp ℓ) (δm ℓ)

/-- **THE DIFFERENCE OF THE CLASSICAL CHAINS AT TWO COARSE FIELDS IS A SUM OF LINK ACTIONS WITH
    THE DIFFERENCES OF THE COARSE MATRICES.** -/
theorem classicalChain_sub_eq_linkActM (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V V' : Link4D Nc → G)
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) :
    classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V' z -
        classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V z =
      -(∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H),
          linkActM L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg
              W_out)) ℓ a_ker
            ((carrierOnto L (V' ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1)
            (chainToFull L hNf z₀ r_in n H z)) -
        (classicalChart L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
            (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out) W_bg W_out V'
            0 -
          classicalChart L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
            (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out) W_bg W_out V
            0) := by
  rw [classicalChain_eq_fullClassical, classicalChain_eq_fullClassical]
  unfold fullClassical fullWords
  simp only [stapledLinkAct_eq_linkActM, linkActM_sub, Finset.sum_sub_distrib]
  ring

/-! ## Section 4. The head part of a point of a chain -/

section HeadPart

variable (D : ℕ → ℕ)

/-- The head part of a flat vector of the layers `0, …, K`: its coordinates on the layer `K`,
    zero on the other layers. -/
def headPart (K : ℕ) (y : Fin (flatDim D K) → ℝ) : Fin (flatDim D K) → ℝ :=
  fun i ↦ if flatLay D K i = K then y i else 0

theorem headPart_of_head (K : ℕ) (y : Fin (flatDim D K) → ℝ) {i : Fin (flatDim D K)}
    (h : flatLay D K i = K) : headPart D K y i = y i := ite_eq_left h

theorem abs_headPart_le (K : ℕ) (y : Fin (flatDim D K) → ℝ) (i : Fin (flatDim D K)) :
    |headPart D K y i| ≤ |y i| := by
  unfold headPart
  by_cases h : flatLay D K i = K
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, abs_zero]
    exact abs_nonneg _

/-- The sum of the squares of the head part is the square of the length on the top layer. -/
theorem sum_sq_headPart (K : ℕ) (y : Fin (flatDim D K) → ℝ) :
    ∑ i, headPart D K y i ^ 2 = layerSq (flatLay D K) K y 0 := by
  unfold headPart layerSq
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : flatLay D K i = K
  · rw [ite_eq_left h, ite_eq_left h, Pi.zero_apply, sub_zero]
  · rw [ite_eq_right h, ite_eq_right h]
    norm_num

/-- Two flat vectors that agree on the top layer have the same head. -/
theorem flatHead_congr_of_layer (n : ℕ) {p q : Fin (flatDim D (n + 1)) → ℝ}
    (h : ∀ i, flatLay D (n + 1) i = n + 1 → p i = q i) :
    flatHead D (n + 1) p = flatHead D (n + 1) q := by
  funext i
  exact h (Fin.castAdd (flatDim D n) i) (flatLay_castAdd n i)

end HeadPart

/-! ## Section 5. The head source of the second difference of the classical frames -/

/-- **THE CONSTANT OF THE HEAD SOURCE.** For three coarse fields `V`, `Vp`, `Vm`, a set `S` of
    coarse links and the length `Hs` on the head of the difference of the two outer points:
    `|a_ker| traceNorm d 2 ^ 10 sqrt m` times the sum over `S` of `120` times the norm of the
    second difference `(Vp - V) + (Vm - V)` of the coarse matrices plus `7200 sqrt m Hs` times
    the norm of their first difference `(Vp - V) - (Vm - V)`. -/
def headSourceConst (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ} (a_ker : ℝ)
    (S : Finset (Link4D Nc)) (V Vp Vm : Link4D Nc → G) (Hs : ℝ) : ℝ :=
  |a_ker| * (traceNorm L.repDim * 2 ^ 10) * Real.sqrt (blockFibreLieDim L : ℝ) *
    ∑ ℓ ∈ S,
      (120 * ‖((carrierOnto L (Vp ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1) +
            ((carrierOnto L (Vm ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1)‖ +
        7200 * Real.sqrt (blockFibreLieDim L : ℝ) * Hs *
          ‖((carrierOnto L (Vp ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1) -
            ((carrierOnto L (Vm ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1)‖)

theorem headSourceConst_nonneg (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    (a_ker : ℝ) (S : Finset (Link4D Nc)) (V Vp Vm : Link4D Nc → G) {Hs : ℝ} (hHs : 0 ≤ Hs) :
    0 ≤ headSourceConst L a_ker S V Vp Vm Hs :=
  mul_nonneg
    (mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (traceNorm_nonneg _) (by positivity)))
      (Real.sqrt_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hHs)
        (norm_nonneg _)))

/-- **THE HEAD SOURCE OF THE SECOND DIFFERENCE OF THE CLASSICAL FRAMES.** For three coarse
    fields `V`, `Vp`, `Vm` that agree on every coarse link whose greatest shell distance is not
    `r_in`, and three points `x0`, `xp`, `xm` of the box of the radius `r_sf` of the chain,
    `sqrt m (3 r_sf) ≤ 1 / 240`: the changes `gp = cc Vp - cc V`, `gm = cc Vm - cc V` of the
    classical chain satisfy
    `(gp (x0 + h) - gp xp) + (gm (x0 - h) - gm xm) ≤ 1 / 2 (γ ‖xp + xm - 2 x0‖ on the head)`,
    `h = (xp - xm) / 2`, `γ = headSourceConst` at the length on the head of `xp - xm`. No
    hypothesis on the background. -/
theorem classicalChain_head_source (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
    (V Vp Vm : Link4D Nc → G)
    (hVp : ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → Vp ℓ = V ℓ)
    (hVm : ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → Vm ℓ = V ℓ)
    {r_sf : ℝ} (hrsf : 0 ≤ r_sf)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * (3 * r_sf) ≤ 1 / 240)
    (x0 xp xm : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ)
    (hx0 : ∀ i, |x0 i| ≤ r_sf) (hxp : ∀ i, |xp i| ≤ r_sf) (hxm : ∀ i, |xm i| ≤ r_sf) :
    ((classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vp
            (fun i ↦ x0 i + (xp i - xm i) / 2) -
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V
            (fun i ↦ x0 i + (xp i - xm i) / 2)) -
        (classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vp xp -
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V xp)) +
      ((classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vm
            (fun i ↦ x0 i - (xp i - xm i) / 2) -
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V
            (fun i ↦ x0 i - (xp i - xm i) / 2)) -
        (classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vm xm -
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V xm)) ≤
      1 / 2 * (headSourceConst L a_ker
          (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) V Vp Vm
          (layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1)
            xp xm) *
        layerNorm (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
          (n + 1)) 0 (fun i ↦ xp i + xm i - 2 * x0 i)) := by
  -- the head parts of the two steps
  obtain ⟨sH, hsH⟩ : ∃ sH : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
      (n + 1)) → ℝ, sH = headPart (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)
        (fun i ↦ xp i - xm i) := ⟨_, rfl⟩
  obtain ⟨tH, htH⟩ : ∃ tH : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
      (n + 1)) → ℝ, tH = headPart (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)
        (fun i ↦ -((xp i + xm i - 2 * x0 i) / 2)) := ⟨_, rfl⟩
  have h3 : flatHead (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)
        (fun i ↦ x0 i + (xp i - xm i) / 2) =
      flatHead (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)
        (fun i ↦ xm i + sH i + tH i) :=
    flatHead_congr_of_layer _ n fun i hi ↦ by
      simp only [hsH, htH, headPart_of_head _ (n + 1) _ hi]
      ring
  have h2 : flatHead (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) xp =
      flatHead (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)
        (fun i ↦ xm i + sH i) :=
    flatHead_congr_of_layer _ n fun i hi ↦ by
      simp only [hsH, headPart_of_head _ (n + 1) _ hi]
      ring
  have h1 : flatHead (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)
        (fun i ↦ x0 i - (xp i - xm i) / 2) =
      flatHead (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)
        (fun i ↦ xm i + tH i) :=
    flatHead_congr_of_layer _ n fun i hi ↦ by
      simp only [htH, headPart_of_head _ (n + 1) _ hi]
      ring
  rw [classicalChain_sub_congr_head L hNf z₀ r_in n H a_ker W_bg W_out V Vp hVp _ _ h3,
    classicalChain_sub_congr_head L hNf z₀ r_in n H a_ker W_bg W_out V Vp hVp _ _ h2,
    classicalChain_sub_congr_head L hNf z₀ r_in n H a_ker W_bg W_out V Vm hVm _ _ h1,
    classicalChain_sub_eq_linkActM L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V Vp
      (fun i ↦ xm i + sH i + tH i),
    classicalChain_sub_eq_linkActM L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V Vp
      (fun i ↦ xm i + sH i),
    classicalChain_sub_eq_linkActM L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V Vm
      (fun i ↦ xm i + tH i),
    classicalChain_sub_eq_linkActM L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V Vm xm]
  -- the points of the chart of the whole lattice
  obtain ⟨u, hu_def⟩ : ∃ u : Fin (blockFibreDim L Nc Nf) → ℝ,
      u = chainToFull L hNf z₀ r_in (n + 1) H xm := ⟨_, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ s : Fin (blockFibreDim L Nc Nf) → ℝ,
      s = chainToFull L hNf z₀ r_in (n + 1) H sH := ⟨_, rfl⟩
  obtain ⟨t, ht_def⟩ : ∃ t : Fin (blockFibreDim L Nc Nf) → ℝ,
      t = chainToFull L hNf z₀ r_in (n + 1) H tH := ⟨_, rfl⟩
  have y2 : chainToFull L hNf z₀ r_in (n + 1) H (fun i ↦ xm i + sH i) = u + s := by
    rw [hu_def, hs_def]
    exact chainToFull_add L hNf z₀ r_in (n + 1) H xm sH
  have y1 : chainToFull L hNf z₀ r_in (n + 1) H (fun i ↦ xm i + tH i) = u + t := by
    rw [hu_def, ht_def]
    exact chainToFull_add L hNf z₀ r_in (n + 1) H xm tH
  have y3 : chainToFull L hNf z₀ r_in (n + 1) H (fun i ↦ xm i + sH i + tH i) = u + s + t := by
    have h := chainToFull_add L hNf z₀ r_in (n + 1) H (fun i ↦ xm i + sH i) tH
    rw [y2] at h
    rw [ht_def]
    exact h
  rw [y3, y2, y1, ← hu_def]
  -- the bounds of the coordinates
  have h3r : (0 : ℝ) ≤ 3 * r_sf := by linarith
  have hsH_b : ∀ i, |sH i| ≤ 3 * r_sf := fun i ↦ by
    rw [hsH]
    refine (abs_headPart_le _ (n + 1) _ i).trans ?_
    have a1 := abs_le.mp (hxp i)
    have a2 := abs_le.mp (hxm i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htH_b : ∀ i, |tH i| ≤ 3 * r_sf := fun i ↦ by
    rw [htH]
    refine (abs_headPart_le _ (n + 1) _ i).trans ?_
    have a0 := abs_le.mp (hx0 i)
    have a1 := abs_le.mp (hxp i)
    have a2 := abs_le.mp (hxm i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hu_b : ∀ j, |u j| ≤ 3 * r_sf := fun j ↦ by
    rw [hu_def]
    exact abs_chainToFull_le L hNf z₀ r_in (n + 1) H h3r xm
      (fun i ↦ (hxm i).trans (by linarith)) j
  have hs_b : ∀ j, |s j| ≤ 3 * r_sf := fun j ↦ by
    rw [hs_def]
    exact abs_chainToFull_le L hNf z₀ r_in (n + 1) H h3r sH hsH_b j
  have ht_b : ∀ j, |t j| ≤ 3 * r_sf := fun j ↦ by
    rw [ht_def]
    exact abs_chainToFull_le L hNf z₀ r_in (n + 1) H h3r tH htH_b j
  have hus_b : ∀ j, |(u + s) j| ≤ 3 * r_sf := fun j ↦ by
    rw [← y2]
    refine abs_chainToFull_le L hNf z₀ r_in (n + 1) H h3r _ (fun i ↦ ?_) j
    have a1 := abs_le.mp (hxp i)
    have a2 := abs_le.mp (hxm i)
    have a3 := abs_le.mp ((abs_headPart_le _ (n + 1) (fun i ↦ xp i - xm i) i).trans
      (abs_le.mpr ⟨by linarith, by linarith⟩ : |xp i - xm i| ≤ 2 * r_sf))
    rw [hsH]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- the lengths of the two steps
  have hsumS : ∑ i, sH i ^ 2 =
      layerSq (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1)
        xp xm := by
    rw [hsH, sum_sq_headPart]
    unfold layerSq
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.zero_apply, sub_zero]
  have hρs : ∀ j, |s j| ≤
      layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1)
        xp xm := fun j ↦ by
    have h := Real.abs_le_sqrt (Finset.single_le_sum
      (f := fun j' ↦ s j' ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    rw [hs_def, sum_sq_chainToFull, hsumS, ← hs_def] at h
    exact h
  have hLS : 0 ≤ layerSq (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
      (n + 1) (fun i ↦ xp i + xm i - 2 * x0 i) 0 := layerSq_nonneg _ _ _ _
  have hsumT : ∑ i, tH i ^ 2 = 1 / 4 *
      layerSq (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1)
        (fun i ↦ xp i + xm i - 2 * x0 i) 0 := by
    rw [htH, sum_sq_headPart]
    unfold layerSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) i = n + 1
    · rw [ite_eq_left h, ite_eq_left h]
      simp only [Pi.zero_apply, sub_zero]
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have hHD : layerNorm (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
        (n + 1)) 0 (fun i ↦ xp i + xm i - 2 * x0 i) =
      Real.sqrt (layerSq (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
        (n + 1) (fun i ↦ xp i + xm i - 2 * x0 i) 0) := by
    unfold layerNorm
    rw [layerDist_revLay _ (flatLay_le (n + 1)) (Nat.zero_le _)]
    rfl
  have hρt : ∀ j, |t j| ≤ 1 / 2 *
      layerNorm (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
        (n + 1)) 0 (fun i ↦ xp i + xm i - 2 * x0 i) := fun j ↦ by
    have h := Real.abs_le_sqrt (Finset.single_le_sum
      (f := fun j' ↦ t j' ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    rw [ht_def, sum_sq_chainToFull, hsumT, ← ht_def] at h
    refine h.trans ?_
    rw [hHD, Real.sqrt_le_iff]
    refine ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt hLS]
    norm_num
  -- the combination over the coarse links
  have hH := abs_sum_linkActM_combination_le L Nc Nf
    (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg
      W_out))
    (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) a_ker
    (fun ℓ ↦ (carrierOnto L (Vp ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1)
    (fun ℓ ↦ (carrierOnto L (Vm ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1) u s t h3r hr hu_b hus_b
    hs_b ht_b (layerDist_nonneg _ _ _ _) hρs
    (mul_nonneg (by norm_num) (layerNorm_nonneg _ _ _)) hρt
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hH
  have efin : 1 / 2 * (headSourceConst L a_ker
        (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) V Vp Vm
        (layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1)
          xp xm) *
      layerNorm (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
        (n + 1)) 0 (fun i ↦ xp i + xm i - 2 * x0 i)) =
      ∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
        (|a_ker| * (120 * traceNorm L.repDim * 2 ^ 10 *
              Real.sqrt (blockFibreLieDim L : ℝ) *
              (1 / 2 * layerNorm (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                (n + 1)) (n + 1)) 0 (fun i ↦ xp i + xm i - 2 * x0 i))) *
            ‖((carrierOnto L (Vp ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1) +
              ((carrierOnto L (Vm ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1)‖ +
          |a_ker| * (14400 * traceNorm L.repDim * 2 ^ 10 *
              Real.sqrt (blockFibreLieDim L : ℝ) ^ 2 *
              layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1)
                xp xm *
              (1 / 2 * layerNorm (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                (n + 1)) (n + 1)) 0 (fun i ↦ xp i + xm i - 2 * x0 i))) / 2 *
            ‖((carrierOnto L (Vp ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1) -
              ((carrierOnto L (Vm ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1)‖) := by
    unfold headSourceConst
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  have hlo := (abs_le.mp (hH.trans (le_of_eq efin.symm))).1
  linarith [hlo]

end

end Aperanton.HeadSourceOfTheSecondDifferenceOfTheClassicalFramesAtThreeCoarseFields4D
