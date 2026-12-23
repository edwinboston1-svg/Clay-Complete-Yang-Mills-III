/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MaskOfAChartVectorByALinkSetAndTheTwoBlocksOfACoarseLink4D
import Aperanton.MixedSecondAndThirdDifferencesOfATermOnAComplexChartByCauchyEstimates4D
/-!
# The mixed third difference of the classical part of the chart, with a constant free of the
# lattice

Namespace
`Aperanton.MixedThirdDifferenceOfTheClassicalPartOfTheChartWithAConstantFreeOfTheLattice4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`norm_sub_zero_le_of_analytic` (root 2078), `norm_secondDiff_le_of_gauge` (root 2109),
`gauge_line_le`; `le_of_forall_pos_le_shift` (root 2163); the words of the plaquettes and of
the paths (`plaqLetters`, root 2090; `pathLetters`, `stapledLinkAct_chartField_eq`, root 2104;
`norm_chartWordTrace_le_of_unitary`, `linkLetter_pathLetters`, root 2109); the radius of the
paths on the gauge ball (`radHol`, `differentiableAt_radHol`, `norm_radHol_le`, `radHol_real`,
`radBall`, root 2111); the masks by the two blocks of a coarse link (root 2166);
`fullClassical`, `fullClassical_embed_eq` (root 2141); `classicalChain`; `plaqLinkSq`,
`sum_plaqLinkSq` (root 2035); `embedRegChartVec_laws`.

## What it proves

1. `norm_thirdDiff_le_of_gauge`, `norm_mixedThirdDiff_le_of_gauge`,
   `norm_mixedThirdDiff_le_of_gauge_bounds`: for a term `W` differentiable at the points where
   a gauge `N` is at most `r₀` and at most `M` there, the third difference in three vectors
   is at most `8 M / (ρ₁ ρ₂ ρ₃)`, the first difference in `e` of the second difference in `h`
   at most `8 M / (ρ₁ ^ 2 ρ₂)`, and with `N u ≤ r₀ / 3`, `N h ≤ a`, `N e ≤ b`,
   `a, b ≤ r₀ / 24` at most `1728 M a ^ 2 b / r₀ ^ 3`.
2. `mixedThird`, `mixedThird_sum`, `mixedThird_const_mul`, `abs_mixedThird_le_of_gauge`,
   `third_bound_arith`, `mixedThird_maskChart`: the mixed third difference of a function of a
   real chart; at real points it is bounded by statement 1 for a term whose real part it is;
   for a function that reads a mask it is the mixed third difference at the masks.
3. `unitaryWordConst`, `abs_mixedThird_unitaryWord_le`: for the real part of the trace of a
   word of unitary letters the bound is `13824 * unitaryWordConst d (length) * a ^ 2 * b`,
   with no constant matrix of the word in it.
4. `plaqLetters_unitary`, `chartWordGauge_plaqLetters_le_sqrt`,
   `sum_norm_sq_blockFibreEuclField`, `abs_mixedThird_plaq_le`, `length_pathLetters`,
   `linkActThirdConst`, `pathRadiusThirdConst`, `abs_mixedThird_linkAct_le`,
   `abs_mixedThird_pathRadius_le`: the mixed third difference of a plaquette term is at most a
   constant times the squares of `h` on its four links times the root of the squares of `e`
   there; that of the link action and of the radius of the paths of a coarse link at most a
   constant times the squares of the mask of `h` by its two blocks times the root of the
   squares of the mask of `e`.
5. `classicalThirdConst`, `abs_mixedThird_fullClassical_le`: for a background whose pair means
   at the coarse links of the set are at least one, on the box of the radius `r` with
   `sqrt m r ≤ radBall d / 24`,
   `|mixedThird fullClassical u h e| ≤ classicalThirdConst (∑ h j ^ 2) sqrt (∑ e j ^ 2)`,
   `classicalThirdConst = 1990656 unitaryWordConst d 4 +
   |a_ker| (8 linkActThirdConst + 16 pathRadiusThirdConst)`: no number of plaquettes, no
   number of coarse links, no size of the lattice.
6. `chainToFull`, `classicalChain_eq_fullClassical`, `abs_mixedThird_classicalChain_le`,
   `classicalChain_mixedThird_on_box`: the same bound for the classical chain of a punctured
   ring group in the coordinates of the chain, and in the form of the six points `u`, `u ± h`,
   `u + e`, `u + e ± h` of the box of the radius `r_sf`, `sqrt m (2 r_sf) ≤ radBall d / 24`.

## The field it works towards

`classicalChain_mixedThird_on_box` concludes the hypothesis `hT3` of
`layerForceOn_secondDiff` and of `second_difference_of_chain_growth_points` (root 2162) for
`E0` the classical chain of a punctured ring group, `C₃ = classicalThirdConst L a_ker`,
`a = -r_sf`, `b = r_sf`. Through root 2162 it works towards the second differences of the
frames of three coarse fields and the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## The constant at the values its hypotheses force

`unitaryWordConst d len = 2 ^ (len + 1) d`. At SU(2) (`d = 2`, `m = 3`):
`unitaryWordConst 2 4 = 64`, `linkActThirdConst` is about `5.9 * 10 ^ 11`,
`pathRadiusThirdConst` about `1.8 * 10 ^ 14` (the cube of `1 / radBall 2 = 2016` is in it), so
`classicalThirdConst` is about `1.3 * 10 ^ 8 + 2.9 * 10 ^ 15 |a_ker|`. In root 2162 it is
divided by `κ / 2 - δ` with `κ = a_ker / (16 * 10 ^ 8)` (root 2149): the quotient is of the
order `10 ^ 25` at `a_ker = 1`, a number that holds no shell count and no coupling.

## Domain of the theorems

1: every normed space over the complex numbers, every homogeneous subadditive gauge. 2, 3:
finite real charts. 4 to 6: every compact connected simple Lie group with its faithful
representation, coarse and fine tori of four dimensions with the fine sides twice the coarse
sides; 6: punctured ring groups of every number of shells.
-/

set_option autoImplicit false

namespace Aperanton.MixedThirdDifferenceOfTheClassicalPartOfTheChartWithAConstantFreeOfTheLattice4D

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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The third difference of a term on a gauge ball -/

section GaugeThird

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **THE THIRD DIFFERENCE ON A GAUGE BALL.** For `W` differentiable at every point where the
    gauge `N` is at most `r₀` and at most `M` there, `ρ₁, ρ₂, ρ₃ ≥ 2` and
    `N x + ρ₁ N u + ρ₂ N v + ρ₃ N w ≤ r₀`: the difference in `u` of the mixed second
    difference in `v`, `w` is at most `8 M / (ρ₁ ρ₂ ρ₃)`. -/
theorem norm_thirdDiff_le_of_gauge {W : E → ℂ} {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : E, 0 ≤ N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ M : ℝ}
    (hW : ∀ y : E, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) {ρ₁ ρ₂ ρ₃ : ℝ} (hρ₁ : 2 ≤ ρ₁) (hρ₂ : 2 ≤ ρ₂)
    (hρ₃ : 2 ≤ ρ₃) (x u v w : E) (hx : N x + ρ₁ * N u + ρ₂ * N v + ρ₃ * N w ≤ r₀) :
    ‖(W (x + u + v + w) - W (x + u + v) - W (x + u + w) + W (x + u)) -
        (W (x + v + w) - W (x + v) - W (x + w) + W x)‖ ≤ 8 * M / (ρ₁ * ρ₂ * ρ₃) := by
  have hNv : 0 ≤ N v := hN0 v
  have hNw : 0 ≤ N w := hN0 w
  have hρv : N v ≤ ρ₂ * N v := le_mul_of_one_le_left hNv (by linarith)
  have hρw : N w ≤ ρ₃ * N w := le_mul_of_one_le_left hNw (by linarith)
  have hline : ∀ s : ℂ, ‖s‖ ≤ ρ₁ → N (x + s • u) ≤ N x + ρ₁ * N u := fun s hs ↦
    gauge_line_le hN hN0 hNadd x u hs
  have hin0 : ∀ s : ℂ, ‖s‖ ≤ ρ₁ → N (x + s • u) ≤ r₀ := fun s hs ↦ by
    linarith [hline s hs]
  have hin1 : ∀ s : ℂ, ‖s‖ ≤ ρ₁ → N (x + s • u + v) ≤ r₀ := fun s hs ↦ by
    linarith [hline s hs, hNadd (x + s • u) v]
  have hin2 : ∀ s : ℂ, ‖s‖ ≤ ρ₁ → N (x + s • u + w) ≤ r₀ := fun s hs ↦ by
    linarith [hline s hs, hNadd (x + s • u) w]
  have hin3 : ∀ s : ℂ, ‖s‖ ≤ ρ₁ → N (x + s • u + v + w) ≤ r₀ := fun s hs ↦ by
    linarith [hline s hs, hNadd (x + s • u) v, hNadd (x + s • u + v) w]
  have hd : DifferentiableOn ℂ
      (fun s : ℂ ↦ W (x + s • u + v + w) - W (x + s • u + v) - W (x + s • u + w) +
        W (x + s • u)) (Metric.closedBall 0 ρ₁) := by
    intro s hs
    have hs' : ‖s‖ ≤ ρ₁ := mem_closedBall_zero_iff.mp hs
    have hlin : DifferentiableAt ℂ (fun s : ℂ ↦ x + s • u) s :=
      (differentiableAt_const x).add (differentiableAt_id.smul_const u)
    have h0 : DifferentiableAt ℂ (fun s : ℂ ↦ W (x + s • u)) s :=
      DifferentiableAt.comp (g := W) (f := fun s : ℂ ↦ x + s • u) s (hW _ (hin0 s hs')) hlin
    have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ W (x + s • u + v)) s :=
      DifferentiableAt.comp (g := W) (f := fun s : ℂ ↦ x + s • u + v) s (hW _ (hin1 s hs'))
        (hlin.add_const v)
    have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ W (x + s • u + w)) s :=
      DifferentiableAt.comp (g := W) (f := fun s : ℂ ↦ x + s • u + w) s (hW _ (hin2 s hs'))
        (hlin.add_const w)
    have h3 : DifferentiableAt ℂ (fun s : ℂ ↦ W (x + s • u + v + w)) s :=
      DifferentiableAt.comp (g := W) (f := fun s : ℂ ↦ x + s • u + v + w) s
        (hW _ (hin3 s hs')) ((hlin.add_const v).add_const w)
    exact (((h3.sub h1).sub h2).add h0).differentiableWithinAt
  have hB : ∀ s ∈ Metric.sphere (0 : ℂ) ρ₁,
      ‖(fun s : ℂ ↦ W (x + s • u + v + w) - W (x + s • u + v) - W (x + s • u + w) +
        W (x + s • u)) s‖ ≤ 4 * M / (ρ₂ * ρ₃) := by
    intro s hs
    have hs' : ‖s‖ ≤ ρ₁ := (mem_sphere_zero_iff_norm.mp hs).le
    exact norm_secondDiff_le_of_gauge hN hN0 hNadd hW hM hρ₂ hρ₃ (x + s • u) v w
      (by linarith [hline s hs'])
  have key := norm_sub_zero_le_of_analytic hd hB hρ₁
  simp only [one_smul, zero_smul, add_zero] at key
  have e2 : 2 * (4 * M / (ρ₂ * ρ₃)) / ρ₁ = 8 * M / (ρ₁ * ρ₂ * ρ₃) := by ring
  rw [← e2]
  exact key

/-- **THE MIXED THIRD DIFFERENCE ON A GAUGE BALL.** For `W` differentiable at every point where
    the gauge is at most `r₀` and at most `M` there, `ρ₁, ρ₂ ≥ 2` and
    `N u + (2 ρ₁ + 1) N h + ρ₂ N e ≤ r₀`: the first difference in `e` of the second difference
    in `h` is at most `8 M / (ρ₁ ^ 2 ρ₂)`. -/
theorem norm_mixedThirdDiff_le_of_gauge {W : E → ℂ} {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : E, 0 ≤ N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ M : ℝ}
    (hW : ∀ y : E, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) {ρ₁ ρ₂ : ℝ} (hρ₁ : 2 ≤ ρ₁) (hρ₂ : 2 ≤ ρ₂)
    (u h e : E) (hu : N u + (2 * ρ₁ + 1) * N h + ρ₂ * N e ≤ r₀) :
    ‖(W (u + h + e) + W (u - h + e) - 2 * W (u + e)) -
        (W (u + h) + W (u - h) - 2 * W u)‖ ≤ 8 * M / (ρ₁ ^ 2 * ρ₂) := by
  have hNh : N (u - h) ≤ N u + N h := by
    have h1 := hNadd u ((-1 : ℂ) • h)
    rw [hN, norm_neg, norm_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h1
    exact h1
  have hu' : N u + N h + ρ₁ * N h + ρ₁ * N h + ρ₂ * N e ≤ r₀ := by
    have e0 : N u + (2 * ρ₁ + 1) * N h + ρ₂ * N e =
        N u + N h + ρ₁ * N h + ρ₁ * N h + ρ₂ * N e := by ring
    rw [← e0]
    exact hu
  have key := norm_thirdDiff_le_of_gauge hN hN0 hNadd hW hM hρ₁ hρ₁ hρ₂ (u - h) h h e
    (by linarith)
  rw [sub_add_cancel] at key
  have e1 : (W (u + h + e) - W (u + h) - W (u + e) + W u) -
      (W (u + e) - W u - W (u - h + e) + W (u - h)) =
      (W (u + h + e) + W (u - h + e) - 2 * W (u + e)) -
        (W (u + h) + W (u - h) - 2 * W u) := by ring
  have e2 : 8 * M / (ρ₁ * ρ₁ * ρ₂) = 8 * M / (ρ₁ ^ 2 * ρ₂) := by ring
  rw [e1, e2] at key
  exact key

/-- **THE MIXED THIRD DIFFERENCE WITH BOUNDS OF THE GAUGES.** For `W` differentiable where the
    gauge is at most `r₀ > 0` and at most `M` there: if `N u ≤ r₀ / 3`, `N h ≤ a`, `N e ≤ b`
    and `a, b ≤ r₀ / 24`, the mixed third difference is at most `1728 M a ^ 2 b / r₀ ^ 3`. -/
theorem norm_mixedThirdDiff_le_of_gauge_bounds {W : E → ℂ} {N : E → ℝ}
    (hN : ∀ (z : ℂ) (y : E), N (z • y) = ‖z‖ * N y) (hN0 : ∀ y : E, 0 ≤ N y)
    (hNadd : ∀ y y' : E, N (y + y') ≤ N y + N y') {r₀ M : ℝ} (hr₀ : 0 < r₀)
    (hW : ∀ y : E, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : E, N y ≤ r₀ → ‖W y‖ ≤ M) (u h e : E) {a b : ℝ}
    (hu : N u ≤ r₀ / 3) (ha : N h ≤ a) (ha' : a ≤ r₀ / 24) (hb : N e ≤ b)
    (hb' : b ≤ r₀ / 24) :
    ‖(W (u + h + e) + W (u - h + e) - 2 * W (u + e)) -
        (W (u + h) + W (u - h) - 2 * W u)‖ ≤ 1728 * M * a ^ 2 * b / r₀ ^ 3 := by
  have hNh := hN0 h
  have hNe := hN0 e
  have hstep : ∀ ε : ℝ, 0 < ε → ε ≤ r₀ / 24 →
      ‖(W (u + h + e) + W (u - h + e) - 2 * W (u + e)) -
          (W (u + h) + W (u - h) - 2 * W u)‖ ≤
        1728 * M * (a + ε) ^ 2 * (b + ε) / r₀ ^ 3 := by
    intro ε hε hε'
    have ha0 : 0 < a + ε := by linarith
    have hb0 : 0 < b + ε := by linarith
    have hρ₁ : 2 ≤ r₀ / (6 * (a + ε)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hρ₂ : 2 ≤ r₀ / (6 * (b + ε)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have e1 : r₀ / (6 * (a + ε)) * (a + ε) = r₀ / 6 := by
      field_simp
    have e2 : r₀ / (6 * (b + ε)) * (b + ε) = r₀ / 6 := by
      field_simp
    have h1 : r₀ / (6 * (a + ε)) * N h ≤ r₀ / 6 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : r₀ / (6 * (b + ε)) * N e ≤ r₀ / 6 := by
      rw [← e2]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsum : N u + (2 * (r₀ / (6 * (a + ε))) + 1) * N h + r₀ / (6 * (b + ε)) * N e ≤ r₀ := by
      have e3 : (2 * (r₀ / (6 * (a + ε))) + 1) * N h =
          2 * (r₀ / (6 * (a + ε)) * N h) + N h := by ring
      rw [e3]
      linarith
    have key := norm_mixedThirdDiff_le_of_gauge hN hN0 hNadd hW hM hρ₁ hρ₂ u h e hsum
    have e4 : 8 * M / ((r₀ / (6 * (a + ε))) ^ 2 * (r₀ / (6 * (b + ε)))) =
        1728 * M * (a + ε) ^ 2 * (b + ε) / r₀ ^ 3 := by
      field_simp
      ring
    rw [e4] at key
    exact key
  have hfin := le_of_forall_pos_le_shift (div_pos hr₀ (by norm_num : (0 : ℝ) < 24))
    (f := fun ε : ℝ ↦ 1728 * M * (a + ε) ^ 2 * (b + ε) / r₀ ^ 3) (by fun_prop) hstep
  simp only [add_zero] at hfin
  exact hfin

end GaugeThird

/-! ## Section 2. The mixed third difference of a function of a real chart -/

/-- The mixed third difference of a function of a real chart: the first difference in `e` of
    the second difference in `h`, at the base point `u`. -/
def mixedThird {ι : Type*} (w : (ι → ℝ) → ℝ) (u h e : ι → ℝ) : ℝ :=
  (w (fun i ↦ u i + e i + h i) + w (fun i ↦ u i + e i - h i) - 2 * w (fun i ↦ u i + e i)) -
    (w (fun i ↦ u i + h i) + w (fun i ↦ u i - h i) - 2 * w u)

/-- The mixed third difference of a sum of functions is the sum of the mixed third
    differences. -/
theorem mixedThird_sum {ι α : Type*} (s : Finset α) (w : α → (ι → ℝ) → ℝ) (u h e : ι → ℝ) :
    mixedThird (fun z ↦ ∑ x ∈ s, w x z) u h e = ∑ x ∈ s, mixedThird (w x) u h e := by
  simp only [mixedThird, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- The mixed third difference of a multiple of a function. -/
theorem mixedThird_const_mul {ι : Type*} (c : ℝ) (w : (ι → ℝ) → ℝ) (u h e : ι → ℝ) :
    mixedThird (fun z ↦ c * w z) u h e = c * mixedThird w u h e := by
  simp only [mixedThird]
  ring

/-- **THE MIXED THIRD DIFFERENCE AT REAL POINTS OF A TERM OF THE COMPLEXIFIED CHART.** For a
    term `W` differentiable where the gauge is at most `r₀ > 0` and at most `M` there, whose
    real part at the real points of the gauge ball is `w`: if the gauge is at most `r₀ / 3` at
    `u`, at most `a ≤ r₀ / 24` at `h` and at most `b ≤ r₀ / 24` at `e`, then
    `|mixedThird w u h e| ≤ 1728 M a ^ 2 b / r₀ ^ 3`. -/
theorem abs_mixedThird_le_of_gauge {D : ℕ} {W : (Fin D → ℂ) → ℂ} {w : (Fin D → ℝ) → ℝ}
    {N : (Fin D → ℂ) → ℝ} (hN : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y)
    (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y) (hNadd : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y')
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hW : ∀ y : Fin D → ℂ, N y ≤ r₀ → DifferentiableAt ℂ W y)
    (hM : ∀ y : Fin D → ℂ, N y ≤ r₀ → ‖W y‖ ≤ M)
    (hreal : ∀ x : Fin D → ℝ, N (fun i ↦ (x i : ℂ)) ≤ r₀ →
      (W (fun i ↦ (x i : ℂ))).re = w x)
    (u h e : Fin D → ℝ) {a b : ℝ}
    (hu : N (fun i ↦ (u i : ℂ)) ≤ r₀ / 3) (ha : N (fun i ↦ (h i : ℂ)) ≤ a)
    (ha' : a ≤ r₀ / 24) (hb : N (fun i ↦ (e i : ℂ)) ≤ b) (hb' : b ≤ r₀ / 24) :
    |mixedThird w u h e| ≤ 1728 * M * a ^ 2 * b / r₀ ^ 3 := by
  have hNh := hN0 (fun i ↦ (h i : ℂ))
  have hNe := hN0 (fun i ↦ (e i : ℂ))
  have hneg : N (-fun i ↦ (h i : ℂ)) = N (fun i ↦ (h i : ℂ)) := by
    have h1 := hN (-1) (fun i ↦ (h i : ℂ))
    rwa [norm_neg, norm_one, one_mul, neg_one_smul] at h1
  have p1 : (fun i ↦ ((u i + e i + h i : ℝ) : ℂ)) =
      (fun i ↦ (u i : ℂ)) + (fun i ↦ (h i : ℂ)) + fun i ↦ (e i : ℂ) := by
    funext i
    simp only [Pi.add_apply, Complex.ofReal_add]
    ring
  have p2 : (fun i ↦ ((u i + e i - h i : ℝ) : ℂ)) =
      (fun i ↦ (u i : ℂ)) - (fun i ↦ (h i : ℂ)) + fun i ↦ (e i : ℂ) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  have p3 : (fun i ↦ ((u i + e i : ℝ) : ℂ)) = (fun i ↦ (u i : ℂ)) + fun i ↦ (e i : ℂ) := by
    funext i
    simp only [Pi.add_apply, Complex.ofReal_add]
  have p4 : (fun i ↦ ((u i + h i : ℝ) : ℂ)) = (fun i ↦ (u i : ℂ)) + fun i ↦ (h i : ℂ) := by
    funext i
    simp only [Pi.add_apply, Complex.ofReal_add]
  have p5 : (fun i ↦ ((u i - h i : ℝ) : ℂ)) = (fun i ↦ (u i : ℂ)) - fun i ↦ (h i : ℂ) := by
    funext i
    simp only [Pi.sub_apply, Complex.ofReal_sub]
  have gsub : N ((fun i ↦ (u i : ℂ)) - fun i ↦ (h i : ℂ)) ≤
      N (fun i ↦ (u i : ℂ)) + N (fun i ↦ (h i : ℂ)) := by
    have h1 := hNadd (fun i ↦ (u i : ℂ)) (-fun i ↦ (h i : ℂ))
    rw [hneg, ← sub_eq_add_neg] at h1
    exact h1
  have g0 : N (fun i ↦ (u i : ℂ)) ≤ r₀ := by linarith
  have g4 : N (fun i ↦ ((u i + h i : ℝ) : ℂ)) ≤ r₀ := by
    rw [p4]
    linarith [hNadd (fun i ↦ (u i : ℂ)) (fun i ↦ (h i : ℂ))]
  have g5 : N (fun i ↦ ((u i - h i : ℝ) : ℂ)) ≤ r₀ := by
    rw [p5]
    linarith
  have g3 : N (fun i ↦ ((u i + e i : ℝ) : ℂ)) ≤ r₀ := by
    rw [p3]
    linarith [hNadd (fun i ↦ (u i : ℂ)) (fun i ↦ (e i : ℂ))]
  have g1 : N (fun i ↦ ((u i + e i + h i : ℝ) : ℂ)) ≤ r₀ := by
    rw [p1]
    linarith [hNadd ((fun i ↦ (u i : ℂ)) + fun i ↦ (h i : ℂ)) (fun i ↦ (e i : ℂ)),
      hNadd (fun i ↦ (u i : ℂ)) (fun i ↦ (h i : ℂ))]
  have g2 : N (fun i ↦ ((u i + e i - h i : ℝ) : ℂ)) ≤ r₀ := by
    rw [p2]
    linarith [hNadd ((fun i ↦ (u i : ℂ)) - fun i ↦ (h i : ℂ)) (fun i ↦ (e i : ℂ))]
  have q1 : (W ((fun i ↦ (u i : ℂ)) + (fun i ↦ (h i : ℂ)) + fun i ↦ (e i : ℂ))).re =
      w (fun i ↦ u i + e i + h i) := by
    rw [← p1]
    exact hreal (fun i ↦ u i + e i + h i) g1
  have q2 : (W ((fun i ↦ (u i : ℂ)) - (fun i ↦ (h i : ℂ)) + fun i ↦ (e i : ℂ))).re =
      w (fun i ↦ u i + e i - h i) := by
    rw [← p2]
    exact hreal (fun i ↦ u i + e i - h i) g2
  have q3 : (W ((fun i ↦ (u i : ℂ)) + fun i ↦ (e i : ℂ))).re = w (fun i ↦ u i + e i) := by
    rw [← p3]
    exact hreal (fun i ↦ u i + e i) g3
  have q4 : (W ((fun i ↦ (u i : ℂ)) + fun i ↦ (h i : ℂ))).re = w (fun i ↦ u i + h i) := by
    rw [← p4]
    exact hreal (fun i ↦ u i + h i) g4
  have q5 : (W ((fun i ↦ (u i : ℂ)) - fun i ↦ (h i : ℂ))).re = w (fun i ↦ u i - h i) := by
    rw [← p5]
    exact hreal (fun i ↦ u i - h i) g5
  have q6 : (W (fun i ↦ (u i : ℂ))).re = w u := hreal u g0
  have two_re : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z ↦ by simp
  have key := norm_mixedThirdDiff_le_of_gauge_bounds hN hN0 hNadd hr₀ hW hM
    (fun i ↦ (u i : ℂ)) (fun i ↦ (h i : ℂ)) (fun i ↦ (e i : ℂ)) hu ha ha' hb hb'
  have hre : ((W ((fun i ↦ (u i : ℂ)) + (fun i ↦ (h i : ℂ)) + fun i ↦ (e i : ℂ)) +
        W ((fun i ↦ (u i : ℂ)) - (fun i ↦ (h i : ℂ)) + fun i ↦ (e i : ℂ)) -
        2 * W ((fun i ↦ (u i : ℂ)) + fun i ↦ (e i : ℂ))) -
      (W ((fun i ↦ (u i : ℂ)) + fun i ↦ (h i : ℂ)) +
        W ((fun i ↦ (u i : ℂ)) - fun i ↦ (h i : ℂ)) - 2 * W (fun i ↦ (u i : ℂ)))).re =
      mixedThird w u h e := by
    simp only [mixedThird, Complex.sub_re, Complex.add_re, two_re, q1, q2, q3, q4, q5, q6]
  rw [← hre]
  exact (Complex.abs_re_le_norm _).trans key

/-- The arithmetic of a bound of the third order: `K a ^ 2 b ≤ K A ^ 2 B S T` for
    `a ≤ A sqrt S` and `b ≤ B T`. -/
theorem third_bound_arith {K a b A B S T : ℝ} (hK : 0 ≤ K) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hS : 0 ≤ S) (ha : a ≤ A * Real.sqrt S) (hb : b ≤ B * T) :
    K * a ^ 2 * b ≤ K * A ^ 2 * B * S * T := by
  have h1 : a ^ 2 ≤ A ^ 2 * S := by
    have h := pow_le_pow_left₀ ha0 ha 2
    rwa [mul_pow, Real.sq_sqrt hS] at h
  have h2 : a ^ 2 * b ≤ A ^ 2 * S * (B * T) :=
    mul_le_mul h1 hb hb0 (mul_nonneg (sq_nonneg A) hS)
  calc K * a ^ 2 * b = K * (a ^ 2 * b) := by ring
    _ ≤ K * (A ^ 2 * S * (B * T)) := mul_le_mul_of_nonneg_left h2 hK
    _ = K * A ^ 2 * B * S * T := by ring

/-- The mixed third difference of a function of the chart of the whole lattice that takes at
    the mask by a set of links the value it takes at the vector is the mixed third difference
    at the masks. -/
theorem mixedThird_maskChart (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (P : NonTreeLink4D Nc Nf → Prop)
    (w : (Fin (blockFibreDim L Nc Nf) → ℝ) → ℝ)
    (hw : ∀ y, w (maskChart L Nc Nf P y) = w y)
    (u h e : Fin (blockFibreDim L Nc Nf) → ℝ) :
    mixedThird w u h e =
      mixedThird w (maskChart L Nc Nf P u) (maskChart L Nc Nf P h) (maskChart L Nc Nf P e) := by
  have m1 : maskChart L Nc Nf P (fun i ↦ u i + e i + h i) =
      fun i ↦ maskChart L Nc Nf P u i + maskChart L Nc Nf P e i + maskChart L Nc Nf P h i :=
    maskChart_comb L Nc Nf P (fun a b c ↦ a + b + c) (by norm_num) u e h
  have m2 : maskChart L Nc Nf P (fun i ↦ u i + e i - h i) =
      fun i ↦ maskChart L Nc Nf P u i + maskChart L Nc Nf P e i - maskChart L Nc Nf P h i :=
    maskChart_comb L Nc Nf P (fun a b c ↦ a + b - c) (by norm_num) u e h
  have m3 : maskChart L Nc Nf P (fun i ↦ u i + e i) =
      fun i ↦ maskChart L Nc Nf P u i + maskChart L Nc Nf P e i :=
    maskChart_comb L Nc Nf P (fun a b _ ↦ a + b) (by norm_num) u e h
  have m4 : maskChart L Nc Nf P (fun i ↦ u i + h i) =
      fun i ↦ maskChart L Nc Nf P u i + maskChart L Nc Nf P h i :=
    maskChart_comb L Nc Nf P (fun a _ c ↦ a + c) (by norm_num) u e h
  have m5 : maskChart L Nc Nf P (fun i ↦ u i - h i) =
      fun i ↦ maskChart L Nc Nf P u i - maskChart L Nc Nf P h i :=
    maskChart_comb L Nc Nf P (fun a _ c ↦ a - c) (by norm_num) u e h
  simp only [mixedThird]
  rw [← m1, ← m2, ← m3, ← m4, ← m5]
  simp only [hw]

/-! ## Section 3. The real part of the trace of a word of unitary letters -/

section UnitaryWord

variable {d D : ℕ}

/-- The bound of the trace of a word of `len` unitary letters on the gauge ball of the radius
    `1 / 2`: `traceNorm d * (2 ^ len * ‖1‖)`. -/
def unitaryWordConst (d len : ℕ) : ℝ :=
  traceNorm d * (2 ^ len * ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖)

theorem unitaryWordConst_nonneg (d len : ℕ) : 0 ≤ unitaryWordConst d len :=
  mul_nonneg (traceNorm_nonneg d) (mul_nonneg (by positivity) (norm_nonneg _))

/-- **THE MIXED THIRD DIFFERENCE OF THE REAL PART OF THE TRACE OF A WORD OF UNITARY LETTERS.**
    If the gauge of the word is at most `1 / 6` at `u`, at most `a ≤ 1 / 48` at `h` and at most
    `b ≤ 1 / 48` at `e`, the mixed third difference at the real points is at most
    `13824 * unitaryWordConst d (length) * a ^ 2 * b`: the bound holds no constant matrix of
    the word. -/
theorem abs_mixedThird_unitaryWord_le (w : List (ChartLetter d (Fin D → ℂ)))
    (hw : ∀ l ∈ w, UnitaryLetter l) (u h e : Fin D → ℝ) {a b : ℝ}
    (hu : chartWordGauge w (fun i ↦ (u i : ℂ)) ≤ 1 / 6)
    (ha : chartWordGauge w (fun i ↦ (h i : ℂ)) ≤ a) (ha' : a ≤ 1 / 48)
    (hb : chartWordGauge w (fun i ↦ (e i : ℂ)) ≤ b) (hb' : b ≤ 1 / 48) :
    |mixedThird (fun x : Fin D → ℝ ↦ (chartWordTrace w (fun i ↦ (x i : ℂ))).re) u h e| ≤
      13824 * unitaryWordConst d w.length * a ^ 2 * b := by
  have hM : ∀ y : Fin D → ℂ, chartWordGauge w y ≤ 1 / 2 →
      ‖chartWordTrace w y‖ ≤ unitaryWordConst d w.length := by
    intro y hy
    have h1 := norm_chartWordTrace_le_of_unitary w hw y (n := 1 / 2) (by norm_num) le_rfl
      (norm_le_of_chartWordGauge_le w y hy)
    have e2 : (1 + 2 * (1 / 2 : ℝ)) = 2 := by norm_num
    rw [e2] at h1
    exact h1
  have key := abs_mixedThird_le_of_gauge (W := chartWordTrace w)
    (w := fun x : Fin D → ℝ ↦ (chartWordTrace w (fun i ↦ (x i : ℂ))).re)
    (chartWordGauge_smul w) (chartWordGauge_nonneg w) (chartWordGauge_add_le w)
    (by norm_num : (0 : ℝ) < 1 / 2) (fun y _ ↦ differentiable_chartWordTrace w y) hM
    (fun _ _ ↦ rfl) u h e (a := a) (b := b) (by linarith) ha (by linarith) hb (by linarith)
  have e3 : 1728 * unitaryWordConst d w.length * a ^ 2 * b / (1 / 2 : ℝ) ^ 3 =
      13824 * unitaryWordConst d w.length * a ^ 2 * b := by ring
  rw [e3] at key
  exact key

end UnitaryWord

/-! ## Section 4. The plaquette terms, the link actions and the radii of the paths -/

/-- The four letters of a plaquette are unitary. -/
theorem plaqLetters_unitary (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (p : Plaquette4D Nf) : ∀ l ∈ plaqLetters L Nc Nf V_bg p, UnitaryLetter l := by
  unfold plaqLetters
  exact List.forall_mem_cons.mpr ⟨(linkLetter_fwdLetter L Nc Nf V_bg 0 (p.1, p.2.1.1)).1,
    List.forall_mem_cons.mpr
      ⟨(linkLetter_fwdLetter L Nc Nf V_bg 0 (shiftSite4D p.1 p.2.1.1, p.2.1.2)).1,
        List.forall_mem_cons.mpr
          ⟨(linkLetter_adjLetter L Nc Nf V_bg 0 (shiftSite4D p.1 p.2.1.2, p.2.1.1)).1,
            List.forall_mem_cons.mpr ⟨(linkLetter_adjLetter L Nc Nf V_bg 0 (p.1, p.2.1.2)).1,
              fun _ h ↦ by simp at h⟩⟩⟩⟩

/-- The sum of four numbers is at most twice the root of the sum of their squares. -/
theorem add_four_le_two_sqrt (a b c d : ℝ) :
    a + (b + (c + d)) ≤ 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have h : ((a + (b + (c + d))) / 2) ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
      sq_nonneg (b - d), sq_nonneg (c - d)]
  have h2 := Real.abs_le_sqrt h
  linarith [le_abs_self ((a + (b + (c + d))) / 2)]

theorem plaqLinkSq_nonneg (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (v : Fin (blockFibreDim L Nc Nf) → ℝ)
    (p : Plaquette4D Nf) : 0 ≤ plaqLinkSq L Nc Nf v p := by
  unfold plaqLinkSq
  positivity

/-- The gauge of the word of a plaquette at a real chart vector is at most twice the root of
    the sum of the squares of the chart elements of its four links. -/
theorem chartWordGauge_plaqLetters_le_sqrt (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg : Link4D Nf → carrierRange L) (p : Plaquette4D Nf)
    (x : Fin (blockFibreDim L Nc Nf) → ℝ) :
    chartWordGauge (plaqLetters L Nc Nf V_bg p) (fun i ↦ (x i : ℂ)) ≤
      2 * Real.sqrt (plaqLinkSq L Nc Nf x p) := by
  have h := add_four_le_two_sqrt ‖blockFibreEuclField L Nc Nf x (p.1, p.2.1.1)‖
    ‖blockFibreEuclField L Nc Nf x (shiftSite4D p.1 p.2.1.1, p.2.1.2)‖
    ‖blockFibreEuclField L Nc Nf x (shiftSite4D p.1 p.2.1.2, p.2.1.1)‖
    ‖blockFibreEuclField L Nc Nf x (p.1, p.2.1.2)‖
  unfold plaqLinkSq
  simp only [plaqLetters, chartWordGauge, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, _root_.neg_apply, norm_neg, cplxExt_ofReal, norm_chartVecLin, add_zero]
  linarith [h]

/-- **The sum over the links of the squares of the chart elements of a chart vector is the sum
    of the squares of its coordinates.** -/
theorem sum_norm_sq_blockFibreEuclField (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (v : Fin (blockFibreDim L Nc Nf) → ℝ) :
    ∑ e : Link4D Nf, ‖blockFibreEuclField L Nc Nf v e‖ ^ 2 = ∑ j, v j ^ 2 := by
  unfold blockFibreEuclField
  rw [sum_norm_sq_extendTreeZero]
  have hpt : ∀ w : NonTreeLink4D Nc Nf, ‖nonTreeVecToEucl L Nc Nf v w‖ ^ 2 =
      ∑ j : Fin (blockFibreLieDim L), coordBlockSlice v (nonTreeIndexEquiv Nc Nf w) j ^ 2 :=
    fun w ↦ EuclideanSpace.real_norm_sq_eq _
  simp_rw [hpt]
  rw [Equiv.sum_comp (nonTreeIndexEquiv Nc Nf)
      (fun k ↦ ∑ j : Fin (blockFibreLieDim L), coordBlockSlice v k j ^ 2),
    ← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv (fun j ↦ v j ^ 2)]
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  refine congrArg (fun t : ℝ ↦ t ^ 2) (congrArg v (Fin.ext ?_))
  change x.1.1 * blockFibreLieDim L + x.2.1 = x.2.1 + blockFibreLieDim L * x.1.1
  ring

/-- **THE MIXED THIRD DIFFERENCE OF A PLAQUETTE TERM.** On the box of the radius `r`,
    `sqrt m r ≤ 1 / 192`: at most `110592 * unitaryWordConst d 4` times the sum of the squares
    of `h` on the four links of the plaquette times the root of that sum for `e`. -/
theorem abs_mixedThird_plaq_le (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (p : Plaquette4D Nf) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 192)
    (u h e : Fin (blockFibreDim L Nc Nf) → ℝ) (hu : ∀ j, |u j| ≤ r) (hh : ∀ j, |h j| ≤ r)
    (he : ∀ j, |e j| ≤ r) :
    |mixedThird (fun x : Fin (blockFibreDim L Nc Nf) → ℝ ↦
        matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p)) u h e| ≤
      110592 * unitaryWordConst L.repDim 4 * plaqLinkSq L Nc Nf h p *
        Real.sqrt (plaqLinkSq L Nc Nf e p) := by
  have hfun : (fun x : Fin (blockFibreDim L Nc Nf) → ℝ ↦
        matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p)) =
      fun x ↦ (chartWordTrace (plaqLetters L Nc Nf V_bg p) (fun i ↦ (x i : ℂ))).re :=
    funext fun x ↦ matrixPlaq_chartField_eq_re_chartWordTrace L Nc Nf V_bg x p
  rw [hfun]
  have gu := chartWordGauge_plaqLetters_ofReal_le L Nc Nf V_bg p hr0 u hu
  have gh := chartWordGauge_plaqLetters_ofReal_le L Nc Nf V_bg p hr0 h hh
  have ge := chartWordGauge_plaqLetters_ofReal_le L Nc Nf V_bg p hr0 e he
  have key := abs_mixedThird_unitaryWord_le (plaqLetters L Nc Nf V_bg p)
    (plaqLetters_unitary L Nc Nf V_bg p) u h e
    (a := chartWordGauge (plaqLetters L Nc Nf V_bg p) (fun i ↦ (h i : ℂ)))
    (b := chartWordGauge (plaqLetters L Nc Nf V_bg p) (fun i ↦ (e i : ℂ)))
    (by linarith) le_rfl (by linarith) le_rfl (by linarith)
  have hlen : (plaqLetters L Nc Nf V_bg p).length = 4 := rfl
  rw [hlen] at key
  refine key.trans ?_
  have hb := third_bound_arith (K := 13824 * unitaryWordConst L.repDim 4) (A := 2) (B := 2)
    (S := plaqLinkSq L Nc Nf h p) (T := Real.sqrt (plaqLinkSq L Nc Nf e p))
    (mul_nonneg (by norm_num) (unitaryWordConst_nonneg _ _))
    (chartWordGauge_nonneg _ _) (chartWordGauge_nonneg _ _) (plaqLinkSq_nonneg L Nc Nf h p)
    (chartWordGauge_plaqLetters_le_sqrt L Nc Nf V_bg p h)
    (chartWordGauge_plaqLetters_le_sqrt L Nc Nf V_bg p e)
  have e1 : 13824 * unitaryWordConst L.repDim 4 * 2 ^ 2 * 2 * plaqLinkSq L Nc Nf h p *
      Real.sqrt (plaqLinkSq L Nc Nf e p) =
      110592 * unitaryWordConst L.repDim 4 * plaqLinkSq L Nc Nf h p *
        Real.sqrt (plaqLinkSq L Nc Nf e p) := by ring
  rw [e1] at hb
  exact hb

/-- The word of a path of a coarse link has eleven letters. -/
theorem length_pathLetters (L : IsCompactConnectedSimpleLieGroup G) (Nc Nf : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (V_bg : Link4D Nf → carrierRange L)
    (ℓ : Link4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (v : carrierRange L) :
    (pathLetters L Nc Nf V_bg ℓ η σ v).length = 11 := by
  unfold pathLetters fwdTransLetters adjTransLetters
  rfl

/-- The constant of the mixed third difference of the link action of a coarse link at the
    kernel constant one. -/
def linkActThirdConst (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  13824000 * Real.sqrt (blockFibreLieDim L : ℝ) ^ 3 * unitaryWordConst L.repDim 11

theorem linkActThirdConst_nonneg (L : IsCompactConnectedSimpleLieGroup G) :
    0 ≤ linkActThirdConst L :=
  mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Real.sqrt_nonneg _) 3))
    (unitaryWordConst_nonneg _ _)

/-- The constant of the mixed third difference of the radius of the paths of a coarse link. -/
def pathRadiusThirdConst (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  1728 * Real.sqrt (3 * (L.repDim : ℝ)) / radBall L.repDim ^ 3 *
    Real.sqrt (blockFibreLieDim L : ℝ) ^ 3

theorem pathRadiusThirdConst_nonneg (L : IsCompactConnectedSimpleLieGroup G) :
    0 ≤ pathRadiusThirdConst L :=
  mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (pow_nonneg (radBall_pos L.hrepDim).le 3)) (pow_nonneg (Real.sqrt_nonneg _) 3)

/-- **THE MIXED THIRD DIFFERENCE OF THE LINK ACTION OF A COARSE LINK.** On the box of the
    radius `r`, `sqrt m r ≤ 1 / 480`: at most `|a_ker| linkActThirdConst` times the sum of the
    squares of the mask of `h` by the two blocks of the link times the root of that sum for
    `e`. -/
theorem abs_mixedThird_linkAct_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L) (a_ker : ℝ)
    (ℓ : Link4D Nc) (v : carrierRange L) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 480)
    (u h e : Fin (blockFibreDim L Nc Nf) → ℝ) (hu : ∀ j, |u j| ≤ r) (hh : ∀ j, |h j| ≤ r)
    (he : ∀ j, |e j| ≤ r) :
    |mixedThird (fun x : Fin (blockFibreDim L Nc Nf) → ℝ ↦
        stapledLinkAct (matrixPlaq L) a_ker (blockFibreGroupField L Nc Nf V_bg x) ℓ v) u h e| ≤
      |a_ker| * linkActThirdConst L *
        (∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) h j ^ 2) *
        Real.sqrt (∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) e j ^ 2) := by
  rw [mixedThird_maskChart L Nc Nf (TwoBlock hNf ℓ)
    (fun x ↦ stapledLinkAct (matrixPlaq L) a_ker (blockFibreGroupField L Nc Nf V_bg x) ℓ v)
    (fun y ↦ stapledLinkAct_maskChart L hNf V_bg (matrixPlaq L) a_ker ℓ v y) u h e]
  have bu : ∀ j, |maskChart L Nc Nf (TwoBlock hNf ℓ) u j| ≤ r := fun j ↦
    (abs_maskChart_le L Nc Nf _ u j).trans (hu j)
  have bh : ∀ j, |maskChart L Nc Nf (TwoBlock hNf ℓ) h j| ≤ r := fun j ↦
    (abs_maskChart_le L Nc Nf _ h j).trans (hh j)
  have be : ∀ j, |maskChart L Nc Nf (TwoBlock hNf ℓ) e j| ≤ r := fun j ↦
    (abs_maskChart_le L Nc Nf _ e j).trans (he j)
  have hSh : 0 ≤ ∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) h j ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hfun : (fun x : Fin (blockFibreDim L Nc Nf) → ℝ ↦
        stapledLinkAct (matrixPlaq L) a_ker (blockFibreGroupField L Nc Nf V_bg x) ℓ v) =
      fun x ↦ a_ker / 192 * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        (chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v) (fun i ↦ (x i : ℂ))).re :=
    funext fun x ↦ stapledLinkAct_chartField_eq L Nc Nf V_bg a_ker ℓ v x
  rw [hfun, mixedThird_const_mul, mixedThird_sum]
  simp only [mixedThird_sum]
  -- the bound of one path
  have hterm : ∀ (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)),
      |mixedThird (fun x : Fin (blockFibreDim L Nc Nf) → ℝ ↦
          (chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v) (fun i ↦ (x i : ℂ))).re)
          (maskChart L Nc Nf (TwoBlock hNf ℓ) u) (maskChart L Nc Nf (TwoBlock hNf ℓ) h)
          (maskChart L Nc Nf (TwoBlock hNf ℓ) e)| ≤
        linkActThirdConst L * (∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) h j ^ 2) *
          Real.sqrt (∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) e j ^ 2) := by
    intro η σ
    have gu := chartWordGauge_pathLetters_le L Nc Nf V_bg ℓ η σ v hr0 _ bu
    have gh := chartWordGauge_pathLetters_le L Nc Nf V_bg ℓ η σ v hr0 _ bh
    have ge := chartWordGauge_pathLetters_le L Nc Nf V_bg ℓ η σ v hr0 _ be
    have key := abs_mixedThird_unitaryWord_le (pathLetters L Nc Nf V_bg ℓ η σ v)
      (fun l hl ↦ (linkLetter_pathLetters L Nc Nf V_bg 0 ℓ η σ v l hl).1)
      (maskChart L Nc Nf (TwoBlock hNf ℓ) u) (maskChart L Nc Nf (TwoBlock hNf ℓ) h)
      (maskChart L Nc Nf (TwoBlock hNf ℓ) e)
      (a := chartWordGauge (pathLetters L Nc Nf V_bg ℓ η σ v)
        (fun i ↦ (maskChart L Nc Nf (TwoBlock hNf ℓ) h i : ℂ)))
      (b := chartWordGauge (pathLetters L Nc Nf V_bg ℓ η σ v)
        (fun i ↦ (maskChart L Nc Nf (TwoBlock hNf ℓ) e i : ℂ)))
      (by linarith) le_rfl (by linarith) le_rfl (by linarith)
    rw [length_pathLetters] at key
    refine key.trans ?_
    have sh := chartWordGauge_pathLetters_le L Nc Nf V_bg ℓ η σ v (Real.sqrt_nonneg _) _
      (abs_maskChart_le_sqrt_sum L Nc Nf (TwoBlock hNf ℓ) h)
    have se := chartWordGauge_pathLetters_le L Nc Nf V_bg ℓ η σ v (Real.sqrt_nonneg _) _
      (abs_maskChart_le_sqrt_sum L Nc Nf (TwoBlock hNf ℓ) e)
    have sh' : chartWordGauge (pathLetters L Nc Nf V_bg ℓ η σ v)
          (fun i ↦ (maskChart L Nc Nf (TwoBlock hNf ℓ) h i : ℂ)) ≤
        10 * Real.sqrt (blockFibreLieDim L : ℝ) *
          Real.sqrt (∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) h j ^ 2) := by
      linarith
    have se' : chartWordGauge (pathLetters L Nc Nf V_bg ℓ η σ v)
          (fun i ↦ (maskChart L Nc Nf (TwoBlock hNf ℓ) e i : ℂ)) ≤
        10 * Real.sqrt (blockFibreLieDim L : ℝ) *
          Real.sqrt (∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) e j ^ 2) := by
      linarith
    have hb := third_bound_arith (K := 13824 * unitaryWordConst L.repDim 11)
      (A := 10 * Real.sqrt (blockFibreLieDim L : ℝ))
      (B := 10 * Real.sqrt (blockFibreLieDim L : ℝ))
      (mul_nonneg (by norm_num) (unitaryWordConst_nonneg _ _))
      (chartWordGauge_nonneg _ _) (chartWordGauge_nonneg _ _) hSh sh' se'
    refine hb.trans (le_of_eq ?_)
    unfold linkActThirdConst
    ring
  have h24 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by decide
  have hX : |∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        mixedThird (fun x : Fin (blockFibreDim L Nc Nf) → ℝ ↦
          (chartWordTrace (pathLetters L Nc Nf V_bg ℓ η σ v) (fun i ↦ (x i : ℂ))).re)
          (maskChart L Nc Nf (TwoBlock hNf ℓ) u) (maskChart L Nc Nf (TwoBlock hNf ℓ) h)
          (maskChart L Nc Nf (TwoBlock hNf ℓ) e)| ≤
      192 * (linkActThirdConst L * (∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) h j ^ 2) *
        Real.sqrt (∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) e j ^ 2)) := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun σ _ ↦ hterm η σ))).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.sum_const, card_faceOffsets4D, Finset.card_univ, h24,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 192)]
  calc |a_ker| / 192 * _ ≤ |a_ker| / 192 *
        (192 * (linkActThirdConst L * (∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) h j ^ 2) *
          Real.sqrt (∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) e j ^ 2))) :=
        mul_le_mul_of_nonneg_left hX (div_nonneg (abs_nonneg _) (by norm_num))
    _ = _ := by ring

/-- **THE MIXED THIRD DIFFERENCE OF THE RADIUS OF THE PATHS OF A COARSE LINK.** For a
    background whose pair mean at the link is at least one, on the box of the radius `r`,
    `sqrt m r ≤ radBall d / 24`: at most `pathRadiusThirdConst` times the sum of the squares of
    the mask of `h` by the two blocks of the link times the root of that sum for `e`. -/
theorem abs_mixedThird_pathRadius_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (hbg : 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ radBall L.repDim / 24)
    (u h e : Fin (blockFibreDim L Nc Nf) → ℝ) (hu : ∀ j, |u j| ≤ r) (hh : ∀ j, |h j| ≤ r)
    (he : ∀ j, |e j| ≤ r) :
    |mixedThird (chartPathRadius L Nc Nf V_bg ℓ) u h e| ≤
      pathRadiusThirdConst L * (∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) h j ^ 2) *
        Real.sqrt (∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) e j ^ 2) := by
  have hrb : 0 < radBall L.repDim := radBall_pos L.hrepDim
  rw [mixedThird_maskChart L Nc Nf (TwoBlock hNf ℓ) (chartPathRadius L Nc Nf V_bg ℓ)
    (fun y ↦ chartPathRadius_maskChart L hNf V_bg ℓ y) u h e]
  have bu : ∀ j, |maskChart L Nc Nf (TwoBlock hNf ℓ) u j| ≤ r := fun j ↦
    (abs_maskChart_le L Nc Nf _ u j).trans (hu j)
  have bh : ∀ j, |maskChart L Nc Nf (TwoBlock hNf ℓ) h j| ≤ r := fun j ↦
    (abs_maskChart_le L Nc Nf _ h j).trans (hh j)
  have be : ∀ j, |maskChart L Nc Nf (TwoBlock hNf ℓ) e j| ≤ r := fun j ↦
    (abs_maskChart_le L Nc Nf _ e j).trans (he j)
  have hSh : 0 ≤ ∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) h j ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have gu := linkGauge_ofReal_le L Nc Nf hr0 _ bu
  have gh := linkGauge_ofReal_le L Nc Nf hr0 _ bh
  have ge := linkGauge_ofReal_le L Nc Nf hr0 _ be
  have key := abs_mixedThird_le_of_gauge (W := radHol L Nc Nf V_bg ℓ)
    (w := chartPathRadius L Nc Nf V_bg ℓ)
    (linkGauge_smul L Nc Nf) (linkGauge_nonneg L Nc Nf) (linkGauge_add_le L Nc Nf) hrb
    (differentiableAt_radHol L Nc Nf V_bg ℓ hbg) (norm_radHol_le L Nc Nf V_bg ℓ hbg)
    (fun x hx ↦ by rw [radHol_real L Nc Nf V_bg ℓ hbg x hx, Complex.ofReal_re])
    (maskChart L Nc Nf (TwoBlock hNf ℓ) u) (maskChart L Nc Nf (TwoBlock hNf ℓ) h)
    (maskChart L Nc Nf (TwoBlock hNf ℓ) e)
    (a := linkGauge L Nc Nf (fun i ↦ (maskChart L Nc Nf (TwoBlock hNf ℓ) h i : ℂ)))
    (b := linkGauge L Nc Nf (fun i ↦ (maskChart L Nc Nf (TwoBlock hNf ℓ) e i : ℂ)))
    (by linarith) le_rfl (by linarith) le_rfl (by linarith)
  refine key.trans ?_
  have hb := third_bound_arith
    (K := 1728 * Real.sqrt (3 * (L.repDim : ℝ)) / radBall L.repDim ^ 3)
    (A := Real.sqrt (blockFibreLieDim L : ℝ)) (B := Real.sqrt (blockFibreLieDim L : ℝ))
    (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (pow_nonneg hrb.le 3))
    (linkGauge_nonneg L Nc Nf _) (linkGauge_nonneg L Nc Nf _) hSh
    (linkGauge_maskChart_le L Nc Nf (TwoBlock hNf ℓ) h)
    (linkGauge_maskChart_le L Nc Nf (TwoBlock hNf ℓ) e)
  have e1 : 1728 * Real.sqrt (3 * (L.repDim : ℝ)) *
        linkGauge L Nc Nf (fun i ↦ (maskChart L Nc Nf (TwoBlock hNf ℓ) h i : ℂ)) ^ 2 *
        linkGauge L Nc Nf (fun i ↦ (maskChart L Nc Nf (TwoBlock hNf ℓ) e i : ℂ)) /
        radBall L.repDim ^ 3 =
      1728 * Real.sqrt (3 * (L.repDim : ℝ)) / radBall L.repDim ^ 3 *
        linkGauge L Nc Nf (fun i ↦ (maskChart L Nc Nf (TwoBlock hNf ℓ) h i : ℂ)) ^ 2 *
        linkGauge L Nc Nf (fun i ↦ (maskChart L Nc Nf (TwoBlock hNf ℓ) e i : ℂ)) := by ring
  rw [e1]
  refine hb.trans (le_of_eq ?_)
  unfold pathRadiusThirdConst
  ring

/-! ## Section 5. The classical part of the chart of the whole lattice -/

/-- **THE CONSTANT OF THE MIXED THIRD DIFFERENCE OF THE CLASSICAL PART.** It holds the
    dimension of the representation, the dimension of the Lie algebra and `|a_ker|`, and no
    size of the lattice, no number of plaquettes and no number of coarse links. -/
def classicalThirdConst (L : IsCompactConnectedSimpleLieGroup G) (a_ker : ℝ) : ℝ :=
  1990656 * unitaryWordConst L.repDim 4 +
    |a_ker| * (8 * linkActThirdConst L + 16 * pathRadiusThirdConst L)

theorem classicalThirdConst_nonneg (L : IsCompactConnectedSimpleLieGroup G) (a_ker : ℝ) :
    0 ≤ classicalThirdConst L a_ker :=
  add_nonneg (mul_nonneg (by norm_num) (unitaryWordConst_nonneg _ _))
    (mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (by norm_num) (linkActThirdConst_nonneg L))
      (mul_nonneg (by norm_num) (pathRadiusThirdConst_nonneg L))))

/-- **THE MIXED THIRD DIFFERENCE OF THE CLASSICAL PART OF THE CHART OF THE WHOLE LATTICE.** For
    a background whose pair means at the coarse links of the set are at least one, on the box
    of the radius `r` with `sqrt m r ≤ radBall d / 24`:
    `|mixedThird fullClassical u h e| ≤ classicalThirdConst (∑ h j ^ 2) sqrt (∑ e j ^ 2)`. -/
theorem abs_mixedThird_fullClassical_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V_bg : Link4D Nf → carrierRange L)
    (S : Finset (Link4D Nc)) (VH : Link4D Nc → carrierRange L) (a_ker : ℝ)
    (hbg : ∀ ℓ ∈ S, 1 ≤ pathPairMean (matrixPlaq L) (blockFibreGroupField L Nc Nf V_bg 0) ℓ)
    {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ radBall L.repDim / 24)
    (u h e : Fin (blockFibreDim L Nc Nf) → ℝ) (hu : ∀ j, |u j| ≤ r) (hh : ∀ j, |h j| ≤ r)
    (he : ∀ j, |e j| ≤ r) :
    |mixedThird (fullClassical L Nc Nf V_bg S VH a_ker) u h e| ≤
      classicalThirdConst L a_ker * (∑ j, h j ^ 2) * Real.sqrt (∑ j, e j ^ 2) := by
  have hrb : 0 < radBall L.repDim := radBall_pos L.hrepDim
  have hrb42 : radBall L.repDim ≤ 1 / 42 := radBall_le L.hrepDim
  have hr192 : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 192 := by linarith
  have hr480 : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ 1 / 480 := by linarith
  have hSh : 0 ≤ ∑ j, h j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hSe : 0 ≤ ∑ j, e j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hC4 := unitaryWordConst_nonneg L.repDim 4
  have hLA := linkActThirdConst_nonneg L
  have hPR := pathRadiusThirdConst_nonneg L
  -- the classical part is a sum over the plaquettes and over the coarse links
  have hfull : fullClassical L Nc Nf V_bg S VH a_ker = fun z ↦
      -(∑ p : Plaquette4D Nf,
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg z) p)) -
        (∑ ℓ ∈ S, stapledLinkAct (matrixPlaq L) a_ker (blockFibreGroupField L Nc Nf V_bg z) ℓ
          (VH ℓ)) +
        2 * a_ker * ∑ ℓ ∈ S, chartPathRadius L Nc Nf V_bg ℓ z := by
    funext z
    unfold fullClassical fullWords wilsonAction4D
    rw [one_mul]
  have hdec : mixedThird (fullClassical L Nc Nf V_bg S VH a_ker) u h e =
      -(∑ p : Plaquette4D Nf, mixedThird (fun x : Fin (blockFibreDim L Nc Nf) → ℝ ↦
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p)) u h e) -
        (∑ ℓ ∈ S, mixedThird (fun x : Fin (blockFibreDim L Nc Nf) → ℝ ↦
          stapledLinkAct (matrixPlaq L) a_ker (blockFibreGroupField L Nc Nf V_bg x) ℓ (VH ℓ))
          u h e) +
        2 * a_ker * ∑ ℓ ∈ S, mixedThird (chartPathRadius L Nc Nf V_bg ℓ) u h e := by
    rw [hfull, ← mixedThird_sum, ← mixedThird_sum, ← mixedThird_sum]
    simp only [mixedThird]
    ring
  -- the plaquettes
  have hsumh : ∑ p : Plaquette4D Nf, plaqLinkSq L Nc Nf h p = 6 * ∑ j, h j ^ 2 := by
    rw [sum_plaqLinkSq, sum_norm_sq_blockFibreEuclField]
  have hsume : ∑ p : Plaquette4D Nf, plaqLinkSq L Nc Nf e p = 6 * ∑ j, e j ^ 2 := by
    rw [sum_plaqLinkSq, sum_norm_sq_blockFibreEuclField]
  have hTe : ∀ p : Plaquette4D Nf,
      Real.sqrt (plaqLinkSq L Nc Nf e p) ≤ 3 * Real.sqrt (∑ j, e j ^ 2) := by
    intro p
    have h1 : plaqLinkSq L Nc Nf e p ≤ 6 * ∑ j, e j ^ 2 := by
      rw [← hsume]
      exact Finset.single_le_sum (f := fun p ↦ plaqLinkSq L Nc Nf e p)
        (fun p _ ↦ plaqLinkSq_nonneg L Nc Nf e p) (Finset.mem_univ p)
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt hSe]
    linarith
  have hP : |∑ p : Plaquette4D Nf, mixedThird (fun x : Fin (blockFibreDim L Nc Nf) → ℝ ↦
        matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p)) u h e| ≤
      1990656 * unitaryWordConst L.repDim 4 * (∑ j, h j ^ 2) *
        Real.sqrt (∑ j, e j ^ 2) := by
    calc _ ≤ ∑ p : Plaquette4D Nf, |mixedThird (fun x : Fin (blockFibreDim L Nc Nf) → ℝ ↦
          matrixPlaq L (plaquetteHolonomy4D (blockFibreGroupField L Nc Nf V_bg x) p)) u h e| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : Plaquette4D Nf, 110592 * unitaryWordConst L.repDim 4 *
            plaqLinkSq L Nc Nf h p * (3 * Real.sqrt (∑ j, e j ^ 2)) :=
          Finset.sum_le_sum fun p _ ↦
            (abs_mixedThird_plaq_le L Nc Nf V_bg p hr0 hr192 u h e hu hh he).trans
              (mul_le_mul_of_nonneg_left (hTe p)
                (mul_nonneg (mul_nonneg (by norm_num) hC4) (plaqLinkSq_nonneg L Nc Nf h p)))
      _ = 110592 * unitaryWordConst L.repDim 4 *
            (∑ p : Plaquette4D Nf, plaqLinkSq L Nc Nf h p) *
            (3 * Real.sqrt (∑ j, e j ^ 2)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = _ := by
          rw [hsumh]
          ring
  -- the masks by the two blocks of the coarse links
  have hmask_e : ∀ ℓ : Link4D Nc,
      Real.sqrt (∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) e j ^ 2) ≤
        Real.sqrt (∑ j, e j ^ 2) := fun ℓ ↦
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦
      sq_le_sq.mpr (abs_maskChart_le L Nc Nf (TwoBlock hNf ℓ) e j))
  have h8 := sum_sum_sq_maskChart_twoBlock_le L hNf S h
  have hsumS : ∀ K : ℝ, 0 ≤ K →
      ∑ ℓ ∈ S, K * (∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) h j ^ 2) *
          Real.sqrt (∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) e j ^ 2) ≤
        K * 8 * (∑ j, h j ^ 2) * Real.sqrt (∑ j, e j ^ 2) := by
    intro K hK
    calc _ ≤ ∑ ℓ ∈ S, K * (∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) h j ^ 2) *
            Real.sqrt (∑ j, e j ^ 2) :=
          Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hmask_e ℓ)
            (mul_nonneg hK (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
      _ = K * (∑ ℓ ∈ S, ∑ j, maskChart L Nc Nf (TwoBlock hNf ℓ) h j ^ 2) *
            Real.sqrt (∑ j, e j ^ 2) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ K * (8 * ∑ j, h j ^ 2) * Real.sqrt (∑ j, e j ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 hK) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hA : |∑ ℓ ∈ S, mixedThird (fun x : Fin (blockFibreDim L Nc Nf) → ℝ ↦
        stapledLinkAct (matrixPlaq L) a_ker (blockFibreGroupField L Nc Nf V_bg x) ℓ (VH ℓ))
        u h e| ≤
      |a_ker| * linkActThirdConst L * 8 * (∑ j, h j ^ 2) * Real.sqrt (∑ j, e j ^ 2) :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦
      abs_mixedThird_linkAct_le L hNf V_bg a_ker ℓ (VH ℓ) hr0 hr480 u h e hu hh he)).trans
      (hsumS (|a_ker| * linkActThirdConst L) (mul_nonneg (abs_nonneg _) hLA))
  have hR : |∑ ℓ ∈ S, mixedThird (chartPathRadius L Nc Nf V_bg ℓ) u h e| ≤
      pathRadiusThirdConst L * 8 * (∑ j, h j ^ 2) * Real.sqrt (∑ j, e j ^ 2) :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ hℓ ↦
      abs_mixedThird_pathRadius_le L hNf V_bg ℓ (hbg ℓ hℓ) hr0 hr u h e hu hh he)).trans
      (hsumS (pathRadiusThirdConst L) hPR)
  have hR' : |2 * a_ker * ∑ ℓ ∈ S, mixedThird (chartPathRadius L Nc Nf V_bg ℓ) u h e| ≤
      2 * |a_ker| *
        (pathRadiusThirdConst L * 8 * (∑ j, h j ^ 2) * Real.sqrt (∑ j, e j ^ 2)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hR (mul_nonneg (by norm_num) (abs_nonneg _))
  rw [hdec]
  have aP := abs_le.mp hP
  have aA := abs_le.mp hA
  have aR := abs_le.mp hR'
  have hfin : classicalThirdConst L a_ker * (∑ j, h j ^ 2) * Real.sqrt (∑ j, e j ^ 2) =
      1990656 * unitaryWordConst L.repDim 4 * (∑ j, h j ^ 2) * Real.sqrt (∑ j, e j ^ 2) +
        |a_ker| * linkActThirdConst L * 8 * (∑ j, h j ^ 2) * Real.sqrt (∑ j, e j ^ 2) +
        2 * |a_ker| *
          (pathRadiusThirdConst L * 8 * (∑ j, h j ^ 2) * Real.sqrt (∑ j, e j ^ 2)) := by
    unfold classicalThirdConst
    ring
  rw [hfin, abs_le]
  constructor <;> linarith [aP.1, aP.2, aA.1, aA.2, aR.1, aR.2]

/-! ## Section 6. The classical chain of a punctured ring group -/

/-- The chart vector of the whole lattice of a point of the chain of a punctured ring group. -/
def chainToFull (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc))
    (y : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) :
    Fin (blockFibreDim L Nc Nf) → ℝ :=
  embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in n H)
    (fun i ↦ y (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))

theorem chainToFull_add (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc))
    (y y' : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) :
    chainToFull L hNf z₀ r_in n H (fun i ↦ y i + y' i) =
      fun j ↦ chainToFull L hNf z₀ r_in n H y j + chainToFull L hNf z₀ r_in n H y' j := by
  funext j
  exact congrFun ((embedRegChartVec_laws L hNf (puncturedAnnulus4D z₀ r_in n H)).2.1
    (fun i ↦ y (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))
    (fun i ↦ y' (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) j

theorem chainToFull_sub (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc))
    (y y' : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) :
    chainToFull L hNf z₀ r_in n H (fun i ↦ y i - y' i) =
      fun j ↦ chainToFull L hNf z₀ r_in n H y j - chainToFull L hNf z₀ r_in n H y' j := by
  obtain ⟨-, hadd, hsmul, -, -, -⟩ :=
    embedRegChartVec_laws L hNf (puncturedAnnulus4D z₀ r_in n H)
  have e : (fun i ↦ y (puncturedChartEquivFlatDim L hNf z₀ r_in n H i) -
        y' (puncturedChartEquivFlatDim L hNf z₀ r_in n H i)) =
      (fun i ↦ y (puncturedChartEquivFlatDim L hNf z₀ r_in n H i)) +
        (-1 : ℝ) • fun i ↦ y' (puncturedChartEquivFlatDim L hNf z₀ r_in n H i) := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  funext j
  change embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in n H)
      (fun i ↦ y (puncturedChartEquivFlatDim L hNf z₀ r_in n H i) -
        y' (puncturedChartEquivFlatDim L hNf z₀ r_in n H i)) j =
    embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in n H)
        (fun i ↦ y (puncturedChartEquivFlatDim L hNf z₀ r_in n H i)) j -
      embedRegChartVec L hNf (puncturedAnnulus4D z₀ r_in n H)
        (fun i ↦ y' (puncturedChartEquivFlatDim L hNf z₀ r_in n H i)) j
  rw [e, hadd, hsmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The coordinates of the chart vector of the whole lattice of a point of the box of the chain
    lie in the box. -/
theorem abs_chainToFull_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) {r : ℝ} (hr0 : 0 ≤ r)
    (y : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) (hy : ∀ i, |y i| ≤ r)
    (j : Fin (blockFibreDim L Nc Nf)) : |chainToFull L hNf z₀ r_in n H y j| ≤ r := by
  have h := (embedRegChartVec_laws L hNf (puncturedAnnulus4D z₀ r_in n H)).2.2.2.1 hr0
    (fun i ↦ y (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))
    (fun i ↦ Set.mem_Icc.mpr (abs_le.mp (hy _))) j
  exact abs_le.mpr (Set.mem_Icc.mp h)

/-- The sum of the squares of the chart vector of the whole lattice of a point of the chain is
    the sum of the squares of the point. -/
theorem sum_sq_chainToFull (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc))
    (y : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) :
    ∑ j, chainToFull L hNf z₀ r_in n H y j ^ 2 = ∑ i, y i ^ 2 := by
  unfold chainToFull
  rw [(embedRegChartVec_laws L hNf (puncturedAnnulus4D z₀ r_in n H)).2.2.2.2.1]
  exact Equiv.sum_comp (puncturedChartEquivFlatDim L hNf z₀ r_in n H) (fun k ↦ y k ^ 2)

/-- The classical chain is the classical part of the chart of the whole lattice at the chart
    vector of the point, less a constant. -/
theorem classicalChain_eq_fullClassical (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G)
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) :
    classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V z =
      fullClassical L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg
            W_out))
          (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H))
          (fun ℓ ↦ carrierOnto L (V ℓ)) a_ker (chainToFull L hNf z₀ r_in n H z) -
        classicalChart L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker
          (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out) W_bg W_out V
          0 := by
  have h1 := fullClassical_embed_eq L hNf (puncturedAnnulus4D z₀ r_in n H) a_ker W_bg W_out V
    (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in n H i)) 1
  rw [one_smul, one_smul] at h1
  unfold classicalChain chainToFull
  rw [h1]

/-- **THE MIXED THIRD DIFFERENCE OF THE CLASSICAL CHAIN OF A PUNCTURED RING GROUP.** For a
    background whose pair means at the active coarse links are at least one, on the box of the
    radius `r` of the chain with `sqrt m r ≤ radBall d / 24`:
    `|mixedThird classicalChain u h e| ≤ classicalThirdConst (∑ h i ^ 2) sqrt (∑ e i ^ 2)`.
    The constant holds no number of shells and no size of the region. -/
theorem abs_mixedThird_classicalChain_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G)
    (hbg : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H),
      1 ≤ pathPairMean (matrixPlaq L)
        (nonTreeBgToGroupField L
          (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out)) ℓ)
    {r : ℝ} (hr0 : 0 ≤ r)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * r ≤ radBall L.repDim / 24)
    (u h e : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ)
    (hu : ∀ i, |u i| ≤ r) (hh : ∀ i, |h i| ≤ r) (he : ∀ i, |e i| ≤ r) :
    |mixedThird (classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V) u h e| ≤
      classicalThirdConst L a_ker * (∑ i, h i ^ 2) * Real.sqrt (∑ i, e i ^ 2) := by
  have hb0 : blockFibreGroupField L Nc Nf
      (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out))
      0 =
      nonTreeBgToGroupField L
        (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out) :=
    blockFibreGroupField_zero L hNf _
  have key := abs_mixedThird_fullClassical_le L hNf
    (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out))
    (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H))
    (fun ℓ ↦ carrierOnto L (V ℓ)) a_ker
    (fun ℓ hℓ ↦ by rw [hb0]; exact hbg ℓ hℓ) hr0 hr
    (chainToFull L hNf z₀ r_in n H u) (chainToFull L hNf z₀ r_in n H h)
    (chainToFull L hNf z₀ r_in n H e)
    (abs_chainToFull_le L hNf z₀ r_in n H hr0 u hu)
    (abs_chainToFull_le L hNf z₀ r_in n H hr0 h hh)
    (abs_chainToFull_le L hNf z₀ r_in n H hr0 e he)
  rw [sum_sq_chainToFull, sum_sq_chainToFull] at key
  have hmt : mixedThird (classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V) u h e =
      mixedThird (fullClassical L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg
            W_out))
          (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H))
          (fun ℓ ↦ carrierOnto L (V ℓ)) a_ker)
        (chainToFull L hNf z₀ r_in n H u) (chainToFull L hNf z₀ r_in n H h)
        (chainToFull L hNf z₀ r_in n H e) := by
    have a1 : chainToFull L hNf z₀ r_in n H (fun i ↦ u i + e i + h i) =
        fun j ↦ chainToFull L hNf z₀ r_in n H u j + chainToFull L hNf z₀ r_in n H e j +
          chainToFull L hNf z₀ r_in n H h j := by
      rw [chainToFull_add L hNf z₀ r_in n H (fun i ↦ u i + e i) h,
        chainToFull_add L hNf z₀ r_in n H u e]
    have a2 : chainToFull L hNf z₀ r_in n H (fun i ↦ u i + e i - h i) =
        fun j ↦ chainToFull L hNf z₀ r_in n H u j + chainToFull L hNf z₀ r_in n H e j -
          chainToFull L hNf z₀ r_in n H h j := by
      rw [chainToFull_sub L hNf z₀ r_in n H (fun i ↦ u i + e i) h,
        chainToFull_add L hNf z₀ r_in n H u e]
    have a3 := chainToFull_add L hNf z₀ r_in n H u e
    have a4 := chainToFull_add L hNf z₀ r_in n H u h
    have a5 := chainToFull_sub L hNf z₀ r_in n H u h
    simp only [mixedThird, classicalChain_eq_fullClassical, a1, a2, a3, a4, a5]
    ring
  rw [hmt]
  exact key

/-- **THE MIXED THIRD DIFFERENCE OF THE CLASSICAL CHAIN ON ITS BOX.** For a background whose
    pair means at the active coarse links are at least one and the box of the radius `r_sf`
    with `sqrt m (2 r_sf) ≤ radBall d / 24`: for chart vectors `u`, `h`, `e` with the six
    points `u`, `u ± h`, `u + e`, `u + e ± h` in the box, the first difference in `e` of the
    second difference in `h` of the classical chain is at most
    `classicalThirdConst (∑ h i ^ 2) sqrt (∑ e i ^ 2)`. -/
theorem classicalChain_mixedThird_on_box (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V : Link4D Nc → G)
    (hbg : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H),
      1 ≤ pathPairMean (matrixPlaq L)
        (nonTreeBgToGroupField L
          (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out)) ℓ)
    {r_sf : ℝ} (hrsf : 0 ≤ r_sf)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * (2 * r_sf) ≤ radBall L.repDim / 24) :
    ∀ u h e : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ,
      (∀ i, u i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, u i + h i ∈ Set.Icc (-r_sf) r_sf) →
      (∀ i, u i - h i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, u i + e i ∈ Set.Icc (-r_sf) r_sf) →
      (∀ i, u i + e i + h i ∈ Set.Icc (-r_sf) r_sf) →
      (∀ i, u i + e i - h i ∈ Set.Icc (-r_sf) r_sf) →
      |(classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V (fun i ↦ u i + e i + h i) +
            classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V (fun i ↦ u i + e i - h i) -
            2 * classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V (fun i ↦ u i + e i)) -
          (classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V (fun i ↦ u i + h i) +
            classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V (fun i ↦ u i - h i) -
            2 * classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V u)| ≤
        classicalThirdConst L a_ker * (∑ i, h i ^ 2) * Real.sqrt (∑ i, e i ^ 2) := by
  intro u h e hu hp hm hue _ _
  refine abs_mixedThird_classicalChain_le L hNf z₀ r_in n H a_ker W_bg W_out V hbg
    (by linarith : (0 : ℝ) ≤ 2 * r_sf) hr u h e (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [abs_le]
    exact ⟨by linarith [(hu i).1], by linarith [(hu i).2]⟩
  · rw [abs_le]
    exact ⟨by linarith [(hp i).1, (hm i).2], by linarith [(hp i).2, (hm i).1]⟩
  · rw [abs_le]
    exact ⟨by linarith [(hue i).1, (hu i).2], by linarith [(hue i).2, (hu i).1]⟩

end

end Aperanton.MixedThirdDifferenceOfTheClassicalPartOfTheChartWithAConstantFreeOfTheLattice4D
