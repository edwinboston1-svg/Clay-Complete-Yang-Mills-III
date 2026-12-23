/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExactFramesOfTheClassicalChainAndOfAStencilOfCoarseFieldsAtSharpnessOne4D
import Aperanton.SecondDifferenceOfTheClassicalFramesOfACleanRingGroupAtThreeCoarseFields4D
/-!
# The frames of two coarse fields as moves of one another by the classical points of their charts

Namespace
`Aperanton.FramesOfTwoCoarseFieldsAsMovesOfOneAnotherByTheClassicalPointsOfTheirCharts4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`expEucl`, `logVec`, `expBall`, `isOpen_expBall`, `expEucl_biLipschitz_tenth` (root 480);
`chartCompose`, `movedBg`, `regChartField_movedBg`, `norm_toLp_slice_le` (root 2118);
`movedBg_plaquette_le`, `movedBg_aligned_le` (root 2121); `classicalField`,
`classicalChain_eq_classicalField` (root 2123); `classicalChain` (root 2115);
`stencil_point_at_exactFrame_sharp`, `exactFrame_of_classical_minimum_sharp` (root 2150);
`liftFromCarrier` (root 929).

## What it proves

1. `exists_composeRadius`: for a closed subgroup of a unitary group there is `ρ > 0`,
   `ρ ≤ 1 / 10`, such that for all chart vectors `a`, `b` of norms at most `ρ` the product
   `exp a * exp b` is the exponential of its logarithm, of a norm of at most `1 / 10`.
   `norm_logVec_mul_le`: that logarithm has a norm of at most `3 (‖a‖ + ‖b‖)`.
   `norm_logVec_neg_mul_le`: the logarithm of `exp (-a) * exp b` has a norm of at most
   `3 ‖b - a‖`.
2. `abs_apply_le_norm_slice`, `chartCompose_spec`, `chartCompose_neg_spec`: slice by slice,
   `chartCompose x y` has the exponential `exp x * exp y` and a norm of at most three times
   the sum of the norms; `chartCompose (-x) x'` carries `x` to `x'`:
   `exp x * exp (chartCompose (-x) x') = exp x'`, with a norm of at most three times the
   distance of the slices.
3. `movedBg_movedBg`: THE BACKGROUND MOVED TWICE. If the exponential of every slice of `x'` is
   the product of the exponentials of the slices of `xs` and `y`, the background moved to
   `xs` and then to `y` is the background moved to `x'`.
   `movedBg_eq_of_minima`: TWO POINTS OF MINIMUM IN TWO CHARTS ARE ONE FIELD. For a function
   `F` of the fine field that grows from the chart point `X'` like `c₀` times the square of
   the distance on the box of the first background, and a chart point `xp` of the background
   moved to `X` at which `F` is least on its box: `chartCompose X xp = X'`, and the
   background moved to `X` and then to `xp` is the background moved to `X'`.
4. `movedBg_chain_eq_of_growth`: the same for the centred classical part of the chain of a
   punctured ring group, in the coordinates of the chain.
5. `frames_of_two_coarse_fields_sharp`: THE FRAMES OF TWO COARSE FIELDS ARE MOVES OF ONE
   ANOTHER BY THE CLASSICAL POINT OF THE CHART. For a group with `SharpChartConvexity` and the
   law of the radius, a punctured ring group with a clean collar, two coarse fields `V₁`,
   `V₂` aligned with the background that agree off the innermost shell distance, and the
   points `x₁`, `x₂` from which their classical chains grow: in the chart of the background
   moved to `x₁` the classical chain at `V₁` grows from zero, the classical chain at `V₂`
   grows from a point `d` with
   `layerDist (n + 1 - m) d 0 ≤ innerCoarseCrossConst a_ker V₁ V₂ / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`
   on the `m`-th shell from the inside, and the background moved to `x₁` and then to `d` is
   the background moved to `x₂`.

## The field it works towards

The curve of backgrounds `Bg` of `abs_meanSecondDiff3_le_of_localStepData` (root 2164): with
`Bg s` the background moved to the point of minimum of the classical chain at the coarse
field `Vc s`, statement 5 gives, for every base point `s` and every step, the frames at
`s ± τ` as the frame at `s` moved by the classical points of the chart of the frame at `s`,
with their sizes shell by shell: the moves `dv` of the local terms `u±`, `δ±` of
`LocalStepData` (the plaquette terms of root 2173, the link actions of root 2178). Through
root 2164 it works towards the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## The constant at the values its hypotheses force

The radius `ρ` of the composition is a number of the group alone (the exponential ball of
the radius of the chart is open). The bound of the move is that of root 2150:
`innerCoarseCrossConst a_ker V₁ V₂ = 15 |a_ker|` times the sum over the innermost coarse
links of the distances of the two coarse matrices, over `κ₀ / 2 - ℓ₁ (r - r⁻¹)` with
`κ₀ = a_ker / (16 * 10 ^ 8)`: at `a_ker = 1` and `ℓ₁ (r - r⁻¹) = κ₀ / 4` the move is at most
`9.6 * 10 ^ 10` times that sum, times `r ^ (-m)` on the `m`-th shell; the hypothesis
`6 sqrt m r' ≤ min r_sf r_s` asks the coarse fields within `r_s / (5.8 * 10 ^ 11 sqrt m)` of
one another on the innermost links.

## Domain of the theorems

1, 2: every closed subgroup of a unitary group. 3: every compact connected simple group,
every region, every function of the fine field. 4: every punctured ring group. 5: groups
with `SharpChartConvexity` and the law of the radius (SU(2) has both); `0 < a_ker ≤ 1`.
-/

set_option autoImplicit false

namespace Aperanton.FramesOfTwoCoarseFieldsAsMovesOfOneAnotherByTheClassicalPointsOfTheirCharts4D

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

open Aperanton.HeadSourceOfTheSecondDifferenceOfTheClassicalFramesAtThreeCoarseFields4D

open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
open Aperanton.ExactFrameOfTheClassicalChainAtTheBackgroundMovedToItsPointOfMinimum4D
open Aperanton.StencilOfCoarseFieldsAtAnExactFrameAndTheFramesOfItsClassicalPoints4D
open Aperanton.ExactFramesOfTheClassicalChainAndOfAStencilOfCoarseFieldsAtSharpnessOne4D

open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D

/-! ## Section 1. The logarithm of a product of two exponentials near the unit -/

section Compose

variable {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
  (hClosed : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))

/-- **THE RADIUS OF THE COMPOSITION.** For a closed subgroup of a unitary group there is
    `ρ > 0`, at most `1 / 10`, such that for every two vectors of the chart of norms at most
    `ρ` the product of their exponentials is the exponential of its logarithm, a vector of a
    norm of at most `1 / 10`. -/
theorem exists_composeRadius :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 10 ∧
      ∀ a b : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)), ‖a‖ ≤ ρ → ‖b‖ ≤ ρ →
        expEucl H hClosed (logVec H hClosed (expEucl H hClosed a * expEucl H hClosed b)) =
            expEucl H hClosed a * expEucl H hClosed b ∧
          ‖logVec H hClosed (expEucl H hClosed a * expEucl H hClosed b)‖ ≤ 1 / 10 := by
  have hopen := isOpen_expBall H hClosed (le_refl (haarChartRadius H hClosed))
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) ×
      EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)) ↦
      expEucl H hClosed p.1 * expEucl H hClosed p.2 :=
    ((continuous_expEucl H hClosed).comp continuous_fst).mul
      ((continuous_expEucl H hClosed).comp continuous_snd)
  have hmem : expEucl H hClosed (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) *
      expEucl H hClosed (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) ∈
      expBall H hClosed (haarChartRadius H hClosed) := by
    rw [expEucl_zero, mul_one, ← expEucl_image_ball]
    exact ⟨0, Metric.mem_ball_self (haarChartRadius_pos H hClosed), expEucl_zero H hClosed⟩
  have hev : ∀ᶠ p in 𝓝 ((0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))),
      (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))),
      expEucl H hClosed p.1 * expEucl H hClosed p.2 ∈
        expBall H hClosed (haarChartRadius H hClosed) :=
    hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)
  rw [nhds_prod_eq] at hev
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := Filter.eventually_prod_iff.mp hev
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.mp hpa
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.eventually_nhds_iff.mp hpb
  refine ⟨min (min (ε₁ / 2) (ε₂ / 2)) (1 / 10),
    lt_min (lt_min (by linarith) (by linarith)) (by norm_num), min_le_right _ _, ?_⟩
  intro a b ha hb
  have ha' : dist a 0 < ε₁ := by
    rw [dist_zero_right]
    have h := ha.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hb' : dist b 0 < ε₂ := by
    rw [dist_zero_right]
    have h := hb.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hm := hP (h1 ha') (h2 hb')
  rw [← expEucl_image_ball] at hm
  obtain ⟨c, hc, hceq⟩ := hm
  have hceq' : expEucl H hClosed c = expEucl H hClosed a * expEucl H hClosed b := hceq
  have hcn : ‖c‖ ≤ 1 / 10 := by
    have h := mem_ball_zero_iff.mp hc
    linarith [haarChartRadius_le_tenth H hClosed]
  have hlog : logVec H hClosed (expEucl H hClosed a * expEucl H hClosed b) = c := by
    rw [← hceq', logVec_expEucl H hClosed hcn]
  rw [hlog]
  exact ⟨hceq', hcn⟩

/-- **THE SIZE OF THE LOGARITHM OF A PRODUCT.** Where the product of the exponentials of `a`
    and `b`, of norms at most `1 / 10`, is the exponential of its logarithm and that logarithm
    has a norm of at most `1 / 10`, its norm is at most `3 (‖a‖ + ‖b‖)`. -/
theorem norm_logVec_mul_le {a b : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))}
    (ha : ‖a‖ ≤ 1 / 10) (hb : ‖b‖ ≤ 1 / 10)
    (hexp : expEucl H hClosed
        (logVec H hClosed (expEucl H hClosed a * expEucl H hClosed b)) =
      expEucl H hClosed a * expEucl H hClosed b)
    (hn : ‖logVec H hClosed (expEucl H hClosed a * expEucl H hClosed b)‖ ≤ 1 / 10) :
    ‖logVec H hClosed (expEucl H hClosed a * expEucl H hClosed b)‖ ≤ 3 * (‖a‖ + ‖b‖) := by
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))‖ ≤ 1 / 10 := by
    rw [norm_zero]
    norm_num
  have hbi := (expEucl_biLipschitz_tenth H hClosed hn h0).1
  rw [sub_zero, hexp, expEucl_zero_mat H hClosed] at hbi
  have hmat : ((expEucl H hClosed a * expEucl H hClosed b).1.1 :
        Matrix (Fin d) (Fin d) ℂ) - 1 =
      (expEucl H hClosed a).1.1 * ((expEucl H hClosed b).1.1 - 1) +
        ((expEucl H hClosed a).1.1 - 1) := by
    change (expEucl H hClosed a).1.1 * (expEucl H hClosed b).1.1 - 1 = _
    rw [Matrix.mul_sub, Matrix.mul_one]
    abel
  rw [hmat] at hbi
  have h1 := frobNorm_add_le ((expEucl H hClosed a).1.1 * ((expEucl H hClosed b).1.1 - 1))
    ((expEucl H hClosed a).1.1 - 1)
  rw [frobNorm_unitary_mul d (expEucl H hClosed a).1] at h1
  have h2 := expEucl_sub_one_le H hClosed ha
  have h3 := expEucl_sub_one_le H hClosed hb
  linarith

/-- **THE SIZE OF THE LOGARITHM OF A QUOTIENT.** Where the product of the exponentials of `-a`
    and `b`, of norms at most `1 / 10`, is the exponential of its logarithm and that logarithm
    has a norm of at most `1 / 10`, its norm is at most `3 ‖b - a‖`. -/
theorem norm_logVec_neg_mul_le {a b : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))}
    (ha : ‖a‖ ≤ 1 / 10) (hb : ‖b‖ ≤ 1 / 10)
    (hexp : expEucl H hClosed
        (logVec H hClosed (expEucl H hClosed (-a) * expEucl H hClosed b)) =
      expEucl H hClosed (-a) * expEucl H hClosed b)
    (hn : ‖logVec H hClosed (expEucl H hClosed (-a) * expEucl H hClosed b)‖ ≤ 1 / 10) :
    ‖logVec H hClosed (expEucl H hClosed (-a) * expEucl H hClosed b)‖ ≤ 3 * ‖b - a‖ := by
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))‖ ≤ 1 / 10 := by
    rw [norm_zero]
    norm_num
  have hbi := (expEucl_biLipschitz_tenth H hClosed hn h0).1
  rw [sub_zero, hexp, expEucl_zero_mat H hClosed] at hbi
  have hinv : (expEucl H hClosed (-a)).1.1 * (expEucl H hClosed a).1.1 =
      (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have h := congrArg (fun g : H ↦ (g.1.1 : Matrix (Fin d) (Fin d) ℂ))
      (inv_mul_cancel (expEucl H hClosed a))
    rw [← expEucl_neg] at h
    exact h
  have hmat : ((expEucl H hClosed (-a) * expEucl H hClosed b).1.1 :
        Matrix (Fin d) (Fin d) ℂ) - 1 =
      (expEucl H hClosed (-a)).1.1 *
        ((expEucl H hClosed b).1.1 - (expEucl H hClosed a).1.1) := by
    change (expEucl H hClosed (-a)).1.1 * (expEucl H hClosed b).1.1 - 1 = _
    rw [Matrix.mul_sub, hinv]
  rw [hmat, frobNorm_unitary_mul d (expEucl H hClosed (-a)).1] at hbi
  have h2 := (expEucl_biLipschitz_tenth H hClosed hb ha).2
  linarith

/-! ## Section 2. The composition of two chart vectors, slice by slice -/

/-- A coordinate of a chart vector is at most the norm of its slice. -/
theorem abs_apply_le_norm_slice {K m : ℕ} (x : Fin (K * m) → ℝ) (i : Fin (K * m)) :
    |x i| ≤ ‖(WithLp.toLp 2 (coordBlockSlice x (finProdFinEquiv.symm i).1) :
      EuclideanSpace ℝ (Fin m))‖ := by
  have h := PiLp.norm_apply_le
    (WithLp.toLp 2 (coordBlockSlice x (finProdFinEquiv.symm i).1) : EuclideanSpace ℝ (Fin m))
    (finProdFinEquiv.symm i).2
  rw [Real.norm_eq_abs] at h
  have e := apply_eq_coordBlockSlice x i
  have h' : |coordBlockSlice x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2| ≤
      ‖(WithLp.toLp 2 (coordBlockSlice x (finProdFinEquiv.symm i).1) :
        EuclideanSpace ℝ (Fin m))‖ := h
  rw [← e] at h'
  exact h'

/-- **THE COMPOSITION OF TWO CHART VECTORS.** Where the slices of `x` and of `y` at a link have
    norms at most the radius of the composition, the exponential of the slice of
    `chartCompose x y` is the product of the exponentials of the two slices, and its norm is
    at most three times the sum of their norms. -/
theorem chartCompose_spec {K : ℕ} {ρ : ℝ} (hρ10 : ρ ≤ 1 / 10)
    (hρ : ∀ a b : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)), ‖a‖ ≤ ρ → ‖b‖ ≤ ρ →
      expEucl H hClosed (logVec H hClosed (expEucl H hClosed a * expEucl H hClosed b)) =
          expEucl H hClosed a * expEucl H hClosed b ∧
        ‖logVec H hClosed (expEucl H hClosed a * expEucl H hClosed b)‖ ≤ 1 / 10)
    (x y : Fin (K * lieDimSubgroup H hClosed) → ℝ) (k : Fin K)
    (hx : ‖(WithLp.toLp 2 (coordBlockSlice x k) :
      EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))‖ ≤ ρ)
    (hy : ‖(WithLp.toLp 2 (coordBlockSlice y k) :
      EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))‖ ≤ ρ) :
    expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice (chartCompose H hClosed x y) k)) =
        expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice x k)) *
          expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice y k)) ∧
      ‖(WithLp.toLp 2 (coordBlockSlice (chartCompose H hClosed x y) k) :
          EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))‖ ≤
        3 * (‖(WithLp.toLp 2 (coordBlockSlice x k) :
            EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))‖ +
          ‖(WithLp.toLp 2 (coordBlockSlice y k) :
            EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))‖) := by
  rw [toLp_coordBlockSlice_chartCompose]
  obtain ⟨h1, h2⟩ := hρ _ _ hx hy
  exact ⟨h1, norm_logVec_mul_le H hClosed (hx.trans hρ10) (hy.trans hρ10) h1 h2⟩

/-- **THE CHART VECTOR THAT CARRIES ONE CHART VECTOR TO ANOTHER.** Where the slices of `x` and
    of `x'` at a link have norms at most the radius of the composition, the exponential of
    the slice of `x` times the exponential of the slice of `chartCompose (-x) x'` is the
    exponential of the slice of `x'`, and the norm of that slice is at most three times the
    distance of the two slices. -/
theorem chartCompose_neg_spec {K : ℕ} {ρ : ℝ} (hρ10 : ρ ≤ 1 / 10)
    (hρ : ∀ a b : EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)), ‖a‖ ≤ ρ → ‖b‖ ≤ ρ →
      expEucl H hClosed (logVec H hClosed (expEucl H hClosed a * expEucl H hClosed b)) =
          expEucl H hClosed a * expEucl H hClosed b ∧
        ‖logVec H hClosed (expEucl H hClosed a * expEucl H hClosed b)‖ ≤ 1 / 10)
    (x x' : Fin (K * lieDimSubgroup H hClosed) → ℝ) (k : Fin K)
    (hx : ‖(WithLp.toLp 2 (coordBlockSlice x k) :
      EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))‖ ≤ ρ)
    (hx' : ‖(WithLp.toLp 2 (coordBlockSlice x' k) :
      EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))‖ ≤ ρ) :
    expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice x k)) *
        expEucl H hClosed (WithLp.toLp 2
          (coordBlockSlice (chartCompose H hClosed (fun i ↦ -x i) x') k)) =
      expEucl H hClosed (WithLp.toLp 2 (coordBlockSlice x' k)) ∧
      ‖(WithLp.toLp 2 (coordBlockSlice (chartCompose H hClosed (fun i ↦ -x i) x') k) :
          EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))‖ ≤
        3 * ‖(WithLp.toLp 2 (coordBlockSlice x' k) :
            EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) -
          WithLp.toLp 2 (coordBlockSlice x k)‖ := by
  have e : (WithLp.toLp 2 (coordBlockSlice (fun i ↦ -x i) k) :
        EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed))) =
      -WithLp.toLp 2 (coordBlockSlice x k) := rfl
  rw [toLp_coordBlockSlice_chartCompose, e]
  have hxn : ‖-(WithLp.toLp 2 (coordBlockSlice x k) :
      EuclideanSpace ℝ (Fin (lieDimSubgroup H hClosed)))‖ ≤ ρ := by
    rw [norm_neg]
    exact hx
  obtain ⟨h1, h2⟩ := hρ _ _ hxn hx'
  refine ⟨?_, norm_logVec_neg_mul_le H hClosed (hx.trans hρ10) (hx'.trans hρ10) h1 h2⟩
  rw [h1, expEucl_neg, mul_inv_cancel_left]

end Compose

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 3. The background moved twice, and two points of minimum in two charts -/

/-- **THE BACKGROUND MOVED TWICE.** If at every link of the region the exponential of the slice
    of `x'` is the product of the exponentials of the slices of `xs` and of `y`, the
    background moved to `xs` and then to `y` is the background moved to `x'`. -/
theorem movedBg_movedBg (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (xs y x' : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (h : ∀ k : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf Λ)),
      expEucl (carrierRange L) (isClosed_carrierRange L)
          (WithLp.toLp 2 (coordBlockSlice x' k)) =
        expEucl (carrierRange L) (isClosed_carrierRange L)
            (WithLp.toLp 2 (coordBlockSlice xs k)) *
          expEucl (carrierRange L) (isClosed_carrierRange L)
            (WithLp.toLp 2 (coordBlockSlice y k))) :
    movedBg L hNf Λ (movedBg L hNf Λ W_bg W_out xs) W_out y =
      movedBg L hNf Λ W_bg W_out x' := by
  funext w
  change liftFromCarrier L
      (regChartField L hNf Λ (movedBg L hNf Λ W_bg W_out xs) W_out y w.1.1) =
    liftFromCarrier L (regChartField L hNf Λ W_bg W_out x' w.1.1)
  rw [regChartField_movedBg L hNf Λ W_bg W_out xs y x' h]

/-- **TWO POINTS OF MINIMUM IN TWO CHARTS ARE ONE FIELD.** A function `F` of the fine field,
    a background and its chart points `X`, `X'`, and a chart point `xp` of the background
    moved to `X`, all with slices below the radius of the composition. If `x ↦ F` at the
    chart field of the first background grows from `X'` like `c₀` times the square of the
    distance on the box of the radius `r`, if `y ↦ F` at the chart field of the moved
    background is least at `xp` on the box of the radius `r_s`, if three times the sum of the
    norms of the slices of `X` and `xp` is at most `r` and three times the distance of the
    slices of `X'` and `X` at most `r_s`: the composition of `X` and `xp` is `X'`, and the
    background moved to `X` and then to `xp` is the background moved to `X'`. -/
theorem movedBg_eq_of_minima (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_bg : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (F : (Link4D Nf → carrierRange L) → ℝ) {ρ r r_s c₀ : ℝ} (hρ10 : ρ ≤ 1 / 10)
    (hρ : ∀ a b : EuclideanSpace ℝ
        (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))),
      ‖a‖ ≤ ρ → ‖b‖ ≤ ρ →
      expEucl (carrierRange L) (isClosed_carrierRange L)
          (logVec (carrierRange L) (isClosed_carrierRange L)
            (expEucl (carrierRange L) (isClosed_carrierRange L) a *
              expEucl (carrierRange L) (isClosed_carrierRange L) b)) =
          expEucl (carrierRange L) (isClosed_carrierRange L) a *
            expEucl (carrierRange L) (isClosed_carrierRange L) b ∧
        ‖logVec (carrierRange L) (isClosed_carrierRange L)
          (expEucl (carrierRange L) (isClosed_carrierRange L) a *
            expEucl (carrierRange L) (isClosed_carrierRange L) b)‖ ≤ 1 / 10)
    (hc₀ : 0 < c₀)
    (X X' xp : Fin (regBlockFibreDim L hNf Λ) → ℝ)
    (hX : ∀ k : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf Λ)),
      ‖(WithLp.toLp 2 (coordBlockSlice X k) :
        EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ ≤ ρ)
    (hX' : ∀ k : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf Λ)),
      ‖(WithLp.toLp 2 (coordBlockSlice X' k) :
        EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ ≤ ρ)
    (hxp : ∀ k : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf Λ)),
      ‖(WithLp.toLp 2 (coordBlockSlice xp k) :
        EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ ≤ ρ)
    (hcbox : ∀ k : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf Λ)),
      3 * (‖(WithLp.toLp 2 (coordBlockSlice X k) :
          EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖ +
        ‖(WithLp.toLp 2 (coordBlockSlice xp k) :
          EuclideanSpace ℝ (Fin (blockFibreLieDim L)))‖) ≤ r)
    (hdbox : ∀ k : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf Λ)),
      3 * ‖(WithLp.toLp 2 (coordBlockSlice X' k) :
          EuclideanSpace ℝ (Fin (blockFibreLieDim L))) -
        WithLp.toLp 2 (coordBlockSlice X k)‖ ≤ r_s)
    (hgrow : ∀ x : Fin (regBlockFibreDim L hNf Λ) → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      F (regChartField L hNf Λ W_bg W_out X') + c₀ * ∑ i, (x i - X' i) ^ 2 ≤
        F (regChartField L hNf Λ W_bg W_out x))
    (hmin : ∀ y : Fin (regBlockFibreDim L hNf Λ) → ℝ, (∀ i, y i ∈ Set.Icc (-r_s) r_s) →
      F (regChartField L hNf Λ (movedBg L hNf Λ W_bg W_out X) W_out xp) ≤
        F (regChartField L hNf Λ (movedBg L hNf Λ W_bg W_out X) W_out y)) :
    chartCompose (carrierRange L) (isClosed_carrierRange L) X xp = X' ∧
      movedBg L hNf Λ (movedBg L hNf Λ W_bg W_out X) W_out xp =
        movedBg L hNf Λ W_bg W_out X' := by
  have hcs := fun k : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf Λ)) ↦
    chartCompose_spec (carrierRange L) (isClosed_carrierRange L) hρ10 hρ X xp k (hX k) (hxp k)
  have hds := fun k : Fin (Fintype.card (NonTreeIn4D Nc Nf hNf Λ)) ↦
    chartCompose_neg_spec (carrierRange L) (isClosed_carrierRange L) hρ10 hρ X X' k (hX k)
      (hX' k)
  have hcb : ∀ i, chartCompose (carrierRange L) (isClosed_carrierRange L) X xp i ∈
      Set.Icc (-r) r := by
    intro i
    rw [Set.mem_Icc, ← abs_le]
    exact ((abs_apply_le_norm_slice _ i).trans (hcs _).2).trans (hcbox _)
  have hdb : ∀ i, chartCompose (carrierRange L) (isClosed_carrierRange L) (fun i ↦ -X i) X' i ∈
      Set.Icc (-r_s) r_s := by
    intro i
    rw [Set.mem_Icc, ← abs_le]
    exact ((abs_apply_le_norm_slice _ i).trans (hds _).2).trans (hdbox _)
  have e1 := regChartField_movedBg L hNf Λ W_bg W_out X xp
    (chartCompose (carrierRange L) (isClosed_carrierRange L) X xp) fun k ↦ (hcs k).1
  have e2 := regChartField_movedBg L hNf Λ W_bg W_out X
    (chartCompose (carrierRange L) (isClosed_carrierRange L) (fun i ↦ -X i) X') X'
    fun k ↦ (hds k).1.symm
  have h1 := hgrow _ hcb
  have h2 := hmin _ hdb
  rw [e1, e2] at h2
  have hnn : 0 ≤ ∑ i,
      (chartCompose (carrierRange L) (isClosed_carrierRange L) X xp i - X' i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hsum : ∑ i,
      (chartCompose (carrierRange L) (isClosed_carrierRange L) X xp i - X' i) ^ 2 = 0 := by
    rcases hnn.eq_or_lt with h | h
    · exact h.symm
    · nlinarith [mul_pos hc₀ h]
  have hcX : chartCompose (carrierRange L) (isClosed_carrierRange L) X xp = X' := by
    funext i
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp h)
  refine ⟨hcX, ?_⟩
  have hfin := movedBg_movedBg L hNf Λ W_bg W_out X xp
    (chartCompose (carrierRange L) (isClosed_carrierRange L) X xp) fun k ↦ (hcs k).1
  rw [hcX] at hfin
  exact hfin

/-! ## Section 4. The same on the chain of a punctured ring group -/

/-- **THE POINT OF MINIMUM OF THE CLASSICAL CHAIN AT A MOVED BACKGROUND CARRIES THE BACKGROUND TO
    THE FRAME OF THE COARSE FIELD.** On a punctured ring group: `X'` a point from which the
    centred classical part of the chain at a coarse field `V'` grows like `c₀` times the
    square of the distance on the box of the radius `r`; `X` a point of the chain; `xp` a
    point at which the classical part of the chain at the background moved to `X` is least on
    the box of the radius `r_s`; the coordinates of `X`, `X'` of size at most `r₁` and those
    of `xp` at most `r₂`, with `sqrt m r₁`, `sqrt m r₂` at most the radius of the composition,
    `3 (sqrt m r₁ + sqrt m r₂) ≤ r` and `6 (sqrt m r₁) ≤ r_s`. Then the background moved to
    `X` and then to `xp` is the background moved to `X'`. -/
theorem movedBg_chain_eq_of_growth (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V' : Link4D Nc → G) {ρ r r_s r₁ r₂ c₀ : ℝ} (hρ10 : ρ ≤ 1 / 10)
    (hρ : ∀ a b : EuclideanSpace ℝ
        (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))),
      ‖a‖ ≤ ρ → ‖b‖ ≤ ρ →
      expEucl (carrierRange L) (isClosed_carrierRange L)
          (logVec (carrierRange L) (isClosed_carrierRange L)
            (expEucl (carrierRange L) (isClosed_carrierRange L) a *
              expEucl (carrierRange L) (isClosed_carrierRange L) b)) =
          expEucl (carrierRange L) (isClosed_carrierRange L) a *
            expEucl (carrierRange L) (isClosed_carrierRange L) b ∧
        ‖logVec (carrierRange L) (isClosed_carrierRange L)
          (expEucl (carrierRange L) (isClosed_carrierRange L) a *
            expEucl (carrierRange L) (isClosed_carrierRange L) b)‖ ≤ 1 / 10)
    (hc₀ : 0 < c₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hρ₁ : Real.sqrt (blockFibreLieDim L : ℝ) * r₁ ≤ ρ)
    (hρ₂ : Real.sqrt (blockFibreLieDim L : ℝ) * r₂ ≤ ρ)
    (hcb : 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r₁ +
      Real.sqrt (blockFibreLieDim L : ℝ) * r₂) ≤ r)
    (hdb : 6 * (Real.sqrt (blockFibreLieDim L : ℝ) * r₁) ≤ r_s)
    (X X' xp : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ)
    (hX : ∀ i, |X i| ≤ r₁) (hX' : ∀ i, |X' i| ≤ r₁) (hxp : ∀ i, |xp i| ≤ r₂)
    (hgrow : ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ,
      (∀ i, z i ∈ Set.Icc (-r) r) →
      classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V' X' +
          c₀ * ∑ i, (z i - X' i) ^ 2 ≤
        classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V' z)
    (hmin : ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ,
      (∀ i, z i ∈ Set.Icc (-r_s) r_s) →
      classicalChain L hNf z₀ r_in n H a_ker
          (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
            (fun i ↦ X (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V' xp ≤
        classicalChain L hNf z₀ r_in n H a_ker
          (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
            (fun i ↦ X (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out V' z) :
    movedBg L hNf (puncturedAnnulus4D z₀ r_in n H)
        (movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
          (fun i ↦ X (puncturedChartEquivFlatDim L hNf z₀ r_in n H i))) W_out
        (fun i ↦ xp (puncturedChartEquivFlatDim L hNf z₀ r_in n H i)) =
      movedBg L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
        (fun i ↦ X' (puncturedChartEquivFlatDim L hNf z₀ r_in n H i)) := by
  have key : ∀ (W : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
      (x : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in n H)) → ℝ),
      classicalChain L hNf z₀ r_in n H a_ker W W_out V'
          (fun j ↦ x ((puncturedChartEquivFlatDim L hNf z₀ r_in n H).symm j)) =
        classicalField L (puncturedAnnulus4D z₀ r_in n H) a_ker V'
            (regChartField L hNf (puncturedAnnulus4D z₀ r_in n H) W W_out x) -
          classicalField L (puncturedAnnulus4D z₀ r_in n H) a_ker V'
            (regChartField L hNf (puncturedAnnulus4D z₀ r_in n H) W W_out 0) := by
    intro W x
    rw [classicalChain_eq_classicalField]
    simp only [Equiv.symm_apply_apply]
  obtain ⟨Xr, hXr⟩ : ∃ Xr : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in n H)) → ℝ,
      Xr = fun i ↦ X (puncturedChartEquivFlatDim L hNf z₀ r_in n H i) := ⟨_, rfl⟩
  obtain ⟨Xr', hXr'⟩ :
      ∃ Xr' : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in n H)) → ℝ,
        Xr' = fun i ↦ X' (puncturedChartEquivFlatDim L hNf z₀ r_in n H i) := ⟨_, rfl⟩
  obtain ⟨xr, hxr⟩ : ∃ xr : Fin (regBlockFibreDim L hNf (puncturedAnnulus4D z₀ r_in n H)) → ℝ,
      xr = fun i ↦ xp (puncturedChartEquivFlatDim L hNf z₀ r_in n H i) := ⟨_, rfl⟩
  have hXa : ∀ i, |Xr i| ≤ r₁ := fun i ↦ by rw [hXr]; exact hX _
  have hXa' : ∀ i, |Xr' i| ≤ r₁ := fun i ↦ by rw [hXr']; exact hX' _
  have hxa : ∀ i, |xr i| ≤ r₂ := fun i ↦ by rw [hxr]; exact hxp _
  rw [← hXr, ← hXr', ← hxr]
  rw [← hXr] at hmin
  refine (movedBg_eq_of_minima L hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out
    (classicalField L (puncturedAnnulus4D z₀ r_in n H) a_ker V') (r := r) (r_s := r_s) hρ10 hρ
    hc₀ Xr Xr' xr
    (fun k ↦ (norm_toLp_slice_le Xr hr₁ hXa k).trans hρ₁)
    (fun k ↦ (norm_toLp_slice_le Xr' hr₁ hXa' k).trans hρ₁)
    (fun k ↦ (norm_toLp_slice_le xr hr₂ hxa k).trans hρ₂)
    (fun k ↦ ?_) (fun k ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_)).2
  · have h1 := norm_toLp_slice_le Xr hr₁ hXa k
    have h2 := norm_toLp_slice_le xr hr₂ hxa k
    linarith
  · have h1 := norm_toLp_slice_le Xr hr₁ hXa k
    have h2 := norm_toLp_slice_le Xr' hr₁ hXa' k
    have h3 := norm_sub_le
      (WithLp.toLp 2 (coordBlockSlice Xr' k) : EuclideanSpace ℝ (Fin (blockFibreLieDim L)))
      (WithLp.toLp 2 (coordBlockSlice Xr k))
    linarith
  · have h := hgrow (fun j ↦ x ((puncturedChartEquivFlatDim L hNf z₀ r_in n H).symm j))
      (fun j ↦ hx _)
    rw [key W_bg x, classicalChain_eq_classicalField, ← hXr'] at h
    have hs : ∑ j, (x ((puncturedChartEquivFlatDim L hNf z₀ r_in n H).symm j) - X' j) ^ 2 =
        ∑ i, (x i - Xr' i) ^ 2 := by
      rw [← Equiv.sum_comp (puncturedChartEquivFlatDim L hNf z₀ r_in n H), hXr']
      simp only [Equiv.symm_apply_apply]
    rw [hs] at h
    linarith
  · have h := hmin (fun j ↦ y ((puncturedChartEquivFlatDim L hNf z₀ r_in n H).symm j))
      (fun j ↦ hy _)
    rw [key _ y, classicalChain_eq_classicalField, ← hxr] at h
    linarith

/-! ## Section 5. The frames of two coarse fields at one clean background -/

/-- **THE FRAMES OF TWO COARSE FIELDS ARE MOVES OF ONE ANOTHER BY THE CLASSICAL POINT OF THE
    CHART.** Under the law of the radius there is `r_0 > 0`, `r_0 ≤ 1 / 4032`, such that: for
    a punctured ring group with a clean collar and two coarse fields `V₁`, `V₂`, both aligned
    with the background, that agree off the innermost shell distance, and two points `x₁`,
    `x₂` with coordinates of size at most `r'` from which the centred classical parts of the
    chain at `V₁` and at `V₂` grow like `κ₀ / 4` times the square of the distance on the box
    of the radius `r_sf`: in the chart of the background moved to `x₁`, on the box of a
    radius `r_s`, the classical part at `V₁` grows from zero and the classical part at `V₂`
    grows from a point `d` with
    `layerDist (n + 1 - m) d 0 ≤
      innerCoarseCrossConst a_ker V₁ V₂ / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`
    on the `m`-th shell from the inside, and THE BACKGROUND MOVED TO `x₁` AND THEN TO `d` IS THE
    BACKGROUND MOVED TO `x₂`. -/
theorem frames_of_two_coarse_fields_sharp (L : IsCompactConnectedSimpleLieGroup G)
    (hS : SharpChartConvexity L) (hlaw : RadiusNormaliserLaw L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker r_sf r' r_s r_plaq r_align : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (V₁ V₂ : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 →
        0 ≤ r' → r' < r_sf → 0 < r_s → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_0 →
        6 * (Real.sqrt (blockFibreLieDim L : ℝ) * r') ≤ r_sf →
        6 * (Real.sqrt (blockFibreLieDim L : ℝ) * r') ≤ r_s →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s +
            (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) ≤
          a_ker / 10 ^ 18 →
        2 * (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
            fineBlock4D hNf p.1 ∈
              regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
            frobNorm ((plaquetteHolonomy4D
              (nonTreeBgToGroupField L (patchNonTree hNf
                (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) p).1.1 - 1) ≤
              2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V₁ ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V₂ ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → V₂ ℓ = V₁ ℓ) →
        ∀ x₁ x₂ : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, |x₁ i| ≤ r') → (∀ i, |x₂ i| ≤ r') →
          (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V₁ x₁ +
                a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - x₁ i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V₁ z) →
          (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V₂ x₂ +
                a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - x₂ i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V₂ z) →
          ∀ r : ℝ, 1 ≤ r →
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2 →
            innerCoarseCrossConst L z₀ r_in a_ker V₁ V₂ /
                (a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) ≤ r' →
            ∃ d : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
              (∀ i, d i ∈ Set.Icc (-r_s) r_s) ∧
              (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
                (∀ i, z i ∈ Set.Icc (-r_s) r_s) →
                classicalChain L hNf z₀ r_in (n + 1) H a_ker
                    (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                      (fun i ↦ x₁ (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                    W_out V₁ 0 +
                  a_ker / (16 * 10 ^ 8) / 4 *
                    ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                      (n + 1)) → ℝ) i) ^ 2 ≤
                classicalChain L hNf z₀ r_in (n + 1) H a_ker
                  (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                    (fun i ↦ x₁ (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                  W_out V₁ z) ∧
              (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
                (∀ i, z i ∈ Set.Icc (-r_s) r_s) →
                classicalChain L hNf z₀ r_in (n + 1) H a_ker
                    (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                      (fun i ↦ x₁ (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                    W_out V₂ d +
                  a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - d i) ^ 2 ≤
                classicalChain L hNf z₀ r_in (n + 1) H a_ker
                  (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                    (fun i ↦ x₁ (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                  W_out V₂ z) ∧
              (∀ m ≤ n + 1,
                layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                    (n + 1 - m) d 0 ≤
                  innerCoarseCrossConst L z₀ r_in a_ker V₁ V₂ /
                    ((a_ker / (16 * 10 ^ 8) / 2 -
                      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
              (∀ i, |d i| ≤ innerCoarseCrossConst L z₀ r_in a_ker V₁ V₂ /
                (a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹))) ∧
              movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
                  (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                    (fun i ↦ x₁ (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out
                  (fun i ↦ d (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) =
                movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                  (fun i ↦ x₂ (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hpoint⟩ := stencil_point_at_exactFrame_sharp L hS hlaw
  obtain ⟨r_b, hrb_pos, -, -, hframe⟩ := exactFrame_of_classical_minimum_sharp L hS hlaw
  obtain ⟨ρ, hρ_pos, hρ10, hρ⟩ :=
    exists_composeRadius (carrierRange L) (isClosed_carrierRange L)
  refine ⟨min (min r_a r_b) ρ, lt_min (lt_min hra_pos hrb_pos) hρ_pos,
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hra_lt,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_s r_plaq r_align W_bg W_out V₁ V₂
    ha_pos ha_max hr'0 hr'lt hrs_pos hrplaq hralign hrm_sf hrm_s h6sf h6s hr_cap' hcollar_cap'
    hplaq_col halign₁ halign₂ hV x₁ x₂ hx₁ hx₂ hg₁ hg₂ r hr hδ hicc
  have hsq0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) := Real.sqrt_nonneg _
  have hκ₀ : 0 < a_ker / (16 * 10 ^ 8) := div_pos ha_pos (by norm_num)
  have hmr0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r' := mul_nonneg hsq0 hr'0
  have hr'sf : Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf := mul_le_mul_of_nonneg_left hr'lt.le hsq0
  have hrm_b : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_b :=
    hrm_sf.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrms_a : Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_a :=
    hrm_s.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrms_b : Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_b :=
    hrm_s.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr'ρ : Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤ ρ :=
    (hr'sf.trans hrm_sf).trans (min_le_right _ _)
  have hr'10 : Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤ 1 / 10 := hr'ρ.trans hρ10
  have hmin₁ : ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
      (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V₁ x₁ ≤
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V₁ z := by
    intro z hz
    have h := hg₁ z hz
    have h0 : 0 ≤ a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - x₁ i) ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith
  obtain ⟨-, -, hzero⟩ := hframe hNf z₀ r_in n H W_bg W_out V₁ x₁ ha_pos ha_max hr'0 hr'lt
    hrs_pos hrplaq hralign hrm_b hrms_b hr_cap' hcollar_cap' hplaq_col halign₁ hx₁ hmin₁
  have hxbox : ∀ i, (fun i ↦ x₁ (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) i ∈
      Set.Icc (-r') r' := fun i ↦ abs_le.mp (hx₁ _)
  obtain ⟨d, hd, hgd, hlay, hds⟩ := hpoint hNf z₀ r_in n H
    (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
      (fun i ↦ x₁ (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out V₁ V₂
    ha_pos ha_max hrs_pos (add_nonneg hrplaq (mul_nonneg (by norm_num) hmr0))
    (add_nonneg hralign (mul_nonneg (by norm_num) hmr0)) hrms_a hr_cap' hcollar_cap'
    (fun p hp ↦ movedBg_plaquette_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
      hr'0 hr'10 _ hxbox p (hplaq_col p hp))
    (fun ℓ hℓ η hη σ ↦ movedBg_aligned_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg
      W_out hr'0 hr'10 _ hxbox ℓ η σ (carrierOnto L (V₁ ℓ)) (halign₁ ℓ hℓ η hη σ))
    (fun ℓ hℓ η hη σ ↦ movedBg_aligned_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg
      W_out hr'0 hr'10 _ hxbox ℓ η σ (carrierOnto L (V₂ ℓ)) (halign₂ ℓ hℓ η hη σ))
    hV hzero r hr hδ
  have hd' : ∀ i, |d i| ≤ r' := fun i ↦ (hds i).trans hicc
  have htr := movedBg_chain_eq_of_growth L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V₂ hρ10 hρ
    (by linarith : 0 < a_ker / (16 * 10 ^ 8) / 4) hr'0 hr'0 hr'ρ hr'ρ
    (by linarith) h6s x₁ x₂ d hx₁ hx₂ hd' hg₂
    (fun z hz ↦ by
      have h := hgd z hz
      have h0 : 0 ≤ a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - d i) ^ 2 :=
        mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      linarith)
  exact ⟨d, hd, hzero, hgd, hlay, hds, htr⟩

end

end Aperanton.FramesOfTwoCoarseFieldsAsMovesOfOneAnotherByTheClassicalPointsOfTheirCharts4D
