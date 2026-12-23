/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FramesOfTwoCoarseFieldsAsMovesOfOneAnotherByTheClassicalPointsOfTheirCharts4D
/-!
# The moves between the frames of three coarse fields, and their second difference

Namespace
`Aperanton.MovesBetweenTheFramesOfThreeCoarseFieldsAndTheirSecondDifference4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`frames_of_two_coarse_fields_sharp` (root 2180); `ClassicalFrameSecondDifferenceSharp`,
`classicalFrameSecondDifferenceSharp_of_radiusLaw`, `secondDiff_closed_of_first`
(root 2177); `headSourceConst` (root 2176); `classicalThirdConst` (root 2171);
`stencil_point_at_exactFrame_sharp` (root 2150); `movedBg`, `movedBg_plaquette_le`,
`movedBg_aligned_le` (roots 2118, 2121); `layerDist_triangle` (root 2107).

## What it proves

1. `one_le_sqrt_lieDim`, `headSourceConst_mono`.
2. `frame_moves_of_three_coarse_fields_sharp`: THE MOVES BETWEEN THE FRAMES OF THREE COARSE
   FIELDS. For a group with `SharpChartConvexity` and the law of the radius, a punctured ring
   group with a clean collar at a background `W`, three coarse fields `V`, `Vp`, `Vm`
   aligned with it, `Vp` and `Vm` agreeing with `V` off the innermost shell distance, and
   the points `x0`, `xp`, `xm` from which their classical chains grow: there are points
   `dp`, `dm` of the chart of the background moved to `x0` with
   `movedBg (movedBg W x0) dp = movedBg W xp`, `movedBg (movedBg W x0) dm = movedBg W xm`;
   on the `m`-th shell from the inside
   `layerDist dp 0 ≤ c_p / (κ₂ r ^ m)`, `layerDist dm 0 ≤ c_m / (κ₂ r ^ m)` and
   `layerNorm (dp + dm) ≤ (γ + C₃ (Bh / 2) ^ 2 (r ^ 2 + 2) r / (r - 1)) / (κ₂ r ^ m)`, with
   `c_p`, `c_m` the constants `innerCoarseCrossConst a_ker V Vp`, `… V Vm`,
   `κ₂ = κ₀ / 2 - ℓ₁ (r - r⁻¹)`, `Bh = (c_p + c_m) / κ₂`, `γ = headSourceConst` at `Bh`,
   `C₃ = classicalThirdConst a_ker`, `r > 1`.
3. `exists_frame_points_of_family_sharp`: at an exact frame of a coarse field `V`, every
   family `Vc` of coarse fields aligned with the background that agree with `V` off the
   innermost shell distance has a family `X` of points of the chain from which the classical
   chains at `Vc s` grow, with `layerDist (X s) 0 ≤ c (V, Vc s) / (κ₂ r ^ m)` on the `m`-th
   shell.

## The field it works towards

The moves of the frames in the local data of a step, `LocalStepData` of root 2164: for a
curve `Vc` of coarse fields with the points `X s` of statement 3 and the backgrounds
`Bg s = movedBg W (X s)`, statement 2 at `x0 = X s`, `xp = X (s + τ)`, `xm = X (s - τ)` gives
the frames at `s ± τ` as the frame at `s` moved by `dp`, `dm`, of the first order in the
step on every shell (`c_p`, `c_m` are `15 |a_ker|` times the distances of the coarse matrices
on the innermost links), and their sum of the second order: `γ` is `120` times the second
difference of the coarse matrices plus `7200 sqrt m Bh` times their first difference, and
`C₃ (Bh / 2) ^ 2` is of the second order. They are the gauges `a` and `a2` of the bounds of
the plaquette terms (root 2173) and of the link actions (root 2178) over two and three
frames. Through root 2164 the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## The constant at the values its hypotheses force

At SU(2), `a_ker = 1`, `ℓ₁ (r - r⁻¹) = κ₀ / 4`: `κ₂ = 1 / (64 * 10 ^ 8)`, `c / κ₂` is
`9.6 * 10 ^ 10` times the distance of the coarse matrices; with coarse fields
`V exp (± τ X)` on one link, `Bh` is about `1.9 * 10 ^ 11 τ |X|` and the bound of the sum
`dp + dm` is of the order `(10 ^ 25 (r ^ 2 + 2) r / (r - 1)) Bh ^ 2 / κ₂`: a number of the
group and of `a_ker` times `τ ^ 2 / r ^ m`, with no number of shells and no coupling.

## Domain of the theorems

Groups with `SharpChartConvexity` and the law of the radius (SU(2) has both); punctured ring
groups of `n + 2` shells with a clean collar; `0 < a_ker ≤ 1`; `r > 1` in statement 2.
-/

set_option autoImplicit false

namespace Aperanton.MovesBetweenTheFramesOfThreeCoarseFieldsAndTheirSecondDifference4D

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

open Aperanton.FramesOfTwoCoarseFieldsAsMovesOfOneAnotherByTheClassicalPointsOfTheirCharts4D
open Aperanton.SecondDifferenceOfTheClassicalFramesOfACleanRingGroupAtThreeCoarseFields4D
open Aperanton.ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. Two small statements -/

/-- The root of the dimension of the Lie algebra is at least one. -/
theorem one_le_sqrt_lieDim (L : IsCompactConnectedSimpleLieGroup G) :
    1 ≤ Real.sqrt (blockFibreLieDim L : ℝ) := by
  have h := lieDim_pos L
  have h1 : Real.sqrt 1 ≤ Real.sqrt (blockFibreLieDim L : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_of_lt h)
  rwa [Real.sqrt_one] at h1

/-- The constant of the head source grows with the length on the head. -/
theorem headSourceConst_mono (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    (a_ker : ℝ) (S : Finset (Link4D Nc)) (V Vp Vm : Link4D Nc → G) {Hs Hs' : ℝ}
    (h : Hs ≤ Hs') :
    headSourceConst L a_ker S V Vp Vm Hs ≤ headSourceConst L a_ker S V Vp Vm Hs' := by
  unfold headSourceConst
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ ?_)
    (mul_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (traceNorm_nonneg _) (by positivity)))
      (Real.sqrt_nonneg _))
  gcongr

/-! ## Section 2. The moves between the frames of three coarse fields -/

/-- **THE MOVES BETWEEN THE FRAMES OF THREE COARSE FIELDS, AND THEIR SECOND DIFFERENCE.** Under
    the law of the radius there is `r_0 > 0`, `r_0 ≤ 1 / 4032`, such that: for a punctured
    ring group with a clean collar, three coarse fields `V`, `Vp`, `Vm` aligned with the
    background, `Vp` and `Vm` agreeing with `V` off the innermost shell distance, and three
    points `x0`, `xp`, `xm` with coordinates of size at most `r'` from which the centred
    classical parts of the chain at `V`, `Vp`, `Vm` grow like `κ₀ / 4` times the square of
    the distance: there are two points `dp`, `dm` of the chart of the background moved to
    `x0` such that that background moved to `dp` is the background moved to `xp`, moved to
    `dm` it is the background moved to `xm`; on the `m`-th shell from the inside `dp` and
    `dm` are at most `innerCoarseCrossConst / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`, and THEIR SUM IS
    AT MOST `(γ + C₃ (Bh / 2) ^ 2 (r ^ 2 + 2) r / (r - 1)) / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`,
    `Bh` the sum of the two constants over `κ₀ / 2 - ℓ₁ (r - r⁻¹)`, `γ = headSourceConst` at
    `Bh`, `C₃ = classicalThirdConst`. -/
theorem frame_moves_of_three_coarse_fields_sharp (L : IsCompactConnectedSimpleLieGroup G)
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
        (V Vp Vm : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 →
        0 ≤ r' → r' < r_sf → 0 < r_s → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * (2 * r_s) ≤ radBall L.repDim / 24 →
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
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (Vp ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (Vm ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → Vp ℓ = V ℓ) →
        (∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → Vm ℓ = V ℓ) →
        ∀ x0 xp xm : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, |x0 i| ≤ r') → (∀ i, |xp i| ≤ r') → (∀ i, |xm i| ≤ r') →
          (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V x0 +
                a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - x0 i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) →
          (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vp xp +
                a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - xp i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vp z) →
          (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vm xm +
                a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - xm i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vm z) →
          ∀ r : ℝ, 1 < r →
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2 →
            innerCoarseCrossConst L z₀ r_in a_ker V Vp /
                (a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) ≤ r' →
            innerCoarseCrossConst L z₀ r_in a_ker V Vm /
                (a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) ≤ r' →
            ∃ dp dm : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
              movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
                  (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                    (fun i ↦ x0 (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out
                  (fun i ↦ dp (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) =
                movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                  (fun i ↦ xp (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) ∧
              movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
                  (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                    (fun i ↦ x0 (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out
                  (fun i ↦ dm (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) =
                movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                  (fun i ↦ xm (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) ∧
              (∀ m ≤ n + 1,
                layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                    (n + 1 - m) dp 0 ≤
                  innerCoarseCrossConst L z₀ r_in a_ker V Vp /
                    ((a_ker / (16 * 10 ^ 8) / 2 -
                      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
              (∀ m ≤ n + 1,
                layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                    (n + 1 - m) dm 0 ≤
                  innerCoarseCrossConst L z₀ r_in a_ker V Vm /
                    ((a_ker / (16 * 10 ^ 8) / 2 -
                      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
              (∀ m ≤ n + 1,
                layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                    (n + 1 - m) (fun i ↦ dp i + dm i) ≤
                  (headSourceConst L a_ker
                      (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) V Vp Vm
                      ((innerCoarseCrossConst L z₀ r_in a_ker V Vp +
                          innerCoarseCrossConst L z₀ r_in a_ker V Vm) /
                        (a_ker / (16 * 10 ^ 8) / 2 -
                          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹))) +
                    classicalThirdConst L a_ker *
                      ((innerCoarseCrossConst L z₀ r_in a_ker V Vp +
                          innerCoarseCrossConst L z₀ r_in a_ker V Vm) /
                        (a_ker / (16 * 10 ^ 8) / 2 -
                          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) / 2) ^ 2 *
                      (r ^ 2 + 2) * (r / (r - 1))) /
                    ((a_ker / (16 * 10 ^ 8) / 2 -
                      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
              (∀ i, |dp i| ≤ innerCoarseCrossConst L z₀ r_in a_ker V Vp /
                (a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹))) ∧
              (∀ i, |dm i| ≤ innerCoarseCrossConst L z₀ r_in a_ker V Vm /
                (a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹))) := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hA⟩ := frames_of_two_coarse_fields_sharp L hS hlaw
  obtain ⟨r_b, hrb_pos, -, -, hB⟩ := classicalFrameSecondDifferenceSharp_of_radiusLaw L hS hlaw
  refine ⟨min r_a r_b, lt_min hra_pos hrb_pos, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_s r_plaq r_align W_bg W_out V Vp Vm
    ha_pos ha_max hr'0 hr'lt hrs_pos hrplaq hralign hrm_sf hrm_s hsmall h6sf h6s hr_cap'
    hcollar_cap' hplaq_col halign halignp halignm hVp hVm x0 xp xm hx0 hxp hxm hg0 hgp hgm
    r hr hδ hiccp hiccm
  have hsq0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) := Real.sqrt_nonneg _
  have hsq1 : 1 ≤ Real.sqrt (blockFibreLieDim L : ℝ) := one_le_sqrt_lieDim L
  have hmr0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r' := mul_nonneg hsq0 hr'0
  have hr'm : r' ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r' := le_mul_of_one_le_left hr'0 hsq1
  have hgap : 0 < a_ker / (16 * 10 ^ 8) / 2 -
      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) := by linarith
  have hr'10 : Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤ 1 / 10 := by
    have h1 : Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf := mul_le_mul_of_nonneg_left hr'lt.le hsq0
    have h2 := hrm_sf.trans ((min_le_left _ _).trans hra_le)
    linarith
  obtain ⟨dp, -, hzero, hgdp, hlayp, hdps, hmovp⟩ := hA hNf z₀ r_in n H W_bg W_out V Vp ha_pos
    ha_max hr'0 hr'lt hrs_pos hrplaq hralign (hrm_sf.trans (min_le_left _ _))
    (hrm_s.trans (min_le_left _ _)) h6sf h6s hr_cap' hcollar_cap' hplaq_col halign halignp hVp
    x0 xp hx0 hxp hg0 hgp r hr.le hδ hiccp
  obtain ⟨dm, -, -, hgdm, hlaym, hdms, hmovm⟩ := hA hNf z₀ r_in n H W_bg W_out V Vm ha_pos
    ha_max hr'0 hr'lt hrs_pos hrplaq hralign (hrm_sf.trans (min_le_left _ _))
    (hrm_s.trans (min_le_left _ _)) h6sf h6s hr_cap' hcollar_cap' hplaq_col halign halignm hVm
    x0 xm hx0 hxm hg0 hgm r hr.le hδ hiccm
  have hdp' : ∀ i, |dp i| ≤ r' := fun i ↦ (hdps i).trans hiccp
  have hdm' : ∀ i, |dm i| ≤ r' := fun i ↦ (hdms i).trans hiccm
  have hxbox : ∀ i, (fun i ↦ x0 (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) i ∈
      Set.Icc (-r') r' := fun i ↦ abs_le.mp (hx0 _)
  have hmain := hB hNf z₀ r_in n H
    (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
      (fun i ↦ x0 (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out V Vp Vm
    ha_pos ha_max hrs_pos (add_nonneg hrplaq (mul_nonneg (by norm_num) hmr0))
    (add_nonneg hralign (mul_nonneg (by norm_num) hmr0)) (hrm_s.trans (min_le_right _ _))
    hsmall hr_cap' hcollar_cap'
    (fun p hp ↦ movedBg_plaquette_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
      hr'0 hr'10 _ hxbox p (hplaq_col p hp))
    (fun ℓ hℓ η hη σ ↦ movedBg_aligned_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg
      W_out hr'0 hr'10 _ hxbox ℓ η σ (carrierOnto L (V ℓ)) (halign ℓ hℓ η hη σ))
    hVp hVm hr'0
    (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ) dp dm
    (fun i ↦ by
      rw [Pi.zero_apply]
      exact ⟨by linarith, by linarith⟩)
    (fun i ↦ ⟨by linarith [(abs_le.mp (hdp' i)).1], by linarith [(abs_le.mp (hdp' i)).2]⟩)
    (fun i ↦ ⟨by linarith [(abs_le.mp (hdm' i)).1], by linarith [(abs_le.mp (hdm' i)).2]⟩)
    (fun i ↦ by
      rw [abs_le]
      have h1 := abs_le.mp (hdp' i)
      have h2 := abs_le.mp (hdm' i)
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    hzero hgdp hgdm r hr.le hδ
  have hBh : ∀ j ≤ n + 1,
      layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1 - j)
          dp dm ≤
        (innerCoarseCrossConst L z₀ r_in a_ker V Vp +
            innerCoarseCrossConst L z₀ r_in a_ker V Vm) /
          (a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) /
          r ^ j := by
    intro j hj
    have h1 := layerDist_triangle
      (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1 - j) dp 0 dm
    have h2 := hlayp j hj
    have h3 := hlaym j hj
    rw [layerDist_comm] at h3
    have hrj : 0 < r ^ j := pow_pos (by linarith) j
    have e : ∀ A B g q : ℝ, A / (g * q) + B / (g * q) = (A + B) / g / q := by
      intro A B g q
      rw [div_div, add_div]
    have e' := e (innerCoarseCrossConst L z₀ r_in a_ker V Vp)
      (innerCoarseCrossConst L z₀ r_in a_ker V Vm)
      (a_ker / (16 * 10 ^ 8) / 2 - annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) (r ^ j)
    linarith
  have hcl := secondDiff_closed_of_first n hr (classicalThirdConst_nonneg L a_ker)
    (headSourceConst_nonneg L a_ker
      (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) V Vp Vm
      (layerDist_nonneg
        (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1) dp dm))
    hgap (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ) dp dm
    hBh hmain
  have hHs := hBh 0 (Nat.zero_le _)
  rw [Nat.sub_zero, pow_zero, div_one] at hHs
  have hγ := headSourceConst_mono L a_ker
    (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) V Vp Vm hHs
  have efun : (fun i ↦ dp i + dm i -
      2 * (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ) i) =
      fun i ↦ dp i + dm i := by
    funext i
    rw [Pi.zero_apply, mul_zero, sub_zero]
  refine ⟨dp, dm, hmovp, hmovm, hlayp, hlaym, fun m hm ↦ ?_, hdps, hdms⟩
  have h := hcl m hm
  rw [efun] at h
  refine h.trans (div_le_div_of_nonneg_right (by linarith)
    (mul_nonneg hgap.le (pow_nonneg (by linarith) m)))

/-! ## Section 3. The points of the frames of a family of coarse fields -/

/-- **THE POINTS OF THE FRAMES OF A FAMILY OF COARSE FIELDS.** Under the law of the radius there
    is `r_0 > 0`, `r_0 ≤ 1 / 4032`, such that: at an exact frame of a coarse field `V` (zero
    a point from which the centred classical part of the chain at `V` grows), for every
    family `Vc` of coarse fields aligned with the background that agree with `V` off the
    innermost shell distance, with
    `innerCoarseCrossConst a_ker V (Vc s) / (κ₀ / 2 - ℓ₁ (r - r⁻¹))`
    at most `r'`: there is a family `X` of points of the chain, with coordinates of size at
    most `r'`, such that the classical part at `Vc s` grows from `X s` like `κ₀ / 4` times the
    square of the distance on the box, and
    `layerDist (n + 1 - m) (X s) 0 ≤
      innerCoarseCrossConst a_ker V (Vc s) / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`. -/
theorem exists_frame_points_of_family_sharp (L : IsCompactConnectedSimpleLieGroup G)
    (hS : SharpChartConvexity L) (hlaw : RadiusNormaliserLaw L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 4032 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker r_sf r' r_plaq r_align : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (V : Link4D Nc → G) {ι : Type*} (Vc : ι → Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 →
        0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          a_ker / 10 ^ 18 →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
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
                carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ s : ι, ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (Vc s ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ s : ι, ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → Vc s ℓ = V ℓ) →
        (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V 0 +
              a_ker / (16 * 10 ^ 8) / 4 *
                ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                  (n + 1)) → ℝ) i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) →
        ∀ r : ℝ, 1 ≤ r →
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2 →
          (∀ s : ι, innerCoarseCrossConst L z₀ r_in a_ker V (Vc s) /
            (a_ker / (16 * 10 ^ 8) / 2 -
              annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) ≤ r') →
          ∃ X : ι → Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            ∀ s : ι,
              (∀ i, |X s i| ≤ r') ∧
              (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
                (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
                classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) (X s) +
                    a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - X s i) ^ 2 ≤
                  classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out (Vc s) z) ∧
              ∀ m ≤ n + 1,
                layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                    (n + 1 - m) (X s) 0 ≤
                  innerCoarseCrossConst L z₀ r_in a_ker V (Vc s) /
                    ((a_ker / (16 * 10 ^ 8) / 2 -
                      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hpoint⟩ := stencil_point_at_exactFrame_sharp L hS hlaw
  refine ⟨r_a, hra_pos, hra_lt, hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_plaq r_align W_bg W_out V ι Vc
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign halignc
    hVc hzero r hr hδ hicc
  choose X hX using fun s : ι ↦ hpoint hNf z₀ r_in n H W_bg W_out V (Vc s) ha_pos ha_max
    hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign (halignc s) (hVc s)
    hzero r hr hδ
  refine ⟨X, fun s ↦ ?_⟩
  obtain ⟨-, hgrow, hlay, hcoord⟩ := hX s
  exact ⟨fun i ↦ (hcoord i).trans (hicc s), hgrow, hlay⟩

end

end Aperanton.MovesBetweenTheFramesOfThreeCoarseFieldsAndTheirSecondDifference4D
