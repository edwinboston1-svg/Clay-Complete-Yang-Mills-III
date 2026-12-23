/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.HeadSourceOfTheSecondDifferenceOfTheClassicalFramesAtThreeCoarseFields4D
/-!
# The second difference of the classical frames of a clean ring group at three coarse fields

Namespace
`Aperanton.SecondDifferenceOfTheClassicalFramesOfACleanRingGroupAtThreeCoarseFields4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`second_difference_of_chain_growth_points` (root 2162); `classicalChain_mixedThird_on_box`,
`classicalThirdConst` (root 2171); `ClassicalChainCouplingsSharp`,
`classicalChainCouplingsSharp_of_radiusLaw`, `classicalChain_sub_setLayer_revLay` (root 2174);
`classicalChain_head_source`, `headSourceConst` (root 2176); `layerCrossOn_revLay`,
`chain_rows_le`, `revLay` (root 2102); `geom_weight_sq_sub`, `geom_weight_gap_nonneg`
(root 2091); `layerNorm` (root 2088); `SharpChartConvexity` (root 2132),
`RadiusNormaliserLaw` (root 2115).

## What it proves

1. `ClassicalFrameSecondDifferenceSharp L`: there is `r_0 > 0`, at most `1 / 4032`, such that
   for every punctured ring group of `n + 2` shells with a clean collar, a coarse field `V`
   aligned with the background, two coarse fields `Vp`, `Vm` that agree with `V` off the
   innermost shell distance, and three points `x0`, `xp`, `xm` of the box of the chain shrunk
   by `ρ ≥ |(xp - xm) / 2|` from which the classical chains at `V`, `Vp`, `Vm` grow like
   `κ₀ / 4` times the square of the distance (`κ₀ = a_ker / (16 * 10 ^ 8)`): for every `r ≥ 1`
   with `ℓ₁ (r - r⁻¹) < κ₀ / 2` and every `m ≤ n + 1`, the length of `xp + xm - 2 x0` on the
   `m`-th shell from the inside is at most the root of the sum over the shells `j` of the
   squares of `r ^ j (classicalThirdConst (η (j - 1) ^ 2 + η j ^ 2 + η (j + 1) ^ 2) +
   (γ at j = 0))`, divided by `(κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m`; `η j` the length of
   `(xp - xm) / 2` on the `j`-th shell from the inside, `γ = headSourceConst`.
   `classicalFrameSecondDifferenceSharp_of_radiusLaw`: it holds for a group with
   `SharpChartConvexity` and the law of the radius. `su2_classicalFrameSecondDifferenceSharp`:
   it holds for SU(2).
2. `sum_sq_le_sq_sum_of_nonneg`, `sqrt_sum_sq_le_sum_of_nonneg`, `sum_inv_pow_le`,
   `sqrt_sum_weighted_sources_le`: for `r > 1` and numbers `0 ≤ q j ≤ B ^ 2 / r ^ (2 j)`, the
   root of the sum over `j < N` of the squares of
   `r ^ j (C₃ (q (j - 1) + q j + q (j + 1)) + (γ at j = 0))` is at most
   `γ + C₃ B ^ 2 (r ^ 2 + 2) r / (r - 1)`, with no `N` in it.
3. `layerSq_half_sub`, `secondDiff_closed_of_first`: if on the `j`-th layer from the head the
   distance of `xp` and `xm` is at most `Bh / r ^ j` (`r > 1`) and the second difference obeys
   the bound of statement 1 with the numbers `C₃`, `γ` and the denominator `κ₂ r ^ m`, then
   its length on the `m`-th layer from the head is at most
   `(γ + C₃ (Bh / 2) ^ 2 (r ^ 2 + 2) r / (r - 1)) / (κ₂ r ^ m)`.

## The field it works towards

The second differences of the frames of three coarse fields: the changes of the chart
potential between the frames at `s - τ`, `s`, `s + τ` of a curve of coarse fields in the data
`LocalStepData` of a step (root 2164; the sums `u+ + u- = τ u2` and `δ+ + δ- = τ φ2`), and
through `abs_meanSecondDiff3_le_of_localStepData` the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066). With the first
differences of root 2149 (`Bh` of the first order in the step) and coarse fields whose second
difference is of the second order in the step, statement 3 is a bound of the second order in
the step on every shell, with the factor `r ^ (-m)` and a constant that holds no number of
shells and no coupling.

## The constant at the values its hypotheses force

At SU(2) (`d = 2`, `m = 3`): `classicalThirdConst` is about
`1.3 * 10 ^ 8 + 2.9 * 10 ^ 15 |a_ker|` (root 2171) and `κ₀ / 2 = a_ker / (32 * 10 ^ 8)`, so at
`a_ker = 1` and `r` with `ℓ₁ (r - r⁻¹) = κ₀ / 4` the number in front of `(Bh / 2) ^ 2` in
statement 3 is of the order `10 ^ 25 (r ^ 2 + 2) r / (r - 1)`; `r - 1` is of the order
`κ₀ / ℓ₁`, a number of the group and of `a_ker`. The bound is below the first differences
themselves where they are below the reciprocal of that number.

## Domain of the theorems

1: groups with `SharpChartConvexity` and the law of the radius (SU(2) has both); punctured
ring groups of `n + 2` shells with a clean collar; `0 < a_ker ≤ 1`; boxes with
`sqrt m (2 r_sf) ≤ radBall d / 24`. 2: real numbers. 3: flat chains of every layer dimension.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceOfTheClassicalFramesOfACleanRingGroupAtThreeCoarseFields4D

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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The second difference of the classical frames at three coarse fields -/

/-- **THE STATEMENT ON THE SECOND DIFFERENCE OF THE CLASSICAL FRAMES OF A CLEAN RING GROUP AT
    THREE COARSE FIELDS.** There is `r_0 > 0`, at most `1 / 4032`, such that for every punctured
    ring group of `n + 2` shells with a clean collar, a coarse field `V` aligned with the
    background and two coarse fields `Vp`, `Vm` that agree with `V` off the innermost shell
    distance: for three points `x0`, `xp`, `xm` of the box of the chain shrunk by `ρ`, with
    `|(xp - xm) / 2| ≤ ρ`, from which the classical chains at `V`, `Vp`, `Vm` grow like
    `κ₀ / 4` times the square of the distance (`κ₀ = a_ker / (16 * 10 ^ 8)`), and every `r ≥ 1`
    with `ℓ₁ (r - r⁻¹) < κ₀ / 2` (`ℓ₁ = annulusCleanCrossConst a_ker 1`): on the `m`-th shell
    from the inside the second difference `xp + xm - 2 x0` has the length at most the root of
    the sum over the shells `j` of the squares of `r ^ j` times
    `classicalThirdConst (η (j - 1) ^ 2 + η j ^ 2 + η (j + 1) ^ 2) + (γ at j = 0)`, divided by
    `(κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m`; `η j` is the length of `(xp - xm) / 2` on the `j`-th shell
    from the inside and `γ = headSourceConst`. -/
def ClassicalFrameSecondDifferenceSharp (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∃ r_0 : ℝ, 0 < r_0 ∧
    r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
    r_0 ≤ 1 / 4032 ∧
    ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
      (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
      {a_ker r_sf r_plaq r_align ρ : ℝ}
      (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
      (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
      (V Vp Vm : Link4D Nc → G),
      0 < a_ker →
      a_ker ≤ 1 →
      0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
      Real.sqrt (blockFibreLieDim L : ℝ) * (2 * r_sf) ≤ radBall L.repDim / 24 →
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
        a_ker / 10 ^ 18 →
      2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
        cleanCollarPathRadius L →
      (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 (puncturedAnnulus4D z₀ r_in (n + 1) H) →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L
              (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) p).1.1 - 1) ≤
            2 * r_plaq) →
      (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L
                (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
      (∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → Vp ℓ = V ℓ) →
      (∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → Vm ℓ = V ℓ) →
      0 ≤ ρ →
      ∀ x0 xp xm : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
        (∀ i, x0 i ∈ Set.Icc (-r_sf + ρ) (r_sf - ρ)) →
        (∀ i, xp i ∈ Set.Icc (-r_sf + ρ) (r_sf - ρ)) →
        (∀ i, xm i ∈ Set.Icc (-r_sf + ρ) (r_sf - ρ)) →
        (∀ i, |(xp i - xm i) / 2| ≤ ρ) →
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
        ∀ r : ℝ, 1 ≤ r →
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2 →
          ∀ m ≤ n + 1,
            layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                (n + 1 - m) (fun i ↦ xp i + xm i - 2 * x0 i) ≤
              Real.sqrt (∑ j ∈ Finset.range (n + 1 + 1),
                (r ^ j * (classicalThirdConst L a_ker *
                    (layerSq (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                        (n + 1)) (n + 1)) (j - 1) (fun i ↦ (xp i - xm i) / 2) 0 +
                      layerSq (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                        (n + 1)) (n + 1)) j (fun i ↦ (xp i - xm i) / 2) 0 +
                      layerSq (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                        (n + 1)) (n + 1)) (j + 1) (fun i ↦ (xp i - xm i) / 2) 0) +
                  if j = 0 then headSourceConst L a_ker
                    (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) V Vp Vm
                    (layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                      (n + 1) xp xm) else 0)) ^ 2) /
                ((a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)

/-- **UNDER THE LAW OF THE RADIUS THE STATEMENT ON THE SECOND DIFFERENCE OF THE CLASSICAL FRAMES
    HOLDS.** -/
theorem classicalFrameSecondDifferenceSharp_of_radiusLaw
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L)
    (hlaw : RadiusNormaliserLaw L) : ClassicalFrameSecondDifferenceSharp L := by
  obtain ⟨r_c, hrc_pos, hrc_lt, hrc_le, hcc⟩ :=
    classicalChainCouplingsSharp_of_radiusLaw L hS hlaw
  refine ⟨r_c, hrc_pos, hrc_lt, hrc_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r_plaq r_align ρ W_bg W_out V Vp Vm
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hsmall hr_cap hcollar_cap hplaq_col halign
    hVp hVm hρ x0 xp xm hx0 hxp hxm hh hg0 hgp hgm r hr hδ m hm
  have hd2 : (2 : ℝ) ≤ (L.repDim : ℝ) := by exact_mod_cast L.hrepDim
  have hral4 : r_align ≤ 1 / 4 := by
    have h1 : a_ker / 10 ^ 18 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      exact ha_max.trans (by norm_num)
    have h2 : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hrsf_pos.le
    linarith
  have hbg : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
      1 ≤ pathPairMean (matrixPlaq L)
        (nonTreeBgToGroupField L
          (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ := by
    intro ℓ hℓ
    have h := pathPairMean_ge_of_aligned L
      (nonTreeBgToGroupField L
        (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ
      (carrierOnto L (V ℓ)) (halign ℓ hℓ)
    have hr2 : r_align ^ 2 ≤ 1 / 16 := by
      nlinarith [mul_nonneg hralign (sub_nonneg.mpr hral4)]
    linarith
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hℓ₁ : 0 ≤ annulusCleanCrossConst L a_ker 1 := by
    unfold annulusCleanCrossConst
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) zero_le_one)
      (mul_nonneg (mul_nonneg (by norm_num) (cleanStapledKerCrossConst_pos L).le) ha_pos.le)
  have hlayK : ∀ i, flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) i ≤ n + 1 :=
    flatLay_le (n + 1)
  have hlt : ∀ i, revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
      (n + 1) i < n + 1 + 1 := fun i ↦ by
    change n + 1 - flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) i < n + 1 + 1
    omega
  have hF := layerCrossOn_revLay
    (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) hlayK
    (chainCoupling_nonneg hℓ₁)
    (hcc hNf z₀ r_in n H W_bg W_out V ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hr_cap
      hcollar_cap hplaq_col halign)
  have hfar : ∀ k j, k < n + 1 + 1 → j < n + 1 + 1 → ¬(j + 1 = k ∨ j = k ∨ j = k + 1) →
      chainCoupling (annulusCleanCrossConst L a_ker 1) (n + 1 - k) (n + 1 - j) = 0 := by
    intro k j hk hj hne
    unfold chainCoupling
    exact ite_eq_right (by omega)
  have hsub : ∀ y : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
      (∀ i, y i ∈ Set.Icc (-r_sf + ρ) (r_sf - ρ)) → ∀ i, |y i| ≤ r_sf := fun y hy i ↦
    abs_le.mpr ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
  have hsmall3 : Real.sqrt (blockFibreLieDim L : ℝ) * (3 * r_sf) ≤ 1 / 240 := by
    have h42 := radBall_le L.hrepDim
    linarith
  have hmain := (second_difference_of_chain_growth_points
    (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1)) hlt
    (E0 := classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V)
    (gp := fun z ↦ classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vp z -
      classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z)
    (gm := fun z ↦ classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vm z -
      classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z)
    (C₃ := classicalThirdConst L a_ker)
    (γ := headSourceConst L a_ker
      (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) V Vp Vm
      (layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1)
        xp xm))
    (κ := a_ker / (16 * 10 ^ 8)) (a := -r_sf) (b := r_sf) (ρ := ρ) (x0 := x0) (xp := xp)
    (xm := xm) hF (fun k j ↦ chainCoupling_nonneg hℓ₁ (n + 1 - k) (n + 1 - j)) hfar
    (classicalThirdConst_nonneg L a_ker)
    (headSourceConst_nonneg L a_ker _ V Vp Vm (layerDist_nonneg _ _ _ _)) hρ
    (classicalChain_mixedThird_on_box L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V hbg
      hrsf_pos.le hsmall)
    (fun k hk z v ↦ classicalChain_sub_setLayer_revLay L hNf z₀ r_in n H a_ker W_bg W_out V Vp
      hVp hk z v)
    (fun k hk z v ↦ classicalChain_sub_setLayer_revLay L hNf z₀ r_in n H a_ker W_bg W_out V Vm
      hVm hk z v)
    hx0 hxp hxm hh hg0
    (fun z hz ↦ by
      have h := hgp z hz
      linarith)
    (fun z hz ↦ by
      have h := hgm z hz
      linarith)
    (classicalChain_head_source L hNf z₀ r_in n H a_ker W_bg W_out V Vp Vm hVp hVm
      hrsf_pos.le hsmall3 x0 xp xm (hsub x0 hx0) (hsub xp hxp) (hsub xm hxm))
    (w := fun j ↦ r ^ j) (s := fun k j ↦ r ^ (k - j) - r⁻¹ ^ (k - j))
    (δ := annulusCleanCrossConst L a_ker 1 * (r - r⁻¹))
    (fun j ↦ pow_pos hr0 j) (fun j ↦ pow_le_pow_right₀ hr (Nat.le_succ j))
    (fun k j ↦ geom_weight_gap_nonneg hr (k - j))
    (fun k j hjk ↦ le_of_eq (geom_weight_sq_sub hr0 hjk))
    (fun k hk ↦ chain_rows_le hℓ₁ hr (n + 1) hk) hδ).2
  have h1 := hmain m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have e : layerNorm (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
        (n + 1)) m (fun i ↦ xp i + xm i - 2 * x0 i) =
      layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1 - m)
        (fun i ↦ xp i + xm i - 2 * x0 i) := by
    unfold layerNorm
    exact layerDist_revLay _ hlayK hm _ _
  rw [e] at h1
  exact h1

/-- **SU(2): THE SECOND DIFFERENCE OF THE CLASSICAL FRAMES AT THREE COARSE FIELDS.** -/
theorem su2_classicalFrameSecondDifferenceSharp :
    ClassicalFrameSecondDifferenceSharp su2IsCompactConnectedSimpleLieGroup :=
  classicalFrameSecondDifferenceSharp_of_radiusLaw su2IsCompactConnectedSimpleLieGroup
    su2_sharpChartConvexity su2_radiusNormaliserLaw

/-! ## Section 2. The sources in closed form under first differences that decay with the shell -/

/-- The sum of the squares of numbers that are not negative is at most the square of their
    sum. -/
theorem sum_sq_le_sq_sum_of_nonneg {α : Type*} (s : Finset α) (x : α → ℝ)
    (hx : ∀ k ∈ s, 0 ≤ x k) : ∑ k ∈ s, x k ^ 2 ≤ (∑ k ∈ s, x k) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have ha : 0 ≤ x a := hx a (Finset.mem_cons_self a t)
    have ht : ∀ k ∈ t, 0 ≤ x k := fun k hk ↦ hx k (Finset.mem_cons_of_mem hk)
    have hsum : 0 ≤ ∑ k ∈ t, x k := Finset.sum_nonneg ht
    have hih := ih ht
    nlinarith [mul_nonneg ha hsum]

/-- The root of the sum of the squares of numbers that are not negative is at most their
    sum. -/
theorem sqrt_sum_sq_le_sum_of_nonneg {α : Type*} (s : Finset α) (x : α → ℝ)
    (hx : ∀ k ∈ s, 0 ≤ x k) : Real.sqrt (∑ k ∈ s, x k ^ 2) ≤ ∑ k ∈ s, x k := by
  rw [Real.sqrt_le_iff]
  exact ⟨Finset.sum_nonneg hx, sum_sq_le_sq_sum_of_nonneg s x hx⟩

/-- A geometric sum of the ratio `r⁻¹`, `r > 1`, is at most `r / (r - 1)`. -/
theorem sum_inv_pow_le {r : ℝ} (hr : 1 < r) (N : ℕ) :
    ∑ j ∈ Finset.range N, (r ^ j)⁻¹ ≤ r / (r - 1) := by
  have hr0 : 0 < r := by linarith
  have hx0 : 0 ≤ r⁻¹ := (inv_pos.mpr hr0).le
  have e : ∑ j ∈ Finset.range N, (r ^ j)⁻¹ = ∑ j ∈ Finset.range N, r⁻¹ ^ j :=
    Finset.sum_congr rfl fun j _ ↦ (inv_pow r j).symm
  have h := geom_sum_mul_neg r⁻¹ N
  have hS : (∑ j ∈ Finset.range N, r⁻¹ ^ j) * (1 - r⁻¹) ≤ 1 := by
    rw [h]
    linarith [pow_nonneg hx0 N]
  have e2 : (1 - r⁻¹) * r = r - 1 := by
    rw [sub_mul, one_mul, inv_mul_cancel₀ hr0.ne']
  rw [e, le_div_iff₀ (by linarith)]
  calc (∑ j ∈ Finset.range N, r⁻¹ ^ j) * (r - 1) =
        (∑ j ∈ Finset.range N, r⁻¹ ^ j) * (1 - r⁻¹) * r := by rw [mul_assoc, e2]
    _ ≤ 1 * r := mul_le_mul_of_nonneg_right hS hr0.le
    _ = r := one_mul r

/-- **THE WEIGHTED SOURCES UNDER FIRST DIFFERENCES THAT DECAY WITH THE SHELL.** For `r > 1` and
    numbers `q j ≥ 0` with `q j ≤ B ^ 2 / r ^ (2 j)`: the root of the sum over `j < N` of the
    squares of `r ^ j (C₃ (q (j - 1) + q j + q (j + 1)) + (γ at j = 0))` is at most
    `γ + C₃ B ^ 2 (r ^ 2 + 2) r / (r - 1)`, a number that holds no `N`. -/
theorem sqrt_sum_weighted_sources_le {N : ℕ} {r C₃ γ B : ℝ} (hr : 1 < r) (hC₃ : 0 ≤ C₃)
    (hγ : 0 ≤ γ) (q : ℕ → ℝ) (hq0 : ∀ j, 0 ≤ q j)
    (hq : ∀ j, q j ≤ B ^ 2 * (r ^ (2 * j))⁻¹) :
    Real.sqrt (∑ j ∈ Finset.range N,
        (r ^ j * (C₃ * (q (j - 1) + q j + q (j + 1)) + if j = 0 then γ else 0)) ^ 2) ≤
      γ + C₃ * B ^ 2 * (r ^ 2 + 2) * (r / (r - 1)) := by
  have hr0 : 0 < r := by linarith
  have hr1 : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ hr.le
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  have hterm : ∀ j : ℕ,
      r ^ j * (C₃ * (q (j - 1) + q j + q (j + 1)) + if j = 0 then γ else 0) ≤
        (if j = 0 then γ else 0) + C₃ * B ^ 2 * (r ^ 2 + 2) * (r ^ j)⁻¹ := by
    intro j
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      have q0 := hq 0
      have q1 := hq 1
      have hr2 : (r ^ (2 * 1))⁻¹ ≤ 1 := by
        rw [mul_one]
        exact inv_le_one_of_one_le₀ hr1
      have q1' : q 1 ≤ B ^ 2 := q1.trans (by
        calc B ^ 2 * (r ^ (2 * 1))⁻¹ ≤ B ^ 2 * 1 := mul_le_mul_of_nonneg_left hr2 hB2
          _ = B ^ 2 := mul_one _)
      simp only [Nat.zero_sub, mul_zero, pow_zero, inv_one, mul_one, one_mul, zero_add,
        ite_true] at q0 ⊢
      nlinarith [mul_nonneg hC₃ hB2, mul_nonneg hC₃ (sub_nonneg.mpr q0),
        mul_nonneg hC₃ (sub_nonneg.mpr q1'), mul_nonneg (mul_nonneg hC₃ hB2)
          (sub_nonneg.mpr hr1)]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hR : 0 < r ^ (k + 1) := pow_pos hr0 _
      have hne : ¬(k + 1 = 0) := by omega
      rw [ite_eq_right hne, add_zero, zero_add, Nat.add_sub_cancel]
      -- the three squares against `R ^ 2`, `R = r ^ (k + 1)`
      have e0 : r ^ (2 * k) * r ^ 2 = (r ^ (k + 1)) ^ 2 := by ring
      have e1 : r ^ (2 * (k + 1)) = (r ^ (k + 1)) ^ 2 := by ring
      have e2 : r ^ (2 * (k + 1 + 1)) = (r ^ (k + 1)) ^ 2 * r ^ 2 := by ring
      have a0 : q k * (r ^ (k + 1)) ^ 2 ≤ B ^ 2 * r ^ 2 := by
        have h := mul_le_mul_of_nonneg_right (hq k) (by positivity : 0 ≤ r ^ (2 * k) * r ^ 2)
        rw [← e0]
        calc q k * (r ^ (2 * k) * r ^ 2) ≤ B ^ 2 * (r ^ (2 * k))⁻¹ * (r ^ (2 * k) * r ^ 2) := h
          _ = B ^ 2 * r ^ 2 := by
            field_simp
      have a1 : q (k + 1) * (r ^ (k + 1)) ^ 2 ≤ B ^ 2 := by
        have h := mul_le_mul_of_nonneg_right (hq (k + 1))
          (by positivity : 0 ≤ r ^ (2 * (k + 1)))
        rw [← e1]
        calc q (k + 1) * r ^ (2 * (k + 1)) ≤
              B ^ 2 * (r ^ (2 * (k + 1)))⁻¹ * r ^ (2 * (k + 1)) := h
          _ = B ^ 2 := by
            field_simp
      have a2 : q (k + 1 + 1) * (r ^ (k + 1)) ^ 2 ≤ B ^ 2 := by
        have h := mul_le_mul_of_nonneg_right (hq (k + 1 + 1))
          (by positivity : 0 ≤ (r ^ (k + 1)) ^ 2)
        refine h.trans ?_
        rw [e2]
        have hpos2 : 0 < (r ^ (k + 1)) ^ 2 := by positivity
        have hinv : ((r ^ (k + 1)) ^ 2 * r ^ 2)⁻¹ * (r ^ (k + 1)) ^ 2 ≤ 1 := by
          rw [mul_inv, mul_comm ((r ^ (k + 1)) ^ 2)⁻¹, mul_assoc,
            inv_mul_cancel₀ hpos2.ne', mul_one]
          exact inv_le_one_of_one_le₀ hr1
        calc B ^ 2 * ((r ^ (k + 1)) ^ 2 * r ^ 2)⁻¹ * (r ^ (k + 1)) ^ 2 =
              B ^ 2 * (((r ^ (k + 1)) ^ 2 * r ^ 2)⁻¹ * (r ^ (k + 1)) ^ 2) := by ring
          _ ≤ B ^ 2 * 1 := mul_le_mul_of_nonneg_left hinv hB2
          _ = B ^ 2 := mul_one _
      refine le_of_mul_le_mul_right ?_ hR
      have e3 : C₃ * B ^ 2 * (r ^ 2 + 2) * (r ^ (k + 1))⁻¹ * r ^ (k + 1) =
          C₃ * B ^ 2 * (r ^ 2 + 2) := by
        rw [mul_assoc, inv_mul_cancel₀ hR.ne', mul_one]
      rw [e3]
      have e4 : r ^ (k + 1) * (C₃ * (q k + q (k + 1) + q (k + 1 + 1))) * r ^ (k + 1) =
          C₃ * (q k * (r ^ (k + 1)) ^ 2 + q (k + 1) * (r ^ (k + 1)) ^ 2 +
            q (k + 1 + 1) * (r ^ (k + 1)) ^ 2) := by ring
      rw [e4]
      have e5 : C₃ * B ^ 2 * (r ^ 2 + 2) = C₃ * (B ^ 2 * r ^ 2 + B ^ 2 + B ^ 2) := by ring
      rw [e5]
      exact mul_le_mul_of_nonneg_left (by linarith) hC₃
  have hnn : ∀ j ∈ Finset.range N,
      0 ≤ r ^ j * (C₃ * (q (j - 1) + q j + q (j + 1)) + if j = 0 then γ else 0) := by
    intro j _
    refine mul_nonneg (pow_nonneg hr0.le j) (add_nonneg (mul_nonneg hC₃
      (add_nonneg (add_nonneg (hq0 _) (hq0 _)) (hq0 _))) ?_)
    by_cases h : j = 0
    · rw [ite_eq_left h]
      exact hγ
    · rw [ite_eq_right h]
  refine (sqrt_sum_sq_le_sum_of_nonneg _ _ hnn).trans ?_
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ j ∈ Finset.range N, (if j = 0 then γ else 0) ≤ γ :=
    sum_ite_eq_le (Finset.range N) 0 hγ
  have h2 := sum_inv_pow_le hr N
  have hK : 0 ≤ C₃ * B ^ 2 * (r ^ 2 + 2) :=
    mul_nonneg (mul_nonneg hC₃ hB2) (by positivity)
  linarith [mul_le_mul_of_nonneg_left h2 hK]

/-! ## Section 3. The second difference of the frames in closed form -/

/-- The square of the length on a layer of half the difference of two vectors. -/
theorem layerSq_half_sub {ι : Type*} [Fintype ι] (lay : ι → ℕ) (k : ℕ) (xp xm : ι → ℝ) :
    layerSq lay k (fun i ↦ (xp i - xm i) / 2) 0 = layerSq lay k xp xm / 4 := by
  unfold layerSq
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : lay i = k
  · rw [ite_eq_left h, ite_eq_left h, Pi.zero_apply, sub_zero]
    ring
  · rw [ite_eq_right h, ite_eq_right h, zero_div]

/-- **THE SECOND DIFFERENCE OF THE FRAMES IN CLOSED FORM.** For a chain of the layers
    `0, …, n + 1`, `r > 1` and three points `x0`, `xp`, `xm`: if on the `j`-th layer from the
    head the distance of `xp` and `xm` is at most `Bh / r ^ j`, and the second difference
    `xp + xm - 2 x0` obeys the bound of `ClassicalFrameSecondDifferenceSharp` with the numbers
    `C₃`, `γ` and the denominator `κ₂ r ^ m`, then on the `m`-th layer from the head its length
    is at most `(γ + C₃ (Bh / 2) ^ 2 (r ^ 2 + 2) r / (r - 1)) / (κ₂ r ^ m)`: no number of
    layers in the bound. -/
theorem secondDiff_closed_of_first {D : ℕ → ℕ} (n : ℕ) {r C₃ γ κ₂ Bh : ℝ} (hr : 1 < r)
    (hC₃ : 0 ≤ C₃) (hγ : 0 ≤ γ) (hκ : 0 < κ₂) (x0 xp xm : Fin (flatDim D (n + 1)) → ℝ)
    (hB : ∀ j ≤ n + 1, layerDist (flatLay D (n + 1)) (n + 1 - j) xp xm ≤ Bh / r ^ j)
    (hmain : ∀ m ≤ n + 1,
      layerNorm (flatLay D (n + 1)) (n + 1 - m) (fun i ↦ xp i + xm i - 2 * x0 i) ≤
        Real.sqrt (∑ j ∈ Finset.range (n + 1 + 1),
          (r ^ j * (C₃ *
              (layerSq (revLay (flatLay D (n + 1)) (n + 1)) (j - 1)
                  (fun i ↦ (xp i - xm i) / 2) 0 +
                layerSq (revLay (flatLay D (n + 1)) (n + 1)) j
                  (fun i ↦ (xp i - xm i) / 2) 0 +
                layerSq (revLay (flatLay D (n + 1)) (n + 1)) (j + 1)
                  (fun i ↦ (xp i - xm i) / 2) 0) +
            if j = 0 then γ else 0)) ^ 2) / (κ₂ * r ^ m)) :
    ∀ m ≤ n + 1,
      layerNorm (flatLay D (n + 1)) (n + 1 - m) (fun i ↦ xp i + xm i - 2 * x0 i) ≤
        (γ + C₃ * (Bh / 2) ^ 2 * (r ^ 2 + 2) * (r / (r - 1))) / (κ₂ * r ^ m) := by
  have hr0 : 0 < r := by linarith
  have hq0 : ∀ j, 0 ≤ layerSq (revLay (flatLay D (n + 1)) (n + 1)) j
      (fun i ↦ (xp i - xm i) / 2) 0 := fun j ↦ layerSq_nonneg _ _ _ _
  have hq : ∀ j, layerSq (revLay (flatLay D (n + 1)) (n + 1)) j
      (fun i ↦ (xp i - xm i) / 2) 0 ≤ (Bh / 2) ^ 2 * (r ^ (2 * j))⁻¹ := by
    intro j
    by_cases hj : j ≤ n + 1
    · rw [layerSq_half_sub]
      have h1 := hB j hj
      rw [← layerDist_revLay (flatLay D (n + 1)) (flatLay_le (n + 1)) hj] at h1
      have h0 := layerDist_nonneg (revLay (flatLay D (n + 1)) (n + 1)) j xp xm
      have h2 := pow_le_pow_left₀ h0 h1 2
      unfold layerDist at h2
      rw [Real.sq_sqrt (layerSq_nonneg _ _ _ _)] at h2
      have e : (Bh / r ^ j) ^ 2 / 4 = (Bh / 2) ^ 2 * (r ^ (2 * j))⁻¹ := by
        rw [pow_mul']
        ring
      rw [← e]
      linarith
    · have hz : layerSq (revLay (flatLay D (n + 1)) (n + 1)) j
          (fun i ↦ (xp i - xm i) / 2) 0 = 0 := by
        unfold layerSq
        refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right ?_
        change ¬(n + 1 - flatLay D (n + 1) i = j)
        omega
      rw [hz]
      positivity
  intro m hm
  exact (hmain m hm).trans (div_le_div_of_nonneg_right
    (sqrt_sum_weighted_sources_le hr hC₃ hγ
      (fun j ↦ layerSq (revLay (flatLay D (n + 1)) (n + 1)) j
        (fun i ↦ (xp i - xm i) / 2) 0) hq0 hq)
    (mul_nonneg hκ.le (pow_nonneg hr0.le m)))

end

end Aperanton.SecondDifferenceOfTheClassicalFramesOfACleanRingGroupAtThreeCoarseFields4D
