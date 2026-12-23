/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MovesBetweenTheFramesOfThreeCoarseFieldsAndTheirSecondDifference4D
import Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D
/-!
# The slices of a point of the chain at the links of a shell, and the gauges of a move

Namespace
`Aperanton.SlicesOfAPointOfTheChainAtTheLinksOfAShellAndTheGaugesOfAMoveOfTheFrame4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`flatLay`, `layerSq` of the flat chain (root 2098), `flatLayerProj` (root 925), the
relabelling `puncturedChartEquivFlatDim` of the regional chart of a punctured ring group
onto the flat chain and its reading of the layers (root 940, with
`puncturedChart_apply_eq_outerPair` of root 2158 and `mem_annulusBlockShell_of_mem_punctured`
of root 2154); `chainToFull`, `sum_sq_chainToFull`, `sum_norm_sq_blockFibreEuclField`
(root 2171); `regEuclField_of_mem`, `regEuclField_of_not` (root 2118); `maskChart`,
`TwoBlock`, `blockFibreEuclField_maskChart` (root 2166); `plaqGauge` (root 2170),
`plaqShell`, `OnPlaquette`, `onPlaquette_blockDist_near` (root 2168); `linkGauge`
(root 2109); `linkShell` (root 2182); `layerNorm` (root 2088).

## What it proves

1. `layerMask D K Q z`: a flat vector with the coordinates of the layers that fail `Q` put to
   zero. `flatLayerProj_layerMask`: its projection onto a layer with `Q` is that of `z`.
   `sum_sq_layerMask_eq`: the sum of the squares of the mask of one layer `k` is
   `layerSq (flatLay D K) k z 0`.
2. `puncturedCoord_layerMask`: THE COORDINATES OF A LINK OF A SHELL READ THE LAYER OF THE SHELL.
   At every chart coordinate of a non-tree link `u` of a punctured ring group, a point of the
   chain and its mask by a property that the layer `r_in + n - dist u` has take one value.
3. `norm_blockFibreEuclField_le_sqrt_sum`; `norm_blockFibreEuclField_chainToFull_le`: THE
   SLICE OF A POINT OF THE CHAIN AT A LINK OF THE REGION IS AT MOST ITS LENGTH ON THE LAYER OF
   THE LINK, `layerNorm (flatLay D n) (r_in + n - dist e) z`;
   `blockFibreEuclField_chainToFull_of_not`: it is zero at a tree link and off the region;
   `norm_blockFibreEuclField_chainToFull_le_of_decay`: if the length of `z` on the `m`-th
   shell from the inside is at most `B / r ^ m`, `r ≥ 1`, the slice at a link whose block is
   at a distance of at least `r_in + k` from the centre is at most `B / r ^ k`.
4. `plaqGauge_chainToFull_le`: the gauge of a plaquette `p` at such a point is at most
   `4 B / r ^ plaqShell p`. `blockFibreEuclField_zero_vec`,
   `blockFibreEuclField_maskChart_of_not`; `linkGauge_maskChart_chainToFull_le`: the gauge of
   the links at the mask of such a point by the two blocks of a coarse link `ℓ` is at most
   `B / r ^ linkShell ℓ`.

## The field it works towards

The gauges `a`, `a2` of the moves of the frame in the bounds over two and three frames of
the local terms of `LocalStepData` (root 2164): `plaqGauge … dv ≤ a` of the plaquette terms
(root 2173) and the gauge of the links at the mask of the move by the two blocks of a coarse
link of the link actions and the radius terms (roots 2178, 2179). With the moves `dp`, `dm`
of root 2183 (`B` of the first order in the step for `dp`, `dm`; of the second order for
`dp + dm`, by `chainToFull_add`), statement 4 gives `a ≤ 4 B ϑ ^ k` at the shell `k` with
`ϑ = 1 / r`: the decay `ϑ ^ (dT q)` that `LocalStepData` asks. Through root 2164 the
hypothesis `hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## The constant at the values its hypotheses force

No constant: the slice of a link is at most the length on its layer with the factor `1`, the
gauge of a plaquette takes the factor `4` (its four links), the gauge of the links at the
mask by two blocks the factor `1`.

## Domain of the theorems

1: every flat chain. 2 to 4: every compact connected simple group, every punctured ring group
of the shells `0, …, n`, every point of its chain.
-/

set_option autoImplicit false

namespace Aperanton.SlicesOfAPointOfTheChainAtTheLinksOfAShellAndTheGaugesOfAMoveOfTheFrame4D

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

open Aperanton.MovesBetweenTheFramesOfThreeCoarseFieldsAndTheirSecondDifference4D
open Aperanton.RegionalChartCoordinatesOfTheLinksOfTheShellsOfARingGroupAndTheirCovariance4D
open Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.WordOfAPlaquetteAtAMovedFrameAsAWordOfTheDoubledChart4D
open Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D

open private puncturedOuterShells4D puncturedOuterShells4D_top puncturedOuterPairToFlatEquiv
  puncturedOuterPairEquiv_reads_flatLayerProj flatLayerProj_succ_pos_pasr
  flatLayerProj_succ_neg_pasr from
  Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D

/-! ## Section 1. A flat vector with the coordinates of some layers put to zero -/

/-- A flat vector with the coordinates of the layers that fail a property put to zero. -/
def layerMask (D : ℕ → ℕ) (K : ℕ) (Q : ℕ → Prop) [DecidablePred Q]
    (z : Fin (flatDim D K) → ℝ) : Fin (flatDim D K) → ℝ :=
  fun i ↦ if Q (flatLay D K i) then z i else 0

/-- **The projection onto a layer with the property is that of the vector.** -/
theorem flatLayerProj_layerMask (D : ℕ → ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ∀ (K k : ℕ), k ≤ K → Q k → ∀ z : Fin (flatDim D K) → ℝ,
      flatLayerProj D K k (layerMask D K Q z) = flatLayerProj D K k z
  | 0, k, hk, hQ, z => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      have e : layerMask D 0 Q z = z := by
        funext i
        change (if Q (flatLay D 0 i) then z i else 0) = z i
        rw [flatLay_zero]
        exact ite_eq_left hQ
      rw [e]
  | K + 1, k, hk, hQ, z => by
      by_cases hkK : k = K + 1
      · rw [flatLayerProj_succ_pos_pasr D K hkK, flatLayerProj_succ_pos_pasr D K hkK]
        funext i
        change (if Q (flatLay D (K + 1)
            (Fin.castAdd (flatDim D K) (Fin.cast (congrArg D hkK) i))) then
            z (Fin.castAdd (flatDim D K) (Fin.cast (congrArg D hkK) i)) else 0) =
          z (Fin.castAdd (flatDim D K) (Fin.cast (congrArg D hkK) i))
        rw [flatLay_castAdd]
        exact ite_eq_left (hkK ▸ hQ)
      · rw [flatLayerProj_succ_neg_pasr D K hkK, flatLayerProj_succ_neg_pasr D K hkK]
        have e : flatTail D K (layerMask D (K + 1) Q z) =
            layerMask D K Q (flatTail D K z) := by
          funext j
          change (if Q (flatLay D (K + 1) (Fin.natAdd (D (K + 1)) j)) then
              z (Fin.natAdd (D (K + 1)) j) else 0) =
            if Q (flatLay D K j) then z (Fin.natAdd (D (K + 1)) j) else 0
          rw [flatLay_natAdd]
        rw [e]
        exact flatLayerProj_layerMask D Q K k (by omega) hQ (flatTail D K z)

/-- The sum of the squares of the mask of one layer is the square of the length of the vector
    on that layer. -/
theorem sum_sq_layerMask_eq (D : ℕ → ℕ) (K k : ℕ) (z : Fin (flatDim D K) → ℝ) :
    ∑ i, layerMask D K (fun j ↦ j = k) z i ^ 2 = layerSq (flatLay D K) k z 0 := by
  change ∑ i, (if flatLay D K i = k then z i else 0) ^ 2 =
    ∑ i, if flatLay D K i = k then (z i - (0 : Fin (flatDim D K) → ℝ) i) ^ 2 else 0
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : flatLay D K i = k
  · rw [ite_eq_left h, ite_eq_left h, Pi.zero_apply, sub_zero]
  · rw [ite_eq_right h, ite_eq_right h]
    norm_num

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 2. The coordinates of a link of a shell read one layer of the chain -/

/-- **THE COORDINATES OF A LINK OF A SHELL READ THE LAYER OF THE SHELL.** On a punctured ring
    group of the shells `0, …, n`, at every chart coordinate of a non-tree link `u` of the
    region, a point of the chain and its mask by a property of the layers that the layer
    `r_in + n - dist u` of the link has take one value. -/
theorem puncturedCoord_layerMask (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (Q : ℕ → Prop) [DecidablePred Q]
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ)
    (u : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H))
    (hQ : Q (r_in + n - siteInfDist z₀ (fineBlock4D hNf u.1.1.1)))
    (r : Fin (blockFibreLieDim L)) :
    layerMask (puncturedShellDim4D L hNf z₀ r_in n H) n Q z
        (puncturedChartEquivFlatDim L hNf z₀ r_in n H
          (annulusCoordPairEquiv4D L hNf (puncturedAnnulus4D z₀ r_in n H) (u, r))) =
      z (puncturedChartEquivFlatDim L hNf z₀ r_in n H
        (annulusCoordPairEquiv4D L hNf (puncturedAnnulus4D z₀ r_in n H) (u, r))) := by
  obtain ⟨hr1, hr2, hshell⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in n H u.2
  have hu' : fineBlock4D hNf u.1.1.1 ∈ concentricBlockAnnulus4D z₀ r_in n \ H := u.2
  have hH : fineBlock4D hNf u.1.1.1 ∉ H := (Finset.mem_sdiff.mp hu').2
  have hk_le : r_in + n - siteInfDist z₀ (fineBlock4D hNf u.1.1.1) ≤ n := by omega
  have hsh_p : fineBlock4D hNf u.1.1.1 ∈ puncturedShell4D z₀ r_in n H
      (r_in + n - siteInfDist z₀ (fineBlock4D hNf u.1.1.1)) :=
    Finset.mem_sdiff.mpr ⟨hshell, hH⟩
  have hout_p : fineBlock4D hNf u.1.1.1 ∈ puncturedOuterShells4D z₀ r_in n H n := by
    rw [puncturedOuterShells4D_top z₀ r_in n H]
    exact u.2
  rw [puncturedChart_apply_eq_outerPair L hNf z₀ r_in n H u hout_p r,
    puncturedOuterPairEquiv_reads_flatLayerProj L hNf z₀ r_in n H n
      (layerMask (puncturedShellDim4D L hNf z₀ r_in n H) n Q z) _ hk_le u.1 hsh_p hout_p r,
    puncturedOuterPairEquiv_reads_flatLayerProj L hNf z₀ r_in n H n z _ hk_le u.1 hsh_p
      hout_p r,
    flatLayerProj_layerMask _ Q n _ hk_le hQ z]

/-! ## Section 3. The slice of a point of the chain at a link -/

/-- The norm of the chart vector of one link is at most the root of the sum of the squares of
    the chart vector of the whole lattice. -/
theorem norm_blockFibreEuclField_le_sqrt_sum (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (v : Fin (blockFibreDim L Nc Nf) → ℝ) (e : Link4D Nf) :
    ‖blockFibreEuclField L Nc Nf v e‖ ≤ Real.sqrt (∑ j, v j ^ 2) := by
  rw [← sum_norm_sq_blockFibreEuclField L Nc Nf v]
  have h := Finset.single_le_sum (f := fun e' : Link4D Nf ↦
    ‖blockFibreEuclField L Nc Nf v e'‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e)
  have h2 := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (norm_nonneg _)] at h2
  exact h2

/-- **THE SLICE OF A POINT OF THE CHAIN AT A LINK OF THE REGION IS AT MOST ITS LENGTH ON THE LAYER
    OF THE LINK.** -/
theorem norm_blockFibreEuclField_chainToFull_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ)
    (e : Link4D Nf) (he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf))
    (hw : fineBlock4D hNf e.1 ∈ puncturedAnnulus4D z₀ r_in n H) :
    ‖blockFibreEuclField L Nc Nf (chainToFull L hNf z₀ r_in n H z) e‖ ≤
      layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n)
        (r_in + n - siteInfDist z₀ (fineBlock4D hNf e.1)) z := by
  have hslice : blockFibreEuclField L Nc Nf (chainToFull L hNf z₀ r_in n H z) e =
      blockFibreEuclField L Nc Nf (chainToFull L hNf z₀ r_in n H
        (layerMask (puncturedShellDim4D L hNf z₀ r_in n H) n
          (fun j ↦ j = r_in + n - siteInfDist z₀ (fineBlock4D hNf e.1)) z)) e := by
    unfold chainToFull
    rw [regEuclField_of_mem L hNf (puncturedAnnulus4D z₀ r_in n H) _ e he hw,
      regEuclField_of_mem L hNf (puncturedAnnulus4D z₀ r_in n H) _ e he hw]
    refine congrArg (WithLp.toLp 2) (funext fun r ↦ ?_)
    exact (puncturedCoord_layerMask L hNf z₀ r_in n H
      (fun j ↦ j = r_in + n - siteInfDist z₀ (fineBlock4D hNf e.1)) z ⟨⟨e, he⟩, hw⟩ rfl r).symm
  rw [hslice]
  refine (norm_blockFibreEuclField_le_sqrt_sum L Nc Nf _ e).trans ?_
  rw [sum_sq_chainToFull, sum_sq_layerMask_eq]
  exact le_refl _

/-- The chart vector of the whole lattice of a point of the chain is zero at a tree link and
    at a link off the region. -/
theorem blockFibreEuclField_chainToFull_of_not (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) (e : Link4D Nf)
    (h : ¬ e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) ∨
      fineBlock4D hNf e.1 ∉ puncturedAnnulus4D z₀ r_in n H) :
    blockFibreEuclField L Nc Nf (chainToFull L hNf z₀ r_in n H z) e = 0 :=
  regEuclField_of_not L hNf (puncturedAnnulus4D z₀ r_in n H) _ e h

/-- **THE SLICES OF A POINT OF THE CHAIN WHOSE LENGTHS FALL WITH THE SHELL.** If on the `m`-th
    shell from the inside a point of the chain has a length of at most `B / r ^ m`, `r ≥ 1`,
    its slice at a link whose block, where it lies in the region, is at a distance of at least
    `r_in + k` from the centre is at most `B / r ^ k`. -/
theorem norm_blockFibreEuclField_chainToFull_le_of_decay (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) {B r : ℝ}
    (hB0 : 0 ≤ B) (hr : 1 ≤ r)
    (hdec : ∀ m ≤ n, layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) (n - m) z ≤
      B / r ^ m)
    (e : Link4D Nf) (k : ℕ)
    (hk : fineBlock4D hNf e.1 ∈ puncturedAnnulus4D z₀ r_in n H →
      r_in + k ≤ siteInfDist z₀ (fineBlock4D hNf e.1)) :
    ‖blockFibreEuclField L Nc Nf (chainToFull L hNf z₀ r_in n H z) e‖ ≤ B / r ^ k := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hnn : 0 ≤ B / r ^ k := div_nonneg hB0 (pow_nonneg hr0.le k)
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · by_cases hw : fineBlock4D hNf e.1 ∈ puncturedAnnulus4D z₀ r_in n H
    · obtain ⟨hr1, hr2, -⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in n H hw
      have hk' := hk hw
      have h1 := norm_blockFibreEuclField_chainToFull_le L hNf z₀ r_in n H z e he hw
      have h2 := hdec (siteInfDist z₀ (fineBlock4D hNf e.1) - r_in) (by omega)
      have e1 : n - (siteInfDist z₀ (fineBlock4D hNf e.1) - r_in) =
          r_in + n - siteInfDist z₀ (fineBlock4D hNf e.1) := by omega
      rw [e1] at h2
      refine (h1.trans h2).trans ?_
      exact div_le_div_of_nonneg_left hB0 (pow_pos hr0 k)
        (pow_le_pow_right₀ hr (by omega))
    · rw [blockFibreEuclField_chainToFull_of_not L hNf z₀ r_in n H z e (Or.inr hw), norm_zero]
      exact hnn
  · rw [blockFibreEuclField_chainToFull_of_not L hNf z₀ r_in n H z e (Or.inl he), norm_zero]
    exact hnn

/-! ## Section 4. The gauges of a move of the frame at a plaquette and at a coarse link -/

/-- **THE GAUGE OF A PLAQUETTE AT A POINT OF THE CHAIN WHOSE LENGTHS FALL WITH THE SHELL.** It is
    at most `4 B / r ^ plaqShell`. -/
theorem plaqGauge_chainToFull_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) {B r : ℝ}
    (hB0 : 0 ≤ B) (hr : 1 ≤ r)
    (hdec : ∀ m ≤ n, layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) (n - m) z ≤
      B / r ^ m)
    (p : Plaquette4D Nf) :
    plaqGauge L Nc Nf p (fun i ↦ ((chainToFull L hNf z₀ r_in n H z i : ℝ) : ℂ)) ≤
      4 * (B / r ^ plaqShell hNf z₀ r_in p) := by
  have hlink : ∀ e : Link4D Nf, OnPlaquette p e →
      ‖blockFibreEuclField L Nc Nf (chainToFull L hNf z₀ r_in n H z) e‖ ≤
        B / r ^ plaqShell hNf z₀ r_in p := by
    intro e he
    refine norm_blockFibreEuclField_chainToFull_le_of_decay L hNf z₀ r_in n H z hB0 hr hdec e
      _ fun hw ↦ ?_
    obtain ⟨hr1, -, -⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in n H hw
    have hnear := (onPlaquette_blockDist_near hNf z₀ p e he).1
    unfold plaqShell
    omega
  have h1 := hlink (p.1, p.2.1.1) (Or.inl rfl)
  have h2 := hlink (shiftSite4D p.1 p.2.1.1, p.2.1.2) (Or.inr (Or.inl rfl))
  have h3 := hlink (shiftSite4D p.1 p.2.1.2, p.2.1.1) (Or.inr (Or.inr (Or.inl rfl)))
  have h4 := hlink (p.1, p.2.1.2) (Or.inr (Or.inr (Or.inr rfl)))
  unfold plaqGauge
  simp only [cplxExt_ofReal, norm_chartVecLin]
  linarith

/-- The chart vector of a link of the zero vector is zero. -/
theorem blockFibreEuclField_zero_vec (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (e : Link4D Nf) :
    blockFibreEuclField L Nc Nf (0 : Fin (blockFibreDim L Nc Nf) → ℝ) e = 0 := by
  have h := blockFibreEuclField_smul L Nc Nf 0 (0 : Fin (blockFibreDim L Nc Nf) → ℝ) e
  rw [zero_smul, zero_smul] at h
  exact h

/-- The chart vector of a link that is not a tree link and not a link of the set is zero at
    the mask. -/
theorem blockFibreEuclField_maskChart_of_not (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (P : NonTreeLink4D Nc Nf → Prop) (y : Fin (blockFibreDim L Nc Nf) → ℝ) (e : Link4D Nf)
    (hne : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)) (hP : ¬ P ⟨e, hne⟩) :
    blockFibreEuclField L Nc Nf (maskChart L Nc Nf P y) e = 0 := by
  have h1 := blockFibreEuclField_maskChart L Nc Nf (fun w ↦ ¬ P w) (maskChart L Nc Nf P y) e
    (fun _ ↦ hP)
  have h2 : maskChart L Nc Nf (fun w ↦ ¬ P w) (maskChart L Nc Nf P y) = 0 := by
    funext idx
    by_cases hi : P (chartIdxLink L Nc Nf idx)
    · exact maskChart_neg L Nc Nf _ (fun h ↦ h hi)
    · rw [maskChart_pos L Nc Nf _ hi, maskChart_neg L Nc Nf y hi]
      rfl
  rw [← h1, h2]
  exact blockFibreEuclField_zero_vec L Nc Nf e

/-- **THE GAUGE OF THE LINKS AT THE MASK OF A POINT OF THE CHAIN BY THE TWO BLOCKS OF A COARSE
    LINK.** For a point of the chain whose lengths fall with the shell like `B / r ^ m` it is at
    most `B / r ^ linkShell`. -/
theorem linkGauge_maskChart_chainToFull_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) {B r : ℝ}
    (hB0 : 0 ≤ B) (hr : 1 ≤ r)
    (hdec : ∀ m ≤ n, layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) (n - m) z ≤
      B / r ^ m)
    (ℓ : Link4D Nc) :
    linkGauge L Nc Nf (fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ)
        (chainToFull L hNf z₀ r_in n H z) i : ℝ) : ℂ)) ≤
      B / r ^ linkShell z₀ r_in ℓ := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hnn : 0 ≤ B / r ^ linkShell z₀ r_in ℓ := div_nonneg hB0 (pow_nonneg hr0.le _)
  unfold linkGauge
  refine (pi_norm_le_iff_of_nonneg hnn).mpr fun e ↦ ?_
  change ‖cplxExt (chartVecLin L Nc Nf e) (fun i ↦ ((maskChart L Nc Nf (TwoBlock hNf ℓ)
    (chainToFull L hNf z₀ r_in n H z) i : ℝ) : ℂ))‖ ≤ _
  rw [cplxExt_ofReal, norm_chartVecLin]
  by_cases hne : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · by_cases hP : TwoBlock hNf ℓ ⟨e, hne⟩
    · rw [blockFibreEuclField_maskChart L Nc Nf (TwoBlock hNf ℓ) _ e (fun _ ↦ hP)]
      refine norm_blockFibreEuclField_chainToFull_le_of_decay L hNf z₀ r_in n H z hB0 hr hdec
        e _ fun hw ↦ ?_
      obtain ⟨hr1, -, -⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in n H hw
      have hP' : fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2 := hP
      have hd : coarseLinkMinShellDist z₀ ℓ ≤ siteInfDist z₀ (fineBlock4D hNf e.1) := by
        unfold coarseLinkMinShellDist
        rcases hP' with h1 | h1
        · rw [h1]
          exact min_le_left _ _
        · rw [h1]
          exact min_le_right _ _
      unfold linkShell
      omega
    · rw [blockFibreEuclField_maskChart_of_not L Nc Nf (TwoBlock hNf ℓ) _ e hne hP, norm_zero]
      exact hnn
  · have ht : ∀ hne' : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf),
        TwoBlock hNf ℓ ⟨e, hne'⟩ := fun hne' ↦ absurd hne' hne
    rw [blockFibreEuclField_maskChart L Nc Nf (TwoBlock hNf ℓ) _ e ht,
      blockFibreEuclField_chainToFull_of_not L hNf z₀ r_in n H z e (Or.inl hne), norm_zero]
    exact hnn

end

end Aperanton.SlicesOfAPointOfTheChainAtTheLinksOfAShellAndTheGaugesOfAMoveOfTheFrame4D
