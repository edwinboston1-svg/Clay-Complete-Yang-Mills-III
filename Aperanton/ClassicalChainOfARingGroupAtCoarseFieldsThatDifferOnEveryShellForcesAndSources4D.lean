/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SlicesOfAPointOfTheChainAtTheLinksOfAShellAndTheGaugesOfAMoveOfTheFrame4D
import Aperanton.DisplacementAndSecondDifferenceOfGrowthPointsOfAChainWithForcesOnEveryLayer4D
/-!
# The classical chain of a ring group at coarse fields that differ on every shell: forces and
# sources

Namespace
`Aperanton.ClassicalChainOfARingGroupAtCoarseFieldsThatDifferOnEveryShellForcesAndSources4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`classicalChain` (root 2115) and `chainToFull` (root 2171); `classicalChain_sub_eq_linkActM`,
`linkActM`, `abs_linkActM_firstDiff_le`, `abs_sum_linkActM_combination_le` (root 2176);
`stapledLinkAct_congr_of_twoBlocks` (root 1052); the reading of the shells by the chart field
of a punctured ring group (`groupField_punctured_eq_on_shell` of the module of the shell rule,
`mem_annulusBlockShell_of_mem_punctured` of root 2154); `layerMask`, `flatLayerProj_layerMask`
(root 2185); `ClassicalChainCouplingsSharp` (root 2174); `classicalChain_mixedThird_on_box`
(root 2171); `layerForceOn_sum_of_local`, `pairSource_sum_of_local`,
`chain_displacement_of_layer_forces`, `chain_second_difference_of_sources` (root 2245).

## What it proves

1. `puncturedField_layerMask`: the chart field of a point of the chain at a fine link reads
   the layer of the block of the link. `LinkEndAt z₀ r_in ℓ j`: the coarse link `ℓ` has an end
   at the shell distance `r_in + j`. `stapledLinkAct_chainToFull_congr`,
   `linkActM_sub_chainToFull_congr`: A LINK ACTION READS THE LAYERS OF THE TWO BLOCKS OF ITS
   LINK: two points of the chain that agree on the shells at which `ℓ` has an end give the
   same link action of `ℓ`.
2. `linkForceConst`, `shellForce`, `abs_linkActM_chainToFull_sub_le`,
   `layerForceOn_classicalChain_sub`: for ANY two coarse fields `V`, `V'`, the difference of
   the classical chains at `V'` and at `V` has, in the layers counted from the head, the
   layer forces `shellForce j = linkForceConst ∑ ‖V' ℓ - V ℓ‖` over the active coarse links
   with an end at the shell distance `r_in + j`. No hypothesis on the background.
3. `linkSourceOne`, `linkSourceTwo`, `shellSource`, `abs_linkActM_combination_chainToFull_le`,
   `classicalChain_pair_source`: for ANY three coarse fields and three points of the box, the
   pair source of the two changes of the classical chain at every cut `m` of the shells is at
   most `1 / 2 ∑_{k ≥ m} shellSource k ‖xp + xm - 2 x0‖_k`.
4. `classicalFrames_displacement_of_shellForces`: under the law of the radius, for a clean
   collar and `V` aligned with the background: two growth points `x`, `y` of the classical
   chains at ANY `V'` and at `V` are on the `m`-th shell from the inside at most
   `sqrt (∑ (r ^ j shellForce j) ^ 2) / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)` apart.
5. `classicalFrames_secondDifference_of_shellSources`: the statement of root 2177 for ANY two
   coarse fields `Vp`, `Vm` beside `V`, with `shellSource j` on every shell in the place of
   the head source.

## The fields it works towards

The statements `ClassicalMinimiserDisplacementSharp` (root 2149) and
`ClassicalFrameSecondDifferenceSharp` (root 2177) are taken by the frames of two and of three
coarse fields (roots 2180 and 2183) for coarse fields that differ on the innermost shell.
Statements 4 and 5 are those two statements with no hypothesis on where the coarse fields
differ; they work towards the hypothesis `FrameCurve` (root 2205) of the laws in the dial
(roots 2223 to 2240) for a curve of coarse fields that moves the links of a region of any
radius, with `r_in = 0` allowed (no block is frozen at the centre): part (d1) of the
rung theorem asks the stiffness of the integrated slice in every direction of the coarse
chart of a region.

## The constant at the values its hypotheses force

`linkForceConst = |a| 120 traceNorm d 2 ^ 10 sqrt m`; at SU(2) (`d = 2`, `m = 3`) it is about
`6.0 * 10 ^ 5 |a|` (`innerCoarseCrossConst` of root 2099 holds `15 |a|` for the innermost
shell: the bound here goes through the words of the paths). With `κ₀ / 2 - ℓ₁ (r - r⁻¹) =
1 / (64 * 10 ^ 8)` at `a_ker = 1`, a change of the coarse matrices of the total size `Δ` on
the shells up to `ρ` moves the growth point on the shell `m` by at most
`3.9 * 10 ^ 15 r ^ ρ Δ / r ^ m`: a number of the group and of `r ^ ρ`, with no number of
shells, no side of the lattice and no coupling. The laws in the dial ask `t` times this
number small; the step `t` is free.

## Domain of the theorems

1 to 3: every compact connected simple group, every punctured ring group, every background,
any coarse fields. 4 and 5: groups with `SharpChartConvexity` and the law of the radius
(SU(2) has both); punctured ring groups of `n + 2` shells with a clean collar;
`0 < a_ker ≤ 1`.
-/

set_option autoImplicit false

namespace Aperanton.ClassicalChainOfARingGroupAtCoarseFieldsThatDifferOnEveryShellForcesAndSources4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton.SlicesOfAPointOfTheChainAtTheLinksOfAShellAndTheGaugesOfAMoveOfTheFrame4D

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

open Aperanton.DisplacementAndSecondDifferenceOfGrowthPointsOfAChainWithForcesOnEveryLayer4D

open private groupField_punctured_eq_on_shell from
  Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. A link action reads the layers of the two blocks of its link -/

/-- **The chart field of a point of the chain at a fine link reads the layer of the block of
    the link.** A mask of the point by a property that this layer has does not change the
    field at the link. -/
theorem puncturedField_layerMask (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (Q : ℕ → Prop) [DecidablePred Q]
    (z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ) (e_f : Link4D Nf)
    (hQ : fineBlock4D hNf e_f.1 ∈ puncturedAnnulus4D z₀ r_in n H →
      Q (r_in + n - siteInfDist z₀ (fineBlock4D hNf e_f.1))) :
    blockFibreGroupField L Nc Nf V_bg
        (chainToFull L hNf z₀ r_in n H
          (layerMask (puncturedShellDim4D L hNf z₀ r_in n H) n Q z)) e_f =
      blockFibreGroupField L Nc Nf V_bg (chainToFull L hNf z₀ r_in n H z) e_f := by
  obtain ⟨hout, hsh⟩ := groupField_punctured_eq_on_shell L hNf z₀ r_in n H V_bg z
  obtain ⟨hout', hsh'⟩ := groupField_punctured_eq_on_shell L hNf z₀ r_in n H V_bg
    (layerMask (puncturedShellDim4D L hNf z₀ r_in n H) n Q z)
  unfold chainToFull
  by_cases hm : fineBlock4D hNf e_f.1 ∈ puncturedAnnulus4D z₀ r_in n H
  · obtain ⟨hr1, hr2, hshell⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in n H hm
    have hk_le : r_in + n - siteInfDist z₀ (fineBlock4D hNf e_f.1) ≤ n := by omega
    have e1 := hsh _ hk_le e_f hshell
    have e2 := hsh' _ hk_le e_f hshell
    rw [flatLayerProj_layerMask _ Q n _ hk_le (hQ hm) z] at e2
    exact e2.trans e1.symm
  · exact (hout' e_f hm).trans (hout e_f hm).symm

/-- A coarse link has an end at the shell distance `r_in + j`. -/
def LinkEndAt {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in : ℕ)
    (ℓ : Link4D Nc) (j : ℕ) : Prop :=
  r_in + j = siteInfDist z₀ ℓ.1 ∨ r_in + j = siteInfDist z₀ (shiftSite4D ℓ.1 ℓ.2)

instance instDecidableLinkEndAt {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc)
    (r_in : ℕ) (ℓ : Link4D Nc) (j : ℕ) : Decidable (LinkEndAt z₀ r_in ℓ j) := by
  unfold LinkEndAt
  infer_instance

/-- **A LINK ACTION READS THE LAYERS OF THE TWO BLOCKS OF ITS LINK.** In the layers counted from
    the head (the layer `j` is the shell at the distance `r_in + j`): two points of the chain
    that agree on the layers at which the coarse link `ℓ` has an end give the same link
    action of `ℓ`. -/
theorem stapledLinkAct_chainToFull_congr (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v : carrierRange L)
    (z z' : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ)
    (h : ∀ i, LinkEndAt z₀ r_in ℓ
      (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) n i) → z i = z' i) :
    stapledLinkAct (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf V_bg (chainToFull L hNf z₀ r_in n H z)) ℓ v =
      stapledLinkAct (matrixPlaq L) a
        (blockFibreGroupField L Nc Nf V_bg (chainToFull L hNf z₀ r_in n H z')) ℓ v := by
  have hmask : layerMask (puncturedShellDim4D L hNf z₀ r_in n H) n
        (fun k ↦ LinkEndAt z₀ r_in ℓ (n - k)) z =
      layerMask (puncturedShellDim4D L hNf z₀ r_in n H) n
        (fun k ↦ LinkEndAt z₀ r_in ℓ (n - k)) z' := by
    funext i
    by_cases hi : LinkEndAt z₀ r_in ℓ
        (n - flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n i)
    · simp only [layerMask, hi, ↓reduceIte]
      exact h i hi
    · simp only [layerMask, hi, ↓reduceIte]
  have hQ : ∀ e : Link4D Nf,
      (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
      fineBlock4D hNf e.1 ∈ puncturedAnnulus4D z₀ r_in n H →
      LinkEndAt z₀ r_in ℓ (n - (r_in + n - siteInfDist z₀ (fineBlock4D hNf e.1))) := by
    intro e he hm
    obtain ⟨hr1, hr2, -⟩ := mem_annulusBlockShell_of_mem_punctured z₀ r_in n H hm
    unfold LinkEndAt
    rcases he with he | he
    · left
      rw [← he]
      omega
    · right
      rw [← he]
      omega
  have e1 := stapledLinkAct_congr_of_twoBlocks hNf (matrixPlaq L) a ℓ (fun e he ↦
    puncturedField_layerMask L hNf z₀ r_in n H V_bg (fun k ↦ LinkEndAt z₀ r_in ℓ (n - k)) z e
      (hQ e he)) v
  have e2 := stapledLinkAct_congr_of_twoBlocks hNf (matrixPlaq L) a ℓ (fun e he ↦
    puncturedField_layerMask L hNf z₀ r_in n H V_bg (fun k ↦ LinkEndAt z₀ r_in ℓ (n - k)) z' e
      (hQ e he)) v
  rw [← e1, ← e2, hmask]

/-- **The link action with the difference of the matrices of two coarse elements reads the
    same layers.** -/
theorem linkActM_sub_chainToFull_congr (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc) (v v' : carrierRange L)
    (z z' : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ)
    (h : ∀ i, LinkEndAt z₀ r_in ℓ
      (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) n i) → z i = z' i) :
    linkActM L Nc Nf V_bg ℓ a (v'.1.1 - v.1.1) (chainToFull L hNf z₀ r_in n H z) =
      linkActM L Nc Nf V_bg ℓ a (v'.1.1 - v.1.1) (chainToFull L hNf z₀ r_in n H z') := by
  have key : ∀ x : Fin (blockFibreDim L Nc Nf) → ℝ,
      linkActM L Nc Nf V_bg ℓ a (v'.1.1 - v.1.1) x =
        stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg x) ℓ v' -
          stapledLinkAct (matrixPlaq L) a (blockFibreGroupField L Nc Nf V_bg x) ℓ v :=
    fun x ↦ by
      rw [linkActM_sub, stapledLinkAct_eq_linkActM, stapledLinkAct_eq_linkActM]
  rw [key, key, stapledLinkAct_chainToFull_congr L hNf z₀ r_in n H V_bg a ℓ v' z z' h,
    stapledLinkAct_chainToFull_congr L hNf z₀ r_in n H V_bg a ℓ v z z' h]

/-! ## Section 2. The forces of the change of the classical chain on the shells -/

/-- The constant of the first difference of a link action in the chart vector, without the
    norm of the matrix. -/
def linkForceConst (L : IsCompactConnectedSimpleLieGroup G) (a : ℝ) : ℝ :=
  |a| * (120 * traceNorm L.repDim * 2 ^ 10 * Real.sqrt (blockFibreLieDim L : ℝ))

theorem linkForceConst_nonneg (L : IsCompactConnectedSimpleLieGroup G) (a : ℝ) :
    0 ≤ linkForceConst L a :=
  mul_nonneg (abs_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (traceNorm_nonneg _)) (by positivity))
      (Real.sqrt_nonneg _))

/-- **The force on the shell `j` of the change of the coarse field from `V` to `V'`**: the sum
    over the coarse links of a set that have an end at the shell distance `r_in + j` of
    `linkForceConst` times the norm of the difference of the two coarse matrices. -/
def shellForce (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in : ℕ) (a : ℝ) (S : Finset (Link4D Nc))
    (V V' : Link4D Nc → G) (j : ℕ) : ℝ :=
  ∑ ℓ ∈ S, if LinkEndAt z₀ r_in ℓ j then
    linkForceConst L a * ‖(carrierOnto L (V' ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1‖ else 0

theorem shellForce_nonneg (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in : ℕ) (a : ℝ) (S : Finset (Link4D Nc))
    (V V' : Link4D Nc → G) (j : ℕ) : 0 ≤ shellForce L z₀ r_in a S V V' j :=
  Finset.sum_nonneg fun ℓ _ ↦ by
    by_cases h : LinkEndAt z₀ r_in ℓ j
    · rw [ite_eq_left h]
      exact mul_nonneg (linkForceConst_nonneg L a) (norm_nonneg _)
    · exact le_of_eq (ite_eq_right h).symm

/-- **The first difference of a link action between two points of the box of the chain.** For
    two points of the box of the radius `r_sf`, `sqrt m (2 r_sf) ≤ 1 / 240`: at most
    `linkForceConst ‖M‖` times their Euclidean distance. -/
theorem abs_linkActM_chainToFull_sub_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc)
    (M : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) {r_sf : ℝ} (hrsf : 0 ≤ r_sf)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * (2 * r_sf) ≤ 1 / 240)
    (z z' : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ)
    (hz : ∀ i, z i ∈ Set.Icc (-r_sf) r_sf) (hz' : ∀ i, z' i ∈ Set.Icc (-r_sf) r_sf) :
    |linkActM L Nc Nf V_bg ℓ a M (chainToFull L hNf z₀ r_in n H z') -
        linkActM L Nc Nf V_bg ℓ a M (chainToFull L hNf z₀ r_in n H z)| ≤
      linkForceConst L a * ‖M‖ * Real.sqrt (∑ i, (z' i - z i) ^ 2) := by
  obtain ⟨u, hu⟩ : ∃ u : Fin (blockFibreDim L Nc Nf) → ℝ,
      u = chainToFull L hNf z₀ r_in n H z := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin (blockFibreDim L Nc Nf) → ℝ,
      t = chainToFull L hNf z₀ r_in n H (fun i ↦ z' i - z i) := ⟨_, rfl⟩
  have hz'e : chainToFull L hNf z₀ r_in n H z' = u + t := by
    have h := chainToFull_add L hNf z₀ r_in n H z (fun i ↦ z' i - z i)
    have e : (fun i ↦ z i + (z' i - z i)) = z' := funext fun i ↦ by ring
    rw [e] at h
    rw [h, hu, ht]
    rfl
  have h2r : (0 : ℝ) ≤ 2 * r_sf := by linarith
  have hu_b : ∀ j, |u j| ≤ 2 * r_sf := fun j ↦ by
    rw [hu]
    exact abs_chainToFull_le L hNf z₀ r_in n H h2r z (fun i ↦
      abs_le.mpr ⟨by linarith [(hz i).1], by linarith [(hz i).2]⟩) j
  have ht_b : ∀ j, |t j| ≤ 2 * r_sf := fun j ↦ by
    rw [ht]
    exact abs_chainToFull_le L hNf z₀ r_in n H h2r _ (fun i ↦
      abs_le.mpr ⟨by linarith [(hz i).2, (hz' i).1], by linarith [(hz i).1, (hz' i).2]⟩) j
  have hρ : ∀ j, |t j| ≤ Real.sqrt (∑ i, (z' i - z i) ^ 2) := fun j ↦ by
    have h := Real.abs_le_sqrt (Finset.single_le_sum
      (f := fun j' ↦ t j' ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    rw [ht, sum_sq_chainToFull, ← ht] at h
    exact h
  have h := abs_linkActM_firstDiff_le L Nc Nf V_bg ℓ a M u t h2r hr hu_b ht_b
    (Real.sqrt_nonneg _) hρ
  rw [hz'e, ← hu]
  refine h.trans (le_of_eq ?_)
  unfold linkForceConst
  ring

/-- **THE CHANGE OF THE CLASSICAL CHAIN BETWEEN TWO COARSE FIELDS HAS A FORCE ON EVERY SHELL.**
    For ANY two coarse fields `V`, `V'`, in the layers counted from the head, on the box of
    the radius `r_sf` with `sqrt m (2 r_sf) ≤ 1 / 240`: the difference of the classical
    chains at `V'` and at `V` has the layer forces `shellForce` of the active coarse links.
    No hypothesis on the background. -/
theorem layerForceOn_classicalChain_sub (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V V' : Link4D Nc → G) {r_sf : ℝ} (hrsf : 0 ≤ r_sf)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * (2 * r_sf) ≤ 1 / 240) :
    LayerForceOn (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) n) (-r_sf) r_sf
      (fun z ↦ classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V' z -
        classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V z)
      (shellForce L z₀ r_in a_ker
        (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H)) V V') := by
  have hA := layerForceOn_sum_of_local
    (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) n) (a := -r_sf) (b := r_sf)
    (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H))
    (fun ℓ z ↦ linkActM L Nc Nf
      (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out))
      ℓ a_ker ((carrierOnto L (V' ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1)
      (chainToFull L hNf z₀ r_in n H z))
    (fun ℓ ↦ LinkEndAt z₀ r_in ℓ)
    (fun ℓ ↦ linkForceConst L a_ker *
      ‖(carrierOnto L (V' ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1‖)
    (fun ℓ _ z z' h ↦ linkActM_sub_chainToFull_congr L hNf z₀ r_in n H _ a_ker ℓ
      (carrierOnto L (V ℓ)) (carrierOnto L (V' ℓ)) z z' h)
    (fun ℓ _ z z' hz hz' ↦ abs_linkActM_chainToFull_sub_le L hNf z₀ r_in n H _ a_ker ℓ _
      hrsf hr z z' hz hz')
  intro k z v hz hv
  have h := hA k z v hz hv
  have e : ∀ A B C' : ℝ, (-A - C') - (-B - C') = -(A - B) := fun _ _ _ ↦ by ring
  change |(classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V'
        (setLayer (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) n) k z v) -
      classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V
        (setLayer (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) n) k z v)) -
      (classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V' z -
        classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V z)| ≤ _
  rw [classicalChain_sub_eq_linkActM, classicalChain_sub_eq_linkActM, e, abs_neg]
  exact h

/-! ## Section 3. The pair source of the changes of the classical chain at three coarse fields -/

/-- The sum of the squares of a mask is at most the sum of the squares of the vector. -/
theorem sum_sq_maskLayers_le {ι : Type*} [Fintype ι] (lay : ι → ℕ) (Q : ℕ → Prop)
    [DecidablePred Q] (z : ι → ℝ) : ∑ i, maskLayers lay Q z i ^ 2 ≤ ∑ i, z i ^ 2 :=
  Finset.sum_le_sum fun i _ ↦ by
    rw [← sq_abs (maskLayers lay Q z i), ← sq_abs (z i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_maskLayers_le lay Q z i) 2

/-- The first constant of the pair source of a coarse link: `|a| 120 traceNorm d 2 ^ 10 sqrt m`
    times the norm of the second difference `(Vp - V) + (Vm - V)` of the coarse matrices. -/
def linkSourceOne (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ} (a : ℝ)
    (V Vp Vm : Link4D Nc → G) (ℓ : Link4D Nc) : ℝ :=
  |a| * (120 * traceNorm L.repDim * 2 ^ 10 * Real.sqrt (blockFibreLieDim L : ℝ)) *
    ‖((carrierOnto L (Vp ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1) +
      ((carrierOnto L (Vm ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1)‖

/-- The second constant of the pair source of a coarse link:
    `|a| 7200 traceNorm d 2 ^ 10 (sqrt m) ^ 2` times the norm of the first difference
    `(Vp - V) - (Vm - V)` of the coarse matrices. -/
def linkSourceTwo (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ} (a : ℝ)
    (V Vp Vm : Link4D Nc → G) (ℓ : Link4D Nc) : ℝ :=
  |a| * (7200 * traceNorm L.repDim * 2 ^ 10 * Real.sqrt (blockFibreLieDim L : ℝ) ^ 2) *
    ‖((carrierOnto L (Vp ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1) -
      ((carrierOnto L (Vm ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1)‖

theorem linkSourceOne_nonneg (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    (a : ℝ) (V Vp Vm : Link4D Nc → G) (ℓ : Link4D Nc) : 0 ≤ linkSourceOne L a V Vp Vm ℓ :=
  mul_nonneg (mul_nonneg (abs_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (traceNorm_nonneg _)) (by positivity))
      (Real.sqrt_nonneg _))) (norm_nonneg _)

theorem linkSourceTwo_nonneg (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    (a : ℝ) (V Vp Vm : Link4D Nc → G) (ℓ : Link4D Nc) : 0 ≤ linkSourceTwo L a V Vp Vm ℓ :=
  mul_nonneg (mul_nonneg (abs_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (traceNorm_nonneg _)) (by positivity))
      (sq_nonneg _))) (norm_nonneg _)

/-- **The source on the shell `j` of the second difference of the frames of three coarse
    fields**: the sum over the coarse links of a set that have an end at the shell distance
    `r_in + j` of `linkSourceOne + linkSourceTwo Hs`, `Hs` a length of `xp - xm`. -/
def shellSource (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in : ℕ) (a : ℝ) (S : Finset (Link4D Nc))
    (V Vp Vm : Link4D Nc → G) (Hs : ℝ) (j : ℕ) : ℝ :=
  ∑ ℓ ∈ S, if LinkEndAt z₀ r_in ℓ j then
    linkSourceOne L a V Vp Vm ℓ + linkSourceTwo L a V Vp Vm ℓ * Hs else 0

theorem shellSource_nonneg (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (z₀ : Site4D Nc) (r_in : ℕ) (a : ℝ) (S : Finset (Link4D Nc))
    (V Vp Vm : Link4D Nc → G) {Hs : ℝ} (hHs : 0 ≤ Hs) (j : ℕ) :
    0 ≤ shellSource L z₀ r_in a S V Vp Vm Hs j :=
  Finset.sum_nonneg fun ℓ _ ↦ by
    by_cases h : LinkEndAt z₀ r_in ℓ j
    · rw [ite_eq_left h]
      exact add_nonneg (linkSourceOne_nonneg L a V Vp Vm ℓ)
        (mul_nonneg (linkSourceTwo_nonneg L a V Vp Vm ℓ) hHs)
    · exact le_of_eq (ite_eq_right h).symm

/-- **The combination of the changes of the link action of one coarse link at two matrices,
    at points of the chain.** For points of the chain with `|u|, |u + s| ≤ r_sf` and
    `|s|, |t| ≤ 2 r_sf` in every coordinate, `sqrt m (2 r_sf) ≤ 1 / 240`. -/
theorem abs_linkActM_combination_chainToFull_le (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
    (V_bg : Link4D Nf → carrierRange L) (a : ℝ) (ℓ : Link4D Nc)
    (δp δm : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) {r_sf : ℝ} (hrsf : 0 ≤ r_sf)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * (2 * r_sf) ≤ 1 / 240)
    (u s t : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ)
    (hu : ∀ i, |u i| ≤ r_sf) (hus : ∀ i, |u i + s i| ≤ r_sf)
    (hs : ∀ i, |s i| ≤ 2 * r_sf) (ht : ∀ i, |t i| ≤ 2 * r_sf) :
    |(linkActM L Nc Nf V_bg ℓ a δp
            (chainToFull L hNf z₀ r_in n H (fun i ↦ u i + s i + t i)) -
          linkActM L Nc Nf V_bg ℓ a δp (chainToFull L hNf z₀ r_in n H (fun i ↦ u i + s i))) +
        (linkActM L Nc Nf V_bg ℓ a δm (chainToFull L hNf z₀ r_in n H (fun i ↦ u i + t i)) -
          linkActM L Nc Nf V_bg ℓ a δm (chainToFull L hNf z₀ r_in n H u))| ≤
      (|a| * (120 * traceNorm L.repDim * 2 ^ 10 * Real.sqrt (blockFibreLieDim L : ℝ)) *
            ‖δp + δm‖ +
          |a| * (7200 * traceNorm L.repDim * 2 ^ 10 *
              Real.sqrt (blockFibreLieDim L : ℝ) ^ 2) * ‖δp - δm‖ *
            Real.sqrt (∑ i, s i ^ 2)) * Real.sqrt (∑ i, t i ^ 2) := by
  obtain ⟨U, hU⟩ : ∃ U : Fin (blockFibreDim L Nc Nf) → ℝ,
      U = chainToFull L hNf z₀ r_in n H u := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S' : Fin (blockFibreDim L Nc Nf) → ℝ,
      S' = chainToFull L hNf z₀ r_in n H s := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin (blockFibreDim L Nc Nf) → ℝ,
      T = chainToFull L hNf z₀ r_in n H t := ⟨_, rfl⟩
  have y2 : chainToFull L hNf z₀ r_in n H (fun i ↦ u i + s i) = U + S' := by
    rw [hU, hS']
    exact chainToFull_add L hNf z₀ r_in n H u s
  have y1 : chainToFull L hNf z₀ r_in n H (fun i ↦ u i + t i) = U + T := by
    rw [hU, hT]
    exact chainToFull_add L hNf z₀ r_in n H u t
  have y3 : chainToFull L hNf z₀ r_in n H (fun i ↦ u i + s i + t i) = U + S' + T := by
    have h := chainToFull_add L hNf z₀ r_in n H (fun i ↦ u i + s i) t
    rw [y2] at h
    rw [hT]
    exact h
  have h2r : (0 : ℝ) ≤ 2 * r_sf := by linarith
  have hU_b : ∀ j, |U j| ≤ 2 * r_sf := fun j ↦ by
    rw [hU]
    exact abs_chainToFull_le L hNf z₀ r_in n H h2r u (fun i ↦ (hu i).trans (by linarith)) j
  have hUS_b : ∀ j, |(U + S') j| ≤ 2 * r_sf := fun j ↦ by
    rw [← y2]
    exact abs_chainToFull_le L hNf z₀ r_in n H h2r _ (fun i ↦ (hus i).trans (by linarith)) j
  have hS_b : ∀ j, |S' j| ≤ 2 * r_sf := fun j ↦ by
    rw [hS']
    exact abs_chainToFull_le L hNf z₀ r_in n H h2r s hs j
  have hT_b : ∀ j, |T j| ≤ 2 * r_sf := fun j ↦ by
    rw [hT]
    exact abs_chainToFull_le L hNf z₀ r_in n H h2r t ht j
  have hρs : ∀ j, |S' j| ≤ Real.sqrt (∑ i, s i ^ 2) := fun j ↦ by
    have h := Real.abs_le_sqrt (Finset.single_le_sum
      (f := fun j' ↦ S' j' ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    rw [hS', sum_sq_chainToFull, ← hS'] at h
    exact h
  have hρt : ∀ j, |T j| ≤ Real.sqrt (∑ i, t i ^ 2) := fun j ↦ by
    have h := Real.abs_le_sqrt (Finset.single_le_sum
      (f := fun j' ↦ T j' ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    rw [hT, sum_sq_chainToFull, ← hT] at h
    exact h
  have hH := abs_sum_linkActM_combination_le L Nc Nf V_bg {ℓ} a (fun _ ↦ δp) (fun _ ↦ δm)
    U S' T h2r hr hU_b hUS_b hS_b hT_b (Real.sqrt_nonneg _) hρs (Real.sqrt_nonneg _) hρt
  rw [Finset.sum_singleton, Finset.sum_singleton] at hH
  rw [y3, y2, y1, ← hU]
  refine hH.trans (le_of_eq ?_)
  ring

/-- **THE PAIR SOURCE OF THE CHANGES OF THE CLASSICAL CHAIN AT THREE COARSE FIELDS, AT EVERY CUT
    OF THE SHELLS.** For ANY three coarse fields `V`, `Vp`, `Vm` and three points `x0`, `xp`,
    `xm` of the box of the radius `r_sf` of the chain, `sqrt m (2 r_sf) ≤ 1 / 240`, with
    `gp = cc Vp - cc V`, `gm = cc Vm - cc V`, `h = (xp - xm) / 2`, in the layers counted from
    the head and at every cut `m`: the increments of `gp`, `gm` from `xp`, `xm` to the points
    with the shells from `m` on moved to `x0 ± h` are together at most
    `1 / 2 ∑_{k ≥ m} shellSource k ‖xp + xm - 2 x0‖ on the shell k`, `shellSource` at the
    Euclidean distance of `xp` and `xm`. No hypothesis on the background. -/
theorem classicalChain_pair_source (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in n H) → G)
    (V Vp Vm : Link4D Nc → G) {r_sf : ℝ} (hrsf : 0 ≤ r_sf)
    (hr : Real.sqrt (blockFibreLieDim L : ℝ) * (2 * r_sf) ≤ 1 / 240)
    (x0 xp xm : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in n H) n) → ℝ)
    (hx0 : ∀ i, |x0 i| ≤ r_sf) (hxp : ∀ i, |xp i| ≤ r_sf) (hxm : ∀ i, |xm i| ≤ r_sf)
    (m : ℕ) :
    ((classicalChain L hNf z₀ r_in n H a_ker W_bg W_out Vp
            (hybrid (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) n)
              (Finset.Ico m (n + 1)) (fun i ↦ x0 i + (xp i - xm i) / 2) xp) -
          classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V
            (hybrid (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) n)
              (Finset.Ico m (n + 1)) (fun i ↦ x0 i + (xp i - xm i) / 2) xp)) -
        (classicalChain L hNf z₀ r_in n H a_ker W_bg W_out Vp xp -
          classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V xp)) +
      ((classicalChain L hNf z₀ r_in n H a_ker W_bg W_out Vm
            (hybrid (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) n)
              (Finset.Ico m (n + 1)) (fun i ↦ x0 i - (xp i - xm i) / 2) xm) -
          classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V
            (hybrid (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) n)
              (Finset.Ico m (n + 1)) (fun i ↦ x0 i - (xp i - xm i) / 2) xm)) -
        (classicalChain L hNf z₀ r_in n H a_ker W_bg W_out Vm xm -
          classicalChain L hNf z₀ r_in n H a_ker W_bg W_out V xm)) ≤
      1 / 2 * ∑ k ∈ Finset.Ico m (n + 1),
        shellSource L z₀ r_in a_ker
            (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H)) V Vp Vm
            (Real.sqrt (∑ i, (xp i - xm i) ^ 2)) k *
          layerNorm (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) n) k
            (fun i ↦ xp i + xm i - 2 * x0 i) := by
  have hlay : ∀ i, revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) n i < n + 1 :=
    fun i ↦ by
      change n - flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n i < n + 1
      omega
  have e : ∀ A B C' D' : ℝ, (-A - -B) + (-C' - -D') = -((A - B) + (C' - D')) :=
    fun _ _ _ _ ↦ by ring
  have hP := pairSource_sum_of_local
    (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) n) hlay (R := r_sf)
    (Hs := Real.sqrt (∑ i, (xp i - xm i) ^ 2)) hrsf
    (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in n H))
    (fun ℓ z ↦ -linkActM L Nc Nf
      (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out))
      ℓ a_ker ((carrierOnto L (Vp ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1)
      (chainToFull L hNf z₀ r_in n H z))
    (fun ℓ z ↦ -linkActM L Nc Nf
      (nonTreeBgToGroupField L (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out))
      ℓ a_ker ((carrierOnto L (Vm ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1)
      (chainToFull L hNf z₀ r_in n H z))
    (fun ℓ ↦ LinkEndAt z₀ r_in ℓ)
    (fun ℓ ↦ linkSourceOne L a_ker V Vp Vm ℓ) (fun ℓ ↦ linkSourceTwo L a_ker V Vp Vm ℓ)
    (fun ℓ _ ↦ linkSourceOne_nonneg L a_ker V Vp Vm ℓ)
    (fun ℓ _ ↦ linkSourceTwo_nonneg L a_ker V Vp Vm ℓ)
    (fun ℓ _ z z' h ↦ congrArg Neg.neg
      (linkActM_sub_chainToFull_congr L hNf z₀ r_in n H _ a_ker ℓ (carrierOnto L (V ℓ))
        (carrierOnto L (Vp ℓ)) z z' h))
    (fun ℓ _ z z' h ↦ congrArg Neg.neg
      (linkActM_sub_chainToFull_congr L hNf z₀ r_in n H _ a_ker ℓ (carrierOnto L (V ℓ))
        (carrierOnto L (Vm ℓ)) z z' h))
    (fun ℓ _ u s t hu hus hs ht ↦ by
      have h := abs_linkActM_combination_chainToFull_le L hNf z₀ r_in n H
        (nonTreeBgToGroupField L
          (patchNonTree hNf (puncturedAnnulus4D z₀ r_in n H) W_bg W_out)) a_ker ℓ
        ((carrierOnto L (Vp ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1)
        ((carrierOnto L (Vm ℓ)).1.1 - (carrierOnto L (V ℓ)).1.1) hrsf hr u s t hu hus hs ht
      rw [e, abs_neg]
      exact h)
    hx0 hxp hxm
    (fun ℓ _ ↦ Real.sqrt_le_sqrt (sum_sq_maskLayers_le _ _ fun i ↦ xp i - xm i)) (m := m)
  simp only [Finset.sum_neg_distrib] at hP
  rw [classicalChain_sub_eq_linkActM L hNf z₀ r_in n H a_ker W_bg W_out V Vp
      (hybrid (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) n)
        (Finset.Ico m (n + 1)) (fun i ↦ x0 i + (xp i - xm i) / 2) xp),
    classicalChain_sub_eq_linkActM L hNf z₀ r_in n H a_ker W_bg W_out V Vp xp,
    classicalChain_sub_eq_linkActM L hNf z₀ r_in n H a_ker W_bg W_out V Vm
      (hybrid (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in n H) n) n)
        (Finset.Ico m (n + 1)) (fun i ↦ x0 i - (xp i - xm i) / 2) xm),
    classicalChain_sub_eq_linkActM L hNf z₀ r_in n H a_ker W_bg W_out V Vm xm]
  unfold shellSource
  linarith [hP]

/-! ## Section 4. The growth points of the classical chain at coarse fields that differ on every
shell -/

/-- **THE GROWTH POINTS OF THE CLASSICAL CHAIN AT TWO COARSE FIELDS THAT DIFFER ON ANY SHELL.**
    Under the law of the radius there is `r_0 > 0`, at most `1 / 4032`, such that for every
    punctured ring group of `n + 2` shells with a clean collar, a coarse field `V` aligned
    with the background and ANY coarse field `V'`: two points `x`, `y` of the box from which
    the classical chains at `V'` and at `V` grow like `κ₀ / 4` times the square of the
    distance (`κ₀ = a_ker / (16 * 10 ^ 8)`) are, on the `m`-th shell from the inside, at most
    `sqrt (∑ (r ^ j shellForce j) ^ 2) / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)` apart, for every
    `r ≥ 1` with `ℓ₁ (r - r⁻¹) < κ₀ / 2` (`ℓ₁ = annulusCleanCrossConst a_ker 1`);
    `shellForce j` is `linkForceConst` times the sum of the distances of the two coarse
    matrices over the active coarse links with an end at the shell distance `r_in + j`. -/
theorem classicalFrames_displacement_of_shellForces (L : IsCompactConnectedSimpleLieGroup G)
    (hS : SharpChartConvexity L) (hlaw : RadiusNormaliserLaw L) :
  ∃ r_0 : ℝ, 0 < r_0 ∧
    r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
    r_0 ≤ 1 / 4032 ∧
    ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
      (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
      {a_ker r_sf r_plaq r_align : ℝ}
      (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
      (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
      (V V' : Link4D Nc → G),
      0 < a_ker →
      a_ker ≤ 1 →
      0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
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
      ∀ x y : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
        (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
        (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' x +
              a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - x i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' z) →
        (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V y +
              a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - y i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) →
        ∀ r : ℝ, 1 ≤ r →
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2 →
          ∀ m ≤ n + 1,
            layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                (n + 1 - m) x y ≤
              Real.sqrt (∑ j ∈ Finset.range (n + 1 + 1),
                (r ^ j * shellForce L z₀ r_in a_ker
                  (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) V V' j) ^ 2) /
                ((a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) := by
  obtain ⟨r_c, hrc_pos, hrc_lt, hrc_le, hcc⟩ :=
    classicalChainCouplingsSharp_of_radiusLaw L hS hlaw
  refine ⟨r_c, hrc_pos, hrc_lt, hrc_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r_plaq r_align W_bg W_out V V'
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
    x y hx hy hgx hgy r hr hδ m hm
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
  have hsmall2 : Real.sqrt (blockFibreLieDim L : ℝ) * (2 * r_sf) ≤ 1 / 240 := by
    have h := hrm_le.trans hrc_le
    linarith
  have hforce := layerForceOn_classicalChain_sub L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V V'
    hrsf_pos.le hsmall2
  have hminx : ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
      (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V x +
          (classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' x -
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V x) +
          a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - x i) ^ 2 ≤
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z +
          (classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' z -
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) := fun z hz ↦ by
    have h := hgx z hz
    linarith
  have hmain := chain_displacement_of_layer_forces
    (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1)) hlt
    (F₀ := classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V) hℓ₁ hr hF hforce hx hy
    hminx hgy hδ
  have h1 := hmain m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  rw [layerDist_revLay _ hlayK hm] at h1
  exact h1

/-- **THE SECOND DIFFERENCE OF THE GROWTH POINTS OF THE CLASSICAL CHAIN AT THREE COARSE FIELDS
    THAT DIFFER ON ANY SHELL.** The statement `ClassicalFrameSecondDifferenceSharp` of root
    2177 for ANY two coarse fields `Vp`, `Vm` beside `V`: on the `m`-th shell from the inside
    the second difference `xp + xm - 2 x0` of three growth points has the length at most the
    root of the sum over the shells `j` of the squares of `r ^ j` times
    `classicalThirdConst (η (j - 1) ^ 2 + η j ^ 2 + η (j + 1) ^ 2) + shellSource j`, divided by
    `(κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m`; `η j` is the length of `(xp - xm) / 2` on the `j`-th shell
    and `shellSource j` is taken at the Euclidean distance of `xp` and `xm`. -/
theorem classicalFrames_secondDifference_of_shellSources
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L)
    (hlaw : RadiusNormaliserLaw L) :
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
                  shellSource L z₀ r_in a_ker
                    (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) V Vp Vm
                    (Real.sqrt (∑ i, (xp i - xm i) ^ 2)) j)) ^ 2) /
                ((a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) := by
  obtain ⟨r_c, hrc_pos, hrc_lt, hrc_le, hcc⟩ :=
    classicalChainCouplingsSharp_of_radiusLaw L hS hlaw
  refine ⟨r_c, hrc_pos, hrc_lt, hrc_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r_plaq r_align ρ W_bg W_out V Vp Vm
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hsmall hr_cap hcollar_cap hplaq_col halign
    hρ x0 xp xm hx0 hxp hxm hh hg0 hgp hgm r hr hδ m hm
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
  have hsub : ∀ y : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
      (∀ i, y i ∈ Set.Icc (-r_sf + ρ) (r_sf - ρ)) → ∀ i, |y i| ≤ r_sf := fun y hy i ↦
    abs_le.mpr ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
  have hsmall2 : Real.sqrt (blockFibreLieDim L : ℝ) * (2 * r_sf) ≤ 1 / 240 := by
    have h42 := radBall_le L.hrepDim
    linarith
  have hminp : ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
      (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V xp +
          (classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vp xp -
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V xp) +
          a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - xp i) ^ 2 ≤
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z +
          (classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vp z -
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) := fun z hz ↦ by
    have h := hgp z hz
    linarith
  have hminm : ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
      (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V xm +
          (classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vm xm -
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V xm) +
          a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - xm i) ^ 2 ≤
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z +
          (classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vm z -
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) := fun z hz ↦ by
    have h := hgm z hz
    linarith
  have hmain := chain_second_difference_of_sources
    (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1)) hlt
    (E0 := classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V)
    (gp := fun z ↦ classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vp z -
      classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z)
    (gm := fun z ↦ classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out Vm z -
      classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z)
    (C₃ := classicalThirdConst L a_ker)
    (γ := shellSource L z₀ r_in a_ker
      (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)) V Vp Vm
      (Real.sqrt (∑ i, (xp i - xm i) ^ 2)))
    (κ := a_ker / (16 * 10 ^ 8)) (a := -r_sf) (b := r_sf) (ρ := ρ) (x0 := x0) (xp := xp)
    (xm := xm) hℓ₁ hr hF (classicalThirdConst_nonneg L a_ker) hρ
    (classicalChain_mixedThird_on_box L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V hbg
      hrsf_pos.le hsmall)
    hx0 hxp hxm hh hg0 hminp hminm
    (fun m' _ ↦ classicalChain_pair_source L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V Vp Vm
      hrsf_pos.le hsmall2 x0 xp xm (hsub x0 hx0) (hsub xp hxp) (hsub xm hxm) m')
    hδ
  have h1 := hmain m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have e : layerNorm (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
        (n + 1)) m (fun i ↦ xp i + xm i - 2 * x0 i) =
      layerNorm (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) (n + 1 - m)
        (fun i ↦ xp i + xm i - 2 * x0 i) := by
    unfold layerNorm
    exact layerDist_revLay _ hlayK hm _ _
  rw [e] at h1
  exact h1

end

end Aperanton.ClassicalChainOfARingGroupAtCoarseFieldsThatDifferOnEveryShellForcesAndSources4D
