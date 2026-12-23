/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MixedThirdDifferenceOfTheClassicalPartOfTheChartWithAConstantFreeOfTheLattice4D
import Aperanton.PickupsOfTheInnerAndOfTheOuterShellsOfACleanRingGroupAndTheirCovariance4D
import Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtSharpnessOne4D
/-!
# The shell couplings of the classical chain, and its change with the innermost coarse links

Namespace
`Aperanton.ShellCouplingsOfTheClassicalChainAndItsChangeWithTheInnermostCoarseLinks4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`LayerCrossOn`, `setLayer`, `setLayer_mem` (root 2085); `layerCrossOn_flatChain`,
`chainCoupling`, `flatLay`, `flatHead_setLayer_other` (root 2098); `revLay`, `setLayer_revLay`
(root 2102); `puncturedChart_flatChainConvex_sharp` (root 2133);
`puncturedChart_centred_chains_approx_four` (root 2149); `annulusCleanCrossConst_mul`
(root 2108); `classicalChain` (root 2115); `classicalChain_eq_fullClassical`, `chainToFull`
(root 2171); `puncturedField_eq_of_inner` (root 2154); `stapledLinkAct_congr_of_twoBlocks`
(root 1052); `fullClassical` (root 2141).

## What it proves

1. `layerCrossOn_of_dial_limit`: if for every `η > 0` there is a dial `β > 0` at which `F β`
   has the couplings `β ℓ` of its layers on a box and is within `η β` of `β w` there, then
   `w` has the couplings `ℓ`. `layerCrossOn_sub_const`, `chainCoupling_mul`.
2. `ClassicalChainCouplingsSharp L`: for every punctured ring group of `n + 2` shells with a
   clean collar and a coarse field aligned with the background, the classical chain has on its
   box the couplings `chainCoupling (annulusCleanCrossConst L a_ker 1)`: zero between layers
   that are not neighbours, a constant with no coupling and no number of shells between
   neighbours. `classicalChainCouplingsSharp_of_radiusLaw`: it holds for a group with
   `SharpChartConvexity` and the law of the radius. `su2_classicalChainCouplingsSharp`: SU(2).
3. `classicalChain_sub_congr_head`: for two coarse fields that agree on every coarse link whose
   greatest shell distance is not `r_in`, the difference of the two classical chains takes the
   same value at two points with the same head; no hypothesis on the background.
   `classicalChain_sub_setLayer_revLay`: in the layers counted from the head, a change of a
   layer `k ≠ 0` leaves that difference unchanged.

## The fields it works towards

Statement 2 concludes the hypothesis `hchain` of `layerForceOn_secondDiff` and of
`second_difference_of_chain_growth_points` (root 2162) for `E0` the classical chain, in the
layers of the flat chain (`layerCrossOn_revLay` of root 2102 turns it to the layers counted
from the head). `classicalChain_sub_setLayer_revLay` concludes the hypotheses `hgp` and `hgm`
of `second_difference_of_chain_growth_points` for the changes of the classical chain between
three coarse fields. Through root 2162 both work towards the second differences of the frames
of three coarse fields and the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

1: every finite index type, every assignment of layers. 2: groups with `SharpChartConvexity`
and the law of the radius (SU(2) has both); punctured ring groups of `n + 2` shells with a
clean collar; `0 < a_ker ≤ 1`. 3: every compact connected simple Lie group, every punctured
ring group of `n + 2` shells, every background.
-/

set_option autoImplicit false

namespace Aperanton.ShellCouplingsOfTheClassicalChainAndItsChangeWithTheInnermostCoarseLinks4D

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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The couplings of the layers pass to the part linear in the dial -/

section Limit

variable {ι : Type*} [Fintype ι]

/-- **THE PART LINEAR IN THE DIAL INHERITS THE COUPLINGS OF THE LAYERS.** If for every `η > 0`
    there is a dial `β > 0` at which `F β` has the couplings `β ℓ` of its layers on the box and
    is within `η β` of `β w` on the box, then `w` has the couplings `ℓ`. -/
theorem layerCrossOn_of_dial_limit (lay : ι → ℕ) {a b : ℝ} {F : ℝ → (ι → ℝ) → ℝ}
    {w : (ι → ℝ) → ℝ} {ℓ : ℕ → ℕ → ℝ}
    (h : ∀ η : ℝ, 0 < η → ∃ β : ℝ, 0 < β ∧
      LayerCrossOn lay a b (F β) (fun k j ↦ β * ℓ k j) ∧
      ∀ x : ι → ℝ, (∀ i, x i ∈ Set.Icc a b) → |F β x - β * w x| ≤ η * β) :
    LayerCrossOn lay a b w ℓ := by
  intro k j hjk z u u' v v' hz hu hu' hv hv'
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨β, hβ, hcross, hF⟩ := h (ε / 4) (by linarith)
  have a1 := abs_le.mp (hF _ (setLayer_mem lay k (setLayer_mem lay j hz hv') hu'))
  have a2 := abs_le.mp (hF _ (setLayer_mem lay k (setLayer_mem lay j hz hv') hu))
  have a3 := abs_le.mp (hF _ (setLayer_mem lay k (setLayer_mem lay j hz hv) hu'))
  have a4 := abs_le.mp (hF _ (setLayer_mem lay k (setLayer_mem lay j hz hv) hu))
  have hc := abs_le.mp (hcross k j hjk z u u' v v' hz hu hu' hv hv')
  have hX : |β * ((w (setLayer lay k (setLayer lay j z v') u') -
          w (setLayer lay k (setLayer lay j z v') u)) -
        (w (setLayer lay k (setLayer lay j z v) u') -
          w (setLayer lay k (setLayer lay j z v) u)))| ≤
      β * (ℓ k j * layerDist lay k u' u * layerDist lay j v' v + ε) := by
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, hc.1, hc.2]
  rw [abs_mul, abs_of_pos hβ] at hX
  exact le_of_mul_le_mul_left hX hβ

/-- A constant taken from a function keeps the couplings of its layers. -/
theorem layerCrossOn_sub_const (lay : ι → ℕ) {a b : ℝ} {F : (ι → ℝ) → ℝ} {ℓ : ℕ → ℕ → ℝ}
    (hF : LayerCrossOn lay a b F ℓ) (c : ℝ) : LayerCrossOn lay a b (fun z ↦ F z - c) ℓ := by
  intro k j hjk z u u' v v' hz hu hu' hv hv'
  have h := hF k j hjk z u u' v v' hz hu hu' hv hv'
  have e : ((F (setLayer lay k (setLayer lay j z v') u') - c) -
        (F (setLayer lay k (setLayer lay j z v') u) - c)) -
      ((F (setLayer lay k (setLayer lay j z v) u') - c) -
        (F (setLayer lay k (setLayer lay j z v) u) - c)) =
      (F (setLayer lay k (setLayer lay j z v') u') -
          F (setLayer lay k (setLayer lay j z v') u)) -
        (F (setLayer lay k (setLayer lay j z v) u') -
          F (setLayer lay k (setLayer lay j z v) u)) := by ring
  change |((F (setLayer lay k (setLayer lay j z v') u') - c) -
        (F (setLayer lay k (setLayer lay j z v') u) - c)) -
      ((F (setLayer lay k (setLayer lay j z v) u') - c) -
        (F (setLayer lay k (setLayer lay j z v) u) - c))| ≤ _
  rw [e]
  exact h

end Limit

/-- The coupling of a chain at a multiple of a constant. -/
theorem chainCoupling_mul (β c : ℝ) (k j : ℕ) :
    chainCoupling (β * c) k j = β * chainCoupling c k j := by
  unfold chainCoupling
  by_cases h : k = j + 1 ∨ j = k + 1
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-! ## Section 2. The couplings of the shells of the classical chain -/

/-- **THE STATEMENT ON THE COUPLINGS OF THE SHELLS OF THE CLASSICAL CHAIN OF A CLEAN RING
    GROUP.** There is `r_0 > 0`, at most `1 / 4032`, such that for every punctured ring group
    of `n + 2` shells with a clean collar and a coarse field aligned with the background, the
    centred classical part of the chain has, on the box of the radius `r_sf`, the couplings
    `chainCoupling (annulusCleanCrossConst a_ker 1)` of its layers: zero between layers that
    are not neighbours, and a constant that holds no coupling and no number of shells between
    neighbours. -/
def ClassicalChainCouplingsSharp (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
  ∃ r_0 : ℝ, 0 < r_0 ∧
    r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
    r_0 ≤ 1 / 4032 ∧
    ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
      (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
      {a_ker r_sf r_plaq r_align : ℝ}
      (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
      (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
      (V : Link4D Nc → G),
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
      LayerCrossOn (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
        (-r_sf) r_sf (classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V)
        (chainCoupling (annulusCleanCrossConst L a_ker 1))

/-- **UNDER THE LAW OF THE RADIUS THE CLASSICAL CHAIN HAS THE COUPLINGS OF A CHAIN.** -/
theorem classicalChainCouplingsSharp_of_radiusLaw (L : IsCompactConnectedSimpleLieGroup G)
    (hS : SharpChartConvexity L) (hlaw : RadiusNormaliserLaw L) :
    ClassicalChainCouplingsSharp L := by
  obtain ⟨r_a, hra_pos, hra_lt, -, hchain⟩ := puncturedChart_flatChainConvex_sharp L hS
  refine ⟨min r_a (1 / 4032), lt_min hra_pos (by norm_num),
    (min_le_left _ _).trans_lt hra_lt, min_le_right _ _, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r_plaq r_align W_bg W_out V
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
  have hd2 : (2 : ℝ) ≤ (L.repDim : ℝ) := by exact_mod_cast L.hrepDim
  have hbox : 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ≤ 1 / 2016 := by
    have h := hrm_le.trans (min_le_right _ _)
    linarith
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
  refine layerCrossOn_of_dial_limit
    (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
    (F := fun β z ↦
      (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
            (flatHead (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) z) +
          flatLayeredDensity (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
            (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (n + 1) 0 z) -
        (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
            (flatHead (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) (fun _ ↦ 0)) +
          flatLayeredDensity (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
            (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (n + 1) 0 (fun _ ↦ 0))) ?_
  intro η hη
  obtain ⟨β, hβ4, -, happV⟩ := puncturedChart_centred_chains_approx_four L hlaw hNf z₀ r_in n H
    W_bg W_out V V ha_pos hrsf_pos.le hbox hbg (fun _ _ ↦ rfl) η hη
  have hβ : 0 < β := pos_of_four_le_mul ha_pos hβ4
  obtain ⟨-, hℓ_nn, -, -, -, -, hX⟩ := hchain hNf z₀ r_in n H W_bg W_out V
    ha_pos ha_max hβ4 hrsf_pos hrplaq hralign (hrm_le.trans (min_le_left _ _)) hr_cap
    hcollar_cap hplaq_col halign
  refine ⟨β, hβ, ?_, happV⟩
  have h1 := layerCrossOn_flatChain hℓ_nn
    (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
    (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V) 0 (n + 1)
    (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V) hX
  have h2 := layerCrossOn_sub_const _ h1
    (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
        (flatHead (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) (fun _ ↦ 0)) +
      flatLayeredDensity (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
        (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
        (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
        (n + 1) 0 (fun _ ↦ 0))
  have e : chainCoupling (annulusCleanCrossConst L (a_ker * β) β) =
      fun k j ↦ β * chainCoupling (annulusCleanCrossConst L a_ker 1) k j := by
    funext k j
    rw [annulusCleanCrossConst_mul, chainCoupling_mul]
  rw [e] at h2
  exact h2

/-- **SU(2): THE CLASSICAL CHAIN HAS THE COUPLINGS OF A CHAIN.** -/
theorem su2_classicalChainCouplingsSharp :
    ClassicalChainCouplingsSharp su2IsCompactConnectedSimpleLieGroup :=
  classicalChainCouplingsSharp_of_radiusLaw su2IsCompactConnectedSimpleLieGroup
    su2_sharpChartConvexity su2_radiusNormaliserLaw

/-! ## Section 3. The change of the classical chain with the innermost coarse links -/

/-- **THE DIFFERENCE OF THE CLASSICAL CHAINS AT TWO COARSE FIELDS READS THE HEAD ALONE.** For
    two coarse fields that agree on every coarse link whose greatest shell distance is not
    `r_in`, and two points of the chain with the same head: the difference of the two classical
    chains takes the same value at the two points. No hypothesis on the background. -/
theorem classicalChain_sub_congr_head (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
    (V V' : Link4D Nc → G)
    (hV : ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → V' ℓ = V ℓ)
    (z z' : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ)
    (hz : flatHead (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) z =
      flatHead (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) z') :
    classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' z -
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z =
      classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' z' -
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z' := by
  have hidx : ∀ i : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)),
      i.val + flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) n <
        flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) → z i = z' i := by
    intro i hi
    have hlt : i.val < puncturedShellDim4D L hNf z₀ r_in (n + 1) H (n + 1) := by
      have e : flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) =
          puncturedShellDim4D L hNf z₀ r_in (n + 1) H (n + 1) +
            flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) n := rfl
      omega
    have h := congrFun hz ⟨i.val, hlt⟩
    exact h
  have hdiff : ∀ y : Fin (blockFibreDim L Nc Nf) → ℝ,
      fullClassical L Nc Nf
          (nonTreeBgToGroupField L
            (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out))
          (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H))
          (fun ℓ ↦ carrierOnto L (V' ℓ)) a_ker y -
        fullClassical L Nc Nf
          (nonTreeBgToGroupField L
            (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out))
          (regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H))
          (fun ℓ ↦ carrierOnto L (V ℓ)) a_ker y =
      -∑ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
        (stapledLinkAct (matrixPlaq L) a_ker
            (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L
                (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) y) ℓ
            (carrierOnto L (V' ℓ)) -
          stapledLinkAct (matrixPlaq L) a_ker
            (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L
                (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) y) ℓ
            (carrierOnto L (V ℓ))) := by
    intro y
    unfold fullClassical fullWords
    rw [Finset.sum_sub_distrib]
    ring
  have hterm : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
      stapledLinkAct (matrixPlaq L) a_ker
            (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L
                (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out))
              (chainToFull L hNf z₀ r_in (n + 1) H z)) ℓ (carrierOnto L (V' ℓ)) -
          stapledLinkAct (matrixPlaq L) a_ker
            (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L
                (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out))
              (chainToFull L hNf z₀ r_in (n + 1) H z)) ℓ (carrierOnto L (V ℓ)) =
        stapledLinkAct (matrixPlaq L) a_ker
            (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L
                (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out))
              (chainToFull L hNf z₀ r_in (n + 1) H z')) ℓ (carrierOnto L (V' ℓ)) -
          stapledLinkAct (matrixPlaq L) a_ker
            (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L
                (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out))
              (chainToFull L hNf z₀ r_in (n + 1) H z')) ℓ (carrierOnto L (V ℓ)) := by
    intro ℓ _
    by_cases hℓ : coarseLinkMaxShellDist z₀ ℓ = r_in
    · have hU : ∀ e : Link4D Nf,
          (fineBlock4D hNf e.1 = ℓ.1 ∨ fineBlock4D hNf e.1 = shiftSite4D ℓ.1 ℓ.2) →
          blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L
                (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out))
              (chainToFull L hNf z₀ r_in (n + 1) H z) e =
            blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L
                (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out))
              (chainToFull L hNf z₀ r_in (n + 1) H z') e := by
        intro e he
        have hmax : siteInfDist z₀ (fineBlock4D hNf e.1) ≤ coarseLinkMaxShellDist z₀ ℓ := by
          rcases he with he | he
          · rw [he]
            exact le_max_left _ _
          · rw [he]
            exact le_max_right _ _
        exact puncturedField_eq_of_inner L hNf z₀ r_in (n + 1) H _ n z z' hidx e (by omega)
      rw [stapledLinkAct_congr_of_twoBlocks hNf (matrixPlaq L) a_ker ℓ hU
          (carrierOnto L (V' ℓ)),
        stapledLinkAct_congr_of_twoBlocks hNf (matrixPlaq L) a_ker ℓ hU (carrierOnto L (V ℓ))]
    · rw [hV ℓ hℓ, sub_self, sub_self]
  have hsum := Finset.sum_congr rfl hterm
  have d1 := hdiff (chainToFull L hNf z₀ r_in (n + 1) H z)
  have d2 := hdiff (chainToFull L hNf z₀ r_in (n + 1) H z')
  rw [classicalChain_eq_fullClassical, classicalChain_eq_fullClassical,
    classicalChain_eq_fullClassical, classicalChain_eq_fullClassical]
  linarith

/-- **THE DIFFERENCE OF THE CLASSICAL CHAINS AT TWO COARSE FIELDS UNDER A CHANGE OF A LAYER
    THAT IS NOT THE HEAD.** In the layers counted from the head: a change of a layer `k ≠ 0`
    does not change the difference of the classical chains at two coarse fields that agree off
    the innermost shell distance. -/
theorem classicalChain_sub_setLayer_revLay (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) (a_ker : ℝ)
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
    (V V' : Link4D Nc → G)
    (hV : ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → V' ℓ = V ℓ)
    {k : ℕ} (hk : k ≠ 0)
    (z v : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ) :
    classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V'
          (setLayer (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
            (n + 1)) k z v) -
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V
          (setLayer (revLay (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
            (n + 1)) k z v) =
      classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' z -
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z := by
  refine classicalChain_sub_congr_head L hNf z₀ r_in n H a_ker W_bg W_out V V' hV _ z ?_
  by_cases hkn : k ≤ n + 1
  · rw [setLayer_revLay _ (flatLay_le (n + 1)) hkn,
      flatHead_setLayer_other (n + 1) (n + 1 - k) (by omega)]
  · rw [setLayer_revLay_of_lt _ (by omega)]

end

end Aperanton.ShellCouplingsOfTheClassicalChainAndItsChangeWithTheInnermostCoarseLinks4D
