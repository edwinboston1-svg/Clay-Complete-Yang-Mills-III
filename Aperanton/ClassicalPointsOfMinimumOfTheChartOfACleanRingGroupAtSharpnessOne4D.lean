/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
import Aperanton.PointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFieldsAtSharpnessOne4D
import Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
/-!
# Classical points of minimum of the chart of a clean ring group at the sharpness one

Namespace
`Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtSharpnessOne4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`RadiusNormaliserLaw`, `regional_normaliser_law`, `classicalChain` of root 2115;
`puncturedChart_classical_minimiser_displacement_of_centred_sharp` of the module before;
`SharpChartConvexity` of root 2132.

## What it proves

1. `puncturedChart_centred_chains_approx_four`: the statement of root 2115 on the centred
   chains with its coupling at least `4 / a_ker`: under the law of the radius, for every
   `η > 0` there is `β` with `a_ker β ≥ 4` at which the two centred chains are within `η β`
   of `β` times their centred classical parts (`β = max (4 / a_ker) (C / η)`,
   `C = card (active links) (21 / 2 + 11 / 32) + 49 |Λ| m log 2`).
2. `ClassicalMinimiserDisplacementSharp L`: the statement `ClassicalMinimiserDisplacement` of
   root 2115 with the window `0 < a_ker ≤ 1`, the cap `a_ker / 10 ^ 18` and the classical
   modulus `κ₀ = a_ker / (16 * 10 ^ 8)`.
   `classicalMinimiserDisplacementSharp_of_radiusLaw`: it holds for a group with
   `SharpChartConvexity` and the law of the radius.
   `su2_classicalMinimiserDisplacementSharp`: it holds for SU(2).

The proofs are those of root 2115, read from the library and patched (`sharpen2.cjs`).

## The fields it works towards

The calls `hdisp` of `classical_minimum_near_zero` (root 2124) and of
`stencil_point_at_exactFrame` (root 2127) at a sharpness of the order one: the frames of the
hypotheses `hsup` (root 2141) and `hchart` of the law in the dial (root 2066).

## Domain of the theorems

Statement 1: groups with the law of the radius; every `a_ker > 0`. Statement 2: groups with
`SharpChartConvexity` and the law of the radius (SU(2) has both); punctured ring groups of
`n + 2` shells with a clean collar; `0 < a_ker ≤ 1`.
-/

set_option autoImplicit false

namespace Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtSharpnessOne4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton.ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFields4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupFromTheCentredPotentials4D
open Aperanton.RegionalChartPotentialInTheDialFromALawOfTheNormalisersOfItsCoarseLinks4D
open Aperanton.ChartPotentialOfSU2InTheDialAndItsClassicalPointsOfMinimumAtTwoCoarseFields4D
open Aperanton.PointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFieldsAtSharpnessOne4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
open Aperanton.FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D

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
open Aperanton.RadiusOfThePathsAsATermOnAGaugeBall4D

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The centred chains at a coupling with `a_ker β ≥ 4` -/

/-- **THE CENTRED CHAINS OF THE CHART POTENTIAL OF A PUNCTURED RING GROUP ARE THE COUPLING TIMES
    THEIR CLASSICAL PARTS, UP TO `η β`.** Under the law of the radius: a background whose mean
    over the pairs of the paths of every active coarse link is at least `1`, the box of the
    radius `r_sf` with `2 (sqrt m r_sf) ≤ 1 / 2016`, two coarse fields that agree off the
    innermost shell distance: for every `η > 0` there is `β`, `a_ker β ≥ 4` at which the chain
    at `V'` and the chain at `V`, each less its value at zero, are within `η β` of `β` times
    the centred classical parts. This is the hypothesis on the potentials of root 2110. -/
theorem puncturedChart_centred_chains_approx_four (L : IsCompactConnectedSimpleLieGroup G)
    (hlaw : RadiusNormaliserLaw L) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (r_in n : ℕ)
    (H : Finset (Site4D Nc)) {a_ker r_sf : ℝ}
    (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
    (V V' : Link4D Nc → G)
    (ha_pos : 0 < a_ker) (hrsf : 0 ≤ r_sf)
    (hbox : 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r_sf) ≤ 1 / 2016)
    (hbg : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
      1 ≤ pathPairMean (matrixPlaq L)
        (nonTreeBgToGroupField L
          (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ)
    (hV : ∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → V' ℓ = V ℓ) :
    let D := puncturedShellDim4D L hNf z₀ r_in (n + 1) H
    ∀ η : ℝ, 0 < η → ∃ β : ℝ, 4 ≤ a_ker * β ∧
      (∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        |((puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
              (flatHead D (n + 1) z) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 z) -
          (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
              (flatHead D (n + 1) (fun _ ↦ 0)) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 (fun _ ↦ 0))) -
            β * classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' z| ≤ η * β) ∧
      (∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        |((puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
              (flatHead D (n + 1) z) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 z) -
          (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
              (flatHead D (n + 1) (fun _ ↦ 0)) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 (fun _ ↦ 0))) -
            β * classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z| ≤ η * β) := by
  intro D η hη
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hC0 : 0 ≤ ((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)).card : ℝ) *
        (21 / 2 + 11 / 32) +
        ((49 * (puncturedAnnulus4D z₀ r_in (n + 1) H).card * blockFibreLieDim L : ℕ) : ℝ) *
          Real.log 2 :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
      (mul_nonneg (Nat.cast_nonneg _) hl2)
  refine ⟨max (4 / a_ker)
    ((((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)).card : ℝ) *
        (21 / 2 + 11 / 32) +
        ((49 * (puncturedAnnulus4D z₀ r_in (n + 1) H).card * blockFibreLieDim L : ℕ) : ℝ) *
          Real.log 2) / η),
    (by
      calc (4 : ℝ) = a_ker * (4 / a_ker) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) ha_pos.le), ?_, ?_⟩
  all_goals
    intro z hz
    have hβ2 : 2 ≤ a_ker * max (4 / a_ker)
        ((((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)).card : ℝ) *
            (21 / 2 + 11 / 32) +
            ((49 * (puncturedAnnulus4D z₀ r_in (n + 1) H).card * blockFibreLieDim L : ℕ) : ℝ) *
              Real.log 2) / η) := by
      calc (2 : ℝ) ≤ 4 := by norm_num
        _ = a_ker * (4 / a_ker) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) ha_pos.le
    have hβC : ((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)).card : ℝ) *
          (21 / 2 + 11 / 32) +
          ((49 * (puncturedAnnulus4D z₀ r_in (n + 1) H).card * blockFibreLieDim L : ℕ) : ℝ) *
            Real.log 2 ≤
        η * max (4 / a_ker)
          ((((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)).card : ℝ) *
              (21 / 2 + 11 / 32) +
              ((49 * (puncturedAnnulus4D z₀ r_in (n + 1) H).card * blockFibreLieDim L : ℕ) : ℝ) *
                Real.log 2) / η) := by
      calc ((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)).card : ℝ) *
            (21 / 2 + 11 / 32) +
            ((49 * (puncturedAnnulus4D z₀ r_in (n + 1) H).card * blockFibreLieDim L : ℕ) : ℝ) *
              Real.log 2
          = η * ((((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)).card : ℝ) *
              (21 / 2 + 11 / 32) +
              ((49 * (puncturedAnnulus4D z₀ r_in (n + 1) H).card * blockFibreLieDim L : ℕ) : ℝ) *
                Real.log 2) / η) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hη.le
    generalize max (4 / a_ker)
      ((((regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H)).card : ℝ) *
          (21 / 2 + 11 / 32) +
          ((49 * (puncturedAnnulus4D z₀ r_in (n + 1) H).card * blockFibreLieDim L : ℕ) : ℝ) *
            Real.log 2) / η) = β at hβ2 hβC ⊢
    have hlaw' : ∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
        |Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
              (regChartField L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) ℓ) -
            Real.log (stapledLinkNorm (carrierRange L) (matrixPlaq L) (a_ker * β)
              (regChartField L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out 0) ℓ) -
            β * (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker W_bg W_out ℓ
                (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) -
              radiusTerm L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker W_bg W_out ℓ 0)| ≤
          21 / 2 + 11 / 32 :=
      fun ℓ hℓ ↦ regional_normaliser_law L hlaw hNf
        (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out ℓ
        (hbg ℓ hℓ) hrsf hbox hβ2
        (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))
        (fun i ↦ hz (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))
  · -- the chain at the second coarse field, with the couplings of the first
    have key := abs_regStapledChartNegLogDensity_centred_sub_le L hNf
      (puncturedAnnulus4D z₀ r_in (n + 1) H)
      (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker W_bg W_out) W_bg W_out V'
      (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) hlaw'
    have hA_eq : ∀ k < n + 1,
        puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V' k =
          puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V k :=
      fun k hk ↦ funext fun y ↦ funext fun x ↦
        puncturedLayerCoupling_congr_coarse L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out
          hV hk y x
    have hB_eq : puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V' =
        puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V :=
      funext fun x₀ ↦
        puncturedOuterPot_congr_coarse L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out hV x₀
    have hdens : flatLayeredDensity D
          (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
          (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
          (n + 1) 0 =
        flatLayeredDensity D
          (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
          (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
          (n + 1) 0 :=
      (flatLayeredDensity_congr_couplings D
        (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V') 0
        (n + 1) hA_eq).trans
        (flatLayeredDensity_congr D
          (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
          (B := fun _ ↦
            puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
          (B' := fun _ ↦
            puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
          (t := 0) (t' := 0) hB_eq (n + 1))
    have e1 : regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * β) β W_bg W_out V'
          (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) =
        puncturedExtConst L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V' +
          puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
              (flatHead D (n + 1) z) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
              (n + 1) 0 z :=
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀
        r_in (n + 1) H (a_ker * β) β W_bg W_out V' z
    have e0 : regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * β) β W_bg W_out V'
          0 =
        puncturedExtConst L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V' +
          puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
              (flatHead D (n + 1) (fun _ ↦ 0)) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
              (n + 1) 0 (fun _ ↦ 0) :=
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀
        r_in (n + 1) H (a_ker * β) β W_bg W_out V' (fun _ ↦ 0)
    have hcen : ((puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
            (flatHead D (n + 1) z) +
          flatLayeredDensity D
            (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (n + 1) 0 z) -
        (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
            (flatHead D (n + 1) (fun _ ↦ 0)) +
          flatLayeredDensity D
            (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (n + 1) 0 (fun _ ↦ 0))) =
        regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * β) β W_bg W_out V'
          (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) -
        regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * β) β W_bg W_out V'
          0 := by
      rw [e1, e0, congrFun hdens z, congrFun hdens (fun _ ↦ 0)]
      ring
    rw [hcen]
    unfold classicalChain
    exact key.trans hβC
  · -- the chain at the first coarse field
    have key := abs_regStapledChartNegLogDensity_centred_sub_le L hNf
      (puncturedAnnulus4D z₀ r_in (n + 1) H)
      (radiusTerm L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker W_bg W_out) W_bg W_out V
      (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) hlaw'
    have e1 : regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * β) β W_bg W_out V
          (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) =
        puncturedExtConst L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V +
          puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
              (flatHead D (n + 1) z) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 z :=
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀
        r_in (n + 1) H (a_ker * β) β W_bg W_out V z
    have e0 : regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * β) β W_bg W_out V
          0 =
        puncturedExtConst L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V +
          puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
              (flatHead D (n + 1) (fun _ ↦ 0)) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 (fun _ ↦ 0) :=
      regStapledChartNegLogDensity_punctured_eq_flatLayered L hNf z₀
        r_in (n + 1) H (a_ker * β) β W_bg W_out V (fun _ ↦ 0)
    have hcen : ((puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
            (flatHead D (n + 1) z) +
          flatLayeredDensity D
            (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (n + 1) 0 z) -
        (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
            (flatHead D (n + 1) (fun _ ↦ 0)) +
          flatLayeredDensity D
            (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (n + 1) 0 (fun _ ↦ 0))) =
        regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * β) β W_bg W_out V
          (fun i ↦ z (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) -
        regStapledChartNegLogDensity L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H)
          (a_ker * β) β W_bg W_out V
          0 := by
      rw [e1, e0]
      ring
    rw [hcen]
    unfold classicalChain
    exact key.trans hβC

/-! ## Section 2. The classical points of minimum of the chart of a clean ring group -/

/-- **THE STATEMENT ON THE CLASSICAL POINTS OF MINIMUM OF THE CHART OF A CLEAN RING GROUP AT TWO
    COARSE FIELDS, WITH NO HYPOTHESIS ON THE POTENTIALS.** There is `r_0 > 0`, at most
    `1 / 4032`, such that for every punctured ring group of `n + 2` shells with a clean collar
    (the hypotheses of root 1988, which hold no coupling) and two coarse fields `V`, `V'`,
    both aligned with the background, that agree off the innermost shell distance: for
    `κ₀ = a_ker / (16 * 10 ^ 8)`, `ℓ₁ = annulusCleanCrossConst a_ker 1` and
    every `r ≥ 1` with `ℓ₁ (r - r⁻¹) < κ₀ / 2`, the centred classical parts of the chains at
    `V'` and at `V` have points of minimum `x`, `y` of the box, from which they grow like
    `κ₀ / 4` times the square of the distance, and on the `m`-th shell from the inside
    `layerDist (n + 1 - m) x y ≤
    innerCoarseCrossConst a_ker V V' / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`. -/
def ClassicalMinimiserDisplacementSharp (L : IsCompactConnectedSimpleLieGroup G) : Prop :=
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
      (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L
                (patchNonTree hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
              carrierOnto L (V' ℓ)).1.1) - 1) ≤ 2 * r_align) →
      (∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → V' ℓ = V ℓ) →
      let D := puncturedShellDim4D L hNf z₀ r_in (n + 1) H
      ∀ r : ℝ, 1 ≤ r →
        annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) < a_ker / (16 * 10 ^ 8) / 2 →
        ∃ x y : Fin (flatDim D (n + 1)) → ℝ,
          (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) ∧ (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) ∧
          (∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' x +
                a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - x i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' z) ∧
          (∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V y +
                a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - y i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) ∧
          ∀ m ≤ n + 1, layerDist (flatLay D (n + 1)) (n + 1 - m) x y ≤
            innerCoarseCrossConst L z₀ r_in a_ker V V' /
              ((a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)

/-- **UNDER THE LAW OF THE RADIUS THE STATEMENT ON THE CLASSICAL POINTS OF MINIMUM HOLDS.** -/
theorem classicalMinimiserDisplacementSharp_of_radiusLaw (L : IsCompactConnectedSimpleLieGroup G)
    (hS : SharpChartConvexity L) (hlaw : RadiusNormaliserLaw L) :
    ClassicalMinimiserDisplacementSharp L := by
  obtain ⟨r_a, hra_pos, hra_lt, -, hmain⟩ :=
    puncturedChart_classical_minimiser_displacement_of_centred_sharp L hS
  refine ⟨min r_a (1 / 4032), lt_min hra_pos (by norm_num),
    (min_le_left _ _).trans_lt hra_lt, min_le_right _ _, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r_plaq r_align W_bg W_out V V'
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
    halign' hV D r hr hδ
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
  exact hmain hNf z₀ r_in n H W_bg W_out V V'
    (classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V)
    (classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V')
    ha_pos ha_max hrsf_pos hrplaq hralign (hrm_le.trans (min_le_left _ _)) hr_cap hcollar_cap
    hplaq_col halign halign' hV
    (continuous_classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V)
    (continuous_classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V')
    (puncturedChart_centred_chains_approx_four L hlaw hNf z₀ r_in n H W_bg W_out V V' ha_pos
      hrsf_pos.le hbox hbg hV) r hr hδ

end Carrier

/-! ## Section 3. SU(2) -/

/-- **SU(2): THE CLASSICAL POINTS OF MINIMUM AT TWO COARSE FIELDS, AT THE SHARPNESS ONE.** -/
theorem su2_classicalMinimiserDisplacementSharp :
    ClassicalMinimiserDisplacementSharp su2IsCompactConnectedSimpleLieGroup :=
  classicalMinimiserDisplacementSharp_of_radiusLaw su2IsCompactConnectedSimpleLieGroup
    su2_sharpChartConvexity su2_radiusNormaliserLaw

end

end Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtSharpnessOne4D
