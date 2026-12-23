/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.StencilOfCoarseFieldsAtAnExactFrameAndTheFramesOfItsClassicalPoints4D
import Aperanton.ForceOfABackgroundOnTheClassicalChainAndTheClassicalPointInsideTheBox4D
import Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtSharpnessOne4D
import Aperanton.PointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFieldsAtSharpnessOne4D
import Aperanton.FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D
/-!
# Exact frames of the classical chain and of a stencil of coarse fields, sharpness one

Namespace
`Aperanton.ExactFramesOfTheClassicalChainAndOfAStencilOfCoarseFieldsAtSharpnessOne4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`classicalChain`, `RadiusNormaliserLaw` of root 2115; `classicalField`,
`isLocalMin_classicalChain_movedBg` of root 2123; `forceConst`, `classicalChain_zero_sub_le` of
root 2124; `growth_point_unique`, `abs_sub_le_layerDist` of root 2127; `movedBg` of root 2118
with its collar and alignment (root 2121); `ClassicalMinimiserDisplacementSharp` and
`puncturedChart_centred_chains_approx_four` of the module before;
`puncturedChart_flatChainConvex_sharp` of root 2133.

## What it proves

The six statements of roots 2123, 2124 and 2127 for a group with `SharpChartConvexity` and the
law of the radius, with the window `0 < a_ker ≤ 1`, the cap `a_ker / 10 ^ 18` of the three
radii and the classical modulus `κ₀ = a_ker / (16 * 10 ^ 8)`:

1. `midConvexOn_classicalChain_sharp`: the centred classical part of the chain of a clean ring
   group is midpoint convex on the box with the modulus `κ₀`.
2. `exactFrame_of_classical_minimum_sharp`: THE EXACT FRAME. At the background moved to a
   point of minimum of the classical chain inside the box, the classical chain is midpoint
   convex with the modulus `κ₀`, has a local point of minimum at zero and grows from zero
   like `κ₀ / 4` times the square of the distance.
3. `classical_minimum_near_zero_sharp`: the classical point of minimum is within `4 G / κ₀` of
   zero in every coordinate, `G = forceConst` at the radii of the collar and the alignment.
4. `exists_exactFrame_sharp`: every coarse field aligned with a clean background has an exact
   frame within `r'` of it, for `4 G / κ₀ ≤ r' < r_sf`.
5. `stencil_point_at_exactFrame_sharp`: at an exact frame of `V`, the classical part at a
   second coarse field `V'` that agrees with `V` off the innermost shell distance has its
   point of minimum within
   `innerCoarseCrossConst a_ker V V' / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)` of zero on the `m`-th
   shell, and within `innerCoarseCrossConst a_ker V V' / (κ₀ / 2 - ℓ₁ (r - r⁻¹))` in every
   coordinate.
6. `stencil_exactFrame_sharp`: the background moved to that point is an exact frame of `V'`.

The proofs are those of roots 2123, 2124 and 2127, read from the library and patched
(`sharpen2.cjs`).

## The fields it works towards

The hypotheses `hloc` and `hbg` of `abs_famDefect_regPotentialFam_le_on_dial_box` (root 2141,
`hsup` of the law in the dial of root 2066) through
`isLocalMin_classicalChart_of_classicalChain`, and the frames of the three families of the
hypothesis `hchart` of root 2066, with the first differences of the three frames on every
shell: statements 4, 5 and 6 give them at a sharpness of the order one.

## Domain of the theorems

Compact connected simple Lie groups with `SharpChartConvexity` and the law of the radius
(SU(2): `su2_sharpChartConvexity`, `su2_radiusNormaliserLaw`); punctured ring groups of
`n + 2` shells with a clean collar; `0 < a_ker ≤ 1`.
-/

set_option autoImplicit false

namespace Aperanton.ExactFramesOfTheClassicalChainAndOfAStencilOfCoarseFieldsAtSharpnessOne4D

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
open Aperanton.MovedBackgroundOfARegionalChartAndAPointOfMinimumAsTheZeroOfItsOwnChart4D
open Aperanton.LocalPointOfMinimumOfAMidpointConvexFunctionOnABoxItsGrowthAndTheForceBound4D
open Aperanton.CollarAndAlignmentOfTheMovedBackgroundOfARegionalChart4D
open Aperanton.ExactFrameOfTheClassicalChainAtTheBackgroundMovedToItsPointOfMinimum4D
open Aperanton.StencilOfCoarseFieldsAtAnExactFrameAndTheFramesOfItsClassicalPoints4D
open Aperanton.ForceOfABackgroundOnTheClassicalChainAndTheClassicalPointInsideTheBox4D
open Aperanton.PointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFieldsAtSharpnessOne4D
open Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtSharpnessOne4D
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
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The classical chain of a clean ring group is midpoint convex -/

/-- **THE CENTRED CLASSICAL PART OF THE CHAIN OF A CLEAN RING GROUP IS MIDPOINT CONVEX.** Under
    the law of the radius there is `r_0 > 0`, `r_0 ≤ 1 / 4032`, such that under the hypotheses
    of root 1988 on the background and one coarse field aligned with it, the centred classical
    part of the chain is midpoint convex on the box of the radius `r_sf`, with the modulus
    `a_ker / (16 * 10 ^ 8)`. -/
theorem midConvexOn_classicalChain_sharp (L : IsCompactConnectedSimpleLieGroup G)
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
        MidConvexOn (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
          (-r_sf) r_sf (classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V)
          (a_ker / (16 * 10 ^ 8)) := by
  obtain ⟨r_b, hrb_pos, hrb_lt, -, hchain⟩ := puncturedChart_flatChainConvex_sharp L hS
  refine ⟨min r_b (1 / 4032), lt_min hrb_pos (by norm_num),
    (min_le_left _ _).trans_lt hrb_lt, min_le_right _ _, ?_⟩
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
  have happ := puncturedChart_centred_chains_approx_four L hlaw hNf z₀ r_in n H W_bg W_out V V
    ha_pos hrsf_pos.le hbox hbg (fun _ _ ↦ rfl)
  refine midConvexOn_of_dial_limit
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
  obtain ⟨β, hβ, hF, -⟩ := happ η hη
  obtain ⟨-, -, -, -, -, hflat, -⟩ := hchain hNf z₀ r_in n H W_bg W_out V
    ha_pos ha_max hβ hrsf_pos hrplaq hralign (hrm_le.trans (min_le_left _ _)) hr_cap
    hcollar_cap hplaq_col halign
  have hk := killingRatio_pos L
  have hle : a_ker / (16 * 10 ^ 8) * β ≤ kappaSharpChart L a_ker β := by
    rw [kappaSharpChart_eq_linear]
    linarith
  have hmc : MidConvexOn (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
      (-r_sf) r_sf
      (fun z ↦ puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
          (flatHead (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) z) +
        flatLayeredDensity (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
          (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
          (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
          (n + 1) 0 z) (kappaSharpChart L a_ker β) := hflat
  exact ⟨β, pos_of_four_le_mul ha_pos hβ, midConvexOn_sub_const (hmc.mono hle) _, hF⟩

/-! ## Section 2. The exact frame -/

/-- **THE EXACT FRAME.** Under the law of the radius there is `r_0 > 0`, `r_0 ≤ 1 / 4032`,
    such that: for a punctured ring group with a clean collar at a background `W_bg` with the
    radii `r_plaq`, `r_align` and a coarse field `V` aligned with it, and a point `xs` with
    coordinates of size at most `r' < r_sf` at which the centred classical part of the chain
    is least on the box of the radius `r_sf`: at the background moved to `xs`, on every box of
    a radius `r_s` that the hypotheses of root 1988 admit with the radii
    `r_plaq + 3 (sqrt m r')` and `r_align + 15 / 2 (sqrt m r')`, the centred classical part of
    the chain is midpoint convex with the modulus `κ₀ = a_ker / (16 * 10 ^ 8)`,
    has a local point of minimum at zero, and grows from zero like `κ₀ / 4` times the square
    of the distance. -/
theorem exactFrame_of_classical_minimum_sharp (L : IsCompactConnectedSimpleLieGroup G)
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
        (V : Link4D Nc → G)
        (xs : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ),
        0 < a_ker →
        a_ker ≤ 1 →
        0 ≤ r' → r' < r_sf → 0 < r_s → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_0 →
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
        (∀ i, |xs i| ≤ r') →
        (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V xs ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) →
        MidConvexOn (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
            (-r_s) r_s
            (classicalChain L hNf z₀ r_in (n + 1) H a_ker
              (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out V)
            (a_ker / (16 * 10 ^ 8)) ∧
          IsLocalMin (classicalChain L hNf z₀ r_in (n + 1) H a_ker
              (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out V)
            0 ∧
          ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, z i ∈ Set.Icc (-r_s) r_s) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker
                (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                  (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                W_out V 0 +
              a_ker / (16 * 10 ^ 8) / 4 *
                ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                  (n + 1)) → ℝ) i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker
              (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
              W_out V z := by
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_le, hmc⟩ := midConvexOn_classicalChain_sharp L hS hlaw
  refine ⟨r_0, hr0_pos, hr0_lt, hr0_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_s r_plaq r_align W_bg W_out V xs
    ha_pos ha_max hr'0 hr'lt hrs_pos hrplaq hralign hrm_sf hrm_s hr_cap hcollar_cap
    hplaq_col halign hxs hmin
  have hsq0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) := Real.sqrt_nonneg _
  have hr'10 : Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤ 1 / 10 := by
    have h1 : Real.sqrt (blockFibreLieDim L : ℝ) * r' ≤
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
      mul_le_mul_of_nonneg_left hr'lt.le hsq0
    linarith
  have hxbox : ∀ i, (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)) i ∈
      Set.Icc (-r') r' := fun i ↦ abs_le.mp (hxs _)
  have hmr0 : 0 ≤ Real.sqrt (blockFibreLieDim L : ℝ) * r' := mul_nonneg hsq0 hr'0
  have hκ₀ : 0 ≤ a_ker / (16 * 10 ^ 8) := (div_pos ha_pos (by norm_num)).le
  have hW := hmc hNf z₀ r_in n H
    (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
      (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out V
    ha_pos ha_max hrs_pos (add_nonneg hrplaq (mul_nonneg (by norm_num) hmr0))
    (add_nonneg hralign (mul_nonneg (by norm_num) hmr0)) hrm_s hr_cap hcollar_cap
    (fun p hp ↦ movedBg_plaquette_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
      hr'0 hr'10 _ hxbox p (hplaq_col p hp))
    (fun ℓ hℓ η hη σ ↦ movedBg_aligned_le L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg
      W_out hr'0 hr'10 _ hxbox ℓ η σ (carrierOnto L (V ℓ)) (halign ℓ hℓ η hη σ))
  have hloc := isLocalMin_classicalChain_movedBg L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V
    hr'0 hr'lt (hrm_sf.trans hr0_lt.le) xs hxs hmin
  exact ⟨hW, hloc, fun z hz ↦
    growth_of_isLocalMin hW hκ₀ (by linarith) hrs_pos.le hloc hz⟩

/-! ## Section 3. The classical point of minimum is near zero -/

/-- **THE CLASSICAL POINT OF MINIMUM IS WITHIN `4 G / κ₀` OF ZERO.** Under the law of the
    radius there is `r_0 > 0`, `r_0 ≤ 1 / 4032`, such that under the hypotheses of root 1988 on
    the background and one coarse field aligned with it, the centred classical part of the
    chain has a point of the box from which it grows like `κ₀ / 4` times the square of the
    distance, `κ₀ = a_ker / (16 * 10 ^ 8)`, and every coordinate of that point
    is at most `4 G / κ₀` in size, `G = forceConst` at the radii of the collar and of the
    alignment. -/
theorem classical_minimum_near_zero_sharp (L : IsCompactConnectedSimpleLieGroup G)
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
        ∃ xs : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, xs i ∈ Set.Icc (-r_sf) r_sf) ∧
          (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V xs +
                a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - xs i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) ∧
          ∀ i, |xs i| ≤
            4 * forceConst L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker r_plaq r_align /
              (a_ker / (16 * 10 ^ 8)) := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hdisp⟩ :=
    classicalMinimiserDisplacementSharp_of_radiusLaw L hS hlaw
  obtain ⟨r_b, hrb_pos, -, -, hmc⟩ := midConvexOn_classicalChain_sharp L hS hlaw
  refine ⟨min r_a r_b, lt_min hra_pos hrb_pos, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r_plaq r_align W_bg W_out V
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
  have hκ₀ : 0 < a_ker / (16 * 10 ^ 8) := div_pos ha_pos (by norm_num)
  have hral4 : r_align ≤ 1 / 4 := by
    have h1 : a_ker / 10 ^ 18 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      exact ha_max.trans (by norm_num)
    have h2 : 0 ≤ 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hrsf_pos.le
    linarith
  have hr10 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 10 := by
    have h := hrm_le.trans ((min_le_left _ _).trans hra_le)
    linarith
  have hgap : annulusCleanCrossConst L a_ker 1 * ((1 : ℝ) - (1 : ℝ)⁻¹) <
      a_ker / (16 * 10 ^ 8) / 2 := by
    rw [inv_one, sub_self, mul_zero]
    linarith
  obtain ⟨-, y, -, hy, -, hgy, -⟩ := hdisp hNf z₀ r_in n H W_bg W_out V V
    ha_pos ha_max hrsf_pos hrplaq hralign (hrm_le.trans (min_le_left _ _)) hr_cap hcollar_cap
    hplaq_col halign halign (fun _ _ ↦ rfl) 1 le_rfl hgap
  have hW := hmc hNf z₀ r_in n H W_bg W_out V ha_pos ha_max hrsf_pos hrplaq hralign
    (hrm_le.trans (min_le_right _ _)) hr_cap hcollar_cap hplaq_col halign
  refine ⟨y, hy, hgy, fun i ↦ ?_⟩
  exact abs_le_of_growth_and_force hW hκ₀ (by linarith) hrsf_pos.le
    (forceConst_nonneg L hNf _ ha_pos.le hrplaq hralign)
    (forceQuad_nonneg L hNf _ ha_pos.le) hy hgy
    (fun z hz ↦ classicalChain_zero_sub_le L hNf z₀ r_in (n + 1) H W_bg W_out V ha_pos.le
      hrsf_pos.le hr10 hralign hral4 hplaq_col halign z hz) i

/-! ## Section 8. Every coarse field aligned with a clean background has an exact frame -/

/-- **EVERY COARSE FIELD ALIGNED WITH A CLEAN BACKGROUND HAS AN EXACT FRAME NEAR IT.** Under the
    law of the radius there is `r_0 > 0`, `r_0 ≤ 1 / 4032`, such that: for a punctured ring
    group with a clean collar at a background `W_bg` with the radii `r_plaq`, `r_align` on the
    box of the radius `r_sf`, a coarse field `V` aligned with it, and a radius `r'` with
    `4 G / κ₀ ≤ r' < r_sf` (`G = forceConst` at `r_plaq`, `r_align`,
    `κ₀ = a_ker / (16 * 10 ^ 8)`): there is a point `xs` with coordinates of
    size at most `r'` such that at the background moved to `xs`, on every box of a radius
    `r_s` that the hypotheses of root 1988 admit with the radii `r_plaq + 3 (sqrt m r')` and
    `r_align + 15 / 2 (sqrt m r')`, the centred classical part of the chain is midpoint convex
    with the modulus `κ₀`, has a local point of minimum at zero, and grows from zero like
    `κ₀ / 4` times the square of the distance. -/
theorem exists_exactFrame_sharp (L : IsCompactConnectedSimpleLieGroup G)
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
        (V : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 →
        0 < r_sf → 0 < r_s → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_0 →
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
        4 * forceConst L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) a_ker r_plaq r_align /
          (a_ker / (16 * 10 ^ 8)) ≤ r' →
        r' < r_sf →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s +
            (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) ≤
          a_ker / 10 ^ 18 →
        2 * (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
            15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ cleanCollarPathRadius L →
        ∃ xs : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, |xs i| ≤ r') ∧
          MidConvexOn (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
            (-r_s) r_s
            (classicalChain L hNf z₀ r_in (n + 1) H a_ker
              (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out V)
            (a_ker / (16 * 10 ^ 8)) ∧
          IsLocalMin (classicalChain L hNf z₀ r_in (n + 1) H a_ker
              (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i))) W_out V)
            0 ∧
          ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, z i ∈ Set.Icc (-r_s) r_s) →
            classicalChain L hNf z₀ r_in (n + 1) H a_ker
                (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                  (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                W_out V 0 +
              a_ker / (16 * 10 ^ 8) / 4 *
                ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                  (n + 1)) → ℝ) i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker
              (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                (fun i ↦ xs (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
              W_out V z := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hnear⟩ := classical_minimum_near_zero_sharp L hS hlaw
  obtain ⟨r_b, hrb_pos, -, -, hframe⟩ := exactFrame_of_classical_minimum_sharp L hS hlaw
  refine ⟨min r_a r_b, lt_min hra_pos hrb_pos, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_s r_plaq r_align W_bg W_out V
    ha_pos ha_max hrsf_pos hrs_pos hrplaq hralign hrm_sf hrm_s hr_cap hcollar_cap
    hplaq_col halign hr'ge hr'lt hr_cap' hcollar_cap'
  have hκ₀ : 0 < a_ker / (16 * 10 ^ 8) := div_pos ha_pos (by norm_num)
  have hr'0 : 0 ≤ r' :=
    (div_nonneg (mul_nonneg (by norm_num)
      (forceConst_nonneg L hNf _ ha_pos.le hrplaq hralign)) hκ₀.le).trans hr'ge
  obtain ⟨xs, -, hgrow, hxs⟩ := hnear hNf z₀ r_in n H W_bg W_out V ha_pos ha_max hrsf_pos
    hrplaq hralign (hrm_sf.trans (min_le_left _ _)) hr_cap hcollar_cap hplaq_col halign
  have hmin : ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
      (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V xs ≤
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z := by
    intro z hz
    have h := hgrow z hz
    have h0 : 0 ≤ a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - xs i) ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith
  exact ⟨xs, fun i ↦ (hxs i).trans hr'ge,
    hframe hNf z₀ r_in n H W_bg W_out V xs ha_pos ha_max hr'0 hr'lt hrs_pos hrplaq hralign
      (hrm_sf.trans (min_le_right _ _)) (hrm_s.trans (min_le_right _ _)) hr_cap' hcollar_cap'
      hplaq_col halign (fun i ↦ (hxs i).trans hr'ge) hmin⟩

/-! ## Section 4. The classical point and the exact frame of a second coarse field -/

/-- **THE CLASSICAL POINT OF A SECOND COARSE FIELD AT AN EXACT FRAME.** Under the law of the
    radius there is `r_0 > 0`, `r_0 ≤ 1 / 4032`, such that: for a punctured ring group with a
    clean collar and two coarse fields `V`, `V'`, both aligned with the background, that agree
    off the innermost shell distance, where zero is a point from which the centred classical
    part of the chain at `V` grows like `κ₀ / 4` times the square of the distance (an exact
    frame of `V`): for every `r ≥ 1` with `ℓ₁ (r - r⁻¹) < κ₀ / 2` the classical part at `V'`
    has a point `x` of the box with that growth, with
    `layerDist (n + 1 - m) x 0 ≤ innerCoarseCrossConst a_ker V V' / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`
    on the `m`-th shell from the inside, and every coordinate of `x` at most
    `innerCoarseCrossConst a_ker V V' / (κ₀ / 2 - ℓ₁ (r - r⁻¹))` in size. No number of the
    shells and no size of the ring group is in the bound. -/
theorem stencil_point_at_exactFrame_sharp (L : IsCompactConnectedSimpleLieGroup G)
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
                carrierOnto L (V' ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → V' ℓ = V ℓ) →
        (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V 0 +
              a_ker / (16 * 10 ^ 8) / 4 *
                ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                  (n + 1)) → ℝ) i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) →
        ∀ r : ℝ, 1 ≤ r →
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) <
            a_ker / (16 * 10 ^ 8) / 2 →
          ∃ x : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) ∧
            (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
              (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
              classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' x +
                  a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - x i) ^ 2 ≤
                classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' z) ∧
            (∀ m ≤ n + 1,
              layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                  (n + 1 - m) x 0 ≤
                innerCoarseCrossConst L z₀ r_in a_ker V V' /
                  ((a_ker / (16 * 10 ^ 8) / 2 -
                    annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
            ∀ i, |x i| ≤ innerCoarseCrossConst L z₀ r_in a_ker V V' /
              (a_ker / (16 * 10 ^ 8) / 2 -
                annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) := by
  obtain ⟨r_0, hr0_pos, hr0_lt, hr0_le, hdisp⟩ :=
    classicalMinimiserDisplacementSharp_of_radiusLaw L hS hlaw
  refine ⟨r_0, hr0_pos, hr0_lt, hr0_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r_plaq r_align W_bg W_out V V'
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
    halign' hV hzero r hr hδ
  have hκ₀ : 0 < a_ker / (16 * 10 ^ 8) := div_pos ha_pos (by norm_num)
  obtain ⟨x, y, hx, hy, hgx, hgy, hlay⟩ := hdisp hNf z₀ r_in n H W_bg W_out V V'
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
    halign' hV r hr hδ
  have h0box : ∀ i, (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
      (n + 1)) → ℝ) i ∈ Set.Icc (-r_sf) r_sf := fun _ ↦
    ⟨by rw [Pi.zero_apply]; linarith, by rw [Pi.zero_apply]; linarith⟩
  have hy0 : y = 0 := growth_point_unique hκ₀ hy h0box hgy hzero
  subst hy0
  have hgap : 0 < a_ker / (16 * 10 ^ 8) / 2 -
      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) := by linarith
  refine ⟨x, hx, hgx, hlay, fun i ↦ ?_⟩
  have hk := flatLay_le (D := puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) i
  have hm := hlay (n + 1 - flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) i)
    (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hk] at hm
  have h1 := abs_sub_le_layerDist
    (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) x 0 i
  rw [Pi.zero_apply, sub_zero] at h1
  refine (h1.trans hm).trans ?_
  have hC := innerCoarseCrossConst_nonneg L z₀ r_in a_ker V V'
  have hrm : (1 : ℝ) ≤ r ^ (n + 1 -
      flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1) i) := one_le_pow₀ hr
  exact div_le_div_of_nonneg_left hC hgap (le_mul_of_one_le_right hgap.le hrm)

/-! ## Section 3. The exact frame of the second coarse field -/

/-- **THE EXACT FRAME OF A SECOND COARSE FIELD OF A STENCIL.** Under the hypotheses of
    `stencil_point_at_exactFrame`, a radius `r'` with
    `innerCoarseCrossConst a_ker V V' / (κ₀ / 2 - ℓ₁ (r - r⁻¹)) ≤ r' < r_sf` and a box of a
    radius `r_s` that the hypotheses of root 1988 admit with the radii
    `r_plaq + 3 (sqrt m r')` and `r_align + 15 / 2 (sqrt m r')`: there is a point `x` with
    coordinates of size at most `r'`, with the layer bounds of that statement, such that at
    the background moved to `x` the centred classical part of the chain at `V'` is midpoint
    convex with the modulus `κ₀`, has a local point of minimum at zero, and grows from zero
    like `κ₀ / 4` times the square of the distance. -/
theorem stencil_exactFrame_sharp (L : IsCompactConnectedSimpleLieGroup G)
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
        (V V' : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 →
        0 < r_sf → 0 < r_s → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ r_0 →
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
        (∀ ℓ ∈ regActiveCoarseLinks Nc (puncturedAnnulus4D z₀ r_in (n + 1) H),
            ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
              frobNorm ((((stapledPathHolonomy
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out)) ℓ η σ)⁻¹ *
                carrierOnto L (V' ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ ℓ : Link4D Nc, coarseLinkMaxShellDist z₀ ℓ ≠ r_in → V' ℓ = V ℓ) →
        (∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
          (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
          classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V 0 +
              a_ker / (16 * 10 ^ 8) / 4 *
                ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                  (n + 1)) → ℝ) i) ^ 2 ≤
            classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V z) →
        ∀ r : ℝ, 1 ≤ r →
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) <
            a_ker / (16 * 10 ^ 8) / 2 →
          innerCoarseCrossConst L z₀ r_in a_ker V V' /
            (a_ker / (16 * 10 ^ 8) / 2 -
              annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) ≤ r' →
          r' < r_sf →
          2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s +
              (r_plaq + 3 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
              (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) ≤
            a_ker / 10 ^ 18 →
          2 * (r_align + 15 / 2 * (Real.sqrt (blockFibreLieDim L : ℝ) * r')) +
              15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_s ≤ cleanCollarPathRadius L →
          ∃ x : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
            (∀ i, |x i| ≤ r') ∧
            (∀ m ≤ n + 1,
              layerDist (flatLay (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
                  (n + 1 - m) x 0 ≤
                innerCoarseCrossConst L z₀ r_in a_ker V V' /
                  ((a_ker / (16 * 10 ^ 8) / 2 -
                    annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) ∧
            MidConvexOn (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1))
              (-r_s) r_s
              (classicalChain L hNf z₀ r_in (n + 1) H a_ker
                (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                  (fun i ↦ x (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                W_out V')
              (a_ker / (16 * 10 ^ 8)) ∧
            IsLocalMin (classicalChain L hNf z₀ r_in (n + 1) H a_ker
                (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                  (fun i ↦ x (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                W_out V') 0 ∧
            ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
              (∀ i, z i ∈ Set.Icc (-r_s) r_s) →
              classicalChain L hNf z₀ r_in (n + 1) H a_ker
                  (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                    (fun i ↦ x (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                  W_out V' 0 +
                a_ker / (16 * 10 ^ 8) / 4 *
                  ∑ i, (z i - (0 : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H)
                    (n + 1)) → ℝ) i) ^ 2 ≤
              classicalChain L hNf z₀ r_in (n + 1) H a_ker
                (movedBg L hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) W_bg W_out
                  (fun i ↦ x (puncturedChartEquivFlatDim L hNf z₀ r_in (n + 1) H i)))
                W_out V' z := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_le, hpoint⟩ := stencil_point_at_exactFrame_sharp L hS hlaw
  obtain ⟨r_b, hrb_pos, -, -, hframe⟩ := exactFrame_of_classical_minimum_sharp L hS hlaw
  refine ⟨min r_a r_b, lt_min hra_pos hrb_pos, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_le, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r' r_s r_plaq r_align W_bg W_out V V'
    ha_pos ha_max hrsf_pos hrs_pos hrplaq hralign hrm_sf hrm_s hr_cap hcollar_cap
    hplaq_col halign halign' hV hzero r hr hδ hr'ge hr'lt hr_cap' hcollar_cap'
  have hκ₀ : 0 < a_ker / (16 * 10 ^ 8) := div_pos ha_pos (by norm_num)
  have hgap : 0 < a_ker / (16 * 10 ^ 8) / 2 -
      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) := by linarith
  have hr'0 : 0 ≤ r' :=
    (div_nonneg (innerCoarseCrossConst_nonneg L z₀ r_in a_ker V V') hgap.le).trans hr'ge
  obtain ⟨x, -, hgrow, hlay, hxs⟩ := hpoint hNf z₀ r_in n H W_bg W_out V V' ha_pos ha_max
    hrsf_pos hrplaq hralign (hrm_sf.trans (min_le_left _ _)) hr_cap hcollar_cap hplaq_col
    halign halign' hV hzero r hr hδ
  have hmin : ∀ z : Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ,
      (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
      classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' x ≤
        classicalChain L hNf z₀ r_in (n + 1) H a_ker W_bg W_out V' z := by
    intro z hz
    have h := hgrow z hz
    have h0 : 0 ≤ a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - x i) ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith
  exact ⟨x, fun i ↦ (hxs i).trans hr'ge, hlay,
    hframe hNf z₀ r_in n H W_bg W_out V' x ha_pos ha_max hr'0 hr'lt hrs_pos hrplaq hralign
      (hrm_sf.trans (min_le_right _ _)) (hrm_s.trans (min_le_right _ _)) hr_cap' hcollar_cap'
      hplaq_col halign' (fun i ↦ (hxs i).trans hr'ge) hmin⟩

end Carrier

end

end Aperanton.ExactFramesOfTheClassicalChainAndOfAStencilOfCoarseFieldsAtSharpnessOne4D
