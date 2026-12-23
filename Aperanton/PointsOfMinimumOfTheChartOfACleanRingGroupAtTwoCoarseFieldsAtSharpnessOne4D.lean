/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupFromTheCentredPotentials4D
import Aperanton.FlatChainOfTheChartOfACleanRingGroupAtSharpnessOneAndItsResponseToAnOuterTerm4D
import Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
/-!
# Points of minimum of the chart of a clean ring group at two coarse fields, sharpness one

Namespace
`Aperanton.PointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFieldsAtSharpnessOne4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`SharpChartConvexity` and `kappaSharpChart` of root 2132; `puncturedChart_flatChainConvex_sharp`
of root 2133; the displacement of the point of minimum of a flat chain under a change of its
head potential (root 2102), the classical frame of a family in a dial (root 2107), the
potentials of the punctured shells at two coarse fields (root 2099), as roots 2103 and 2110
bind them.

## What it proves

1. `kappaSharpChart_eq_linear`: `kappaSharpChart L a_ker β = a_ker / (16 * 10 ^ 8) * β +
   killingRatio L / 48`. `pos_of_four_le_mul`: `4 ≤ a β` with `a > 0` gives `β > 0`.
2. `puncturedChart_minimiser_displacement_sharp`: the statement of root 2103 for a group with
   `SharpChartConvexity`, with `0 < a_ker ≤ 1`, `a_ker β ≥ 4`, the cap
   `2 sqrt m r_sf + r_plaq + r_align ≤ a_ker / 10 ^ 18` and the modulus `kappaSharpChart`:
   at two coarse fields aligned with the background that agree off the innermost shell
   distance, the chains of the chart potentials have points of minimum of the box, with the
   growth `κ / 4`, within `innerCoarseCrossConst / ((κ / 2 - ℓ_c (r - r⁻¹)) r ^ m)` of each
   other on the `m`-th shell from the inside.
3. `puncturedChart_classical_minimiser_displacement_of_centred_sharp`: the statement of root
   2110 with the modulus `κ₀ = a_ker / (16 * 10 ^ 8)` of the classical parts: if for every
   `η > 0` there is a coupling `β` with `a_ker β ≥ 4` at which the two centred chains are
   within `η β` of `β w'` and `β w`, then `w'` and `w` have points of minimum of the box with
   the growth `κ₀ / 4`, within
   `innerCoarseCrossConst a_ker V V' / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)` of each other on the
   `m`-th shell.

The proofs are those of roots 2103 and 2110, read from the library and patched at the window,
the cap, the modulus and the couplings (`sharpen2.cjs`).

## The fields it works towards

The call `hdisp` of `classicalMinimiserDisplacement_of_radiusLaw` (root 2115) and, through the
exact frames of roots 2123, 2124 and 2127, the frames at which the hypotheses `hsup` (root
2141) and `hchart` of the law in the dial (root 2066) are taken, at a sharpness of the order
one.

## Domain of the theorems

Compact connected simple Lie groups with `SharpChartConvexity` (SU(2):
`su2_sharpChartConvexity`); punctured ring groups of `n + 2` shells with a clean collar;
`0 < a_ker ≤ 1`.
-/

set_option autoImplicit false

namespace Aperanton.PointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFieldsAtSharpnessOne4D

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

/-! ## Section 1. The modulus at the sharpness one in the coupling, and a positive coupling -/

/-- The modulus of the chart potential at a sharpness of the order one is of the first degree
    in the coupling. -/
theorem kappaSharpChart_eq_linear
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (a_ker β : ℝ) :
    kappaSharpChart L a_ker β = a_ker / (16 * 10 ^ 8) * β + killingRatio L / 48 := by
  unfold kappaSharpChart
  ring

/-- A coupling `β` with `4 ≤ a β` for a positive `a` is positive. -/
theorem pos_of_four_le_mul {a β : ℝ} (ha : 0 < a) (h : 4 ≤ a * β) : 0 < β := by
  rcases lt_or_ge 0 β with hβ | hβ
  · exact hβ
  · exfalso
    have h1 : a * β ≤ a * 0 := mul_le_mul_of_nonneg_left hβ ha.le
    rw [mul_zero] at h1
    linarith only [h, h1]

/-! ## Section 2. The points of minimum of the chart at two coarse fields -/

/-- **THE POINT OF MINIMUM OF THE CHART POTENTIAL OF A CLEAN RING GROUP MOVES LITTLE FAR FROM
    ITS INNERMOST SHELL.** There is `r_0 > 0` such that for every punctured ring group with a
    clean collar (the hypotheses of `puncturedChart_flatChainConvex_sharp`), and two coarse fields
    `V`, `V'`, both aligned with the background, that agree on every coarse link whose
    greatest shell distance is not `r_in`: for every `r ≥ 1` with
    `annulusCleanCrossConst (r - r⁻¹) < kappaSharpChart / 2`, the chains of the chart
    potentials at `V'` and at `V` have points of minimum `x`, `y` of the box (with the growth
    `κ / 4`), and on the `m`-th shell from the inside (`m ≤ n + 1`)
    `layerDist (n + 1 - m) x y ≤ innerCoarseCrossConst / ((κ / 2 - ℓ_c (r - r⁻¹)) r ^ m)`. -/
theorem puncturedChart_minimiser_displacement_sharp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (V V' : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 → 4 ≤ a_ker * β →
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
        let D := puncturedShellDim4D L hNf z₀ r_in (n + 1) H
        let κ := kappaSharpChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let J := puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
        let J' := puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
        let A := puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
        let B₀ := puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
        ∀ r : ℝ, 1 ≤ r → ℓ_c * (r - r⁻¹) < κ / 2 →
          ∃ x y : Fin (flatDim D (n + 1)) → ℝ,
            (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) ∧ (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) ∧
            (∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
              J' (flatHead D (n + 1) x) + flatLayeredDensity D A (fun _ ↦ B₀) (n + 1) 0 x +
                  κ / 4 * ∑ i, (z i - x i) ^ 2 ≤
                J' (flatHead D (n + 1) z) + flatLayeredDensity D A (fun _ ↦ B₀) (n + 1) 0 z) ∧
            (∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
              J (flatHead D (n + 1) y) + flatLayeredDensity D A (fun _ ↦ B₀) (n + 1) 0 y +
                  κ / 4 * ∑ i, (z i - y i) ^ 2 ≤
                J (flatHead D (n + 1) z) + flatLayeredDensity D A (fun _ ↦ B₀) (n + 1) 0 z) ∧
            ∀ m ≤ n + 1, layerDist (flatLay D (n + 1)) (n + 1 - m) x y ≤
              innerCoarseCrossConst L z₀ r_in (a_ker * β) V V' /
                ((κ / 2 - ℓ_c * (r - r⁻¹)) * r ^ m) := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hchain⟩ := puncturedChart_flatChainConvex_sharp L hS
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker β r_sf r_plaq r_align W_bg W_out V V'
    ha_pos ha_max ha4 hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
    halign' hV D κ ℓ_c J J' A B₀ r hr hδ
  obtain ⟨-, hℓ_nn, hB_c, hJ_c, hA_c, hflat, hX⟩ := hchain hNf z₀ r_in n H W_bg W_out V
    ha_pos ha_max ha4 hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
  obtain ⟨-, -, -, hJ_c', -, hflat', -⟩ := hchain hNf z₀ r_in n H W_bg W_out V'
    ha_pos ha_max ha4 hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign'
  -- the chain at `V'` has the couplings and the outer potential of the chain at `V`
  have hA_eq : ∀ k < n + 1,
      puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V' k = A k :=
    fun k hk ↦ funext fun y ↦ funext fun x ↦
      puncturedLayerCoupling_congr_coarse L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out hV
        hk y x
  have hB_eq : puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V' = B₀ :=
    funext fun x₀ ↦
      puncturedOuterPot_congr_coarse L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out hV x₀
  have hdens : flatLayeredDensity D
        (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
        (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
        (n + 1) 0 =
      flatLayeredDensity D A (fun _ ↦ B₀) (n + 1) 0 :=
    (flatLayeredDensity_congr_couplings D
      (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V') 0
      (n + 1) hA_eq).trans
      (flatLayeredDensity_congr D A
        (B := fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
        (B' := fun _ ↦ B₀) (t := 0) (t' := 0) hB_eq (n + 1))
  -- the two joint convexities
  have hmc : MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
      (fun z ↦ J (flatHead D (n + 1) z) + flatLayeredDensity D A (fun _ ↦ B₀) (n + 1) 0 z) κ :=
    hflat
  have hmc0 : MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
      (fun z ↦ J' (flatHead D (n + 1) z) + flatLayeredDensity D
        (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
        (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
        (n + 1) 0 z) κ := hflat'
  have hmc' : MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
      (fun z ↦ J' (flatHead D (n + 1) z) + flatLayeredDensity D A (fun _ ↦ B₀) (n + 1) 0 z)
      κ := by
    rw [hdens] at hmc0
    exact hmc0
  -- continuity
  have hdc : Continuous (flatLayeredDensity D A (fun _ ↦ B₀) (n + 1) 0) :=
    continuous_flatLayeredDensity (B := fun _ ↦ B₀) (t := 0) hB_c (n + 1) hA_c
  have hQc : Continuous fun z ↦
      J (flatHead D (n + 1) z) + flatLayeredDensity D A (fun _ ↦ B₀) (n + 1) 0 z :=
    (hJ_c.comp (continuous_flatHead D (n + 1))).add hdc
  have hQ'c : Continuous fun z ↦
      J' (flatHead D (n + 1) z) + flatLayeredDensity D A (fun _ ↦ B₀) (n + 1) 0 z :=
    (hJ_c'.comp (continuous_flatHead D (n + 1))).add hdc
  -- the difference of the two inner potentials
  have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 :=
    hrm_le.trans (hr_0_100.trans (by norm_num))
  have hlip : ∀ y y' : Fin (D (n + 1)) → ℝ, (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      (∀ i, y' i ∈ Set.Icc (-r_sf) r_sf) →
      |(J' y - J y) - (J' y' - J y')| ≤
        innerCoarseCrossConst L z₀ r_in (a_ker * β) V V' *
          Real.sqrt (∑ i, (y i - y' i) ^ 2) := fun y y' hy hy' ↦
    puncturedInnerPot_cross_coarse L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out hrsf_pos
      hr16 V V' y y' hy hy'
  exact flatChain_minimiser_displacement (a := -r_sf) (b := r_sf) (by linarith) hℓ_nn
    (innerCoarseCrossConst_nonneg L z₀ r_in (a_ker * β) V V') hr A (fun _ ↦ B₀) 0 (n + 1) hX
    hQc hQ'c hmc hmc' hlip hδ

/-! ## Section 3. The classical points of minimum from the centred chains -/

/-- **THE STATEMENT OF ROOT 2108 WITH THE CHAINS CENTRED AT THE ZERO OF THE CHART.** Under the
    hypotheses of root 2108 on the lattice, two continuous functions `w`, `w'` of the chart
    coordinates of the chain: if for every `η > 0` there is a coupling `β > 0` at which the
    chains of the chart potentials at `V` and at `V'`, EACH LESS ITS VALUE AT ZERO, are within
    `η β` of `β w` and `β w'` on the box, then the conclusion of root 2108 holds: points of
    minimum `x`, `y` of `w'`, `w` on the box with the growth `κ₀ / 4`, and
    `layerDist (n + 1 - m) x y ≤
    innerCoarseCrossConst a_ker V V' / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`. -/
theorem puncturedChart_classical_minimiser_displacement_of_centred_sharp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (r_in n : ℕ) (H : Finset (Site4D Nc))
        {a_ker r_sf r_plaq r_align : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (V V' : Link4D Nc → G)
        (w w' : (Fin (flatDim (puncturedShellDim4D L hNf z₀ r_in (n + 1) H) (n + 1)) → ℝ) →
          ℝ),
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
        Continuous w → Continuous w' →
        let D := puncturedShellDim4D L hNf z₀ r_in (n + 1) H
        (∀ η : ℝ, 0 < η → ∃ β : ℝ, 4 ≤ a_ker * β ∧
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
                  (n + 1) 0 (fun _ ↦ 0))) - β * w' z| ≤ η * β) ∧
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
                  (n + 1) 0 (fun _ ↦ 0))) - β * w z| ≤ η * β)) →
        ∀ r : ℝ, 1 ≤ r →
          annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) <
            a_ker / (16 * 10 ^ 8) / 2 →
          ∃ x y : Fin (flatDim D (n + 1)) → ℝ,
            (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) ∧ (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) ∧
            (∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
              w' x + a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - x i) ^ 2 ≤
                w' z) ∧
            (∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
              w y + a_ker / (16 * 10 ^ 8) / 4 * ∑ i, (z i - y i) ^ 2 ≤
                w z) ∧
            ∀ m ≤ n + 1, layerDist (flatLay D (n + 1)) (n + 1 - m) x y ≤
              innerCoarseCrossConst L z₀ r_in a_ker V V' /
                ((a_ker / (16 * 10 ^ 8) / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_100, hdisp⟩ := puncturedChart_minimiser_displacement_sharp L hS
  obtain ⟨r_b, hrb_pos, -, -, hchain⟩ := puncturedChart_flatChainConvex_sharp L hS
  refine ⟨min r_a r_b, lt_min hra_pos hrb_pos, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r_plaq r_align W_bg W_out V V' w w'
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
    halign' hV hwc hwc' D happrox r hr hδ
  have hrm_a : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_a :=
    hrm_le.trans (min_le_left _ _)
  have hrm_b : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_b :=
    hrm_le.trans (min_le_right _ _)
  have hκ₀ : 0 < a_ker / (16 * 10 ^ 8) := div_pos ha_pos (by norm_num)
  have hk := killingRatio_pos L
  have hgap : 0 < a_ker / (16 * 10 ^ 8) / 2 -
      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) := by linarith
  -- the midpoint convexity of the two chains at every positive coupling
  have hconv : ∀ β : ℝ, 4 ≤ a_ker * β →
      MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
        (fun z ↦ puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
              (flatHead D (n + 1) z) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 z)
        (a_ker / (16 * 10 ^ 8) * β) ∧
      MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
        (fun z ↦ puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
              (flatHead D (n + 1) z) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 z)
        (a_ker / (16 * 10 ^ 8) * β) := by
    intro β hβ
    obtain ⟨-, -, -, -, -, hflat, -⟩ := hchain hNf z₀ r_in n H W_bg W_out V
      ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_b hr_cap hcollar_cap hplaq_col halign
    obtain ⟨-, -, -, -, -, hflat', -⟩ := hchain hNf z₀ r_in n H W_bg W_out V'
      ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_b hr_cap hcollar_cap hplaq_col halign'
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
    have hle : a_ker / (16 * 10 ^ 8) * β ≤ kappaSharpChart L a_ker β := by
      rw [kappaSharpChart_eq_linear]
      linarith
    have hmc :
        MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
          (fun z ↦ puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
                (flatHead D (n + 1) z) +
              flatLayeredDensity D
                (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
                (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
                (n + 1) 0 z)
          (kappaSharpChart L a_ker β) := hflat
    have hmc0 : MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
        (fun z ↦ puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
            (flatHead D (n + 1) z) +
          flatLayeredDensity D
            (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
            (n + 1) 0 z) (kappaSharpChart L a_ker β) := hflat'
    rw [hdens] at hmc0
    exact ⟨hmc0.mono hle, hmc.mono hle⟩
  -- the two centred chains are midpoint convex with the same moduli
  have hconvc : ∀ β : ℝ, 4 ≤ a_ker * β →
      MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
        (fun z ↦ (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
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
              (n + 1) 0 (fun _ ↦ 0)))
        (a_ker / (16 * 10 ^ 8) * β) ∧
      MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
        (fun z ↦ (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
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
              (n + 1) 0 (fun _ ↦ 0)))
        (a_ker / (16 * 10 ^ 8) * β) :=
    fun β hβ ↦ ⟨midConvexOn_sub_const (hconv β hβ).1 _, midConvexOn_sub_const (hconv β hβ).2 _⟩
  have hlim' : ∀ η : ℝ, 0 < η → ∃ β : ℝ, 0 < β ∧
      MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
        (fun z ↦ (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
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
              (n + 1) 0 (fun _ ↦ 0)))
        (a_ker / (16 * 10 ^ 8) * β) ∧
      ∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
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
              (n + 1) 0 (fun _ ↦ 0))) - β * w' z| ≤ η * β := by
    intro η hη
    obtain ⟨β, hβ, hF', -⟩ := happrox η hη
    exact ⟨β, pos_of_four_le_mul ha_pos hβ, (hconvc β hβ).1, hF'⟩
  have hlim : ∀ η : ℝ, 0 < η → ∃ β : ℝ, 0 < β ∧
      MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
        (fun z ↦ (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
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
              (n + 1) 0 (fun _ ↦ 0)))
        (a_ker / (16 * 10 ^ 8) * β) ∧
      ∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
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
              (n + 1) 0 (fun _ ↦ 0))) - β * w z| ≤ η * β := by
    intro η hη
    obtain ⟨β, hβ, -, hF⟩ := happrox η hη
    exact ⟨β, pos_of_four_le_mul ha_pos hβ, (hconvc β hβ).2, hF⟩
  have hab : -r_sf ≤ r_sf := by linarith
  obtain ⟨xs, hxs, hgx⟩ := exists_classical_min_with_growth hab hwc' hlim'
  obtain ⟨ys, hys, hgy⟩ := exists_classical_min_with_growth hab hwc hlim
  refine ⟨xs, ys, hxs, hys, hgx, hgy, fun m hm ↦ ?_⟩
  refine layerDist_le_of_dial_approx (flatLay D (n + 1)) (n + 1 - m)
    (F := fun β z ↦ (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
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
          (n + 1) 0 (fun _ ↦ 0)))
    (F' := fun β z ↦ (puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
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
          (n + 1) 0 (fun _ ↦ 0)))
    hκ₀ hxs hys hgx hgy ?_
  intro η hη
  obtain ⟨β, hβ4, hF', hF⟩ := happrox η hη
  have hβ : 0 < β := pos_of_four_le_mul ha_pos hβ4
  have hδβ : annulusCleanCrossConst L (a_ker * β) β * (r - r⁻¹) <
      kappaSharpChart L a_ker β / 2 := by
    rw [annulusCleanCrossConst_mul, kappaSharpChart_eq_linear]
    have h1 : β * annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) <
        β * (a_ker / (16 * 10 ^ 8) / 2) := by
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left hδ hβ
    linarith
  obtain ⟨xβ, yβ, hxβ, hyβ, hgxβ, hgyβ, hlay⟩ := hdisp hNf z₀ r_in n H W_bg W_out V V'
    ha_pos ha_max hβ4 hrsf_pos hrplaq hralign hrm_a hr_cap hcollar_cap hplaq_col halign
    halign' hV r hr hδβ
  have hκβ : 0 ≤ kappaSharpChart L a_ker β / 4 := by
    rw [kappaSharpChart_eq_linear]
    positivity
  refine ⟨β, hβ, hF', hF, xβ, yβ, hxβ, hyβ, fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · have h0 : 0 ≤ kappaSharpChart L a_ker β / 4 * ∑ i, (z i - xβ i) ^ 2 :=
      mul_nonneg hκβ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    exact sub_le_sub_right ((le_add_of_nonneg_right h0).trans (hgxβ z hz)) _
  · have h0 : 0 ≤ kappaSharpChart L a_ker β / 4 * ∑ i, (z i - yβ i) ^ 2 :=
      mul_nonneg hκβ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    exact sub_le_sub_right ((le_add_of_nonneg_right h0).trans (hgyβ z hz)) _
  · refine (hlay m hm).trans ?_
    rw [innerCoarseCrossConst_mul L z₀ r_in ha_pos.le hβ.le, annulusCleanCrossConst_mul,
      kappaSharpChart_eq_linear]
    have hS : 0 ≤ innerCoarseCrossConst L z₀ r_in a_ker V V' :=
      innerCoarseCrossConst_nonneg L z₀ r_in a_ker V V'
    have hrm : 0 < r ^ m := pow_pos (by linarith) m
    have hden : β * ((a_ker / (16 * 10 ^ 8) / 2 -
        annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) ≤
        ((a_ker / (16 * 10 ^ 8) * β + killingRatio L / 48) / 2 -
          β * annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m := by
      have e : ((a_ker / (16 * 10 ^ 8) * β + killingRatio L / 48) / 2 -
          β * annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m =
          β * ((a_ker / (16 * 10 ^ 8) / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) +
            killingRatio L / 96 * r ^ m := by ring
      rw [e]
      have : 0 ≤ killingRatio L / 96 * r ^ m := by positivity
      linarith
    have hpos : 0 < β * ((a_ker / (16 * 10 ^ 8) / 2 -
        annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) :=
      mul_pos hβ (mul_pos hgap hrm)
    calc β * innerCoarseCrossConst L z₀ r_in a_ker V V' /
          (((a_ker / (16 * 10 ^ 8) * β + killingRatio L / 48) / 2 -
            β * annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)
        ≤ β * innerCoarseCrossConst L z₀ r_in a_ker V V' /
          (β * ((a_ker / (16 * 10 ^ 8) / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) :=
          div_le_div_of_nonneg_left (mul_nonneg hβ.le hS) hpos hden
      _ = innerCoarseCrossConst L z₀ r_in a_ker V V' /
          ((a_ker / (16 * 10 ^ 8) / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) :=
          mul_div_mul_left _ _ hβ.ne'

end

end Aperanton.PointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFieldsAtSharpnessOne4D
