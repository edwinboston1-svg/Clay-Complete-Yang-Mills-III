/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFields4D
import Aperanton.ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D
/-!
# The classical points of minimum of the chart of a clean ring group, from the centred potentials

Namespace
`Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupFromTheCentredPotentials4D`.

## What it binds

`puncturedChart_minimiser_displacement` of root 2103; `puncturedChart_flatChainConvex` of root
1988; the congruences of root 2099; `midConvexOn_of_dial_limit`,
`exists_classical_min_with_growth`, `layerDist_le_of_dial_approx` of root 2107;
`kappaStapledChart_eq_linear`, `annulusCleanCrossConst_mul`, `innerCoarseCrossConst_mul` of
root 2108.

## What it proves

1. `midConvexOn_sub_const`: a midpoint convex function less a constant is midpoint convex
   with the same modulus.
2. `puncturedChart_classical_minimiser_displacement_of_centred`: THE STATEMENT OF ROOT 2108
   WITH THE CHAINS CENTRED AT THE ZERO OF THE CHART. The hypothesis on the potentials reads the
   chain of the chart potential LESS ITS VALUE AT ZERO: at couplings with `η` as small as
   wanted it is within `η β` of `β w` on the box. The conclusion is that of root 2108: points
   of minimum of `w'`, `w` with the growth `κ₀ / 4` and
   `layerDist (n + 1 - m) x y ≤
   innerCoarseCrossConst a_ker V V' / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`.

## The field it works towards

The frame of the law in the dial (the plan page of the wall, 24.21): the bounds of the first
differences of the backgrounds at two coarse fields (the fields `h1` of
`frobNorm_mixed22_stapledPath_le`, root 2046, and of the plaquette statements of roots 2028
and 2042), and through them the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root 2066). Root 2108 asks the chain itself
within `η β` of `β w`; the chain holds a term that reads no chart coordinate (the part of the
potential of the links off the ring group, taken out by `puncturedExtConst`), whose share in
the coupling is not read here. In the centred form that term has left: the difference of the
chain at a point and at zero is the difference of the chart potential of the ring group at
the two points (`regStapledChartNegLogDensity_punctured_eq_flatLayered`, root 940), and for
SU(2) the closed form of the normaliser (roots 1520, 2109) writes that difference as `β`
times a function of the point plus a bounded term.

## Domain of the theorems

Every compact connected simple Lie group; every punctured ring group with a clean collar;
`0 < a_ker ≤ 1 / (10 ^ 17 d ^ 2)`; the box of the radius `r_sf` with `sqrt m r_sf ≤ r_0`.
-/

set_option autoImplicit false

namespace Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupFromTheCentredPotentials4D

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

/-! ## A constant taken from a midpoint convex function -/

/-- A midpoint convex function less a constant is midpoint convex with the same modulus. -/
theorem midConvexOn_sub_const {D : ℕ} {a b κ : ℝ} {W : (Fin D → ℝ) → ℝ}
    (h : MidConvexOn D a b W κ) (c : ℝ) : MidConvexOn D a b (fun z ↦ W z - c) κ := by
  intro x y hx hy
  have e := h x y hx hy
  change W (fun i ↦ (x i + y i) / 2) - c ≤
    (W x - c + (W y - c)) / 2 - κ / 8 * ∑ i : Fin D, (x i - y i) ^ 2
  linarith

/-! ## The classical points of minimum from the centred chains -/

/-- **THE STATEMENT OF ROOT 2108 WITH THE CHAINS CENTRED AT THE ZERO OF THE CHART.** Under the
    hypotheses of root 2108 on the lattice, two continuous functions `w`, `w'` of the chart
    coordinates of the chain: if for every `η > 0` there is a coupling `β > 0` at which the
    chains of the chart potentials at `V` and at `V'`, EACH LESS ITS VALUE AT ZERO, are within
    `η β` of `β w` and `β w'` on the box, then the conclusion of root 2108 holds: points of
    minimum `x`, `y` of `w'`, `w` on the box with the growth `κ₀ / 4`, and
    `layerDist (n + 1 - m) x y ≤
    innerCoarseCrossConst a_ker V V' / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`. -/
theorem puncturedChart_classical_minimiser_displacement_of_centred
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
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
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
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
        (∀ η : ℝ, 0 < η → ∃ β : ℝ, 0 < β ∧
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
            sharpNonTreeCoercivityConst a_ker / 8 / 2 →
          ∃ x y : Fin (flatDim D (n + 1)) → ℝ,
            (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) ∧ (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) ∧
            (∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
              w' x + sharpNonTreeCoercivityConst a_ker / 8 / 4 * ∑ i, (z i - x i) ^ 2 ≤
                w' z) ∧
            (∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
              w y + sharpNonTreeCoercivityConst a_ker / 8 / 4 * ∑ i, (z i - y i) ^ 2 ≤
                w z) ∧
            ∀ m ≤ n + 1, layerDist (flatLay D (n + 1)) (n + 1 - m) x y ≤
              innerCoarseCrossConst L z₀ r_in a_ker V V' /
                ((sharpNonTreeCoercivityConst a_ker / 8 / 2 -
                  annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) := by
  obtain ⟨r_a, hra_pos, hra_lt, hra_100, hdisp⟩ := puncturedChart_minimiser_displacement L
  obtain ⟨r_b, hrb_pos, -, -, hchain⟩ := puncturedChart_flatChainConvex L
  refine ⟨min r_a r_b, lt_min hra_pos hrb_pos, (min_le_left _ _).trans_lt hra_lt,
    (min_le_left _ _).trans hra_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker r_sf r_plaq r_align W_bg W_out V V' w w'
    ha_pos ha_max hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
    halign' hV hwc hwc' D happrox r hr hδ
  have hrm_a : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_a :=
    hrm_le.trans (min_le_left _ _)
  have hrm_b : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_b :=
    hrm_le.trans (min_le_right _ _)
  have hκ₀ : 0 < sharpNonTreeCoercivityConst a_ker / 8 := by
    have h : 0 < sharpNonTreeCoercivityConst a_ker := by
      unfold sharpNonTreeCoercivityConst
      exact lt_min (by norm_num) (by positivity)
    positivity
  have hk := killingRatio_pos L
  have hgap : 0 < sharpNonTreeCoercivityConst a_ker / 8 / 2 -
      annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) := by linarith
  -- the midpoint convexity of the two chains at every positive coupling
  have hconv : ∀ β : ℝ, 0 < β →
      MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
        (fun z ↦ puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
              (flatHead D (n + 1) z) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 z)
        (sharpNonTreeCoercivityConst a_ker / 8 * β) ∧
      MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
        (fun z ↦ puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
              (flatHead D (n + 1) z) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 z)
        (sharpNonTreeCoercivityConst a_ker / 8 * β) := by
    intro β hβ
    obtain ⟨-, -, -, -, -, hflat, -⟩ := hchain hNf z₀ r_in n H W_bg W_out V
      ha_pos ha_max hβ.le hrsf_pos hrplaq hralign hrm_b hr_cap hcollar_cap hplaq_col halign
    obtain ⟨-, -, -, -, -, hflat', -⟩ := hchain hNf z₀ r_in n H W_bg W_out V'
      ha_pos ha_max hβ.le hrsf_pos hrplaq hralign hrm_b hr_cap hcollar_cap hplaq_col halign'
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
    have hle : sharpNonTreeCoercivityConst a_ker / 8 * β ≤ kappaStapledChart L a_ker β := by
      rw [kappaStapledChart_eq_linear]
      linarith
    have hmc :
        MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
          (fun z ↦ puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
                (flatHead D (n + 1) z) +
              flatLayeredDensity D
                (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
                (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
                (n + 1) 0 z)
          (kappaStapledChart L a_ker β) := hflat
    have hmc0 : MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
        (fun z ↦ puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
            (flatHead D (n + 1) z) +
          flatLayeredDensity D
            (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
            (n + 1) 0 z) (kappaStapledChart L a_ker β) := hflat'
    rw [hdens] at hmc0
    exact ⟨hmc0.mono hle, hmc.mono hle⟩
  -- the two centred chains are midpoint convex with the same moduli
  have hconvc : ∀ β : ℝ, 0 < β →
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
        (sharpNonTreeCoercivityConst a_ker / 8 * β) ∧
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
        (sharpNonTreeCoercivityConst a_ker / 8 * β) :=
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
        (sharpNonTreeCoercivityConst a_ker / 8 * β) ∧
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
    exact ⟨β, hβ, (hconvc β hβ).1, hF'⟩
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
        (sharpNonTreeCoercivityConst a_ker / 8 * β) ∧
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
    exact ⟨β, hβ, (hconvc β hβ).2, hF⟩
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
  obtain ⟨β, hβ, hF', hF⟩ := happrox η hη
  have hδβ : annulusCleanCrossConst L (a_ker * β) β * (r - r⁻¹) <
      kappaStapledChart L a_ker β / 2 := by
    rw [annulusCleanCrossConst_mul, kappaStapledChart_eq_linear]
    have h1 : β * annulusCleanCrossConst L a_ker 1 * (r - r⁻¹) <
        β * (sharpNonTreeCoercivityConst a_ker / 8 / 2) := by
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left hδ hβ
    linarith
  obtain ⟨xβ, yβ, hxβ, hyβ, hgxβ, hgyβ, hlay⟩ := hdisp hNf z₀ r_in n H W_bg W_out V V'
    ha_pos ha_max hβ.le hrsf_pos hrplaq hralign hrm_a hr_cap hcollar_cap hplaq_col halign
    halign' hV r hr hδβ
  have hκβ : 0 ≤ kappaStapledChart L a_ker β / 4 := by
    rw [kappaStapledChart_eq_linear]
    positivity
  refine ⟨β, hβ, hF', hF, xβ, yβ, hxβ, hyβ, fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · have h0 : 0 ≤ kappaStapledChart L a_ker β / 4 * ∑ i, (z i - xβ i) ^ 2 :=
      mul_nonneg hκβ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    exact sub_le_sub_right ((le_add_of_nonneg_right h0).trans (hgxβ z hz)) _
  · have h0 : 0 ≤ kappaStapledChart L a_ker β / 4 * ∑ i, (z i - yβ i) ^ 2 :=
      mul_nonneg hκβ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    exact sub_le_sub_right ((le_add_of_nonneg_right h0).trans (hgyβ z hz)) _
  · refine (hlay m hm).trans ?_
    rw [innerCoarseCrossConst_mul L z₀ r_in ha_pos.le hβ.le, annulusCleanCrossConst_mul,
      kappaStapledChart_eq_linear]
    have hS : 0 ≤ innerCoarseCrossConst L z₀ r_in a_ker V V' :=
      innerCoarseCrossConst_nonneg L z₀ r_in a_ker V V'
    have hrm : 0 < r ^ m := pow_pos (by linarith) m
    have hden : β * ((sharpNonTreeCoercivityConst a_ker / 8 / 2 -
        annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) ≤
        ((sharpNonTreeCoercivityConst a_ker / 8 * β + killingRatio L / 48) / 2 -
          β * annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m := by
      have e : ((sharpNonTreeCoercivityConst a_ker / 8 * β + killingRatio L / 48) / 2 -
          β * annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m =
          β * ((sharpNonTreeCoercivityConst a_ker / 8 / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) +
            killingRatio L / 96 * r ^ m := by ring
      rw [e]
      have : 0 ≤ killingRatio L / 96 * r ^ m := by positivity
      linarith
    have hpos : 0 < β * ((sharpNonTreeCoercivityConst a_ker / 8 / 2 -
        annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) :=
      mul_pos hβ (mul_pos hgap hrm)
    calc β * innerCoarseCrossConst L z₀ r_in a_ker V V' /
          (((sharpNonTreeCoercivityConst a_ker / 8 * β + killingRatio L / 48) / 2 -
            β * annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)
        ≤ β * innerCoarseCrossConst L z₀ r_in a_ker V V' /
          (β * ((sharpNonTreeCoercivityConst a_ker / 8 / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m)) :=
          div_le_div_of_nonneg_left (mul_nonneg hβ.le hS) hpos hden
      _ = innerCoarseCrossConst L z₀ r_in a_ker V V' /
          ((sharpNonTreeCoercivityConst a_ker / 8 / 2 -
            annulusCleanCrossConst L a_ker 1 * (r - r⁻¹)) * r ^ m) :=
          mul_div_mul_left _ _ hβ.ne'

end

end Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupFromTheCentredPotentials4D
