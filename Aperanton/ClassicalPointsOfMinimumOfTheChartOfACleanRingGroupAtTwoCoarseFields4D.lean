/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
import Aperanton.ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D
/-!
# The classical points of minimum of the chart of a clean ring group at two coarse fields

Namespace
`Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFields4D`.

## What it binds

`puncturedChart_minimiser_displacement` of root 2103; `puncturedChart_flatChainConvex` of root
1988; `puncturedLayerCoupling_congr_coarse`, `puncturedOuterPot_congr_coarse`,
`innerCoarseCrossConst` of root 2099; `midConvexOn_of_dial_limit`,
`exists_classical_min_with_growth`, `layerDist_le_of_dial_approx` of root 2107.

## What it proves

1. `kappaStapledChart_eq_linear`, `annulusCleanCrossConst_mul`, `innerCoarseCrossConst_mul`:
   the modulus of the chart potential is `sharpNonTreeCoercivityConst a_ker / 8 * β` plus the
   Killing term; the cross constant of two neighbouring shells and the cross constant of the
   inner potentials at two coarse fields are proportional to the coupling.
2. `puncturedChart_classical_minimiser_displacement`: THE POINTS OF MINIMUM OF THE PART OF THE
   CHART POTENTIAL LINEAR IN THE COUPLING. For every simple group, every punctured ring group
   with a clean collar, two coarse fields `V`, `V'` aligned with the background that agree off
   the innermost shell distance, and continuous `w`, `w'` such that at couplings with `η` as
   small as wanted the chains of the chart potentials at `V`, `V'` are within `η β` of `β w`,
   `β w'` on the box: for `κ₀ = sharpNonTreeCoercivityConst a_ker / 8`,
   `ℓ₁ = annulusCleanCrossConst L a_ker 1` and `r ≥ 1` with `ℓ₁ (r - r⁻¹) < κ₀ / 2`, the
   functions `w'`, `w` have points of minimum `x`, `y` of the box, with the growth `κ₀ / 4`,
   and `layerDist (n + 1 - m) x y ≤
   innerCoarseCrossConst a_ker V V' / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)` on the `m`-th shell.

## The field it works towards

The frame of the law in the dial (the plan page of the wall, 24.21): the chart is taken at a
background that is a point of minimum of the part of the chart potential linear in the
coupling. Statement 2 is the bound of the first differences of those backgrounds at two
coarse fields, shell by shell: the fields `h1` of `frobNorm_mixed22_stapledPath_le` (root
2046) and of the plaquette statements of roots 2028 and 2042, and through them the hypothesis
`hchart` of `abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root 2066). Its one hypothesis
on the potentials is the closeness of the chain to `β w`; for SU(2) the chart potential is
`β w + J + ρ_β` with `J` bounded on the box and `ρ_β` minus the sum over the coarse links of
`peak (a_ker β r)` (root 1520), of the order of a logarithm of `β`.

## Domain of the theorems

Every compact connected simple Lie group; every punctured ring group with a clean collar;
`0 < a_ker ≤ 1 / (10 ^ 17 d ^ 2)`; the box of the radius `r_sf` with `sqrt m r_sf ≤ r_0`.
-/

set_option autoImplicit false

namespace Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFields4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
open Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
open Aperanton.ClassicalFrameOfAFamilyOfPotentialsInADialAsTheLimitOfItsPointsOfMinimum4D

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

/-! ## The constants of the chart potential in the coupling -/

/-- The modulus of the chart potential is of the first degree in the coupling. -/
theorem kappaStapledChart_eq_linear
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (a_ker β : ℝ) :
    kappaStapledChart L a_ker β =
      sharpNonTreeCoercivityConst a_ker / 8 * β + killingRatio L / 48 := by
  unfold kappaStapledChart
  ring

/-- The cross constant of two neighbouring shells is proportional to the coupling. -/
theorem annulusCleanCrossConst_mul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (a_ker β : ℝ) :
    annulusCleanCrossConst L (a_ker * β) β = β * annulusCleanCrossConst L a_ker 1 := by
  unfold annulusCleanCrossConst
  ring

/-- The cross constant of the inner potentials at two coarse fields is proportional to the
    coupling. -/
theorem innerCoarseCrossConst_mul
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (r_in : ℕ) {a_ker β : ℝ} (ha : 0 ≤ a_ker) (hβ : 0 ≤ β)
    (V V' : Link4D Nc → G) :
    innerCoarseCrossConst L z₀ r_in (a_ker * β) V V' =
      β * innerCoarseCrossConst L z₀ r_in a_ker V V' := by
  unfold innerCoarseCrossConst
  rw [abs_mul, abs_of_nonneg ha, abs_of_nonneg hβ]
  ring

/-! ## The classical points of minimum at two coarse fields -/

/-- **THE POINTS OF MINIMUM OF THE PART OF THE CHART POTENTIAL LINEAR IN THE COUPLING, AT TWO
    COARSE FIELDS THAT DIFFER ON THE INNERMOST SHELL.** For every simple group there is `r_0`
    such that for every punctured ring group with a clean collar (the hypotheses of root 1988,
    which hold no coupling), two coarse fields `V`, `V'` aligned with the background that agree
    off the innermost shell distance, and two continuous functions `w`, `w'` of the chart
    coordinates of the chain: if for every `η > 0` there is a coupling `β > 0` at which the
    chains of the chart potentials at `V` and at `V'` are within `η β` of `β w` and `β w'` on
    the box, then for `κ₀ = sharpNonTreeCoercivityConst a_ker / 8`,
    `ℓ₁ = annulusCleanCrossConst L a_ker 1` and every `r ≥ 1` with `ℓ₁ (r - r⁻¹) < κ₀ / 2`,
    `w'` and `w` have points of minimum `x`, `y` of the box, from which they grow like
    `κ₀ / 4` times the square of the distance, and on the `m`-th shell from the inside
    `layerDist (n + 1 - m) x y ≤
    innerCoarseCrossConst a_ker V V' / ((κ₀ / 2 - ℓ₁ (r - r⁻¹)) r ^ m)`. -/
theorem puncturedChart_classical_minimiser_displacement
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
            |(puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
                  (flatHead D (n + 1) z) +
                flatLayeredDensity D
                  (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
                  (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
                  (n + 1) 0 z) - β * w' z| ≤ η * β) ∧
          (∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
            |(puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
                  (flatHead D (n + 1) z) +
                flatLayeredDensity D
                  (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
                  (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
                  (n + 1) 0 z) - β * w z| ≤ η * β)) →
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
            (n + 1) 0 z) (sharpNonTreeCoercivityConst a_ker / 8 * β) ∧
      MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
        (fun z ↦ puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
            (flatHead D (n + 1) z) +
          flatLayeredDensity D
            (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (n + 1) 0 z) (sharpNonTreeCoercivityConst a_ker / 8 * β) := by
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
    have hmc : MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
        (fun z ↦ puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
            (flatHead D (n + 1) z) +
          flatLayeredDensity D
            (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (n + 1) 0 z) (kappaStapledChart L a_ker β) := hflat
    have hmc0 : MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
        (fun z ↦ puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
            (flatHead D (n + 1) z) +
          flatLayeredDensity D
            (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V')
            (n + 1) 0 z) (kappaStapledChart L a_ker β) := hflat'
    rw [hdens] at hmc0
    exact ⟨hmc0.mono hle, hmc.mono hle⟩
  -- the two parts linear in the coupling are midpoint convex, and have points of minimum
  have hlim' : ∀ η : ℝ, 0 < η → ∃ β : ℝ, 0 < β ∧
      MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
        (fun z ↦ puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
            (flatHead D (n + 1) z) +
          flatLayeredDensity D
            (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (n + 1) 0 z) (sharpNonTreeCoercivityConst a_ker / 8 * β) ∧
      ∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        |(puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
              (flatHead D (n + 1) z) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 z) - β * w' z| ≤ η * β := by
    intro η hη
    obtain ⟨β, hβ, hF', -⟩ := happrox η hη
    exact ⟨β, hβ, (hconv β hβ).1, hF'⟩
  have hlim : ∀ η : ℝ, 0 < η → ∃ β : ℝ, 0 < β ∧
      MidConvexOn (flatDim D (n + 1)) (-r_sf) r_sf
        (fun z ↦ puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
            (flatHead D (n + 1) z) +
          flatLayeredDensity D
            (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
            (n + 1) 0 z) (sharpNonTreeCoercivityConst a_ker / 8 * β) ∧
      ∀ z : Fin (flatDim D (n + 1)) → ℝ, (∀ i, z i ∈ Set.Icc (-r_sf) r_sf) →
        |(puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
              (flatHead D (n + 1) z) +
            flatLayeredDensity D
              (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
              (n + 1) 0 z) - β * w z| ≤ η * β := by
    intro η hη
    obtain ⟨β, hβ, -, hF⟩ := happrox η hη
    exact ⟨β, hβ, (hconv β hβ).2, hF⟩
  have hab : -r_sf ≤ r_sf := by linarith
  obtain ⟨xs, hxs, hgx⟩ := exists_classical_min_with_growth hab hwc' hlim'
  obtain ⟨ys, hys, hgy⟩ := exists_classical_min_with_growth hab hwc hlim
  refine ⟨xs, ys, hxs, hys, hgx, hgy, fun m hm ↦ ?_⟩
  -- the bound of root 2103 at every positive coupling is at most the bound with no coupling
  refine layerDist_le_of_dial_approx (flatLay D (n + 1)) (n + 1 - m)
    (F := fun β z ↦ puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V
        (flatHead D (n + 1) z) +
      flatLayeredDensity D
        (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
        (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
        (n + 1) 0 z)
    (F' := fun β z ↦ puncturedInnerPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V'
        (flatHead D (n + 1) z) +
      flatLayeredDensity D
        (puncturedLayerCoupling L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
        (fun _ ↦ puncturedOuterPot L hNf z₀ r_in (n + 1) H (a_ker * β) β W_bg W_out V)
        (n + 1) 0 z)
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
    exact (le_add_of_nonneg_right h0).trans (hgxβ z hz)
  · have h0 : 0 ≤ kappaStapledChart L a_ker β / 4 * ∑ i, (z i - yβ i) ^ 2 :=
      mul_nonneg hκβ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    exact (le_add_of_nonneg_right h0).trans (hgyβ z hz)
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

end Aperanton.ClassicalPointsOfMinimumOfTheChartOfACleanRingGroupAtTwoCoarseFields4D
