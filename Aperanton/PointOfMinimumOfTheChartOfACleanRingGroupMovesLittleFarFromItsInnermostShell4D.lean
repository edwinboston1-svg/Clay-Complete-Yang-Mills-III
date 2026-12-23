/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D
import Aperanton.PotentialsOfThePuncturedShellsAtTwoCoarseFieldsThatDifferOnTheInnermostShell4D
import Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
/-!
# The point of minimum of the chart of a clean ring group moves little far from its innermost shell

Namespace
`Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D`.

## What it binds

`puncturedChart_flatChainConvex` of root 1988 (the chart potential of a clean punctured ring
group as a flat chain of shells, with no hypothesis of its own);
`puncturedLayerCoupling_congr_coarse`, `puncturedOuterPot_congr_coarse`,
`puncturedInnerPot_cross_coarse`, `innerCoarseCrossConst` of root 2099 (the potentials of the
shells at two coarse fields that differ on the innermost shell);
`flatChain_minimiser_displacement` of root 2102; `flatLay` of root 2098; `layerDist` of root
2085.

## What it proves

1. `flatLayeredDensity_congr_couplings`: the flat density of the layers `0, …, n` reads the
   couplings `A k` for `k < n` alone.
2. `puncturedChart_minimiser_displacement`: THE POINT OF MINIMUM OF THE CHART POTENTIAL OF A
   CLEAN RING GROUP MOVES LITTLE FAR FROM ITS INNERMOST SHELL. There is `r_0 > 0` such that
   for every simple group, every punctured ring group of `n + 2` shells with a clean collar
   (the hypotheses of root 1988: `a_ker ≤ 1 / (10 ^ 17 d ^ 2)`, the box of the radius `r_sf`,
   the background smooth on the collar), and two coarse fields `V`, `V'`, both aligned with
   the background, that agree on every coarse link whose greatest shell distance is not
   `r_in`: for every `r ≥ 1` with `ℓ_c (r - r⁻¹) < κ / 2`
   (`ℓ_c = annulusCleanCrossConst`, `κ = kappaStapledChart`), the chains of the chart
   potentials at `V'` and at `V` have points of minimum `x`, `y` of the box, from which they
   grow at least like `κ / 4` times the square of the distance, and on the `m`-th shell from
   the inside
   `layerDist (n + 1 - m) x y ≤ innerCoarseCrossConst V V' / ((κ / 2 - ℓ_c (r - r⁻¹)) r ^ m)`,
   with `innerCoarseCrossConst = 15 |a| ∑ frobNorm (V' ℓ - V ℓ)` over the coarse links of the
   shell distance `r_in`.

## The field it works towards

The bounds of the first differences of the backgrounds at two coarse fields: the fields `h1`
of `frobNorm_mixed22_stapledPath_le` (root 2046) and of the plaquette statements of roots
2028 and 2042, and through them the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws` (root 2066). Statement 2 has no hypothesis on
the potentials: the modulus, the couplings and the Lipschitz constant are those of the
lattice. The rate `r` is fixed by `ℓ_c / κ` alone, and the bound holds no number of shells and
no size of the ring group: a constant of the block step that does not depend on the box.

## Domain of the theorems

Every compact connected simple Lie group in its carrier, every lattice with `Nf = 2 Nc`,
every centre, inner radius, number of shells and set of holes, every sharpness
`a_ker ≤ 1 / (10 ^ 17 d ^ 2)` and coupling `β ≥ 0`, under the clean collar of root 1988.
-/

set_option autoImplicit false

namespace Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D

open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.DisplacementOfTheMinimiserOfALayeredEnergyUnderAChangeAtOneEndDecays4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.FlatChainOfLayersInTheLayerFormatAndTheCouplingsOfItsNeighbouringLayers4D
open Aperanton.DecayOfTheDisplacementOfAMinimiserFromTheJointModulusByWeightedTailSums4D
open Aperanton.PointOfMinimumOfAFlatChainMovesLittleFarFromAChangeOfItsHeadPotential4D
open Aperanton.ResponseToATermOfTheOutermostShellOnTheChartOfACleanRingGroup4D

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

/-! ## Section 1. The density of a flat chain at equal couplings -/

/-- The flat density of the layers `0, …, n` reads the couplings `A k` for `k < n` alone. -/
theorem flatLayeredDensity_congr_couplings (D : ℕ → ℕ)
    {A A' : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    (B : ℝ → (Fin (D 0) → ℝ) → ℝ) (t : ℝ) :
    ∀ n : ℕ, (∀ k < n, A' k = A k) →
      flatLayeredDensity D A' B n t = flatLayeredDensity D A B n t
  | 0, _ => rfl
  | n + 1, h => by
      have ih := flatLayeredDensity_congr_couplings D B t n fun k hk ↦
        h k (Nat.lt_succ_of_lt hk)
      funext z
      change A' n (flatHead D (n + 1) z) (flatHead D n (flatTail D n z)) +
          flatLayeredDensity D A' B n t (flatTail D n z) =
        A n (flatHead D (n + 1) z) (flatHead D n (flatTail D n z)) +
          flatLayeredDensity D A B n t (flatTail D n z)
      rw [ih, h n (Nat.lt_succ_self n)]

/-! ## Section 2. The points of minimum of the chart of a clean ring group at two coarse fields -/

/-- **THE POINT OF MINIMUM OF THE CHART POTENTIAL OF A CLEAN RING GROUP MOVES LITTLE FAR FROM
    ITS INNERMOST SHELL.** There is `r_0 > 0` such that for every punctured ring group with a
    clean collar (the hypotheses of `puncturedChart_flatChainConvex`), and two coarse fields
    `V`, `V'`, both aligned with the background, that agree on every coarse link whose
    greatest shell distance is not `r_in`: for every `r ≥ 1` with
    `annulusCleanCrossConst (r - r⁻¹) < kappaStapledChart / 2`, the chains of the chart
    potentials at `V'` and at `V` have points of minimum `x`, `y` of the box (with the growth
    `κ / 4`), and on the `m`-th shell from the inside (`m ≤ n + 1`)
    `layerDist (n + 1 - m) x y ≤ innerCoarseCrossConst / ((κ / 2 - ℓ_c (r - r⁻¹)) r ^ m)`. -/
theorem puncturedChart_minimiser_displacement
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
        {a_ker β r_sf r_plaq r_align : ℝ}
        (W_bg : NonTreeIn4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (puncturedAnnulus4D z₀ r_in (n + 1) H) → G)
        (V V' : Link4D Nc → G),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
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
        let D := puncturedShellDim4D L hNf z₀ r_in (n + 1) H
        let κ := kappaStapledChart L a_ker β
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
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hchain⟩ := puncturedChart_flatChainConvex L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ r_in n H a_ker β r_sf r_plaq r_align W_bg W_out V V'
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
    halign' hV D κ ℓ_c J J' A B₀ r hr hδ
  obtain ⟨-, hℓ_nn, hB_c, hJ_c, hA_c, hflat, hX⟩ := hchain hNf z₀ r_in n H W_bg W_out V
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign
  obtain ⟨-, -, -, hJ_c', -, hflat', -⟩ := hchain hNf z₀ r_in n H W_bg W_out V'
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign'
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

end

end Aperanton.PointOfMinimumOfTheChartOfACleanRingGroupMovesLittleFarFromItsInnermostShell4D
