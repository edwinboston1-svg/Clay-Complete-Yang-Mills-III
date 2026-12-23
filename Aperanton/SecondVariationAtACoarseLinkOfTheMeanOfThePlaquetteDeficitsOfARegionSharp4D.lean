/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondVariationAtACoarseLinkOfTheMeanOfThePlaquetteDeficitsOfARegion4D
import Aperanton.SecondVariationAlongAOneParameterSubgroupAtACoarseLinkOfASumOverARegionSharp4D

/-!
# The second variation at a coarse link of the mean of the plaquette deficits of a region, at a
# sharpness of the order one

Namespace
`Aperanton.SecondVariationAtACoarseLinkOfTheMeanOfThePlaquetteDeficitsOfARegionSharp4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

`SharpChartConvexity` and `kappaSharpChart` of root 2132; the statements of root 2013 that hold
no window, by name; the statements of the line restated before it at a sharpness of the order one.

## What it proves

The statements of root 2013 that carry the window `a_ker ≤ 1 / (10 ^ 17 * d ^ 2)` and the cap
`sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * d)` of root 852, with both replaced by
`0 < a_ker ≤ 1`, `a_ker β ≥ 4` and `2 sqrt m r_sf + r_plaq + r_align ≤ a_ker / 10 ^ 18`, for a
group with `SharpChartConvexity` (SU(2): `su2_sharpChartConvexity`, root 2132), at the modulus
`kappaSharpChart L a_ker β`:

* `concentricBall_second_variation_along_oneParam_family_le_sharp`.
* `concentricBall_second_variation_of_plaquetteDeficits_le_sharp`.

The proofs are those of root 2013 with the convexity of the chart taken from the hypothesis.

## The field it works towards

`hchart` of root 2066 and the step from a rung on of root 2096, through the second variation of
the pinned block of a rung in a coarse link: this module takes the place of root 2013 in that
line at a sharpness of the order one.

## Domain of the theorems

Compact connected simple Lie groups with `SharpChartConvexity`; `0 < a_ker ≤ 1`, `a_ker β ≥ 4`;
the other hypotheses are those of root 2013.
-/

set_option autoImplicit false

namespace Aperanton.SecondVariationAtACoarseLinkOfTheMeanOfThePlaquetteDeficitsOfARegionSharp4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OuterShellCondMeanExponentialMomentAndCoarseFieldResponse4D
open Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GroupCutoffOneOnGoodCollarAndStrideGroupsJointRoughWeight4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.PuncturedAnnulusShellRuleAndLatticeFineSliceRungStep4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.NonTreeTouchSplitPerLinkEquipartitionAndPuncturedPocket4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.PuncturedFreeHoleChartEquipartitionAndFading4D
open Aperanton.OneRungPocketWeightAtFixedCoarseFieldByRegionInduction4D
open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton.ContinuumO4Restoration4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.VaryingLayerSchurModulusAndFlatBoxExteriorFading4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.LayerChainNonnegativePickupRatioTwoExteriors4D
open Aperanton.StapledKernelCrossLipschitzAndTopLevelCondFluctFading4D
open Aperanton.LipschitzSquareExponentialMomentUnderMidpointConvexDensity4D
open Aperanton.NestedShellGroupRoughContractionAndDyadicRungSum4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.ConcentricBallChartEventFourPointRatio4D
open Aperanton.OneRungCentredReductionAndRoughStepOnLattice4D
open Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.CovarianceOfACorePickupAndAPickupOfAnOuterBlockOfLayersDecays4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.BoxCovarianceOfACorePickupAndAnOuterPickupOnTheCleanBall4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.KillingCurvatureAndHalfTimeEntropy4D
open Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D
open Aperanton.SecondDifferenceOfTheMeanOfASumOverARegionHoldsNoSizeOfTheBall4D
open Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
open Aperanton.SecondVariationAlongAOneParameterSubgroupAtACoarseLinkOfASumOverARegion4D
open Aperanton.MidpointConvexityOfTheRegionalChartPotentialAtSharpnessOneFromTheLawOfThePeak4D
open Aperanton.SecondVariationAtACoarseLinkOfTheMeanOfThePlaquetteDeficitsOfARegion4D
open Aperanton.SecondVariationAlongAOneParameterSubgroupAtACoarseLinkOfASumOverARegionSharp4D

noncomputable section

/-- **The second variation over a region for a family indexed by any type.** The statement
    of root 2009 with the index type of the family of local terms bound after the lattice. -/
theorem concentricBall_second_variation_along_oneParam_family_le_sharp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) (M : ℕ)
        {a_ker β r_sf r_plaq r_align t Lmax Nn : ℝ} {p : ℕ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 M) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 M) → G)
        (Vc : ℝ → Link4D Nc → G) (v₀ : carrierRange L) (X : rangeTangent L)
        {ι : Type} (I : Finset ι) (jj nn : ι → ℕ)
        (Ψ : ι → (Link4D Nf → carrierRange L) → ℝ) (LH aG : ι → ℝ),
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
            regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 M) →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf
              (concentricBlockAnnulus4D z₀ 0 M) W_bg_Λ W_out))
              p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ s : ℝ, |s| ≤ t →
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 M),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 M) W_bg_Λ W_out))
                ℓ η σ)⁻¹ *
              carrierOnto L (Vc s ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ (s : ℝ) (ℓ : Link4D Nc), ℓ ≠ ((z₀, μ) : Link4D Nc) → Vc s ℓ = Vc 0 ℓ) →
        (∀ s : ℝ, carrierOnto L (Vc s ((z₀, μ) : Link4D Nc)) = v₀ * oneParam L X s) →
        t * frobNorm X.1 ≤ 1 / 2 →
        0 ≤ t →
        (∀ i ∈ I, M = jj i + (nn i + 1) + 1 + 1) →
        (∀ i ∈ I, Continuous (Ψ i)) → (∀ i ∈ I, 0 ≤ LH i) →
        (∀ i ∈ I, ∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf,
            M ≤ siteInfDist z₀ (fineBlock4D hNf e.1) + jj i →
            siteInfDist z₀ (fineBlock4D hNf e.1) ≤ M →
            U₁ e = U₂ e) →
          Ψ i U₁ = Ψ i U₂) →
        (∀ i ∈ I, ∀ U : Link4D Nf → carrierRange L, |Ψ i U| ≤ aG i) →
        (∀ i ∈ I, ∀ x x' : Fin (flatDim (coalesceFatDim
            (annulusShellDim4D L hNf z₀ 0 (jj i + (nn i + 1) + 1 + 1))
            (jj i + (nn i + 1)) 1) (jj i)) → ℝ,
          (∀ k, x k ∈ Set.Icc (-r_sf) r_sf) → (∀ k, x' k ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ i (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 M) W_bg_Λ (fun _ ↦ 1)))
                (embedOuterBlockVec L hNf z₀ (jj i) (nn i) 1 x)) -
              Ψ i (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 M) W_bg_Λ (fun _ ↦ 1)))
                (embedOuterBlockVec L hNf z₀ (jj i) (nn i) 1 x'))| ≤
            LH i * Real.sqrt (∑ k, (x k - x' k) ^ 2)) →
        (∀ i ∈ I, LH i ≤ Lmax) → 0 ≤ Lmax → 0 ≤ Nn →
        (∀ k : ℕ, ((I.filter fun i ↦ nn i = k).card : ℝ) ≤ Nn * ((k : ℝ) + 1) ^ p) →
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 M
        let κ := kappaSharpChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let N_ch := regBlockFibreDim L hNf Λ_ann
        let fld : (Fin N_ch → ℝ) → Link4D Nf → carrierRange L := fun x_Λ ↦
          blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ_ann x_Λ)
        |boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc t))
              (fun x ↦ ∑ i ∈ I, Ψ i (fld x)) +
            boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc (-t)))
              (fun x ↦ ∑ i ∈ I, Ψ i (fld x)) -
            2 * boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc 0))
              (fun x ↦ ∑ i ∈ I, Ψ i (fld x))| ≤
          (((15 * |a_ker * β| * (4 * frobNorm X.1 ^ 2) +
                4 * (|a_ker * β| * ((L.repDim : ℝ) ^ 2 * (2 * frobNorm X.1))) *
                  (15 * |a_ker * β| * (2 * frobNorm X.1))) *
              ℓ_c * (ℓ_c / κ) / κ * Lmax / κ) * Nn *
            shellConst p (Real.sqrt (ℓ_c ^ 2 / (ℓ_c ^ 2 + κ ^ 2)))) * t ^ 2 := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, hreg⟩ :=
    concentricBall_second_variation_along_oneParam_region_le_sharp L hS (ι := ℕ)
  refine ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ M a_ker β r_sf r_plaq r_align t Lmax Nn p
    W_bg_Λ W_out Vc v₀ X ι I jj nn Ψ LH aG
    ha_pos ha_one ha4 hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_all
    hoff hcurve hX ht hMi hΨc hLH hΨloc hΨb hΨlip hLmax hLmax0 hNn hcard
  rcases I.eq_empty_or_nonempty with hI | ⟨d, hd⟩
  · -- the empty family
    subst hI
    have h := hreg hNf z₀ μ M (Lmax := Lmax) (Nn := Nn) (p := p) W_bg_Λ W_out Vc v₀ X
      (∅ : Finset ℕ) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      ha_pos ha_one ha4 hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_all
      hoff hcurve hX ht
      (fun i hi ↦ by simp at hi) (fun i hi ↦ by simp at hi) (fun i hi ↦ by simp at hi)
      (fun i hi ↦ by simp at hi) (fun i hi ↦ by simp at hi) (fun i hi ↦ by simp at hi)
      (fun i hi ↦ by simp at hi) hLmax0 hNn
      (fun k ↦ by
        simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg hNn (pow_nonneg (by positivity) p))
    simpa only [Finset.sum_empty] using h
  · -- the family listed by the naturals below its number of members
    have hpick : ∀ i : ℕ, pickOf I d i ∈ I := pickOf_mem hd
    have h := hreg hNf z₀ μ M (Lmax := Lmax) (Nn := Nn) (p := p) W_bg_Λ W_out Vc v₀ X
      (Finset.range I.card)
      (fun i ↦ jj (pickOf I d i)) (fun i ↦ nn (pickOf I d i)) (fun i ↦ Ψ (pickOf I d i))
      (fun i ↦ LH (pickOf I d i)) (fun i ↦ aG (pickOf I d i))
      ha_pos ha_one ha4 hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_all
      hoff hcurve hX ht
      (fun i _ ↦ hMi _ (hpick i)) (fun i _ ↦ hΨc _ (hpick i)) (fun i _ ↦ hLH _ (hpick i))
      (fun i _ ↦ hΨloc _ (hpick i)) (fun i _ ↦ hΨb _ (hpick i))
      (fun i _ ↦ hΨlip _ (hpick i)) (fun i _ ↦ hLmax _ (hpick i)) hLmax0 hNn
      (fun k ↦ (le_of_eq (congrArg (Nat.cast : ℕ → ℝ)
        (card_filter_range_pickOf I d (fun i ↦ nn i = k)))).trans (hcard k))
    have hs : ∀ U : Link4D Nf → carrierRange L,
        ∑ i ∈ Finset.range I.card, Ψ (pickOf I d i) U = ∑ i ∈ I, Ψ i U :=
      fun U ↦ sum_range_card_pickOf I d (fun i ↦ Ψ i U)
    simpa only [hs] using h

/-- **The second variation at a coarse link of the mean of the plaquette deficits of a
    region.** For a finite set of fine plaquettes at least three shells from the link, with
    at most `Nn (k + 1) ^ q` of them at each number of shells: no radius of the ball and no
    number of plaquettes enters the bound. -/
theorem concentricBall_second_variation_of_plaquetteDeficits_le_sharp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (hS : SharpChartConvexity L) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) (M : ℕ)
        {a_ker β r_sf r_plaq r_align t Nn : ℝ} {q : ℕ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 M) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 M) → G)
        (Vc : ℝ → Link4D Nc → G) (v₀ : carrierRange L) (X : rangeTangent L)
        (P : Finset (Plaquette4D Nf)) (jj nn : Plaquette4D Nf → ℕ),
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
            regCollarBlocks Nc 1 (concentricBlockAnnulus4D z₀ 0 M) →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf
              (concentricBlockAnnulus4D z₀ 0 M) W_bg_Λ W_out))
              p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ s : ℝ, |s| ≤ t →
          ∀ ℓ ∈ regActiveCoarseLinks Nc (concentricBlockAnnulus4D z₀ 0 M),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 M) W_bg_Λ W_out))
                ℓ η σ)⁻¹ *
              carrierOnto L (Vc s ℓ)).1.1) - 1) ≤ 2 * r_align) →
        (∀ (s : ℝ) (ℓ : Link4D Nc), ℓ ≠ ((z₀, μ) : Link4D Nc) → Vc s ℓ = Vc 0 ℓ) →
        (∀ s : ℝ, carrierOnto L (Vc s ((z₀, μ) : Link4D Nc)) = v₀ * oneParam L X s) →
        t * frobNorm X.1 ≤ 1 / 2 →
        0 ≤ t →
        (∀ p ∈ P, M = jj p + (nn p + 1) + 1 + 1) →
        (∀ p ∈ P, ∀ s : Site4D Nf,
          s = p.1 ∨ s = shiftSite4D p.1 p.2.1.1 ∨ s = shiftSite4D p.1 p.2.1.2 →
          M ≤ siteInfDist z₀ (fineBlock4D hNf s) + jj p ∧
            siteInfDist z₀ (fineBlock4D hNf s) ≤ M) →
        0 ≤ Nn →
        (∀ k : ℕ, ((P.filter fun p ↦ nn p = k).card : ℝ) ≤ Nn * ((k : ℝ) + 1) ^ q) →
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 M
        let κ := kappaSharpChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let N_ch := regBlockFibreDim L hNf Λ_ann
        let fld : (Fin N_ch → ℝ) → Link4D Nf → carrierRange L := fun x_Λ ↦
          blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ_ann x_Λ)
        |boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc t))
              (fun x ↦ ∑ p ∈ P,
                ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D (fld x) p))) +
            boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc (-t)))
              (fun x ↦ ∑ p ∈ P,
                ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D (fld x) p))) -
            2 * boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc 0))
              (fun x ↦ ∑ p ∈ P,
                ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D (fld x) p)))| ≤
          (((15 * |a_ker * β| * (4 * frobNorm X.1 ^ 2) +
                4 * (|a_ker * β| * ((L.repDim : ℝ) ^ 2 * (2 * frobNorm X.1))) *
                  (15 * |a_ker * β| * (2 * frobNorm X.1))) *
              ℓ_c * (ℓ_c / κ) / κ * (6 * Real.sqrt (L.repDim : ℝ)) / κ) * Nn *
            shellConst q (Real.sqrt (ℓ_c ^ 2 / (ℓ_c ^ 2 + κ ^ 2)))) * t ^ 2 := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, hreg⟩ :=
    concentricBall_second_variation_along_oneParam_family_le_sharp L hS
  refine ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ M a_ker β r_sf r_plaq r_align t Nn q
    W_bg_Λ W_out Vc v₀ X P jj nn
    ha_pos ha_one ha4 hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_all
    hoff hcurve hX ht hMi hsites hNn hcard
  have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 := by linarith
  have key : ∀ a b c : ℝ, |(c - a) - (c - b)| = |a - b| := fun a b c ↦ by
    rw [show (c - a) - (c - b) = -(a - b) by ring, abs_neg]
  exact hreg hNf z₀ μ M (Lmax := 6 * Real.sqrt (L.repDim : ℝ)) (Nn := Nn) (p := q)
    W_bg_Λ W_out Vc v₀ X P jj nn
    (fun p U ↦ (L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U p))
    (fun _ ↦ 6 * Real.sqrt (L.repDim : ℝ))
    (fun _ ↦ (L.repDim : ℝ) + entrySum (1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ))
    ha_pos ha_one ha4 hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_all
    hoff hcurve hX ht hMi
    (fun p _ ↦ continuous_const.sub
      ((continuous_matrixPlaq L).comp (continuous_plaquetteHolonomy4D (carrierRange L) p)))
    (fun _ _ ↦ by positivity)
    (fun p hp {U₁ U₂} hU ↦ by
      have hs := hsites p hp
      have e1 := hU (p.1, p.2.1.1) (hs p.1 (Or.inl rfl)).1 (hs p.1 (Or.inl rfl)).2
      have e2 := hU (shiftSite4D p.1 p.2.1.1, p.2.1.2)
        (hs _ (Or.inr (Or.inl rfl))).1 (hs _ (Or.inr (Or.inl rfl))).2
      have e3 := hU (shiftSite4D p.1 p.2.1.2, p.2.1.1)
        (hs _ (Or.inr (Or.inr rfl))).1 (hs _ (Or.inr (Or.inr rfl))).2
      have e4 := hU (p.1, p.2.1.2) (hs p.1 (Or.inl rfl)).1 (hs p.1 (Or.inl rfl)).2
      have hh : plaquetteHolonomy4D U₁ p = plaquetteHolonomy4D U₂ p := by
        unfold plaquetteHolonomy4D
        simp only [e1, e2, e3, e4]
      rw [hh])
    (fun p _ U ↦ abs_repDim_sub_matrixPlaq_le L (plaquetteHolonomy4D U p))
    (fun p _ x x' hx hx' ↦ (key _ _ _).trans_le
      (plaquette_outerBlock_chart_lipschitz L hNf z₀ (jj p) (nn p) _ p hrsf_pos hr16
        x x' hx hx'))
    (fun _ _ ↦ le_rfl) (by positivity) hNn hcard

end

end Aperanton.SecondVariationAtACoarseLinkOfTheMeanOfThePlaquetteDeficitsOfARegionSharp4D
