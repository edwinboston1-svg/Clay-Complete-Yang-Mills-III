/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceOfTheMeanOfASumOverARegionHoldsNoSizeOfTheBall4D
import Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
/-!
# The second variation along a one-parameter subgroup at a coarse link of a sum over a region

Namespace
`Aperanton.SecondVariationAlongAOneParameterSubgroupAtACoarseLinkOfASumOverARegion4D`.

## What it binds

The second difference, along a curve of coarse fields that moves one coarse link, of the mean
of a sum of local terms on the clean ball with no size of the ball (root 2006), and the bounded
divided differences of the one-parameter curve of a coarse link (the module before).

## What it proves

* `concentricBall_second_variation_along_oneParam_region_le`: ALONG A ONE-PARAMETER SUBGROUP.
  For every compact connected simple Lie group there is a radius `r_0 > 0` such that, on the
  chart of the ball of a radius `M` around a coarse site `z₀`, for a curve `s ↦ Vc s` of coarse
  fields that moves the link `(z₀, μ)` alone, with the matrix of that link `v₀ exp (s X)` for a
  member `v₀` of the matrix range and a tangent vector `X`, `t ‖X‖ ≤ 1/2`, and the exterior of
  the ball clean along the curve: for a finite family of continuous bounded pickups of outer
  blocks of shells with Lipschitz constants at most `Lmax` and at most `Nn (k + 1) ^ p` of them
  with `k` shells between the pickup and the core, the box mean of their sum under the chart
  density at `Vc t` plus its box mean at `Vc (-t)` minus twice its box mean at `Vc 0` is at
  most `C_X ℓ_c (ℓ_c / κ) / κ · Lmax / κ · Nn shellConst p θ` times `t²`, with
  `C_X = 60 |a| ‖X‖² + 240 d² |a|² ‖X‖²`, `a = a_ker β` and `θ = √(ℓ_c² / (ℓ_c² + κ²))`.

## How it is used

The stiffness of the coarse weight in a coarse link is its second variation along the
one-parameter subgroups of the link. The statement bounds, along such a subgroup, the second
variation of the mean of an extensive sum of local terms that sit at least three shells from
the link, by the square of the norm of `X` times one constant of the rung: the constants hold
the sharpness, the modulus and the cross constant of the rung, the largest Lipschitz constant
of a local term and the count of the terms on a shell, and no size of the ball.

## Its strength

Every tangent vector `X` and every step with `t ‖X‖ ≤ 1/2`; the exterior of the ball clean
along the curve is a hypothesis.
-/

set_option autoImplicit false

namespace Aperanton.SecondVariationAlongAOneParameterSubgroupAtACoarseLinkOfASumOverARegion4D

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

noncomputable section

/-- **The second variation, along a one-parameter subgroup at a coarse link, of the mean of
    a sum of local terms over a region.** -/
theorem concentricBall_second_variation_along_oneParam_region_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {ι : Type*} :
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
        (I : Finset ι) (jj nn : ι → ℕ)
        (Ψ : ι → (Link4D Nf → carrierRange L) → ℝ) (LH aG : ι → ℝ),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 < β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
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
        let κ := kappaStapledChart L a_ker β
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
    concentricBall_second_difference_along_curve_region_le L (ι := ι)
  refine ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ M a_ker β r_sf r_plaq r_align t Lmax Nn p
    W_bg_Λ W_out Vc v₀ X I jj nn Ψ LH aG
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_all
    hoff hcurve hX ht hMi hΨc hLH hΨloc hΨb hΨlip hLmax hLmax0 hNn hcard
  have hX0 := frobNorm_nonneg X.1
  -- the divided differences of the link matrices of the curve
  have hmat : ∀ s τ : ℝ, 0 < τ → |s| + τ ≤ t →
      ∃ Ap Am A₂ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
        (carrierOnto L (Vc (s + τ) ((z₀, μ) : Link4D Nc))).1.1 -
            (carrierOnto L (Vc s ((z₀, μ) : Link4D Nc))).1.1 = τ • Ap ∧
        (carrierOnto L (Vc (s - τ) ((z₀, μ) : Link4D Nc))).1.1 -
            (carrierOnto L (Vc s ((z₀, μ) : Link4D Nc))).1.1 = τ • Am ∧
        Ap + Am = τ • A₂ ∧
        entrySum Ap ≤ (L.repDim : ℝ) ^ 2 * (2 * frobNorm X.1) ∧
        entrySum Am ≤ (L.repDim : ℝ) ^ 2 * (2 * frobNorm X.1) ∧
        frobNorm Ap ≤ 2 * frobNorm X.1 ∧ frobNorm Am ≤ 2 * frobNorm X.1 ∧
        frobNorm A₂ ≤ 4 * frobNorm X.1 ^ 2 := by
    intro s τ hτ hsτ
    have hτt : τ ≤ t := by linarith [abs_nonneg s]
    have hτX : τ * frobNorm X.1 ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hτt hX0).trans hX
    obtain ⟨Ap, Am, A₂, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      oneParam_curve_divided_differences L v₀ X s τ hτ hτX
    refine ⟨Ap, Am, A₂, ?_, ?_, h3, h4, h5, h6, h7, h8⟩
    · rw [hcurve (s + τ), hcurve s]
      exact h1
    · rw [hcurve (s - τ), hcurve s]
      exact h2
  exact hreg hNf z₀ μ M W_bg_Λ W_out Vc I jj nn Ψ LH aG
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_all
    hoff hmat (by positivity) ht hMi hΨc hLH hΨloc hΨb hΨlip hLmax hLmax0 (by positivity)
    (by positivity) hNn hcard

end

end Aperanton.SecondVariationAlongAOneParameterSubgroupAtACoarseLinkOfASumOverARegion4D
