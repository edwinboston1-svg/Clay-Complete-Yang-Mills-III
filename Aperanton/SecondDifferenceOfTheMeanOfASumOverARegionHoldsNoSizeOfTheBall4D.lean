/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceInACoarseLinkOfTheMeanOfASumOfLocalTermsOnTheCleanBall4D
import Aperanton.SumOverARegionOfDecayingLocalTermsHoldsNoSizeOfTheRegion4D
/-!
# The second difference of the mean of a sum over a region holds no size of the ball

Namespace
`Aperanton.SecondDifferenceOfTheMeanOfASumOverARegionHoldsNoSizeOfTheBall4D`.

## What it binds

The slope constant `chainSlopeConst` of a chain of shells, the series `shellConst` of the
shells and the sum over a region of root 1984, and the second difference, along a curve of
coarse fields, of the mean of a sum of local terms on the clean ball (the module before).

## What it proves

* `sqrt_pow_eq_pow_sqrt`, `chainSlopeConst_one_eq`: the slope constant at the unit Lipschitz
  constant is `(ℓ / κ) θ ^ n`, with `θ = √(ℓ² / (ℓ² + κ²))`.
* `sum_chainSlope_weights_le`: THE WEIGHTS OF THE SHELLS. For Lipschitz constants `LH i` at
  most `Lmax` and numbers of shells `nn i` with at most `Nn (k + 1) ^ p` indices at each number
  `k`, the sum over `i` of `(Kpre ℓ chainSlopeConst κ ℓ 1 (nn i) / κ) LH i / κ` is at most
  `(Kpre ℓ (ℓ / κ) / κ · Lmax / κ) Nn shellConst p θ`.
* `concentricBall_second_difference_along_curve_region_le`: NO SIZE OF THE BALL. Under the
  hypotheses of the module before, with the Lipschitz constants of the local terms at most
  `Lmax` and at most `Nn (k + 1) ^ p` local terms with `k` shells between them and the core:
  the box mean of the sum of the local terms under the chart density at `Vc t` plus its box
  mean at `Vc (-t)` minus twice its box mean at `Vc 0` is at most
  `(((15 |a| f₂ + 4 (|a| e₁) (15 |a| f₁)) ℓ_c (ℓ_c / κ) / κ · Lmax / κ) Nn shellConst p θ) t²`.

## How it is used

The number of the fine cells or plaquettes at the distance of `d` shells from a coarse site of
the four-dimensional lattice is at most a constant times `d³`, so the hypothesis on the counts
holds with `p = 3` for the local terms of the action of a region and of the virial defect of
the chart potential. The bound is then one number, with no radius of the ball and no count of
the local terms in it: the second variation, in a coarse link, of the mean of an extensive sum
of local terms is bounded by the largest Lipschitz constant of a term times a constant of the
rung.

## Its strength

Every finite family of local terms on one ball; `θ < 1` because the modulus `κ` of the chart
is positive.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceOfTheMeanOfASumOverARegionHoldsNoSizeOfTheBall4D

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
open Aperanton.SecondDifferenceInACoarseLinkOfTheMeanOfASumOfLocalTermsOnTheCleanBall4D

noncomputable section

/-! ## Section 1. The weights of the shells -/

/-- The square root of a power of a nonnegative number is the power of the square root. -/
theorem sqrt_pow_eq_pow_sqrt {θ : ℝ} (h : 0 ≤ θ) (n : ℕ) :
    Real.sqrt (θ ^ n) = Real.sqrt θ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg h n), ih, pow_succ]

/-- The slope constant at the unit Lipschitz constant is geometric in the number of the
    shells, with the ratio `√(ℓ² / (ℓ² + κ²))`. -/
theorem chainSlopeConst_one_eq (κ ℓ : ℝ) (n : ℕ) :
    chainSlopeConst κ ℓ 1 n = (ℓ / κ) * Real.sqrt (ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) ^ n := by
  unfold chainSlopeConst
  rw [sqrt_pow_eq_pow_sqrt (by positivity) n, mul_one]

/-- **The sum of the weights of the shells.** Lipschitz constants at most `Lmax`, weighted by
    the slope constants of their numbers of shells, with at most `Nn (k + 1) ^ p` terms at
    each number `k`, have a sum bounded by the series of the shells. -/
theorem sum_chainSlope_weights_le {ι : Type*} (I : Finset ι) (nn : ι → ℕ) (LH : ι → ℝ)
    {κ ℓ Kpre Lmax Nn : ℝ} {p : ℕ} (hκ : 0 < κ) (hℓ : 0 ≤ ℓ) (hK : 0 ≤ Kpre)
    (hLH0 : ∀ i ∈ I, 0 ≤ LH i) (hLH : ∀ i ∈ I, LH i ≤ Lmax) (hLmax : 0 ≤ Lmax)
    (hNn : 0 ≤ Nn)
    (hcard : ∀ k : ℕ, ((I.filter fun i ↦ nn i = k).card : ℝ) ≤ Nn * ((k : ℝ) + 1) ^ p) :
    ∑ i ∈ I, (Kpre * ℓ * chainSlopeConst κ ℓ 1 (nn i) / κ) * LH i / κ ≤
      (Kpre * ℓ * (ℓ / κ) / κ * Lmax / κ) * Nn *
        shellConst p (Real.sqrt (ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2))) := by
  have hden : 0 < ℓ ^ 2 + κ ^ 2 := by positivity
  have hθ0 : 0 ≤ ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2) := div_nonneg (sq_nonneg ℓ) hden.le
  have hθ1 : ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2) < 1 := by
    rw [div_lt_one hden]
    linarith [sq_pos_of_pos hκ]
  have hs0 : 0 ≤ Real.sqrt (ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    simpa using hθ1
  have hB : 0 ≤ Kpre * ℓ * (ℓ / κ) / κ * Lmax / κ := by positivity
  have hterm : ∀ i ∈ I, |(Kpre * ℓ * chainSlopeConst κ ℓ 1 (nn i) / κ) * LH i / κ| ≤
      (Kpre * ℓ * (ℓ / κ) / κ * Lmax / κ) *
        Real.sqrt (ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) ^ nn i := by
    intro i hi
    rw [chainSlopeConst_one_eq κ ℓ (nn i)]
    have hpow : 0 ≤ Real.sqrt (ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) ^ nn i := pow_nonneg hs0 _
    have hLi := hLH0 i hi
    have hfac : 0 ≤ Kpre * ℓ * (ℓ / κ * Real.sqrt (ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) ^ nn i) / κ := by
      positivity
    have h0 : 0 ≤ Kpre * ℓ * (ℓ / κ * Real.sqrt (ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) ^ nn i) / κ *
        LH i / κ := by positivity
    rw [abs_of_nonneg h0]
    have e : Kpre * ℓ * (ℓ / κ) / κ * Lmax / κ *
          Real.sqrt (ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) ^ nn i =
        Kpre * ℓ * (ℓ / κ * Real.sqrt (ℓ ^ 2 / (ℓ ^ 2 + κ ^ 2)) ^ nn i) / κ * Lmax / κ := by
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hLH i hi) hfac) hκ.le
  have h := abs_sum_le_of_shell_decay I nn
    (fun i ↦ (Kpre * ℓ * chainSlopeConst κ ℓ 1 (nn i) / κ) * LH i / κ) hB hNn hs0 hs1 hterm
    hcard
  exact (le_abs_self _).trans h

/-! ## Section 2. The sum over a region on the clean ball -/

/-- **The second difference, along the curve, of the mean of a sum of local terms over a
    region, with no size of the ball.** The bound of the sum in closed form, by the series of
    the shells. -/
theorem concentricBall_second_difference_along_curve_region_le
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
        {a_ker β r_sf r_plaq r_align t e₁ f₁ f₂ Lmax Nn : ℝ} {p : ℕ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 M) → G)
        (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 M) → G)
        (Vc : ℝ → Link4D Nc → G)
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
        (∀ s τ : ℝ, 0 < τ → |s| + τ ≤ t →
          ∃ Ap Am A₂ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
            (carrierOnto L (Vc (s + τ) ((z₀, μ) : Link4D Nc))).1.1 -
                (carrierOnto L (Vc s ((z₀, μ) : Link4D Nc))).1.1 = τ • Ap ∧
            (carrierOnto L (Vc (s - τ) ((z₀, μ) : Link4D Nc))).1.1 -
                (carrierOnto L (Vc s ((z₀, μ) : Link4D Nc))).1.1 = τ • Am ∧
            Ap + Am = τ • A₂ ∧ entrySum Ap ≤ e₁ ∧ entrySum Am ≤ e₁ ∧
            frobNorm Ap ≤ f₁ ∧ frobNorm Am ≤ f₁ ∧ frobNorm A₂ ≤ f₂) →
        0 ≤ e₁ → 0 ≤ t →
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
        (∀ i ∈ I, LH i ≤ Lmax) → 0 ≤ Lmax → 0 ≤ f₁ → 0 ≤ f₂ → 0 ≤ Nn →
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
          (((15 * |a_ker * β| * f₂ + 4 * (|a_ker * β| * e₁) * (15 * |a_ker * β| * f₁)) *
              ℓ_c * (ℓ_c / κ) / κ * Lmax / κ) * Nn *
            shellConst p (Real.sqrt (ℓ_c ^ 2 / (ℓ_c ^ 2 + κ ^ 2)))) * t ^ 2 := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, hsumthm⟩ :=
    concentricBall_second_difference_along_curve_sum_le L (ι := ι)
  obtain ⟨r₂, hr₂_pos, -, -, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, (min_le_left _ _).trans_lt hr₁_lt,
    (min_le_left _ _).trans hr₁_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ M a_ker β r_sf r_plaq r_align t e₁ f₁ f₂ Lmax Nn p
    W_bg_Λ W_out Vc I jj nn Ψ LH aG
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_all
    hoff hmat he₁ ht hMi hΨc hLH hΨloc hΨb hΨlip hLmax hLmax0 hf₁ hf₂ hNn hcard
    Λ_ann κ ℓ_c N_ch fld
  have hrm₁ := hrm_le.trans (min_le_left r₁ r₂)
  have hrm₂ := hrm_le.trans (min_le_right r₁ r₂)
  -- the modulus is positive and the cross constant nonnegative
  obtain ⟨hκ_pos, -, -⟩ := hconv_thm hNf Λ_ann W_bg_Λ W_out (Vc 0)
    ha_pos ha_max hβ.le hrsf_pos.le hrplaq hralign hrm₂ hplaq_col
    (halign_all 0 (by rw [abs_zero]; exact ht)) hr_cap
  have ha_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ.le
  have hβ0 : 0 ≤ β := hβ.le
  have hℓ_nn : 0 ≤ ℓ_c := by
    dsimp only [ℓ_c]; unfold annulusCleanCrossConst
    have hc := (cleanStapledKerCrossConst_pos L).le; positivity
  have hK : 0 ≤ 15 * |a_ker * β| * f₂ +
      4 * (|a_ker * β| * e₁) * (15 * |a_ker * β| * f₁) := by positivity
  -- the sum of the bounds of the terms (the module before)
  have h := hsumthm hNf z₀ μ M W_bg_Λ W_out Vc I jj nn Ψ LH aG
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm₁ hr_cap hcollar_cap hplaq_col halign_all
    hoff hmat he₁ ht hMi hΨc hLH hΨloc hΨb hΨlip
  -- the series of the shells
  have hw := sum_chainSlope_weights_le I nn LH (κ := κ) (ℓ := ℓ_c)
    (Kpre := 15 * |a_ker * β| * f₂ + 4 * (|a_ker * β| * e₁) * (15 * |a_ker * β| * f₁))
    (Lmax := Lmax) (Nn := Nn) (p := p) hκ_pos hℓ_nn hK hLH hLmax hLmax0 hNn hcard
  exact h.trans (mul_le_mul_of_nonneg_right hw (sq_nonneg t))

end

end Aperanton.SecondDifferenceOfTheMeanOfASumOverARegionHoldsNoSizeOfTheBall4D
