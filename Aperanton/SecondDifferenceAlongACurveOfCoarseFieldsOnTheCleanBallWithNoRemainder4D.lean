/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceInACoarseLinkOfTheMeanOfAnOuterPickupOnTheCleanBall4D
import Aperanton.SecondDifferenceWithNoRemainderBySubdivisionOfTheStep4D
/-!
# The second difference along a curve of coarse fields on the clean ball, with no remainder

Namespace
`Aperanton.SecondDifferenceAlongACurveOfCoarseFieldsOnTheCleanBallWithNoRemainder4D`.

## What it binds

The chart density `regStapledChartNegLogDensity` of the ball of radius `j + (n + 1) + 1 + 1`
around a coarse site, the second difference in the coarse link at the centre of the ball
(root 2001), and the removal of the remainder by subdivision of the step (the module before).

## What it proves

* `concentricBall_second_difference_along_coarseLink_curve_le`: NO REMAINDER ALONG A CURVE. For
  every compact connected simple Lie group there is a radius `r_0 > 0` such that, for a curve
  `s ↦ Vc s` of coarse fields that moves the link `(z₀, μ)` alone, with the exterior of the ball
  clean at `Vc s` for every `|s| ≤ t`, and whose link matrices have, at every base point `s`
  and every step `τ > 0` with `|s| + τ ≤ t`, the form `Vc (s + τ) - Vc s = τ A₊`,
  `Vc (s - τ) - Vc s = τ A₋`, `A₊ + A₋ = τ A₂` with entry sums of `A₊`, `A₋` at most `e₁` and
  Frobenius norms at most `f₁`, `f₁`, `f₂`: for a continuous bounded pickup `Ψ_G` of the `j + 1`
  outermost shells that is `L_H`-Lipschitz in their chart coordinates, the box mean of `Ψ_G`
  under the chart density at `Vc t` plus its box mean at `Vc (-t)` minus twice its box mean at
  `Vc 0` is at most
  `((15 |a| f₂ + 4 (|a| e₁) (15 |a| f₁)) ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) L_H / κ` times `t²`,
  with `a = a_ker β`.

## How it is used

The bound holds the Lipschitz constant of the pickup and no supremum of it: the bound `a_G` of
the pickup is asked and does not enter. For a sum of local terms over a region the bounds add,
each with its own number `n` of shells between the term and the core, and the sum over the
shells converges with no size of the region (root 1984). A curve `Vc s = V exp (s X)` at the
link has `A₊`, `A₋` of the norm of `X` and `A₂` of the norm of `X²`.

## Its strength

Every exterior of the ball that is clean along the curve; the domain is the one of root 1195
with the core ball of radius one.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceAlongACurveOfCoarseFieldsOnTheCleanBallWithNoRemainder4D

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
open Aperanton.KernelForceVarianceAndTwoLinkEntryAtEveryCleanCoarseField4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.KillingCurvatureAndHalfTimeEntropy4D
open Aperanton.SecondDifferenceInACoarseLinkOfTheMeanOfAnOuterPickupOnTheCleanBall4D
open Aperanton.SecondDifferenceWithNoRemainderBySubdivisionOfTheStep4D

noncomputable section

/-- **The second difference, along a curve of coarse fields that moves one coarse link at the
    centre of the clean ball, of the mean of an outer pickup: no remainder.** -/
theorem concentricBall_second_difference_along_coarseLink_curve_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) (j n : ℕ)
        {a_ker β r_sf r_plaq r_align L_H a_G t e₁ f₁ f₂ : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1)) → G)
        (W_out : NonTreeOut4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1)) → G)
        (Vc : ℝ → Link4D Nc → G)
        (Ψ_G : (Link4D Nf → carrierRange L) → ℝ),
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
            regCollarBlocks Nc 1
              (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1)) →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf
              (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1)) W_bg_Λ W_out))
              p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ s : ℝ, |s| ≤ t →
          ∀ ℓ ∈ regActiveCoarseLinks Nc
            (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1)),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1)) W_bg_Λ W_out))
                ℓ η σ)⁻¹ *
              carrierOnto L (Vc s ℓ)).1.1) - 1) ≤ 2 * r_align) →
        Continuous Ψ_G → 0 ≤ L_H →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf,
            j + (n + 1) + 1 + 1 ≤ siteInfDist z₀ (fineBlock4D hNf e.1) + j →
            siteInfDist z₀ (fineBlock4D hNf e.1) ≤ j + (n + 1) + 1 + 1 →
            U₁ e = U₂ e) →
          Ψ_G U₁ = Ψ_G U₂) →
        (∀ U : Link4D Nf → carrierRange L, |Ψ_G U| ≤ a_G) →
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
        let M_tot := j + (n + 1) + 1 + 1
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 M_tot
        let D := annulusShellDim4D L hNf z₀ 0 M_tot
        let D₁ := coalesceFatDim D (j + (n + 1)) 1
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let V_bg₀ := nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))
        (∀ x x' : Fin (flatDim D₁ j) → ℝ, (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_G (blockFibreGroupField L Nc Nf V_bg₀
                (embedOuterBlockVec L hNf z₀ j n 1 x)) -
              Ψ_G (blockFibreGroupField L Nc Nf V_bg₀
                (embedOuterBlockVec L hNf z₀ j n 1 x'))| ≤
            L_H * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
        let N_ch := regBlockFibreDim L hNf Λ_ann
        let fld : (Fin N_ch → ℝ) → Link4D Nf → carrierRange L := fun x_Λ ↦
          blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ_ann x_Λ)
        |boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc t))
              (fun x ↦ Ψ_G (fld x)) +
            boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc (-t)))
              (fun x ↦ Ψ_G (fld x)) -
            2 * boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc 0))
              (fun x ↦ Ψ_G (fld x))| ≤
          (((15 * |a_ker * β| * f₂ +
                4 * (|a_ker * β| * e₁) * (15 * |a_ker * β| * f₁)) * ℓ_c *
              chainSlopeConst κ ℓ_c 1 n / κ) * L_H / κ) * t ^ 2 := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, hlink⟩ :=
    concentricBall_second_difference_in_coarseLink_outer_pickup_le L
  refine ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ j n a_ker β r_sf r_plaq r_align L_H a_G t e₁ f₁ f₂
    W_bg_Λ W_out Vc Ψ_G
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_all
    hΨG_c hLH hΨG_loc haG hoff hmat he₁ ht
    M_tot Λ_ann D D₁ κ ℓ_c V_bg₀ hΨG_lip N_ch fld
  have hB0 : 0 ≤ |a_ker * β| * e₁ := mul_nonneg (abs_nonneg _) he₁
  have hB1 : 0 < |a_ker * β| * e₁ + 1 := by linarith
  -- the second difference at every base point and every small step (root 2001)
  have hloc : ∀ s τ : ℝ, 0 < τ → τ ≤ 1 / (8 * (|a_ker * β| * e₁ + 1)) → |s| + τ ≤ t →
      |boxProbExpect N_ch (-r_sf) r_sf
            (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc (s + τ)))
            (fun x ↦ Ψ_G (fld x)) +
          boxProbExpect N_ch (-r_sf) r_sf
            (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc (s - τ)))
            (fun x ↦ Ψ_G (fld x)) -
          2 * boxProbExpect N_ch (-r_sf) r_sf
            (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc s))
            (fun x ↦ Ψ_G (fld x))| ≤
        (((15 * |a_ker * β| * f₂ +
              4 * (|a_ker * β| * e₁) * (15 * |a_ker * β| * f₁)) * ℓ_c *
            chainSlopeConst κ ℓ_c 1 n / κ) * L_H / κ) * τ ^ 2 +
          (768 * a_G * (|a_ker * β| * e₁ + 1) ^ 3) * τ ^ 3 := by
    intro s τ hτ hτle hsτ
    obtain ⟨Ap, Am, A₂, hAp, hAm, hsumA, hep, hem, hfp, hfm, hf₂⟩ := hmat s τ hτ hsτ
    have hs : |s| ≤ t := by linarith
    have hden : 0 < 4 * τ * (|a_ker * β| * e₁ + 1) := by positivity
    have hR2 : 2 ≤ 1 / (4 * τ * (|a_ker * β| * e₁ + 1)) := by
      rw [le_div_iff₀ hden]
      have h8 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (|a_ker * β| * e₁ + 1))).mp hτle
      have e : 2 * (4 * τ * (|a_ker * β| * e₁ + 1)) = τ * (8 * (|a_ker * β| * e₁ + 1)) := by
        ring
      rw [e]
      exact h8
    have hRb : 1 / (4 * τ * (|a_ker * β| * e₁ + 1)) * (τ * (|a_ker * β| * e₁)) ≤ 1 / 4 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hden]
      nlinarith [hB0, hτ]
    have h := hlink hNf z₀ μ j n W_bg_Λ W_out (Vc s) (Vc (s + τ)) (Vc (s - τ)) Ap Am A₂ Ψ_G
      ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col
      (halign_all s hs) hΨG_c hLH hΨG_loc haG
      (fun ℓ hℓ ↦ by rw [hoff (s + τ) ℓ hℓ, hoff s ℓ hℓ])
      (fun ℓ hℓ ↦ by rw [hoff (s - τ) ℓ hℓ, hoff s ℓ hℓ])
      hAp hAm hsumA hep hem hfp hfm hf₂ hτ.le hR2 hRb hΨG_lip
    have hrem : 12 * a_G / (1 / (4 * τ * (|a_ker * β| * e₁ + 1))) ^ 3 =
        768 * a_G * (|a_ker * β| * e₁ + 1) ^ 3 * τ ^ 3 := by
      rw [one_div, inv_pow, div_inv_eq_mul]
      ring
    refine h.trans (le_of_eq ?_)
    rw [hrem]
    ring
  -- no remainder, by subdivision of the step (root of the set 1222vt)
  exact abs_second_difference_le_of_local
    (fun s ↦ boxProbExpect N_ch (-r_sf) r_sf
      (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out (Vc s))
      (fun x ↦ Ψ_G (fld x)))
    ht (by positivity : (0 : ℝ) < 1 / (8 * (|a_ker * β| * e₁ + 1))) hloc

end

end Aperanton.SecondDifferenceAlongACurveOfCoarseFieldsOnTheCleanBallWithNoRemainder4D
