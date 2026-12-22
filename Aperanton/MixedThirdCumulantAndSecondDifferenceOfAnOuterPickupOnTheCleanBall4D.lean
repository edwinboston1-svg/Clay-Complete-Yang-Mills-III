/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D
import Aperanton.OneRungMeanOfAProductOfACoreAndAnOuterPickupOnTheCleanBall4D
/-!
# The mixed third cumulant and the second difference of an outer pickup on the clean ball

Namespace
`Aperanton.MixedThirdCumulantAndSecondDifferenceOfAnOuterPickupOnTheCleanBall4D`.

## What it binds

The chart density of the ball of radius `j + (n + 1) + 1 + r_core` around a coarse site at a
clean exterior (`regStapledChartNegLogDensity`), the decay of the box covariance of a pickup
of the core ball with a pickup of the `j + 1` outermost shells (root 1195,
`concentricFatBall_boxCov_core_outerBlock_le`), the covariance `boxCov` and the bracket
`boxBracket` of root 1990, the second difference of a box mean of root 1991 and the bracket in
two covariances of the module before.

## What it proves

* `abs_mul_self_sub_mul_self_le`: `|u² - v²| ≤ 2 b d` from `|u|, |v| ≤ b` and `|u - v| ≤ d`.
* `abs_le_of_second_order_expansion`: a number within `r` of `t² (C + (br₁ + br₂) / 2)` is at
  most `t² (c₂ + c₁) + r` when `|C| ≤ c₂` and `|br₁|, |br₂| ≤ c₁`.
* `concentricFatBall_cov_and_bracket_outer_core_le`: THE MIXED THIRD CUMULANT. For every compact
  connected simple Lie group there is a radius `r_0 > 0` such that, on the chart of the clean
  ball, for a continuous pickup `Ψ_F` that reads the core ball of radius `r_core`, is
  `L_F`-Lipschitz in the fat-core chart coordinates and bounded by `b`, and a continuous pickup
  `Ψ_G` that reads the `j + 1` outermost shells and is `L_H`-Lipschitz in their chart
  coordinates: with `c = (L_F ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) L_H / κ`, the covariance of
  `Ψ_G` with `Ψ_F` is at most `c` and the bracket of `Ψ_G` in `Ψ_F`, which is the joint
  cumulant of `Ψ_F`, `Ψ_F` and `Ψ_G`, is at most `4 b c`.
* `concentricFatBall_second_difference_outer_pickup_le`: THE SECOND DIFFERENCE. With three
  pickups `Ψ₊`, `Ψ₋`, `Ψ₂` of the core ball, `Ψ₊ + Ψ₋ = t Ψ₂`, `|Ψ₊|, |Ψ₋| ≤ b`, the first two
  `L₁`-Lipschitz and the third `L₂`-Lipschitz, `|Ψ_G| ≤ a_G`, `0 ≤ t`, `2 ≤ R` and
  `R t b ≤ 1/4`: the box mean of `Ψ_G` under the chart density minus `t Ψ₊` plus its box mean
  under the chart density minus `t Ψ₋` minus twice its box mean under the chart density is at
  most `t² ((L₂ + 4 b L₁) ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) L_H / κ + 12 a_G / R ^ 3`.

## How it is used

The derivative of the stiffness of a rung in a dial of a region's action is `α²` times the
joint cumulant of `h`, `h` and the action of the region, `h` the function of the fine links
round the coarse link that the block kernel pairs with the link (root 984,
`dial_stiffness_response`). The action of a region is a sum of local terms. By the first theorem
the cumulant with a local term that sits `n + 1` shells away from the core is at most
`4 b L_F L_H ℓ_c chainSlopeConst κ ℓ_c 1 n / κ²`, which carries the factor
`√((ℓ_c² / (ℓ_c² + κ²)) ^ n)` and no size of the ball. The second theorem is the same bound for
the second difference of the mean of the local term when the coarse link is moved by
`exp (± t X)`, up to the order `t³`.

## Its strength

The statements are at one exterior of the ball that is clean in the sense of roots 909 and
922, under the chart density of the ball; the constants hold no size of the ball. The domain
is the one of root 1195: `L` a compact connected simple Lie group with its carrier,
`Nf = 2 Nc`, `0 < β`, `0 < a_ker ≤ 1 / (10¹⁷ d²)`, the radii under the caps of root 922.
-/

set_option autoImplicit false

namespace Aperanton.MixedThirdCumulantAndSecondDifferenceOfAnOuterPickupOnTheCleanBall4D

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
open Aperanton.BoxCovarianceOfACorePickupAndAnOuterPickupOnTheCleanBall4D
open Aperanton.OneRungMeanOfAProductOfACoreAndAnOuterPickupOnTheCleanBall4D
open Aperanton.CovarianceAndBracketUnderTheChartLawOfACleanRingGroup4D
open Aperanton.SecondDifferenceOfABoxMeanInTheCovarianceAndTheBracket4D
open Aperanton.SecondDifferenceOfABoxMeanFromCovariancesWithTheChangesAndTheirSquares4D

noncomputable section

/-- A bound of `u² - v²` from bounds of `u`, `v` and `u - v`. -/
theorem abs_mul_self_sub_mul_self_le {u v b d : ℝ} (hu : |u| ≤ b) (hv : |v| ≤ b)
    (hd : |u - v| ≤ d) : |u * u - v * v| ≤ 2 * b * d := by
  have h1 : u * u - v * v = (u - v) * (u + v) := by ring
  have h2 : |u + v| ≤ 2 * b := by
    rw [abs_le] at hu hv ⊢
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  rw [h1, abs_mul]
  calc |u - v| * |u + v| ≤ d * (2 * b) := mul_le_mul hd h2 (abs_nonneg _) hd0
    _ = 2 * b * d := by ring

/-- A number within `r` of `t² (C + (br₁ + br₂) / 2)` is at most `t² (c₂ + c₁) + r`. -/
theorem abs_le_of_second_order_expansion {Δ C br₁ br₂ t c₂ c₁ r : ℝ}
    (hsd : |Δ - t ^ 2 * (C + (br₁ + br₂) / 2)| ≤ r) (hC : |C| ≤ c₂) (h₁ : |br₁| ≤ c₁)
    (h₂ : |br₂| ≤ c₁) : |Δ| ≤ t ^ 2 * (c₂ + c₁) + r := by
  have hS : |C + (br₁ + br₂) / 2| ≤ c₂ + c₁ := by
    rw [abs_le] at hC h₁ h₂ ⊢
    constructor <;> linarith [hC.1, hC.2, h₁.1, h₁.2, h₂.1, h₂.2]
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have htS : |t ^ 2 * (C + (br₁ + br₂) / 2)| ≤ t ^ 2 * (c₂ + c₁) := by
    rw [abs_mul, abs_of_nonneg ht2]
    exact mul_le_mul_of_nonneg_left hS ht2
  rw [abs_le] at hsd htS ⊢
  constructor <;> linarith [hsd.1, hsd.2, htS.1, htS.2]

/-- **The covariance and the bracket of an outer pickup with a core pickup on the clean
    ball.** -/
theorem concentricFatBall_cov_and_bracket_outer_core_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (j n r_core : ℕ)
        {a_ker β r_sf r_plaq r_align L_F L_H b : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)) → G)
        (W_out : NonTreeOut4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)) → G)
        (V : Link4D Nc → G)
        (Ψ_F Ψ_G : (Link4D Nf → carrierRange L) → ℝ),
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
              (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)) →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf
              (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)) W_bg_Λ W_out))
              p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc
            (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)) W_bg_Λ W_out))
                ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        Continuous Ψ_F → Continuous Ψ_G → 0 ≤ L_F → 0 ≤ L_H →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ r_core → U₁ e = U₂ e) →
          Ψ_F U₁ = Ψ_F U₂) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf,
            j + (n + 1) + 1 + r_core ≤ siteInfDist z₀ (fineBlock4D hNf e.1) + j →
            siteInfDist z₀ (fineBlock4D hNf e.1) ≤ j + (n + 1) + 1 + r_core →
            U₁ e = U₂ e) →
          Ψ_G U₁ = Ψ_G U₂) →
        (∀ U : Link4D Nf → carrierRange L, |Ψ_F U| ≤ b) →
        let M_tot := j + (n + 1) + 1 + r_core
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 M_tot
        let D := annulusShellDim4D L hNf z₀ 0 M_tot
        let D₁ := coalesceFatDim D (j + (n + 1)) r_core
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let V_bg₀ := nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))
        (∀ y y' : Fin (D₁ (j + (n + 1) + 1)) → ℝ, (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, y' i ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_F (blockFibreGroupField L Nc Nf V_bg₀
                (embedFatCoreVec L hNf z₀ (j + (n + 1)) r_core y)) -
              Ψ_F (blockFibreGroupField L Nc Nf V_bg₀
                (embedFatCoreVec L hNf z₀ (j + (n + 1)) r_core y'))| ≤
            L_F * Real.sqrt (∑ i, (y i - y' i) ^ 2)) →
        (∀ x x' : Fin (flatDim D₁ j) → ℝ, (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_G (blockFibreGroupField L Nc Nf V_bg₀
                (embedOuterBlockVec L hNf z₀ j n r_core x)) -
              Ψ_G (blockFibreGroupField L Nc Nf V_bg₀
                (embedOuterBlockVec L hNf z₀ j n r_core x'))| ≤
            L_H * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
        let N_ch := regBlockFibreDim L hNf Λ_ann
        let chart := regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V
        let fld : (Fin N_ch → ℝ) → Link4D Nf → carrierRange L := fun x_Λ ↦
          blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ_ann x_Λ)
        |boxCov N_ch (-r_sf) r_sf chart (fun x ↦ Ψ_G (fld x)) (fun x ↦ Ψ_F (fld x))| ≤
            (L_F * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) * L_H / κ ∧
          |boxBracket N_ch (-r_sf) r_sf chart (fun x ↦ Ψ_G (fld x)) (fun x ↦ Ψ_F (fld x))| ≤
            4 * b * ((L_F * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) * L_H / κ) := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, hcov⟩ := concentricFatBall_boxCov_core_outerBlock_le L
  obtain ⟨r₂, hr₂_pos, -, -, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, (min_le_left _ _).trans_lt hr₁_lt,
    (min_le_left _ _).trans hr₁_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ j n r_core a_ker β r_sf r_plaq r_align L_F L_H b W_bg_Λ W_out V
    Ψ_F Ψ_G ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col
    halign_act hΨF_c hΨG_c hLF hLH hΨF_loc hΨG_loc hbF
    M_tot Λ_ann D D₁ κ ℓ_c V_bg₀ hΨF_lip hΨG_lip N_ch chart fld
  have hrm₁ := hrm_le.trans (min_le_left r₁ r₂)
  have hrm₂ := hrm_le.trans (min_le_right r₁ r₂)
  have hlt : -r_sf < r_sf := by linarith
  obtain ⟨-, hchart_c, -⟩ := hconv_thm hNf Λ_ann W_bg_Λ W_out V
    ha_pos ha_max hβ.le hrsf_pos.le hrplaq hralign hrm₂ hplaq_col halign_act hr_cap
  have hfld_c : Continuous fld :=
    (continuous_blockFibreGroupField_bg L Nc Nf
      (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))).comp
      (embedRegChartVec_laws L hNf Λ_ann).1
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hbF (fun _ ↦ 1))
  -- the covariance of the core pickup with the outer pickup (root 1195)
  have h1 : |boxCov N_ch (-r_sf) r_sf chart (fun x ↦ Ψ_F (fld x)) (fun x ↦ Ψ_G (fld x))| ≤
      (L_F * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) * L_H / κ :=
    hcov hNf z₀ j n r_core W_bg_Λ W_out V Ψ_F Ψ_G ha_pos ha_max hβ hrsf_pos hrplaq hralign
      hrm₁ hr_cap hcollar_cap hplaq_col halign_act hΨF_c hΨG_c hLF hLH hΨF_loc hΨG_loc
      hΨF_lip hΨG_lip
  -- the covariance of the square of the core pickup with the outer pickup
  have hsq_c : Continuous fun U : Link4D Nf → carrierRange L ↦ Ψ_F U * Ψ_F U :=
    hΨF_c.mul hΨF_c
  have h3 : |boxCov N_ch (-r_sf) r_sf chart (fun x ↦ Ψ_F (fld x) * Ψ_F (fld x))
      (fun x ↦ Ψ_G (fld x))| ≤
      (2 * b * L_F * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) * L_H / κ :=
    hcov hNf z₀ j n r_core W_bg_Λ W_out V (fun U ↦ Ψ_F U * Ψ_F U) Ψ_G ha_pos ha_max hβ
      hrsf_pos hrplaq hralign hrm₁ hr_cap hcollar_cap hplaq_col halign_act hsq_c hΨG_c
      (mul_nonneg (mul_nonneg (by norm_num) hb0) hLF) hLH
      (fun {U₁ U₂} hU ↦ by
        rw [hΨF_loc hU])
      hΨG_loc
      (fun y y' hy hy' ↦ (abs_mul_self_sub_mul_self_le (hbF _) (hbF _)
        (hΨF_lip y y' hy hy')).trans (le_of_eq (by ring)))
      hΨG_lip
  rw [boxCov_comm] at h1 h3
  refine ⟨h1, ?_⟩
  have hbr := abs_boxBracket_le_of_cov hlt hchart_c
    (show Continuous fun x ↦ Ψ_F (fld x) from hΨF_c.comp hfld_c) (b := b)
    (fun x _ ↦ hbF (fld x)) h1 h3
  refine hbr.trans (le_of_eq ?_)
  ring

/-- **The second difference, in a change of the chart potential by functions of the core, of
    the mean of an outer pickup on the clean ball.** -/
theorem concentricFatBall_second_difference_outer_pickup_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (j n r_core : ℕ)
        {a_ker β r_sf r_plaq r_align L₁ L₂ L_H b a_G R t : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)) → G)
        (W_out : NonTreeOut4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)) → G)
        (V : Link4D Nc → G)
        (Ψp Ψm Ψ₂ Ψ_G : (Link4D Nf → carrierRange L) → ℝ),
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
              (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)) →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf
              (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)) W_bg_Λ W_out))
              p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc
            (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + r_core)) W_bg_Λ W_out))
                ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        Continuous Ψp → Continuous Ψm → Continuous Ψ₂ → Continuous Ψ_G →
        0 ≤ L₁ → 0 ≤ L₂ → 0 ≤ L_H →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ r_core → U₁ e = U₂ e) →
          Ψp U₁ = Ψp U₂) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ r_core → U₁ e = U₂ e) →
          Ψm U₁ = Ψm U₂) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ r_core → U₁ e = U₂ e) →
          Ψ₂ U₁ = Ψ₂ U₂) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf,
            j + (n + 1) + 1 + r_core ≤ siteInfDist z₀ (fineBlock4D hNf e.1) + j →
            siteInfDist z₀ (fineBlock4D hNf e.1) ≤ j + (n + 1) + 1 + r_core →
            U₁ e = U₂ e) →
          Ψ_G U₁ = Ψ_G U₂) →
        (∀ U : Link4D Nf → carrierRange L, |Ψp U| ≤ b) →
        (∀ U : Link4D Nf → carrierRange L, |Ψm U| ≤ b) →
        (∀ U : Link4D Nf → carrierRange L, |Ψ_G U| ≤ a_G) →
        (∀ U : Link4D Nf → carrierRange L, Ψp U + Ψm U = t * Ψ₂ U) →
        0 ≤ t → 2 ≤ R → R * (t * b) ≤ 1 / 4 →
        let M_tot := j + (n + 1) + 1 + r_core
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 M_tot
        let D := annulusShellDim4D L hNf z₀ 0 M_tot
        let D₁ := coalesceFatDim D (j + (n + 1)) r_core
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let V_bg₀ := nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))
        (∀ y y' : Fin (D₁ (j + (n + 1) + 1)) → ℝ, (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, y' i ∈ Set.Icc (-r_sf) r_sf) →
          |Ψp (blockFibreGroupField L Nc Nf V_bg₀
                (embedFatCoreVec L hNf z₀ (j + (n + 1)) r_core y)) -
              Ψp (blockFibreGroupField L Nc Nf V_bg₀
                (embedFatCoreVec L hNf z₀ (j + (n + 1)) r_core y'))| ≤
            L₁ * Real.sqrt (∑ i, (y i - y' i) ^ 2)) →
        (∀ y y' : Fin (D₁ (j + (n + 1) + 1)) → ℝ, (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, y' i ∈ Set.Icc (-r_sf) r_sf) →
          |Ψm (blockFibreGroupField L Nc Nf V_bg₀
                (embedFatCoreVec L hNf z₀ (j + (n + 1)) r_core y)) -
              Ψm (blockFibreGroupField L Nc Nf V_bg₀
                (embedFatCoreVec L hNf z₀ (j + (n + 1)) r_core y'))| ≤
            L₁ * Real.sqrt (∑ i, (y i - y' i) ^ 2)) →
        (∀ y y' : Fin (D₁ (j + (n + 1) + 1)) → ℝ, (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, y' i ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ₂ (blockFibreGroupField L Nc Nf V_bg₀
                (embedFatCoreVec L hNf z₀ (j + (n + 1)) r_core y)) -
              Ψ₂ (blockFibreGroupField L Nc Nf V_bg₀
                (embedFatCoreVec L hNf z₀ (j + (n + 1)) r_core y'))| ≤
            L₂ * Real.sqrt (∑ i, (y i - y' i) ^ 2)) →
        (∀ x x' : Fin (flatDim D₁ j) → ℝ, (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_G (blockFibreGroupField L Nc Nf V_bg₀
                (embedOuterBlockVec L hNf z₀ j n r_core x)) -
              Ψ_G (blockFibreGroupField L Nc Nf V_bg₀
                (embedOuterBlockVec L hNf z₀ j n r_core x'))| ≤
            L_H * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
        let N_ch := regBlockFibreDim L hNf Λ_ann
        let chart := regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V
        let fld : (Fin N_ch → ℝ) → Link4D Nf → carrierRange L := fun x_Λ ↦
          blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ_ann x_Λ)
        |boxProbExpect N_ch (-r_sf) r_sf (fun x ↦ chart x - t * Ψp (fld x))
              (fun x ↦ Ψ_G (fld x)) +
            boxProbExpect N_ch (-r_sf) r_sf (fun x ↦ chart x - t * Ψm (fld x))
              (fun x ↦ Ψ_G (fld x)) -
            2 * boxProbExpect N_ch (-r_sf) r_sf chart (fun x ↦ Ψ_G (fld x))| ≤
          t ^ 2 * (((L₂ + 4 * b * L₁) * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) * L_H / κ) +
            12 * a_G / R ^ 3 := by
  obtain ⟨r_A, hrA_pos, hrA_lt, hrA_100, hA⟩ :=
    concentricFatBall_cov_and_bracket_outer_core_le L
  obtain ⟨r₁, hr₁_pos, -, -, hcov⟩ := concentricFatBall_boxCov_core_outerBlock_le L
  obtain ⟨r₂, hr₂_pos, -, -, hconv_thm⟩ :=
    regStapledChartNegLogDensity_collar_midpoint_strong_convex L
  refine ⟨min r_A (min r₁ r₂), lt_min hrA_pos (lt_min hr₁_pos hr₂_pos),
    (min_le_left _ _).trans_lt hrA_lt, (min_le_left _ _).trans hrA_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ j n r_core a_ker β r_sf r_plaq r_align L₁ L₂ L_H b a_G R t
    W_bg_Λ W_out V Ψp Ψm Ψ₂ Ψ_G ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap
    hcollar_cap hplaq_col halign_act hΨp_c hΨm_c hΨ₂_c hΨG_c hL₁ hL₂ hLH
    hΨp_loc hΨm_loc hΨ₂_loc hΨG_loc hbp hbm haG hsum ht hR hRb
    M_tot Λ_ann D D₁ κ ℓ_c V_bg₀ hΨp_lip hΨm_lip hΨ₂_lip hΨG_lip N_ch chart fld
  have hrmA := hrm_le.trans (min_le_left r_A (min r₁ r₂))
  have hrm₁ := hrm_le.trans ((min_le_right r_A (min r₁ r₂)).trans (min_le_left r₁ r₂))
  have hrm₂ := hrm_le.trans ((min_le_right r_A (min r₁ r₂)).trans (min_le_right r₁ r₂))
  have hlt : -r_sf < r_sf := by linarith
  obtain ⟨-, hchart_c, -⟩ := hconv_thm hNf Λ_ann W_bg_Λ W_out V
    ha_pos ha_max hβ.le hrsf_pos.le hrplaq hralign hrm₂ hplaq_col halign_act hr_cap
  have hfld_c : Continuous fld :=
    (continuous_blockFibreGroupField_bg L Nc Nf
      (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))).comp
      (embedRegChartVec_laws L hNf Λ_ann).1
  -- the brackets with the two changes
  have hbrp : |boxBracket N_ch (-r_sf) r_sf chart (fun x ↦ Ψ_G (fld x))
      (fun x ↦ Ψp (fld x))| ≤
      4 * b * ((L₁ * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) * L_H / κ) :=
    (hA hNf z₀ j n r_core W_bg_Λ W_out V Ψp Ψ_G ha_pos ha_max hβ hrsf_pos hrplaq hralign
      hrmA hr_cap hcollar_cap hplaq_col halign_act hΨp_c hΨG_c hL₁ hLH hΨp_loc hΨG_loc hbp
      hΨp_lip hΨG_lip).2
  have hbrm : |boxBracket N_ch (-r_sf) r_sf chart (fun x ↦ Ψ_G (fld x))
      (fun x ↦ Ψm (fld x))| ≤
      4 * b * ((L₁ * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) * L_H / κ) :=
    (hA hNf z₀ j n r_core W_bg_Λ W_out V Ψm Ψ_G ha_pos ha_max hβ hrsf_pos hrplaq hralign
      hrmA hr_cap hcollar_cap hplaq_col halign_act hΨm_c hΨG_c hL₁ hLH hΨm_loc hΨG_loc hbm
      hΨm_lip hΨG_lip).2
  -- the covariance with the second-order change
  have h2 : |boxCov N_ch (-r_sf) r_sf chart (fun x ↦ Ψ₂ (fld x)) (fun x ↦ Ψ_G (fld x))| ≤
      (L₂ * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) * L_H / κ :=
    hcov hNf z₀ j n r_core W_bg_Λ W_out V Ψ₂ Ψ_G ha_pos ha_max hβ hrsf_pos hrplaq hralign
      hrm₁ hr_cap hcollar_cap hplaq_col halign_act hΨ₂_c hΨG_c hL₂ hLH hΨ₂_loc hΨG_loc
      hΨ₂_lip hΨG_lip
  rw [boxCov_comm] at h2
  -- the expansion of the second difference (root 1991)
  have hsd := boxProbExpect_second_difference_scaled_le hlt hchart_c
    (show Continuous fun x ↦ Ψ_G (fld x) from hΨG_c.comp hfld_c)
    (show Continuous fun x ↦ Ψp (fld x) from hΨp_c.comp hfld_c)
    (show Continuous fun x ↦ Ψm (fld x) from hΨm_c.comp hfld_c)
    (show Continuous fun x ↦ Ψ₂ (fld x) from hΨ₂_c.comp hfld_c)
    (a := a_G) (b := b) (R := R) ht (fun x _ ↦ haG (fld x)) (fun x _ ↦ hbp (fld x))
    (fun x _ ↦ hbm (fld x)) (fun x ↦ hsum (fld x)) hR hRb
  refine (abs_le_of_second_order_expansion hsd h2 hbrp hbrm).trans (le_of_eq ?_)
  ring

end

end Aperanton.MixedThirdCumulantAndSecondDifferenceOfAnOuterPickupOnTheCleanBall4D
