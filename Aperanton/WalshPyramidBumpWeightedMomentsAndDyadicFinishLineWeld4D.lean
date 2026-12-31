/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D

/-!
# The bump-weighted moments of the Walsh pyramid, and the finish line welded on them

## What it binds

The ladder's mean over the tower `iterTowerExpect4D`, the pyramid's conditional mean
`pyrCondExpect` of the cell field `plaqCubeCellField` at the Walsh site `walshSite`, the bump
`bottleneckSpanBump4D` shifted to the site, the ball-conditional mean `ballCondExpect` and the
annulus mean `annulusCondCentred` of Wilson's measure `ymExpect4D`, the dyadic endpoint bounds
`DyadicLadderEndpointBoundsAboveHyp`, the read schedules `ColdReadSchedule`, and the four
finish-line structures.

## What it proves

* `WBM1` (`continuous_shiftConfig_site`, `shiftConfig_neg_shiftConfig_site`). The shift of a
  configuration by a site is continuous, and shifting back is the identity (root 1009's two
  private lemmas, stated for use).
* `WBM2` (`anySite_pyramid_bumpMoments_origin_annulusCondCentred_mgf`). THE ANNULUS MEAN FROM
  THE PYRAMID AT ANY SITE: if the ladder's means of the bump (shifted to the site) times
  `exp (a (P - mean))` and times `exp (-a (P - mean))`, `P` the pyramid's conditional mean
  around the site of the function at the site, are at most `M₁`, then the exponential moment
  of `a` times the annulus mean at the origin on the soft event is at most `e (2 M₁ + 1)`, and
  the complement of the event weighs at most `R (a B + 1)` times the weight of `1 - bump`.
  Root 892's `BCT5` at any site.
* `WBM3` (`WalshPyramidBumpMomentsUVWindowHyp`,
  `WalshPyramidBumpMomentsAlongReadSchedulesHyp`,
  `uvWindow_mgf_and_compl_of_walshPyramidBumpMoments`). THE NAMED STATEMENT: for all large `m`
  and every radius of the window above `R_small` there is a pyramid whose two bump-weighted
  moments at the Walsh site, at the parameter `R ^ 4 / (c_R C_ann₀)`, are at most a constant.
  IT ASKS NO BOUND AT A FIXED EXTERIOR: the bump and the ladder's law weigh the exteriors.
  FROM it: the short-distance exponential moment on the good exterior event and the
  exponential tail of the complement, the statement root 1023 draws from the Walsh rung terms.
* `WBM4` (`clayComplete4D_of_lastCold_twoLoopLaw_and_walshPyramidBumpMoments`,
  `clayComplete4D_of_dyadicLadderEndpoints_anchor_and_walshPyramidBumpMoments`,
  `clayComplete4D_of_dyadicLadderEndpoints_strictColdBox_and_walshPyramidBumpMoments`). THE
  FOUR STRUCTURES FROM the dyadic endpoint bounds (S1), one anchor or one strict cold box (S2),
  the named statement of `WBM3` (S3), and S4 to S7.

## How it meets the other roots

Root 1034 read S3′ (root 1009's Walsh rung terms) at the letter: it asks a bound at every
exterior. Root 966 welds the four structures on the bump-weighted moments of the pyramid at the
ORIGIN with S1 in root 942's form; root 1023 welds on the dyadic endpoints with the Walsh rung
terms. This module joins the two: the weighted moments at the WALSH site with the dyadic
endpoints. Its three welds are root 1023's proofs with one step replaced, the source of the
short-distance exponential moment. It is the first module of Stage 1, item 3 of the operator's
route of 2026-12-10: S3 is asked in the form of `WBM3` from here on. The count read from root
961 stays seven.

## Its strength

`WBM1` and `WBM2` take no named hypothesis. The theorem of `WBM3` and the welds of `WBM4` hold
FROM the named statement; the moments are not proved here.

## The domain of the theorems

`WBM1`: every group with its topology. `WBM2`: every compact second-countable Hausdorff group,
every continuous plaquette function, every pyramid and every site. `WBM3`: every such group
with a faithful carrier. `WBM4`: every simply connected compact connected simple Lie group with
a faithful carrier, every positive confinement scale.
-/

set_option autoImplicit false

namespace Aperanton.WalshPyramidBumpWeightedMomentsAndDyadicFinishLineWeld4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimplyConnectedHeatKernelBridge4D Aperanton.SwapDefectEnlargement
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.LadderDisjointSetsMarginalWeightRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.ColdGainOneTargetWeakCoupling4D Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.FinishLineFromRungTermsOfThePyramid4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.ExteriorMeanJensenOntoAnyLadderLinkSet4D
open Aperanton.All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.CoarseFieldQuadraticResponseAndPyramidRungAssembly4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransport4D
open Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.FinishLineFromEndpointBoundsAndOneColdBox4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.SwapDefectEnlargement Aperanton.Klitys
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D

noncomputable section

/-! ## Section 1 (`WBM1`). The shift of a configuration by a site -/

/-- **`WBM1` (`continuous_shiftConfig_site`).** The shift of a configuration by a site is
    continuous. -/
theorem continuous_shiftConfig_site {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    {N : Fin 4 → ℕ} (v : Site4D N) :
    Continuous (shiftConfig (G := G) v) := by
  refine continuous_pi fun e ↦ ?_
  have hfun : (fun U : Link4D N → G ↦ shiftConfig (G := G) v U e) =
      fun U ↦ U (e.1 - v, e.2) := by
    funext U
    rcases e with ⟨x, μ⟩
    have hx : x = (x - v) + v := (sub_add_cancel x v).symm
    conv_lhs => rw [hx]
    exact Peristrophe.shiftConfig_apply (G := G) (N := N) v U (x - v) μ
  rw [hfun]
  exact continuous_apply (e.1 - v, e.2)

/-- **`WBM1` (`shiftConfig_neg_shiftConfig_site`).** Shifting a configuration by a site and
    back is the identity. -/
theorem shiftConfig_neg_shiftConfig_site {G : Type*} [MeasurableSpace G] {N : Fin 4 → ℕ}
    (v : Site4D N) (W : Link4D N → G) :
    shiftConfig (-v) (shiftConfig v W) = W := by
  funext ⟨x, μ⟩
  have h1 := Peristrophe.shiftConfig_apply (G := G) (N := N) (-v) (shiftConfig v W) (x + v) μ
  have hxv : x + v + -v = x := add_neg_cancel_right x v
  rw [hxv] at h1
  rw [h1]
  exact Peristrophe.shiftConfig_apply (G := G) (N := N) v W x μ

/-! ## Section 2 (`WBM2`). The annulus mean from the pyramid at any site -/

/-- **`WBM2` (`anySite_pyramid_bumpMoments_origin_annulusCondCentred_mgf`).** THE ANNULUS MEAN
    FROM THE PYRAMID AT ANY SITE: if the ladder's `χ`-weighted exponential moments of `a` times
    and of `-a` times the centred conditional mean over the pyramid around the site `z_f`, the
    bump shifted to the site, are at most `M₁`, then the exponential moment of `a` times the
    annulus mean at the origin on the soft event is at most `e (2 M₁ + 1)` and the complement
    of the event weighs at most `R (a B + 1)` times the weight of `1 - χ`. -/
theorem anySite_pyramid_bumpMoments_origin_annulusCondCentred_mgf
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    {M r R' M' R : ℕ} [NeZero M] [NeZero M']
    (h : scaleBox4D (r + 1) (cube4 M) = cube4 M') (hR : 1 ≤ R)
    (hρ_lo : 2 ^ (r + 1) * (R' + 1) ≤ R + 1)
    (z_f : Site4D (scaleBox4D (r + 1) (cube4 M)))
    {ψ : Site4D (cube4 M') → (Link4D (cube4 M') → G) → ℝ}
    (hψ_cont : ∀ z, Continuous (ψ z))
    (hψ_shift : ∀ (x u : Site4D (cube4 M')) (U : Link4D (cube4 M') → G),
      ψ (x + u) (shiftConfig u U) = ψ x U)
    {a B M₁ : ℝ} (ha : 0 ≤ a)
    (hB : ∀ U, |ballCondExpect G s β₀ M' R 0 (ψ 0) U - fieldMean s β₀ (cube4 M') ψ| ≤ B)
    {χ : (Link4D (cube4 M') → G) → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ U, 0 ≤ χ U) (hχ1 : ∀ U, χ U ≤ 1)
    (hχ_ext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R 0 e → U₁ e = U₂ e) → χ U₁ = χ U₂)
    (hpyr_pos : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (shiftConfig (-castSite h z_f) (castCfg h (towerTopConfig (r + 1) tr))) *
          Real.exp (a * (pyrCondExpect G s aSeq β₀ M (r + 1) R' (coarseProjSite (r + 1) z_f)
            (fun U ↦ ψ (castSite h z_f) (castCfg h U)) (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
              fieldMean s β₀ (cube4 M') ψ))) ≤ M₁)
    (hpyr_neg : iterTowerExpect4D G s aSeq β₀ (cube4 M) (r + 1)
        (fun tr ↦ χ (shiftConfig (-castSite h z_f) (castCfg h (towerTopConfig (r + 1) tr))) *
          Real.exp (-a * (pyrCondExpect G s aSeq β₀ M (r + 1) R' (coarseProjSite (r + 1) z_f)
            (fun U ↦ ψ (castSite h z_f) (castCfg h U)) (towerBotConfig (r + 1) tr)
            (towerToTrajHomeomorph G (cube4 M) (r + 1) tr).2 -
              fieldMean s β₀ (cube4 M') ψ))) ≤ M₁) :
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1))).indicator
          (fun U ↦ Real.exp (a * |annulusCondCentred G s β₀ M' R ψ 0 U|))) ≤
      Real.exp 1 * (2 * M₁ + 1) ∧
    ymExpect4D G s β₀ (cube4 M')
        ((softGoodExteriorEvent G s β₀ M' R 0 χ (1 / (a * B + 1)))ᶜ.indicator
          (fun _ ↦ (1 : ℝ))) ≤
      (R : ℝ) * (a * B + 1) * ymExpect4D G s β₀ (cube4 M') (fun U ↦ 1 - χ U) := by
  let z' : Site4D (cube4 M') := castSite h z_f
  let χ_z : (Link4D (cube4 M') → G) → ℝ := fun U ↦ χ (shiftConfig (-z') U)
  have hχz_c : Continuous χ_z := hχ.comp (continuous_shiftConfig_site (-z'))
  have hχz0 : ∀ U, 0 ≤ χ_z U := fun U ↦ hχ0 _
  have hχz_ext : ∀ U₁ U₂ : Link4D (cube4 M') → G,
      (∀ e : Link4D (cube4 M'), ¬ ballLinkPred M' R z' e → U₁ e = U₂ e) →
      χ_z U₁ = χ_z U₂ := by
    intro U₁ U₂ hext
    refine hχ_ext _ _ fun ⟨y, μ⟩ hnot0 ↦ ?_
    have hsh1 : shiftConfig (-z') U₁ (y, μ) = U₁ (y + z', μ) := by
      have h1 := Peristrophe.shiftConfig_apply (G := G) (N := cube4 M') (-z') U₁ (y + z') μ
      rwa [add_neg_cancel_right] at h1
    have hsh2 : shiftConfig (-z') U₂ (y, μ) = U₂ (y + z', μ) := by
      have h1 := Peristrophe.shiftConfig_apply (G := G) (N := cube4 M') (-z') U₂ (y + z') μ
      rwa [add_neg_cancel_right] at h1
    rw [hsh1, hsh2]
    refine hext (y + z', μ) fun hbz ↦ hnot0 ?_
    unfold ballLinkPred at hbz ⊢
    dsimp only at hbz ⊢
    have hdist := torusInfDist_add_right M' 0 y z'
    rw [zero_add] at hdist
    rwa [← hdist]
  have hbct3 := ymExpect4D_weight_mul_exp_abs_ballCondExpect_le_iterTowerExpect4D_pyrCondExpect
    G hs aSeq β₀ h z_f hρ_lo (hψ_cont z') hχz_c hχz0 hχz_ext a (fieldMean s β₀ (cube4 M') ψ)
  have hsingle_z : ymExpect4D G s β₀ (cube4 M')
      (fun U ↦ χ_z U * Real.exp (a * |ballCondExpect G s β₀ M' R z' (ψ z') U -
        fieldMean s β₀ (cube4 M') ψ|)) ≤ 2 * M₁ :=
    (hbct3.trans (add_le_add hpyr_pos hpyr_neg)).trans_eq (two_mul _).symm
  have hshift_eq : ymExpect4D G s β₀ (cube4 M')
        (fun W ↦ χ W * Real.exp (a * |ballCondExpect G s β₀ M' R 0 (ψ 0) W -
          fieldMean s β₀ (cube4 M') ψ|)) =
      ymExpect4D G s β₀ (cube4 M')
        (fun U ↦ χ_z U * Real.exp (a * |ballCondExpect G s β₀ M' R z' (ψ z') U -
          fieldMean s β₀ (cube4 M') ψ|)) := by
    rw [← Peristrophe.ymExpect4D_shiftConfig (G := G) (N := cube4 M') s β₀ z'
      (fun U ↦ χ_z U * Real.exp (a * |ballCondExpect G s β₀ M' R z' (ψ z') U -
        fieldMean s β₀ (cube4 M') ψ|))]
    congr 1
    funext W
    have h1 : χ_z (shiftConfig z' W) = χ W := by
      dsimp only [χ_z]
      rw [shiftConfig_neg_shiftConfig_site]
    have h2 : ballCondExpect G s β₀ M' R z' (ψ z') (shiftConfig z' W) =
        ballCondExpect G s β₀ M' R 0 (ψ 0) W := by
      have hsh := ballCondExpect_shift_site G s β₀ (r := R) 0 z' ψ hψ_shift W
      simpa only [zero_add] using hsh
    rw [h1, h2]
  have hsingle_0 : ymExpect4D G s β₀ (cube4 M')
      (fun W ↦ χ W * Real.exp (a * |ballCondExpect G s β₀ M' R 0 (ψ 0) W -
        fieldMean s β₀ (cube4 M') ψ|)) ≤ 2 * M₁ :=
    hshift_eq.trans_le hsingle_z
  have hawm := ymExpect4D_annulusCondCentred_mgf_and_compl_of_softSingleBall G hs β₀ hR
    (0 : Site4D (cube4 M')) (hψ_cont 0) ha hB hχ hχ0 hχ1 hsingle_0
  exact ⟨hawm.2.1, hawm.2.2⟩

/-! ## Section 3 (`WBM3`). The named statement, and the short-distance moment from it -/

/-- **`WBM3` (`WalshPyramidBumpMomentsUVWindowHyp`).** THE BUMP-WEIGHTED MOMENTS OF THE WALSH
    PYRAMID IN THE WINDOW: constants such that, for all large `m` and every radius `R` of the
    window above `R_small`, there are a pyramid over the finest box and a sharpness sequence
    for which the ladder's means of the bump (shifted to the Walsh site) times
    `exp (± a (P - mean))`, `a = R ^ 4 / (c_R C_ann₀)`, `P` the pyramid's conditional mean of
    the cell at the Walsh site, are at most `M₁_pyr`. -/
def WalshPyramidBumpMomentsUVWindowHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (C_ann₀ M₁_pyr δ_uv ε₀ : ℝ) (R_small : ℕ),
    1 ≤ C_ann₀ ∧ 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀ ∧
    0 ≤ M₁_pyr ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∃ (M_c r R' : ℕ) (_ : NeZero M_c) (aSeq : ℕ → ℝ)
        (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 (twoLoopTorusSide M₁ K m)),
        2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
        iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
          (fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
              (shiftConfig (-castSite h (walshSite M_c (r + 1)))
                (castCfg h (towerTopConfig (r + 1) tr))) *
            Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              (pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R'
                  (coarseProjSite (r + 1) (walshSite M_c (r + 1)))
                  (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq
                    (castSite h (walshSite M_c (r + 1))) (castCfg h U))
                  (towerBotConfig (r + 1) tr)
                  (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).2 -
                fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr ∧
        iterTowerExpect4D G_sc F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
          (fun tr ↦ bottleneckSpanBump4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R
              (shiftConfig (-castSite h (walshSite M_c (r + 1)))
                (castCfg h (towerTopConfig (r + 1) tr))) *
            Real.exp (-((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              (pyrCondExpect G_sc F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R'
                  (coarseProjSite (r + 1) (walshSite M_c (r + 1)))
                  (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq
                    (castSite h (walshSite M_c (r + 1))) (castCfg h U))
                  (towerBotConfig (r + 1) tr)
                  (towerToTrajHomeomorph G_sc (cube4 M_c) (r + 1) tr).2 -
                fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr

/-- **`WBM3` (`WalshPyramidBumpMomentsAlongReadSchedulesHyp`).** The bump-weighted moments of
    the Walsh pyramid in the window, along every read schedule: S3 in the form that weighs the
    exteriors. -/
def WalshPyramidBumpMomentsAlongReadSchedulesHyp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F_sc : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₀ : ℕ) : Prop :=
  ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
    Tendsto K atTop atTop → ColdReadSchedule L F_sc M₀ M₁ β_sc →
    WalshPyramidBumpMomentsUVWindowHyp F_sc ℓ_conf M₁ K β_sc

private lemma faithful_ballCondExpect_sub_fieldMean_le_two_wbm
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (β : ℝ) {M' : ℕ} [NeZero M'] (r : ℕ) (z : Site4D (cube4 M'))
    (U : Link4D (cube4 M') → G_sc) :
    |ballCondExpect G_sc F_sc.wilsonPlaq β M' r z
        (plaqCubeCellField F_sc.wilsonPlaq z) U -
      fieldMean F_sc.wilsonPlaq β (cube4 M') (plaqCubeCellField F_sc.wilsonPlaq)| ≤ 2 := by
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hd_pos : 0 < d_sc := lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim
  have hcell : ∀ (x : Site4D (cube4 M')) (W : Link4D (cube4 M') → G_sc),
      |plaqCubeCellField F_sc.wilsonPlaq x W| ≤ 1 := by
    intro x W
    refine abs_plaqCubeCellField_le F_sc.wilsonPlaq (fun u ↦ ?_) ?_ x W
    · change |charPlaq G_sc F_sc.rep u| ≤ charPlaq G_sc F_sc.rep 1
      rw [charPlaq_one_dim F_sc.rep]
      exact abs_charPlaq_le_dim G_sc F_sc.rep u
    · change 0 < charPlaq G_sc F_sc.rep 1
      rw [charPlaq_one_dim F_sc.rep]
      exact Nat.cast_pos.mpr hd_pos
  have hψz : Continuous (plaqCubeCellField F_sc.wilsonPlaq z) :=
    continuous_plaqCubeCellField hs z
  have hball_le1 : |ballCondExpect G_sc F_sc.wilsonPlaq β M' r z
      (plaqCubeCellField F_sc.wilsonPlaq z) U| ≤ 1 := by
    refine (abs_ballCondExpect_le_ballCondExpect_abs G_sc hs β z hψz U).trans ?_
    have hm := ballCondExpect_mono G_sc hs β (r := r) z hψz.abs
      (continuous_const : Continuous fun _ : Link4D (cube4 M') → G_sc ↦ (1 : ℝ))
      (fun W ↦ hcell z W) U
    have hc1 : ballCondExpect G_sc F_sc.wilsonPlaq β M' r z
        (fun _ ↦ (1 : ℝ)) U = 1 := by
      have ha := ballCondExpect_affine G_sc hs β (r := r) z
        (continuous_const : Continuous fun _ : Link4D (cube4 M') → G_sc ↦ (0 : ℝ)) 1 0 U
      simpa using ha
    exact hm.trans_eq hc1
  have hmean_le1 :
      |fieldMean F_sc.wilsonPlaq β (cube4 M') (plaqCubeCellField F_sc.wilsonPlaq)| ≤ 1 := by
    unfold fieldMean ymExpect4D
    have hZ_pos := wilsonPartition4D_pos G_sc hs β (cube4 M')
    have hW_c := continuous_wilsonBoltzmann4D G_sc (N := cube4 M') hs β
    have hψ0 := continuous_plaqCubeCellField hs (0 : Site4D (cube4 M'))
    rw [abs_div, abs_of_pos hZ_pos, div_le_one hZ_pos]
    calc |∫ W, wilsonBoltzmann4D F_sc.wilsonPlaq β W *
            plaqCubeCellField F_sc.wilsonPlaq 0 W ∂(linkHaar4D G_sc (cube4 M'))|
        ≤ ∫ W, |wilsonBoltzmann4D F_sc.wilsonPlaq β W *
            plaqCubeCellField F_sc.wilsonPlaq 0 W| ∂(linkHaar4D G_sc (cube4 M')) := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun W : Link4D (cube4 M') → G_sc ↦
              wilsonBoltzmann4D F_sc.wilsonPlaq β W * plaqCubeCellField F_sc.wilsonPlaq 0 W)
      _ ≤ ∫ W, wilsonBoltzmann4D F_sc.wilsonPlaq β W ∂(linkHaar4D G_sc (cube4 M')) := by
          refine integral_mono
            (((hW_c.mul hψ0).abs).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (hW_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun W ↦ ?_
          rw [abs_mul, abs_of_pos (wilsonBoltzmann4D_pos F_sc.wilsonPlaq β W)]
          exact mul_le_of_le_one_right (wilsonBoltzmann4D_pos F_sc.wilsonPlaq β W).le (hcell 0 W)
      _ = wilsonPartition4D G_sc F_sc.wilsonPlaq β (cube4 M') := rfl
  have habs_sub : ∀ u v : ℝ, |u - v| ≤ |u| + |v| := fun u v ↦ by
    simpa [sub_eq_add_neg] using abs_add_le u (-v)
  exact (habs_sub _ _).trans (by linarith [hball_le1, hmean_le1])

/-- **`WBM3` (`uvWindow_mgf_and_compl_of_walshPyramidBumpMoments`).** THE SHORT-DISTANCE MOMENT
    FROM THE WEIGHTED MOMENTS OF THE WALSH PYRAMID: FROM `WalshPyramidBumpMomentsUVWindowHyp`,
    along a schedule tending to infinity, the exponential moment of the annulus mean on the
    good exterior event is bounded in the window and the complement of the event has an
    exponential tail in the radius. The conclusion of root 1023's theorem from the Walsh rung
    terms, with no bound asked at a fixed exterior. -/
theorem uvWindow_mgf_and_compl_of_walshPyramidBumpMoments
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hwalsh : WalshPyramidBumpMomentsUVWindowHyp F_sc ℓ_conf M₁ K β_sc) :
    ∃ (C_ann₀ M_ann₀ C_lf_b δ_uv : ℝ)
      (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc)),
      1 ≤ C_ann₀ ∧ 1 ≤ M_ann₀ ∧ 0 < C_lf_b ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧
      (∀ (m R : ℕ), MeasurableSet (G_good m R)) ∧
      (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (Set.indicator (G_good m R)
            (fun U ↦ Real.exp (((F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
                (plaqCubeCellField F_sc.wilsonPlaq) 0 U|))) ≤ M_ann₀) ∧
      (∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (Set.indicator (G_good m R)ᶜ (fun _ ↦ (1 : ℝ))) ≤
          C_lf_b * Real.exp (-(kappaBanachUV * (R : ℝ)))) := by
  obtain ⟨C_ann₀, M₁_pyr, δ_uv, ε₀, R_small, hC₀, hC_small, hM_nn, huv_pos, huv_le1, hε₀,
    hev⟩ := hwalsh
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hC_pos : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one hC₀
  obtain ⟨C_lf_bottle, hClf_pos, htail_ev⟩ :=
    bottleneckSpanBump4D_softGoodExterior_compl_uvWindow_le F_sc hε₀ hC₀ (M₁ := M₁) K hβ_top
  let G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) :=
    fun m R ↦
      let N_m := twoLoopTorusSide M₁ K m
      have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let a := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
      softGoodExteriorEvent G_sc F_sc.wilsonPlaq (β_sc m) N_m R 0
        (bottleneckSpanBump4D F_sc ε₀ N_m R) (1 / (a * 2 + 1))
  have hG_meas : ∀ (m R : ℕ), MeasurableSet (G_good m R) := fun m R ↦ by
    set N_m := twoLoopTorusSide M₁ K m
    have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    exact measurableSet_softGoodExteriorEvent G_sc hs (β_sc m) R 0
      (bottleneckSpanBump4D_laws F_sc hε₀ N_m R).1 _
  have h1_le_M : 1 ≤ Real.exp 1 * (2 * M₁_pyr + 1) := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith [hM_nn]
  refine ⟨C_ann₀, Real.exp 1 * (2 * M₁_pyr + 1), C_lf_bottle, δ_uv, G_good,
    hC₀, h1_le_M, hClf_pos, huv_pos, huv_le1, hG_meas, ?_, ?_⟩
  · filter_upwards [hev] with m hm R hR1 huv
    set N_m := twoLoopTorusSide M₁ K m
    have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    by_cases hle : R ≤ R_small
    · have hsm := (smallRadius_annulusCondCentred_exp_le F_sc (β_sc m) hR1 hle hC_pos hC_small
        (hG_meas m R)).2
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith [hM_nn]
    · have hgt : R_small < R := not_le.mp hle
      obtain ⟨M_c, r, R', hMc_nz, aSeq, hsc, hρ_lo, hp_pos, hp_neg⟩ := hm R hgt huv
      have : NeZero M_c := hMc_nz
      have ha : 0 ≤ (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4 :=
        mul_nonneg (inv_nonneg.mpr (mul_nonneg hcR_pos.le hC_pos.le))
          (pow_nonneg (Nat.cast_nonneg R) 4)
      obtain ⟨hχ_c, hχ_bd, hχ_ext, _, _⟩ := bottleneckSpanBump4D_laws F_sc hε₀ N_m R
      exact (anySite_pyramid_bumpMoments_origin_annulusCondCentred_mgf G_sc hs aSeq (β_sc m)
        hsc hR1 hρ_lo (walshSite M_c (r + 1))
        (fun z ↦ continuous_plaqCubeCellField hs z)
        (fun x u U ↦ plaqCubeCellField_shift F_sc.wilsonPlaq x u U)
        ha
        (fun U ↦ faithful_ballCondExpect_sub_fieldMean_le_two_wbm F_sc (β_sc m) R 0 U)
        hχ_c (fun U ↦ (hχ_bd U).1) (fun U ↦ (hχ_bd U).2) hχ_ext hp_pos hp_neg).1
  · filter_upwards [htail_ev] with m htail R hR1
    set N_m := twoLoopTorusSide M₁ K m
    have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    set a : ℝ := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
    have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr (mul_nonneg hcR_pos.le hC_pos.le))
      (pow_nonneg (Nat.cast_nonneg R) 4)
    have ht_pos : 0 < 1 / (a * 2 + 1) := div_pos zero_lt_one (by linarith [ha])
    obtain ⟨hχ_c, hχ_bd, _, _, _⟩ := bottleneckSpanBump4D_laws F_sc hε₀ N_m R
    have hcompl := ymExpect4D_indicator_compl_softGoodExteriorEvent_le G_sc hs (β_sc m) R 0
      hχ_c (fun U ↦ (hχ_bd U).2) ht_pos
    have hdiv_eq : (R : ℝ) / (1 / (a * 2 + 1)) = (R : ℝ) * (a * 2 + 1) := by
      rw [div_eq_mul_inv, one_div, inv_inv]
    change ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
      ((softGoodExteriorEvent G_sc F_sc.wilsonPlaq (β_sc m) N_m R 0
        (bottleneckSpanBump4D F_sc ε₀ N_m R) (1 / (a * 2 + 1)))ᶜ.indicator
          fun _ ↦ (1 : ℝ)) ≤
      C_lf_bottle * Real.exp (-(kappaBanachUV * (R : ℝ)))
    exact (hcompl.trans_eq (by rw [hdiv_eq])).trans (htail R hR1)

/-! ## Section 4 (`WBM4`). The four structures from the dyadic endpoints and the weighted
moments of the Walsh pyramid -/

/-- **`WBM4` (`clayComplete4D_of_lastCold_twoLoopLaw_and_walshPyramidBumpMoments`).** THE FOUR
    STRUCTURES FROM the two-loop law of the last cold schedule, the bump-weighted moments of
    the Walsh pyramid along the read schedules (S3 in the form of `WBM3`), and S4 to S7. Root
    1023's weld with the source of the short-distance moment replaced. -/
theorem clayComplete4D_of_lastCold_twoLoopLaw_and_walshPyramidBumpMoments
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (htend_lc : Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop)
    {Λ : ℝ} (hΛ_pos : 0 < Λ)
    (hhasymp : Tendsto
      (fun m : ℕ ↦
        dyadicLastColdSchedule G L M₀ m /
            (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).c_R -
          (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
          (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
            Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
      atTop (𝓝 0))
    (hwalsh :
      WalshPyramidBumpMomentsAlongReadSchedulesHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ, swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  set F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  have hbundle : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → Tendsto β_sc atTop atTop →
      ColdReadSchedule L F_sc M₀ M₁ β_sc →
      CoverUVWindowGoodEventTwoLoopLayer2AHyp L F_sc ℓ_conf M₁ K β_sc ∧
      CoverSubExpMGFLayer2AHyp L F_sc ℓ_conf M₁ K β_sc := by
    intro M₁ _ K β_sc hK_top hβ_top hread
    obtain ⟨C_ann₀, M_ann₀, C_lf_b, δ_uv, G_good, hC₀, h1_le_M, hClf_pos, huv, huv1,
      hG_meas, hmgf_good, hlf_good⟩ :=
      uvWindow_mgf_and_compl_of_walshPyramidBumpMoments F_sc K hβ_top
        (hwalsh (M₁ := M₁) K β_sc hK_top hread)
    obtain ⟨T₀, δ4, hδ4, hUrs⟩ :=
      hUrs_uvWindow_of_spanningCutSet_condBox L F_sc hℓ M₁ K hβ_top
        (hUrsHyp (M₁ := M₁) K β_sc hK_top hread)
    have hmid := hmid_uvWindow_of_spanningCutSet_finiteModeO4 F_sc hℓ M₁ K hβ_top
      (hmidHyp (M₁ := M₁) K β_sc hK_top hread)
    obtain ⟨Λ_YM, mdl₂, hΛ, hcont, hmdl_eq, hmatch⟩ :=
      hmatch_uvWindow_at_cAFCube_of_spanningCutSet_logSubgrid L F_sc rfl hℓ M₁ K hβ_top
        (hmatchHyp (M₁ := M₁) K β_sc hK_top hread)
    set c_AF := cAFCube L.repDim (killingRatio L) (simpleLieDim L)
    have hc_AF : 0 < c_AF := by
      dsimp only [c_AF]; unfold cAFCube
      have hd_pos : (0 : ℝ) < (L.repDim : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.carrier.two_le_dim)
      have hcR_k : 0 < killingRatio L := killingRatio_pos L
      have hdim_pos : (0 : ℝ) < (simpleLieDim L : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L))
      positivity
    obtain ⟨aSeq_af, s₁, hcoarse_af⟩ :=
      hcoarse_af_of_hmatch_uvWindow L F_sc rfl rfl ℓ_conf M₁ K β_sc hΛ mdl₂ hmdl_eq hmatch
    exact ⟨⟨C_ann₀, M_ann₀, C_lf_b, δ_uv, c_AF, Λ_YM, G_good, mdl₂, T₀,
        δ4, hC₀, h1_le_M, huv, huv1, hc_AF, hΛ, hδ4, hG_meas, hmgf_good,
        by filter_upwards [hlf_good] with m hm R hR1 _; exact hm R hR1,
        hmid, hcont, hmdl_eq, hmatch, hUrs⟩,
      ⟨C_ann₀, M_ann₀, C_lf_b, δ_uv, aSeq_af, s₁, G_good, T₀, δ4,
        hC₀, h1_le_M, hClf_pos.le, huv, huv1, hδ4, hG_meas,
        Or.inl hmgf_good,
        by filter_upwards [hlf_good] with m hm R hR1 _; exact hm R hR1,
        hmid, hcoarse_af, hUrs⟩⟩
  have hcold_all : ∀ᶠ m in atTop,
      swapDefect4D G F_sc.wilsonPlaq (dyadicLastColdSchedule G L M₀ m)
        (dyadicConfBase M₀ m) ≤ 1 / 80 :=
    Eventually.of_forall fun m ↦ dyadicLastColdSchedule_cold G L hM₀ m
  obtain ⟨m₀, β_sc₀, δβ_sc, hβ_sc₀, hδ_lo, hδ_zero, _, _, hcold_sc⟩ :=
    faithfulTwoLoopSchedule_of_twoLoopAsymptotic_cold F_sc hℓ hM₀ hΛ_pos
      (dyadicLastColdSchedule G L M₀) hhasymp hcold_all
  have : NeZero (dyadicConfBase M₀ m₀) := ⟨(dyadicConfBase_pos hM₀ m₀).ne'⟩
  have hlayer2A_sub : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSubExpMGFLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁) := by
    intro M₁ _ K hK_top β_sc₁ δβ_sc₁ hβ₁ hδ₁ hδ0 hcold
    have hM₁ : 0 < M₁ := NeZero.pos M₁
    exact (hbundle (M₁ := M₁) K _ hK_top
      (faithfulTwoLoop_and_dyadicLastCold_tendsto_atTop L F_sc hM₁ hβ₁ hδ₁).1
      (coldReadSchedule_of_cold_twoLoop L F_sc M₀ hβ₁ hδ₁ hδ0 hcold)).2
  have hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf := by
    refine layer3BIdentityCoverClusterFree_of_freeBaseTowerClass L F_sc rfl rfl hℓ ?_
    intro d_F F_faith M₁ _ K hK_top hKm β_cross δβ_G hβc hδ_lo' hδ0 hcold
    exact hfb3B_tl F_faith (M₁ := M₁) K hK_top hKm β_cross δβ_G hβc hδ_lo' hδ0 hcold
  obtain ⟨hgnd, hclay, hfaith_out⟩ :=
    subExpMGF_fourLayer_clayComplete4D L F_sc L (MonoidHom.id G)
      (monoidHom_id_ker_finite G) hℓ (M₀ := dyadicConfBase M₀ m₀) hβ_sc₀ hδ_lo hδ_zero hcold_sc
      hlayer2A_sub 0 (layer3A_transfer_of_same_plaq_and_killing L F_sc rfl rfl ℓ_conf)
      (layer3B_atLatticeLimit_of_identityCover_reduced L F_sc rfl rfl hℓ
        (reducedAtLatticeLimit_of_clusterFree L F_sc rfl hℓ hlayer3B_cf))
  have hcorr : Nonempty (ClayCompleteCorrelatorYangMills4D G L) :=
    clayCompleteCorrelator_of_coldSchedule_uvWindowGoodEvent_and_latticeLimitTarget L
      hfaith hℓ (dyadicLastColdSchedule G L M₀) (dyadicLastColdSchedule_pos G L hM₀)
      (dyadicLastColdSchedule_cold G L hM₀)
      (fun K hK_top _ ↦
        (hbundle (M₁ := M₀) K _ hK_top htend_lc (coldReadSchedule_lastCold L F_sc M₀)).1)
      (fun K hK_top hKm ↦ latticeLimitTarget_of_primitive_or_spectralAtLatticeLimit L
        F_sc rfl rfl F_sc hℓ (dyadicLastColdSchedule_pos G L hM₀) htend_lc hK_top hKm
        (dyadicLastColdSchedule_cold G L hM₀)
        (Or.inl (primitiveAtLatticeLimit_of_freeBaseTowerClass L F_sc rfl F_sc hℓ M₀ hK_top
          (dyadicLastColdSchedule G L M₀) (hfb3B_lc K hK_top hKm))))
  exact ⟨hgnd, hclay, hfaith_out, hcorr⟩

/-- **`WBM4` (`clayComplete4D_of_dyadicLadderEndpoints_anchor_and_walshPyramidBumpMoments`).**
    THE FOUR STRUCTURES FROM the dyadic endpoint bounds (S1, asked on the sides `2 ^ m * M₀`
    alone), one dyadic anchor above the entrance threshold (S2), the bump-weighted moments of
    the Walsh pyramid along the read schedules (S3 in the form of `WBM3`), and S4 to S7. -/
theorem clayComplete4D_of_dyadicLadderEndpoints_anchor_and_walshPyramidBumpMoments
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {r_min m_anchor : ℕ} {C_rem : ℝ}
    (hanchor :
      uvTwoLoopEntranceThreshold (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L.repDim
        C_rem ≤ dyadicLastColdSchedule G L M₀ m_anchor)
    (hend_dyad :
      DyadicLadderEndpointBoundsAboveHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ r_min C_rem)
    (hwalsh :
      WalshPyramidBumpMomentsAlongReadSchedulesHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ, swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  set F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
  have hM₀_pos : 0 < M₀ := NeZero.pos M₀
  have hmono : Monotone (dyadicLastColdSchedule G L M₀) := monotone_lastColdOf_dyadic G L hM₀_pos
  set m_anc := max m_anchor r_min
  have hm_anc_ge : uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤
      dyadicLastColdSchedule G L M₀ m_anc :=
    hanchor.trans (hmono (le_max_left m_anchor r_min))
  obtain ⟨huv_pos, _, hc₁_le, hrem_le⟩ :=
    uvTwoLoopEntranceThreshold_pos_and_anchor_bounds F_sc L.repDim C_rem
  have hstep_invSq : ∀ m ≥ m_anc,
      let L_seq := dyadicLastColdSchedule G L M₀
      let c₁ := faithfulOneLoopSlope F_sc
      |L_seq (m + 1) - L_seq m - c₁ * Real.log 2 -
        ((51 / 121 : ℝ) * c₁ ^ (2 : ℕ) * Real.log 2) / L_seq m| ≤
          C_rem / (L_seq m) ^ (2 : ℕ) := by
    intro m hm
    have hm_rmin : r_min ≤ m := (le_max_right m_anchor r_min).trans hm
    have hLm_ge : uvTwoLoopEntranceThreshold F_sc L.repDim C_rem ≤
        dyadicLastColdSchedule G L M₀ m := hm_anc_ge.trans (hmono hm)
    set N_m := 2 ^ m * M₀
    have : NeZero N_m := ⟨Nat.mul_ne_zero (pow_ne_zero m two_ne_zero) (NeZero.ne M₀)⟩
    have h1pow : dyadicLastColdSchedule G L M₀ m = lastColdOf G L N_m := rfl
    have h2pow : dyadicLastColdSchedule G L M₀ (m + 1) = lastColdOf G L (2 * N_m) := by
      unfold dyadicLastColdSchedule dyadicConfBase
      have heq : 2 ^ (m + 1) * M₀ = 2 * N_m := by dsimp [N_m]; ring
      rw [heq]
    obtain ⟨hlo, hhi⟩ := hend_dyad m hm_rmin hLm_ge
    have hsand := lastColdOf_double_twoLoop_sandwich_of_endpoint_defects L F_sc rfl hlo hhi
    dsimp only at hsand ⊢
    rwa [h2pow, h1pow]
  have hanc_c1 : faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m_anc :=
    hc₁_le.trans hm_anc_ge
  have hanc_uv :
      C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) *
        (dyadicLastColdSchedule G L M₀ m_anc) ^ (2 : ℕ) := by
    have hsq : (uvTwoLoopEntranceThreshold F_sc L.repDim C_rem) ^ (2 : ℕ) ≤
        (dyadicLastColdSchedule G L M₀ m_anc) ^ (2 : ℕ) :=
      pow_le_pow_left₀ huv_pos.le hm_anc_ge 2
    have hcoef_nn : 0 ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F_sc * Real.log 2) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hc1_pos : 0 < faithfulOneLoopSlope F_sc := by
        unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
      nlinarith
    exact hrem_le.trans (mul_le_mul_of_nonneg_left hsq hcoef_nn)
  obtain ⟨hunb, ⟨Λ, ⟨hΛ_pos, hhasymp⟩, _⟩⟩ :=
    hasymp_lastCold_and_unboundedCold_of_forward_twoLoop_invSq_steps L F_sc hℓ hM₀_pos
      hanc_c1 hanc_uv hstep_invSq
  have htend_lc : Tendsto (dyadicLastColdSchedule G L M₀) atTop atTop :=
    (unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀_pos).mp hunb
  exact clayComplete4D_of_lastCold_twoLoopLaw_and_walshPyramidBumpMoments L hfaith hℓ
    htend_lc hΛ_pos hhasymp hwalsh hUrsHyp hmidHyp hmatchHyp hfb3B_tl hfb3B_lc

/-- **`WBM4`
    (`clayComplete4D_of_dyadicLadderEndpoints_strictColdBox_and_walshPyramidBumpMoments`).**
    THE FOUR STRUCTURES FROM the dyadic endpoint bounds (S1), one box strictly above the
    entrance threshold with `13728 ≤ M₀` (S2), the bump-weighted moments of the Walsh pyramid
    along the read schedules (S3 in the form of `WBM3`), and S4 to S7. -/
theorem clayComplete4D_of_dyadicLadderEndpoints_strictColdBox_and_walshPyramidBumpMoments
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] (hM₀_ge : 13728 ≤ M₀)
    {r_min N₁ : ℕ} (hN₁ : 0 < N₁) {C_rem : ℝ}
    (hbox_gt :
      uvTwoLoopEntranceThreshold (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L.repDim
        C_rem < lastColdOf G L N₁)
    (hend_dyad :
      DyadicLadderEndpointBoundsAboveHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ r_min C_rem)
    (hwalsh :
      WalshPyramidBumpMomentsAlongReadSchedulesHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀)
    (hUrsHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetCondPlanarSquareBoxHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ M₁ K β_sc)
    (hmidHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetFiniteModeO4MidpointHyp
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hmatchHyp : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      SpanningCutSetLogSubgridTwoLoopCoarseHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₁ K β_sc)
    (hfb3B_tl : ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
      {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ),
      Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∀ (β_cross : ℝ) (δβ_G : ℕ → ℝ),
        2 * oneLoopBetaSlope4D G L ≤ β_cross →
        (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
        Tendsto δβ_G atTop (𝓝 0) →
        (∀ m : ℕ, swapDefect4D G (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
          (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) F_faith ℓ_conf M₁ K
          (twoLoopBetaSchedule G L β_cross δβ_G))
    (hfb3B_lc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeBaseTowerClassLayer3BAtLatticeLimitHyp L
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
        (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M₀ K
        (dyadicLastColdSchedule G L M₀)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  have : NeZero N₁ := ⟨hN₁.ne'⟩
  have hM₀_pos : 0 < M₀ := NeZero.pos M₀
  obtain ⟨hdob_pos, hdob_win, _, _⟩ := simple_dobrushin_cold_window G L
  have hcold_dob : ColdCoupling (swapDefect4D G L.carrier.wilsonPlaq)
      (dobrushinColdCeiling L.repDim) :=
    ⟨M₀, hM₀_pos, (hdob_win hdob_pos.le le_rfl).2 hM₀_ge⟩
  have hcross := compactWindowColdGain_dobrushin_uvEntrance_of_lastColdOf_gt L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) C_rem hN₁ hbox_gt
  obtain ⟨m_anchor, hm_anchor⟩ :=
    uvEntrance_of_compactWindow_coldGain L hM₀_pos hcold_dob _ hcross
  exact clayComplete4D_of_dyadicLadderEndpoints_anchor_and_walshPyramidBumpMoments L hfaith hℓ
    hm_anchor hend_dyad hwalsh hUrsHyp hmidHyp hmatchHyp hfb3B_tl hfb3B_lc

end

end Aperanton.WalshPyramidBumpWeightedMomentsAndDyadicFinishLineWeld4D
