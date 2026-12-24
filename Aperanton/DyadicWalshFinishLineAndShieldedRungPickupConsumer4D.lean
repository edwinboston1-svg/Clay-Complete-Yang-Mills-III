/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
import Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransport4D
import Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D

/-!
# Shielded Finest-Slice Pyramid Disintegration, Conditional Exponential-Moment Rung-Term Split,
# and Unified Dyadic-Weight + Walsh-Site Master Finish-Line Welds

## What it binds

The pyramid conditional expectation, the general-weight trajectory conditional expectation, the
one-rung slice expectation, and the wide-slice reference pickup across arbitrary ladder heights;
Root 1008's all-outside one-rung shield theorem; Root 1009's Walsh-site pyramid transport and
Walsh rung-term hypothesis; Root 1013's dyadic-only endpoint hypothesis; and all four
Clay-complete 4D finish-line structures.

## What this file proves

1. **Section 1 — Shielded finest-slice pyramid disintegration onto the reference pickup**
   (`trajCondExpectW_denom_pos`, `trajCondExpectW_const_eq`, `abs_trajCondExpectW_diff_le_of_event`,
   `pyrCondExpect_sub_lower_wideSliceRefPickup_le`, `smoothCoarseCollarSet`,
   `measurableSet_smoothCoarseCollarSet`, `stepSetCondExpect_near_wideSliceRefPickup_of_eq_cube4`,
   `pyrCondExpect_finestSlice_shield_all_outsides`):
   - **Proves**: positivity of the marginal trajectory denominator and constant invariance of the
     general-weight conditional expectation, the measurable-event conditional difference bound under
     any positive continuous trajectory weight, exact one-step pyramid disintegration replacing the
     finest-level observable inside the pyramid expectation by the wide-slice reference pickup of
     the coarser configuration under the integrated-slice lower expectation up to smooth-event
     shield error plus twice the bound times the rough-collar probability, and the unconditional
     lattice weld of Root 1008 across all pyramid heights.
   - **Domain**: every compact second-countable Hausdorff topological group with Haar measure for
     the trajectory disintegration theorems; every compact connected simple Lie group across all
     pyramid heights for `pyrCondExpect_finestSlice_shield_all_outsides`.

2. **Section 2 — Conditional exponential-moment rung-term bound from shield + rough-collar event**
   (`trajCondExpect_exp_abs_le_of_shield_and_event`,
   `trajCondExpect_signed_exp_le_step_of_roughProb`,
   `foil_roughProb_breaks_exp_target`):
   - **Proves**: whenever a continuous trajectory rung difference is bounded pointwise by a smooth
     shield ceiling plus twice the observable bound on a measurable rough-collar complement event,
     both signed conditional exponential moments are bounded by the target exponential step budget
     whenever the exponential-times-probability tail is below the rough budget, together with the
     polynomial-tail foil sharpness theorem.
   - **Domain**: every compact second-countable Hausdorff topological group with continuous
     plaquette function across all coarsest boxes, ladder heights, and decidable trajectory link
     sets.

3. **Section 3 — Unified dyadic-endpoint + Walsh-site master finish-line welds**
   (`uvWindow_mgf_and_compl_of_walshRungTerms_public`,
   `clayComplete4D_of_lastCold_twoLoopLaw_and_walshRungTerms`,
   `clayComplete4D_of_dyadicLadderEndpoints_anchor_and_walshRungTerms`,
   `clayComplete4D_of_dyadicLadderEndpoints_strictColdBox_and_walshRungTerms`):
   - **Proves**: closes the weld gap between Root 1009 and Root 1013 by reading dyadic-only
     endpoint bounds together with Walsh-site pyramid rung terms, one cold anchor (or one strict
     cold box above the entrance threshold), and the remaining read-schedule clauses to inhabit all
     four Clay-complete 4D structures simultaneously.
   - **Domain**: every compact second-countable Hausdorff group with faithful carrier for the
     short-distance exponential-moment theorem; every simply connected compact connected simple Lie
     group with faithful carrier for the four-structure finish-line welds.
-/

set_option autoImplicit false

namespace Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D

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

noncomputable section

/-! ## Section 1 (`DWSP1`): Shielded Finest-Slice Pyramid Disintegration -/

/-- **`DWSP1a` (`trajCondExpectW_denom_pos`).**
    Positivity of the marginal trajectory partition denominator under any continuous positive
    trajectory weight. -/
theorem trajCondExpectW_denom_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {weight : (TrajLink4D Nc r → G) → ℝ} (hW_c : Continuous weight)
    (hW_pos : ∀ ω', 0 < weight ω')
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (ω : TrajLink4D Nc r → G) :
    0 < ∫ u_in : Subtype P → G, weight (patchTraj P u_in ω) ∂(trajSetHaar G Nc r P) := by
  have : IsProbabilityMeasure (trajSetHaar G Nc r P) := by
    unfold trajSetHaar; infer_instance
  let f : (Subtype P → G) → ℝ := fun u_in ↦ weight (patchTraj P u_in ω)
  have hf_c : Continuous f :=
    hW_c.comp ((continuous_patchTraj_pair G P).comp
      ((continuous_const : Continuous fun _ : Subtype P → G ↦ ω).prodMk continuous_id))
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_c.continuousOn
  have hu₀_pos : 0 < f u₀ := hW_pos (patchTraj P u₀ ω)
  have hmono : (∫ _u : Subtype P → G, f u₀ ∂(trajSetHaar G Nc r P)) ≤
      ∫ u_in : Subtype P → G, f u_in ∂(trajSetHaar G Nc r P) :=
    integral_mono (integrable_const _)
      (hf_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u ↦ hu₀ (Set.mem_univ u))
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact lt_of_lt_of_le hu₀_pos hmono

/-- **`DWSP1b` (`trajCondExpectW_const_eq`).**
    Constant invariance of `trajCondExpectW` under any continuous positive trajectory weight. -/
theorem trajCondExpectW_const_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {weight : (TrajLink4D Nc r → G) → ℝ} (hW_c : Continuous weight)
    (hW_pos : ∀ ω', 0 < weight ω')
    (P : TrajLink4D Nc r → Prop) [DecidablePred P] (c : ℝ) (ω : TrajLink4D Nc r → G) :
    trajCondExpectW G Nc r weight P (fun _ ↦ c) ω = c := by
  have hZ : 0 < ∫ u_in : Subtype P → G, weight (patchTraj P u_in ω) ∂(trajSetHaar G Nc r P) :=
    trajCondExpectW_denom_pos G Nc r hW_c hW_pos P ω
  unfold trajCondExpectW
  have hfn : (fun u_in : Subtype P → G ↦ weight (patchTraj P u_in ω) * c) =
      fun u_in ↦ c * weight (patchTraj P u_in ω) := funext fun _ ↦ mul_comm _ _
  rw [hfn, integral_const_mul, mul_div_cancel_right₀ c hZ.ne']

/-- **`DWSP1c` (`abs_trajCondExpectW_diff_le_of_event`).**
    If two continuous trajectory functions bounded by `B` agree within `ε ≥ 0` on a measurable
    trajectory event `E`, their conditional means under `trajCondExpectW` differ by at most
    `ε + 2 * B * trajCondExpectW ... (1_{Eᶜ})`. -/
theorem abs_trajCondExpectW_diff_le_of_event
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {weight : (TrajLink4D Nc r → G) → ℝ} (hW_c : Continuous weight)
    (hW_pos : ∀ ω', 0 < weight ω')
    (P : TrajLink4D Nc r → Prop) [DecidablePred P]
    {Ψ₁ Ψ₂ : (TrajLink4D Nc r → G) → ℝ} (h₁ : Continuous Ψ₁) (h₂ : Continuous Ψ₂)
    {B ε : ℝ} (hB₁ : ∀ ω', |Ψ₁ ω'| ≤ B) (hB₂ : ∀ ω', |Ψ₂ ω'| ≤ B) (hε : 0 ≤ ε)
    {E : Set (TrajLink4D Nc r → G)} (hE : MeasurableSet E)
    (hclose : ∀ ω' ∈ E, |Ψ₁ ω' - Ψ₂ ω'| ≤ ε)
    (ω : TrajLink4D Nc r → G) :
    |trajCondExpectW G Nc r weight P Ψ₁ ω - trajCondExpectW G Nc r weight P Ψ₂ ω| ≤
      ε + 2 * B * trajCondExpectW G Nc r weight P (Eᶜ.indicator fun _ ↦ (1 : ℝ)) ω := by
  have : IsProbabilityMeasure (trajSetHaar G Nc r P) := by
    unfold trajSetHaar; infer_instance
  have hB_nn : 0 ≤ B := (abs_nonneg (Ψ₁ ω)).trans (hB₁ ω)
  have hZ : 0 < ∫ u_in : Subtype P → G, weight (patchTraj P u_in ω) ∂(trajSetHaar G Nc r P) :=
    trajCondExpectW_denom_pos G Nc r hW_c hW_pos P ω
  have hp_c : Continuous (fun u_in : Subtype P → G ↦ patchTraj P u_in ω) :=
    (continuous_patchTraj_pair G P).comp
      ((continuous_const : Continuous fun _ : Subtype P → G ↦ ω).prodMk continuous_id)
  have hw_c : Continuous (fun u_in : Subtype P → G ↦ weight (patchTraj P u_in ω)) :=
    hW_c.comp hp_c
  have hw_int : Integrable (fun u_in : Subtype P → G ↦ weight (patchTraj P u_in ω))
      (trajSetHaar G Nc r P) :=
    hw_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₁ : Integrable (fun u_in : Subtype P → G ↦
      weight (patchTraj P u_in ω) * Ψ₁ (patchTraj P u_in ω)) (trajSetHaar G Nc r P) :=
    (hw_c.mul (h₁.comp hp_c)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun u_in : Subtype P → G ↦
      weight (patchTraj P u_in ω) * Ψ₂ (patchTraj P u_in ω)) (trajSetHaar G Nc r P) :=
    (hw_c.mul (h₂.comp hp_c)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hind_m : Measurable (fun u_in : Subtype P → G ↦
      (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω)) :=
    (measurable_const.indicator hE.compl).comp hp_c.measurable
  have hi_ind : Integrable (fun u_in : Subtype P → G ↦
      weight (patchTraj P u_in ω) * (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω))
      (trajSetHaar G Nc r P) := by
    refine hw_int.mono' (hw_c.measurable.mul hind_m).aestronglyMeasurable
      (Eventually.of_forall fun u_in ↦ ?_)
    have hw0 : 0 ≤ weight (patchTraj P u_in ω) := (hW_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
    by_cases hu : patchTraj P u_in ω ∈ E
    · have h0 : (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω) = 0 :=
        Set.indicator_of_notMem (fun hc : patchTraj P u_in ω ∈ Eᶜ ↦ hc hu) _
      rw [h0, abs_zero, mul_zero]; exact hw0
    · have h1 : (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω) = 1 :=
        Set.indicator_of_mem hu _
      rw [h1, abs_one, mul_one]
  have hpt : ∀ u_in : Subtype P → G,
      |weight (patchTraj P u_in ω) *
          (Ψ₁ (patchTraj P u_in ω) - Ψ₂ (patchTraj P u_in ω))| ≤
        ε * weight (patchTraj P u_in ω) +
          (2 * B) * (weight (patchTraj P u_in ω) *
            (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω)) := by
    intro u_in
    have hw0 : 0 ≤ weight (patchTraj P u_in ω) := (hW_pos _).le
    rw [abs_mul, abs_of_nonneg hw0]
    by_cases hu : patchTraj P u_in ω ∈ E
    · have h0 : (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω) = 0 :=
        Set.indicator_of_notMem (fun hc : patchTraj P u_in ω ∈ Eᶜ ↦ hc hu) _
      rw [h0, mul_zero, mul_zero, add_zero, mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hclose _ hu) hw0
    · have h1 : (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω) = 1 :=
        Set.indicator_of_mem hu _
      have hd : |Ψ₁ (patchTraj P u_in ω) - Ψ₂ (patchTraj P u_in ω)| ≤ ε + 2 * B := by
        let ω_u := patchTraj P u_in ω
        have hab : |Ψ₁ ω_u - Ψ₂ ω_u| ≤ B + B :=
          (abs_sub (Ψ₁ ω_u) (Ψ₂ ω_u)).trans (add_le_add (hB₁ ω_u) (hB₂ ω_u))
        linarith [hB_nn]
      rw [h1, mul_one]
      calc weight (patchTraj P u_in ω) * |Ψ₁ (patchTraj P u_in ω) - Ψ₂ (patchTraj P u_in ω)|
          ≤ weight (patchTraj P u_in ω) * (ε + 2 * B) :=
            mul_le_mul_of_nonneg_left hd hw0
        _ = ε * weight (patchTraj P u_in ω) + (2 * B) * weight (patchTraj P u_in ω) := by ring
  unfold trajCondExpectW
  rw [← sub_div, abs_div, abs_of_pos hZ]
  have hsub_int :
      (∫ u_in : Subtype P → G, weight (patchTraj P u_in ω) * Ψ₁ (patchTraj P u_in ω)
          ∂(trajSetHaar G Nc r P)) -
        (∫ u_in : Subtype P → G, weight (patchTraj P u_in ω) * Ψ₂ (patchTraj P u_in ω)
          ∂(trajSetHaar G Nc r P)) =
      ∫ u_in : Subtype P → G,
        weight (patchTraj P u_in ω) * (Ψ₁ (patchTraj P u_in ω) - Ψ₂ (patchTraj P u_in ω))
        ∂(trajSetHaar G Nc r P) := by
    rw [← integral_sub hi₁ hi₂]
    refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
    ring
  rw [hsub_int]
  have hnum_le :
      |∫ u_in : Subtype P → G,
          weight (patchTraj P u_in ω) * (Ψ₁ (patchTraj P u_in ω) - Ψ₂ (patchTraj P u_in ω))
          ∂(trajSetHaar G Nc r P)| ≤
      ε * (∫ u_in : Subtype P → G, weight (patchTraj P u_in ω) ∂(trajSetHaar G Nc r P)) +
        (2 * B) * (∫ u_in : Subtype P → G,
          weight (patchTraj P u_in ω) * (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω)
          ∂(trajSetHaar G Nc r P)) := by
    have hnorm : |∫ u_in : Subtype P → G,
        weight (patchTraj P u_in ω) * (Ψ₁ (patchTraj P u_in ω) - Ψ₂ (patchTraj P u_in ω))
        ∂(trajSetHaar G Nc r P)| ≤
      ∫ u_in : Subtype P → G,
        |weight (patchTraj P u_in ω) * (Ψ₁ (patchTraj P u_in ω) - Ψ₂ (patchTraj P u_in ω))|
        ∂(trajSetHaar G Nc r P) := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun u_in : Subtype P → G ↦
          weight (patchTraj P u_in ω) * (Ψ₁ (patchTraj P u_in ω) - Ψ₂ (patchTraj P u_in ω)))
    have hint_lhs : Integrable (fun u_in : Subtype P → G ↦
        |weight (patchTraj P u_in ω) * (Ψ₁ (patchTraj P u_in ω) - Ψ₂ (patchTraj P u_in ω))|)
        (trajSetHaar G Nc r P) :=
      ((hw_c.mul ((h₁.comp hp_c).sub (h₂.comp hp_c))).abs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_rhs : Integrable (fun u_in : Subtype P → G ↦
        ε * weight (patchTraj P u_in ω) +
          (2 * B) * (weight (patchTraj P u_in ω) *
            (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω)))
        (trajSetHaar G Nc r P) :=
      (hw_int.const_mul ε).add (hi_ind.const_mul (2 * B))
    calc |∫ u_in : Subtype P → G,
            weight (patchTraj P u_in ω) * (Ψ₁ (patchTraj P u_in ω) - Ψ₂ (patchTraj P u_in ω))
            ∂(trajSetHaar G Nc r P)|
        ≤ ∫ u_in : Subtype P → G,
            |weight (patchTraj P u_in ω) * (Ψ₁ (patchTraj P u_in ω) - Ψ₂ (patchTraj P u_in ω))|
            ∂(trajSetHaar G Nc r P) := hnorm
      _ ≤ ∫ u_in : Subtype P → G,
            (ε * weight (patchTraj P u_in ω) +
              (2 * B) * (weight (patchTraj P u_in ω) *
                (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω)))
            ∂(trajSetHaar G Nc r P) := integral_mono hint_lhs hint_rhs hpt
      _ = ε * (∫ u_in : Subtype P → G, weight (patchTraj P u_in ω) ∂(trajSetHaar G Nc r P)) +
            (2 * B) * (∫ u_in : Subtype P → G,
              weight (patchTraj P u_in ω) *
                (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω)
              ∂(trajSetHaar G Nc r P)) := by
          rw [integral_add (hw_int.const_mul ε) (hi_ind.const_mul (2 * B)),
            integral_const_mul, integral_const_mul]
  calc |∫ u_in : Subtype P → G,
          weight (patchTraj P u_in ω) * (Ψ₁ (patchTraj P u_in ω) - Ψ₂ (patchTraj P u_in ω))
          ∂(trajSetHaar G Nc r P)| /
        (∫ u_in : Subtype P → G, weight (patchTraj P u_in ω) ∂(trajSetHaar G Nc r P))
      ≤ (ε * (∫ u_in : Subtype P → G, weight (patchTraj P u_in ω) ∂(trajSetHaar G Nc r P)) +
          (2 * B) * (∫ u_in : Subtype P → G,
            weight (patchTraj P u_in ω) * (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω)
            ∂(trajSetHaar G Nc r P))) /
        (∫ u_in : Subtype P → G, weight (patchTraj P u_in ω) ∂(trajSetHaar G Nc r P)) :=
        div_le_div_of_nonneg_right hnum_le hZ.le
    _ = ε + 2 * B *
          ((∫ u_in : Subtype P → G,
              weight (patchTraj P u_in ω) * (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω)
              ∂(trajSetHaar G Nc r P)) /
            (∫ u_in : Subtype P → G, weight (patchTraj P u_in ω) ∂(trajSetHaar G Nc r P))) := by
        rw [add_div, mul_div_cancel_right₀ ε hZ.ne', mul_div_assoc]

private lemma continuous_trajLevelConfig_dwsp
    {G : Type*} [TopologicalSpace G] {Nc : Fin 4 → ℕ} {m : ℕ}
    (V : Link4D Nc → G) :
    ∀ (k : ℕ) (hk : k ≤ m),
      Continuous (fun ω : TrajLink4D Nc m → G ↦ trajLevelConfig V ω k hk)
  | 0, _ => continuous_const
  | j + 1, hk =>
      continuous_pi fun e ↦ continuous_apply (⟨⟨j, Nat.lt_of_succ_le hk⟩, e⟩ : TrajLink4D Nc m)

/-- **`DWSP1d` (`pyrCondExpect_sub_lower_wideSliceRefPickup_le`).**
    One-rung finest-slice disintegration of `pyrCondExpect`: replaces `F` at level `r + 1` by
    `wideSliceRefPickup` of the level-`r` coarse configuration under `trajCondExpectW` on
    `pyrLowerPred`, up to the smooth-collar shield ceiling `ε` plus `2 * B` times the lower
    integrated-slice probability of `(E_sm)ᶜ`. -/
theorem pyrCondExpect_sub_lower_wideSliceRefPickup_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (M_c r R' : ℕ) [NeZero M_c]
    (z_c : Site4D (cube4 M_c))
    {F : (Link4D (scaleBox4D (r + 1) (cube4 M_c)) → G) → ℝ} (hF : Continuous F)
    {B ε : ℝ} (hFB : ∀ U, |F U| ≤ B) (hε : 0 ≤ ε)
    {E_sm : Set (Link4D (scaleBox4D r (cube4 M_c)) → G)} (hE_sm : MeasurableSet E_sm)
    (hshield : ∀ Vc ∈ E_sm, ∀ U : Link4D (scaleBox4D (r + 1) (cube4 M_c)) → G,
      |stepSetCondExpect G (Nf := scaleBox4D (r + 1) (cube4 M_c))
            (Nc := scaleBox4D r (cube4 M_c)) s (aSeq r) β₀
            (finestLinkSet (pyrSlicePred M_c (r + 1) R' z_c)) F Vc U -
          wideSliceRefPickup G (Nc := scaleBox4D r (cube4 M_c))
            (Nf := scaleBox4D (r + 1) (cube4 M_c)) (fun _ ↦ rfl) s (aSeq r) β₀
            (finestLinkSet (pyrSlicePred M_c (r + 1) R' z_c)) F Vc| ≤ ε)
    (V : Link4D (cube4 M_c) → G) (ω : TrajLink4D (cube4 M_c) (r + 1) → G) :
    let W_sl := trajCondPartition G s aSeq β₀ (cube4 M_c) (r + 1)
      (pyrSlicePred M_c (r + 1) R' z_c) V
    let P_lo := pyrLowerPred M_c (r + 1) R' z_c
    |pyrCondExpect G s aSeq β₀ M_c (r + 1) R' z_c F V ω -
        trajCondExpectW G (cube4 M_c) (r + 1) W_sl P_lo
          (fun ω' ↦ wideSliceRefPickup G (Nc := scaleBox4D r (cube4 M_c))
            (Nf := scaleBox4D (r + 1) (cube4 M_c)) (fun _ ↦ rfl) s (aSeq r) β₀
            (finestLinkSet (pyrSlicePred M_c (r + 1) R' z_c)) F
            (trajLevelConfig V ω' r (Nat.le_succ r))) ω| ≤
      ε + 2 * B *
        trajCondExpectW G (cube4 M_c) (r + 1) W_sl P_lo
          (fun ω' ↦ (E_smᶜ.indicator fun _ ↦ (1 : ℝ))
            (trajLevelConfig V ω' r (Nat.le_succ r))) ω := by
  intro W_sl P_lo
  rw [pyrCondExpect_eq_lower_mean_of_slice_mean G hs aSeq β₀ M_c (r + 1) R' z_c hF V ω]
  have hΨ_top : Continuous
      (fun ω' : TrajLink4D (cube4 M_c) (r + 1) → G ↦ F (trajTopConfig V ω')) :=
    hF.comp (continuous_trajTopConfig G V)
  obtain ⟨hW_c, hΨ₁_c⟩ :=
    continuous_trajCondExpect G hs aSeq β₀ (cube4 M_c) (r + 1)
      (pyrSlicePred M_c (r + 1) R' z_c) V hΨ_top
  have hW_pos : ∀ ω', 0 < W_sl ω' := fun ω' ↦
    trajCondPartition_pos G hs aSeq β₀ (cube4 M_c) (r + 1)
      (pyrSlicePred M_c (r + 1) R' z_c) V ω'
  have hlev_c : Continuous
      (fun ω' : TrajLink4D (cube4 M_c) (r + 1) → G ↦
        trajLevelConfig V ω' r (Nat.le_succ r)) :=
    continuous_trajLevelConfig_dwsp V r (Nat.le_succ r)
  have href_c : Continuous
      (wideSliceRefPickup G (Nc := scaleBox4D r (cube4 M_c))
        (Nf := scaleBox4D (r + 1) (cube4 M_c)) (fun _ ↦ rfl) s (aSeq r) β₀
        (finestLinkSet (pyrSlicePred M_c (r + 1) R' z_c)) F) := by
    change Continuous ((fun p : (Link4D (scaleBox4D r (cube4 M_c)) → G) ×
        (Link4D (scaleBox4D (r + 1) (cube4 M_c)) → G) ↦
        stepSetCondExpect G s (aSeq r) β₀
          (finestLinkSet (pyrSlicePred M_c (r + 1) R' z_c)) F p.1 p.2) ∘
      fun Vc ↦ (Vc, canonicalFineField (fun _ ↦ rfl) Vc))
    exact (continuous_stepSetCondExpect_pair G hs (aSeq r) β₀
      (finestLinkSet (pyrSlicePred M_c (r + 1) R' z_c)) hF).comp
      (continuous_id.prodMk (continuous_canonicalFineField (fun _ ↦ rfl)))
  have href_bd : ∀ Vc : Link4D (scaleBox4D r (cube4 M_c)) → G,
      |wideSliceRefPickup G (Nc := scaleBox4D r (cube4 M_c))
        (Nf := scaleBox4D (r + 1) (cube4 M_c)) (fun _ ↦ rfl) s (aSeq r) β₀
        (finestLinkSet (pyrSlicePred M_c (r + 1) R' z_c)) F Vc| ≤ B := fun Vc ↦
    abs_stepSetCondExpect_le G hs (aSeq r) β₀
      (finestLinkSet (pyrSlicePred M_c (r + 1) R' z_c)) hF.measurable hFB Vc
      (canonicalFineField (fun _ ↦ rfl) Vc)
  have hΨ₂_c : Continuous
      (fun ω' : TrajLink4D (cube4 M_c) (r + 1) → G ↦
        wideSliceRefPickup G (Nc := scaleBox4D r (cube4 M_c))
          (Nf := scaleBox4D (r + 1) (cube4 M_c)) (fun _ ↦ rfl) s (aSeq r) β₀
          (finestLinkSet (pyrSlicePred M_c (r + 1) R' z_c)) F
          (trajLevelConfig V ω' r (Nat.le_succ r))) :=
    href_c.comp hlev_c
  have hP_fin : ∀ p : TrajLink4D (cube4 M_c) (r + 1),
      pyrSlicePred M_c (r + 1) R' z_c p → p.1.1 = r := fun p hp ↦ by
    have h1 := hp.2
    omega
  have hslice_eq : ∀ ω' : TrajLink4D (cube4 M_c) (r + 1) → G,
      trajCondExpect G s aSeq β₀ (cube4 M_c) (r + 1) (pyrSlicePred M_c (r + 1) R' z_c)
          (fun ω'' ↦ F (trajTopConfig V ω'')) V ω' =
        stepSetCondExpect G (Nf := scaleBox4D (r + 1) (cube4 M_c))
          (Nc := scaleBox4D r (cube4 M_c)) s (aSeq r) β₀
          (finestLinkSet (pyrSlicePred M_c (r + 1) R' z_c)) F
          (trajLevelConfig V ω' r (Nat.le_succ r)) (trajTopConfig V ω') :=
    fun ω' ↦ trajCondExpect_finestLevel_eq_stepSetCondExpect G hs aSeq β₀ (cube4 M_c) r
      (pyrSlicePred M_c (r + 1) R' z_c) hP_fin F V ω'
  have hB₁ : ∀ ω', |trajCondExpect G s aSeq β₀ (cube4 M_c) (r + 1)
      (pyrSlicePred M_c (r + 1) R' z_c) (fun ω'' ↦ F (trajTopConfig V ω'')) V ω'| ≤ B := by
    intro ω'
    rw [hslice_eq ω']
    exact abs_stepSetCondExpect_le G hs (aSeq r) β₀
      (finestLinkSet (pyrSlicePred M_c (r + 1) R' z_c)) hF.measurable hFB _ _
  have hB₂ : ∀ ω', |wideSliceRefPickup G (Nc := scaleBox4D r (cube4 M_c))
      (Nf := scaleBox4D (r + 1) (cube4 M_c)) (fun _ ↦ rfl) s (aSeq r) β₀
      (finestLinkSet (pyrSlicePred M_c (r + 1) R' z_c)) F
      (trajLevelConfig V ω' r (Nat.le_succ r))| ≤ B := fun _ ↦ href_bd _
  let E_traj : Set (TrajLink4D (cube4 M_c) (r + 1) → G) :=
    (fun ω' ↦ trajLevelConfig V ω' r (Nat.le_succ r)) ⁻¹' E_sm
  have hE_traj : MeasurableSet E_traj := hE_sm.preimage hlev_c.measurable
  have hclose : ∀ ω' ∈ E_traj,
      |trajCondExpect G s aSeq β₀ (cube4 M_c) (r + 1) (pyrSlicePred M_c (r + 1) R' z_c)
            (fun ω'' ↦ F (trajTopConfig V ω'')) V ω' -
          wideSliceRefPickup G (Nc := scaleBox4D r (cube4 M_c))
            (Nf := scaleBox4D (r + 1) (cube4 M_c)) (fun _ ↦ rfl) s (aSeq r) β₀
            (finestLinkSet (pyrSlicePred M_c (r + 1) R' z_c)) F
            (trajLevelConfig V ω' r (Nat.le_succ r))| ≤ ε := by
    intro ω' hω'
    rw [hslice_eq ω']
    exact hshield (trajLevelConfig V ω' r (Nat.le_succ r)) hω' (trajTopConfig V ω')
  have hbound := abs_trajCondExpectW_diff_le_of_event G (cube4 M_c) (r + 1) hW_c hW_pos P_lo
    hΨ₁_c hΨ₂_c hB₁ hB₂ hε hE_traj hclose ω
  have hind_eq : (E_trajᶜ.indicator fun _ : TrajLink4D (cube4 M_c) (r + 1) → G ↦ (1 : ℝ)) =
      fun ω' ↦ (E_smᶜ.indicator fun _ ↦ (1 : ℝ))
        (trajLevelConfig V ω' r (Nat.le_succ r)) := by
    funext ω'
    by_cases h : trajLevelConfig V ω' r (Nat.le_succ r) ∈ E_sm
    · have h1 : ω' ∈ E_traj := h
      rw [Set.indicator_of_notMem (fun hc : ω' ∈ E_trajᶜ ↦ hc h1),
        Set.indicator_of_notMem (fun hc : _ ∈ E_smᶜ ↦ hc h)]
    · have h1 : ω' ∈ E_trajᶜ := h
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h]
  rwa [hind_eq] at hbound

/-- Smooth coarse-collar event of radius `R_col` around `z₀` at threshold `T_c`. -/
def smoothCoarseCollarSet
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (R_col : ℕ) (T_c : ℝ) : Set (Link4D Nc → G) :=
  {Vc | ∀ P_c : Plaquette4D Nc, P_c.1 ∈ concentricBlockBall4D z₀ R_col →
    pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c}

/-- **`DWSP1e` (`measurableSet_smoothCoarseCollarSet`).**
    Every `smoothCoarseCollarSet` is closed, hence Borel measurable. -/
theorem measurableSet_smoothCoarseCollarSet
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (R_col : ℕ) (T_c : ℝ) :
    MeasurableSet (smoothCoarseCollarSet L z₀ R_col T_c) := by
  have heq : smoothCoarseCollarSet L z₀ R_col T_c =
      ⋂ P_c : Plaquette4D Nc, ⋂ (_ : P_c.1 ∈ concentricBlockBall4D z₀ R_col),
        {Vc : Link4D Nc → G |
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c} := by
    ext Vc
    simp [smoothCoarseCollarSet]
  rw [heq]
  refine MeasurableSet.iInter fun P_c ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hhol_c : Continuous (fun Vc : Link4D Nc → G ↦ plaquetteHolonomy4D Vc P_c) :=
    continuous_plaquetteHolonomy4D G P_c
  have hdef_c : Continuous (fun g : G ↦ pairDeficit L.carrier.rep 1 g) := by
    unfold pairDeficit
    exact continuous_const.sub
      (L.carrier.continuous_wilsonPlaq.comp (continuous_const.mul continuous_id))
  exact (isClosed_le (hdef_c.comp hhol_c) continuous_const).measurableSet

/-- **`DWSP1f` (`stepSetCondExpect_near_wideSliceRefPickup_of_eq_cube4`).**
    Transports Root 1008 (`oneRung_mean_near_refPickup_all_outsides`) across any propositional box
    equality `Nc = cube4 M_r` (such as `scaleBox4D r (cube4 M_c) = cube4 (2 ^ r * M_c)`) with zero
    dependent configuration casts. -/
theorem stepSetCondExpect_near_wideSliceRefPickup_of_eq_cube4
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2))
    {C_lip : ℝ} (hClip_nn : 0 ≤ C_lip) :
    ∃ (D_sh : ℕ) (r_sf c_sw T_c_max β_sh C_sh θ_sh : ℝ),
      0 < D_sh ∧ 0 < r_sf ∧
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      0 < c_sw ∧ 0 < T_c_max ∧ 1 ≤ β_sh ∧ 0 < C_sh ∧ 0 < θ_sh ∧ θ_sh < 1 ∧
      ∀ {M_r : ℕ} [NeZero M_r] {Nc Nf : Fin 4 → ℕ}
        [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNc : Nc = cube4 M_r) (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) {ρ : ℕ} (_hρ : 1 ≤ ρ)
        (_hMr : 2 * (ρ + D_sh + 4) + 1 < M_r)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈ concentricBlockBall4D z₀ (ρ + D_sh) → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ}
        (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hcap : 12 * (2 * ((ρ + D_sh + 4 : ℕ) : ℝ) + 1) ^ 2 *
          Real.sqrt (2 * ((ρ + D_sh + 4 : ℕ) : ℝ)) * Real.sqrt T_c ≤
          localCarrierLogRadius L)
        (_hVc : Vc ∈ smoothCoarseCollarSet L z₀ (ρ + D_sh + 4) T_c)
        {β : ℝ} (_hβ : β_sh ≤ β) (_hρ_sw : (ρ : ℝ) ≤ c_sw * β)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ) {B : ℝ}
        (_hΨ_c : Continuous Ψ_in) (_hΨ_bd : ∀ U_H, |Ψ_in U_H| ≤ B)
        (_hΨ_loc : ∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, fineBlock4D hNf e.1 = z₀ → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂)
        (_hΨ_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U' : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U' e)) =
              Ψ_in (fun e ↦ carrierOnto L (U' e)))
        (_hΨ_lip : ∀ y y' : Fin (annulusShellDim4D L hNf z₀ 0 (ρ + 1) (ρ + 1)) → ℝ,
          (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (ρ + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (ρ + 1) (ρ + 1) y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (ρ + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedSingleShellVec L hNf z₀ 0 (ρ + 1) (ρ + 1) y'))| ≤
            (C_lip * B) * Real.sqrt (∑ j, (y j - y' j) ^ 2))
        (U : Link4D Nf → G),
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
              (a_ker * β) β S (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc U -
            wideSliceRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β S
              (fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))) Vc| ≤
          B * C_sh * θ_sh ^ ρ := by
  obtain ⟨D_sh, r_sf, c_sw, T_c_max, β_sh, C_sh, θ_sh,
      hD, hrsf, hrm, hcsw, hTcmax, hβsh, hCsh, hθ0, hθ1, hmain⟩ :=
    oneRung_mean_near_refPickup_all_outsides L ha_pos ha_max hClip_nn
  refine ⟨D_sh, r_sf, c_sw, T_c_max, β_sh, C_sh, θ_sh,
    hD, hrsf, hrm, hcsw, hTcmax, hβsh, hCsh, hθ0, hθ1, ?_⟩
  intro M_r _ Nc Nf _ _ hNc hNf z₀ ρ hρ hMr S _ hS Vc T_c hTc_nn hTc_le hcap hVc
    β hβ hρ_sw Ψ_in B hΨ_c hΨ_bd hΨ_loc hΨ_inv hΨ_lip U
  subst hNc
  exact hmain hNf z₀ hρ hMr S hS Vc hTc_nn hTc_le hcap hVc hβ hρ_sw Ψ_in hΨ_c hΨ_bd
    hΨ_loc hΨ_inv hΨ_lip U

/-- **`DWSP1g` (`pyrCondExpect_finestSlice_shield_all_outsides`).**
    Unconditional lattice weld of Root 1008 (`OSWP3`) into `pyrCondExpect` across every pyramid
    height `r + 1`: replaces the finest-level observable inside `pyrCondExpect` by
    `wideSliceRefPickup` of the level-`r` coarse configuration under `trajCondExpectW` on
    `pyrLowerPred`, up to `B * C_sh * θ_sh ^ ρ` (`0 < θ_sh < 1` free of `β` and free of volume)
    plus `2 * B` times the integrated-slice probability of `(smoothCoarseCollarSet)ᶜ`. -/
theorem pyrCondExpect_finestSlice_shield_all_outsides
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2))
    {C_lip : ℝ} (hClip_nn : 0 ≤ C_lip) :
    ∃ (D_sh : ℕ) (r_sf c_sw T_c_max β_sh C_sh θ_sh : ℝ),
      0 < D_sh ∧ 0 < r_sf ∧
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      0 < c_sw ∧ 0 < T_c_max ∧ 1 ≤ β_sh ∧ 0 < C_sh ∧ 0 < θ_sh ∧ θ_sh < 1 ∧
      ∀ {M_c r R' : ℕ} [NeZero M_c]
        (z_c : Site4D (cube4 M_c))
        (z₀ : Site4D (scaleBox4D r (cube4 M_c)))
        {ρ : ℕ} (_hρ : 1 ≤ ρ) (_hMr : 2 * (ρ + D_sh + 4) + 1 < 2 ^ r * M_c)
        (aSeq : ℕ → ℝ) {β : ℝ} (_ha_top : aSeq r = a_ker * β)
        (_hβ : β_sh ≤ β) (_hρ_sw : (ρ : ℝ) ≤ c_sw * β)
        (_hS : ∀ e : Link4D (scaleBox4D (r + 1) (cube4 M_c)),
          e ∉ treeLinkFinset (Nc := scaleBox4D r (cube4 M_c))
            (Nf := scaleBox4D (r + 1) (cube4 M_c)) →
          fineBlock4D (fun _ ↦ rfl) e.1 ∈ concentricBlockBall4D z₀ (ρ + D_sh) →
          finestLinkSet (pyrSlicePred M_c (r + 1) R' z_c) e)
        {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hcap : 12 * (2 * ((ρ + D_sh + 4 : ℕ) : ℝ) + 1) ^ 2 *
          Real.sqrt (2 * ((ρ + D_sh + 4 : ℕ) : ℝ)) * Real.sqrt T_c ≤
          localCarrierLogRadius L)
        (Ψ_in : (Link4D (scaleBox4D (r + 1) (cube4 M_c)) → carrierRange L) → ℝ) {B : ℝ}
        (_hΨ_c : Continuous Ψ_in) (_hΨ_bd : ∀ U_H, |Ψ_in U_H| ≤ B)
        (_hΨ_loc : ∀ {U₁ U₂ : Link4D (scaleBox4D (r + 1) (cube4 M_c)) → carrierRange L},
          (∀ e : Link4D (scaleBox4D (r + 1) (cube4 M_c)),
            fineBlock4D (fun _ ↦ rfl) e.1 = z₀ → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂)
        (_hΨ_inv : ∀ γ : Site4D (scaleBox4D (r + 1) (cube4 M_c)) → G,
          coarseGaugeOf (Nc := scaleBox4D r (cube4 M_c)) γ = 1 →
          ∀ U' : Link4D (scaleBox4D (r + 1) (cube4 M_c)) → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U' e)) =
              Ψ_in (fun e ↦ carrierOnto L (U' e)))
        (_hΨ_lip : ∀ Vc ∈ smoothCoarseCollarSet L z₀ (ρ + D_sh + 4) T_c,
          ∀ y y' : Fin (annulusShellDim4D L (fun _ ↦ rfl) z₀ 0 (ρ + 1) (ρ + 1)) → ℝ,
            (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
            (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
            |Ψ_in (blockFibreGroupField L (scaleBox4D r (cube4 M_c))
                  (scaleBox4D (r + 1) (cube4 M_c))
                  (nonTreeBgToGroupField L (patchNonTree (fun _ ↦ rfl)
                    (concentricBlockAnnulus4D z₀ 0 (ρ + 1))
                    (fun u ↦ canonicalCoarseBg (fun _ ↦ rfl) Vc u.1) (fun _ ↦ 1)))
                  (embedSingleShellVec L (fun _ ↦ rfl) z₀ 0 (ρ + 1) (ρ + 1) y)) -
                Ψ_in (blockFibreGroupField L (scaleBox4D r (cube4 M_c))
                  (scaleBox4D (r + 1) (cube4 M_c))
                  (nonTreeBgToGroupField L (patchNonTree (fun _ ↦ rfl)
                    (concentricBlockAnnulus4D z₀ 0 (ρ + 1))
                    (fun u ↦ canonicalCoarseBg (fun _ ↦ rfl) Vc u.1) (fun _ ↦ 1)))
                  (embedSingleShellVec L (fun _ ↦ rfl) z₀ 0 (ρ + 1) (ρ + 1) y'))| ≤
              (C_lip * B) * Real.sqrt (∑ j, (y j - y' j) ^ 2))
        (V : Link4D (cube4 M_c) → G)
        (ω : TrajLink4D (cube4 M_c) (r + 1) → G),
        let Φ := fun U' : Link4D (scaleBox4D (r + 1) (cube4 M_c)) → G ↦
          Ψ_in (fun e ↦ carrierOnto L (U' e))
        let W_sl := trajCondPartition G L.carrier.wilsonPlaq aSeq β (cube4 M_c) (r + 1)
          (pyrSlicePred M_c (r + 1) R' z_c) V
        let P_lo := pyrLowerPred M_c (r + 1) R' z_c
        let E_sm := smoothCoarseCollarSet L z₀ (ρ + D_sh + 4) T_c
        |pyrCondExpect G L.carrier.wilsonPlaq aSeq β M_c (r + 1) R' z_c Φ V ω -
            trajCondExpectW G (cube4 M_c) (r + 1) W_sl P_lo
              (fun ω' ↦ wideSliceRefPickup G (Nc := scaleBox4D r (cube4 M_c))
                (Nf := scaleBox4D (r + 1) (cube4 M_c)) (fun _ ↦ rfl) L.carrier.wilsonPlaq
                (aSeq r) β (finestLinkSet (pyrSlicePred M_c (r + 1) R' z_c)) Φ
                (trajLevelConfig V ω' r (Nat.le_succ r))) ω| ≤
          B * C_sh * θ_sh ^ ρ +
            2 * B * trajCondExpectW G (cube4 M_c) (r + 1) W_sl P_lo
              (fun ω' ↦ (E_smᶜ.indicator fun _ ↦ (1 : ℝ))
                (trajLevelConfig V ω' r (Nat.le_succ r))) ω := by
  obtain ⟨D_sh, r_sf, c_sw, T_c_max, β_sh, C_sh, θ_sh,
      hD, hrsf, hrm, hcsw, hTcmax, hβsh, hCsh, hθ0, hθ1, hstep⟩ :=
    stepSetCondExpect_near_wideSliceRefPickup_of_eq_cube4 L ha_pos ha_max hClip_nn
  refine ⟨D_sh, r_sf, c_sw, T_c_max, β_sh, C_sh, θ_sh,
    hD, hrsf, hrm, hcsw, hTcmax, hβsh, hCsh, hθ0, hθ1, ?_⟩
  intro M_c r R' _ z_c z₀ ρ hρ hMr aSeq β ha_top hβ hρ_sw hS T_c hTc_nn hTc_le hcap
    Ψ_in B hΨ_c hΨ_bd hΨ_loc hΨ_inv hΨ_lip V ω Φ W_sl P_lo E_sm
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hΨ_bd (fun _ ↦ 1))
  have hε_nn : 0 ≤ B * C_sh * θ_sh ^ ρ :=
    mul_nonneg (mul_nonneg hB_nn hCsh.le) (pow_nonneg hθ0.le ρ)
  have hMr_nz : NeZero (2 ^ r * M_c) :=
    ⟨Nat.mul_ne_zero (pow_ne_zero r two_ne_zero) (NeZero.ne M_c)⟩
  have hNc_eq : scaleBox4D r (cube4 M_c) = cube4 (2 ^ r * M_c) :=
    funext fun μ ↦ scaleBox4D_apply r (cube4 M_c) μ
  have hΦ_c : Continuous Φ :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  have hΦ_bd : ∀ U, |Φ U| ≤ B := fun U ↦ hΨ_bd _
  have hE_m : MeasurableSet E_sm := measurableSet_smoothCoarseCollarSet L z₀ (ρ + D_sh + 4) T_c
  refine pyrCondExpect_sub_lower_wideSliceRefPickup_le G L.carrier.continuous_wilsonPlaq
    aSeq β M_c r R' z_c hΦ_c hΦ_bd hε_nn hE_m (fun Vc hVc U ↦ ?_) V ω
  rw [ha_top]
  exact hstep (Nf := scaleBox4D (r + 1) (cube4 M_c)) hNc_eq (fun _ ↦ rfl) z₀ hρ hMr
    (finestLinkSet (pyrSlicePred M_c (r + 1) R' z_c)) hS Vc hTc_nn hTc_le hcap hVc hβ hρ_sw
    Ψ_in hΨ_c hΨ_bd hΨ_loc hΨ_inv (hΨ_lip Vc hVc) U

/-! ## Section 2 (`DWSP2`): Conditional Exponential-Moment Rung-Term Split -/

/-- **`DWSP2a` (`trajCondExpect_exp_abs_le_of_shield_and_event`).**
    If a continuous trajectory rung term `d_j` obeys `|d_j ω'| ≤ ε_sh + 2 * B * 1_{Eᶜ}(ω')` for a
    measurable event `E`, then at every `a ≥ 0`, coarsest field `V`, and trajectory `ω`,
    `trajCondExpect P (exp (a * |d_j|)) V ω` is bounded by
    `exp (a * ε_sh) * (1 + (exp (2 * a * B) - 1) * trajCondExpect P (1_{Eᶜ}) V ω)`. -/
theorem trajCondExpect_exp_abs_le_of_shield_and_event
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (m : ℕ)
    (P : TrajLink4D Nc m → Prop) [DecidablePred P]
    {d_j : (TrajLink4D Nc m → G) → ℝ} (hd_c : Continuous d_j)
    {a ε_sh B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    {E : Set (TrajLink4D Nc m → G)} (hE : MeasurableSet E)
    (hpt : ∀ ω', |d_j ω'| ≤ ε_sh + 2 * B * (Eᶜ.indicator fun _ ↦ (1 : ℝ)) ω')
    (V : Link4D Nc → G) (ω : TrajLink4D Nc m → G) :
    trajCondExpect G s aSeq β₀ Nc m P (fun ω' ↦ Real.exp (a * |d_j ω'|)) V ω ≤
      Real.exp (a * ε_sh) *
        (1 + (Real.exp (2 * a * B) - 1) *
          trajCondExpect G s aSeq β₀ Nc m P (Eᶜ.indicator fun _ ↦ (1 : ℝ)) V ω) := by
  have : IsProbabilityMeasure (trajSetHaar G Nc m P) := by
    unfold trajSetHaar; infer_instance
  have hZ : 0 < trajCondPartition G s aSeq β₀ Nc m P V ω :=
    trajCondPartition_pos G hs aSeq β₀ Nc m P V ω
  have hp_c : Continuous (fun u_in : Subtype P → G ↦ patchTraj P u_in ω) :=
    (continuous_patchTraj_pair G P).comp
      ((continuous_const : Continuous fun _ : Subtype P → G ↦ ω).prodMk continuous_id)
  have hw_c : Continuous (fun u_in : Subtype P → G ↦
      iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω)) :=
    (continuous_iterTrajBoltzmann G hs aSeq β₀ Nc m V).comp hp_c
  have hw_int : Integrable (fun u_in : Subtype P → G ↦
      iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω)) (trajSetHaar G Nc m P) :=
    hw_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hind_m : Measurable (fun u_in : Subtype P → G ↦
      (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω)) :=
    (measurable_const.indicator hE.compl).comp hp_c.measurable
  have hi_ind : Integrable (fun u_in : Subtype P → G ↦
      iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω) *
        (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω)) (trajSetHaar G Nc m P) := by
    refine hw_int.mono' (hw_c.measurable.mul hind_m).aestronglyMeasurable
      (Eventually.of_forall fun u_in ↦ ?_)
    have hw0 : 0 ≤ iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω) :=
      (iterTrajBoltzmann_pos G hs aSeq β₀ Nc m V _).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
    by_cases hu : patchTraj P u_in ω ∈ E
    · have h0 : (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω) = 0 :=
        Set.indicator_of_notMem (fun hc : patchTraj P u_in ω ∈ Eᶜ ↦ hc hu) _
      rw [h0, abs_zero, mul_zero]; exact hw0
    · have h1 : (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω) = 1 :=
        Set.indicator_of_mem hu _
      rw [h1, abs_one, mul_one]
  have hexp_pt : ∀ ω' : TrajLink4D Nc m → G,
      Real.exp (a * |d_j ω'|) ≤
        Real.exp (a * ε_sh) +
          Real.exp (a * ε_sh) * (Real.exp (2 * a * B) - 1) *
            (Eᶜ.indicator fun _ ↦ (1 : ℝ)) ω' := by
    intro ω'
    have h1 := mul_le_mul_of_nonneg_left (hpt ω') ha
    have h2 := Real.exp_le_exp.mpr h1
    by_cases hω' : ω' ∈ E
    · have h0 : (Eᶜ.indicator fun _ ↦ (1 : ℝ)) ω' = 0 :=
        Set.indicator_of_notMem (fun hc : ω' ∈ Eᶜ ↦ hc hω') _
      rw [h0, mul_zero, add_zero] at h2 ⊢
      exact h2
    · have h1_ind : (Eᶜ.indicator fun _ ↦ (1 : ℝ)) ω' = 1 :=
        Set.indicator_of_mem hω' _
      rw [h1_ind, mul_one] at h2 ⊢
      have hadd : a * (ε_sh + 2 * B) = a * ε_sh + 2 * a * B := by ring
      rw [hadd, Real.exp_add] at h2
      linarith
  have hexp_c : Continuous (fun ω' : TrajLink4D Nc m → G ↦ Real.exp (a * |d_j ω'|)) :=
    Real.continuous_exp.comp (continuous_const.mul hd_c.abs)
  have hint_lhs : Integrable (fun u_in : Subtype P → G ↦
      iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω) *
        Real.exp (a * |d_j (patchTraj P u_in ω)|)) (trajSetHaar G Nc m P) :=
    (hw_c.mul (hexp_c.comp hp_c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set c₀ := Real.exp (a * ε_sh)
  set c₁ := Real.exp (a * ε_sh) * (Real.exp (2 * a * B) - 1)
  have hint_rhs : Integrable (fun u_in : Subtype P → G ↦
      c₀ * iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω) +
        c₁ * (iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω) *
          (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω))) (trajSetHaar G Nc m P) :=
    (hw_int.const_mul c₀).add (hi_ind.const_mul c₁)
  have hnum :
      (∫ u_in : Subtype P → G,
          iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω) *
            Real.exp (a * |d_j (patchTraj P u_in ω)|) ∂(trajSetHaar G Nc m P)) ≤
        c₀ * trajCondPartition G s aSeq β₀ Nc m P V ω +
          c₁ * (∫ u_in : Subtype P → G,
            iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω) *
              (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω)
            ∂(trajSetHaar G Nc m P)) := by
    calc (∫ u_in : Subtype P → G,
            iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω) *
              Real.exp (a * |d_j (patchTraj P u_in ω)|) ∂(trajSetHaar G Nc m P))
        ≤ ∫ u_in : Subtype P → G,
            (c₀ * iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω) +
              c₁ * (iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω) *
                (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω)))
            ∂(trajSetHaar G Nc m P) := by
          refine integral_mono hint_lhs hint_rhs fun u_in ↦ ?_
          have hw0 : 0 ≤ iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω) :=
            (iterTrajBoltzmann_pos G hs aSeq β₀ Nc m V _).le
          have hm := mul_le_mul_of_nonneg_left (hexp_pt (patchTraj P u_in ω)) hw0
          dsimp only [c₀, c₁] at hm ⊢
          linarith
      _ = c₀ * trajCondPartition G s aSeq β₀ Nc m P V ω +
            c₁ * (∫ u_in : Subtype P → G,
              iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω) *
                (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω)
              ∂(trajSetHaar G Nc m P)) := by
          rw [integral_add (hw_int.const_mul c₀) (hi_ind.const_mul c₁),
            integral_const_mul, integral_const_mul]
          rfl
  have _hB_used : 0 ≤ 2 * a * B := mul_nonneg (mul_nonneg zero_le_two ha) hB
  unfold trajCondExpect
  calc (∫ u_in : Subtype P → G,
          iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω) *
            Real.exp (a * |d_j (patchTraj P u_in ω)|) ∂(trajSetHaar G Nc m P)) /
        trajCondPartition G s aSeq β₀ Nc m P V ω
      ≤ (c₀ * trajCondPartition G s aSeq β₀ Nc m P V ω +
          c₁ * (∫ u_in : Subtype P → G,
            iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω) *
              (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω)
            ∂(trajSetHaar G Nc m P))) /
        trajCondPartition G s aSeq β₀ Nc m P V ω :=
        div_le_div_of_nonneg_right hnum hZ.le
    _ = Real.exp (a * ε_sh) *
          (1 + (Real.exp (2 * a * B) - 1) *
            ((∫ u_in : Subtype P → G,
                iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω) *
                  (Eᶜ.indicator fun _ ↦ (1 : ℝ)) (patchTraj P u_in ω)
                ∂(trajSetHaar G Nc m P)) /
              trajCondPartition G s aSeq β₀ Nc m P V ω)) := by
        rw [add_div, mul_div_cancel_right₀ c₀ hZ.ne', mul_div_assoc]
        dsimp only [c₀, c₁]
        ring

/-- **`DWSP2b` (`trajCondExpect_signed_exp_le_step_of_roughProb`).**
    Converts `|d_j| ≤ ε_sh + 2 * B * 1_{Eᶜ}` and `(exp (2 * a * B) - 1) * P(Eᶜ) ≤ a * ε_rough`
    into both `+a` and `-a` `trajCondExpect` bounds `≤ exp (a * (ε_sh + ε_rough))` in the exact
    shape consumed by `WalshRungTermsUVWindowHyp`. -/
theorem trajCondExpect_signed_exp_le_step_of_roughProb
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (m : ℕ)
    (P : TrajLink4D Nc m → Prop) [DecidablePred P]
    {d_j : (TrajLink4D Nc m → G) → ℝ} (hd_c : Continuous d_j)
    {a ε_sh ε_rough B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    {E : Set (TrajLink4D Nc m → G)} (hE : MeasurableSet E)
    (hpt : ∀ ω', |d_j ω'| ≤ ε_sh + 2 * B * (Eᶜ.indicator fun _ ↦ (1 : ℝ)) ω')
    (V : Link4D Nc → G) (ω : TrajLink4D Nc m → G)
    (hprob : (Real.exp (2 * a * B) - 1) *
        trajCondExpect G s aSeq β₀ Nc m P (Eᶜ.indicator fun _ ↦ (1 : ℝ)) V ω ≤
      a * ε_rough) :
    trajCondExpect G s aSeq β₀ Nc m P (fun ω' ↦ Real.exp (a * d_j ω')) V ω ≤
      Real.exp (a * (ε_sh + ε_rough)) ∧
    trajCondExpect G s aSeq β₀ Nc m P (fun ω' ↦ Real.exp (-a * d_j ω')) V ω ≤
      Real.exp (a * (ε_sh + ε_rough)) := by
  have : IsProbabilityMeasure (trajSetHaar G Nc m P) := by
    unfold trajSetHaar; infer_instance
  have hZ : 0 < trajCondPartition G s aSeq β₀ Nc m P V ω :=
    trajCondPartition_pos G hs aSeq β₀ Nc m P V ω
  have hp_c : Continuous (fun u_in : Subtype P → G ↦ patchTraj P u_in ω) :=
    (continuous_patchTraj_pair G P).comp
      ((continuous_const : Continuous fun _ : Subtype P → G ↦ ω).prodMk continuous_id)
  have hw_c : Continuous (fun u_in : Subtype P → G ↦
      iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω)) :=
    (continuous_iterTrajBoltzmann G hs aSeq β₀ Nc m V).comp hp_c
  have habs_bound :
      trajCondExpect G s aSeq β₀ Nc m P (fun ω' ↦ Real.exp (a * |d_j ω'|)) V ω ≤
        Real.exp (a * (ε_sh + ε_rough)) := by
    have h1 := trajCondExpect_exp_abs_le_of_shield_and_event G hs aSeq β₀ Nc m P hd_c ha hB
      hE hpt V ω
    have h2 : 1 + (Real.exp (2 * a * B) - 1) *
          trajCondExpect G s aSeq β₀ Nc m P (Eᶜ.indicator fun _ ↦ (1 : ℝ)) V ω ≤
        Real.exp (a * ε_rough) := by
      linarith [hprob, Real.add_one_le_exp (a * ε_rough)]
    calc trajCondExpect G s aSeq β₀ Nc m P (fun ω' ↦ Real.exp (a * |d_j ω'|)) V ω
        ≤ Real.exp (a * ε_sh) *
            (1 + (Real.exp (2 * a * B) - 1) *
              trajCondExpect G s aSeq β₀ Nc m P (Eᶜ.indicator fun _ ↦ (1 : ℝ)) V ω) := h1
      _ ≤ Real.exp (a * ε_sh) * Real.exp (a * ε_rough) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (a * (ε_sh + ε_rough)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hmono_sign : ∀ sgn : ℝ, |sgn| ≤ 1 →
      trajCondExpect G s aSeq β₀ Nc m P (fun ω' ↦ Real.exp ((sgn * a) * d_j ω')) V ω ≤
        trajCondExpect G s aSeq β₀ Nc m P (fun ω' ↦ Real.exp (a * |d_j ω'|)) V ω := by
    intro sgn hsgn
    unfold trajCondExpect
    refine div_le_div_of_nonneg_right ?_ hZ.le
    have hc1 : Continuous (fun u_in : Subtype P → G ↦
        iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω) *
          Real.exp ((sgn * a) * d_j (patchTraj P u_in ω))) :=
      hw_c.mul ((Real.continuous_exp.comp (continuous_const.mul hd_c)).comp hp_c)
    have hc2 : Continuous (fun u_in : Subtype P → G ↦
        iterTrajBoltzmann G s aSeq β₀ Nc m V (patchTraj P u_in ω) *
          Real.exp (a * |d_j (patchTraj P u_in ω)|)) :=
      hw_c.mul ((Real.continuous_exp.comp (continuous_const.mul hd_c.abs)).comp hp_c)
    refine integral_mono
      (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun u_in ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (iterTrajBoltzmann_pos G hs aSeq β₀ Nc m V _).le
    have hle1 : (sgn * a) * d_j (patchTraj P u_in ω) ≤
        |(sgn * a) * d_j (patchTraj P u_in ω)| := le_abs_self _
    rw [abs_mul, abs_mul, abs_of_nonneg ha] at hle1
    calc (sgn * a) * d_j (patchTraj P u_in ω)
        ≤ (|sgn| * a) * |d_j (patchTraj P u_in ω)| := hle1
      _ ≤ (1 * a) * |d_j (patchTraj P u_in ω)| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsgn ha) (abs_nonneg _)
      _ = a * |d_j (patchTraj P u_in ω)| := by ring
  refine ⟨?_, ?_⟩
  · have hpos := hmono_sign 1 (by norm_num)
    rw [one_mul] at hpos
    exact hpos.trans habs_bound
  · have hneg := hmono_sign (-1) (by norm_num)
    have hrw : (-1 : ℝ) * a = -a := by ring
    rw [hrw] at hneg
    exact hneg.trans habs_bound

/-- **`DWSP2c` (`foil_roughProb_breaks_exp_target`).**
    Foil 2A (`PoC-2`): if a rough-collar probability `p_foil` is not exponentially small compared
    to `exp (2 * a * B)` (`exp (a * ε_target) < p_foil * exp (a * (ε_sh + 2 * B))`), the two-level
    exponential moment strictly exceeds the step budget `exp (a * (ε_sh + ε_target))`. -/
theorem foil_roughProb_breaks_exp_target
    {a ε_sh ε_target B p_foil : ℝ}
    (hp_le1 : p_foil ≤ 1)
    (hfoil : Real.exp (a * ε_target) < p_foil * Real.exp (2 * a * B)) :
    Real.exp (a * (ε_sh + ε_target)) <
      (1 - p_foil) * Real.exp (a * ε_sh) + p_foil * Real.exp (a * (ε_sh + 2 * B)) := by
  have h1 : 0 ≤ (1 - p_foil) * Real.exp (a * ε_sh) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  have h2 : Real.exp (a * (ε_sh + ε_target)) =
      Real.exp (a * ε_sh) * Real.exp (a * ε_target) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : p_foil * Real.exp (a * (ε_sh + 2 * B)) =
      Real.exp (a * ε_sh) * (p_foil * Real.exp (2 * a * B)) := by
    have he : Real.exp (a * (ε_sh + 2 * B)) =
        Real.exp (a * ε_sh) * Real.exp (2 * a * B) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]; ring
  have hlt : Real.exp (a * ε_sh) * Real.exp (a * ε_target) <
      Real.exp (a * ε_sh) * (p_foil * Real.exp (2 * a * B)) :=
    mul_lt_mul_of_pos_left hfoil (Real.exp_pos _)
  linarith [h1, h2, h3, hlt]

/-! ## Section 3 (`DWSP3`): Unified Dyadic-`S1` + Walsh-`S3'` Master Finish-Line Welds -/

private lemma faithful_ballCondExpect_sub_fieldMean_le_two_dwsp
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

/-- **`DWSP3a` (`uvWindow_mgf_and_compl_of_walshRungTerms_public`).**
    Public export deriving both the short-distance annulus exponential-moment ceiling and the
    exponential complement tail on `softGoodExteriorEvent` from `WalshRungTermsUVWindowHyp`. -/
theorem uvWindow_mgf_and_compl_of_walshRungTerms_public
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ)
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop)
    (hwalsh : WalshRungTermsUVWindowHyp F_sc ℓ_conf M₁ K β_sc) :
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
  obtain ⟨C_ann₀, C_step, ρ_pad, δ_uv, ε₀, R_small, M_base, hC₀, hC_small, hC, hρ0, hρ32,
    huv_pos, huv_le1, hε₀, hev⟩ := hwalsh
  have hs : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hC_pos : 0 < C_ann₀ := lt_of_lt_of_le zero_lt_one hC₀
  let M₁_pyr : ℝ := Real.exp (C_step * ((2 * M_base + 3 : ℕ) : ℝ) ^ 4 / (F_sc.c_R * C_ann₀))
  have hM_nn : 0 ≤ M₁_pyr := (Real.exp_pos _).le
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
      obtain ⟨M_c, r, R', hMc_nz, aSeq, hsc, Q, hQdec, d, hρ_lo, hρ_hi, hRp, hQ, hd_cont, hd_off,
        hχ_off, htel, hstep_pos, hstep_neg⟩ := hm R hgt huv
      have : NeZero M_c := hMc_nz
      let _instQ : ∀ k, DecidablePred (Q k) := hQdec
      obtain ⟨hχ_c, hχ_bd, hχ_ext, _, _⟩ := bottleneckSpanBump4D_laws F_sc hε₀ N_m R
      exact (anySite_multiRung_pyramid_origin_annulusCondCentred_mgf G_sc hs aSeq (β_sc m)
        (M_base := M_base) hsc hR1 hρ_lo hρ_hi hRp (walshSite M_c (r + 1))
        (fun z ↦ continuous_plaqCubeCellField hs z)
        (fun x u U ↦ plaqCubeCellField_shift F_sc.wilsonPlaq x u U)
        hcR_pos hC_pos hC hρ0 hρ32
        (fun U ↦ faithful_ballCondExpect_sub_fieldMean_le_two_dwsp F_sc (β_sc m) R 0 U)
        hχ_c (fun U ↦ (hχ_bd U).1) (fun U ↦ (hχ_bd U).2) hχ_ext
        Q hQ d hd_cont hd_off hχ_off htel hstep_pos hstep_neg).1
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

/-- **`DWSP3b` (`clayComplete4D_of_lastCold_twoLoopLaw_and_walshRungTerms`).**
    Public master weld from two-loop asymptotic scaling of `dyadicLastColdSchedule` together with
    `WalshRungTermsAlongReadSchedulesHyp` and `S4` to `S7` into all four Clay-complete 4D
    structures. -/
theorem clayComplete4D_of_lastCold_twoLoopLaw_and_walshRungTerms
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
      WalshRungTermsAlongReadSchedulesHyp L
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
      uvWindow_mgf_and_compl_of_walshRungTerms_public F_sc K hβ_top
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

/-- **`DWSP3c` (`clayComplete4D_of_dyadicLadderEndpoints_anchor_and_walshRungTerms`).**
    Unified dyadic-`S1` + Walsh-`S3'` finish-line weld (closing Root 1013's grade-note gap):
    inhabits all four Clay-complete 4D structures from `DyadicLadderEndpointBoundsAboveHyp`
    (asking `S1` exclusively on `2 ^ m * M₀` at `m ≥ r_min`), one dyadic anchor `m_anchor` (`S2`),
    `WalshRungTermsAlongReadSchedulesHyp` (`S3'` at `walshSite`), and `S4` to `S7`. -/
theorem clayComplete4D_of_dyadicLadderEndpoints_anchor_and_walshRungTerms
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
      WalshRungTermsAlongReadSchedulesHyp L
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
  exact clayComplete4D_of_lastCold_twoLoopLaw_and_walshRungTerms L hfaith hℓ
    htend_lc hΛ_pos hhasymp hwalsh hUrsHyp hmidHyp hmatchHyp hfb3B_tl hfb3B_lc

/-- **`DWSP3d` (`clayComplete4D_of_dyadicLadderEndpoints_strictColdBox_and_walshRungTerms`).**
    Variant taking any one box `N₁ > 0` strictly above `uvTwoLoopEntranceThreshold` (`S2` with
    `M₀ ≥ 13728`) together with `DyadicLadderEndpointBoundsAboveHyp` (`S1` on `2 ^ m * M₀` only,
    never calling `hend` on non-dyadic sides) and `WalshRungTermsAlongReadSchedulesHyp` (`S3'`). -/
theorem clayComplete4D_of_dyadicLadderEndpoints_strictColdBox_and_walshRungTerms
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
      WalshRungTermsAlongReadSchedulesHyp L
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
  exact clayComplete4D_of_dyadicLadderEndpoints_anchor_and_walshRungTerms L hfaith hℓ
    hm_anchor hend_dyad hwalsh hUrsHyp hmidHyp hmatchHyp hfb3B_tl hfb3B_lc

end

end Aperanton.DyadicWalshFinishLineAndShieldedRungPickupConsumer4D
