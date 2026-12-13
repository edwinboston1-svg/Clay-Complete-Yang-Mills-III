/-
  Aperanton.FinishLineFromEndpointBoundsAndOneColdBox4D
  The finish line with its first statement in the endpoint form. From the two-loop law of
  the last cold schedule (its divergence and its two-loop asymptotics), the two ladder bounds
  of root 965 and the named statements along the read schedules, the four finish-line
  structures. From one cold box at the entrance threshold and the two endpoint bounds on the
  swap defect of the doubled box, that law; so the finish line from the endpoint bounds, the
  one cold box, the rung terms and the named statements. The one-loop constant of a mixture
  of two quadratic forms on one mode is strictly concave in the mixing weight.
-/
import Aperanton.FinishLineFromRungTermsOfThePyramid4D
import Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D

/-!
# The finish line from the endpoint bounds and one cold box

## What it binds

Wilson's expectation `ymExpect4D` on the cubes of the two-loop torus tower along the read
schedules of root 961 (`ColdReadSchedule`), the swap defect `swapDefect4D` with the last cold
coupling `lastColdOf` and the last cold schedule `dyadicLastColdSchedule`, the entrance
threshold of the two-loop range `uvTwoLoopEntranceThreshold` and the two-loop increment
`caswellJonesDyadicIncrement`, root 965's two ladder bounds, root 967's rung terms
`RungTermsAlongReadSchedulesHyp`, the four finish-line structures `GroundedYangMills4D`,
`ClayCompleteYangMills4D`, `ClayCompleteFaithfulYangMills4D`,
`ClayCompleteCorrelatorYangMills4D`.

## What the module proves

* `FEB1` (`log_mixture_gt_of_ne`). THE BED OF THE TILT FORM, ONE MODE. For `a, b > 0` with
  `a ≠ b` and `0 < t < 1`: `(1 - t) log a + t log b < log ((1 - t) a + t b)`. The one-loop
  constant `-(1/2) log` of the mixture of two quadratic forms on one mode is strictly below
  the mixture of the two constants: along the tilt between two different forms the
  correction `c(t) - t c(1) - (1 - t) c(0)` is not zero at any interior tilt.
* `FEB2` (`clayCompleteFourStructures_of_lastCold_twoLoopLaw_and_hpyr_large`). THE FINISH
  LINE FROM THE TWO-LOOP LAW OF THE LAST COLD SCHEDULE. For a simply connected compact
  connected simple Lie group with a faithful carrier: FROM the divergence of the last cold
  schedule of the base `M₀`, its two-loop asymptotics at a scale `Λ > 0`, the two ladder
  bounds `hpyr_large` of root 965 along every read schedule, S4, S5, S6 along every read
  schedule and S7 as root 961 asks it: the four finish-line structures. The first and the
  second statement of the finish line enter this theorem through the law alone.
* `FEB3` (`clayComplete4D_of_endpointBounds_oneColdBox_rungTerms_and_named_statements`). THE
  WELD ON THE ENDPOINT FORM. For such a group and a base `M₀ ≥ 13728`: FROM one box `N₁ > 0`
  whose last cold coupling is at or above the entrance threshold (S2 in root 958's form),
  the two endpoint bounds at every box whose last cold coupling `b` is at or above the
  threshold (the doubled box is cold at `b + Δ₂(b) - C_rem / b²` and is not cold above
  `b + Δ₂(b) + C_rem / b²`: S1 in the endpoint form), S3′, S4, S5, S6 along every read
  schedule and S7: the four finish-line structures.

## How it meets the other roots

It is Task B0 of the plan of the seven statements. Root 961's weld and root 967's weld take
S1 in its tilt form (`UVColdTiltTwoLoopSandwichAboveHyp`) with the three anchor inequalities.
Root 958 gives (UNB), the divergence of the last cold schedule and the step row from one
cold box and the endpoint bounds, by the two-stage endpoint weld; that weld also gives the
two-loop asymptotics. `FEB2` is root 966's route (the master weld on root 965's family of
good events, root 883's correlator weld) entered at the two-loop law; `FEB3` is `FEB2` with
the law from the endpoint bounds and `hpyr_large` from the rung terms (root 967). The count
read from root 961 stays seven; its first statement is carried in the endpoint form.

## Its strength

`FEB1` has no hypothesis beyond the ones it names. `FEB2` takes the law, `hpyr_large`, S4,
S5, S6, S7; `FEB3` takes the one cold box, the endpoint bounds, S3′, S4, S5, S6, S7; no
statement of the module derives one of them.

## The domain of the theorems

`FEB1`: positive reals. `FEB2`, `FEB3`: simply connected compact connected simple Lie groups
whose carrier is faithful, `ℓ_conf > 0`; base side `M₀ ≠ 0` for `FEB2` and `M₀ ≥ 13728` for
`FEB3`.
-/

set_option autoImplicit false

namespace Aperanton.FinishLineFromEndpointBoundsAndOneColdBox4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CrossingFormsPrimitiveLayer3BCorrelatorClayWeld4D
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.UnboundedCold Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.UVPlanarSquareGoodEventUrsellFloor4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D
open Aperanton.UVLogSubgridTwoLoopTwoPointMatch4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.UVScoreboardSeamFastCoolAndTwoLoopRung4D
open Aperanton.FinishLineFourStructuresFromStatementsAlongReadSchedules4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D
open Aperanton.ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D
open Aperanton.OneRungWideSliceMeanNearReferencePickupWithRingWeight4D
open Aperanton.OneRungConnectedBadPocketSumFromClosedPocketWeights4D
open Aperanton.GoodRemainderPocketWeightAndConnectedBadPocketBound4D
open Aperanton.PocketGoodRemainderFromMeanOfLeastGluingCost4D
open Aperanton.PocketMeanLeastGluingCostFromMeanLinkDistance4D
open Aperanton.PocketMeanLeastGluingCostFromPerLinkMeanDistance4D
open Aperanton.OneRungConnectedBadPocketBoundFromPocketsOfOneSize4D
open Aperanton.CurvedTrilinearSmoothPatchAndPointwiseRatioCarry4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.RegionalChartTwoLoopStepCoefficientAndLocalEquipartition4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.DyadicRadixFourStructuresPyramidWeldAndFixedEtaPocket4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.FinishLineFromRungTermsOfThePyramid4D
open Aperanton.SwapDefectEnlargement Aperanton.Klitys
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.ColdGainWindowFormAndForwardStepJoin4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.CompactWindowColdGainFromOneColdBoxAboveTheWindow4D

noncomputable section

/-! ## Section 1 (`FEB1`). The bed of the tilt form on one mode -/

/-- **`FEB1` (`log_mixture_gt_of_ne`).** For `a, b > 0` with `a ≠ b` and `0 < t < 1` the
    logarithm of the mixture is strictly above the mixture of the logarithms. -/
theorem log_mixture_gt_of_ne {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) * Real.log a + t * Real.log b < Real.log ((1 - t) * a + t * b) := by
  have h := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb) hab
    (sub_pos.mpr ht1) ht0 (by ring)
  simpa only [smul_eq_mul] using h

/-! ## Section 2 (`FEB2`). The finish line from the two-loop law of the last cold schedule -/

/-- **`FEB2` (`clayCompleteFourStructures_of_lastCold_twoLoopLaw_and_hpyr_large`).** THE
    FINISH LINE FROM THE TWO-LOOP LAW OF THE LAST COLD SCHEDULE: FROM its divergence, its
    two-loop asymptotics at a scale `Λ > 0`, root 965's two ladder bounds along every read
    schedule, S4, S5, S6 along every read schedule and S7 as root 961 asks it: the four
    finish-line structures. -/
theorem clayCompleteFourStructures_of_lastCold_twoLoopLaw_and_hpyr_large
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
    (hpyr_large : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop →
      ColdReadSchedule L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M₀ M₁ β_sc →
      let F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith
      ∃ (C_ann₀ M₁_pyr δ_uv ε₀ : ℝ) (R_small : ℕ),
        1 ≤ C_ann₀ ∧ 2 * (R_small : ℝ) ^ 4 / F_sc.c_R ≤ C_ann₀ ∧
        0 ≤ M₁_pyr ∧ 0 < δ_uv ∧ δ_uv ≤ 1 ∧ 0 < ε₀ ∧
        ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
          R_small < R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
          let N_m := twoLoopTorusSide M₁ K m
          let a := (F_sc.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
          let χ := bottleneckSpanBump4D F_sc ε₀ N_m R
          haveI : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
          ∃ (M_c r R' : ℕ) (_ : NeZero M_c) (aSeq : ℕ → ℝ)
            (h : scaleBox4D (r + 1) (cube4 M_c) = cube4 N_m),
            2 ^ (r + 1) * (R' + 1) ≤ R + 1 ∧
            iterTowerExpect4D G F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
              (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
                Real.exp (a * (pyrCondExpect G F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
                  (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
                  (towerBotConfig (r + 1) tr)
                  (towerToTrajHomeomorph G (cube4 M_c) (r + 1) tr).2 -
                    fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
                      (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr ∧
            iterTowerExpect4D G F_sc.wilsonPlaq aSeq (β_sc m) (cube4 M_c) (r + 1)
              (fun tr ↦ χ (castCfg h (towerTopConfig (r + 1) tr)) *
                Real.exp (-a * (pyrCondExpect G F_sc.wilsonPlaq aSeq (β_sc m) M_c (r + 1) R' 0
                  (fun U ↦ plaqCubeCellField F_sc.wilsonPlaq 0 (castCfg h U))
                  (towerBotConfig (r + 1) tr)
                  (towerToTrajHomeomorph G (cube4 M_c) (r + 1) tr).2 -
                    fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
                      (plaqCubeCellField F_sc.wilsonPlaq)))) ≤ M₁_pyr)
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
  have hbundle : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ),
      Tendsto K atTop atTop → Tendsto β_sc atTop atTop →
      ColdReadSchedule L F_sc M₀ M₁ β_sc →
      CoverUVWindowGoodEventTwoLoopLayer2AHyp L F_sc ℓ_conf M₁ K β_sc ∧
      CoverSubExpMGFLayer2AHyp L F_sc ℓ_conf M₁ K β_sc := by
    intro M₁ _ K β_sc hK_top hβ_top hread
    obtain ⟨C_ann₀, M₁_pyr, δ_uv, ε₀, R_small, hC₀, hC_sm, hM_nn, huv, huv1, hε₀, hpyr'⟩ :=
      hpyr_large (M₁ := M₁) K β_sc hK_top hread
    obtain ⟨C_lf_b, G_good, hClf_pos, h1_le_M, hG_meas, hmgf_good, hlf_good⟩ :=
      bct5_bottleneckBump_uvWindow_mgf_and_compl_of_largeRadius_pyramid F_sc
        (δ_uv := δ_uv) (ℓ_conf := ℓ_conf) hε₀ hC₀ hM_nn R_small hC_sm K hβ_top hpyr'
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
    exact ⟨⟨C_ann₀, Real.exp 1 * (2 * M₁_pyr + 1), C_lf_b, δ_uv, c_AF, Λ_YM, G_good, mdl₂, T₀,
        δ4, hC₀, h1_le_M, huv, huv1, hc_AF, hΛ, hδ4, hG_meas, hmgf_good,
        by filter_upwards [hlf_good] with m hm R hR1 _; exact hm R hR1,
        hmid, hcont, hmdl_eq, hmatch, hUrs⟩,
      ⟨C_ann₀, Real.exp 1 * (2 * M₁_pyr + 1), C_lf_b, δ_uv, aSeq_af, s₁, G_good, T₀, δ4,
        hC₀, h1_le_M, hClf_pos.le, huv, huv1, hδ4, hG_meas,
        Or.inl hmgf_good,
        by filter_upwards [hlf_good] with m hm R hR1 _; exact hm R hR1,
        hmid, hcoarse_af, hUrs⟩⟩
  have hM₀ : 0 < M₀ := NeZero.pos M₀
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

/-! ## Section 3 (`FEB3`). The weld on the endpoint form -/

/-- **`FEB3`
    (`clayComplete4D_of_endpointBounds_oneColdBox_rungTerms_and_named_statements`).** THE WELD
    ON THE ENDPOINT FORM: FROM one box whose last cold coupling is at or above the entrance
    threshold, the two endpoint bounds at every such box, S3′, S4, S5, S6 along every read
    schedule and S7 as root 961 asks it: the four finish-line structures. -/
theorem clayComplete4D_of_endpointBounds_oneColdBox_rungTerms_and_named_statements
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀] (hM₀_ge : 13728 ≤ M₀)
    {C_rem : ℝ} {N₁ : ℕ} (hN₁ : 0 < N₁)
    (hbox :
      uvTwoLoopEntranceThreshold (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L.repDim
        C_rem ≤ lastColdOf G L N₁)
    (hend : ∀ (N : ℕ) [NeZero N],
      uvTwoLoopEntranceThreshold (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) L.repDim
        C_rem ≤ lastColdOf G L N →
      let b := lastColdOf G L N
      let Δ₂ := caswellJonesDyadicIncrement (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b
      swapDefect4D G L.carrier.wilsonPlaq (b + Δ₂ - C_rem / b ^ (2 : ℕ)) (2 * N) ≤ 1 / 80 ∧
      ∀ β' : ℝ, b + Δ₂ + C_rem / b ^ (2 : ℕ) < β' →
        1 / 80 < swapDefect4D G L.carrier.wilsonPlaq β' (2 * N))
    (hrung :
      RungTermsAlongReadSchedulesHyp L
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
  obtain ⟨hlo, -⟩ := hend N₁ hbox
  have hgt := lastColdOf_double_gt_entrance_of_endpoint_lower L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hN₁ hbox hlo
  have hcross := compactWindowColdGain_dobrushin_uvEntrance_of_lastColdOf_gt L
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) C_rem (N := 2 * N₁) (by omega) hgt
  obtain ⟨_, htend_lc, _, ⟨Λ, ⟨hΛ_pos, hhasymp⟩, _⟩, _⟩ :=
    simplyConnected_twoStage_endpoint_unboundedCold_hasymp_and_clayComplete4D L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl rfl hℓ hM₀_ge hcross hend
  unfold RungTermsAlongReadSchedulesHyp at hrung
  refine clayCompleteFourStructures_of_lastCold_twoLoopLaw_and_hpyr_large L hfaith hℓ
    htend_lc hΛ_pos hhasymp ?_ hUrsHyp hmidHyp hmatchHyp hfb3B_tl hfb3B_lc
  intro M₁ _ K β_sc hK_top hread
  exact largeRadius_pyramid_bounds_of_rungTerms _ (hrung (M₁ := M₁) K β_sc hK_top hread)

end

end Aperanton.FinishLineFromEndpointBoundsAndOneColdBox4D
