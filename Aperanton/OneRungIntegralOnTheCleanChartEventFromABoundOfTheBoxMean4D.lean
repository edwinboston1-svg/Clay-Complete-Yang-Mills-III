/-
  Aperanton.OneRungIntegralOnTheCleanChartEventFromABoundOfTheBoxMean4D
  A bound of the box mean of a pickup in the chart of a region, at every clean exterior, is a
  bound of its one-rung integral on the chart event with a clean buffer.
-/
import Aperanton.SecondMomentOfATwoBlockPickupAtEveryOutsideWithPockets4D

set_option linter.style.header false

/-!
# The one-rung integral on the clean chart event from a bound of the box mean

## What it binds

The one-rung integral over a slice (`stepSetIntegral`), the chart event of a region
(`regNonTreeChartEvent4D`), the regional integral in the tree gauge at a fixed exterior
(`regTreeGaugeIntegral`) with its box form on the chart event
(`regTreeGauge_chartEvent_numerator_eq`), the bilinear buffer step
(`regTreeGaugeIntegral_bilinear_buffer`), and the box mean under the chart density of the region
(`regStapledChartNegLogDensity`).

## What it proves

* `regChartEvent_stepSetIntegral_le_of_boxMean_le`: THE PASSAGE FROM THE BOX TO THE ONE-RUNG
  INTEGRAL. Let `Λ` be a region, `Λ_buf` a buffer disjoint from it, `Λ_rest` a further region
  disjoint from both, `K` a measurable set of buffer values, and `Θ` a continuous bounded pickup
  that is unchanged by the gauge moves trivial on the coarse sites. If at every buffer value of
  `K` and every exterior the box mean of `Θ`, read on the chart field of `Λ`, is at most `M`,
  then the one-rung integral over the slice of `Λ ∪ Λ_buf ∪ Λ_rest` of `Θ` on the chart event
  of `Λ` with the buffer in `K` is at most `M` times the one-rung integral of that event.
* `abs_regChartEvent_stepSetIntegral_le_of_boxMean_le`: the two-sided form, from the bound of
  the box means of `Θ` and of `-Θ`.

## How it meets the other roots

Root 922 (the centred mean on the fat ball) and root 1190 (the second moment on the clean ball)
each carry this passage inside their proofs, for one pickup of one shape. Here it is one
statement for every region and every pickup: the proof uses the pickup only through its
continuity, its bound and its gauge invariance, and the region only through the box form of
its tree-gauge integral on the chart event. The two-sided form is what a product of two centred
pickups needs.

## Its strength

The hypothesis is a bound of a box mean at each exterior whose buffer value lies in `K`; the
statement does not say when that bound holds. Nothing is asked of the set `K` beyond its
measurability, and nothing of the shape of the regions beyond their disjointness.

## The domain of the theorems

`L` a compact connected simple Lie group with its carrier, `Nf = 2 Nc`, `a` the sharpness of the
kernel, `β` the coupling, `r_sf` the radius of the chart box with
`√(blockFibreLieDim L) r_sf` below the radius of the Haar chart.
-/

set_option autoImplicit false

namespace Aperanton.OneRungIntegralOnTheCleanChartEventFromABoundOfTheBoxMean4D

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

noncomputable section

/-! ## Section 1 (`LFT1`). The passage from the box to the one-rung integral -/

/-- **`LFT1` (`regChartEvent_stepSetIntegral_le_of_boxMean_le`).** THE PASSAGE FROM THE BOX TO
    THE ONE-RUNG INTEGRAL. If at every buffer value of `K` and every exterior the box mean of
    the pickup `Θ`, read on the chart field of the region `Λ`, is at most `M`, then the one-rung
    integral of `Θ` on the chart event of `Λ` with the buffer in `K` is at most `M` times the
    one-rung integral of that event. -/
theorem regChartEvent_stepSetIntegral_le_of_boxMean_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ Λ_buf Λ_rest : Finset (Site4D Nc))
    {a β r_sf BΘ M : ℝ}
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    (K : Set (NonTreeIn4D Nc Nf hNf Λ_buf → G))
    (Vc : Link4D Nc → G)
    (Θ_in : (Link4D Nf → carrierRange L) → ℝ)
    (hdisj : Disjoint Λ Λ_buf) (hK_m : MeasurableSet K)
    (hrsf_pos : 0 < r_sf)
    (hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hΘ_c : Continuous Θ_in)
    (hΘ_bd : ∀ U_H : Link4D Nf → carrierRange L, |Θ_in U_H| ≤ BΘ)
    (hM : 0 ≤ M)
    (hdisj2 : Disjoint (Λ ∪ Λ_buf) Λ_rest)
    (hΘ_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G,
        Θ_in (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
          Θ_in (fun e ↦ carrierOnto L (U e)))
    (hbox : ∀ b ∈ K, ∀ V : NonTreeOut4D Nc Nf hNf (Λ ∪ Λ_buf) → G,
      boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ (regGlueOut hNf Λ Λ_buf b V) Vc)
          (fun x_Λ ↦ Θ_in (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L
              (patchNonTree hNf Λ W_bg_Λ (regGlueOut hNf Λ Λ_buf b V)))
            (embedRegChartVec L hNf Λ x_Λ))) ≤ M)
    (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf ((Λ ∪ Λ_buf) ∪ Λ_rest))
        (fun U' ↦
          (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator
              (fun U'' ↦ Θ_in (fun ef ↦ carrierOnto L (U'' ef))) U' *
            K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * (1 : ℝ))
        Vc U ≤
      M * stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf ((Λ ∪ Λ_buf) ∪ Λ_rest))
        (fun U' ↦
          (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ)) U' *
            K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * (1 : ℝ))
        Vc U := by
  have hlt : -r_sf < r_sf := by linarith
  obtain ⟨hGreg_m, _, hZbox_props, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf Λ a β W_bg_Λ
      hrsf_pos hr_lt_chart
  have hΦ_c : ∀ W : NonTreeOut4D Nc Nf hNf Λ → G,
      Continuous (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W Vc) :=
    fun W ↦ (hZbox_props W Vc).2
  have hc_pos : 0 < (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
      Fintype.card (NonTreeIn4D Nc Nf hNf Λ) :=
    pow_pos (haarChartConst_pos (carrierRange L) (isClosed_carrierRange L)) _
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    L.carrier.wilsonPlaq_conj
  have hB0 : 0 ≤ BΘ := (abs_nonneg _).trans (hΘ_bd (fun _ ↦ 1))
  let fθ : (Link4D Nf → G) → ℝ :=
    (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator
      (fun U' ↦ Θ_in (fun ef ↦ carrierOnto L (U' ef)))
  let fM : (Link4D Nf → G) → ℝ :=
    (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator (fun _ ↦ M)
  let f1 : (Link4D Nf → G) → ℝ :=
    (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ))
  let G₁ : (Link4D Nf → G) → ℝ := fun U' ↦
    (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ)) U' *
      K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * (1 : ℝ)
  have hT1 : ∀ W : NonTreeOut4D Nc Nf hNf Λ → G,
      regTreeGaugeIntegral G hNf Λ L.carrier.wilsonPlaq a β f1 Vc W =
        (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
            Fintype.card (NonTreeIn4D Nc Nf hNf Λ) *
          boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
            (fun x_Λ ↦ Real.exp
              (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W Vc x_Λ)) :=
    fun W ↦ by
      have h := regTreeGauge_chartEvent_numerator_eq L hNf Λ a β W_bg_Λ
        hrsf_pos hr_lt_chart W Vc (Ψ := fun _ ↦ (1 : ℝ)) continuous_const
      have hfun : (fun x_Λ : Fin (regBlockFibreDim L hNf Λ) → ℝ ↦ (1 : ℝ) * Real.exp
            (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W Vc x_Λ)) =
          fun x_Λ ↦ Real.exp
            (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W Vc x_Λ) := by
        funext x_Λ; rw [one_mul]
      rwa [hfun] at h
  have hTM : ∀ W : NonTreeOut4D Nc Nf hNf Λ → G,
      regTreeGaugeIntegral G hNf Λ L.carrier.wilsonPlaq a β fM Vc W =
        M * regTreeGaugeIntegral G hNf Λ L.carrier.wilsonPlaq a β f1 Vc W :=
    fun W ↦ by
      have h : regTreeGaugeIntegral G hNf Λ L.carrier.wilsonPlaq a β fM Vc W =
          (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
              Fintype.card (NonTreeIn4D Nc Nf hNf Λ) *
            boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
              (fun x_Λ ↦ M * Real.exp
                (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W Vc x_Λ)) :=
        regTreeGauge_chartEvent_numerator_eq L hNf Λ a β W_bg_Λ hrsf_pos
          hr_lt_chart W Vc (Ψ := fun _ ↦ M) continuous_const
      rw [h, hT1 W, boxIterIntegral_const_mul_left (regBlockFibreDim L hNf Λ) (-r_sf)
        r_sf M
        (f := fun x_Λ ↦ Real.exp
          (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W Vc x_Λ))
        (Real.continuous_exp.comp (hΦ_c W).neg)]
      ring
  have hTθ : ∀ W : NonTreeOut4D Nc Nf hNf Λ → G,
      regTreeGaugeIntegral G hNf Λ L.carrier.wilsonPlaq a β fθ Vc W =
        (haarChartConst (carrierRange L) (isClosed_carrierRange L)) ^
            Fintype.card (NonTreeIn4D Nc Nf hNf Λ) *
          boxIterIntegral (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
            (fun x_Λ ↦
              Θ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W))
                (embedRegChartVec L hNf Λ x_Λ)) *
                Real.exp
                  (-regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W Vc x_Λ)) :=
    fun W ↦ regTreeGauge_chartEvent_numerator_eq L hNf Λ a β W_bg_Λ hrsf_pos
      hr_lt_chart W Vc (Ψ := Θ_in) hΘ_c
  have hT1_pos : ∀ W : NonTreeOut4D Nc Nf hNf Λ → G,
      0 < regTreeGaugeIntegral G hNf Λ L.carrier.wilsonPlaq a β f1 Vc W :=
    fun W ↦ by
      rw [hT1 W]
      exact mul_pos hc_pos (boxPartition_pos hlt (hΦ_c W))
  -- the inequality at one clean exterior
  have hball : ∀ b ∈ K, ∀ V : NonTreeOut4D Nc Nf hNf (Λ ∪ Λ_buf) → G,
      regTreeGaugeIntegral G hNf Λ L.carrier.wilsonPlaq a β fθ Vc
          (regGlueOut hNf Λ Λ_buf b V) ≤
        M * regTreeGaugeIntegral G hNf Λ L.carrier.wilsonPlaq a β f1 Vc
          (regGlueOut hNf Λ Λ_buf b V) := by
    intro b hb V
    have hE := hbox b hb V
    obtain ⟨W, hW⟩ : ∃ W : NonTreeOut4D Nc Nf hNf Λ → G,
        W = regGlueOut hNf Λ Λ_buf b V := ⟨_, rfl⟩
    rw [← hW] at hE ⊢
    unfold boxProbExpect at hE
    have hnum := (div_le_iff₀ (boxPartition_pos hlt (hΦ_c W))).mp hE
    rw [hTθ W, hT1 W]
    exact (mul_le_mul_of_nonneg_left hnum hc_pos.le).trans_eq (by ring)
  -- the integration over the buffer and over the rest
  have hΘU_c : Continuous (fun U' : Link4D Nf → G ↦
      Θ_in (fun ef ↦ carrierOnto L (U' ef))) :=
    hΘ_c.comp (continuous_pi fun ef ↦ (continuous_carrierOnto L).comp (continuous_apply ef))
  have hfθ_m : Measurable fθ := hΘU_c.measurable.indicator hGreg_m
  have hfM_m : Measurable fM := measurable_const.indicator hGreg_m
  have hf1_m : Measurable f1 := measurable_const.indicator hGreg_m
  have hκ_m : Measurable (fun U : Link4D Nf → G ↦
      K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)) :=
    (measurable_const.indicator hK_m).comp (continuous_bufferValuesOf G hNf Λ_buf).measurable
  have hind_b : ∀ (h : (Link4D Nf → G) → ℝ) (B : ℝ), 0 ≤ B → (∀ U, |h U| ≤ B) →
      ∀ U : Link4D Nf → G,
      |(regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator h U| ≤ B :=
    fun h B hB hh U ↦ by
      by_cases hU : U ∈ regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf
      · rw [Set.indicator_of_mem hU]; exact hh U
      · rw [Set.indicator_of_notMem hU, abs_zero]; exact hB
  have hfθ_b : ∀ U, |fθ U| ≤ BΘ := hind_b _ _ hB0 (fun U' ↦ hΘ_bd _)
  have hfM_b : ∀ U, |fM U| ≤ M := hind_b _ _ hM (fun _ ↦ le_of_eq (abs_of_nonneg hM))
  have hf1_b : ∀ U, |f1 U| ≤ 1 := hind_b _ 1 zero_le_one (fun _ ↦ le_of_eq abs_one)
  have hκ_b : ∀ U : Link4D Nf → G,
      |K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)| ≤ 1 := fun U ↦ by
    by_cases hU : bufferValuesOf hNf Λ_buf U ∈ K
    · rw [Set.indicator_of_mem hU, abs_one]
    · rw [Set.indicator_of_notMem hU, abs_zero]; exact zero_le_one
  have hκ0 : ∀ b : NonTreeIn4D Nc Nf hNf Λ_buf → G, 0 ≤ K.indicator (fun _ ↦ (1 : ℝ)) b :=
    fun b ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) b
  have hκ_eq : ∀ (W_B : NonTreeIn4D Nc Nf hNf Λ → G)
      (b : NonTreeIn4D Nc Nf hNf Λ_buf → G)
      (V : NonTreeOut4D Nc Nf hNf (Λ ∪ Λ_buf) → G),
      K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf
          (extendTreeOne (patchNonTree hNf Λ W_B (regGlueOut hNf Λ Λ_buf b V)))) =
        K.indicator (fun _ ↦ (1 : ℝ)) b := fun W_B b V ↦ by
    rw [bufferValuesOf_extendTreeOne_patchNonTree_regGlueOut G hNf Λ Λ_buf hdisj W_B b V]
  have hmemK : ∀ b : NonTreeIn4D Nc Nf hNf Λ_buf → G,
      0 < K.indicator (fun _ ↦ (1 : ℝ)) b → b ∈ K := fun b hb ↦ by
    by_contra hnot
    rw [Set.indicator_of_notMem hnot] at hb
    exact lt_irrefl _ hb
  have hfour : ∀ (b b' : NonTreeIn4D Nc Nf hNf Λ_buf → G),
      0 < K.indicator (fun _ ↦ (1 : ℝ)) b → 0 < K.indicator (fun _ ↦ (1 : ℝ)) b' →
      ∀ (V V' : NonTreeOut4D Nc Nf hNf (Λ ∪ Λ_buf) → G),
      regTreeGaugeIntegral G hNf Λ L.carrier.wilsonPlaq a β fθ Vc
            (regGlueOut hNf Λ Λ_buf b V) *
          regTreeGaugeIntegral G hNf Λ L.carrier.wilsonPlaq a β f1 Vc
            (regGlueOut hNf Λ Λ_buf b' V') ≤
        regTreeGaugeIntegral G hNf Λ L.carrier.wilsonPlaq a β fM Vc
            (regGlueOut hNf Λ Λ_buf b' V') *
          regTreeGaugeIntegral G hNf Λ L.carrier.wilsonPlaq a β f1 Vc
            (regGlueOut hNf Λ Λ_buf b V) := by
    intro b b' hb _ V V'
    rw [hTM]
    have h3 := mul_le_mul_of_nonneg_right (hball b (hmemK b hb) V)
      (hT1_pos (regGlueOut hNf Λ Λ_buf b' V')).le
    exact h3.trans_eq (by ring)
  have hA : ∀ W W' : NonTreeOut4D Nc Nf hNf (Λ ∪ Λ_buf) → G,
      regTreeGaugeIntegral G hNf (Λ ∪ Λ_buf) L.carrier.wilsonPlaq a β
            (fun U ↦ fθ U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U))
            Vc W *
          regTreeGaugeIntegral G hNf (Λ ∪ Λ_buf) L.carrier.wilsonPlaq a β
            (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U))
            Vc W' ≤
        regTreeGaugeIntegral G hNf (Λ ∪ Λ_buf) L.carrier.wilsonPlaq a β
            (fun U ↦ fM U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U))
            Vc W' *
          regTreeGaugeIntegral G hNf (Λ ∪ Λ_buf) L.carrier.wilsonPlaq a β
            (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U))
            Vc W :=
    fun W W' ↦ regTreeGaugeIntegral_bilinear_buffer G hNf Λ Λ_buf hdisj hs_c
      a β hfθ_m hf1_m hfM_m hf1_m hκ_m hfθ_b hf1_b hfM_b hf1_b hκ_b
      (K.indicator (fun _ ↦ (1 : ℝ))) hκ0 hκ_eq Vc hfour W W'
  have hprod_b : ∀ (h : (Link4D Nf → G) → ℝ) (B : ℝ), 0 ≤ B → (∀ U, |h U| ≤ B) →
      ∀ U : Link4D Nf → G,
      |h U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U)| ≤ B :=
    fun h B hB hh U ↦ by
      rw [abs_mul]
      exact (mul_le_mul (hh U) (hκ_b U) (abs_nonneg _) hB).trans_eq (mul_one B)
  have hBstep : ∀ W W' : NonTreeOut4D Nc Nf hNf ((Λ ∪ Λ_buf) ∪ Λ_rest) → G,
      regTreeGaugeIntegral G hNf ((Λ ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            a β
            (fun U ↦ fθ U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
              (1 : ℝ)) Vc W *
          regTreeGaugeIntegral G hNf ((Λ ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            a β
            (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
              (1 : ℝ)) Vc W' ≤
        regTreeGaugeIntegral G hNf ((Λ ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            a β
            (fun U ↦ fM U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
              (1 : ℝ)) Vc W' *
          regTreeGaugeIntegral G hNf ((Λ ∪ Λ_buf) ∪ Λ_rest) L.carrier.wilsonPlaq
            a β
            (fun U ↦ f1 U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) *
              (1 : ℝ)) Vc W :=
    fun W W' ↦ regTreeGaugeIntegral_bilinear_buffer G hNf (Λ ∪ Λ_buf) Λ_rest hdisj2 hs_c
      a β (κh := fun _ ↦ (1 : ℝ)) (hfθ_m.mul hκ_m) (hf1_m.mul hκ_m)
      (hfM_m.mul hκ_m) (hf1_m.mul hκ_m) measurable_const
      (hprod_b fθ _ hB0 hfθ_b) (hprod_b f1 1 zero_le_one hf1_b)
      (hprod_b fM _ hM hfM_b) (hprod_b f1 1 zero_le_one hf1_b)
      (Bκ := 1) (fun _ ↦ le_of_eq abs_one) (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (fun _ _ _ ↦ rfl) Vc
      (fun b b' _ _ V V' ↦ hA (regGlueOut hNf (Λ ∪ Λ_buf) Λ_rest b V)
        (regGlueOut hNf (Λ ∪ Λ_buf) Λ_rest b' V')) W W'
  have htg : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 → ∀ U : Link4D Nf → G,
      treeGaugeFixedNonTree hNf (gaugeTransform4D g U) = treeGaugeFixedNonTree hNf U :=
    (treeGaugeFixedNonTree_props G hNf).2.1
  have hmem : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 → ∀ U : Link4D Nf → G,
      (gaugeTransform4D g U ∈ regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf ↔
        U ∈ regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf) := fun g hg U ↦ by
    unfold regNonTreeChartEvent4D; simp only [Set.mem_ofPred_eq, htg g hg U]
  have hind : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ (h : (Link4D Nf → G) → ℝ), (∀ U', h (gaugeTransform4D g U') = h U') →
      ∀ U : Link4D Nf → G,
      (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator h (gaugeTransform4D g U) =
        (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator h U := fun g hg h hh U ↦ by
    by_cases hU : U ∈ regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem ((hmem g hg U).mpr hU), hh U]
    · rw [Set.indicator_of_notMem hU,
        Set.indicator_of_notMem (fun h' ↦ hU ((hmem g hg U).mp h'))]
  have hbv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 → ∀ U : Link4D Nf → G,
      bufferValuesOf hNf Λ_buf (gaugeTransform4D g U) = bufferValuesOf hNf Λ_buf U :=
    fun g hg U ↦ by unfold bufferValuesOf; rw [htg g hg U]
  let Fθ : (Link4D Nf → G) → ℝ := fun U ↦
    fθ U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)
  let FM : (Link4D Nf → G) → ℝ := fun U ↦
    fM U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)
  have hFθ_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, Fθ (gaugeTransform4D g U) = Fθ U := fun g hg U ↦ by
    dsimp only [Fθ, fθ]
    rw [hind g hg _ (fun U' ↦ hΘ_inv g hg U') U, hbv g hg U]
  have hFM_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, FM (gaugeTransform4D g U) = FM U := fun g hg U ↦ by
    dsimp only [FM, fM]; rw [hind g hg _ (fun _ ↦ rfl) U, hbv g hg U]
  have hG₁_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, G₁ (gaugeTransform4D g U) = G₁ U := fun g hg U ↦ by
    dsimp only [G₁]; rw [hind g hg _ (fun _ ↦ rfl) U, hbv g hg U]
  have hFM_eq : FM = fun U ↦ M * G₁ U := by
    funext U
    dsimp only [FM, fM, G₁]
    by_cases hU : U ∈ regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]; ring
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU]; ring
  suffices hfin : stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf ((Λ ∪ Λ_buf) ∪ Λ_rest)) Fθ Vc U ≤
      M *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
          (regNonTreeLinkSet hNf ((Λ ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U from hfin
  have hI : stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
          (regNonTreeLinkSet hNf ((Λ ∪ Λ_buf) ∪ Λ_rest)) Fθ Vc U *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
          (regNonTreeLinkSet hNf ((Λ ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U ≤
      M *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
            (regNonTreeLinkSet hNf ((Λ ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
          (regNonTreeLinkSet hNf ((Λ ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U := by
    have hFMI : stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
          (regNonTreeLinkSet hNf ((Λ ∪ Λ_buf) ∪ Λ_rest)) FM Vc U =
        M *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
            (regNonTreeLinkSet hNf ((Λ ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U := by
      rw [hFM_eq, stepSetIntegral_const_mul]
    rw [← hFMI,
      stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf ((Λ ∪ Λ_buf) ∪ Λ_rest)
        hs_c hs_conj a β hFθ_inv Vc U,
      stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf ((Λ ∪ Λ_buf) ∪ Λ_rest)
        hs_c hs_conj a β hG₁_inv Vc U,
      stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf ((Λ ∪ Λ_buf) ∪ Λ_rest)
        hs_c hs_conj a β hFM_inv Vc U]
    exact hBstep _ _
  have hFθ_m : Measurable Fθ := (hfθ_m.mul hκ_m).mul measurable_const
  have hG₁_m : Measurable G₁ := (hf1_m.mul hκ_m).mul measurable_const
  have h3_b : ∀ (h : (Link4D Nf → G) → ℝ) (B : ℝ), 0 ≤ B → (∀ U, |h U| ≤ B) →
      ∀ U : Link4D Nf → G,
      |h U * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U) * (1 : ℝ)| ≤ B :=
    fun h B hB hh U ↦ by rw [mul_one]; exact hprod_b h B hB hh U
  have hFθ_b : ∀ U, |Fθ U| ≤ BΘ := h3_b fθ _ hB0 hfθ_b
  have hG₁_b : ∀ U, |G₁ U| ≤ 1 := h3_b f1 1 zero_le_one hf1_b
  have hG₁_nn : ∀ U' : Link4D Nf → G, 0 ≤ G₁ U' := fun U' ↦ by
    dsimp only [G₁]
    exact mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U')
      (hκ0 _)) zero_le_one
  have hg_nn : 0 ≤ stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
      (regNonTreeLinkSet hNf ((Λ ∪ Λ_buf) ∪ Λ_rest)) G₁ Vc U := by
    have h0 := stepSetIntegral_mono G hs_c a β
      (regNonTreeLinkSet hNf ((Λ ∪ Λ_buf) ∪ Λ_rest)) measurable_const hG₁_m
      (B₁ := 0) (fun _ ↦ le_of_eq abs_zero) hG₁_b hG₁_nn Vc U
    rwa [stepSetIntegral_const, mul_zero] at h0
  rcases hg_nn.eq_or_lt with h0 | hpos
  · have hle := stepSetIntegral_mono G hs_c a β
      (regNonTreeLinkSet hNf ((Λ ∪ Λ_buf) ∪ Λ_rest)) hFθ_m
      (hG₁_m.const_mul BΘ) hFθ_b
      (B₂ := BΘ * 1) (fun U' ↦ by
        rw [abs_mul, abs_of_nonneg hB0]
        exact mul_le_mul_of_nonneg_left (hG₁_b U') hB0)
      (fun U' ↦ by
        dsimp only [Fθ, fθ, G₁]
        have hk := hκ0 (bufferValuesOf hNf Λ_buf U')
        by_cases hU : U' ∈ regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf
        · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
          have h := mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (hΘ_bd (fun ef ↦ carrierOnto L (U' ef)))) hk
          calc Θ_in (fun ef ↦ carrierOnto L (U' ef)) *
                  K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * 1
              = Θ_in (fun ef ↦ carrierOnto L (U' ef)) *
                  K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') := by ring
            _ ≤ BΘ *
                  K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') := h
            _ = BΘ *
                  (1 * K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * 1) := by
                ring
        · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU]
          simp) Vc U
    rw [stepSetIntegral_const_mul, ← h0, mul_zero] at hle
    rw [← h0, mul_zero]
    exact hle
  · exact le_of_mul_le_mul_right hI hpos

/-- **`LFT1` (`abs_regChartEvent_stepSetIntegral_le_of_boxMean_le`).** THE TWO-SIDED FORM. If at
    every buffer value of `K` and every exterior the box means of `Θ` and of `-Θ`, read on the
    chart field of the region `Λ`, are at most `M`, then the absolute value of the one-rung
    integral of `Θ` on the chart event of `Λ` with the buffer in `K` is at most `M` times the
    one-rung integral of that event. -/
theorem abs_regChartEvent_stepSetIntegral_le_of_boxMean_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (Λ Λ_buf Λ_rest : Finset (Site4D Nc))
    {a β r_sf BΘ M : ℝ}
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G)
    (K : Set (NonTreeIn4D Nc Nf hNf Λ_buf → G))
    (Vc : Link4D Nc → G)
    (Θ_in : (Link4D Nf → carrierRange L) → ℝ)
    (hdisj : Disjoint Λ Λ_buf) (hK_m : MeasurableSet K)
    (hrsf_pos : 0 < r_sf)
    (hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hΘ_c : Continuous Θ_in)
    (hΘ_bd : ∀ U_H : Link4D Nf → carrierRange L, |Θ_in U_H| ≤ BΘ)
    (hM : 0 ≤ M)
    (hdisj2 : Disjoint (Λ ∪ Λ_buf) Λ_rest)
    (hΘ_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G,
        Θ_in (fun e ↦ carrierOnto L (gaugeTransform4D g U e)) =
          Θ_in (fun e ↦ carrierOnto L (U e)))
    (hbox_up : ∀ b ∈ K, ∀ V : NonTreeOut4D Nc Nf hNf (Λ ∪ Λ_buf) → G,
      boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ (regGlueOut hNf Λ Λ_buf b V) Vc)
          (fun x_Λ ↦ Θ_in (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L
              (patchNonTree hNf Λ W_bg_Λ (regGlueOut hNf Λ Λ_buf b V)))
            (embedRegChartVec L hNf Λ x_Λ))) ≤ M)
    (hbox_lo : ∀ b ∈ K, ∀ V : NonTreeOut4D Nc Nf hNf (Λ ∪ Λ_buf) → G,
      boxProbExpect (regBlockFibreDim L hNf Λ) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ (regGlueOut hNf Λ Λ_buf b V) Vc)
          (fun x_Λ ↦ -Θ_in (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L
              (patchNonTree hNf Λ W_bg_Λ (regGlueOut hNf Λ Λ_buf b V)))
            (embedRegChartVec L hNf Λ x_Λ))) ≤ M)
    (U : Link4D Nf → G) :
    |stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf ((Λ ∪ Λ_buf) ∪ Λ_rest))
        (fun U' ↦
          (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator
              (fun U'' ↦ Θ_in (fun ef ↦ carrierOnto L (U'' ef))) U' *
            K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * (1 : ℝ))
        Vc U| ≤
      M * stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf ((Λ ∪ Λ_buf) ∪ Λ_rest))
        (fun U' ↦
          (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator (fun _ ↦ (1 : ℝ)) U' *
            K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * (1 : ℝ))
        Vc U := by
  have hup := regChartEvent_stepSetIntegral_le_of_boxMean_le L hNf Λ Λ_buf Λ_rest W_bg_Λ K Vc
    Θ_in hdisj hK_m hrsf_pos hr_lt_chart hΘ_c hΘ_bd hM hdisj2 hΘ_inv hbox_up U
  have hlo := regChartEvent_stepSetIntegral_le_of_boxMean_le L hNf Λ Λ_buf Λ_rest W_bg_Λ K Vc
    (fun U_H ↦ -Θ_in U_H) hdisj hK_m hrsf_pos hr_lt_chart hΘ_c.neg
    (fun U_H ↦ by rw [abs_neg]; exact hΘ_bd U_H) hM hdisj2
    (fun g hg U' ↦ congrArg (fun t : ℝ ↦ -t) (hΘ_inv g hg U')) hbox_lo U
  have hneg : (fun U' : Link4D Nf → G ↦
        (regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator
            (fun U'' ↦ -Θ_in (fun ef ↦ carrierOnto L (U'' ef))) U' *
          K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * (1 : ℝ)) =
      fun U' ↦ (-1 : ℝ) *
        ((regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf).indicator
            (fun U'' ↦ Θ_in (fun ef ↦ carrierOnto L (U'' ef))) U' *
          K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * (1 : ℝ)) := by
    funext U'
    by_cases hU : U' ∈ regNonTreeChartEvent4D L hNf Λ W_bg_Λ r_sf
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]; ring
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU]; ring
  rw [hneg, stepSetIntegral_const_mul] at hlo
  exact abs_le.mpr ⟨by linarith, hup⟩

end

end Aperanton.OneRungIntegralOnTheCleanChartEventFromABoundOfTheBoxMean4D
