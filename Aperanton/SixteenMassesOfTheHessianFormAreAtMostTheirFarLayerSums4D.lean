/-
  Aperanton.SixteenMassesOfTheHessianFormAreAtMostTheirFarLayerSums4D
  Part (d1) of the rung tool, the no-mass clause on all four directions: every one of the
  sixteen masses of the 4×4 form of the Hessian of the integrated slice (the total of the
  cross kernel of a row and a direction) is the side of the direction times the sum of the
  cross kernel over any one layer of that direction, at every rung; at the first rung the far
  layer makes all sixteen exponentially small.
-/
import Aperanton.HessianKernelStrideGroupDecayInClosedForm4D
import Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D

set_option linter.style.header false

/-!
# The sixteen masses of the Hessian form are at most their far layer sums

Root 1062 bounds the mass of the form on the links of ONE direction (the total of the kernel
of that direction). The 4×4 form of root 1068 has sixteen masses, the totals of the cross
kernels `K_{μ'ν}`. The kernel with its rows retargeted to the direction `μ'` is again
gauge-null and its kernel of the direction `ν` is `K_{μ'ν}`, so root 1062's layer argument
holds for every one of the sixteen.

* `SMF0` (`abs_sum_crossKernel_le_side_mul_layer_abs`,
  `abs_sum_crossKernel_le_of_layer_bound`). FROM the gauge-null law: the total of a cross
  kernel is at most the side times the absolute sum over any one layer of its direction.
* `SMF1` (`abs_sum_crossKernel_hessKernelW_le_side_mul_layer_abs` and its form `_ladder`).
  THE SIXTEEN MASSES AT EVERY RUNG, with any continuous positive weight of the fine field
  that is unchanged by the gauge transformations, and on the ladder with no hypothesis.
* `SMF2` (`abs_hessKernel_crossTotal_le_of_far_layer`). ALL SIXTEEN MASSES ARE EXPONENTIALLY
  SMALL AT THE FIRST RUNG: at most `side * sites * (a_ker β)² E (F + E) C_sh θ_sh^ρ` for
  every radius `1 ≤ ρ ≤ c_sw β`, FROM a layer farther than `ρ + D_sh` from the origin.
* `SMF3` (`abs_hessKernel_crossTotal_le_of_far_layer_strideGroups`). The same across `K`
  stride groups with the closed form of root 1063.
-/

set_option autoImplicit false

namespace Aperanton.SixteenMassesOfTheHessianFormAreAtMostTheirFarLayerSums4D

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
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.ConcentricAnnulusMarkovShellDecompositionAndCrossLipschitz4D
open Aperanton.ConcentricAnnulusCleanCollarCrossLipschitzAndCondFluctWeld4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.RegionalChartIntegralAtFixedExterior4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.RegionalFourPointInnerSideStep4D
open Aperanton.RegionalFourPointBufferStep4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.ConcentricBallLipschitzPickupTwoExteriorsMeanResponse4D
open Aperanton.ConcentricBallCentredOneRungMeanBetaFree4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.AnnularFreeEnergyMixedDiffAndOneRungFourPointRatio4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.ConcentricBallBufferedFourPointRatio4D
open Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D
open Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.FineFibreGaussianShift4D Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.OneRungStrideGroupShieldForATwoBlockPickup4D

open Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D
open Aperanton.HessianKernelBoundAtEveryDistanceFromOneFixedBall4D
open Aperanton.MassCoefficientOfTheHessianFormIsAtMostTheFarLayerSum4D
open Aperanton.HessianKernelStrideGroupDecayInClosedForm4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.HessianOfTheIntegratedSliceUnderAnyGaugeInvariantFineWeight4D
open Aperanton.FourByFourSymbolOfTheHessianFormOnPlaneWaveLinkFieldsAndItsTransversality4D

noncomputable section

/-! ## Section 0 (`SMF0`). The total of a cross kernel of a gauge-null kernel -/

/-- **`SMF0` (`abs_sum_crossKernel_le_side_mul_layer_abs`).** FROM the gauge-null law: the
    total of the cross kernel of the row `μ'` and the direction `ν` is at most the side of
    the direction `ν` times the absolute sum over any one layer of that direction (the kernel
    with its rows retargeted to `μ'` is gauge-null, and its kernel of the direction `ν` is the
    cross kernel). -/
theorem abs_sum_crossKernel_le_side_mul_layer_abs {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ' ν : Fin 4) (t : ZMod (N ν)) :
    |∑ z : Site4D N, crossKernel q μ' ν z| ≤
      (N ν : ℝ) * ∑ z : Site4D N, if z ν = t then |crossKernel q μ' ν z| else 0 :=
  abs_sum_dirKernel_le_side_mul_layer_abs (fun e' e ↦ q (e'.1, μ') e)
    (fun φ e' ↦ hG φ (e'.1, μ')) ν t

/-- **`SMF0` (`abs_sum_crossKernel_le_of_layer_bound`).** FROM the gauge-null law and a bound
    `b` of the entries of the cross kernel on one layer: the total is at most the side times
    the number of sites times `b`. -/
theorem abs_sum_crossKernel_le_of_layer_bound {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ' ν : Fin 4) (t : ZMod (N ν)) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ z : Site4D N, z ν = t → |crossKernel q μ' ν z| ≤ b) :
    |∑ z : Site4D N, crossKernel q μ' ν z| ≤
      (N ν : ℝ) * ((Fintype.card (Site4D N) : ℝ) * b) :=
  abs_sum_dirKernel_le_of_layer_bound (fun e' e ↦ q (e'.1, μ') e)
    (fun φ e' ↦ hG φ (e'.1, μ')) ν t hb0 hb

/-! ## Section 1 (`SMF1`). The sixteen masses at every rung -/

/-- **`SMF1` (`abs_sum_crossKernel_hessKernelW_le_side_mul_layer_abs`).** EVERY ONE OF THE
    SIXTEEN MASSES OF THE HESSIAN FORM IS AT MOST THE SIDE TIMES ONE LAYER'S ABSOLUTE SUM,
    with any continuous positive weight of the fine field that is unchanged by the gauge
    transformations. -/
theorem abs_sum_crossKernel_hessKernelW_le_side_mul_layer_abs (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (hω_inv : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), ω (gaugeTransform4D g U) = ω U)
    (R : OneParamRegular G s) (μ' ν : Fin 4) (t : ZMod (Nc ν)) :
    |∑ z : Site4D Nc, crossKernel (hessKernelW G a β Nf ω R) μ' ν z| ≤
      (Nc ν : ℝ) * ∑ z : Site4D Nc,
        if z ν = t then |crossKernel (hessKernelW G a β Nf ω R) μ' ν z| else 0 :=
  abs_sum_crossKernel_le_side_mul_layer_abs (hessKernelW G a β Nf ω R)
    (fun φ e' ↦ hessKernelW_gaugeNull G hNf hs hs_conj a β hω hωpos hω_inv R φ e') μ' ν t

/-- **`SMF1` (`abs_sum_crossKernel_hessKernelW_le_side_mul_layer_abs_ladder`).** AT EVERY RUNG
    OF THE LADDER every one of the sixteen masses of the Hessian form is at most the side
    times one layer's absolute sum. -/
theorem abs_sum_crossKernel_hessKernelW_le_side_mul_layer_abs_ladder (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β β₀ : ℝ) (aSeq : ℕ → ℝ) (r : ℕ) (R : OneParamRegular G s) (μ' ν : Fin 4)
    (t : ZMod (Nc ν)) :
    |∑ z : Site4D Nc, crossKernel
        (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ' ν z| ≤
      (Nc ν : ℝ) * ∑ z : Site4D Nc,
        if z ν = t then |crossKernel
          (hessKernelW G a β Nf (iterStapledBoltzmann4D G s aSeq β₀ Nf r) R) μ' ν z|
        else 0 := by
  obtain ⟨hc, hpos, hinv⟩ := iterStapledBoltzmann4D_gauge_inv G hs hs_conj aSeq β₀ Nf r
  exact abs_sum_crossKernel_hessKernelW_le_side_mul_layer_abs G hNf hs hs_conj a β hc hpos
    hinv R μ' ν t

/-! ## Section 2 (`SMF2`). The sixteen masses at the first rung, from one ball -/

/-- **`SMF2` (`abs_hessKernel_crossTotal_le_of_far_layer`).** EVERY ONE OF THE SIXTEEN MASSES
    IS EXPONENTIALLY SMALL AT THE FIRST RUNG: FROM one layer `t` of the direction `ν` whose
    coordinate and the next lie farther than `ρ + D_sh` from `0` on the circle, the total of
    the cross kernel of the row `μ'` and the direction `ν` is at most
    `side * sites * (a_ker β)² E (F + E) C_sh θ_sh^ρ`, for every radius `1 ≤ ρ ≤ c_sw β`. -/
theorem abs_hessKernel_crossTotal_le_of_far_layer
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_sh : ℕ) (c_sw β_sh C_sh θ_sh : ℝ),
      0 < D_sh ∧ 0 < c_sw ∧ 1 ≤ β_sh ∧ 0 < C_sh ∧ 0 < θ_sh ∧ θ_sh < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (μ' ν : Fin 4) {ρ : ℕ} (_hρ : 1 ≤ ρ) {β : ℝ} (_hβ : β_sh ≤ β)
        (_hρ_sw : (ρ : ℝ) ≤ c_sw * β) (X : rangeTangent L) (t : ZMod (Nc ν))
        (_ht : ρ + D_sh < torusCoordDist (Nc ν) 0 t)
        (_ht1 : ρ + D_sh < torusCoordDist (Nc ν) 0 (t + 1)),
        |∑ z : Site4D Nc, crossKernel
            (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X))
            μ' ν z| ≤
          (Nc ν : ℝ) * ((Fintype.card (Site4D Nc) : ℝ) *
            ((a_ker * β) ^ 2 *
              (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
              (C_sh * θ_sh ^ ρ))) := by
  obtain ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hcsw, hβ1, hC, hθ0, hθ1, hball⟩ :=
    hessKernel_abs_le_of_far_oneBall L ha_pos ha_max
  refine ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hcsw, hβ1, hC, hθ0, hθ1, ?_⟩
  intro Nc Nf _ _ hNf μ' ν ρ hρ β hβ hρ_sw X t ht ht1
  have hE_nn : 0 ≤ entrySum (X.1 * 1) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hb0 : 0 ≤ (a_ker * β) ^ 2 *
      (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
      (C_sh * θ_sh ^ ρ) :=
    mul_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg hE_nn (add_nonneg (frobNorm_nonneg _) hE_nn)))
      (mul_nonneg hC.le (pow_nonneg hθ0.le ρ))
  refine abs_sum_crossKernel_le_of_layer_bound _
    (fun φ e' ↦ hessKernel_gaugeNull (carrierRange L) hNf (continuous_matrixPlaq L)
      (fun h u ↦ charPlaq_conj (carrierRange L) (carrierRangeRep L) h u) (a_ker * β) β
      (simpleGroupOneParamRegular L X) φ e') μ' ν t hb0 ?_
  intro z hz
  have h1 : ρ + D_sh < siteInfDist (0 : Site4D Nc) z := by
    have h := torusCoordDist_zero_le_siteInfDist ν z
    rw [hz] at h
    exact lt_of_lt_of_le ht h
  have h2 : ρ + D_sh < siteInfDist (0 : Site4D Nc) (shiftSite4D z ν) := by
    have h := torusCoordDist_zero_le_siteInfDist ν (shiftSite4D z ν)
    have hs : shiftSite4D z ν ν = t + 1 := by
      unfold shiftSite4D
      rw [Function.update_self, hz]
    rw [hs] at h
    exact lt_of_lt_of_le ht1 h
  exact hball hNf (0 : Site4D Nc) μ' hρ hβ hρ_sw X ((z, ν) : Link4D Nc) h1 h2

/-! ## Section 3 (`SMF3`). The sixteen masses at the first rung, across stride groups -/

/-- **`SMF3` (`abs_hessKernel_crossTotal_le_of_far_layer_strideGroups`).** THE SIXTEEN MASSES
    ACROSS `K` STRIDE GROUPS: FROM one layer `t` of the direction `ν` whose coordinate and the
    next lie farther than `R` from `0` on the circle and the two numerical conditions of root
    1063, the total of the cross kernel of the row `μ'` and the direction `ν` is at most the
    side times the number of sites times the closed form of root 1063. -/
theorem abs_hessKernel_crossTotal_le_of_far_layer_strideGroups
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (c_gain β_c C_δ C_ε q_eff : ℝ),
      0 < D₀ ∧ 0 < c_gain ∧ 1 ≤ β_c ∧ 0 < C_δ ∧ 0 < C_ε ∧ 0 < q_eff ∧ q_eff < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (μ' ν : Fin 4) (mc : ℕ) {K R : ℕ} (_hK : 1 ≤ K)
        (_hR : (K + 1) * (D₀ + 2) * (mc + 1 + 9) + (mc + 1) + D₀ + 8 ≤ R)
        {β : ℝ} (_hβ : β_c ≤ β) (X : rangeTangent L) {δ_max : ℝ}
        (_hδ0 : 0 ≤ δ_max) (_hδ1 : δ_max ≤ 1)
        (_hslope : C_δ * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * q_eff ^ (mc + 1) ≤ δ_max)
        (_hrough : 14 * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)) ≤ 1)
        (t : ZMod (Nc ν))
        (_ht : R < torusCoordDist (Nc ν) 0 t)
        (_ht1 : R < torusCoordDist (Nc ν) 0 (t + 1)),
        |∑ z : Site4D Nc, crossKernel
            (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X))
            μ' ν z| ≤
          (Nc ν : ℝ) * ((Fintype.card (Site4D Nc) : ℝ) *
            ((a_ker * β) ^ 2 *
              (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
              (C_ε * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * q_eff ^ mc + 288 * δ_max +
                8 * (1 / 2 : ℝ) ^ (K + 1)))) := by
  obtain ⟨D₀, c_gain, β_c, C_δ, C_ε, q_eff, hD, hcg, hβ1, hCδ, hCε, hq0, hq1, hball⟩ :=
    hessKernel_strideGroups_decay_closedForm L ha_pos ha_max
  refine ⟨D₀, c_gain, β_c, C_δ, C_ε, q_eff, hD, hcg, hβ1, hCδ, hCε, hq0, hq1, ?_⟩
  intro Nc Nf _ _ hNf μ' ν mc K R hK hR β hβ X δ_max hδ0 hδ1 hslope hrough t ht ht1
  have hE_nn : 0 ≤ entrySum (X.1 * 1) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hb0 : 0 ≤ (a_ker * β) ^ 2 *
      (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
      (C_ε * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * q_eff ^ mc + 288 * δ_max +
        8 * (1 / 2 : ℝ) ^ (K + 1)) := by
    have h1 : 0 ≤ C_ε * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * q_eff ^ mc :=
      mul_nonneg (mul_nonneg hCε.le (pow_nonneg (Nat.cast_nonneg _) 4)) (pow_nonneg hq0.le mc)
    have h2 : 0 ≤ (1 / 2 : ℝ) ^ (K + 1) := pow_nonneg (by norm_num) _
    exact mul_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg hE_nn (add_nonneg (frobNorm_nonneg _) hE_nn)))
      (by linarith only [h1, h2, hδ0])
  refine abs_sum_crossKernel_le_of_layer_bound _
    (fun φ e' ↦ hessKernel_gaugeNull (carrierRange L) hNf (continuous_matrixPlaq L)
      (fun h u ↦ charPlaq_conj (carrierRange L) (carrierRangeRep L) h u) (a_ker * β) β
      (simpleGroupOneParamRegular L X) φ e') μ' ν t hb0 ?_
  intro z hz
  have h1 : R < siteInfDist (0 : Site4D Nc) z := by
    have h := torusCoordDist_zero_le_siteInfDist ν z
    rw [hz] at h
    exact lt_of_lt_of_le ht h
  have h2 : R < siteInfDist (0 : Site4D Nc) (shiftSite4D z ν) := by
    have h := torusCoordDist_zero_le_siteInfDist ν (shiftSite4D z ν)
    have hs : shiftSite4D z ν ν = t + 1 := by
      unfold shiftSite4D
      rw [Function.update_self, hz]
    rw [hs] at h
    exact lt_of_lt_of_le ht1 h
  exact hball hNf (0 : Site4D Nc) μ' mc hK hR hβ X hδ0 hδ1 hslope hrough
    ((z, ν) : Link4D Nc) h1 h2

end

end Aperanton.SixteenMassesOfTheHessianFormAreAtMostTheirFarLayerSums4D
