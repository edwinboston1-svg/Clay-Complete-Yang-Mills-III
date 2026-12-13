/-
  Aperanton.MassCoefficientOfTheHessianFormIsAtMostTheFarLayerSum4D
  Part (d1) of the rung tool, the no-mass clause in numbers: the coefficient of the squared
  norm in the second derivative of the integrated slice is the side of the torus times the
  sum of the kernel over ANY one layer; on the far layer the shield of one ball bounds it by
  an exponentially small number.
-/
import Aperanton.HessianKernelBoundAtEveryDistanceFromOneFixedBall4D

set_option linter.style.header false

/-!
# The mass coefficient of the Hessian form is at most the far layer's sum

Root 1047 bounds the total of a gauge-null kernel by its absolute second moment over the
squared side, a number of the order of the lowest mode's own stiffness. The same gauge-null
law gives more: all the layer sums are equal, so the total is the side times the sum over ONE
layer, and the layer may be taken far from the origin, where root 1057 bounds every entry.

* `MCF0` (`abs_sum_dirKernel_le_side_mul_layer_abs`, `abs_sum_dirKernel_le_of_layer_bound`).
  The total of a gauge-null kernel of one direction is at most the side times the absolute
  sum over any one layer.
* `MCF1` (`abs_hessKernel_total_le_of_far_layer`). THE COEFFICIENT OF THE SQUARED NORM IS
  EXPONENTIALLY SMALL at the first rung: at most `side * sites * (a_ker β)² E (F + E) C_sh
  θ_sh^ρ`, for every radius `1 ≤ ρ ≤ c_sw β`, FROM a layer farther than `ρ + D_sh` from the
  origin on the circle of the direction.
* `MCF2` (`abs_hessForm_profileField_add_half_increments_le`). The second derivative of the
  integrated slice on a profile is minus half the kernel-weighted squared increments up to
  that coefficient times the squared norm.
-/

set_option autoImplicit false

namespace Aperanton.MassCoefficientOfTheHessianFormIsAtMostTheFarLayerSum4D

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
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.RescaledOffDiagShellBound4D

noncomputable section

/-! ## Section 0 (`MCF0`). The total of a gauge-null kernel is the side times ANY layer sum -/

/-- **`MCF0` (`abs_sum_dirKernel_le_side_mul_layer_abs`).** FROM the gauge-null law, the total
    of the kernel of one direction is at most the side of the torus in that direction times
    the sum of the absolute kernel over ANY one layer. -/
theorem abs_sum_dirKernel_le_side_mul_layer_abs {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ : Fin 4) (t : ZMod (N μ)) :
    |∑ z : Site4D N, dirKernel q μ z| ≤
      (N μ : ℝ) * ∑ z : Site4D N, if z μ = t then |dirKernel q μ z| else 0 := by
  have hN : (0 : ℝ) ≤ (N μ : ℝ) := Nat.cast_nonneg _
  have hlayer : |layerMarginal q μ t| ≤
      ∑ z : Site4D N, if z μ = t then |dirKernel q μ z| else 0 := by
    unfold layerMarginal
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun z _ ↦ ?_))
    by_cases h : z μ = t
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, abs_zero]
  calc |∑ z : Site4D N, dirKernel q μ z|
      = |(N μ : ℝ) * layerMarginal q μ 0| := by
        rw [sum_dirKernel_eq_side_mul_layerMarginal q hG μ]
    _ = (N μ : ℝ) * |layerMarginal q μ t| := by
        rw [abs_mul, abs_of_nonneg hN, layerMarginal_eq_zero_layer q hG μ t]
    _ ≤ (N μ : ℝ) * ∑ z : Site4D N, if z μ = t then |dirKernel q μ z| else 0 :=
        mul_le_mul_of_nonneg_left hlayer hN

/-- **`MCF0` (`abs_sum_dirKernel_le_of_layer_bound`).** FROM the gauge-null law and a bound `b`
    of the absolute kernel on one layer: the total is at most the side times the number of
    sites times `b`. -/
theorem abs_sum_dirKernel_le_of_layer_bound {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ)
    (hG : ∀ (φ : Site4D N → ℝ) (e' : Link4D N),
      ∑ e : Link4D N, q e' e * (φ (shiftSite4D e.1 e.2) - φ e.1) = 0)
    (μ : Fin 4) (t : ZMod (N μ)) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ z : Site4D N, z μ = t → |dirKernel q μ z| ≤ b) :
    |∑ z : Site4D N, dirKernel q μ z| ≤
      (N μ : ℝ) * ((Fintype.card (Site4D N) : ℝ) * b) := by
  have hN : (0 : ℝ) ≤ (N μ : ℝ) := Nat.cast_nonneg _
  refine (abs_sum_dirKernel_le_side_mul_layer_abs q hG μ t).trans
    (mul_le_mul_of_nonneg_left ?_ hN)
  have hterm : ∀ z ∈ (Finset.univ : Finset (Site4D N)),
      (if z μ = t then |dirKernel q μ z| else 0) ≤ b := fun z _ ↦ by
    by_cases h : z μ = t
    · rw [ite_eq_left h]
      exact hb z h
    · rw [ite_eq_right h]
      exact hb0
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact hsum

/-! ## Section 1 (`MCF1`). The coefficient of the squared norm at the first rung -/

/-- **`MCF1` (`torusCoordDist_zero_le_siteInfDist`).** The distance on the circle of one
    coordinate is at most the distance on the torus. -/
theorem torusCoordDist_zero_le_siteInfDist {N : Fin 4 → ℕ} (μ : Fin 4) (w : Site4D N) :
    torusCoordDist (N μ) 0 (w μ) ≤ siteInfDist (0 : Site4D N) w := by
  unfold siteInfDist
  exact Finset.le_sup
    (f := fun ν : Fin 4 ↦ torusCoordDist (N ν) ((0 : Site4D N) ν) (w ν)) (Finset.mem_univ μ)

/-- **`MCF1` (`abs_hessKernel_total_le_of_far_layer`).** THE COEFFICIENT OF THE SQUARED NORM
    IS EXPONENTIALLY SMALL: on every compact connected simple Lie group and every doubled
    torus, FROM one layer `t` of the direction `μ` whose coordinate and the next lie farther
    than `ρ + D_sh` from `0` on the circle, for every radius `1 ≤ ρ ≤ c_sw β` and every
    tangent vector `X`, the total of the kernel of the Hessian form of the direction `μ` is at
    most the side times the number of sites times `(a_ker β)² E (F + E) C_sh θ_sh^ρ`. -/
theorem abs_hessKernel_total_le_of_far_layer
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
        (μ : Fin 4) {ρ : ℕ} (_hρ : 1 ≤ ρ)
        {β : ℝ} (_hβ : β_sh ≤ β) (_hρ_sw : (ρ : ℝ) ≤ c_sw * β)
        (X : rangeTangent L) (t : ZMod (Nc μ))
        (_ht : ρ + D_sh < torusCoordDist (Nc μ) 0 t)
        (_ht1 : ρ + D_sh < torusCoordDist (Nc μ) 0 (t + 1)),
        |∑ z : Site4D Nc, dirKernel
            (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X))
            μ z| ≤
          (Nc μ : ℝ) * ((Fintype.card (Site4D Nc) : ℝ) *
            ((a_ker * β) ^ 2 *
              (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
              (C_sh * θ_sh ^ ρ))) := by
  obtain ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, hball⟩ :=
    hessKernel_abs_le_of_far_oneBall L ha_pos ha_max
  refine ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, ?_⟩
  intro Nc Nf _ _ hNf μ ρ hρ β hβ hρ_sw X t ht ht1
  have hE_nn : 0 ≤ entrySum (X.1 * 1) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hb0 : 0 ≤ (a_ker * β) ^ 2 *
      (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
      (C_sh * θ_sh ^ ρ) :=
    mul_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg hE_nn (add_nonneg (frobNorm_nonneg _) hE_nn)))
      (mul_nonneg hC.le (pow_nonneg hθ0.le ρ))
  refine abs_sum_dirKernel_le_of_layer_bound _
    (fun φ e' ↦ hessKernel_gaugeNull (carrierRange L) hNf (continuous_matrixPlaq L)
      (fun h u ↦ charPlaq_conj (carrierRange L) (carrierRangeRep L) h u) (a_ker * β) β
      (simpleGroupOneParamRegular L X) φ e') μ t hb0 ?_
  intro z hz
  have h1 : ρ + D_sh < siteInfDist (0 : Site4D Nc) z := by
    have h := torusCoordDist_zero_le_siteInfDist μ z
    rw [hz] at h
    exact lt_of_lt_of_le ht h
  have h2 : ρ + D_sh < siteInfDist (0 : Site4D Nc) (shiftSite4D z μ) := by
    have h := torusCoordDist_zero_le_siteInfDist μ (shiftSite4D z μ)
    have hs : shiftSite4D z μ μ = t + 1 := by
      unfold shiftSite4D
      rw [Function.update_self, hz]
    rw [hs] at h
    exact lt_of_lt_of_le ht1 h
  exact hball hNf (0 : Site4D Nc) μ hρ hβ hρ_sw X ((z, μ) : Link4D Nc) h1 h2

/-! ## Section 2 (`MCF2`). The profile form up to the small coefficient -/

/-- **`MCF2` (`abs_hessForm_profileField_add_half_increments_le`).** THE SECOND DERIVATIVE OF
    THE INTEGRATED SLICE ON A PROFILE IS MINUS HALF THE KERNEL-WEIGHTED SQUARED INCREMENTS, UP
    TO THE SMALL COEFFICIENT: FROM a bound `m` of the absolute total of the kernel of the
    direction `μ`, the Hessian form at the profile `u` differs from
    `−½ Σ_z k z Σ_x (u (x + z) − u x)²` by at most `m Σ_x u(x)²`. -/
theorem abs_hessForm_profileField_add_half_increments_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (X : rangeTangent L) (μ : Fin 4)
    (u : Site4D Nc → ℝ) {m : ℝ}
    (hm : |∑ z : Site4D Nc, dirKernel
        (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ z| ≤ m) :
    |hessForm (carrierRange L) a β Nf (simpleGroupOneParamRegular L X) (profileField μ u)
          (profileField μ u) +
        1 / 2 * ∑ z : Site4D Nc, dirKernel
            (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ z *
          ∑ x : Site4D Nc, (u (x + z) - u x) ^ 2| ≤
      m * ∑ x : Site4D Nc, u x ^ 2 := by
  have hS : 0 ≤ ∑ x : Site4D Nc, u x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  rw [hessForm_profileField_simpleGroup L hNf a β X μ u]
  have heq : (∑ z : Site4D Nc, dirKernel
          (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ z) *
          ∑ x : Site4D Nc, u x ^ 2 -
        1 / 2 * ∑ z : Site4D Nc, dirKernel
            (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ z *
          ∑ x : Site4D Nc, (u (x + z) - u x) ^ 2 +
        1 / 2 * ∑ z : Site4D Nc, dirKernel
            (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ z *
          ∑ x : Site4D Nc, (u (x + z) - u x) ^ 2 =
      (∑ z : Site4D Nc, dirKernel
          (hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X)) μ z) *
        ∑ x : Site4D Nc, u x ^ 2 := by ring
  rw [heq, abs_mul, abs_of_nonneg hS]
  exact mul_le_mul_of_nonneg_right hm hS

end

end Aperanton.MassCoefficientOfTheHessianFormIsAtMostTheFarLayerSum4D
