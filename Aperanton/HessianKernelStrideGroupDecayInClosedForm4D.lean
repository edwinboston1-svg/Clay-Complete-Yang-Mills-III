/-
  Aperanton.HessianKernelStrideGroupDecayInClosedForm4D
  Part (d1) of the rung tool, the decay clause past the cap of one ball: the kernel of the
  Hessian form of the integrated slice across K stride groups of cushion mc, with the index
  sequence, the count of the collars and the slopes of the groups in closed form, FROM two
  numerical conditions on the coupling, the radius and the cushion.
-/
import Aperanton.MassCoefficientOfTheHessianFormIsAtMostTheFarLayerSum4D
import Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D

set_option linter.style.header false

/-!
# The Hessian kernel across stride groups, in closed form

Root 1054 bounds the kernel of the Hessian form across `K` stride groups FROM an index
sequence, a count of the collars and a bound of the slopes of the groups. Here the sequence
is `idx i = (i + 1) (D₀ + 2)`, the count is the number of blocks of the ball of radius `R`,
and the slopes are bounded through the ratio of the chart constants, which does not depend
on the coupling. Two numerical conditions remain, on the coupling `β`, the radius `R` and
the cushion `mc`.

* `SGC0` (`exp_mul_exp_sub_one_le`, `stride_arith_sgc`). The arithmetic of the bound.
* `SGC1` (`hessKernel_strideGroups_decay_closedForm`). THE KERNEL ACROSS `K` STRIDE GROUPS
  IN CLOSED FORM: FROM `C_δ β (2R+1)^4 q_eff^(mc+1) ≤ δ_max ≤ 1` and
  `14 (2R+1)^4 exp(−c_gain β/4) ≤ 1`, the entry at every coarse link whose two blocks lie
  farther than `R` from `z₀` is at most
  `(a_ker β)² E (F + E) (C_ε (2R+1)^4 q_eff^mc + 288 δ_max + 8 (1/2)^(K+1))`.
* `SGC2` (`abs_hessKernel_total_le_of_far_layer_strideGroups`). THE COEFFICIENT OF THE
  SQUARED NORM across `K` stride groups: the side times the number of sites times that
  closed form, FROM a layer farther than `R` from the origin on the circle of the direction.
-/

set_option autoImplicit false

namespace Aperanton.HessianKernelStrideGroupDecayInClosedForm4D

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
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.RescaledOffDiagShellBound4D
open private card_concentricBlockBall4D_le_crps annulusShellDim4D_le_ball_crps
  regCollarBlocks_mono_crps sqrt_pow_crps from
  Aperanton.ColdReadSchedulePadRadiusAndPlaqPickupShield4D

noncomputable section

/-! ## Section 0 (`SGC0`). The arithmetic of the bound -/

/-- **`SGC0` (`exp_mul_exp_sub_one_le`).** On `[0, 1]`: `4 e^δ (e^δ − 1) ≤ 36 δ`. -/
private lemma exp_mul_exp_sub_one_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.exp δ ≤ 3 ∧ 4 * Real.exp δ * (Real.exp δ - 1) ≤ 36 * δ := by
  have hpos := Real.exp_pos δ
  have he3 : Real.exp δ ≤ 3 := by
    have h1 : Real.exp δ ≤ Real.exp 1 := Real.exp_le_exp.mpr hδ1
    have h2 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    linarith only [h1, h2]
  have h1 : 1 - δ ≤ Real.exp (-δ) := by
    have h := Real.add_one_le_exp (-δ)
    linarith only [h]
  have h2 : Real.exp δ * Real.exp (-δ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3' := mul_le_mul_of_nonneg_left h1 hpos.le
  rw [h2] at h3'
  have h3 : Real.exp δ - 1 ≤ δ * Real.exp δ := by linarith only [h3']
  have h4' := mul_le_mul_of_nonneg_left he3 hδ0
  have h4 : Real.exp δ - 1 ≤ 3 * δ := by linarith only [h3, h4']
  have h5 : 0 ≤ Real.exp δ - 1 := by
    have h := Real.add_one_le_exp δ
    linarith only [h, hδ0]
  have h6 := mul_le_mul he3 h4 h5 (by norm_num : (0 : ℝ) ≤ 3)
  exact ⟨he3, by linarith only [h6]⟩

/-- **`SGC0` (`stride_arith_sgc`).** The slope term, the chart term and the rough term of the
    stride groups add to the closed form. -/
private lemma stride_arith_sgc {A E F T P qm δ pr Cs Cd : ℝ} {K : ℕ}
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hF : 0 ≤ F) (hCs : 0 ≤ Cs) (hCd : 0 ≤ Cd) (hP : 0 ≤ P)
    (hqm : 0 ≤ qm) (hT : T ≤ Cs * (Cd * P) * qm) (hδ0 : 0 ≤ δ)
    (hexp : 4 * Real.exp δ * (Real.exp δ - 1) ≤ 36 * δ)
    (hpr0 : 0 ≤ pr) (hpr : pr ≤ 1 / 2) :
    2 * (2 * (15 * A * F * T) +
        4 * (A * E) * (4 * Real.exp δ * (Real.exp δ - 1) + pr ^ (K + 1))) * (A * E) ≤
      A ^ 2 * (E * (F + E)) *
        (60 * Cs * Cd * P * qm + 288 * δ + 8 * (1 / 2 : ℝ) ^ (K + 1)) := by
  have hAF : 0 ≤ 15 * A * F := mul_nonneg (mul_nonneg (by norm_num) hA) hF
  have hAE : 0 ≤ 4 * (A * E) := mul_nonneg (by norm_num) (mul_nonneg hA hE)
  have hW : 0 ≤ Cs * (Cd * P) * qm := mul_nonneg (mul_nonneg hCs (mul_nonneg hCd hP)) hqm
  have hh : 0 ≤ (1 / 2 : ℝ) ^ (K + 1) := pow_nonneg (by norm_num) _
  have h1 : 15 * A * F * T ≤ 15 * A * F * (Cs * (Cd * P) * qm) :=
    mul_le_mul_of_nonneg_left hT hAF
  have hp : pr ^ (K + 1) ≤ (1 / 2 : ℝ) ^ (K + 1) := pow_le_pow_left₀ hpr0 hpr _
  have h2 : 4 * (A * E) * (4 * Real.exp δ * (Real.exp δ - 1) + pr ^ (K + 1)) ≤
      4 * (A * E) * (36 * δ + (1 / 2 : ℝ) ^ (K + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith only [hexp, hp]) hAE
  have h3 : 2 * (2 * (15 * A * F * T) +
        4 * (A * E) * (4 * Real.exp δ * (Real.exp δ - 1) + pr ^ (K + 1))) * (A * E) ≤
      2 * (2 * (15 * A * F * (Cs * (Cd * P) * qm)) +
        4 * (A * E) * (36 * δ + (1 / 2 : ℝ) ^ (K + 1))) * (A * E) :=
    mul_le_mul_of_nonneg_right (by linarith only [h1, h2]) (mul_nonneg hA hE)
  have h4 : A ^ 2 * (E * (F + E)) *
        (60 * Cs * Cd * P * qm + 288 * δ + 8 * (1 / 2 : ℝ) ^ (K + 1)) -
      2 * (2 * (15 * A * F * (Cs * (Cd * P) * qm)) +
        4 * (A * E) * (36 * δ + (1 / 2 : ℝ) ^ (K + 1))) * (A * E) =
      A ^ 2 * E * (288 * (F * δ) + 8 * (F * (1 / 2 : ℝ) ^ (K + 1)) +
        60 * (E * (Cs * (Cd * P) * qm))) := by ring
  have h5 : 0 ≤ A ^ 2 * E * (288 * (F * δ) + 8 * (F * (1 / 2 : ℝ) ^ (K + 1)) +
      60 * (E * (Cs * (Cd * P) * qm))) := by
    have ha := mul_nonneg hF hδ0
    have hb := mul_nonneg hF hh
    have hc := mul_nonneg hE hW
    exact mul_nonneg (mul_nonneg (sq_nonneg A) hE) (by linarith only [ha, hb, hc])
  linarith only [h3, h4, h5]

/-! ## Section 1 (`SGC1`). The decay across stride groups in closed form -/

/-- **`SGC1` (`hessKernel_strideGroups_decay_closedForm`).** THE HESSIAN KERNEL ACROSS `K`
    STRIDE GROUPS OF CUSHION `mc`, IN CLOSED FORM: for a radius `R` that holds the `K` groups,
    FROM the two numerical conditions `C_δ β (2R+1)^4 q_eff^(mc+1) ≤ δ_max ≤ 1` and
    `14 (2R+1)^4 exp(−c_gain β/4) ≤ 1`, the entry at `(z₀, μ)` and at every coarse link whose
    two blocks lie farther than `R` from `z₀` is at most
    `(a_ker β)² E (F + E) (C_ε (2R+1)^4 q_eff^mc + 288 δ_max + 8 (1/2)^(K+1))`. -/
theorem hessKernel_strideGroups_decay_closedForm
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
        (z₀ : Site4D Nc) (μ : Fin 4) (mc : ℕ) {K R : ℕ} (_hK : 1 ≤ K)
        (_hR : (K + 1) * (D₀ + 2) * (mc + 1 + 9) + (mc + 1) + D₀ + 8 ≤ R)
        {β : ℝ} (_hβ : β_c ≤ β) (X : rangeTangent L) {δ_max : ℝ}
        (_hδ0 : 0 ≤ δ_max) (_hδ1 : δ_max ≤ 1)
        (_hslope : C_δ * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * q_eff ^ (mc + 1) ≤ δ_max)
        (_hrough : 14 * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)) ≤ 1)
        (e' : Link4D Nc)
        (_hfar₁ : R < siteInfDist z₀ e'.1)
        (_hfar₂ : R < siteInfDist z₀ (shiftSite4D e'.1 e'.2)),
        |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
            ((z₀, μ) : Link4D Nc) e'| ≤
          (a_ker * β) ^ 2 *
            (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
            (C_ε * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * q_eff ^ mc + 288 * δ_max +
              8 * (1 / 2 : ℝ) ^ (K + 1)) := by
  obtain ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, hrsf_pos, hrm100, _, _, hD₀_pos,
      hcg_pos, hTc_pos, hβc_1, hkd⟩ := hessKernel_strideGroups_decay L ha_pos ha_max
  obtain ⟨hq_nn, hq_lt1, hq_le⟩ := annulusCleanContractionRatio_beta_independent L ha_pos
  let q_eff : ℝ := max (Real.sqrt (annulusCleanContractionRatio L a_ker)) (1 / 2)
  have hqeff_pos : 0 < q_eff := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hqeff_lt1 : q_eff < 1 :=
    max_lt ((Real.sqrt_lt_sqrt hq_nn hq_lt1).trans_eq Real.sqrt_one) (by norm_num)
  have hd_pos : 0 < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  obtain ⟨Cℓ, hCℓ_def⟩ : ∃ x : ℝ,
      x = 54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker := ⟨_, rfl⟩
  obtain ⟨Clam, hClam_def⟩ : ∃ x : ℝ,
      x = 72 * Real.sqrt (L.repDim : ℝ) + 480 * Real.sqrt (L.repDim : ℝ) * a_ker := ⟨_, rfl⟩
  obtain ⟨Cκ, hCκ_def⟩ : ∃ x : ℝ,
      x = (1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker := ⟨_, rfl⟩
  have hCκ_pos : 0 < Cκ := by rw [hCκ_def]; positivity
  have hCℓ_pos : 0 < Cℓ := by
    have hck := cleanStapledKerCrossConst_pos L; rw [hCℓ_def]; positivity
  have hClam_pos : 0 < Clam := by rw [hClam_def]; positivity
  obtain ⟨Cdim, hCdim_def⟩ : ∃ x : ℝ, x = ((49 * blockFibreLieDim L : ℕ) : ℝ) := ⟨_, rfl⟩
  have hCdim_nn : 0 ≤ Cdim := by rw [hCdim_def]; exact Nat.cast_nonneg _
  have hCdim1_pos : 0 < Cdim + 1 := by linarith only [hCdim_nn]
  obtain ⟨C_s, hCs_def⟩ : ∃ x : ℝ, x = Cℓ * Clam / Cκ ^ 2 := ⟨_, rfl⟩
  have hCs_pos : 0 < C_s := by rw [hCs_def]; positivity
  obtain ⟨C_δ, hCδ_def⟩ : ∃ x : ℝ, x = 4 * (Cℓ / Cκ) * Clam * r_sf * (Cdim + 1) := ⟨_, rfl⟩
  have hCδ_pos : 0 < C_δ := by rw [hCδ_def]; positivity
  obtain ⟨C_ε, hCε_def⟩ : ∃ x : ℝ, x = 60 * C_s * Real.sqrt Cdim + 1 := ⟨_, rfl⟩
  have hCε_pos : 0 < C_ε := by
    have h := Real.sqrt_nonneg Cdim
    rw [hCε_def]; positivity
  refine ⟨D₀, c_gain, β_c, C_δ, C_ε, q_eff, hD₀_pos, hcg_pos, hβc_1, hCδ_pos, hCε_pos,
    hqeff_pos, hqeff_lt1, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ mc K R hK hR β hβ X δ_max hδ0 hδ1 hslope hrough e' hfar₁ hfar₂
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβc_1.trans hβ)
  let idx : ℕ → ℕ := fun i ↦ (i + 1) * (D₀ + 2)
  have h0_idx : D₀ + 2 ≤ idx 0 := by dsimp [idx]; omega
  have hstep_idx : ∀ j : ℕ, idx j + (D₀ + 2) ≤ idx (j + 1) := fun j ↦
    le_of_eq (by dsimp [idx]; ring)
  have hidx_le : ∀ i : ℕ, i < K + 1 →
      idx i * (mc + 1 + 9) ≤ (K + 1) * (D₀ + 2) * (mc + 1 + 9) := fun i hi ↦ by
    have hi1 : i + 1 ≤ K + 1 := by omega
    dsimp [idx]
    exact Nat.mul_le_mul_right (mc + 1 + 9) (Nat.mul_le_mul_right (D₀ + 2) hi1)
  let g : ℝ := ((2 * R + 1 : ℕ) : ℝ) ^ 4
  have hg_nn : 0 ≤ g := pow_nonneg (Nat.cast_nonneg _) 4
  -- the collars of the groups lie in the ball of radius `R`
  have hsub_ball0 : regCollarBlocks Nc (D₀ + 4)
      (regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1))) ⊆
      concentricBlockBall4D z₀ R := by
    intro w hw
    obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hw
    obtain ⟨_, x, hx, hyx⟩ := Finset.mem_filter.mp hy
    have hzx := (Finset.mem_filter.mp hx).2.2
    rw [siteInfDist_symm w y] at hwy
    rw [siteInfDist_symm y x] at hyx
    have h1 := siteInfDist_triangle z₀ x y
    have h2 := siteInfDist_triangle z₀ y w
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
    omega
  have hsub_ball_i : ∀ i < K,
      regCollarBlocks Nc (D₀ + 4)
        (regCollarBlocks Nc 3 (strideShellGroup4D z₀ (mc + 1) (idx i))) ⊆
        concentricBlockBall4D z₀ R := by
    intro i hi w hw
    obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hw
    obtain ⟨_, x, hx, hyx⟩ := Finset.mem_filter.mp hy
    have hzx := (Finset.mem_filter.mp hx).2.2
    rw [siteInfDist_symm w y] at hwy
    rw [siteInfDist_symm y x] at hyx
    have h1 := siteInfDist_triangle z₀ x y
    have h2 := siteInfDist_triangle z₀ y w
    have hidx := hidx_le i (by omega)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
    omega
  have hg₀ : ((regCollarBlocks Nc 3
      (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1))).card : ℝ) ≤ g := by
    have hs : regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1)) ⊆
        concentricBlockBall4D z₀ R := fun w hw ↦ by
      obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hw
      have hzy := (Finset.mem_filter.mp hy).2.2
      rw [siteInfDist_symm w y] at hwy
      have h1 := siteInfDist_triangle z₀ y w
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      omega
    have hc := (Finset.card_le_card hs).trans (card_concentricBlockBall4D_le_crps z₀ R)
    dsimp [g]; exact_mod_cast hc
  have hg : ∀ i < K,
      ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ (mc + 1) (idx i))).card : ℝ) ≤ g := by
    intro i hi
    have hs : regCollarBlocks Nc 3 (strideShellGroup4D z₀ (mc + 1) (idx i)) ⊆
        concentricBlockBall4D z₀ R := fun w hw ↦ by
      obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hw
      have hzy := (Finset.mem_filter.mp hy).2.2
      rw [siteInfDist_symm w y] at hwy
      have h1 := siteInfDist_triangle z₀ y w
      have hidx := hidx_le i (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      omega
    have hc := (Finset.card_le_card hs).trans (card_concentricBlockBall4D_le_crps z₀ R)
    dsimp [g]; exact_mod_cast hc
  -- the slice of the ball of radius `R`
  have hS_nest : ∀ e : Link4D Nf,
      nestedBallAnnulusLinkSlice4D hNf z₀ (mc + 1) idx (K + 1) e →
      regNonTreeLinkSet hNf (concentricBlockBall4D z₀ R) e := by
    intro e ⟨hnt, hmem⟩
    obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [hK'] at hmem
    change fineBlock4D hNf e.1 ∈
      Finset.univ.filter (fun z ↦ siteInfDist z₀ z ≤ idx K' * (mc + 1 + 9) + (mc + 1) + 3)
      at hmem
    have hd := (Finset.mem_filter.mp hmem).2
    have hidx := hidx_le K' (by omega)
    refine And.intro hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    omega
  have hS₀ : ∀ e : Link4D Nf,
      e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
      fineBlock4D hNf e.1 ∈
        regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
          (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1))) →
      regNonTreeLinkSet hNf (concentricBlockBall4D z₀ R) e := by
    intro e hnt he
    exact And.intro hnt
      (hsub_ball0 (regCollarBlocks_mono_crps _ (Nat.le_add_right D₀ 4) he))
  have hS_i : ∀ i < K, ∀ e : Link4D Nf,
      e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
      fineBlock4D hNf e.1 ∈
        regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
          (strideShellGroup4D z₀ (mc + 1) (idx i))) →
      regNonTreeLinkSet hNf (concentricBlockBall4D z₀ R) e := by
    intro i hi e hnt he
    exact And.intro hnt
      (hsub_ball_i i hi (regCollarBlocks_mono_crps _ (Nat.le_add_right D₀ 4) he))
  -- the ratios of the chart constants
  have hκ_ge : Cκ * β ≤ kappaStapledChart L a_ker β := by
    have hkr_pos : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
    rw [hCκ_def]; unfold kappaStapledChart; linarith only [hkr_pos]
  have hκ_pos : 0 < kappaStapledChart L a_ker β :=
    lt_of_lt_of_le (mul_pos hCκ_pos hβ_pos) hκ_ge
  have hℓ_eq : annulusCleanCrossConst L (a_ker * β) β = Cℓ * β := by
    rw [hCℓ_def]; unfold annulusCleanCrossConst; ring
  have hrat_le : annulusCleanCrossConst L (a_ker * β) β / kappaStapledChart L a_ker β ≤
      Cℓ / Cκ := by
    rw [hℓ_eq]
    have h1 : (Cℓ * β) / kappaStapledChart L a_ker β ≤ (Cℓ * β) / (Cκ * β) :=
      div_le_div_of_nonneg_left (mul_nonneg hCℓ_pos.le hβ_pos.le) (mul_pos hCκ_pos hβ_pos)
        hκ_ge
    refine h1.trans_eq ?_
    field_simp [hβ_pos.ne', hCκ_pos.ne']
  have hrat_nn : 0 ≤ annulusCleanCrossConst L (a_ker * β) β / kappaStapledChart L a_ker β := by
    rw [hℓ_eq]
    exact div_nonneg (mul_nonneg hCℓ_pos.le hβ_pos.le) hκ_pos.le
  have hrate : ∀ n : ℕ,
      Real.sqrt (((annulusCleanCrossConst L (a_ker * β) β) ^ 2 /
        ((annulusCleanCrossConst L (a_ker * β) β) ^ 2 +
          (kappaStapledChart L a_ker β) ^ 2)) ^ n) ≤ q_eff ^ n := fun n ↦ by
    have h1 := pow_le_pow_left₀
      (div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (hq_le hβ_pos.le) n
    calc Real.sqrt (((annulusCleanCrossConst L (a_ker * β) β) ^ 2 /
            ((annulusCleanCrossConst L (a_ker * β) β) ^ 2 +
              (kappaStapledChart L a_ker β) ^ 2)) ^ n)
        ≤ Real.sqrt (annulusCleanContractionRatio L a_ker ^ n) := Real.sqrt_le_sqrt h1
      _ = (Real.sqrt (annulusCleanContractionRatio L a_ker)) ^ n := sqrt_pow_crps hq_nn n
      _ ≤ q_eff ^ n := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) n
  have hP_nn : 0 ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg _) 4
  -- the slopes of the groups
  have hδ_le_all : ∀ i < K,
      let r_in := idx i * ((mc + 1) + 9)
      let D_i := annulusShellDim4D L hNf z₀ r_in ((mc + 1) + 1)
      let κ_m := kappaStapledChart L a_ker β
      let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
      let lam_i := (72 * Real.sqrt (L.repDim : ℝ) * β +
        480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_i 0 : ℝ)
      2 * (chainSlopeConst κ_m ℓ_c lam_i (mc + 1) *
          (Real.sqrt (D_i ((mc + 1) + 1) : ℝ) * (2 * r_sf))) ≤ δ_max := by
    intro i hi r_in D_i κ_m ℓ_c lam_i
    have hr_in_le : r_in + ((mc + 1) + 1) ≤ R := by
      have hidx := hidx_le i (by omega)
      dsimp only [r_in]
      omega
    have hD0 := annulusShellDim4D_le_ball_crps L hNf z₀ r_in (mc + 1) 0 R hr_in_le
    have hDn := annulusShellDim4D_le_ball_crps L hNf z₀ r_in (mc + 1) ((mc + 1) + 1) R hr_in_le
    have hsqrt_prod : Real.sqrt (D_i 0 : ℝ) * Real.sqrt (D_i ((mc + 1) + 1) : ℝ) ≤
        Cdim * ((2 * R + 1 : ℕ) : ℝ) ^ 4 := by
      rw [hCdim_def]
      have hm1 := mul_le_mul (Real.sqrt_le_sqrt hD0) (Real.sqrt_le_sqrt hDn)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact hm1.trans_eq (Real.mul_self_sqrt (by positivity))
    have hlam_eq : lam_i = Clam * β * Real.sqrt (D_i 0 : ℝ) := by
      dsimp [lam_i]; rw [hClam_def]; ring
    have hrew : 2 * (chainSlopeConst κ_m ℓ_c lam_i (mc + 1) *
          (Real.sqrt (D_i ((mc + 1) + 1) : ℝ) * (2 * r_sf))) =
        4 * (ℓ_c / κ_m) * Clam * r_sf * β *
          (Real.sqrt (D_i 0 : ℝ) * Real.sqrt (D_i ((mc + 1) + 1) : ℝ)) *
          Real.sqrt ((ℓ_c ^ 2 / (ℓ_c ^ 2 + κ_m ^ 2)) ^ (mc + 1)) := by
      dsimp [κ_m, ℓ_c]
      rw [hlam_eq]; unfold chainSlopeConst; ring
    rw [hrew]
    have hA0 : 0 ≤ 4 * (ℓ_c / κ_m) * Clam * r_sf * β :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hrat_nn) hClam_pos.le)
        hrsf_pos.le) hβ_pos.le
    have hA1 : 0 ≤ 4 * (Cℓ / Cκ) * Clam * r_sf * β := by positivity
    have h1 : 4 * (ℓ_c / κ_m) * Clam * r_sf * β ≤ 4 * (Cℓ / Cκ) * Clam * r_sf * β := by
      have ha : ℓ_c / κ_m ≤ Cℓ / Cκ := hrat_le
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 4)) hClam_pos.le)
          hrsf_pos.le) hβ_pos.le
      exact hm
    have hB0 : 0 ≤ Real.sqrt (D_i 0 : ℝ) * Real.sqrt (D_i ((mc + 1) + 1) : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h12 := mul_le_mul h1 hsqrt_prod hB0 hA1
    have h12nn : 0 ≤ 4 * (Cℓ / Cκ) * Clam * r_sf * β * (Cdim * ((2 * R + 1 : ℕ) : ℝ) ^ 4) :=
      mul_nonneg hA1 (mul_nonneg hCdim_nn hP_nn)
    have h123 := mul_le_mul h12 (hrate (mc + 1)) (Real.sqrt_nonneg _) h12nn
    have hextra : 0 ≤ 4 * (Cℓ / Cκ) * Clam * r_sf * β *
        (((2 * R + 1 : ℕ) : ℝ) ^ 4 * q_eff ^ (mc + 1)) :=
      mul_nonneg hA1 (mul_nonneg hP_nn (pow_nonneg hqeff_pos.le _))
    have heq : C_δ * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * q_eff ^ (mc + 1) =
        4 * (Cℓ / Cκ) * Clam * r_sf * β * (Cdim * ((2 * R + 1 : ℕ) : ℝ) ^ 4) *
            q_eff ^ (mc + 1) +
          4 * (Cℓ / Cκ) * Clam * r_sf * β *
            (((2 * R + 1 : ℕ) : ℝ) ^ 4 * q_eff ^ (mc + 1)) := by
      rw [hCδ_def]; ring
    linarith only [h123, hextra, heq, hslope]
  -- the rough weight of a group
  obtain ⟨he3, hexp36⟩ := exp_mul_exp_sub_one_le hδ0 hδ1
  have hge : 0 ≤ g * Real.exp (-(c_gain * β / 4)) := mul_nonneg hg_nn (Real.exp_pos _).le
  have hθ_half : (1 + 2 * Real.exp δ_max) * (g * Real.exp (-(c_gain * β / 4))) ≤ 1 / 2 := by
    have h7 : (1 + 2 * Real.exp δ_max) * (g * Real.exp (-(c_gain * β / 4))) ≤
        7 * (g * Real.exp (-(c_gain * β / 4))) :=
      mul_le_mul_of_nonneg_right (by linarith only [he3]) hge
    have hr : 14 * g * Real.exp (-(c_gain * β / 4)) ≤ 1 := hrough
    linarith only [h7, hr]
  have hpr0 : 0 ≤ (1 + 2 * Real.exp δ_max) * (g * Real.exp (-(c_gain * β / 4))) :=
    mul_nonneg (by linarith only [(Real.exp_pos δ_max).le]) hge
  -- the far link lies off the slice
  have hoff : ∀ ℓ' : Link4D Nf,
      (fineBlock4D hNf ℓ'.1 = e'.1 ∨ fineBlock4D hNf ℓ'.1 = shiftSite4D e'.1 e'.2) →
      ¬ regNonTreeLinkSet hNf (concentricBlockBall4D z₀ R) ℓ' := by
    intro ℓ' hℓ' hS
    obtain ⟨_, hmem⟩ := hS
    have hd := (Finset.mem_filter.mp hmem).2
    rcases hℓ' with h | h
    · rw [h] at hd; omega
    · rw [h] at hd; omega
  have hne : e' ≠ ((z₀, μ) : Link4D Nc) := by
    intro h
    have h0 : siteInfDist z₀ e'.1 = 0 := by rw [h]; exact siteInfDist_self z₀
    omega
  have hdec := hkd hNf z₀ μ mc h0_idx hstep_idx K hg₀ hg
    (regNonTreeLinkSet hNf (concentricBlockBall4D z₀ R)) hS_nest hS₀ hS_i hβ X hδ0
    hδ_le_all hθ_half e' hoff hne
  -- the constants of the centre
  let κ : ℝ := kappaStapledChart L a_ker β
  let T : ℝ := chainSlopeConst κ (annulusCleanCrossConst L (a_ker * β) β)
    ((72 * Real.sqrt (L.repDim : ℝ) * β + 480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) *
      Real.sqrt ((annulusShellDim4D L hNf z₀ 0 ((mc + 1) + 1) 0 : ℕ) : ℝ)) mc
  have hE_nn : 0 ≤ entrySum (X.1 * 1) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hF_nn : 0 ≤ frobNorm (X.1 * 1) := frobNorm_nonneg _
  have hcs_raw := chainSlopeConst_div_kappa_le_betaFree L ha_pos hβ_pos
    (D₀ := ((annulusShellDim4D L hNf z₀ 0 ((mc + 1) + 1) 0 : ℕ) : ℝ)) mc
  have hcs : T / κ ≤ C_s *
      Real.sqrt ((annulusShellDim4D L hNf z₀ 0 ((mc + 1) + 1) 0 : ℕ) : ℝ) *
      Real.sqrt (annulusCleanContractionRatio L a_ker ^ mc) := by
    rw [hCs_def, hCℓ_def, hClam_def, hCκ_def]
    exact hcs_raw
  have hD0_sqrt : Real.sqrt ((annulusShellDim4D L hNf z₀ 0 ((mc + 1) + 1) 0 : ℕ) : ℝ) ≤
      Real.sqrt Cdim * ((2 * R + 1 : ℕ) : ℝ) ^ 4 := by
    have hD := annulusShellDim4D_le_ball_crps L hNf z₀ 0 (mc + 1) 0 R (by omega)
    have hsq := Real.sqrt_le_sqrt hD
    rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hsq
    have hpow2 : Real.sqrt (((2 * R + 1 : ℕ) : ℝ) ^ 4) = ((2 * R + 1 : ℕ) : ℝ) ^ 2 := by
      have h4 : (((2 * R + 1 : ℕ) : ℝ) ^ 4) = (((2 * R + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      rw [h4, Real.sqrt_sq (sq_nonneg _)]
    rw [hpow2] at hsq
    have h1 : (1 : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * R + 1 by omega)
    have h2_le_4 : ((2 * R + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 4 := by
      have hsq1 : (1 : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 2 := by nlinarith only [h1]
      nlinarith only [hsq1]
    rw [hCdim_def]
    exact hsq.trans (mul_le_mul_of_nonneg_left h2_le_4 (Real.sqrt_nonneg _))
  have hq_pow : Real.sqrt (annulusCleanContractionRatio L a_ker ^ mc) ≤ q_eff ^ mc := by
    rw [sqrt_pow_crps hq_nn mc]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) mc
  have hT_le : T / κ ≤ C_s * (Real.sqrt Cdim * ((2 * R + 1 : ℕ) : ℝ) ^ 4) * q_eff ^ mc :=
    hcs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hD0_sqrt hCs_pos.le) hq_pow
      (Real.sqrt_nonneg _)
      (mul_nonneg hCs_pos.le (mul_nonneg (Real.sqrt_nonneg _) hP_nn)))
  have harith := stride_arith_sgc (A := |a_ker * β|) (E := entrySum (X.1 * 1))
    (F := frobNorm (X.1 * 1)) (T := T / κ) (P := ((2 * R + 1 : ℕ) : ℝ) ^ 4)
    (qm := q_eff ^ mc) (δ := δ_max)
    (pr := (1 + 2 * Real.exp δ_max) * (g * Real.exp (-(c_gain * β / 4))))
    (Cs := C_s) (Cd := Real.sqrt Cdim) (K := K)
    (abs_nonneg _) hE_nn hF_nn hCs_pos.le (Real.sqrt_nonneg _) hP_nn
    (pow_nonneg hqeff_pos.le mc) hT_le hδ0 hexp36 hpr0 hθ_half
  have hbound : 2 * (2 * ((15 * |a_ker * β| * frobNorm (X.1 * 1)) * T / κ) +
        4 * (|a_ker * β| * entrySum (X.1 * 1)) *
          (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
            ((1 + 2 * Real.exp δ_max) * (g * Real.exp (-(c_gain * β / 4)))) ^ (K + 1))) *
        (|a_ker * β| * entrySum (X.1 * 1)) ≤
      (a_ker * β) ^ 2 *
        (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
        (C_ε * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * q_eff ^ mc + 288 * δ_max +
          8 * (1 / 2 : ℝ) ^ (K + 1)) := by
    have hA_sq : |a_ker * β| ^ 2 = (a_ker * β) ^ 2 := sq_abs _
    have hrew : (15 * |a_ker * β| * frobNorm (X.1 * 1)) * T / κ =
        15 * |a_ker * β| * frobNorm (X.1 * 1) * (T / κ) := mul_div_assoc _ _ _
    rw [hrew, ← hA_sq]
    refine harith.trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (sq_nonneg _) (mul_nonneg hE_nn (add_nonneg hF_nn hE_nn))))
    have hPq : 0 ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 4 * q_eff ^ mc :=
      mul_nonneg hP_nn (pow_nonneg hqeff_pos.le mc)
    have heq : C_ε * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * q_eff ^ mc =
        60 * C_s * Real.sqrt Cdim * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * q_eff ^ mc +
          ((2 * R + 1 : ℕ) : ℝ) ^ 4 * q_eff ^ mc := by
      rw [hCε_def]; ring
    linarith only [heq, hPq]
  exact le_trans hdec hbound

/-! ## Section 2 (`SGC2`). The coefficient of the squared norm across stride groups -/

/-- **`SGC2` (`abs_hessKernel_total_le_of_far_layer_strideGroups`).** THE COEFFICIENT OF THE
    SQUARED NORM ACROSS `K` STRIDE GROUPS: FROM one layer `t` of the direction `μ` whose
    coordinate and the next lie farther than `R` from `0` on the circle and the two numerical
    conditions of `SGC1`, the total of the kernel of the Hessian form of the direction `μ` is
    at most the side times the number of sites times the closed form of `SGC1`. -/
theorem abs_hessKernel_total_le_of_far_layer_strideGroups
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
        (μ : Fin 4) (mc : ℕ) {K R : ℕ} (_hK : 1 ≤ K)
        (_hR : (K + 1) * (D₀ + 2) * (mc + 1 + 9) + (mc + 1) + D₀ + 8 ≤ R)
        {β : ℝ} (_hβ : β_c ≤ β) (X : rangeTangent L) {δ_max : ℝ}
        (_hδ0 : 0 ≤ δ_max) (_hδ1 : δ_max ≤ 1)
        (_hslope : C_δ * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * q_eff ^ (mc + 1) ≤ δ_max)
        (_hrough : 14 * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)) ≤ 1)
        (t : ZMod (Nc μ))
        (_ht : R < torusCoordDist (Nc μ) 0 t)
        (_ht1 : R < torusCoordDist (Nc μ) 0 (t + 1)),
        |∑ z : Site4D Nc, dirKernel
            (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X))
            μ z| ≤
          (Nc μ : ℝ) * ((Fintype.card (Site4D Nc) : ℝ) *
            ((a_ker * β) ^ 2 *
              (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
              (C_ε * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * q_eff ^ mc + 288 * δ_max +
                8 * (1 / 2 : ℝ) ^ (K + 1)))) := by
  obtain ⟨D₀, c_gain, β_c, C_δ, C_ε, q_eff, hD, hcg, hβ1, hCδ, hCε, hq0, hq1, hball⟩ :=
    hessKernel_strideGroups_decay_closedForm L ha_pos ha_max
  refine ⟨D₀, c_gain, β_c, C_δ, C_ε, q_eff, hD, hcg, hβ1, hCδ, hCε, hq0, hq1, ?_⟩
  intro Nc Nf _ _ hNf μ mc K R hK hR β hβ X δ_max hδ0 hδ1 hslope hrough t ht ht1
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
  refine abs_sum_dirKernel_le_of_layer_bound _
    (fun φ e' ↦ hessKernel_gaugeNull (carrierRange L) hNf (continuous_matrixPlaq L)
      (fun h u ↦ charPlaq_conj (carrierRange L) (carrierRangeRep L) h u) (a_ker * β) β
      (simpleGroupOneParamRegular L X) φ e') μ t hb0 ?_
  intro z hz
  have h1 : R < siteInfDist (0 : Site4D Nc) z := by
    have h := torusCoordDist_zero_le_siteInfDist μ z
    rw [hz] at h
    exact lt_of_lt_of_le ht h
  have h2 : R < siteInfDist (0 : Site4D Nc) (shiftSite4D z μ) := by
    have h := torusCoordDist_zero_le_siteInfDist μ (shiftSite4D z μ)
    have hs : shiftSite4D z μ μ = t + 1 := by
      unfold shiftSite4D
      rw [Function.update_self, hz]
    rw [hs] at h
    exact lt_of_lt_of_le ht1 h
  exact hball hNf (0 : Site4D Nc) μ mc hK hR hβ X hδ0 hδ1 hslope hrough
    ((z, μ) : Link4D Nc) h1 h2

end

end Aperanton.HessianKernelStrideGroupDecayInClosedForm4D
