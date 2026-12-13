/-
  Aperanton.HessianKernelBoundAtEveryDistanceFromOneFixedBall4D
  The Hessian kernel of the integrated slice at two coarse links is bounded, at EVERY distance
  beyond one ball and on EVERY doubled torus, by the shield of that one ball: exponentially
  small in the ball's radius, for every radius up to a constant times the coupling.
-/
import Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D

set_option linter.style.header false

/-!
# The Hessian kernel at every distance, from the shield of one fixed ball

* `HKB0` (`decay_arith_hkb`). The arithmetic of the bound.
* `HKB1` (`hessKernel_abs_le_of_far_oneBall`). There are `D_sh, c_sw, β_sh, C_sh, θ_sh`
  (`θ_sh < 1`, free of the coupling and of the torus) such that on every doubled torus, for
  every radius `1 ≤ ρ ≤ c_sw β`, every coupling `β ≥ β_sh`, every tangent vector `X` and EVERY
  coarse link `e'` whose two blocks lie farther than `ρ + D_sh` from `z₀`,
  `|hessKernel((z₀, μ), e')| ≤ (a_ker β)² E (F + E) C_sh θ_sh^ρ`, `E = entrySum X`,
  `F = ‖X‖`. The one ball is the ball of radius `ρ + D_sh` around `z₀`; its collar holds
  `(2 ρ + 9)^4` cells whatever the distance of `e'` and whatever the size of the torus, so no
  count of cells grows with either. The bound falls with `ρ` up to `ρ = c_sw β` and is flat
  beyond: at a distance above `c_sw β + D_sh` it reads `θ_sh^(c_sw β)`.
-/

set_option autoImplicit false

namespace Aperanton.HessianKernelBoundAtEveryDistanceFromOneFixedBall4D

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
open private annulusShellDim4D_zero_le_oswp3 poly_pow_le_const_mul_mid_pow_oswp3 from
  Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

noncomputable section

/-! ## Section 0 (`HKB0`). The arithmetic of the bound -/

/-- **`HKB0` (`decay_arith_hkb`).** The slope term and the pocket term of one ball, each at
    most a power of `r`, add to the closed form. -/
private lemma decay_arith_hkb {A E F T P ex Cs Cd r Cp θp rm : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hF : 0 ≤ F) (hP : 0 ≤ P) (hCs : 0 ≤ Cs) (hCd : 0 ≤ Cd)
    (hr : 0 < r) (hT : T ≤ Cs * (Cd * P) * rm) (hex : ex ≤ rm) (hrm : 0 ≤ rm)
    (hPr : P * (rm * r) ≤ Cp * θp) :
    2 * (2 * (15 * A * F * T) + 4 * (A * E) * P * ex) * (A * E) ≤
      A ^ 2 * (E * (F + E)) * ((60 * Cs * Cd + 8) * Cp / r * θp) := by
  have hAF : 0 ≤ 15 * A * F := mul_nonneg (mul_nonneg (by norm_num) hA) hF
  have hAEP : 0 ≤ 4 * (A * E) * P :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hA hE)) hP
  have h1 : 15 * A * F * T ≤ 15 * A * F * (Cs * (Cd * P) * rm) :=
    mul_le_mul_of_nonneg_left hT hAF
  have h2 : 4 * (A * E) * P * ex ≤ 4 * (A * E) * P * rm :=
    mul_le_mul_of_nonneg_left hex hAEP
  have h3 : P * rm ≤ Cp * θp / r := by
    rw [le_div_iff₀ hr, mul_assoc]
    exact hPr
  have hQ : 0 ≤ P * rm := mul_nonneg hP hrm
  have hCC : 0 ≤ Cs * Cd := mul_nonneg hCs hCd
  have h4 : 60 * F * Cs * Cd + 8 * E ≤ (F + E) * (60 * Cs * Cd + 8) := by
    nlinarith only [mul_nonneg hE hCC, hF]
  have h4nn : 0 ≤ (F + E) * (60 * Cs * Cd + 8) :=
    mul_nonneg (add_nonneg hF hE) (by linarith only [hCC])
  have h5 : 2 * (2 * (15 * A * F * T) + 4 * (A * E) * P * ex) * (A * E) ≤
      2 * (2 * (15 * A * F * (Cs * (Cd * P) * rm)) + 4 * (A * E) * P * rm) * (A * E) :=
    mul_le_mul_of_nonneg_right (by linarith only [h1, h2]) (mul_nonneg hA hE)
  have h6 : 2 * (2 * (15 * A * F * (Cs * (Cd * P) * rm)) + 4 * (A * E) * P * rm) * (A * E) =
      A ^ 2 * E * ((60 * F * Cs * Cd + 8 * E) * (P * rm)) := by ring
  have h7 : (60 * F * Cs * Cd + 8 * E) * (P * rm) ≤
      ((F + E) * (60 * Cs * Cd + 8)) * (Cp * θp / r) :=
    mul_le_mul h4 h3 hQ h4nn
  have h8 : 0 ≤ A ^ 2 * E := mul_nonneg (sq_nonneg A) hE
  calc 2 * (2 * (15 * A * F * T) + 4 * (A * E) * P * ex) * (A * E)
      ≤ 2 * (2 * (15 * A * F * (Cs * (Cd * P) * rm)) + 4 * (A * E) * P * rm) * (A * E) := h5
    _ = A ^ 2 * E * ((60 * F * Cs * Cd + 8 * E) * (P * rm)) := h6
    _ ≤ A ^ 2 * E * (((F + E) * (60 * Cs * Cd + 8)) * (Cp * θp / r)) :=
        mul_le_mul_of_nonneg_left h7 h8
    _ = A ^ 2 * (E * (F + E)) * ((60 * Cs * Cd + 8) * Cp / r * θp) := by ring

/-! ## Section 1 (`HKB1`). The Hessian kernel beyond one ball -/

/-- **`HKB1` (`hessKernel_abs_le_of_far_oneBall`).** THE HESSIAN KERNEL AT EVERY DISTANCE
    BEYOND ONE BALL, ON EVERY DOUBLED TORUS: the shield of the ball of radius `ρ + D_sh` around
    `z₀` bounds the entry at `(z₀, μ)` and at every coarse link whose two blocks lie off the
    ball, with the rate `θ_sh^ρ`, for every radius `1 ≤ ρ ≤ c_sw β`. -/
theorem hessKernel_abs_le_of_far_oneBall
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
        (z₀ : Site4D Nc) (μ : Fin 4) {ρ : ℕ} (_hρ : 1 ≤ ρ)
        {β : ℝ} (_hβ : β_sh ≤ β) (_hρ_sw : (ρ : ℝ) ≤ c_sw * β)
        (X : rangeTangent L) (e' : Link4D Nc)
        (_hfar₁ : ρ + D_sh < siteInfDist z₀ e'.1)
        (_hfar₂ : ρ + D_sh < siteInfDist z₀ (shiftSite4D e'.1 e'.2)),
        |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
            ((z₀, μ) : Link4D Nc) e'| ≤
          (a_ker * β) ^ 2 *
            (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
            (C_sh * θ_sh ^ ρ) := by
  obtain ⟨r_sf, D₀, c_gain, T_c_max, β_c, hrsf_pos, hrm100, hD₀_pos, hcg_pos, hTc_pos, hβc_1,
      hkf⟩ := kernelForce_cov_decay_all_outsides L ha_pos ha_max
  obtain ⟨hq_nn, hq_lt1, _⟩ := annulusCleanContractionRatio_beta_independent L ha_pos
  let q_clean : ℝ := annulusCleanContractionRatio L a_ker
  have hsq_lt1 : Real.sqrt q_clean < 1 :=
    (Real.sqrt_lt_sqrt hq_nn hq_lt1).trans_eq Real.sqrt_one
  let r_clean : ℝ := max (Real.sqrt q_clean) (Real.exp (-2))
  have hr_pos : 0 < r_clean := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hr_lt1 : r_clean < 1 :=
    max_lt hsq_lt1 (Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0))
  obtain ⟨C_poly, hCpoly_pos, hCpoly_le⟩ := poly_pow_le_const_mul_mid_pow_oswp3 hr_pos hr_lt1
  let θ_sh : ℝ := (1 + r_clean) / 2
  have hθ_pos : 0 < θ_sh := by dsimp [θ_sh]; linarith only [hr_pos]
  have hθ_lt1 : θ_sh < 1 := by dsimp [θ_sh]; linarith only [hr_lt1]
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  have hd_pos : 0 < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  let C_slope : ℝ :=
    (54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker) *
      (72 * Real.sqrt (L.repDim : ℝ) + 480 * Real.sqrt (L.repDim : ℝ) * a_ker) /
      ((1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker) ^ 2
  have hCslope_pos : 0 < C_slope := by
    have hck := cleanStapledKerCrossConst_pos L
    dsimp [C_slope]; positivity
  let C_dim : ℝ := Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ)
  have hCdim_nn : 0 ≤ C_dim := Real.sqrt_nonneg _
  let C_sh : ℝ := (60 * C_slope * C_dim + 8) * C_poly / r_clean
  have hCsh_pos : 0 < C_sh := by
    have h1 : 0 ≤ 60 * C_slope * C_dim :=
      mul_nonneg (mul_nonneg (by norm_num) hCslope_pos.le) hCdim_nn
    exact div_pos (mul_pos (by linarith only [h1]) hCpoly_pos) hr_pos
  refine ⟨D₀ + 4, c_gain / 8, β_c, C_sh, θ_sh, Nat.succ_pos _, div_pos hcg_pos (by norm_num),
    hβc_1, hCsh_pos, hθ_pos, hθ_lt1, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ ρ hρ β hβ hρ_sw X e' hfar₁ hfar₂
  obtain ⟨m, rfl⟩ : ∃ m, ρ = m + 1 := ⟨ρ - 1, by omega⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβc_1.trans hβ)
  have hoff : ∀ ℓ' : Link4D Nf,
      (fineBlock4D hNf ℓ'.1 = e'.1 ∨ fineBlock4D hNf ℓ'.1 = shiftSite4D e'.1 e'.2) →
      ¬ regNonTreeLinkSet hNf (concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4))) ℓ' := by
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
  have hplaq : ∀ P_c : Plaquette4D Nc,
      pairDeficit L.carrier.rep 1
        (plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) P_c) ≤ 0 := fun P_c ↦ by
    have h1' : plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) P_c = 1 := by
      simp [plaquetteHolonomy4D]
    rw [h1', pairDeficit_self]
  have hΦc : Continuous (fun U' : Link4D Nf → G ↦
      stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) (fun ℓ ↦ carrierOnto L (U' ℓ)) e' 1) :=
    (continuous_stapledLinkAct_fineField (continuous_trPair L (X.1 * 1)) (a_ker * β) e' 1).comp
      (continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp (continuous_apply ℓ))
  have hdec := hkf hNf z₀ μ m
    (regNonTreeLinkSet hNf (concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4))))
    (fun e he hb ↦ And.intro he hb) (fun _ ↦ 1)
    (T_c := 0) le_rfl hTc_pos.le (fun P_c _ ↦ hplaq P_c) hβ
    (X.1 * 1) (a_ker * β) (fun _ ↦ True) (fun _ _ ↦ trivial)
    (fun U' ↦
      stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) (fun ℓ ↦ carrierOnto L (U' ℓ)) e' 1)
    (B' := |a_ker * β| * entrySum (X.1 * 1)) hΦc.measurable
    (fun U' ↦ abs_stapledLinkAct_le (fun g' ↦ abs_trPair_le L (X.1 * 1) g') (a_ker * β) _ e' 1)
    (fun U' u ↦ stapledLinkAct_congr_of_twoBlocks hNf (trPair L (X.1 * 1)) (a_ker * β) e'
      (fun ℓ' hℓ' ↦ by
        rw [patchLinks_of_neg _ u U' (hoff ℓ' hℓ')]) 1)
    (fun _ ↦ 1)
  -- the constants of the one ball
  let κ : ℝ := kappaStapledChart L a_ker β
  let T : ℝ := chainSlopeConst κ (annulusCleanCrossConst L (a_ker * β) β)
    ((72 * Real.sqrt (L.repDim : ℝ) * β + 480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) *
      Real.sqrt ((annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1) 0 : ℕ) : ℝ)) m
  let P : ℝ := ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4
  let ex : ℝ := Real.exp (-(c_gain * β / 4))
  have hE_nn : 0 ≤ entrySum (X.1 * 1) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hP_nn : 0 ≤ P := pow_nonneg (Nat.cast_nonneg _) 4
  have hslope := chainSlopeConst_div_kappa_le_betaFree L ha_pos hβ_pos
    (D₀ := ((annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1) 0 : ℕ) : ℝ)) m
  have hD0_sqrt : Real.sqrt ((annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1) 0 : ℕ) : ℝ) ≤
      C_dim * P := by
    have hD := annulusShellDim4D_zero_le_oswp3 L hNf z₀ (m + 1)
    have hsq := Real.sqrt_le_sqrt hD
    rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hsq
    have hpow2 : Real.sqrt (((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4) =
        ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 2 := by
      have h4 : (((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4) =
          (((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      rw [h4, Real.sqrt_sq (sq_nonneg _)]
    rw [hpow2] at hsq
    have h1 : (1 : ℝ) ≤ ((2 * (m + 1) + 9 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * (m + 1) + 9 by omega)
    have h2_le_4 : ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 2 ≤ ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 := by
      have hsq1 : (1 : ℝ) ≤ ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 2 := by nlinarith only [h1]
      nlinarith only [hsq1]
    exact hsq.trans (mul_le_mul_of_nonneg_left h2_le_4 (Real.sqrt_nonneg _))
  have hq_pow : Real.sqrt (q_clean ^ m) ≤ r_clean ^ m := by
    have hsp : ∀ k : ℕ, Real.sqrt (q_clean ^ k) = (Real.sqrt q_clean) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hq_nn k), ih, pow_succ]
    rw [hsp m]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) m
  have hT_le : T / κ ≤ C_slope * (C_dim * P) * r_clean ^ m :=
    hslope.trans (mul_le_mul (mul_le_mul_of_nonneg_left hD0_sqrt hCslope_pos.le) hq_pow
      (Real.sqrt_nonneg _) (mul_nonneg hCslope_pos.le (mul_nonneg hCdim_nn hP_nn)))
  have hexp_pow : ex ≤ r_clean ^ (m + 1) := by
    have h1 : -(c_gain * β / 4) ≤ ((m + 1 : ℕ) : ℝ) * (-2) := by
      linarith only [hρ_sw]
    calc Real.exp (-(c_gain * β / 4))
        ≤ Real.exp (((m + 1 : ℕ) : ℝ) * (-2)) := Real.exp_le_exp.mpr h1
      _ = (Real.exp (-2)) ^ (m + 1) := Real.exp_nat_mul (-2) (m + 1)
      _ ≤ r_clean ^ (m + 1) :=
          pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) (m + 1)
  have hex_le : ex ≤ r_clean ^ m :=
    hexp_pow.trans (pow_le_pow_of_le_one hr_pos.le hr_lt1.le (Nat.le_succ m))
  have hPr : P * (r_clean ^ m * r_clean) ≤ C_poly * θ_sh ^ (m + 1) := by
    have h := hCpoly_le (m + 1)
    rw [pow_succ r_clean m] at h
    exact h
  have harith := decay_arith_hkb (A := |a_ker * β|) (E := entrySum (X.1 * 1))
    (F := frobNorm (X.1 * 1)) (T := T / κ) (P := P) (ex := ex) (Cs := C_slope) (Cd := C_dim)
    (r := r_clean) (Cp := C_poly) (θp := θ_sh ^ (m + 1)) (rm := r_clean ^ m)
    (abs_nonneg _) hE_nn (frobNorm_nonneg _) hP_nn hCslope_pos.le hCdim_nn
    hr_pos hT_le hex_le (pow_nonneg hr_pos.le m) hPr
  have hbound : 2 * (2 * ((15 * |a_ker * β| * frobNorm (X.1 * 1)) * T / κ) +
        4 * (|a_ker * β| * entrySum (X.1 * 1)) * P * ex) *
        (|a_ker * β| * entrySum (X.1 * 1)) ≤
      (a_ker * β) ^ 2 *
        (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
        (C_sh * θ_sh ^ (m + 1)) := by
    have hA_sq : |a_ker * β| ^ 2 = (a_ker * β) ^ 2 := sq_abs _
    have hrew : (15 * |a_ker * β| * frobNorm (X.1 * 1)) * T / κ =
        15 * |a_ker * β| * frobNorm (X.1 * 1) * (T / κ) := mul_div_assoc _ _ _
    rw [hrew, ← hA_sq]
    exact harith
  rw [hessKernel_offDiag_eq_oneRung L (a_ker * β) β X ((z₀, μ) : Link4D Nc) e' hne
    (fun _ ↦ 1), abs_neg]
  exact le_trans hdec hbound

end

end Aperanton.HessianKernelBoundAtEveryDistanceFromOneFixedBall4D
