/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
import Aperanton.CovarianceThroughTheSecondMomentOfTheSliceMeanAndFarHessianKernelEntries4D
import Aperanton.HessianKernelEntriesAtEveryCleanCoarseFieldHalvePerStride4D

/-!
# Wilson covariance across a selected family of annuli

Use only the collars of the selected annuli in the contraction.
The central field may be rough, and so may every skipped annulus.
The family can surround an increasing support. Its failure set is
common to all centres, all admissible radii and all pairs of insertions.

At a fixed retained field, clipping the inner observable before applying
oscillation control gives a relative L² estimate. On integrating the
actual Wilson block, two separated insertions differ from the product
of their conditional means by at most 2⁻ᴶ times the sum of their fine
second moments, plus an exceptional term of any prescribed exponential
rate in the coupling. The latter term uses the supremum norms.
-/

set_option autoImplicit false

namespace Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D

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
open Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.FineFibreGaussianShift4D Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.OneRungStrideGroupShieldForATwoBlockPickup4D
open Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D

open Aperanton.OneRungShieldInProductFormAcrossCleanStrideGroups4D
open Aperanton.HessianKernelEntriesAtEveryCleanCoarseFieldHalvePerStride4D

open private choose_shield_radii_oswp3 badRegionInd_stepSetCondExpect_le_at_thresholds_oswp3
  badRegionInd_oswp3 badRegionSet_oswp3 badRegionInd_props_oswp3 from
  Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

noncomputable section

/-! ## A single annulus with an arbitrary interior -/

/-- Uniform cost of a failed annular cutoff in the conditional integral.
The coarse field is tested only on the collar of this annulus. -/
theorem annular_cost
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2))
    {r_sf r_plaq r_align : ℝ}
    (hrsf_pos : 0 < r_sf)
    (hr_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hrplaq_pos : 0 < r_plaq) (hralign_pos : 0 < r_align) :
    ∃ (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n k : ℕ)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS : ∀ e : Link4D Nf, e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈ regCollarBlocks Nc D₀
            (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n k)) → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4)
              (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n k)) →
            pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β) (U : Link4D Nf → G),
        stepSetCondExpect G L.carrier.wilsonPlaq (a_ker * β) β S
          (fun ω ↦ 1 - strideAnnulusGroupCutoff4D L hNf z₀ n k Vc r_sf r_plaq r_align ω) Vc U ≤
            ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n k)).card : ℝ) *
              Real.exp (-(c_gain * β / 4)) := by
  have hlog_pos : 0 < frobLogRadius (carrierRange L) (isClosed_carrierRange L) :=
    frobLogRadius_pos (carrierRange L) (isClosed_carrierRange L)
  let b_rad : ℝ := min (frobLogRadius (carrierRange L) (isClosed_carrierRange L) / 2)
    (min (r_sf / 2) (min (2 * r_plaq / 7) (r_align / 5)))
  have hb_pos : 0 < b_rad := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  let δ_f : ℝ := b_rad ^ 2 / 9000
  let δ_w : ℝ := 300 * δ_f
  have hδf_pos : 0 < δ_f := by dsimp [δ_f]; positivity
  have hδw_pos : 0 < δ_w := by dsimp [δ_w]; positivity
  have hgap_lt : 256 * δ_f < δ_w := by dsimp [δ_w]; linarith only [hδf_pos]
  have hsq_le : Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ b_rad := by
    rw [Real.sqrt_le_left hb_pos.le]
    have heq : 6112 * δ_f + 8 * δ_w = (8512 / 9000 : ℝ) * b_rad ^ 2 := by
      dsimp only [δ_w, δ_f]; ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg b_rad)).trans_eq (one_mul _)
  have hdel_lt : Real.sqrt (6112 * δ_f + 8 * δ_w) <
      frobLogRadius (carrierRange L) (isClosed_carrierRange L) :=
    hsq_le.trans_lt ((min_le_left _ _).trans_lt (by linarith only [hlog_pos]))
  have hrsf_b : 2 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_sf := by
    have h1 : b_rad ≤ r_sf / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hsq_le, h1]
  have hrplaq_b : 7 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ 2 * r_plaq := by
    have h1 : b_rad ≤ 2 * r_plaq / 7 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith only [hsq_le, h1]
  have hralign_b : 5 * Real.sqrt (6112 * δ_f + 8 * δ_w) ≤ r_align := by
    have h1 : b_rad ≤ r_align / 5 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith only [hsq_le, h1]
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, hpkt⟩ :=
    badRegionInd_stepSetCondExpect_le_at_thresholds_oswp3 L ha_pos ha_max hδf_pos hgap_lt
  refine ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, ?_⟩
  intro Nc Nf _ _ hNf z₀ n k S _ hS Vc T_c hTc_nn hTc_le hVc β hβ U
  let Γ := regCollarBlocks Nc 3 (strideShellGroup4D z₀ n k)
  obtain ⟨q, _, hq, hb⟩ := hpkt hNf Γ S hS Vc hTc_nn hTc_le hVc hβ U
  let χ := strideAnnulusGroupCutoff4D L hNf z₀ n k Vc r_sf r_plaq r_align
  obtain ⟨hm, hr⟩ := strideAnnulusGroupCutoff4D_measurable_and_range L hNf z₀ n k Vc
    hrsf_pos hr_lt r_plaq r_align
  obtain ⟨_, hm', hr', _⟩ := badRegionInd_props_oswp3 L hNf δ_f δ_w Vc Γ
  have hle (U') : 1 - χ U' ≤ badRegionInd_oswp3 L hNf δ_f δ_w Vc Γ U' := by
    by_cases hU' : U' ∈ badRegionSet_oswp3 L hNf δ_f δ_w Vc Γ
    · unfold badRegionInd_oswp3
      rw [Set.indicator_of_mem hU']
      exact sub_le_self _ (hr U').1
    · have h1 := strideAnnulusGroupCutoff4D_eq_one_of_goodCells L hNf z₀ n k
        hδf_pos hδw_pos hdel_lt hrsf_b hrplaq_b hralign_b Vc U'
        (fun w hw hbw ↦ hU' ⟨w, hw, hbw⟩)
      dsimp only [χ]
      rw [h1, sub_self]
      exact (hr' U').1
  have hlo (U') : |1 - χ U'| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hr U').2)]
    exact sub_le_self _ (hr U').1
  have hhi (U') : |badRegionInd_oswp3 L hNf δ_f δ_w Vc Γ U'| ≤ 1 := by
    rw [abs_of_nonneg (hr' U').1]
    exact (hr' U').2
  exact (stepSetCondExpect_mono G L.carrier.continuous_wilsonPlaq (a_ker * β) β S
    (measurable_const.sub hm) hm' hlo hhi hle Vc U).trans
      (hb.trans (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)))

/-- The product contraction with unrestricted center. At stage 3i only
the annulus of index idx (3i) pays a cutoff cost. -/
theorem selected_pin
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf r_plaq r_align : ℝ) (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < r_sf ∧ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      0 < r_plaq ∧ 0 < r_align ∧
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
        (_h0 : D₀ + 2 ≤ idx 0) (_hstep : ∀ j : ℕ, idx j + (D₀ + 2) ≤ idx (j + 1))
        (J : ℕ) {g : ℝ}
        (_hg₀ : 0 ≤ g)
        (_hg : ∀ i < 3 * J + 1,
          ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))).card : ℝ) ≤ g)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_nest : ∀ e : Link4D Nf,
          nestedBallAnnulusLinkSlice4D hNf z₀ n idx (3 * J + 1) e → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc : ∀ i < 3 * J + 1, ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (strideShellGroup4D z₀ n (idx i))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (Φ : (Link4D Nf → G) → ℝ) {BΦ δ_max : ℝ}
        (_hΦ_m : Measurable Φ) (_hΦ_bd : ∀ U' : Link4D Nf → G, |Φ U'| ≤ BΦ)
        (_hΦ_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 2) Φ)
        (_hδ_max : 0 ≤ δ_max)
        (_hδ_le : ∀ k < 3 * J + 1,
          let r_in := idx k * (n + 9)
          let D_k := annulusShellDim4D L hNf z₀ r_in (n + 1)
          let κ_m := kappaStapledChart L a_ker β
          let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
          let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
          2 * (chainSlopeConst κ_m ℓ_c lam_k n * (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf))) ≤
            δ_max)
        (_hp_lt : g * Real.exp (-(c_gain * β / 4)) < 1)
        (U U₀ : Link4D Nf → G),
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
              Φ Vc U -
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
              Φ Vc U₀| ≤
          2 * BΦ * (Real.exp (2 * δ_max) - 1 + 2 * (g * Real.exp (-(c_gain * β / 4)))) ^ J := by
  obtain ⟨_, _, r_sf, r_plaq, r_align, hrsf_pos, hrm100, hrm_lt, hrplaq_pos, hralign_pos,
      _, _, _, _, _, hann_w⟩ := choose_shield_radii_oswp3 L ha_pos
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, hjrw⟩ :=
    annular_cost L ha_pos ha_max
      hrsf_pos hrm_lt hrplaq_pos hralign_pos
  refine ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c,
    hrsf_pos, hrm100, hrplaq_pos, hralign_pos, hD₀_pos, hcg_pos, hTc_pos, hβc_1, ?_⟩
  intro Nc Nf _ _ hNf z₀ n idx h0 hstep J g hg₀ hg S _ hS_nest
    Vc T_c hTc_nn hTc_le hVc β hβ Φ BΦ δ_max hΦ_m hΦ_bd hΦ_reads hδ_max hδ_le hp_lt U U₀
  have hβ_nn : 0 ≤ β := (zero_le_one.trans hβc_1).trans hβ
  have hp_nn : 0 ≤ g * Real.exp (-(c_gain * β / 4)) := mul_nonneg hg₀ (Real.exp_pos _).le
  have h0_1 : 1 ≤ idx 0 := by omega
  have hinc : ∀ j : ℕ, idx j < idx (j + 1) := fun j ↦ by have := hstep j; omega
  let S_seq := nestedBallAnnulusLinkSlice4D hNf z₀ n idx
  have hmono_seq := nestedBallAnnulusLinkSlice4D_mono hNf z₀ n h0_1 hinc
  have hreg : ∀ {m m' : ℕ}, m ≤ m' → ∀ w : NonTreeLink4D Nc Nf,
      fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ n idx m →
      fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ n idx m' :=
    fun {m m'} hm w hw ↦ (nested_of_step S_seq hmono_seq hm w.1 ⟨w.2, hw⟩).2
  let S' : ℕ → Link4D Nf → Prop := fun m e ↦ if m ≤ 3 * J + 1 then S_seq m e else S e
  let hdecS' : ∀ m, DecidablePred (S' m) :=
    fun m e ↦ by dsimp only [S']; exact inferInstance
  have hS'_mono : ∀ (m : ℕ) (e : Link4D Nf), S' m e → S' (m + 1) e := fun m e hm ↦ by
    dsimp only [S'] at hm ⊢
    by_cases h1 : m + 1 ≤ 3 * J + 1
    · have h0m : m ≤ 3 * J + 1 := Nat.le_of_succ_le h1
      simp only [h0m, h1, ↓reduceIte] at hm ⊢
      exact hmono_seq m e hm
    · simp only [h1, ↓reduceIte]
      by_cases h0m : m ≤ 3 * J + 1
      · simp only [h0m, ↓reduceIte] at hm
        have heq : m = 3 * J + 1 := by omega
        rw [heq] at hm
        exact hS_nest e hm
      · simp only [h0m, ↓reduceIte] at hm
        exact hm
  have hS'_top : ∀ (m : ℕ) (e : Link4D Nf), S' m e → S e := fun m e hm ↦ by
    dsimp only [S'] at hm
    by_cases h0m : m ≤ 3 * J + 1
    · simp only [h0m, ↓reduceIte] at hm
      exact hS_nest e (nested_of_step S_seq hmono_seq h0m e hm)
    · simp only [h0m, ↓reduceIte] at hm
      exact hm
  let T := stepSetClassTower G L.carrier.continuous_wilsonPlaq (a_ker * β) β Vc
    S' hS'_mono S hS'_top U₀
  have hTE_top : ∀ (f : (Link4D Nf → G) → ℝ) (U' : Link4D Nf → G),
      T.E (3 * J + 1 + 1) f U' =
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
          f Vc U' :=
    fun f U' ↦ stepSetCondExpect_congr_set G L.carrier.wilsonPlaq (a_ker * β) β
      (S' (3 * J + 1 + 1)) S
      (fun e ↦ by
        have hnot : ¬ (3 * J + 1 + 1 ≤ 3 * J + 1) := by omega
        dsimp only [S']; simp only [hnot, ↓reduceIte]) f Vc U'
  have hTE_low : ∀ m : ℕ, m ≤ 3 * J + 1 → ∀ (f : (Link4D Nf → G) → ℝ) (U' : Link4D Nf → G),
      T.E m f U' =
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (regNonTreeLinkSet hNf (nestedBallAnnulusBlockRegion4D z₀ n idx m)) f Vc U' :=
    fun m hm f U' ↦ stepSetCondExpect_congr_set G L.carrier.wilsonPlaq (a_ker * β) β (S' m)
      (regNonTreeLinkSet hNf (nestedBallAnnulusBlockRegion4D z₀ n idx m))
      (fun e ↦ (ite_eq_left hm : S' m e = S_seq m e).to_iff) f Vc U'
  have hΦ_adm : T.Adm Φ := ⟨hΦ_m, BΦ, hΦ_bd⟩
  let χ : ℕ → (Link4D Nf → G) → ℝ := fun k ↦
    strideAnnulusGroupCutoff4D L hNf z₀ n (idx k) Vc r_sf r_plaq r_align
  have hχ_mr := fun k : ℕ ↦ strideAnnulusGroupCutoff4D_measurable_and_range L hNf z₀ n
    (idx k) Vc hrsf_pos hrm_lt r_plaq r_align
  have hχ_adm : ∀ k : ℕ, T.Adm (χ k) := fun k ↦
    ⟨(hχ_mr k).1, 1, fun U' ↦ by
      rw [abs_of_nonneg ((hχ_mr k).2 U').1]; exact ((hχ_mr k).2 U').2⟩
  have hratio : ∀ (j : ℕ), j + 3 ≤ 3 * J + 1 → ∀ (F : (Link4D Nf → G) → ℝ) (BF : ℝ),
      Measurable F → (∀ U', |F U'| ≤ BF) → (∀ U', 0 ≤ F U') →
      ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (j + 1)) F →
      ∃ μ ≥ 0, ∀ ω₀ : Link4D Nf → G,
        Real.exp (-δ_max) * μ * T.E (j + 3) (χ j) ω₀ ≤
            T.E (j + 3) (fun ω ↦ F ω * χ j ω) ω₀ ∧
          T.E (j + 3) (fun ω ↦ F ω * χ j ω) ω₀ ≤
            Real.exp δ_max * μ * T.E (j + 3) (χ j) ω₀ := by
    intro j hj F BF hF_m hF_b hF_nn hF_reads
    have hsub : ∀ e : Link4D Nf,
        nestedBallAnnulusLinkSlice4D hNf z₀ n idx (j + 2) e → S' (j + 3) e := fun e he ↦ by
      dsimp only [S']; simp only [hj, ↓reduceIte]
      exact hmono_seq (j + 2) e he
    obtain ⟨_, _, _, _, μ, hμ_nn, hμ_bd⟩ := hann_w hNf z₀ n h0_1 hinc j Vc F (S' (j + 3))
      ha_max hβ_nn hF_m hF_b hF_nn (fun h ↦ hF_reads _ _ h) hsub
    refine ⟨μ, hμ_nn, fun ω₀ ↦ ?_⟩
    have hE_nn : 0 ≤ T.E (j + 3) (χ j) ω₀ :=
      T.E_nonneg (j + 3) (hχ_adm j) (fun x ↦ ((hχ_mr j).2 x).1) ω₀
    exact twoSided_weaken (hδ_le j (by omega)) hμ_nn hE_nn (hμ_bd ω₀)
  have hloc : ∀ i : ℕ, i ≤ J → ReadsTreeGaugeOn hNf
      (nestedBallAnnulusBlockRegion4D z₀ n idx (3 * i + 1 + 1)) (T.E (3 * i + 1) Φ) := by
    intro i hi U₁ U₂ hag
    have hle : 3 * i + 1 ≤ 3 * J + 1 := by omega
    have hΦ_r : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (3 * i + 1 + 1)) Φ :=
      hΦ_reads.mono fun w hw ↦ hreg (by omega) w hw
    have h := readsTreeGaugeOn_stepSetCondExpect_regNonTree G hNf
      L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj (a_ker * β) β
      (nestedBallAnnulusBlockRegion4D z₀ n idx (3 * i + 1))
      (nestedBallAnnulusBlockRegion4D z₀ n idx (3 * i + 1 + 1))
      (regCollar2_nestedRegion_subset_succ z₀ n h0_1 hinc (3 * i + 1)) hΦ_r Vc U₁ U₂ hag
    rw [hTE_low (3 * i + 1) hle Φ U₁, hTE_low (3 * i + 1) hle Φ U₂]
    exact h
  have hrat_abs : ∀ i < J, ∀ lo : ℝ, (∀ ω, lo ≤ T.E (3 * i + 1) Φ ω) →
      ∃ μ : ℝ, 0 ≤ μ ∧ ∀ ω,
        Real.exp (-δ_max) * μ * T.E (3 * (i + 1) + 1) (χ (3 * i + 1)) ω ≤
            T.E (3 * (i + 1) + 1) (fun ω' ↦ (T.E (3 * i + 1) Φ ω' - lo) * χ (3 * i + 1) ω') ω ∧
          T.E (3 * (i + 1) + 1) (fun ω' ↦ (T.E (3 * i + 1) Φ ω' - lo) * χ (3 * i + 1) ω') ω ≤
            Real.exp δ_max * μ * T.E (3 * (i + 1) + 1) (χ (3 * i + 1)) ω := by
    intro i hi lo hlo
    have e3 : 3 * (i + 1) + 1 = 3 * i + 1 + 3 := by omega
    rw [e3]
    obtain ⟨hEm, BE, hBE⟩ := T.adm_E (3 * i + 1) hΦ_adm
    obtain ⟨μ, hμ, hμb⟩ := hratio (3 * i + 1) (by omega) (fun ω' ↦ T.E (3 * i + 1) Φ ω' - lo)
      (BE + |lo|) (hEm.sub measurable_const)
      (fun U' ↦ (abs_sub _ _).trans (add_le_add (hBE U') le_rfl))
      (fun U' ↦ by linarith [hlo U'])
      (fun U₁ U₂ hag ↦ by
        have h := hloc i hi.le U₁ U₂ hag
        change T.E (3 * i + 1) Φ U₁ - lo = T.E (3 * i + 1) Φ U₂ - lo
        rw [h])
    exact ⟨μ, hμ, hμb⟩
  have hclean : ∀ i < J, ∀ ω : Link4D Nf → G,
      1 - g * Real.exp (-(c_gain * β / 4)) ≤ T.E (3 * (i + 1) + 1) (χ (3 * i + 1)) ω := by
    intro i hi ω
    have e3 : 3 * (i + 1) + 1 = 3 * i + 1 + 1 + 2 := by omega
    rw [e3]
    have hS' : ∀ e : Link4D Nf, e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
        fineBlock4D hNf e.1 ∈ regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
          (strideShellGroup4D z₀ n (idx (3 * i + 1)))) →
        regNonTreeLinkSet hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (3 * i + 1 + 1 + 2)) e :=
      fun e hnt he ↦ ⟨hnt,
        regCollarD0_group_subset_nestedRegion z₀ n (3 * i + 1 + 1) (hstep (3 * i + 1)) he⟩
    have h2 : T.E (3 * i + 1 + 1 + 2) (fun ω' ↦ 1 - χ (3 * i + 1) ω') ω ≤
        g * Real.exp (-(c_gain * β / 4)) := by
      rw [hTE_low (3 * i + 1 + 1 + 2) (by omega) _ ω]
      exact (hjrw hNf z₀ n (idx (3 * i + 1))
        (regNonTreeLinkSet hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (3 * i + 1 + 1 + 2)))
        hS' Vc hTc_nn hTc_le (hVc (3 * i + 1) (by omega)) hβ ω).trans
          (mul_le_mul_of_nonneg_right (hg (3 * i + 1) (by omega)) (Real.exp_pos _).le)
    have h3 : T.E (3 * i + 1 + 1 + 2) (fun ω' ↦ 1 - χ (3 * i + 1) ω') ω =
        1 - T.E (3 * i + 1 + 1 + 2) (χ (3 * i + 1)) ω := by
      rw [T.E_sub (3 * i + 1 + 1 + 2) (T.adm_const 1) (hχ_adm (3 * i + 1)) ω, T.E_const]
    linarith only [h2, h3]
  have hfin := classTower_product_contraction_abs T (fun i ↦ 3 * i + 1)
    (fun i ↦ by omega) J (χ := fun i ↦ χ (3 * i + 1))
    hδ_max hp_nn hp_lt hΦ_adm hΦ_bd (fun i _ ↦ hχ_adm (3 * i + 1))
    (fun i _ ↦ (hχ_mr (3 * i + 1)).2) hrat_abs hclean (3 * J + 1 + 1)
    (by omega) U
  rw [hTE_top Φ U] at hfin
  exact hfin

/-- A bounded interior insertion and an arbitrary exterior insertion
under the one-step Wilson conditional measure. -/
theorem selected_covariance
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf r_plaq r_align : ℝ) (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < r_sf ∧ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      0 < r_plaq ∧ 0 < r_align ∧
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
        (_h0 : D₀ + 2 ≤ idx 0) (_hstep : ∀ j : ℕ, idx j + (D₀ + 2) ≤ idx (j + 1))
        (J : ℕ) {g : ℝ}
        (_hg₀ : 0 ≤ g)
        (_hg : ∀ i < 3 * J + 1,
          ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))).card : ℝ) ≤ g)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_nest : ∀ e : Link4D Nf,
          nestedBallAnnulusLinkSlice4D hNf z₀ n idx (3 * J + 1) e → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc : ∀ i < 3 * J + 1, ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (strideShellGroup4D z₀ n (idx i))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (Φ : (Link4D Nf → G) → ℝ) {BΦ δ_max : ℝ}
        (_hΦ_m : Measurable Φ) (_hΦ_bd : ∀ U' : Link4D Nf → G, |Φ U'| ≤ BΦ)
        (_hΦ_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 2) Φ)
        (_hδ_max : 0 ≤ δ_max)
        (_hδ_le : ∀ k < 3 * J + 1,
          let r_in := idx k * (n + 9)
          let D_k := annulusShellDim4D L hNf z₀ r_in (n + 1)
          let κ_m := kappaStapledChart L a_ker β
          let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
          let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
          2 * (chainSlopeConst κ_m ℓ_c lam_k n * (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf))) ≤
            δ_max)
        (_hp_lt : g * Real.exp (-(c_gain * β / 4)) < 1)
        (S' : Link4D Nf → Prop) [DecidablePred S']
        (_hSS' : ∀ e : Link4D Nf, S e → S' e)
        (Ψ' : (Link4D Nf → G) → ℝ) {B' : ℝ}
        (_hΨ'_m : Measurable Ψ') (_hΨ'_b : ∀ U' : Link4D Nf → G, |Ψ' U'| ≤ B')
        (_hΨ'_off : ∀ (U' : Link4D Nf → G) (u : Subtype S → G),
          Ψ' (patchLinks S u U') = Ψ' U')
        (U : Link4D Nf → G),
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
              (fun U' ↦ Φ U' * Ψ' U') Vc U -
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
                Φ Vc U *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
                Ψ' Vc U| ≤
          2 * (2 * BΦ *
            (Real.exp (2 * δ_max) - 1 + 2 * (g * Real.exp (-(c_gain * β / 4)))) ^ J) * B' := by
  obtain ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, h7, h8,
      hsh⟩ := selected_pin L ha_pos ha_max
  refine ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  intro Nc Nf _ _ hNf z₀ n idx h0 hstep J g hg₀ hg S _ hS_nest
    Vc T_c hTc_nn hTc_le hVc β hβ Φ BΦ δ_max hΦ_m hΦ_bd hΦ_reads hδ_max hδ_le hp_lt
    S' _ hSS' Ψ' B' hΨ'_m hΨ'_b hΨ'_off U
  exact stepSetCondExpect_cov_le_of_pinned G L.carrier.continuous_wilsonPlaq (a_ker * β) β
    S S' hSS' hΦ_m hΨ'_m hΦ_bd hΨ'_b Vc hΨ'_off
    (fun U' ↦ hsh hNf z₀ n h0 hstep J hg₀ hg S hS_nest Vc hTc_nn hTc_le hVc hβ
      Φ hΦ_m hΦ_bd hΦ_reads hδ_max hδ_le hp_lt U' U) U

/-! ## Explicit rate for arbitrary bounded insertions -/

open Aperanton.HessianKernelEntriesHalvePerStrideUpToAnExponentialRadius4D
open Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D
open private sqrt_pow_hkh annulusShellDim4D_le_ball_hkh exp_eighth_le_hkh from
  Aperanton.HessianKernelEntriesHalvePerStrideUpToAnExponentialRadius4D

section Fibre

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {L : IsCompactConnectedSimpleLieGroup G} {a_ker β : ℝ}
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
  {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {z₀ : Site4D Nc}
  {n R J : ℕ} {Vc : Link4D Nc → G}

/-- Oscillation of the Wilson conditional mean under arbitrary changes
of the exterior. All bounded tree-gauge observables in the inner ball
and all slices containing the non-tree links of the outer ball enter. -/
def Pin (L : IsCompactConnectedSimpleLieGroup G) (a_ker β : ℝ)
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (n R J : ℕ)
    (Vc : Link4D Nc → G) : Prop :=
  ∀ (S : Link4D Nf → Prop) [DecidablePred S],
    (∀ e, regNonTreeLinkSet hNf (concentricBlockBall4D z₀ R) e → S e) →
    ∀ (Φ : (Link4D Nf → G) → ℝ) {B : ℝ}, Measurable Φ → (∀ U, |Φ U| ≤ B) →
      ReadsTreeGaugeOn hNf (concentricBlockBall4D z₀ (n + 3)) Φ →
      ∀ U U₀ : Link4D Nf → G,
        |stepSetCondExpect G L.carrier.wilsonPlaq (a_ker * β) β S Φ Vc U -
          stepSetCondExpect G L.carrier.wilsonPlaq (a_ker * β) β S Φ Vc U₀| ≤
            2 * B * (1 / 2 : ℝ) ^ J

theorem Pin.covariance (hp : Pin L a_ker β hNf z₀ n R J Vc)
    (S S' : Link4D Nf → Prop) [DecidablePred S] [DecidablePred S']
    (hS : ∀ e, regNonTreeLinkSet hNf (concentricBlockBall4D z₀ R) e → S e)
    (hSS' : ∀ e, S e → S' e)
    {Φ Ψ : (Link4D Nf → G) → ℝ} {B B' : ℝ}
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) (hB : ∀ U, |Φ U| ≤ B) (hB' : ∀ U, |Ψ U| ≤ B')
    (hi : ReadsTreeGaugeOn hNf (concentricBlockBall4D z₀ (n + 3)) Φ)
    (ho : ∀ U (u : Subtype S → G), Ψ (patchLinks S u U) = Ψ U)
    (U : Link4D Nf → G) :
    |stepSetCondExpect G L.carrier.wilsonPlaq (a_ker * β) β S' (fun V ↦ Φ V * Ψ V) Vc U -
      stepSetCondExpect G L.carrier.wilsonPlaq (a_ker * β) β S' Φ Vc U *
      stepSetCondExpect G L.carrier.wilsonPlaq (a_ker * β) β S' Ψ Vc U| ≤
        4 * B * B' * (1 / 2 : ℝ) ^ J := by
  refine (stepSetCondExpect_cov_le_of_pinned G L.carrier.continuous_wilsonPlaq (a_ker * β) β
    S S' hSS' hΦ hΨ hB hB' Vc ho (fun U' ↦ hp S hS Φ hΦ hB hi U' U) U).trans_eq ?_
  ring

/-- The collar on which the selected step inspects the background. -/
def collar (z₀ : Site4D Nc) (n D i : ℕ) :=
  regCollarBlocks Nc (D + 4) (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n i))

theorem decay_by_selection (L : IsCompactConnectedSimpleLieGroup G)
    (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (A r c_gain T_c_max β_c : ℝ),
      0 < D₀ ∧ 0 < A ∧ 0 < r ∧ r < 1 ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) {β : ℝ}, β_c ≤ β →
        ∀ (n R J : ℕ) (idx : ℕ → ℕ), D₀ + 2 ≤ idx 0 →
        (∀ j, idx j + (D₀ + 2) ≤ idx (j + 1)) →
        (∀ i < 3 * J + 1, idx i * (n + 9) + n + 4 ≤ R) →
        ((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)) ≤ 1 / 16 →
        A * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * r ^ n ≤ 1 / 16 →
        ∀ Vc : Link4D Nc → G, (∀ i < 3 * J + 1, ∀ p : Plaquette4D Nc,
          p.1 ∈ collar z₀ n D₀ (idx i) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc p) ≤ T_c_max) →
        ∀ I : ℕ, I ≤ idx 0 * (n + 9) + n → Pin L a_ker β hNf z₀ I R J Vc := by
  obtain ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, hrsf_pos, _, _, _,
      hD₀_pos, hcg_pos, hTc_pos, hβc_1, hcov⟩ :=
    selected_pin L ha_pos ha_max
  obtain ⟨hq_nn, hq_lt1, hq_le⟩ := annulusCleanContractionRatio_beta_independent L ha_pos
  let r : ℝ := max (Real.sqrt (annulusCleanContractionRatio L a_ker)) (1 / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr_lt1 : r < 1 :=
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
  have hbf_pos : 0 < blockFibreLieDim L :=
    lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L)
  have hm49_pos : 0 < ((49 * blockFibreLieDim L : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by decide) hbf_pos)
  obtain ⟨A₀, hA₀_def⟩ : ∃ x : ℝ,
      x = 4 * (Cℓ / Cκ) * Clam * r_sf * ((49 * blockFibreLieDim L : ℕ) : ℝ) := ⟨_, rfl⟩
  have hA₀_pos : 0 < A₀ := by rw [hA₀_def]; positivity
  refine ⟨D₀, A₀, r, c_gain, T_c_max, β_c, hD₀_pos, hA₀_pos, hr_pos, hr_lt1, hcg_pos,
    hTc_pos, hβc_1, ?_⟩
  intro Nc Nf _ _ hNf z₀ β hβ n R J idx h0 hstep hR hcap hmaster Vc hVc I hI
    S _ hS Φ B hm hb hi U U₀
  have hβ_pos : 0 < β := zero_lt_one.trans_le (hβc_1.trans hβ)
  have hg : ∀ i < 3 * J + 1,
      ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))).card : ℝ) ≤
        ((2 * R + 1 : ℕ) : ℝ) ^ 4 :=
    fun i hi' ↦ card_regCollar3_strideGroup_le z₀ n (idx i) R (hR i hi')
  have hκ_ge : Cκ * β ≤ kappaStapledChart L a_ker β := by
    have hkr_pos : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
    rw [hCκ_def]; unfold kappaStapledChart; linarith only [hkr_pos]
  have hℓ_eq : annulusCleanCrossConst L (a_ker * β) β = Cℓ * β := by
    rw [hCℓ_def]; unfold annulusCleanCrossConst; ring
  have hrat_le : annulusCleanCrossConst L (a_ker * β) β / kappaStapledChart L a_ker β ≤
      Cℓ / Cκ := by
    rw [hℓ_eq]
    have h1 : (Cℓ * β) / kappaStapledChart L a_ker β ≤ (Cℓ * β) / (Cκ * β) :=
      div_le_div_of_nonneg_left (mul_nonneg hCℓ_pos.le hβ_pos.le) (mul_pos hCκ_pos hβ_pos) hκ_ge
    refine h1.trans_eq ?_
    field_simp [hβ_pos.ne', hCκ_pos.ne']
  have hrate_n :
      Real.sqrt (((annulusCleanCrossConst L (a_ker * β) β) ^ 2 /
        ((annulusCleanCrossConst L (a_ker * β) β) ^ 2 +
          (kappaStapledChart L a_ker β) ^ 2)) ^ n) ≤ r ^ n := by
    have h1 := pow_le_pow_left₀
      (div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (hq_le hβ_pos.le) n
    calc Real.sqrt (((annulusCleanCrossConst L (a_ker * β) β) ^ 2 /
            ((annulusCleanCrossConst L (a_ker * β) β) ^ 2 +
              (kappaStapledChart L a_ker β) ^ 2)) ^ n)
        ≤ Real.sqrt (annulusCleanContractionRatio L a_ker ^ n) := Real.sqrt_le_sqrt h1
      _ = (Real.sqrt (annulusCleanContractionRatio L a_ker)) ^ n := sqrt_pow_hkh hq_nn n
      _ ≤ r ^ n := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) n
  have hδ_le : ∀ k < 3 * J + 1,
      let r_in := idx k * (n + 9)
      let D_k := annulusShellDim4D L hNf z₀ r_in (n + 1)
      let κ_m := kappaStapledChart L a_ker β
      let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
      let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
        480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
      2 * (chainSlopeConst κ_m ℓ_c lam_k n * (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf))) ≤
        (1 / 16 : ℝ) := by
    intro k hk r_in D_k κ_m ℓ_c lam_k
    have hr_in_le : r_in + (n + 1) ≤ R := by
      have hh := hR k hk
      dsimp only [r_in]
      omega
    have hD0 := annulusShellDim4D_le_ball_hkh L hNf z₀ r_in n 0 R hr_in_le
    have hDn := annulusShellDim4D_le_ball_hkh L hNf z₀ r_in n (n + 1) R hr_in_le
    have hsqrt_prod : Real.sqrt (D_k 0 : ℝ) * Real.sqrt (D_k (n + 1) : ℝ) ≤
        ((49 * blockFibreLieDim L : ℕ) : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ 4 := by
      have hm1 := mul_le_mul (Real.sqrt_le_sqrt hD0) (Real.sqrt_le_sqrt hDn)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact hm1.trans_eq (Real.mul_self_sqrt (by positivity))
    have hlam_eq : lam_k = Clam * β * Real.sqrt (D_k 0 : ℝ) := by
      dsimp only [lam_k]; rw [hClam_def]; ring
    have hrew : 2 * (chainSlopeConst κ_m ℓ_c lam_k n *
          (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf))) =
        4 * (ℓ_c / κ_m) * Clam * r_sf * β *
          (Real.sqrt (D_k 0 : ℝ) * Real.sqrt (D_k (n + 1) : ℝ)) *
          Real.sqrt ((ℓ_c ^ 2 / (ℓ_c ^ 2 + κ_m ^ 2)) ^ n) := by
      dsimp only [κ_m, ℓ_c]
      rw [hlam_eq]; unfold chainSlopeConst; ring
    rw [hrew]
    have h1 : 4 * (ℓ_c / κ_m) * Clam * r_sf * β ≤ 4 * (Cℓ / Cκ) * Clam * r_sf * β := by
      have ha : ℓ_c / κ_m ≤ Cℓ / Cκ := hrat_le
      have hnn : 0 ≤ 4 * Clam * r_sf * β := by positivity
      calc 4 * (ℓ_c / κ_m) * Clam * r_sf * β = (ℓ_c / κ_m) * (4 * Clam * r_sf * β) := by ring
        _ ≤ (Cℓ / Cκ) * (4 * Clam * r_sf * β) := mul_le_mul_of_nonneg_right ha hnn
        _ = 4 * (Cℓ / Cκ) * Clam * r_sf * β := by ring
    have h1_nn : 0 ≤ 4 * (Cℓ / Cκ) * Clam * r_sf * β := by positivity
    have h12 := mul_le_mul h1 hsqrt_prod
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h1_nn
    have h12_nn : 0 ≤ 4 * (Cℓ / Cκ) * Clam * r_sf * β *
        (((49 * blockFibreLieDim L : ℕ) : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ 4) := by positivity
    have h123 := mul_le_mul h12 hrate_n (Real.sqrt_nonneg _) h12_nn
    refine h123.trans (le_trans (le_of_eq ?_) hmaster)
    rw [hA₀_def]; ring
  have hn : ∀ e : Link4D Nf, nestedBallAnnulusLinkSlice4D hNf z₀ n idx (3 * J + 1) e → S e := by
    intro e he
    apply hS e
    refine ⟨he.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h := he.2
    cases J with
    | zero =>
      have hx : siteInfDist z₀ (fineBlock4D hNf e.1) ≤ n + 3 := (Finset.mem_filter.mp h).2
      have h₁ := hR 0 (by omega)
      omega
    | succ j =>
      rw [show 3 * (j + 1) + 1 = (3 * j + 2) + 2 by omega] at h
      have hx : siteInfDist z₀ (fineBlock4D hNf e.1) ≤ idx (3 * j + 2) * (n + 9) + n + 3 :=
        (Finset.mem_filter.mp h).2
      have h₁ := hR (3 * j + 2) (by omega)
      omega
  have hread : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 2) Φ := by
    refine hi.mono fun w hw ↦ ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hw).2.trans (Nat.add_le_add_right hI 3)⟩
  have hdec := hcov hNf z₀ n (idx := idx) h0 hstep J (g := ((2 * R + 1 : ℕ) : ℝ) ^ 4)
    (by positivity) hg S hn Vc hTc_pos.le le_rfl hVc hβ Φ hm hb hread
    (δ_max := 1 / 16) (by norm_num) hδ_le (lt_of_le_of_lt hcap (by norm_num)) U U₀
  have hlam_le : Real.exp (2 * (1 / 16 : ℝ)) - 1 +
      2 * (((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4))) ≤ 1 / 2 := by
    linarith [exp_eighth_le_hkh, hcap]
  have hlam_nn : 0 ≤ Real.exp (2 * (1 / 16 : ℝ)) - 1 +
      2 * (((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4))) := by
    have h1 : 1 ≤ Real.exp (2 * (1 / 16 : ℝ)) := Real.one_le_exp (by norm_num)
    have h2 : 0 ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)) := by positivity
    linarith
  have hpow := pow_le_pow_left₀ hlam_nn hlam_le J
  have hp := (abs_nonneg _).trans (hb U)
  exact hdec.trans (mul_le_mul_of_nonneg_left hpow (by positivity))

/-- The off-diagonal Hessian at the given retained field, with arbitrary
tangent directions, inherits the bound on the full fibre. -/
theorem Pin.hessian (hp : Pin L a_ker β hNf z₀ n R J Vc)
    (μ : Fin 4) (Xf : Link4D Nc → rangeTangent L) (e' : Link4D Nc)
    (hfar : R + 1 < siteInfDist z₀ e'.1) :
    |hessKernelAt (carrierRange L) (a_ker * β) β Nf
      (fun ℓ ↦ simpleGroupOneParamRegular L (Xf ℓ)) (fun ℓ ↦ carrierOnto L (Vc ℓ))
      ((z₀, μ) : Link4D Nc) e'| ≤
      4 * (a_ker * β) ^ 2 * entrySum ((Xf ((z₀, μ) : Link4D Nc)).1 * 1) *
        entrySum ((Xf e').1 * 1) * (1 / 2 : ℝ) ^ J := by
  let S := regNonTreeLinkSet hNf (concentricBlockBall4D z₀ R)
  have he'_off : ∀ ℓ' : Link4D Nf,
      (fineBlock4D hNf ℓ'.1 = e'.1 ∨ fineBlock4D hNf ℓ'.1 = shiftSite4D e'.1 e'.2) →
      ¬ S ℓ' := by
    intro ℓ' hℓ' hS
    have hmem : siteInfDist z₀ (fineBlock4D hNf ℓ'.1) ≤ R := (Finset.mem_filter.mp hS.2).2
    rcases hℓ' with h | h
    · rw [h] at hmem
      omega
    · rw [h] at hmem
      have h1 := siteInfDist_triangle z₀ (shiftSite4D e'.1 e'.2) e'.1
      have h2 : siteInfDist (shiftSite4D e'.1 e'.2) e'.1 ≤ 1 := by
        rw [siteInfDist_symm]
        exact siteInfDist_shiftSite4D_le_one e'.1 e'.2
      omega
  have hne : e' ≠ ((z₀, μ) : Link4D Nc) := fun h ↦ by
    have h2 : siteInfDist z₀ e'.1 = 0 := by rw [h]; exact siteInfDist_self z₀
    omega
  -- the two kernel forces at the values of the coarse field
  have hΦc : Continuous (fun U' : Link4D Nf → G ↦
      stapledLinkAct (trPair L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) (a_ker * β)
        (fun ℓ ↦ carrierOnto L (U' ℓ)) ((z₀, μ) : Link4D Nc)
        (carrierOnto L (Vc ((z₀, μ) : Link4D Nc)))) :=
    (continuous_stapledLinkAct_fineField
      (continuous_trPair L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) (a_ker * β)
      ((z₀, μ) : Link4D Nc) _).comp
      (continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp (continuous_apply ℓ))
  have hΦ'c : Continuous (fun U' : Link4D Nf → G ↦
      stapledLinkAct (trPair L ((Xf e').1 * 1)) (a_ker * β)
        (fun ℓ ↦ carrierOnto L (U' ℓ)) e' (carrierOnto L (Vc e'))) :=
    (continuous_stapledLinkAct_fineField (continuous_trPair L ((Xf e').1 * 1)) (a_ker * β)
      e' _).comp
      (continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp (continuous_apply ℓ))
  have hΦ_reads : ReadsTreeGaugeOn hNf (concentricBlockBall4D z₀ (n + 3))
      (fun U' : Link4D Nf → G ↦
        stapledLinkAct (trPair L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) (a_ker * β)
          (fun ℓ ↦ carrierOnto L (U' ℓ)) ((z₀, μ) : Link4D Nc)
          (carrierOnto L (Vc ((z₀, μ) : Link4D Nc)))) :=
    readsTreeGaugeOn_corePickup L hNf z₀ _
      (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩)
      (fun U_H : Link4D Nf → carrierRange L ↦
        stapledLinkAct (trPair L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) (a_ker * β) U_H
          ((z₀, μ) : Link4D Nc) (carrierOnto L (Vc ((z₀, μ) : Link4D Nc))))
      (fun {U₁ U₂} hU ↦ stapledLinkAct_congr_of_twoBlocks hNf
        (trPair L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) (a_ker * β)
        ((z₀, μ) : Link4D Nc) (fun e he ↦ hU e (by
          rcases he with he | he
          · have hb : fineBlock4D hNf e.1 = z₀ := he
            rw [hb, siteInfDist_self]
            omega
          · have hb : fineBlock4D hNf e.1 = shiftSite4D z₀ μ := he
            rw [hb]
            exact siteInfDist_shiftSite4D_le_one z₀ μ))
        (carrierOnto L (Vc ((z₀, μ) : Link4D Nc))))
      (fun γ hγ U' ↦ stapledLinkAct_carrierOnto_gauge L hNf
        (trPair L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) (a_ker * β)
        γ hγ U' ((z₀, μ) : Link4D Nc) (carrierOnto L (Vc ((z₀, μ) : Link4D Nc))))
  have hdec := hp.covariance S (fun _ ↦ True) (fun _ he ↦ he) (fun _ _ ↦ trivial)
    (B := |a_ker * β| * entrySum ((Xf ((z₀, μ) : Link4D Nc)).1 * 1))
    (B' := |a_ker * β| * entrySum ((Xf e').1 * 1)) hΦc.measurable hΦ'c.measurable
    (fun U' ↦ abs_stapledLinkAct_le
      (fun g' ↦ abs_trPair_le L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1) g') (a_ker * β) _
      ((z₀, μ) : Link4D Nc) _)
    (fun U' ↦ abs_stapledLinkAct_le (fun g' ↦ abs_trPair_le L ((Xf e').1 * 1) g')
      (a_ker * β) _ e' _)
    hΦ_reads
    (fun U' u ↦ stapledLinkAct_congr_of_twoBlocks hNf (trPair L ((Xf e').1 * 1))
      (a_ker * β) e'
      (fun ℓ' hℓ' ↦ by
        rw [patchLinks_of_neg S u U'
          (he'_off ℓ' hℓ')]) (carrierOnto L (Vc e')))
    (fun _ ↦ 1)
  rw [hessKernelAt_offDiag_eq_oneRung L (a_ker * β) β Xf Vc ((z₀, μ) : Link4D Nc) e' hne
    (fun _ ↦ 1), abs_neg]
  refine hdec.trans_eq ?_
  have hs : |a_ker * β| ^ 2 = (a_ker * β) ^ 2 := sq_abs _
  rw [← hs]
  ring

end Fibre

/-! ## Choosing the annuli in the presence of rough sites -/

open private pairwiseDisjoint_regCollarD0_strideShellGroup4D_oswp3 from
  Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

private lemma skip (s : Finset ℕ) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ i, u i ∉ s) ∧ ∀ i, u i ≤ i + s.card := by
  let p (i : ℕ) := i ∉ s
  have h : (Set.ofPred p).Infinite := s.finite_toSet.infinite_compl
  refine ⟨Nat.nth p, Nat.nth_strictMono h, Nat.nth_mem_of_infinite h, fun i ↦ ?_⟩
  let n := Nat.nth p i
  have he : ((Finset.range n).filter p).card = i := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_of_infinite h i
  have hs : ((Finset.range n).filter fun x ↦ ¬ p x).card ≤ s.card := by
    refine Finset.card_le_card fun x hx ↦ ?_
    exact not_not.mp (Finset.mem_filter.mp hx).2
  have ha := Finset.card_filter_add_card_filter_not (s := Finset.range n) p
  rw [Finset.card_range, he] at ha
  change n ≤ _
  omega

def reach (D B n J : ℕ) := (D + 6) * (B + (3 * J + 1) + 1) * (n + 9)

theorem reach_mono {D B n i j : ℕ} (h : i ≤ j) :
    reach D B n i ≤ reach D B n j :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

section Selection

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] {D B n J : ℕ} {z : Site4D N}

private lemma collar_reach {k : ℕ} (hk : k < B + (3 * J + 1)) :
    (D + 6) * (k + 1) * (n + 9) + n + 8 + D ≤ reach D B n J := by
  unfold reach
  have h := Nat.mul_le_mul_right (n + 9) (Nat.mul_le_mul_left (D + 6)
    (show k + 1 ≤ B + (3 * J + 1) by omega))
  rw [Nat.mul_add _ (B + (3 * J + 1)) 1, Nat.mul_one]
  nlinarith [Nat.zero_le (D * n)]

theorem choose_groups (z : Site4D N) (n D J I : ℕ) (W : Finset (Site4D N))
    (hw : (W ∩ concentricBlockBall4D z (I + reach D B n J)).card ≤ B) :
    ∃ idx : ℕ → ℕ, D + 2 ≤ idx 0 ∧ I ≤ idx 0 * (n + 9) + n ∧
      (∀ i, idx i + (D + 2) ≤ idx (i + 1)) ∧
      (∀ i < (3 * J + 1), idx i * (n + 9) + n + 4 ≤ I + reach D B n J) ∧
      ∀ i < (3 * J + 1), Disjoint (collar z n D (idx i)) W := by
  classical
  let t := I / (n + 9)
  let l (i : ℕ) := (D + 6) * (i + 1) + t
  have ht : t * (n + 9) ≤ I := Nat.div_mul_le_self I (n + 9)
  have hs : I < (t + 1) * (n + 9) := by
    have h := Nat.mod_add_div I (n + 9)
    have h' := Nat.mod_lt I (show 0 < n + 9 by omega)
    unfold t
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (n + 9)]
    omega
  let K := (Finset.range (B + (3 * J + 1))).filter fun i ↦ ¬ Disjoint (collar z n D (l i)) W
  have hu {i j} (hij : i < j) : l i + (D + 6) ≤ l j := by
    have h := Nat.mul_le_mul_left (D + 6) (show i + 1 + 1 ≤ j + 1 by omega)
    rw [Nat.mul_add _ (i + 1) 1, Nat.mul_one] at h
    unfold l
    omega
  have hd {i j} (hij : i < j) : Disjoint (collar z n D (l i)) (collar z n D (l j)) :=
    pairwiseDisjoint_regCollarD0_strideShellGroup4D_oswp3 z n (D + 4) (hu hij)
  have hex : ∀ i ∈ K, ∃ x : Site4D N, x ∈ collar z n D (l i) ∧ x ∈ W :=
    fun i hi ↦ Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
  choose! x hx hw' using hex
  have hk : K.card ≤ B := by
    refine le_trans (Finset.card_le_card_of_injOn x ?_ ?_) hw
    · intro i hi
      refine Finset.mem_inter.mpr ⟨hw' i hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hj := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have h₁ := siteInfDist_le_of_mem_collar_collar z (D + 4)
        (l i * (n + 9) + (n + 1)) (strideShellGroup4D z n (l i))
        (fun y hy ↦ (Finset.mem_filter.mp hy).2.2) (hx i hi)
      have h₂ := collar_reach (D := D) (n := n) hj
      unfold l at h₁
      rw [Nat.add_mul] at h₁
      omega
    · intro i hi j hj he
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim (Finset.disjoint_left.mp (hd h) (hx i hi) (he.symm ▸ hx j hj))
      · exact h
      · exact False.elim (Finset.disjoint_left.mp (hd h) (hx j hj) (he ▸ hx i hi))
  obtain ⟨u, hm, hgood, hub⟩ := skip K
  have hlt (i) (hi : i < (3 * J + 1)) : u i < B + (3 * J + 1) := by
    have := hub i
    omega
  refine ⟨fun i ↦ l (u i), ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (show D + 2 ≤ (D + 6) * (u 0 + 1) by
      rw [Nat.mul_add, Nat.mul_one]; omega) (Nat.le_add_right _ t)
  · have h : t + 1 ≤ l (u 0) := by
      unfold l
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact (hs.le.trans (Nat.mul_le_mul_right _ h)).trans (Nat.le_add_right _ _)
  · intro i
    exact le_trans (Nat.add_le_add_left (show D + 2 ≤ D + 6 by omega) _) (hu (hm i.lt_succ_self))
  · intro i hi
    have h := collar_reach (D := D) (n := n) (hlt i hi)
    dsimp only [l]
    rw [Nat.add_mul]
    omega
  · intro i hi
    by_contra h
    exact hgood i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt i hi), h⟩)

end Selection

open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SU2StapledNormalizer4D (chi)

local notation "G₂" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup

variable {N M : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]
  {a β τ : ℝ} {n J B : ℕ}

theorem smooth_face {V : Link4D N → G₂} (p : Plaquette4D N) (hp : p.1 ∉ rough τ V) :
    pairDeficit (L₂).carrier.rep 1 (plaquetteHolonomy4D V p) ≤ τ := by
  have he : pairDeficit (L₂).carrier.rep 1 (plaquetteHolonomy4D V p) = deficit p V := by
    change pairDeficit su2FundRep 1 _ = _
    rw [pairDeficit_one_left]
    norm_num [deficit, chi]
  rw [he]
  have hq : p ∈ faces {p.1} :=
    Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_univ _⟩
  have h₀ : deficit p V ≤ charge (faces {p.1}) V :=
    Finset.single_le_sum (fun q _ ↦ deficit_nonneg q V) hq
  exact h₀.trans (not_le.mp (mt mem_rough.mpr hp)).le

/-- Every center with at most B rough sites in the observation ball.
Neither their positions nor their strengths have to be specified. -/
theorem sparse_pin (ha : 0 < a)
    (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2)) :
    ∃ (D : ℕ) (A r c τ b : ℝ),
      0 < D ∧ 0 < A ∧ 0 < r ∧ r < 1 ∧ 0 < c ∧ 0 < τ ∧ 1 ≤ b ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [∀ i, NeZero (Nf i)]
        (h : ∀ μ, Nf μ = 2 * Nc μ) (z : Site4D Nc) {β : ℝ}, b ≤ β →
        ∀ (n J B I : ℕ), let R := I + reach D B n J
        ((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c * β / 4)) ≤ 1 / 16 →
        A * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * r ^ n ≤ 1 / 16 →
        ∀ V : Link4D Nc → G₂,
        (rough τ V ∩ concentricBlockBall4D z R).card ≤ B → Pin L₂ a β h z I R J V := by
  obtain ⟨D,A,r,c,T,b,hd,hA,hr,hr',hc,ht,hb,H⟩ := decay_by_selection L₂ ha ha'
  refine ⟨D,A,r,c,T,b,hd,hA,hr,hr',hc,ht,hb,?_⟩
  intro Nc Nf _ _ h z β hβ n J B I R h₁ h₂ V hV
  obtain ⟨idx,h₀,hI,hs,he,hg⟩ := choose_groups z n D J I _ hV
  refine H h z hβ n R J idx h₀ hs he h₁ h₂ V (fun i hi p hp ↦ smooth_face p ?_) I hI
  exact Finset.disjoint_left.mp (hg i hi) hp

/-! ## The cost of skipping too many collars -/

def many (τ : ℝ) (R K : ℕ) (z : Site4D N) : Set (Link4D N → G₂) :=
  ⋃ B ∈ (concentricBlockBall4D z R).powersetCard K, dirty τ B

def crowded (τ : ℝ) (R K : ℕ) : Set (Link4D N → G₂) :=
  ⋃ z ∈ (Finset.univ : Finset (Site4D N)), many τ R K z

theorem many_closed (τ : ℝ) (R K : ℕ) (z : Site4D N) : IsClosed (many τ R K z) :=
  ((concentricBlockBall4D z R).powersetCard K).finite_toSet.isClosed_biUnion
    fun B _ ↦ dirty_closed τ B

theorem crowded_closed (τ : ℝ) (R K : ℕ) : IsClosed (crowded (N := N) τ R K) :=
  (Finset.univ : Finset (Site4D N)).finite_toSet.isClosed_biUnion fun z _ ↦ many_closed τ R K z

theorem uncrowded {V : Link4D N → G₂} {R R' : ℕ} (hR : R' ≤ R)
    (hu : V ∉ crowded τ R (B + 1)) (z : Site4D N) :
    (rough τ V ∩ concentricBlockBall4D z R').card ≤ B := by
  classical
  by_contra! h
  obtain ⟨T, hT, ht⟩ := Finset.exists_subset_card_eq (show B + 1 ≤ _ from h)
  have hw : T ⊆ rough τ V := hT.trans Finset.inter_subset_left
  have hB : T ⊆ concentricBlockBall4D z R := by
    refine (hT.trans Finset.inter_subset_right).trans ?_
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hR⟩
  apply hu
  exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨Finset.mem_univ z,
    Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr ⟨hB, ht⟩, hw⟩⟩⟩⟩

variable {W f : (Link4D N → G₂) → ℝ} {C s r : ℝ} {S : Finset (Plaquette4D N)}

theorem discard_many (hw : Controlled W r) (hf : Source f C s S) (hs : s ≤ r)
    (τ : ℝ) (R K : ℕ) (z : Site4D N) :
    discarded W f (many τ R K z) ≤
      C * price ^ S.card * ((((2 * R + 1 : ℕ) : ℝ) ^ 4) * toll (r - s) τ) ^ K := by
  classical
  let L := (concentricBlockBall4D z R).powersetCard K
  have he (P) (hP : P ∈ L) :
      discarded W f (dirty τ P) ≤ C * price ^ S.card * toll (r - s) τ ^ K := by
    simpa only [(Finset.mem_powersetCard.mp hP).2] using hw.discard_dirty hf hs τ P
  refine ((discard_union hw hf L (dirty τ) (fun B _ ↦ (dirty_closed τ B).measurableSet)).trans
    (Finset.sum_le_sum he)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (L.card : ℝ) ≤ (((2 * R + 1 : ℕ) : ℝ) ^ 4) ^ K := by
    unfold L
    rw [Finset.card_powersetCard]
    exact_mod_cast (Nat.choose_le_pow (concentricBlockBall4D z R).card K).trans
      (Nat.pow_le_pow_left (card_concentricBlockBall4D_le_orp2b z R) K)
  refine (mul_le_mul_of_nonneg_right hc (mul_nonneg
    (mul_nonneg hf.nonneg (pow_nonneg price_pos.le _))
    (pow_nonneg (toll_pos _ _).le _))).trans_eq ?_
  rw [mul_pow]
  ring

theorem discard_crowded (hw : Controlled W r) (hf : Source f C s S) (hs : s ≤ r)
    (τ : ℝ) (R K : ℕ) :
    discarded W f (crowded τ R K) ≤ C * price ^ S.card * Fintype.card (Site4D N) *
        ((((2 * R + 1 : ℕ) : ℝ) ^ 4) * toll (r - s) τ) ^ K := by
  refine ((discard_union hw hf Finset.univ (many τ R K)
    (fun z _ ↦ (many_closed τ R K z).measurableSet)).trans
      (Finset.sum_le_sum (fun z _ ↦ discard_many hw hf hs τ R K z))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ## Logarithmic width up to an exponential radius -/

/-- Number of layers in a stride. -/
def width (L β : ℝ) (J : ℕ) := ⌈L * Real.log (β * (J + 1 : ℝ))⌉₊

theorem log_width (hr : 0 < r) (hr' : r < 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ β : ℝ, 0 < β → ∀ J : ℕ,
      (β * (J + 1 : ℝ)) ^ 20 * r ^ width L β J ≤ 1 := by
  have hn := Real.log_neg hr hr'
  let L := 20 / (-Real.log r)
  have hl : 0 < L := div_pos (by norm_num) (neg_pos.mpr hn)
  refine ⟨L, hl, fun β hp J ↦ ?_⟩
  let z := β * (J + 1 : ℝ)
  have hz : 0 < z := by unfold z; positivity
  have h₁ : L * Real.log z ≤ width L β J := Nat.le_ceil _
  have h₂ : 20 * Real.log z + (width L β J : ℝ) * Real.log r ≤ 0 := by
    have he : L * Real.log r = -20 := by
      unfold L
      field_simp [hn.ne]
    linarith only [congrArg (· * Real.log z) he, mul_le_mul_of_nonpos_right h₁ hn.le]
  have h := Real.exp_le_one_iff.mpr h₂
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hr,
    show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hz] at h
  exact h

theorem log_room {L : ℝ} (hL : 0 < L) :
    ∀ᶠ x : ℝ in atTop, ∀ z ≥ x, (⌈L * Real.log z⌉₊ : ℝ) + 9 ≤ z := by
  have h : Tendsto (fun z : ℝ ↦ Real.log z / z) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hh : ∀ᶠ z : ℝ in atTop, (⌈L * Real.log z⌉₊ : ℝ) + 9 ≤ z := by
    filter_upwards [h.eventually (gt_mem_nhds
      (show 0 < 1 / (2 * L) by positivity)), eventually_ge_atTop 20] with z hz hz'
    have hp : 0 < z := by linarith
    have hc := Nat.ceil_lt_add_one (mul_nonneg hL.le (Real.log_nonneg
      (show 1 ≤ z by linarith)))
    have hi := (div_lt_div_iff₀ hp (by positivity : 0 < 2 * L)).mp hz
    linarith only [hc, hi, hz']
  obtain ⟨x, hx⟩ := eventually_atTop.1 hh
  exact (eventually_ge_atTop x).mono (fun _ hu _ hv ↦ hx _ (hu.trans hv))

theorem exp_room {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ β : ℝ in atTop, β ≤ Real.exp (δ * β) := by
  have h : Tendsto (fun z : ℝ ↦ Real.log z / z) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  filter_upwards [h.eventually (gt_mem_nhds hδ), eventually_gt_atTop 0] with β hβ hp
  exact (Real.log_le_iff_le_exp hp).mp ((div_lt_iff₀ hp).mp hβ).le

theorem width_volume (D B : ℕ) {A L : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hw : ∀ β : ℝ, 0 < β → ∀ J : ℕ,
      (β * (J + 1 : ℝ)) ^ 20 * r ^ width L β J ≤ 1) (hr : 0 < r) :
    ∀ᶠ β : ℝ in atTop, ∀ J I : ℕ,
      (I : ℝ) ≤ (β * (J + 1 : ℝ)) ^ 2 →
      let n := width L β J
      let R := I + reach D B n J
      let z := β * (J + 1 : ℝ)
      (R : ℝ) ≤ z ^ 3 ∧
      A * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * r ^ n ≤ 1 / 16 := by
  filter_upwards [log_room hL, eventually_ge_atTop 16, eventually_ge_atTop A,
    eventually_ge_atTop (2 * ((D : ℝ) + 6)), eventually_ge_atTop ((B : ℝ) + 4)]
    with β hm hb hA' hd hk
  intro J I hI n R z
  have hp : 0 < β := by linarith
  have hβ : β ≤ z := le_mul_of_one_le_right hp.le (by simp)
  have hz : 16 ≤ z := hb.trans hβ
  have hz' : 1 ≤ z := by linarith
  have hz₀ : 0 < z := by linarith
  have hu : (n : ℝ) + 9 ≤ z := hm z hβ
  have hv : (B : ℝ) + (3 * J + 1) + 1 ≤ z := by
    unfold z
    linarith only [mul_le_mul_of_nonneg_right hk
      (show 0 ≤ (J : ℝ) + 1 by positivity), show 0 ≤ (B : ℝ) * J by positivity,
      show 0 ≤ (J : ℝ) by positivity]
  have hR : (R : ℝ) ≤ z ^ 3 := by
    unfold R reach
    push_cast
    have hd' : (D : ℝ) + 6 ≤ z / 2 := by linarith only [hd, hβ]
    have hv' := mul_le_mul (mul_le_mul hd' hv (by positivity) (by positivity)) hu
      (by positivity) (by positivity)
    change (I : ℝ) ≤ z ^ 2 at hI
    linarith only [hv', hI, mul_le_mul_of_nonneg_right hz (sq_nonneg z), sq_nonneg z]
  have hsize : ((2 * R + 1 : ℕ) : ℝ) ≤ z ^ 4 := by
    push_cast
    have hx := one_le_pow₀ (n := 3) hz'
    linarith only [hx, hR, mul_le_mul_of_nonneg_right hz (show 0 ≤ z ^ 3 by positivity)]
  refine ⟨hR, ?_⟩
  rw [le_div_iff₀ (by norm_num), mul_comm _ (16 : ℝ), ← mul_assoc]
  have he : 16 * (A * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4) ≤ z ^ 20 := by
    refine le_trans (mul_le_mul hz (mul_le_mul
      (mul_le_mul (hA'.trans hβ) hβ hp.le hz₀.le)
        (pow_le_pow_left₀ (by positivity) hsize 4) (by positivity) (by positivity))
        (by positivity) hz₀.le) ?_
    rw [show z * (z * z * (z ^ 4) ^ 4) = z ^ 19 by ring]
    exact pow_le_pow_right₀ hz' (by decide)
  exact (mul_le_mul_of_nonneg_right he (pow_nonneg hr.le n)).trans (hw β hp J)

/-- One ball for the exceptional set, large enough to contain every
observed family of collars at every centre simultaneously. -/
def horizon (δ β : ℝ) := ⌈Real.exp (6 * (δ * β))⌉₊

theorem horizon_bounds {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ β : ℝ in atTop,
      (((2 * horizon δ β + 1 : ℕ) : ℝ) ^ 4 ≤ Real.exp (28 * (δ * β))) ∧
      ∀ J : ℕ, (J : ℝ) + 1 ≤ Real.exp (δ * β) →
        (β * (J + 1 : ℝ)) ^ 3 ≤ horizon δ β := by
  filter_upwards [exp_room hδ, eventually_ge_atTop 5] with β hx hβ
  have hp : 0 < β := by linarith
  have h₀ : 1 ≤ Real.exp (6 * (δ * β)) := Real.one_le_exp_iff.mpr (by positivity)
  constructor
  · have h₁ : ((2 * horizon δ β + 1 : ℕ) : ℝ) ≤ Real.exp (7 * (δ * β)) := by
      have hc := Nat.ceil_lt_add_one (Real.exp_pos (6 * (δ * β))).le
      rw [show 7 * (δ * β) = 6 * (δ * β) + δ * β by ring, Real.exp_add]
      unfold horizon
      push_cast
      linarith only [h₀, hc, mul_le_mul_of_nonneg_left (hβ.trans hx)
        (Real.exp_pos (6 * (δ * β))).le]
    refine (pow_le_pow_left₀ (by positivity) h₁ 4).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  · intro J hJ
    refine (pow_le_pow_left₀ (by positivity)
      (mul_le_mul hx hJ (by positivity) (Real.exp_pos _).le) 3).trans ?_
    refine le_trans ?_ (Nat.le_ceil (Real.exp (6 * (δ * β))))
    rw [← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    exact le_of_eq (by ring)

theorem horizon_rates {δ c u τ : ℝ} (hδ : 0 < δ) (hc : 128 * δ ≤ c)
    (hu : 64 * δ ≤ u * τ) (ht : 0 < τ) :
    ∀ᶠ β : ℝ in atTop, ∀ R ≤ horizon δ β,
      ((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c * β / 4)) ≤ 1 / 16 ∧
      ∀ s : ℝ, s ≤ u * β / 2 →
        ((2 * R + 1 : ℕ) : ℝ) ^ 4 * toll (u * β - s) τ ≤ Real.exp (-(δ * β)) := by
  filter_upwards [exp_room hδ, horizon_bounds hδ, eventually_ge_atTop 16,
    eventually_ge_atTop (price ^ 6)] with β he hh hβ hp
  intro R hR
  have h₀ : 0 < β := by linarith
  have h₁ : ((2 * R + 1 : ℕ) : ℝ) ^ 4 ≤ Real.exp (28 * (δ * β)) :=
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hR) 1)) 4).trans hh.1
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right h₁
      (Real.exp_pos _).le) (hβ.trans he) (by norm_num) (by positivity)) ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    linarith only [mul_le_mul_of_nonneg_right hc h₀.le, mul_pos hδ h₀]
  · intro s hs
    unfold toll
    refine le_trans (mul_le_mul h₁ (mul_le_mul_of_nonneg_right (hp.trans he)
      (Real.exp_pos _).le) (mul_nonneg (pow_nonneg price_pos.le _) (Real.exp_pos _).le)
        (Real.exp_pos _).le) ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hu h₀.le, mul_le_mul_of_nonneg_right hs ht.le,
      mul_pos hδ h₀]

theorem exp_tail {ρ p δ β : ℝ} {K : ℕ} (hK : ρ + p ≤ K * δ) (hβ : 0 ≤ β)
    (hvol : (Fintype.card (Site4D N) : ℝ) ≤ Real.exp (ρ * β))
    {x : ℝ} (hx : 0 ≤ x) (he : x ≤ Real.exp (-(δ * β))) :
    (Fintype.card (Site4D N) : ℝ) * x ^ K ≤ Real.exp (-(p * β)) := by
  refine (mul_le_mul hvol (pow_le_pow_left₀ hx he K) (pow_nonneg hx _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hK hβ]

/-- One exceptional set for all centres, all lengths, all exterior
data and all bounded local insertions. Its weighted cost is estimated
under the same retained law. A larger requested decay rate p changes
the number B of allowed skips. -/
theorem many_centres (ha : 0 < a)
    (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2))
    {u : ℝ} (hu : 0 < u) :
    ∃ δ L : ℝ, ∃ D : ℕ, 0 < δ ∧ 0 < L ∧ 0 < D ∧
      ∀ ρ p : ℝ, ∃ B : ℕ, ∀ᶠ β : ℝ in atTop,
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [∀ i, NeZero (Nf i)]
        (h : ∀ μ, Nf μ = 2 * Nc μ),
      (Fintype.card (Site4D Nc) : ℝ) ≤ Real.exp (ρ * β) →
      ∃ E : Set (Link4D Nc → G₂), IsClosed E ∧
        (∀ V ∉ E, ∀ (z : Site4D Nc) (J : ℕ), (J : ℝ) + 1 ≤ Real.exp (δ * β) →
          ∀ I : ℕ, (I : ℝ) ≤ (β * (J + 1 : ℝ)) ^ 2 →
          let n := width L β J
          Pin L₂ a β h z I (I + reach D B n J) J V) ∧
        ∀ W : (Link4D Nc → G₂) → ℝ, Controlled W (u * β) →
          ∀ (f : (Link4D Nc → G₂) → ℝ) (C s : ℝ) (S : Finset (Plaquette4D Nc)),
          Source f C s S → s ≤ u * β / 2 →
          discarded W f E ≤ C * price ^ S.card * Real.exp (-(p * β)) := by
  obtain ⟨D,A,r,c,τ,b,hd,hA,hr,hr',hc,ht,hb,H⟩ := sparse_pin ha ha'
  obtain ⟨L,hL,hw⟩ := log_width hr hr'
  let δ := min (c / 128) (u * τ / 64)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have h₁ : 128 * δ ≤ c := by linarith only [show δ ≤ c / 128 from min_le_left _ _]
  have h₂ : 64 * δ ≤ u * τ := by linarith only [show δ ≤ u * τ / 64 from min_le_right _ _]
  refine ⟨δ, L, D, hδ, hL, hd, fun ρ p ↦ ?_⟩
  obtain ⟨B,hB⟩ := exists_nat_gt ((ρ + p) / δ)
  have hk : ρ + p ≤ ((B + 1 : ℕ) : ℝ) * δ := by
    push_cast
    linarith only [(div_lt_iff₀ hδ).mp hB, hδ]
  refine ⟨B, ?_⟩
  filter_upwards [eventually_ge_atTop b, width_volume D B hA hL hw hr, horizon_bounds hδ,
    horizon_rates hδ h₁ h₂ ht] with β hβ hwidth hcap hrate
  intro Nc Nf _ _ h hvol
  refine ⟨crowded τ (horizon δ β) (B + 1), crowded_closed _ _ _, ?_, ?_⟩
  · intro V hV z J hJ I hI n
    have hR : I + reach D B n J ≤ horizon δ β :=
      Nat.cast_le.mp ((hwidth J I hI).1.trans (hcap.2 J hJ))
    exact H h z hβ n J B I (hrate _ hR).1 (hwidth J I hI).2 V (uncrowded hR hV z)
  · intro W hW f C s S hf hs
    have hp : 0 ≤ β := zero_le_one.trans (hb.trans hβ)
    have hs' : s ≤ u * β := hs.trans (half_le_self (mul_nonneg hu.le hp))
    refine (discard_crowded hW hf hs' τ (horizon δ β) (B + 1)).trans ?_
    rw [mul_assoc (C * price ^ S.card)]
    exact mul_le_mul_of_nonneg_left
      (exp_tail hk hp hvol (mul_nonneg (by positivity) (toll_pos _ _).le)
        ((hrate _ le_rfl).2 s hs))
      (mul_nonneg hf.nonneg (pow_nonneg price_pos.le _))

/-! ## Average over the retained Wilson field -/

def pickupRate (a : ℝ) := min (a / 172800) (1 / (48 * 132825600))

theorem pickupRate_pos (ha : 0 < a) : 0 < pickupRate a :=
  lt_min (by positivity) (by norm_num)

/-- The weight integrating out precisely one fine Wilson field. -/
def retainedWeight (a β : ℝ) (N : Fin 4 → ℕ) [∀ i, NeZero (N i)]
    (V : Link4D M → G₂) :=
  stepStapledWeight G₂ chi (a * β) (wilsonBoltzmann4D chi β (N := N)) V

theorem retained_control (ha : 0 < a) (h : ∀ i, N i = 2 * M i)
    (m : Fin 4 → ℕ) (hm : ∀ i, M i = 2 * m i) (hp : 0 ≤ β)
    (hN : ∀ i, β ≤ N i) :
    Controlled (retainedWeight (M := M) a β N) (pickupRate a * β) := by
  have hw := bare_control M h m hm hp hN le_rfl
  refine hw.step h (mul_nonneg (pickupRate_pos ha).le hp) ?_ ?_
  · have hv := mul_le_mul_of_nonneg_right
      (show pickupRate a ≤ a / 172800 from min_le_left _ _) hp
    linarith only [hv]
  · have hv := mul_le_mul_of_nonneg_right
      (show pickupRate a ≤ 1 / (48 * 132825600) from min_le_right _ _) hp
    linarith only [hv]

/-- Integrate an error with a continuous envelope off a measurable exception. -/
theorem average_with_exception {B₀ : ℝ} (hw : Controlled W r)
    {E : Set (Link4D N → G₂)} (hE : MeasurableSet E)
    {g : (Link4D N → G₂) → ℝ} (hg : Continuous g) (hg₀ : ∀ V, 0 ≤ g V)
    (ha : ∀ V ∉ E, |f V| ≤ g V) (hb : ∀ V, |f V| ≤ B₀) :
    |average W f| ≤ average W g + B₀ * discarded W (fun _ ↦ 1) E := by
  have hi : Integrable (fun V ↦ W V * g V) (linkHaar4D G₂ N) :=
    integrable_continuous_linkHaar4D G₂ (hw.cont.mul hg)
  have he := (bounded_source (N := N) (f := fun _ ↦ 1)
    measurable_const zero_le_one (fun _ ↦ by simp)).integrable hw hE
  let t (V : Link4D N → G₂) := W V * E.indicator (fun _ ↦ |(1 : ℝ)|) V
  have h : Integrable t (linkHaar4D G₂ N) := he
  unfold LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.average
  rw [abs_div, abs_of_pos hw.mass_pos]
  refine (div_le_div_of_nonneg_right abs_integral_le_integral_abs hw.mass_nonneg).trans ?_
  have hv : (∫ V, |W V * f V| ∂linkHaar4D G₂ N) ≤
      ∫ V, W V * g V + B₀ * t V ∂linkHaar4D G₂ N := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hi.add (h.const_mul B₀)) (Eventually.of_forall fun V ↦ ?_)
    dsimp only
    rw [abs_mul, abs_of_pos (hw.pos V)]
    by_cases hV : V ∈ E
    · simp only [t, Set.indicator_of_mem hV, abs_one, mul_one]
      have hx := mul_le_mul_of_nonneg_left (hb V) (hw.pos V).le
      linarith only [hx, mul_nonneg (hw.pos V).le (hg₀ V)]
    · simp only [t, Set.indicator_of_notMem hV, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (ha V hV) (hw.pos V).le
  refine (div_le_div_of_nonneg_right hv hw.mass_nonneg).trans_eq ?_
  rw [integral_add hi (h.const_mul B₀), integral_const_mul, add_div, mul_div_assoc]
  rfl

/-- Integrate an arbitrary error with one bound everywhere and a
sharper bound away from E. -/
theorem average_error (hw : Controlled W r) {E : Set (Link4D N → G₂)} (hE : MeasurableSet E)
    {A B : ℝ} (hA : 0 ≤ A)
    (ha : ∀ V ∉ E, |f V| ≤ A) (hb : ∀ V, |f V| ≤ B) :
    |average W f| ≤ A + B * discarded W (fun _ ↦ 1) E := by
  refine (average_with_exception hw hE (g := fun _ ↦ A) continuous_const
    (fun _ ↦ hA) ha hb).trans_eq ?_
  congr 1
  unfold LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.average
  rw [integral_mul_const]
  change mass W * A / mass W = A
  rw [mul_div_cancel_left₀ _ hw.mass_pos.ne']

section Error

variable {Nf Nc : Fin 4 → ℕ} [∀ i, NeZero (Nf i)] [∀ i, NeZero (Nc i)]
  {h : ∀ μ, Nf μ = 2 * Nc μ} {z : Site4D Nc} {R : ℕ} {V : Link4D Nc → G₂}
  {Φ Ψ : (Link4D Nf → G₂) → ℝ} {X Y : ℝ}

def sliceCov (a β : ℝ) (S' : Link4D Nf → Prop) [DecidablePred S']
    (Φ Ψ : (Link4D Nf → G₂) → ℝ) (U : Link4D Nf → G₂) (V : Link4D Nc → G₂) :=
  stepSetCondExpect G₂ (L₂).carrier.wilsonPlaq (a * β) β S' (fun V ↦ Φ V * Ψ V) V U -
    stepSetCondExpect G₂ (L₂).carrier.wilsonPlaq (a * β) β S' Φ V U *
      stepSetCondExpect G₂ (L₂).carrier.wilsonPlaq (a * β) β S' Ψ V U

theorem abs_sliceCov (a β : ℝ) (S' : Link4D Nf → Prop) [DecidablePred S']
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) (hX : ∀ U, |Φ U| ≤ X) (hY : ∀ U, |Ψ U| ≤ Y)
    (U : Link4D Nf → G₂) (V : Link4D Nc → G₂) :
    |sliceCov a β S' Φ Ψ U V| ≤ 2 * X * Y := by
  have hx := (abs_nonneg _).trans (hX U)
  have hp (u) : |Φ u * Ψ u| ≤ X * Y := by
    rw [abs_mul]
    exact mul_le_mul (hX _) (hY _) (abs_nonneg _) hx
  have he := abs_stepSetCondExpect_le G₂ (L₂).carrier.continuous_wilsonPlaq (a * β) β
    S' (hΦ.mul hΨ) hp V U
  have hi := abs_stepSetCondExpect_le G₂ (L₂).carrier.continuous_wilsonPlaq (a * β) β
    S' hΦ hX V U
  have ho := abs_stepSetCondExpect_le G₂ (L₂).carrier.continuous_wilsonPlaq (a * β) β
    S' hΨ hY V U
  unfold sliceCov
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add he (mul_le_mul hi ho (abs_nonneg _) hx)).trans_eq (by ring)

theorem integrated_covariance {W : (Link4D Nc → G₂) → ℝ} (hw : Controlled W r)
    {E : Set (Link4D Nc → G₂)} (hE : MeasurableSet E)
    (hp : ∀ V ∉ E, Pin L₂ a β h z n R J V)
    (S S' : Link4D Nf → Prop) [DecidablePred S] [DecidablePred S']
    (hS : ∀ e, regNonTreeLinkSet h (concentricBlockBall4D z R) e → S e)
    (hSS' : ∀ e, S e → S' e)
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) (hX : ∀ U, |Φ U| ≤ X) (hY : ∀ U, |Ψ U| ≤ Y)
    (hi : ReadsTreeGaugeOn h (concentricBlockBall4D z (n + 3)) Φ)
    (ho : ∀ U (u : Subtype S → G₂), Ψ (patchLinks S u U) = Ψ U)
    (U : Link4D Nf → G₂) :
    average W (fun V ↦ |sliceCov a β S' Φ Ψ U V|) ≤
      4 * X * Y * (1 / 2 : ℝ) ^ J + 2 * X * Y * discarded W (fun _ ↦ 1) E := by
  have hx := (abs_nonneg _).trans (hX U)
  have hy := (abs_nonneg _).trans (hY U)
  refine (le_abs_self _).trans (average_error hw hE (by positivity) ?_ ?_)
  · intro V hV
    rw [abs_abs]
    exact (hp V hV).covariance S S' hS hSS' hΦ hΨ hX hY hi ho U
  · intro V
    rw [abs_abs]
    exact abs_sliceCov a β S' hΦ hΨ hX hY U V

end Error

/-- First blocking of the Wilson law. The error in replacing each
conditional product by the product of its two conditional means is
integrated in absolute value. The rate p can be prescribed after the
volume rate ρ. The same constants serve all observables and exteriors. -/
theorem wilson_covariance (ha : 0 < a)
    (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2)) :
    ∃ δ L : ℝ, ∃ D : ℕ, 0 < δ ∧ 0 < L ∧ 0 < D ∧
      ∀ ρ p : ℝ, ∃ B : ℕ, ∀ᶠ β : ℝ in atTop,
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [∀ i, NeZero (Nf i)]
        (h : ∀ μ, Nf μ = 2 * Nc μ)
        (m : Fin 4 → ℕ), (∀ μ, Nc μ = 2 * m μ) → (∀ μ, β ≤ Nf μ) →
      (Fintype.card (Site4D Nc) : ℝ) ≤ Real.exp (ρ * β) →
      ∀ (z : Site4D Nc) (J : ℕ), (J : ℝ) + 1 ≤ Real.exp (δ * β) →
      ∀ I : ℕ, (I : ℝ) ≤ (β * (J + 1 : ℝ)) ^ 2 →
      let n := width L β J
      let R := I + reach D B n J
      ∀ (S S' : Link4D Nf → Prop) [DecidablePred S] [DecidablePred S'],
        (∀ e, regNonTreeLinkSet h (concentricBlockBall4D z R) e → S e) →
        (∀ e, S e → S' e) →
      ∀ {Φ Ψ : (Link4D Nf → G₂) → ℝ} {X Y : ℝ},
        Measurable Φ → Measurable Ψ → (∀ U, |Φ U| ≤ X) → (∀ U, |Ψ U| ≤ Y) →
        ReadsTreeGaugeOn h (concentricBlockBall4D z (I + 3)) Φ →
        (∀ U (u : Subtype S → G₂), Ψ (patchLinks S u U) = Ψ U) →
        ∀ U : Link4D Nf → G₂,
        average (retainedWeight (M := Nc) a β Nf) (fun V ↦ |sliceCov a β S' Φ Ψ U V|) ≤
          X * Y * (4 * (1 / 2 : ℝ) ^ J + 2 * Real.exp (-(p * β))) := by
  obtain ⟨δ,L,D,hδ,hL,hd,H⟩ := many_centres ha ha' (pickupRate_pos ha)
  refine ⟨δ,L,D,hδ,hL,hd, fun ρ p ↦ ?_⟩
  obtain ⟨B,hB⟩ := H ρ p
  refine ⟨B, ?_⟩
  filter_upwards [hB, eventually_ge_atTop 0] with β hβ hβ₀
  intro Nc Nf _ _ h m hm hN hv z J hJ I hI n R S S' _ _ hS hS' Φ Ψ X Y hΦ hΨ hX hY hi ho U
  obtain ⟨E,hE,hpin,he⟩ := hβ h hv
  have hw := retained_control ha h m hm hβ₀ hN
  have h₀ := mul_nonneg (pickupRate_pos ha).le hβ₀
  have he' := he _ hw (fun _ ↦ 1) 1 0 ∅
    (bounded_source measurable_const zero_le_one (fun _ ↦ by simp)) (by positivity)
  rw [Finset.card_empty, pow_zero, one_mul, one_mul] at he'
  have hx := (abs_nonneg _).trans (hX U)
  have hy := (abs_nonneg _).trans (hY U)
  refine (integrated_covariance hw hE.measurableSet (fun V hV ↦ hpin V hV z J hJ I hI)
    S S' hS hS' hΦ hΨ hX hY hi ho U).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he'
    (show 0 ≤ X * Y from mul_nonneg hx hy)]

/-! ## Relative control on a single retained field

The oscillation bound holds for every clipped observable. Optimizing
the clipping height pays for both factors in the conditional second
moments, even if one or both insertions have arbitrarily small norm.
-/

open Aperanton.CovarianceThroughTheSecondMomentOfTheSliceMeanAndFarHessianKernelEntries4D

section Quadratic

def clipped (t x : ℝ) := max (-(t ^ 2)) (min (t ^ 2) (t * x))

theorem clipped_bound (t x : ℝ) : |clipped t x| ≤ t ^ 2 := by
  rw [clipped, abs_le]
  exact ⟨le_max_left _ _, max_le (neg_le_self (sq_nonneg _)) (min_le_left _ _)⟩

theorem clipped_cost (t x : ℝ) : |t * x - clipped t x| ≤ 1 / 4 * x ^ 2 := by
  have hh : 0 ≤ t ^ 2 := sq_nonneg _
  have hx : 0 ≤ x ^ 2 := sq_nonneg _
  unfold clipped
  rcases le_total (t ^ 2) (t * x) with h | h
  · rw [min_eq_left h, max_eq_right (neg_le_self hh), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [sq_nonneg (x - 2 * t)]
  rw [min_eq_right h]
  rcases le_total (-(t ^ 2)) (t * x) with g | g
  · rw [max_eq_right g, sub_self, abs_zero]
    positivity
  · rw [max_eq_left g, abs_of_nonpos (sub_nonpos.mpr g)]
    linarith only [sq_nonneg (x + 2 * t)]

private lemma optimized {x y v w ε : ℝ} (hε : 0 < ε)
    (h : ∀ t : ℝ, t * x - t * y ≤ 2 * t ^ 2 * ε + (1 / 4 * v + 1 / 4 * w)) :
    (x - y) ^ 2 ≤ 2 * ε * (v + w) := by
  have hh := h ((x - y) / (4 * ε))
  field_simp at hh
  linarith only [hh]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {L : IsCompactConnectedSimpleLieGroup G} {a₀ : ℝ}
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
  {hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ} {z : Site4D Nc}
  {R : ℕ} {Vc : Link4D Nc → G} {s₀ : G → ℝ}
  {Φ Ψ : (Link4D Nf → G) → ℝ} {X Y : ℝ}

private lemma clip_m {Z : Type*} [MeasurableSpace Z] {Φ : Z → ℝ} (t : ℝ)
    (hm : Measurable Φ) :
    Measurable (fun U ↦ clipped t (Φ U)) :=
  measurable_const.max (measurable_const.min (hm.const_mul _))

private lemma sqb {Z : Type*} {Φ : Z → ℝ} (h : ∀ U, |Φ U| ≤ X) (U) : |Φ U ^ 2| ≤ X ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h U) _

theorem clip_mean (hs : Continuous s₀) (a β : ℝ)
    (S : Link4D Nf → Prop) [DecidablePred S] (t : ℝ)
    (hm : Measurable Φ) (hb : ∀ U, |Φ U| ≤ X)
    (V : Link4D Nc → G) (U : Link4D Nf → G) :
    |t * stepSetCondExpect G s₀ a β S Φ V U -
      stepSetCondExpect G s₀ a β S (fun W ↦ clipped t (Φ W)) V U| ≤
      1 / 4 * stepSetCondExpect G s₀ a β S (fun W ↦ Φ W ^ 2) V U := by
  let f (W : Link4D Nf → G) := t * Φ W - clipped t (Φ W)
  let g (W : Link4D Nf → G) := 1 / 4 * Φ W ^ 2
  have hf : Measurable f := (hm.const_mul t).sub (clip_m t hm)
  have hg : Measurable g := (hm.pow_const 2).const_mul _
  have hh (W) : |f W| ≤ g W := clipped_cost _ _
  have hb₁ (W) : |t * Φ W| ≤ |t| * X := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb W) (abs_nonneg _)
  have hb₂ (W) : |g W| ≤ 1 / 4 * X ^ 2 := by
    unfold g
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
    exact mul_le_mul_of_nonneg_left (sqb hb W) (by norm_num)
  have hb₃ (W) : |f W| ≤ 1 / 4 * X ^ 2 :=
    (hh W).trans ((le_abs_self _).trans (hb₂ W))
  have hd := stepSetCondExpect_mono G hs a β S hf hg hb₃ hb₂
    (fun W ↦ (abs_le.mp (hh W)).2) V U
  have hl := stepSetCondExpect_mono G hs a β S (hg.const_mul (-1)) hf
    (B₁ := 1 / 4 * X ^ 2) (fun W ↦ by rw [neg_one_mul, abs_neg]; exact hb₂ W) hb₃
    (fun W ↦ by rw [neg_one_mul]; exact (abs_le.mp (hh W)).1) V U
  rw [stepSetCondExpect_const_mul, neg_one_mul] at hl
  have he := abs_le.mpr ⟨hl, hd⟩
  unfold f g at he
  rw [stepSetCondExpect_sub G hs a β S (hm.const_mul t) (clip_m t hm) hb₁
    (fun W ↦ clipped_bound t (Φ W)), stepSetCondExpect_const_mul,
    stepSetCondExpect_const_mul] at he
  exact he

/-- The one-sided oscillation at an arbitrary inside exterior extends
to comparison with the larger mean at any other exterior. -/
theorem Pin.compare (hp : Pin L a₀ β hNf z n R J Vc)
    (S S' : Link4D Nf → Prop) [DecidablePred S] [DecidablePred S']
    (hS : ∀ e, regNonTreeLinkSet hNf (concentricBlockBall4D z R) e → S e)
    (hSS' : ∀ e, S e → S' e)
    (hm : Measurable Φ) (hb : ∀ U, |Φ U| ≤ X)
    (hi : ReadsTreeGaugeOn hNf (concentricBlockBall4D z (n + 3)) Φ)
    (U U₀ : Link4D Nf → G) :
    stepSetCondExpect G L.carrier.wilsonPlaq (a₀ * β) β S Φ Vc U -
      stepSetCondExpect G L.carrier.wilsonPlaq (a₀ * β) β S' Φ Vc U₀ ≤
        2 * X * (1 / 2 : ℝ) ^ J := by
  let P := stepSetCondExpect G L.carrier.wilsonPlaq (a₀ * β) β S Φ Vc
  let c := P U - 2 * X * (1 / 2 : ℝ) ^ J
  have hs := L.carrier.continuous_wilsonPlaq
  have h (W) : c ≤ P W := by
    have hh : P U - P W ≤ 2 * X * (1 / 2 : ℝ) ^ J :=
      (abs_le.mp (hp S hS Φ hm hb hi U W)).2
    exact sub_le_comm.mp hh
  have hh := stepSetCondExpect_mono G hs (a₀ * β) β S' measurable_const
    (measurable_stepSetCondExpect G hs (a₀ * β) β S hm Vc)
    (fun _ ↦ le_rfl : ∀ _ : Link4D Nf → G, |c| ≤ |c|)
    (abs_stepSetCondExpect_le G hs (a₀ * β) β S hm hb Vc) h Vc U₀
  rw [stepSetCondExpect_const G hs, stepSetCondExpect_tower G hs _ _ _ _ hSS' hm hb] at hh
  exact sub_le_comm.mp hh

theorem Pin.comparison_sq (hp : Pin L a₀ β hNf z n R J Vc)
    (S S' : Link4D Nf → Prop) [DecidablePred S] [DecidablePred S']
    (hS : ∀ e, regNonTreeLinkSet hNf (concentricBlockBall4D z R) e → S e)
    (hSS' : ∀ e, S e → S' e)
    (hm : Measurable Φ) (hb : ∀ U, |Φ U| ≤ X)
    (hi : ReadsTreeGaugeOn hNf (concentricBlockBall4D z (n + 3)) Φ)
    (U U₀ : Link4D Nf → G) :
    (stepSetCondExpect G L.carrier.wilsonPlaq (a₀ * β) β S Φ Vc U -
      stepSetCondExpect G L.carrier.wilsonPlaq (a₀ * β) β S' Φ Vc U₀) ^ 2 ≤
        2 * (1 / 2 : ℝ) ^ J *
          (stepSetCondExpect G L.carrier.wilsonPlaq (a₀ * β) β S (fun W ↦ Φ W ^ 2) Vc U +
           stepSetCondExpect G L.carrier.wilsonPlaq (a₀ * β) β S' (fun W ↦ Φ W ^ 2) Vc U₀) := by
  refine optimized (by positivity) fun t ↦ ?_
  have hc := hp.compare S S' hS hSS' (clip_m t hm) (fun W ↦ clipped_bound t (Φ W))
    (fun W W' hw ↦ congrArg (clipped t) (hi W W' hw)) U U₀
  have hl := (abs_le.mp (clip_mean L.carrier.continuous_wilsonPlaq (a₀ * β) β S t
    hm hb Vc U)).2
  have hr := (abs_le.mp (clip_mean L.carrier.continuous_wilsonPlaq (a₀ * β) β S' t
    hm hb Vc U₀)).1
  linarith only [hc, hl, hr]

/-- Relative second-moment contraction at every fixed exterior. The
bound is independent of the sup norm used to justify the integrals. -/
theorem Pin.relative_variance (hp : Pin L a₀ β hNf z n R J Vc)
    (S S' : Link4D Nf → Prop) [DecidablePred S] [DecidablePred S']
    (hS : ∀ e, regNonTreeLinkSet hNf (concentricBlockBall4D z R) e → S e)
    (hSS' : ∀ e, S e → S' e)
    (hm : Measurable Φ) (hb : ∀ U, |Φ U| ≤ X)
    (hi : ReadsTreeGaugeOn hNf (concentricBlockBall4D z (n + 3)) Φ)
    (U : Link4D Nf → G) :
    let P := stepSetCondExpect G L.carrier.wilsonPlaq (a₀ * β) β S Φ Vc
    let Q := fun f ↦ stepSetCondExpect G L.carrier.wilsonPlaq (a₀ * β) β S' f Vc U
    Q (fun W ↦ (P W - Q Φ) ^ 2) ≤ 4 * (1 / 2 : ℝ) ^ J * Q (fun W ↦ Φ W ^ 2) := by
  intro P Q
  let s := L.carrier.wilsonPlaq
  let a := a₀ * β
  let d := 2 * (1 / 2 : ℝ) ^ J
  let f (W : Link4D Nf → G) := Φ W ^ 2
  let g := stepSetCondExpect G s a β S f Vc
  have hs : Continuous s := L.carrier.continuous_wilsonPlaq
  have hg : Measurable g := measurable_stepSetCondExpect G hs a β S (hm.pow_const 2) Vc
  have hg' (W) : |g W| ≤ X ^ 2 :=
    abs_stepSetCondExpect_le G hs a β S (hm.pow_const 2) (sqb hb) Vc W
  have hP : Measurable P := measurable_stepSetCondExpect G hs a β S hm Vc
  have hP' (W) : |P W - Q Φ| ≤ X + |Q Φ| :=
    (abs_sub _ _).trans (add_le_add (abs_stepSetCondExpect_le G hs a β S hm hb Vc W) le_rfl)
  have hq (W) : |g W + Q f| ≤ X ^ 2 + |Q f| :=
    (abs_add_le _ _).trans (add_le_add (hg' W) le_rfl)
  have ht (W) : |d * (g W + Q f)| ≤ |d| * (X ^ 2 + |Q f|) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hq W) (abs_nonneg _)
  have ho : Q (fun W ↦ (P W - Q Φ) ^ 2) ≤ Q (fun W ↦ d * (g W + Q f)) :=
    stepSetCondExpect_mono G hs a β S' ((hP.sub measurable_const).pow_const 2)
      ((hg.add measurable_const).const_mul d) (sqb hP') ht
      (fun W ↦ hp.comparison_sq S S' hS hSS' hm hb hi W U) Vc U
  have h₂ : Q g = Q f := stepSetCondExpect_tower G hs a β S S' hSS' (hm.pow_const 2)
    (sqb hb) Vc U
  have h₃ : Q (fun W ↦ d * (g W + Q f)) = d * (Q g + Q f) := by
    have hx := stepSetCondExpect_add G hs a β S' hg
      (measurable_const : Measurable (fun _ : Link4D Nf → G ↦ Q f)) hg'
      (fun _ ↦ le_rfl : ∀ _ : Link4D Nf → G, |Q f| ≤ |Q f|) Vc U
    rw [stepSetCondExpect_const G hs] at hx
    exact (stepSetCondExpect_const_mul G s a β S' d (fun W ↦ g W + Q f) Vc U).trans
      (congrArg (d * ·) hx)
  refine ho.trans_eq ?_
  rw [h₃, h₂]
  change d * (Q f + Q f) = 4 * (1 / 2 : ℝ) ^ J * Q f
  unfold d
  ring

theorem Pin.relative_covariance (hp : Pin L a₀ β hNf z n R J Vc)
    (S S' : Link4D Nf → Prop) [DecidablePred S] [DecidablePred S']
    (hS : ∀ e, regNonTreeLinkSet hNf (concentricBlockBall4D z R) e → S e)
    (hSS' : ∀ e, S e → S' e)
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) (hX : ∀ U, |Φ U| ≤ X) (hY : ∀ U, |Ψ U| ≤ Y)
    (hi : ReadsTreeGaugeOn hNf (concentricBlockBall4D z (n + 3)) Φ)
    (ho : ∀ U (u : Subtype S → G), Ψ (patchLinks S u U) = Ψ U) (U : Link4D Nf → G) :
    let Q := fun f ↦ stepSetCondExpect G L.carrier.wilsonPlaq (a₀ * β) β S' f Vc U
    (Q (fun W ↦ Φ W * Ψ W) - Q Φ * Q Ψ) ^ 2 ≤
      4 * (1 / 2 : ℝ) ^ J * Q (fun W ↦ Φ W ^ 2) * Q (fun W ↦ Ψ W ^ 2) := by
  intro Q
  have hs := L.carrier.continuous_wilsonPlaq
  have he := stepSetCondExpect_cov_sq_le_of_sliceMean G hs (a₀ * β) β S S' hSS' hΦ hΨ
    hX hY Vc ho (Q Φ) 0 U
  simp only [sub_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_right (hp.relative_variance S S' hS hSS' hΦ hX hi U)
    (stepSetCondExpect_nonneg G hs (a₀ * β) β S' (hΨ.pow_const 2)
      (sqb hY) (fun _ ↦ sq_nonneg _) Vc U))

end Quadratic

/-! ## The product estimate with the fine second moments -/

section Joint

variable {Φ Ψ : (Link4D N → G₂) → ℝ} {X Y : ℝ}

/-- Mean in the entire fine field at fixed retained links. -/
def pickup (a β : ℝ) (Φ : (Link4D N → G₂) → ℝ) (V : Link4D M → G₂) :=
  stepSetCondExpect G₂ chi (a * β) β (fun _ ↦ True) Φ V 1

theorem pickup_eq (a β : ℝ) (Φ : (Link4D N → G₂) → ℝ) (V : Link4D M → G₂) :
    pickup a β Φ V =
      stepStapledWeight G₂ chi (a * β) (fun U ↦ wilsonBoltzmann4D chi β U * Φ U) V /
        retainedWeight a β N V := by
  rw [pickup, stepSetCondExpect_eq_div, stepSetPartition_eq_stepSetIntegral,
    stepSetIntegral_true_eq, stepSetIntegral_true_eq]
  unfold retainedWeight stepStapledWeight
  simp only [mul_one, mul_assoc]

theorem pickup_continuous (a β : ℝ) (hΦ : Continuous Φ) :
    Continuous (pickup (M := M) a β Φ) := by
  have hχ : Continuous chi := continuous_charPlaq G₂ su2FundRep
  have hw := continuous_wilsonBoltzmann4D G₂ (N := N) hχ β
  simp_rw [show pickup (M := M) a β Φ = _ from funext (pickup_eq a β Φ)]
  exact (continuous_stepStapledWeight G₂ hχ (a * β) (hw.mul hΦ)).div
    (continuous_stepStapledWeight G₂ hχ (a * β) hw)
    fun V ↦ (stepStapledWeight_pos G₂ hχ (a * β) hw (wilsonBoltzmann4D_pos _ _) V).ne'

theorem average_pickup (M : Fin 4 → ℕ) [∀ i, NeZero (M i)] (a β : ℝ)
    (hΦ : Continuous Φ) :
    average (retainedWeight (M := M) a β N) (pickup a β Φ) = ymExpect4D G₂ chi β N Φ := by
  have hχ : Continuous chi := continuous_charPlaq G₂ su2FundRep
  have hw := continuous_wilsonBoltzmann4D G₂ (N := N) hχ β
  have he (V : Link4D M → G₂) : retainedWeight a β N V * pickup a β Φ V =
      stepStapledWeight G₂ chi (a * β) (fun U ↦ wilsonBoltzmann4D chi β U * Φ U) V := by
    have hp : 0 < retainedWeight a β N V :=
      stepStapledWeight_pos G₂ hχ (a * β) hw (wilsonBoltzmann4D_pos _ _) V
    rw [pickup_eq, mul_div_cancel₀ _ hp.ne']
  unfold LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.average mass
  simp_rw [he]
  unfold retainedWeight
  have hf : Continuous (fun U ↦ wilsonBoltzmann4D chi β U * Φ U) := hw.mul hΦ
  rw [integral_stepStapledWeight G₂ hχ _ hf,
    integral_stepStapledWeight G₂ hχ _ hw]
  rfl

theorem pickup_nonneg (a β : ℝ) (hΦ : Measurable Φ) (hX : ∀ U, |Φ U| ≤ X)
    (V : Link4D M → G₂) : 0 ≤ pickup a β (fun U ↦ Φ U ^ 2) V :=
  stepSetCondExpect_nonneg G₂ (continuous_charPlaq G₂ su2FundRep) (a * β) β
    (fun _ ↦ True) (hΦ.pow_const 2) (B := X ^ 2) (fun W ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hX W) _) (fun _ ↦ sq_nonneg _) V 1

/-- The term left on the retained links after integrating the two
insertions separately. -/
def pairMean (M : Fin 4 → ℕ) [∀ i, NeZero (M i)] (a β : ℝ)
    (Φ Ψ : (Link4D N → G₂) → ℝ) :=
  average (retainedWeight (M := M) a β N)
    (fun V ↦ pickup a β Φ V * pickup a β Ψ V)

theorem pair_difference (hw : Controlled (retainedWeight (M := M) a β N) r)
    (hΦ : Continuous Φ) (hΨ : Continuous Ψ) :
    ymExpect4D G₂ chi β N (fun U ↦ Φ U * Ψ U) - pairMean M a β Φ Ψ =
      average (retainedWeight (M := M) a β N) (sliceCov a β (fun _ ↦ True) Φ Ψ 1) := by
  have hh : Continuous (fun U ↦ Φ U * Ψ U) := hΦ.mul hΨ
  rw [← average_pickup M a β hh]
  have h1 : Integrable (fun V ↦ retainedWeight a β N V *
      pickup a β (fun U ↦ Φ U * Ψ U) V) (linkHaar4D G₂ M) := integrable_continuous_linkHaar4D G₂
      (hw.cont.mul (pickup_continuous a β hh))
  have h2 : Integrable (fun V ↦ retainedWeight a β N V *
      (pickup a β Φ V * pickup a β Ψ V)) (linkHaar4D G₂ M) := integrable_continuous_linkHaar4D G₂
      (hw.cont.mul ((pickup_continuous a β hΦ).mul (pickup_continuous a β hΨ)))
  unfold pairMean LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.average
  rw [← sub_div, ← integral_sub h1 h2]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun V ↦ (mul_sub _ _ _).symm)

theorem average_scale_add (hw : Controlled W r)
    {g : (Link4D N → G₂) → ℝ} (hf : Continuous f) (hg : Continuous g) (d : ℝ) :
    average W (fun V ↦ d * (f V + g V)) = d * (average W f + average W g) := by
  have hi : Integrable (fun V ↦ W V * f V) (linkHaar4D G₂ N) :=
    integrable_continuous_linkHaar4D G₂ (hw.cont.mul hf)
  have hj : Integrable (fun V ↦ W V * g V) (linkHaar4D G₂ N) :=
    integrable_continuous_linkHaar4D G₂ (hw.cont.mul hg)
  unfold LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.average
  rw [← add_div, ← mul_div_assoc, ← integral_add hi hj, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun V ↦ by dsimp only; ring)

private lemma young_sq {x y z d : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : z ^ 2 ≤ 4 * d ^ 2 * x * y) : |z| ≤ d * (x + y) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs]
  linarith only [h, sq_nonneg (d * x - d * y)]

theorem integrated_relative {h : ∀ i, N i = 2 * M i} {z : Site4D M} {R : ℕ}
    {E : Set (Link4D M → G₂)} (hE : MeasurableSet E)
    (hw : Controlled (retainedWeight (M := M) a β N) r)
    (hp : ∀ V ∉ E, Pin L₂ a β h z n R (2 * J) V)
    (S : Link4D N → Prop) [DecidablePred S]
    (hS : ∀ e, regNonTreeLinkSet h (concentricBlockBall4D z R) e → S e)
    (hΦ : Continuous Φ) (hΨ : Continuous Ψ) (hX : ∀ U, |Φ U| ≤ X) (hY : ∀ U, |Ψ U| ≤ Y)
    (hi : ReadsTreeGaugeOn h (concentricBlockBall4D z (n + 3)) Φ)
    (ho : ∀ U (u : Subtype S → G₂), Ψ (patchLinks S u U) = Ψ U) :
    |ymExpect4D G₂ chi β N (fun U ↦ Φ U * Ψ U) - pairMean M a β Φ Ψ| ≤
      (1 / 2 : ℝ) ^ J * (ymExpect4D G₂ chi β N (fun U ↦ Φ U ^ 2) +
        ymExpect4D G₂ chi β N (fun U ↦ Ψ U ^ 2)) +
      2 * X * Y * discarded (retainedWeight (M := M) a β N) (fun _ ↦ 1) E := by
  have h₁ : Continuous (fun U ↦ Φ U ^ 2) := hΦ.pow 2
  have h₂ : Continuous (fun U ↦ Ψ U ^ 2) := hΨ.pow 2
  rw [pair_difference hw hΦ hΨ, ← average_pickup M a β h₁,
    ← average_pickup M a β h₂, ← average_scale_add hw
      (pickup_continuous a β h₁) (pickup_continuous a β h₂)]
  refine average_with_exception hw hE
    (continuous_const.mul ((pickup_continuous a β h₁).add
      (pickup_continuous a β h₂))) (fun V ↦ mul_nonneg (by positivity)
        (add_nonneg (pickup_nonneg a β hΦ.measurable hX V)
          (pickup_nonneg a β hΨ.measurable hY V))) ?_
    (abs_sliceCov a β _ hΦ.measurable hΨ.measurable hX hY 1)
  intro V hV
  have hh := (hp V hV).relative_covariance S (fun _ ↦ True) hS (fun _ _ ↦ trivial)
    hΦ.measurable hΨ.measurable hX hY hi ho 1
  dsimp only at hh
  rw [Nat.mul_comm 2 J, pow_mul] at hh
  exact young_sq (by positivity) (pickup_nonneg a β hΦ.measurable hX V)
    (pickup_nonneg a β hΨ.measurable hY V) hh

/-- The two insertions may both depend on the scale. The cost of the
retained-field approximation uses their fine second moments at that
scale, plus an absolute error of arbitrarily prescribed exponential
rate on tori of at most exponential volume. -/
theorem wilson_relative (ha : 0 < a)
    (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2)) :
    ∃ δ L : ℝ, ∃ D : ℕ, 0 < δ ∧ 0 < L ∧ 0 < D ∧
      ∀ ρ p : ℝ, ∃ B : ℕ, ∀ᶠ β : ℝ in atTop,
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [∀ i, NeZero (Nf i)]
        (h : ∀ μ, Nf μ = 2 * Nc μ)
        (m : Fin 4 → ℕ), (∀ μ, Nc μ = 2 * m μ) → (∀ μ, β ≤ Nf μ) →
      (Fintype.card (Site4D Nc) : ℝ) ≤ Real.exp (ρ * β) →
      ∀ (z : Site4D Nc) (J : ℕ), (↑(2 * J : ℕ) : ℝ) + 1 ≤ Real.exp (δ * β) →
      ∀ I : ℕ, (I : ℝ) ≤ (β * ((2 * J : ℕ) + 1 : ℝ)) ^ 2 →
      let n := width L β (2 * J)
      let R := I + reach D B n (2 * J)
      ∀ (S : Link4D Nf → Prop) [DecidablePred S],
        (∀ e, regNonTreeLinkSet h (concentricBlockBall4D z R) e → S e) →
      ∀ {Φ Ψ : (Link4D Nf → G₂) → ℝ} {X Y : ℝ},
        Continuous Φ → Continuous Ψ → (∀ U, |Φ U| ≤ X) → (∀ U, |Ψ U| ≤ Y) →
        ReadsTreeGaugeOn h (concentricBlockBall4D z (I + 3)) Φ →
        (∀ U (u : Subtype S → G₂), Ψ (patchLinks S u U) = Ψ U) →
        |ymExpect4D G₂ chi β Nf (fun U ↦ Φ U * Ψ U) - pairMean Nc a β Φ Ψ| ≤
          (1 / 2 : ℝ) ^ J * (ymExpect4D G₂ chi β Nf (fun U ↦ Φ U ^ 2) +
            ymExpect4D G₂ chi β Nf (fun U ↦ Ψ U ^ 2)) + 2 * X * Y * Real.exp (-(p * β)) := by
  obtain ⟨δ,L,D,hδ,hL,hd,H⟩ := many_centres ha ha' (pickupRate_pos ha)
  refine ⟨δ,L,D,hδ,hL,hd, fun ρ p ↦ ?_⟩
  obtain ⟨B,hB⟩ := H ρ p
  refine ⟨B, ?_⟩
  filter_upwards [hB, eventually_ge_atTop 0] with β hβ hβ₀
  intro Nc Nf _ _ h m hm hN hv z J hJ I hI n R S _ hS Φ Ψ X Y hΦ hΨ hX hY hi ho
  obtain ⟨E,hE,hpin,he⟩ := hβ h hv
  have hw := retained_control ha h m hm hβ₀ hN
  have h₀ := mul_nonneg (pickupRate_pos ha).le hβ₀
  have he' := he _ hw (fun _ ↦ 1) 1 0 ∅
    (bounded_source measurable_const zero_le_one (fun _ ↦ by simp)) (by positivity)
  rw [Finset.card_empty, pow_zero, one_mul, one_mul] at he'
  have hx := (abs_nonneg _).trans (hX 1)
  have hy := (abs_nonneg _).trans (hY 1)
  exact (integrated_relative hE.measurableSet hw
    (fun V hV ↦ hpin V hV z (2 * J) hJ I hI) S hS hΦ hΨ hX hY hi ho).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left he' (by positivity)))

end Joint

end
end Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D
