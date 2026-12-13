/-
  Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
  The shield of one rung for a pickup that reads the core ball of radius one (the blocks a
  kernel force or a plaquette across a block face reads), at every outside, with pockets; and
  the covariance of such a pickup with any observable off its slice.
-/
import Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

set_option linter.style.header false

/-!
# The shield of one rung for a two-block pickup, and the decay of its covariances

## What it binds

The one-rung conditional mean `stepSetCondExpect` of a slice of fine links at a fixed coarse
field, the wide-slice reference pickup, the clean-ball cutoff and reference centre of root 921,
the fat-centre theorem of root 922 (`concentricFatBall_stepSetCondExpect_centred_le`), the joint
rough weight of root 1008 (`strideGroups_jointRough_allOutsides_freeOfSlice_le_pow`), the tower
rule of root 914 and the pull-out of root 922.

## What it proves

* `TBS1` (`concentricTwoBlockCore_buffered_stepSetCondExpect_centred_allVc`). Root 921's centred
  clean-ball reduction at every coarse field and every superset slice, for a pickup that reads
  the core ball of radius one around `z₀` and is Lipschitz along the fat-core chart
  coordinates: on the ball of radius `m + 2` with the cushion `m`,
  `|stepSetCondExpect S ((Φ − c₀) χ₀)| ≤ L_G chainSlopeConst κ ℓ_c lam m / κ`.
* `TBS2` (`oneRung_twoBlockCore_shield_all_outsides`). THE SHIELD OF ONE BALL FOR A TWO-BLOCK
  PICKUP: on every doubled torus, for a slice that holds the ball of radius `m + 1 + D₀ + 4`,
  a coarse field with small plaquettes four cells further, EVERY outside: the conditional mean
  of the pickup is within `2 ε₁ + 4 B (2 (m + 1) + 9)⁴ exp(−c_gain β / 4)` of the wide-slice
  reference pickup.
* `TBS3` (`stepSetCondExpect_cov_le_of_pinned`). THE COVARIANCE OF A PINNED PICKUP: FROM a bound
  `ε` of the distance of the one-rung mean of `Φ` over a slice `S_a` from one number at every
  outside, for every slice `S ⊇ S_a` and every bounded measurable `Ψ` that does not read `S_a`:
  `|E_S[Φ Ψ] − E_S[Φ] E_S[Ψ]| ≤ 2 ε sup|Ψ|` at every outside of `S` (the tower rule and the
  pull-out).
* `TBS4` (`oneRung_twoBlockCore_cov_decay_all_outsides`). THE DECAY: under the hypotheses of
  `TBS2`, the covariance of the two-block pickup with any bounded measurable observable off the
  ball's slice is at most `2 (2 ε₁ + 4 B (2 (m + 1) + 9)⁴ exp(−c_gain β / 4)) sup|Ψ|`, under the
  one-rung mean of every slice that holds the ball's slice and at every outside.

## How it meets the other roots

Root 1008's shield takes a pickup of ONE block. A kernel force of a coarse link reads the
links of two neighbouring blocks, and so does a plaquette across a block face: `TBS2` is the
shield in the form those pickups have, by root 922's theorem in the place of root 910's, and
`TBS4` is the decay of the fibre covariance that the second moment of the Hessian kernel of
root 1050 reads, with `ε₁` falling as the cushion `m` grows. The two proofs carried over are
generated from the library's own texts by named substitutions
(`unify/hand_20261210b/gen2b/gen_twoblock.pl`).

## Its strength

`TBS1`, `TBS2`, `TBS4` hold for a continuous bounded pickup that is unchanged by the gauge
moves trivial on the coarse sites and Lipschitz in the fat-core chart coordinates; the pocket
term of `TBS2` does not fall with the radius, as in root 1008's one-ball form. `TBS3` has no
hypothesis beyond its pinning bound.

## The domain of the theorems

`TBS3`: every compact second countable Hausdorff group, every continuous plaquette function,
every doubled pair of tori. `TBS1`, `TBS2`, `TBS4`: every compact connected simple Lie group,
every doubled torus, the kernel's sharpness `0 < a_ker ≤ 1 / (10¹⁷ d²)`.
-/

set_option autoImplicit false

namespace Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D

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

open private ite_neg_nbac TreeGaugeLocalOn4D regNonTree_cutoff_zero_transfers_to_superset
  from Aperanton.NestedBallAnnulusOneRungContractionAndCoarseLocalMean4D

open private card_regCollar3_ball_le_oswp3 blockFibreLieDim_pos_oswp3
  from Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

noncomputable section

/-! ## Section 1 (`TBS1`). The centred clean-ball reduction for a two-block pickup -/

/-- **`TBS1` (`concentricTwoBlockCore_buffered_stepSetCondExpect_centred_allVc`).** Root 921's
    centred clean-ball reduction at every coarse field and every superset slice, for a pickup
    that reads the core ball of radius one around `z₀`: on the ball of radius `m + 2` with the
    cushion `m`, by root 922's fat-centre theorem at the core radius one. -/
theorem concentricTwoBlockCore_buffered_stepSetCondExpect_centred_allVc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (m : ℕ)
        {a_ker β r_sf r_plaq r_align BΨ L_G : ℝ}
        (Vc : Link4D Nc → G)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ)
        (S : Link4D Nf → Prop) [DecidablePred S],
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        Continuous Ψ_in →
        0 ≤ L_G →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ 1 → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂) →
        (∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U e)) =
              Ψ_in (fun e ↦ carrierOnto L (U e))) →
        (∀ e : Link4D Nf,
          regNonTreeLinkSet hNf
            (concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1) ∪
              regTwoBlockBuffer4D Nc (concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1))) e →
          S e) →
        let B₀ := concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1)
        let W_bg : NonTreeIn4D Nc Nf hNf B₀ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
        let D := annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let ε₁ := L_G * chainSlopeConst κ ℓ_c lam m / κ
        let χ₀ := cleanBallGroupCutoff4D L hNf z₀ (m + 1) Vc r_sf r_plaq r_align
        let c₀ := cleanBallRefCenter4D L hNf z₀ (m + 1) a_ker β r_sf r_plaq r_align Ψ_in Vc
        (∀ y y' : Fin (coalesceFatDim D m 1 (m + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ m 1 y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ m 1 y'))| ≤
            L_G * Real.sqrt (∑ j : Fin (coalesceFatDim D m 1 (m + 1)), (y j - y' j) ^ 2)) →
        |c₀| ≤ BΨ ∧
        ∀ U : Link4D Nf → G,
          |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
            (fun U' ↦ (Ψ_in (fun e ↦ carrierOnto L (U' e)) - c₀) * χ₀ U') Vc U| ≤ ε₁ := by
  obtain ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, hccb2⟩ :=
    concentricFatBall_stepSetCondExpect_centred_le L
  refine ⟨r_0, hr_0_pos, hr_0_lt, hr_0_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ m a_ker β r_sf r_plaq r_align BΨ L_G Vc Ψ_in S _
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hS_sub
    B₀ W_bg D κ ℓ_c lam ε₁ χ₀ c₀ hΨ_lip
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm_le hr_0_lt
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hs_conj : ∀ h u : G, L.carrier.wilsonPlaq (h * u * h⁻¹) = L.carrier.wilsonPlaq u :=
    L.carrier.wilsonPlaq_conj
  have hc₀_bd : |c₀| ≤ BΨ :=
    (cleanBallRefCenter4D_locality_and_bound L hNf z₀ (m + 1) a_ker β r_sf r_plaq r_align
      hrsf_pos hr_lt_chart hΨ_c hΨ_bd hΨ_inv).1 Vc
  refine ⟨hc₀_bd, fun U ↦ ?_⟩
  let Λ_buf := regTwoBlockBuffer4D Nc B₀
  let K := regBufferCleanEvent4D L hNf B₀ W_bg Vc r_plaq r_align
  let S₁ := regNonTreeLinkSet hNf (B₀ ∪ Λ_buf)
  let Φ : (Link4D Nf → G) → ℝ := fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))
  have hΦ_c : Continuous Φ :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  have hB0 : 0 ≤ BΨ := (abs_nonneg _).trans (hΨ_bd (fun _ ↦ 1))
  have hκ_pos_nn : 0 < κ := by
    have hc : 0 < sharpNonTreeCoercivityConst a_ker :=
      lt_min (by norm_num) (div_pos ha_pos (by norm_num))
    have hk : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
    have hbc : 0 ≤ (β / 8) * sharpNonTreeCoercivityConst a_ker :=
      mul_nonneg (by linarith) hc.le
    change 0 < (β / 8) * sharpNonTreeCoercivityConst a_ker + killingRatio L / 48
    linarith
  have hℓ_nn : 0 ≤ ℓ_c := by
    dsimp only [ℓ_c]; unfold annulusCleanCrossConst
    have hc := (cleanStapledKerCrossConst_pos L).le; positivity
  have hlam_nn : 0 ≤ lam := by dsimp only [lam]; positivity
  have hε₁_nn : 0 ≤ ε₁ :=
    div_nonneg (mul_nonneg hLG (chainSlopeConst_nonneg hκ_pos_nn hℓ_nn hlam_nn m)) hκ_pos_nn.le
  have h1B_m : MeasurableSet (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf) :=
    (condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf B₀ (a_ker * β) β W_bg
      hrsf_pos hr_lt_chart).1
  obtain ⟨hκh_m, hκh_b, hκ_nn, _, _, hκ_clean⟩ :=
    regBufferCleanCutoff4D_props L hNf B₀ W_bg Vc r_plaq r_align
  have hχ₀_m : Measurable χ₀ := (measurable_const.indicator h1B_m).mul hκh_m
  have hχ₀_nn : ∀ U', 0 ≤ χ₀ U' := fun U' ↦
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U') (hκ_nn _)
  have hχ₀_le1 : ∀ U', χ₀ U' ≤ 1 := fun U' ↦ by
    dsimp only [χ₀, cleanBallGroupCutoff4D]
    have h1 : (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U' ≤ 1 := by
      by_cases h : U' ∈ regNonTreeChartEvent4D L hNf B₀ W_bg r_sf
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]; exact zero_le_one
    have h2 : regBufferCleanLift4D L hNf B₀ W_bg Vc r_plaq r_align U' ≤ 1 :=
      (le_abs_self _).trans (hκh_b U')
    nlinarith [Set.indicator_nonneg (s := regNonTreeChartEvent4D L hNf B₀ W_bg r_sf)
      (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) U', hκ_nn (fun u ↦ treeGaugeFixedNonTree hNf U' u.1)]
  have hχ₀_b : ∀ U', |χ₀ U'| ≤ 1 := fun U' ↦ by
    rw [abs_of_nonneg (hχ₀_nn U')]; exact hχ₀_le1 U'
  have hχ₀_loc : TreeGaugeLocalOn4D hNf (B₀ ∪ Λ_buf) χ₀ := fun {U₁ U₂} hagree ↦ by
    dsimp only [χ₀, cleanBallGroupCutoff4D]
    have hmem : U₁ ∈ regNonTreeChartEvent4D L hNf B₀ W_bg r_sf ↔
        U₂ ∈ regNonTreeChartEvent4D L hNf B₀ W_bg r_sf := by
      unfold regNonTreeChartEvent4D
      refine forall_congr' fun w ↦ ?_
      rw [hagree w.1 (Finset.mem_union_left _ w.2)]
    have hi : (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U₁ =
        (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U₂ := by
      by_cases h1 : U₁ ∈ regNonTreeChartEvent4D L hNf B₀ W_bg r_sf
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hmem.mp h1)]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun h2 ↦ h1 (hmem.mpr h2))]
    have hbuf : regBufferCleanLift4D L hNf B₀ W_bg Vc r_plaq r_align U₁ =
        regBufferCleanLift4D L hNf B₀ W_bg Vc r_plaq r_align U₂ := by
      unfold regBufferCleanLift4D
      congr 1; funext u
      exact hagree u.1 (Finset.mem_union_right _ u.2)
    rw [hi, hbuf]
  let den := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
    S₁ χ₀ Vc (fun _ ↦ 1)
  by_cases hden : den = 0
  · have hzero_all := (regNonTree_cutoff_zero_transfers_to_superset G hNf (B₀ ∪ Λ_buf)
      hs_c hs_conj (a_ker * β) β Vc (F := fun U' ↦ Φ U' - c₀)
      hχ₀_m (hΦ_c.sub continuous_const).measurable
      hχ₀_b (BF := 2 * BΨ) (fun U' ↦ (abs_sub _ _).trans
        (by linarith [hΨ_bd (fun e ↦ carrierOnto L (U' e)), hc₀_bd]))
      hχ₀_nn hχ₀_loc hden S hS_sub U).2
    change |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
      (fun U' ↦ (Φ U' - c₀) * χ₀ U') Vc U| ≤ ε₁
    rw [hzero_all, abs_zero]
    exact hε₁_nn
  · have hden_nn : 0 ≤ den := by
      have h0 := stepSetIntegral_mono G hs_c (a_ker * β) β S₁ measurable_const hχ₀_m
        (B₁ := 0) (fun _ ↦ le_of_eq abs_zero) hχ₀_b hχ₀_nn Vc (fun _ ↦ 1)
      rwa [stepSetIntegral_const, mul_zero] at h0
    have hden_pos : 0 < den := lt_of_le_of_ne hden_nn (Ne.symm hden)
    have hK_m := measurableSet_regBufferCleanEvent4D L hNf B₀ W_bg Vc r_plaq r_align
    have hpos_of_mem : ∀ b ∈ K,
        0 < regBufferCleanCutoff4D L hNf B₀ W_bg Vc r_plaq r_align b := fun b hb ↦ by
      unfold regBufferCleanCutoff4D; rw [Set.indicator_of_mem hb]; exact zero_lt_one
    have hccb_inst := (hccb2 hNf z₀ m 1 W_bg Λ_buf (∅ : Finset (Site4D Nc)) K Vc Ψ_in
      (disjoint_regTwoBlockBuffer4D Nc B₀) hK_m
      ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
      (fun b hb W p hp ↦ (hκ_clean b (hpos_of_mem b hb) W).1 p hp)
      (fun b hb W ℓ hℓ η hη σ ↦ (hκ_clean b (hpos_of_mem b hb) W).2 ℓ hℓ η hη σ)
      hΨ_c hLG hΨ_bd (fun {U₁ U₂} h ↦ hΨ_loc h)
      (Finset.disjoint_empty_right (B₀ ∪ Λ_buf)) hΨ_inv hΨ_lip).1
    rw [Finset.union_empty] at hccb_inst
    have hF₁_eq : (fun U' : Link4D Nf → G ↦
        (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun V ↦ Φ V) U' *
          K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * (1 : ℝ)) =
        fun U' ↦ Φ U' * χ₀ U' := by
      funext U'
      have hbuf : bufferValuesOf hNf Λ_buf U' = fun u ↦ treeGaugeFixedNonTree hNf U' u.1 := rfl
      rw [hbuf]
      dsimp only [χ₀, cleanBallGroupCutoff4D, regBufferCleanLift4D, regBufferCleanCutoff4D,
        K, B₀, W_bg, Λ_buf]
      by_cases hU : U' ∈ regNonTreeChartEvent4D L hNf B₀ W_bg r_sf
      · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]; ring
      · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU]; ring
    have hG₁_eq : (fun U' : Link4D Nf → G ↦
        (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U' *
          K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * (1 : ℝ)) = χ₀ := by
      funext U'
      have hbuf : bufferValuesOf hNf Λ_buf U' = fun u ↦ treeGaugeFixedNonTree hNf U' u.1 := rfl
      rw [hbuf]
      dsimp only [χ₀, cleanBallGroupCutoff4D, regBufferCleanLift4D, regBufferCleanCutoff4D,
        K, B₀, W_bg, Λ_buf]
      ring
    rw [hF₁_eq, hG₁_eq] at hccb_inst
    have hbilin_S₁ : ∀ V₁ V₂ : Link4D Nf → G,
        stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            S₁ (fun U' ↦ Φ U' * χ₀ U') Vc V₁ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            S₁ χ₀ Vc V₂ ≤
        stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            S₁ (fun U' ↦ (Φ U' + ε₁) * χ₀ U') Vc V₂ *
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
            S₁ χ₀ Vc V₁ := fun V₁ V₂ ↦ by
      have hexp : (fun U' : Link4D Nf → G ↦ (Φ U' + ε₁) * χ₀ U') =
          fun U' ↦ Φ U' * χ₀ U' + ε₁ * χ₀ U' := by funext U'; ring
      rw [hexp, stepSetIntegral_add G hs_c (a_ker * β) β S₁
          (h₁ := fun U' ↦ Φ U' * χ₀ U') (h₂ := fun U' ↦ ε₁ * χ₀ U')
          (hΦ_c.measurable.mul hχ₀_m) (hχ₀_m.const_mul ε₁)
          (B₁ := BΨ) (fun U' ↦ by
            rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hχ₀_b U')).trans (hΨ_bd _))
          (B₂ := ε₁) (fun U' ↦ by
            rw [abs_mul, abs_of_nonneg hε₁_nn]; exact mul_le_of_le_one_right hε₁_nn (hχ₀_b U'))
          Vc V₂,
        stepSetIntegral_const_mul]
      linarith [hccb_inst V₁ V₂]
    have hΦχ_b : ∀ U', |Φ U' * χ₀ U'| ≤ BΨ := fun U' ↦ by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hχ₀_b U')).trans (hΨ_bd _)
    -- Step 1: evaluate at `(U_var, 1)` and `(1, U_var)` on `S₁`, giving `|(Φ - c₀) χ₀|` mean `≤ ε₁`
    have hc₀_val : c₀ =
        stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          S₁ (fun U' ↦ Φ U' * χ₀ U') Vc (fun _ ↦ 1) / den := by
      dsimp only [c₀, cleanBallRefCenter4D, B₀, S₁, Λ_buf, χ₀]
      exact ite_neg_nbac hden _ _
    have hS₁_pt : ∀ U_var : Link4D Nf → G,
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
          (fun U' ↦ (Φ U' - c₀) * χ₀ U') Vc U_var| ≤ ε₁ := fun U_var ↦ by
      have hb1 := hbilin_S₁ U_var (fun _ ↦ 1)
      have hb2 := hbilin_S₁ (fun _ ↦ 1) U_var
      have hexp : ∀ V : Link4D Nf → G,
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
            (fun U' ↦ (Φ U' + ε₁) * χ₀ U') Vc V =
          stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
            (fun U' ↦ Φ U' * χ₀ U') Vc V +
          ε₁ * stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
            χ₀ Vc V := fun V ↦ by
        have hf : (fun U' : Link4D Nf → G ↦ (Φ U' + ε₁) * χ₀ U') =
            fun U' ↦ Φ U' * χ₀ U' + ε₁ * χ₀ U' := by funext U'; ring
        rw [hf, stepSetIntegral_add G hs_c (a_ker * β) β S₁
            (h₁ := fun U' ↦ Φ U' * χ₀ U') (h₂ := fun U' ↦ ε₁ * χ₀ U')
            (hΦ_c.measurable.mul hχ₀_m) (hχ₀_m.const_mul ε₁) hΦχ_b
            (B₂ := ε₁) (fun U' ↦ by
              rw [abs_mul, abs_of_nonneg hε₁_nn]; exact mul_le_of_le_one_right hε₁_nn (hχ₀_b U'))
            Vc V,
          stepSetIntegral_const_mul]
      rw [hexp (fun _ ↦ 1)] at hb1
      rw [hexp U_var] at hb2
      let a_u := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
        (fun U' ↦ Φ U' * χ₀ U') Vc U_var
      let g_u := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
        χ₀ Vc U_var
      let a_0 := stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
        (fun U' ↦ Φ U' * χ₀ U') Vc (fun _ ↦ 1)
      let P_u := stepSetPartition G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
        Vc U_var
      have hPu_pos : 0 < P_u := stepSetPartition_pos G hs_c (a_ker * β) β S₁ Vc U_var
      have hgu_le_Pu : g_u ≤ P_u := by
        dsimp only [g_u, P_u]
        rw [stepSetPartition_eq_stepSetIntegral]
        exact stepSetIntegral_mono G hs_c (a_ker * β) β S₁ hχ₀_m measurable_const
          hχ₀_b (B₂ := 1) (fun _ ↦ le_of_eq abs_one) hχ₀_le1 Vc U_var
      have hsub_fn : (fun U' : Link4D Nf → G ↦ (Φ U' - c₀) * χ₀ U') =
          fun U' ↦ Φ U' * χ₀ U' + (-c₀) * χ₀ U' := by funext U'; ring
      rw [hsub_fn, stepSetCondExpect_add G hs_c (a_ker * β) β S₁
          (h₁ := fun U' ↦ Φ U' * χ₀ U') (h₂ := fun U' ↦ (-c₀) * χ₀ U')
          (hΦ_c.measurable.mul hχ₀_m) (hχ₀_m.const_mul (-c₀)) hΦχ_b
          (B₂ := BΨ) (fun U' ↦ by
            rw [abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hχ₀_b U')).trans
              ((abs_neg c₀).le.trans hc₀_bd))
          Vc U_var,
        stepSetCondExpect_const_mul, stepSetCondExpect_eq_div, stepSetCondExpect_eq_div]
      change |a_u / P_u + (-c₀) * (g_u / P_u)| ≤ ε₁
      rw [hc₀_val]
      have hid : a_u / P_u + (-(a_0 / den)) * (g_u / P_u) =
          (a_u * den - a_0 * g_u) / (den * P_u) := by
        have hd_ne := hden_pos.ne'
        have hp_ne := hPu_pos.ne'
        field_simp
        ring
      rw [hid, abs_div, abs_of_pos (mul_pos hden_pos hPu_pos),
        div_le_iff₀ (mul_pos hden_pos hPu_pos)]
      have habs : |a_u * den - a_0 * g_u| ≤ ε₁ * (den * g_u) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      exact habs.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hgu_le_Pu hden_pos.le) hε₁_nn)
    -- Step 2: pass from `S₁` to any superset `S` by `stepSetCondExpect_tower` (Root 914 `NST1`)
    have hg_m : Measurable (fun U' : Link4D Nf → G ↦ (Φ U' - c₀) * χ₀ U') :=
      (hΦ_c.sub continuous_const).measurable.mul hχ₀_m
    have hg_b : ∀ U' : Link4D Nf → G, |(Φ U' - c₀) * χ₀ U'| ≤ 2 * BΨ := fun U' ↦ by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hχ₀_b U')).trans
        ((abs_sub _ _).trans (by linarith [hΨ_bd (fun e ↦ carrierOnto L (U' e)), hc₀_bd]))
    rw [← stepSetCondExpect_tower G hs_c (a_ker * β) β S₁ S hS_sub hg_m hg_b Vc U]
    exact abs_stepSetCondExpect_le G hs_c (a_ker * β) β S
      (measurable_stepSetCondExpect G hs_c (a_ker * β) β S₁ hg_m Vc) hS₁_pt Vc U

/-! ## Section 2 (`TBS2`). The shield of one ball for a two-block pickup -/

private lemma choose_twoBlock_shield_radii
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker) :
    ∃ (r_sf r_plaq r_align : ℝ),
      0 < r_sf ∧
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
        haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      0 < r_plaq ∧ 0 < r_align ∧
      (∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (m : ℕ) {β BΨ L_G : ℝ}
        (Vc : Link4D Nc → G) (Ψ_in : (Link4D Nf → carrierRange L) → ℝ)
        (S : Link4D Nf → Prop) [DecidablePred S],
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → Continuous Ψ_in → 0 ≤ L_G →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ 1 → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂) →
        (∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U e)) =
              Ψ_in (fun e ↦ carrierOnto L (U e))) →
        (∀ e : Link4D Nf,
          regNonTreeLinkSet hNf
            (concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1) ∪
              regTwoBlockBuffer4D Nc (concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1))) e → S e) →
        let B₀ := concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1)
        let W_bg : NonTreeIn4D Nc Nf hNf B₀ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
        let D := annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let ε₁ := L_G * chainSlopeConst κ ℓ_c lam m / κ
        let χ₀ := cleanBallGroupCutoff4D L hNf z₀ (m + 1) Vc r_sf r_plaq r_align
        let c₀ := cleanBallRefCenter4D L hNf z₀ (m + 1) a_ker β r_sf r_plaq r_align Ψ_in Vc
        (∀ y y' : Fin (coalesceFatDim D m 1 (m + 1)) → ℝ,
          (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ m 1 y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ m 1 y'))| ≤
            L_G * Real.sqrt (∑ j : Fin (coalesceFatDim D m 1 (m + 1)), (y j - y' j) ^ 2)) →
        |c₀| ≤ BΨ ∧
        ∀ U : Link4D Nf → G,
          |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
            (fun U' ↦ (Ψ_in (fun e ↦ carrierOnto L (U' e)) - c₀) * χ₀ U') Vc U| ≤ ε₁) := by
  obtain ⟨r_1, hr1_pos, hr1_lt, hr1_100, hball_thm⟩ :=
    concentricTwoBlockCore_buffered_stepSetCondExpect_centred_allVc L
  have hm_pos : 0 < (blockFibreLieDim L : ℝ) := Nat.cast_pos.mpr (blockFibreLieDim_pos_oswp3 L)
  have hsm_pos : 0 < Real.sqrt (blockFibreLieDim L : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hd_pos : 0 < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  have hcc_pos : 0 < cleanCollarPathRadius L := by
    let g_rad : ℝ := min (cleanCollarChartRadius L / 2)
      (Classical.choose (exists_ball_subset_exp_lieTangent (carrierRange L)
        (isClosed_carrierRange L)) / 2)
    have hdef : cleanCollarPathRadius L = g_rad ^ 2 / (32 * Real.sqrt (L.repDim : ℝ)) := rfl
    have hr_b := cleanCollarChartRadius_pos L
    have hδ₀ := (Classical.choose_spec (exists_ball_subset_exp_lieTangent (carrierRange L)
      (isClosed_carrierRange L))).1
    have hgp : 0 < g_rad := lt_min (by positivity) (by positivity)
    rw [hdef]; positivity
  let cap_sc : ℝ := sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ))
  have hcap_pos : 0 < cap_sc := div_pos hc_a_pos (by positivity)
  let r_m_0 : ℝ := min r_1
    (min (1 / 100) (min (cap_sc / 8) (cleanCollarPathRadius L / 30)))
  have hrm0_pos : 0 < r_m_0 := lt_min hr1_pos
    (lt_min (by norm_num) (lt_min (div_pos hcap_pos (by norm_num))
      (div_pos hcc_pos (by norm_num))))
  let r_sf : ℝ := r_m_0 / Real.sqrt (blockFibreLieDim L : ℝ)
  have hrsf_pos : 0 < r_sf := div_pos hrm0_pos hsm_pos
  have hrm_eq : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf = r_m_0 :=
    mul_div_cancel₀ r_m_0 hsm_pos.ne'
  let r_plaq : ℝ := cap_sc / 4
  have hrplaq_pos : 0 < r_plaq := div_pos hcap_pos (by norm_num)
  let r_align : ℝ := min (cap_sc / 4) (cleanCollarPathRadius L / 4)
  have hralign_pos : 0 < r_align := lt_min (div_pos hcap_pos (by norm_num))
    (div_pos hcc_pos (by norm_num))
  have hrm1 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_1 := by
    rw [hrm_eq]; exact min_le_left _ _
  have hrm100 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 := by
    rw [hrm_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hrm_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrm1 hr1_lt
  have hr_cap : 2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤ cap_sc := by
    have h1 : r_m_0 ≤ cap_sc / 8 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 : r_align ≤ cap_sc / 4 := min_le_left _ _
    rw [mul_assoc, hrm_eq]; dsimp only [r_plaq]; linarith only [h1, h2, hcap_pos]
  have hcol_cap : 2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
      cleanCollarPathRadius L := by
    have h1 : r_m_0 ≤ cleanCollarPathRadius L / 30 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have h2 : r_align ≤ cleanCollarPathRadius L / 4 := min_le_right _ _
    rw [mul_assoc, hrm_eq]; linarith only [h1, h2]
  refine ⟨r_sf, r_plaq, r_align, hrsf_pos, hrm100, hrm_lt, hrplaq_pos, hralign_pos, ?_⟩
  intro Nc Nf _ _ hNf z₀ m β BΨ L_G Vc Ψ_in S _ ha_max hβ hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hS_sub
    _ _ _ _ _ _ _ _ _ hΨ_lip
  exact hball_thm hNf z₀ m Vc Ψ_in S ha_pos ha_max hβ hrsf_pos hrplaq_pos.le hralign_pos.le
    hrm1 hr_cap hcol_cap hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hS_sub hΨ_lip

/-- **`TBS2` (`oneRung_twoBlockCore_shield_all_outsides`).** THE SHIELD OF ONE BALL FOR A
    TWO-BLOCK PICKUP, at every outside, with pockets: root 1008's one-ball shield for a pickup
    that reads the core ball of radius one around `z₀` and is Lipschitz in the fat-core chart
    coordinates, on the ball of radius `m + 2` with the cushion `m`. -/
theorem oneRung_twoBlockCore_shield_all_outsides
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf : ℝ) (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < r_sf ∧ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (m : ℕ)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_ball : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈ concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4)) → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4) + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ) {BΨ L_G : ℝ}
        (_hΨ_c : Continuous Ψ_in) (_hLG : 0 ≤ L_G)
        (_hΨ_bd : ∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ)
        (_hΨ_loc : ∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ 1 → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂)
        (_hΨ_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U' : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U' e)) =
              Ψ_in (fun e ↦ carrierOnto L (U' e)))
        (_hΨ_lip : ∀ y y' :
            Fin (coalesceFatDim (annulusShellDim4D L hNf z₀ 0 (m + 1 + 1)) m 1 (m + 1)) → ℝ,
          (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ m 1 y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ m 1 y'))| ≤
            L_G * Real.sqrt (∑ j, (y j - y' j) ^ 2))
        (U : Link4D Nf → G),
        let D_0 := annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := L_G * chainSlopeConst κ ℓ_c lam₀ m / κ
        let Φ : (Link4D Nf → G) → ℝ := fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S Φ Vc U -
            wideSliceRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β S Φ Vc| ≤
          2 * ε₁ + 4 * BΨ * ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)) := by
  obtain ⟨r_sf, r_plaq, r_align, hrsf_pos, hrm100, hrm_lt, hrplaq_pos, hralign_pos, hball_w⟩ :=
    choose_twoBlock_shield_radii L ha_pos
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, hjrw⟩ :=
    strideGroups_jointRough_allOutsides_freeOfSlice_le_pow L ha_pos ha_max
      hrsf_pos hrm_lt hrplaq_pos hralign_pos
  refine ⟨r_sf, D₀, c_gain, T_c_max, β_c, hrsf_pos, hrm100, hD₀_pos, hcg_pos, hTc_pos, hβc_1, ?_⟩
  intro Nc Nf _ _ hNf z₀ m S _ hS_ball Vc T_c hTc_nn hTc_le hVc β hβ
    Ψ_in BΨ L_G hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hΨ_lip U D_0 κ ℓ_c lam₀ ε₁ Φ
  have hβ_nn : 0 ≤ β := (zero_le_one.trans hβc_1).trans hβ
  have hB0 : 0 ≤ BΨ := (abs_nonneg _).trans (hΨ_bd (fun _ ↦ 1))
  let B₀ := concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1)
  have hS_buf : ∀ e : Link4D Nf,
      regNonTreeLinkSet hNf (B₀ ∪ regTwoBlockBuffer4D Nc B₀) e → S e := fun e he ↦ by
    refine hS_ball e he.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    rcases Finset.mem_union.mp he.2 with hB | hbuf
    · have hd := (Finset.mem_filter.mp hB).2.2; omega
    · obtain ⟨hcol2, _⟩ := Finset.mem_sdiff.mp hbuf
      obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hcol2
      have hzy := (Finset.mem_filter.mp hy).2.2
      rw [siteInfDist_symm _ y] at hwy
      exact (siteInfDist_triangle z₀ y _).trans (by omega)
  have hS₀ : ∀ e : Link4D Nf,
      e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
      fineBlock4D hNf e.1 ∈ regCollarBlocks Nc D₀ (regCollarBlocks Nc 3 B₀) → S e :=
    fun e hnt he ↦ by
      obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp he
      obtain ⟨_, x, hx, hyx⟩ := Finset.mem_filter.mp hy
      have hzx := (Finset.mem_filter.mp hx).2.2
      rw [siteInfDist_symm _ y] at hwy
      rw [siteInfDist_symm y x] at hyx
      have h1 := siteInfDist_triangle z₀ x (fineBlock4D hNf e.1)
      have h2 := siteInfDist_triangle x y (fineBlock4D hNf e.1)
      have hd : siteInfDist z₀ (fineBlock4D hNf e.1) ≤ (m + 1) + (D₀ + 4) := by omega
      exact hS_ball e hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
  have hVc₀ : ∀ P_c : Plaquette4D Nc,
      P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3 B₀) →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c := fun P_c hPc ↦ by
    obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hPc
    obtain ⟨_, x, hx, hyx⟩ := Finset.mem_filter.mp hy
    have hzx := (Finset.mem_filter.mp hx).2.2
    rw [siteInfDist_symm _ y] at hwy
    rw [siteInfDist_symm y x] at hyx
    have h1 := siteInfDist_triangle z₀ x P_c.1
    have h2 := siteInfDist_triangle x y P_c.1
    have hd : siteInfDist z₀ P_c.1 ≤ (m + 1) + (D₀ + 4) + 4 := by omega
    exact hVc P_c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
  obtain ⟨hc₀_bd, hclean_S⟩ := hball_w hNf z₀ m Vc Ψ_in S ha_max hβ_nn
    hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hS_buf hΨ_lip
  let χ₀ := cleanBallGroupCutoff4D L hNf z₀ (m + 1) Vc r_sf r_plaq r_align
  let c₀ := cleanBallRefCenter4D L hNf z₀ (m + 1) a_ker β r_sf r_plaq r_align Ψ_in Vc
  obtain ⟨hχ₀_m, hχ₀_r⟩ := cleanBallGroupCutoff4D_measurable_and_range L hNf z₀ (m + 1) Vc
    hrsf_pos hrm_lt r_plaq r_align
  have hΦ_c : Continuous Φ :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  let idx₀ : ℕ → ℕ := fun j ↦ (j + 1) * (D₀ + 2)
  have hg₀ := card_regCollar3_ball_le_oswp3 z₀ (m + 1)
  have hrough_at : ∀ U₀ : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
        (fun U' ↦ 1 - χ₀ U') Vc U₀ ≤
        ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)) := fun U₀ ↦ by
    obtain ⟨q₀, _, h2q₀, _, hj0⟩ := hjrw hNf z₀ (m + 1) (idx := idx₀) (by dsimp [idx₀]; omega)
      (fun j ↦ by dsimp [idx₀]; nlinarith) 0 hg₀ (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      S hS₀ (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      Vc hTc_nn hTc_le hVc₀ (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hβ U₀
    have h0 := hj0 0 (le_refl 0)
    have hrw : (fun U' ↦ (1 - χ₀ U') * roughRangeProd
        (fun i ↦ strideAnnulusGroupCutoff4D L hNf z₀ (m + 1) (idx₀ i) Vc r_sf r_plaq r_align)
          0 0 U') =
        fun U' ↦ 1 - χ₀ U' := by
      funext U'; unfold roughRangeProd; rw [Finset.Ico_self, Finset.prod_empty, mul_one]
    rw [hrw, pow_one] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left h2q₀ (by positivity))
  have hcent_at : ∀ U₀ : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S Φ Vc U₀ -
          c₀| ≤
        ε₁ + 2 * BΨ * (((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 *
          Real.exp (-(c_gain * β / 4))) := fun U₀ ↦ by
    let f_cl : (Link4D Nf → G) → ℝ := fun U' ↦ (Φ U' - c₀) * χ₀ U'
    let f_ro : (Link4D Nf → G) → ℝ := fun U' ↦ (Φ U' - c₀) * (1 - χ₀ U')
    have hfcl_m : Measurable f_cl := (hΦ_c.measurable.sub measurable_const).mul hχ₀_m
    have hfro_m : Measurable f_ro :=
      (hΦ_c.measurable.sub measurable_const).mul (measurable_const.sub hχ₀_m)
    have hfcl_b : ∀ U', |f_cl U'| ≤ 2 * BΨ := fun U' ↦ by
      have h1 : |Φ U' - c₀| ≤ 2 * BΨ :=
        (abs_sub _ _).trans (by linarith [hΨ_bd (fun e ↦ carrierOnto L (U' e)), hc₀_bd])
      rw [abs_mul, abs_of_nonneg (hχ₀_r U').1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hχ₀_r U').2).trans h1
    have hfro_pt : ∀ U', |f_ro U'| ≤ 2 * BΨ * (1 - χ₀ U') := fun U' ↦ by
      have h1 : |Φ U' - c₀| ≤ 2 * BΨ :=
        (abs_sub _ _).trans (by linarith [hΨ_bd (fun e ↦ carrierOnto L (U' e)), hc₀_bd])
      have h2 : 0 ≤ 1 - χ₀ U' := sub_nonneg.mpr (hχ₀_r U').2
      rw [abs_mul, abs_of_nonneg h2]
      exact mul_le_mul_of_nonneg_right h1 h2
    have hfro_b : ∀ U', |f_ro U'| ≤ 2 * BΨ := fun U' ↦
      (hfro_pt U').trans (by nlinarith [mul_nonneg hB0 (hχ₀_r U').1])
    have h1m_m : Measurable (fun U' ↦ 1 - χ₀ U') := measurable_const.sub hχ₀_m
    have h1m_b : ∀ U', |1 - χ₀ U'| ≤ 1 := fun U' ↦ by
      rw [abs_of_nonneg (sub_nonneg.mpr (hχ₀_r U').2)]
      exact sub_le_self 1 (hχ₀_r U').1
    have hdecomp_Φ : Φ = fun U' ↦ c₀ + (f_cl U' + f_ro U') := by
      funext U'; dsimp only [f_cl, f_ro]; ring
    have hrw1 := stepSetCondExpect_add G L.carrier.continuous_wilsonPlaq (a_ker * β) β S
      (h₁ := fun _ ↦ c₀) (h₂ := fun U' ↦ f_cl U' + f_ro U')
      measurable_const (hfcl_m.add hfro_m) (B₁ := |c₀|) (fun _ ↦ le_rfl)
      (B₂ := 4 * BΨ) (fun U' ↦ (abs_add_le _ _).trans (by linarith [hfcl_b U', hfro_b U']))
      Vc U₀
    rw [stepSetCondExpect_const G L.carrier.continuous_wilsonPlaq (a_ker * β) β S c₀ Vc U₀]
      at hrw1
    have hrw2 := stepSetCondExpect_add G L.carrier.continuous_wilsonPlaq (a_ker * β) β S
      hfcl_m hfro_m hfcl_b hfro_b Vc U₀
    have hro_up := stepSetCondExpect_mono G L.carrier.continuous_wilsonPlaq (a_ker * β) β S
      hfro_m (h1m_m.const_mul (2 * BΨ)) hfro_b
      (B₂ := 2 * BΨ) (fun U' ↦ by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * BΨ)]
        exact (mul_le_of_le_one_right (by positivity) (h1m_b U')))
      (fun U' ↦ (le_abs_self _).trans (hfro_pt U')) Vc U₀
    rw [stepSetCondExpect_const_mul G L.carrier.wilsonPlaq (a_ker * β) β S (2 * BΨ) _ Vc U₀]
      at hro_up
    have hro_lo := stepSetCondExpect_mono G L.carrier.continuous_wilsonPlaq (a_ker * β) β S
      (h1m_m.const_mul (-(2 * BΨ))) hfro_m
      (B₁ := 2 * BΨ) (fun U' ↦ by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * BΨ)]
        exact (mul_le_of_le_one_right (by positivity) (h1m_b U')))
      hfro_b (fun U' ↦ by
        have h := (neg_abs_le (f_ro U')).trans' (neg_le_neg (hfro_pt U'))
        linarith only [h]) Vc U₀
    rw [stepSetCondExpect_const_mul G L.carrier.wilsonPlaq (a_ker * β) β S (-(2 * BΨ)) _ Vc U₀]
      at hro_lo
    have hro_abs : |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S f_ro Vc U₀| ≤
        2 * BΨ * (((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4))) := by
      have hr := hrough_at U₀
      have hm := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * BΨ)
      rw [abs_le]
      exact ⟨by linarith only [hro_lo, hm], by linarith only [hro_up, hm]⟩
    have hcl_abs : |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S f_cl Vc U₀| ≤ ε₁ := hclean_S U₀
    have heq_sub : stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S Φ Vc U₀ - c₀ =
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S f_cl Vc U₀ +
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S f_ro Vc U₀ := by
      conv_lhs => rw [hdecomp_Φ]
      linarith only [hrw1, hrw2]
    rw [heq_sub]
    exact (abs_add_le _ _).trans (add_le_add hcl_abs hro_abs)
  have h1 := hcent_at U
  have h2 := hcent_at (canonicalFineField hNf Vc)
  unfold wideSliceRefPickup
  have htri : |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
        (a_ker * β) β S Φ Vc U -
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
        (a_ker * β) β S Φ Vc (canonicalFineField hNf Vc)| ≤
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
        (a_ker * β) β S Φ Vc U - c₀| +
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
        (a_ker * β) β S Φ Vc (canonicalFineField hNf Vc) - c₀| := by
    have hid : stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S Φ Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S Φ Vc (canonicalFineField hNf Vc) =
        (stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S Φ Vc U - c₀) -
        (stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
          (a_ker * β) β S Φ Vc (canonicalFineField hNf Vc) - c₀) := by ring
    rw [hid]; exact abs_sub _ _
  linarith only [htri, h1, h2]


/-! ## Section 3 (`TBS3`). The covariance of a pinned pickup with an observable off its slice -/

/-- **`TBS3` (`stepSetCondExpect_cov_le_of_pinned`).** THE COVARIANCE OF A PINNED PICKUP. FROM a
    bound `ε` of the distance of the one-rung mean of `Φ` over the slice `S_a` from one number
    `c`, at every outside: for every slice `S` that holds `S_a` and every bounded measurable
    `Ψ` that is unchanged by a patch of `S_a`, the covariance of `Φ` and `Ψ` under the one-rung
    mean of `S` is at most `2 ε sup|Ψ|`, at every outside of `S`. -/
theorem stepSetCondExpect_cov_le_of_pinned (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {Φ Ψ : (Link4D Nf → G) → ℝ} (hΦ_m : Measurable Φ) (hΨ_m : Measurable Ψ)
    {BΦ BΨ c ε : ℝ} (hΦ_b : ∀ U, |Φ U| ≤ BΦ) (hΨ_b : ∀ U, |Ψ U| ≤ BΨ)
    (Vc : Link4D Nc → G)
    (hΨ_off : ∀ (U' : Link4D Nf → G) (u : Subtype S_a → G),
      Ψ (patchLinks S_a u U') = Ψ U')
    (hpin : ∀ U' : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c| ≤ ε)
    (U : Link4D Nf → G) :
    |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ Φ U' * Ψ U') Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ Vc U *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Ψ Vc U| ≤ 2 * ε * BΨ := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hpin U)
  have hBΨ : 0 ≤ BΨ := (abs_nonneg _).trans (hΨ_b U)
  have hBΦ : 0 ≤ BΦ := (abs_nonneg _).trans (hΦ_b U)
  have hEa_m : Measurable (fun U' : Link4D Nf → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U') :=
    measurable_stepSetCondExpect G (Nf := Nf) (Nc := Nc) hs a β S_a hΦ_m Vc
  have hg_m : Measurable (fun U' : Link4D Nf → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c) :=
    hEa_m.sub measurable_const
  -- the tower rule for `Φ`, and the inner mean as `c` plus its distance from `c`
  have hfun1 : (fun U' : Link4D Nf → G ↦
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U') =
      fun U' ↦ c + (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c) := by
    funext U'
    ring
  have hadd1 : stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        (fun U' ↦ c + (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c)) Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun _ ↦ c) Vc U +
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
          (fun U' ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c) Vc U :=
    stepSetCondExpect_add G hs a β S (h₁ := fun _ ↦ c)
      (h₂ := fun U' ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c)
      measurable_const hg_m (B₁ := |c|) (fun _ ↦ le_rfl) (B₂ := ε) hpin Vc U
  have hT1 : stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ Vc U =
      c + stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        (fun U' ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c) Vc U := by
    rw [← stepSetCondExpect_tower G hs a β S_a S hsub hΦ_m hΦ_b Vc U, hfun1, hadd1,
      stepSetCondExpect_const G hs a β S c Vc U]
  -- the tower rule for `Φ Ψ`, the pull-out of `Ψ`, and the same split
  have hΦΨ_m : Measurable (fun U' : Link4D Nf → G ↦ Φ U' * Ψ U') := hΦ_m.mul hΨ_m
  have hΦΨ_b : ∀ U' : Link4D Nf → G, |Φ U' * Ψ U'| ≤ BΦ * BΨ := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hΦ_b U') (hΨ_b U') (abs_nonneg _) hBΦ
  have hpull : (fun U' : Link4D Nf → G ↦
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a (fun U'' ↦ Φ U'' * Ψ U'') Vc U') =
      fun U' ↦ c * Ψ U' +
        Ψ U' * (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c) := by
    funext U'
    rw [stepSetCondExpect_pull_out_off_set G s a β S_a Φ Ψ Vc U' (hΨ_off U')]
    ring
  have hΨg_m : Measurable (fun U' : Link4D Nf → G ↦
      Ψ U' * (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c)) :=
    hΨ_m.mul hg_m
  have hΨg_b : ∀ U' : Link4D Nf → G,
      |Ψ U' * (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c)| ≤ BΨ * ε :=
    fun U' ↦ by
      rw [abs_mul]
      exact mul_le_mul (hΨ_b U') (hpin U') (abs_nonneg _) hBΨ
  have hcΨ_b : ∀ U' : Link4D Nf → G, |c * Ψ U'| ≤ |c| * BΨ := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hΨ_b U') (abs_nonneg _)
  have hadd2 : stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        (fun U' ↦ c * Ψ U' +
          Ψ U' * (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c)) Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ c * Ψ U') Vc U +
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
          (fun U' ↦ Ψ U' *
            (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c)) Vc U :=
    stepSetCondExpect_add G hs a β S (hΨ_m.const_mul c) hΨg_m hcΨ_b hΨg_b Vc U
  have hT2 : stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ Φ U' * Ψ U') Vc U =
      c * stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Ψ Vc U +
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
          (fun U' ↦ Ψ U' *
            (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c)) Vc U := by
    rw [← stepSetCondExpect_tower G hs a β S_a S hsub hΦΨ_m hΦΨ_b Vc U, hpull, hadd2,
      stepSetCondExpect_const_mul G s a β S c Ψ Vc U]
  -- the three bounds and the algebra
  have hb1 := abs_stepSetCondExpect_le G hs a β S hΨg_m hΨg_b Vc U
  have hb2 := abs_stepSetCondExpect_le G hs a β S hg_m hpin Vc U
  have hb3 := abs_stepSetCondExpect_le G hs a β S hΨ_m hΨ_b Vc U
  have key : ∀ A Eg EΨ : ℝ, |A| ≤ BΨ * ε → |Eg| ≤ ε → |EΨ| ≤ BΨ →
      |c * EΨ + A - (c + Eg) * EΨ| ≤ 2 * ε * BΨ := fun A Eg EΨ hA hEg hEΨ ↦ by
    have hid : c * EΨ + A - (c + Eg) * EΨ = A - Eg * EΨ := by ring
    have hprod : |Eg * EΨ| ≤ ε * BΨ := by
      rw [abs_mul]
      exact mul_le_mul hEg hEΨ (abs_nonneg _) hε
    rw [hid]
    calc |A - Eg * EΨ| ≤ |A| + |Eg * EΨ| := abs_sub _ _
      _ ≤ BΨ * ε + ε * BΨ := add_le_add hA hprod
      _ = 2 * ε * BΨ := by ring
  rw [hT1, hT2]
  exact key _ _ _ hb1 hb2 hb3

/-! ## Section 4 (`TBS4`). The decay of the covariance of a two-block pickup -/

/-- **`TBS4` (`oneRung_twoBlockCore_cov_decay_all_outsides`).** THE DECAY OF THE COVARIANCE OF A
    TWO-BLOCK PICKUP. Under the hypotheses of `TBS2`: for every slice `S'` that holds the
    ball's slice `S` and every bounded measurable `Ψ'` that is unchanged by a patch of `S`, the
    covariance of the pickup and `Ψ'` under the one-rung mean of `S'` is at most twice the
    shield's bound times `sup|Ψ'|`, at every outside of `S'`. -/
theorem oneRung_twoBlockCore_cov_decay_all_outsides
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf : ℝ) (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < r_sf ∧ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (m : ℕ)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_ball : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈ concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4)) → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4) + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ) {BΨ L_G : ℝ}
        (_hΨ_c : Continuous Ψ_in) (_hLG : 0 ≤ L_G)
        (_hΨ_bd : ∀ U_H : Link4D Nf → carrierRange L, |Ψ_in U_H| ≤ BΨ)
        (_hΨ_loc : ∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ 1 → U₁ e = U₂ e) →
          Ψ_in U₁ = Ψ_in U₂)
        (_hΨ_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U' : Link4D Nf → G,
            Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U' e)) =
              Ψ_in (fun e ↦ carrierOnto L (U' e)))
        (_hΨ_lip : ∀ y y' :
            Fin (coalesceFatDim (annulusShellDim4D L hNf z₀ 0 (m + 1 + 1)) m 1 (m + 1)) → ℝ,
          (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ m 1 y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ m 1 y'))| ≤
            L_G * Real.sqrt (∑ j, (y j - y' j) ^ 2))
        (S' : Link4D Nf → Prop) [DecidablePred S']
        (_hSS' : ∀ e : Link4D Nf, S e → S' e)
        (Ψ' : (Link4D Nf → G) → ℝ) {B' : ℝ}
        (_hΨ'_m : Measurable Ψ') (_hΨ'_b : ∀ U' : Link4D Nf → G, |Ψ' U'| ≤ B')
        (_hΨ'_off : ∀ (U' : Link4D Nf → G) (u : Subtype S → G),
          Ψ' (patchLinks S u U') = Ψ' U')
        (U : Link4D Nf → G),
        let D_0 := annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := L_G * chainSlopeConst κ ℓ_c lam₀ m / κ
        let Φ : (Link4D Nf → G) → ℝ := fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
              (fun U' ↦ Φ U' * Ψ' U') Vc U -
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
                Φ Vc U *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
                Ψ' Vc U| ≤
          2 * (2 * ε₁ + 4 * BΨ * ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 *
            Real.exp (-(c_gain * β / 4))) * B' := by
  obtain ⟨r_sf, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, hsh⟩ :=
    oneRung_twoBlockCore_shield_all_outsides L ha_pos ha_max
  refine ⟨r_sf, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, ?_⟩
  intro Nc Nf _ _ hNf z₀ m S _ hS_ball Vc T_c hTc_nn hTc_le hVc β hβ
    Ψ_in BΨ L_G hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hΨ_lip S' _ hSS' Ψ' B' hΨ'_m hΨ'_b hΨ'_off U
    D_0 κ ℓ_c lam₀ ε₁ Φ
  have hΦ_c : Continuous Φ :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  exact stepSetCondExpect_cov_le_of_pinned G L.carrier.continuous_wilsonPlaq (a_ker * β) β
    S S' hSS' hΦ_c.measurable hΨ'_m (fun U' ↦ hΨ_bd _) hΨ'_b Vc hΨ'_off
    (fun U' ↦ hsh hNf z₀ m S hS_ball Vc hTc_nn hTc_le hVc hβ Ψ_in hΨ_c hLG hΨ_bd
      (fun {U₁ U₂} h ↦ hΨ_loc h) hΨ_inv hΨ_lip U') U

end

end Aperanton.OneRungShieldForATwoBlockPickupAndCovarianceDecay4D
