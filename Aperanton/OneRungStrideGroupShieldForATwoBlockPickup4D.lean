/-
  Aperanton.OneRungStrideGroupShieldForATwoBlockPickup4D
  The shield of one rung across K stride groups for a pickup that reads two blocks, at every
  outside; the covariance of such a pickup with any observable off its slice; and the
  covariances of a kernel force in that form, whose bound falls with the number of groups.
-/
import Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D

set_option linter.style.header false

/-!
# The stride-group shield of one rung for a two-block pickup

## What it binds

Root 1008's stride-group shield (`oneRung_strideGroups_shield_all_outsides`: a clean ball, then
`K` annular groups, a clean group contracting and a rough group passing with the weight of
part (c) of the rung tool), the centred clean-ball reduction of root 1051 for a pickup of the
core ball of radius one, the covariance bound of root 1051, the kernel force of root 1052.

## What it proves

* `SGS0` (`readsTreeGaugeOn_corePickup`). A pickup of the core ball of radius one that is
  unchanged by the block gauge reads the tree-gauge values of every region that holds the
  core ball.
* `SGS1` (`oneRung_twoBlockCore_strideGroups_shield_all_outsides`). THE SHIELD OF `K` STRIDE
  GROUPS FOR A TWO-BLOCK PICKUP, at every outside: FROM a bound `δ_max` of the chart slope of
  every group and `(1 + 2 exp δ_max) g exp(−c_gain β / 4) ≤ 1/2`, the conditional mean of the
  pickup is within
  `2 ε₁ + 4 B (4 exp δ_max (exp δ_max − 1) + ((1 + 2 exp δ_max) p_rough)^(K + 1))`
  of the wide-slice reference pickup, `p_rough = g exp(−c_gain β / 4)`.
* `SGS2` (`oneRung_twoBlockCore_strideGroups_cov_decay_all_outsides`). The covariance of the
  pickup with any bounded measurable observable off the slice is at most twice that bound
  times `sup|Ψ|`, under the one-rung mean of every slice above and at every outside.
* `SGS3` (`kernelForce_strideGroups_cov_decay_all_outsides`). THE COVARIANCES OF A KERNEL FORCE
  ACROSS `K` STRIDE GROUPS: the same bound with `B = |a| entrySum A` and
  `ε₁ = 15 |a| ‖A‖ chainSlopeConst κ ℓ_c lam m / κ`, with no hypothesis on the pickup.

## How it meets the other roots

Root 1052's decay carries the pocket term of the one-ball shield, which does not fall with
the radius. Here the rough term is the power `((1 + 2 exp δ_max) p_rough)^(K + 1)` of the
number of groups crossed, the clean term `ε₁` falls with the cushion `mc`, and the slope term
falls with the width of the groups: the three knobs of a decay at every distance of the
covariance that root 1050's Hessian kernel is made of. The radii lemma and the shield are
generated from root 1008's own texts by named substitutions, each counted
(`unify/hand_20261210b/gen2b/gen_stride.pl`).

## Its strength

`SGS1` and `SGS2` hold for a continuous bounded pickup that is unchanged by the gauge moves
trivial on the coarse sites and Lipschitz in the fat-core chart coordinates, FROM the bound
`δ_max` of the groups' chart slopes and the smallness of the rough weight, as root 1008's
statement does; `SGS3` has the same two hypotheses and none on the kernel force.

## The domain of the theorems

Every compact connected simple Lie group, every doubled torus, the rung's sharpness
`0 < a_ker ≤ 1 / (10¹⁷ d²)`.
-/

set_option autoImplicit false

namespace Aperanton.OneRungStrideGroupShieldForATwoBlockPickup4D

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
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D

open private blockFibreLieDim_pos_oswp3
  from Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

noncomputable section

/-! ## Section 0 (`SGS0`). A core-ball pickup reads the tree gauge of its region -/

/-- **`SGS0` (`readsTreeGaugeOn_corePickup`).** A pickup of the core ball of radius one around
    `z₀` that is unchanged by the block gauge reads the tree-gauge values of every region that
    holds the core ball. -/
theorem readsTreeGaugeOn_corePickup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (Λ : Finset (Site4D Nc))
    (hcore : ∀ z : Site4D Nc, siteInfDist z₀ z ≤ 1 → z ∈ Λ)
    (Ψ_in : (Link4D Nf → carrierRange L) → ℝ)
    (hΨ_loc : ∀ {U₁ U₂ : Link4D Nf → carrierRange L},
      (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ 1 → U₁ e = U₂ e) →
      Ψ_in U₁ = Ψ_in U₂)
    (hΨ_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U : Link4D Nf → G,
        Ψ_in (fun e ↦ carrierOnto L (gaugeTransform4D γ U e)) =
          Ψ_in (fun e ↦ carrierOnto L (U e))) :
    ReadsTreeGaugeOn hNf Λ (fun U ↦ Ψ_in (fun e ↦ carrierOnto L (U e))) := by
  intro U₁ U₂ hagree
  have hrec : ∀ U : Link4D Nf → G, Ψ_in (fun e ↦ carrierOnto L (U e)) =
      Ψ_in (fun e ↦ carrierOnto L (extendTreeOne (treeGaugeFixedNonTree hNf U) e)) :=
    fun U ↦ by
      rw [← hΨ_inv _ (coarseGaugeOf_intraBlockTreeGauge hNf U) U,
        (treeGaugeFixedNonTree_props G hNf).2.2.2 U]
  change Ψ_in (fun e ↦ carrierOnto L (U₁ e)) = Ψ_in (fun e ↦ carrierOnto L (U₂ e))
  rw [hrec U₁, hrec U₂]
  refine hΨ_loc fun e he ↦ ?_
  by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · have h1 : extendTreeOne (treeGaugeFixedNonTree hNf U₁) e =
        treeGaugeFixedNonTree hNf U₁ ⟨e, hnt⟩ :=
      extendTreeOne_nonTree (treeGaugeFixedNonTree hNf U₁) ⟨e, hnt⟩
    have h2 : extendTreeOne (treeGaugeFixedNonTree hNf U₂) e =
        treeGaugeFixedNonTree hNf U₂ ⟨e, hnt⟩ :=
      extendTreeOne_nonTree (treeGaugeFixedNonTree hNf U₂) ⟨e, hnt⟩
    have h3 : treeGaugeFixedNonTree hNf U₁ ⟨e, hnt⟩ = treeGaugeFixedNonTree hNf U₂ ⟨e, hnt⟩ :=
      hagree ⟨e, hnt⟩ (hcore _ he)
    rw [h1, h2, h3]
  · rw [extendTreeOne_tree _ hnt, extendTreeOne_tree _ hnt]

/-! ## Section 1 (`SGS1`). The shield of K stride groups for a two-block pickup -/

private lemma choose_twoBlock_stride_radii
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker) :
    ∃ (r_1 r_2 r_sf r_plaq r_align : ℝ),
      0 < r_sf ∧
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
        haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      0 < r_plaq ∧ 0 < r_align ∧
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_1 ∧
      Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_2 ∧
      2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
        sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) ∧
      2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
        cleanCollarPathRadius L ∧
      (∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (mc : ℕ) {β BΨ L_G : ℝ}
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
            (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1) ∪
              regTwoBlockBuffer4D Nc (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1))) e → S e) →
        let B₀ := concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1)
        let W_bg : NonTreeIn4D Nc Nf hNf B₀ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
        let D := annulusShellDim4D L hNf z₀ 0 ((mc + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let ε₁ := L_G * chainSlopeConst κ ℓ_c lam mc / κ
        let χ₀ := cleanBallGroupCutoff4D L hNf z₀ (mc + 1) Vc r_sf r_plaq r_align
        let c₀ := cleanBallRefCenter4D L hNf z₀ (mc + 1) a_ker β r_sf r_plaq r_align Ψ_in Vc
        (∀ y y' : Fin (coalesceFatDim D mc 1 (mc + 1)) → ℝ, (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ mc 1 y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ mc 1 y'))| ≤
            L_G * Real.sqrt (∑ j : Fin (coalesceFatDim D mc 1 (mc + 1)), (y j - y' j) ^ 2)) →
        |c₀| ≤ BΨ ∧
        ∀ U : Link4D Nf → G,
          |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
            (fun U' ↦ (Ψ_in (fun e ↦ carrierOnto L (U' e)) - c₀) * χ₀ U') Vc U| ≤ ε₁) ∧
      (∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
        (_h0 : 1 ≤ idx 0) (_hinc : ∀ j : ℕ, idx j < idx (j + 1)) (k : ℕ)
        {β BF : ℝ} (Vc : Link4D Nc → G) (F : (Link4D Nf → G) → ℝ)
        (S : Link4D Nf → Prop) [DecidablePred S],
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 ≤ β → Measurable F → (∀ U', |F U'| ≤ BF) → (∀ U', 0 ≤ F U') →
        (∀ {U₁ U₂ : Link4D Nf → G},
          (∀ w : NonTreeLink4D Nc Nf,
            fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ n idx (k + 1) →
            treeGaugeFixedNonTree hNf U₁ w = treeGaugeFixedNonTree hNf U₂ w) →
          F U₁ = F U₂) →
        (∀ e : Link4D Nf, nestedBallAnnulusLinkSlice4D hNf z₀ n idx (k + 2) e → S e) →
        let r_in := idx k * (n + 9)
        let D := annulusShellDim4D L hNf z₀ r_in (n + 1)
        let κ_mod := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let δ := 2 * (chainSlopeConst κ_mod ℓ_c lam n * (Real.sqrt (D (n + 1) : ℝ) * (2 * r_sf)))
        let χ := strideAnnulusGroupCutoff4D L hNf z₀ n (idx k) Vc r_sf r_plaq r_align
        Measurable χ ∧ (∀ U', 0 ≤ χ U' ∧ χ U' ≤ 1) ∧
        (∀ {U₁ U₂ : Link4D Nf → G},
          (∀ w : NonTreeLink4D Nc Nf,
            fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ n idx (k + 2) →
            treeGaugeFixedNonTree hNf U₁ w = treeGaugeFixedNonTree hNf U₂ w) →
          χ U₁ = χ U₂) ∧
        0 ≤ δ ∧
        ∃ μ : ℝ, 0 ≤ μ ∧ ∀ U : Link4D Nf → G,
          Real.exp (-δ) * μ *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                S χ Vc U ≤
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              S (fun U' ↦ F U' * χ U') Vc U ∧
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              S (fun U' ↦ F U' * χ U') Vc U ≤
            Real.exp δ * μ *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                S χ Vc U) := by
  obtain ⟨r_1, hr1_pos, hr1_lt, hr1_100, hball_thm⟩ :=
    concentricTwoBlockCore_buffered_stepSetCondExpect_centred_allVc L
  obtain ⟨r_2, hr2_pos, _, _, hann_thm⟩ := strideAnnulusGroup_stepSetCondExpect_two_sided L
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
  let r_m_0 : ℝ := min (min r_1 r_2)
    (min (1 / 100) (min (cap_sc / 8) (cleanCollarPathRadius L / 30)))
  have hrm0_pos : 0 < r_m_0 := lt_min (lt_min hr1_pos hr2_pos)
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
    rw [hrm_eq]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hrm2 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_2 := by
    rw [hrm_eq]; exact (min_le_left _ _).trans (min_le_right _ _)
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
  refine ⟨r_1, r_2, r_sf, r_plaq, r_align, hrsf_pos, hrm100, hrm_lt, hrplaq_pos, hralign_pos,
    hrm1, hrm2, hr_cap, hcol_cap, ?_, ?_⟩
  · intro Nc Nf _ _ hNf z₀ mc β BΨ L_G Vc Ψ_in S _ ha_max hβ hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hS_sub
      _ _ _ _ _ _ _ _ _ hΨ_lip
    exact hball_thm hNf z₀ mc Vc Ψ_in S ha_pos ha_max hβ hrsf_pos hrplaq_pos.le hralign_pos.le
      hrm1 hr_cap hcol_cap hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hS_sub hΨ_lip
  · intro Nc Nf _ _ hNf z₀ n idx h0 hinc k β BF Vc F S _ ha_max hβ hF_m hF_b hF_nn hF_loc hS_sub
    exact hann_thm hNf z₀ n h0 hinc k Vc F S ha_pos ha_max hβ hrsf_pos hrplaq_pos.le
      hralign_pos.le hrm2 hr_cap hcol_cap hF_m hF_b hF_nn hF_loc hS_sub


/-- **`SGS1` (`oneRung_twoBlockCore_strideGroups_shield_all_outsides`).** THE SHIELD OF `K`
    STRIDE GROUPS FOR A TWO-BLOCK PICKUP, at every outside: root 1008's stride-group shield for
    a pickup that reads the core ball of radius one around `z₀` and is Lipschitz in the
    fat-core chart coordinates, on the ball of radius `mc + 2` with the cushion `mc`. -/
theorem oneRung_twoBlockCore_strideGroups_shield_all_outsides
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
        (z₀ : Site4D Nc) (mc : ℕ) {idx : ℕ → ℕ}
        (_h0 : D₀ + 2 ≤ idx 0) (_hstep : ∀ j : ℕ, idx j + (D₀ + 2) ≤ idx (j + 1))
        (K : ℕ) {g : ℝ}
        (_hg₀ : ((regCollarBlocks Nc 3
            (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1))).card : ℝ) ≤ g)
        (_hg : ∀ i < K,
          ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ (mc + 1) (idx i))).card : ℝ) ≤ g)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_nest : ∀ e : Link4D Nf,
          nestedBallAnnulusLinkSlice4D hNf z₀ (mc + 1) idx (K + 1) e → S e)
        (_hS₀ : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈
            regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
              (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1))) → S e)
        (_hS : ∀ i < K, ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈
            regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
              (strideShellGroup4D z₀ (mc + 1) (idx i))) → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc₀ : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        (_hVc : ∀ i < K, ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (strideShellGroup4D z₀ (mc + 1) (idx i))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ) {BΨ L_G δ_max : ℝ}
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
            Fin (coalesceFatDim (annulusShellDim4D L hNf z₀ 0 (mc + 1 + 1)) mc 1 (mc + 1)) → ℝ,
          (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ mc 1 y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ mc 1 y'))| ≤
            L_G * Real.sqrt (∑ j, (y j - y' j) ^ 2))
        (_hδ_max : 0 ≤ δ_max)
        (_hδ_le : ∀ k < K,
          let r_in := idx k * ((mc + 1) + 9)
          let D_k := annulusShellDim4D L hNf z₀ r_in ((mc + 1) + 1)
          let κ_m := kappaStapledChart L a_ker β
          let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
          let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
          2 * (chainSlopeConst κ_m ℓ_c lam_k (mc + 1) *
              (Real.sqrt (D_k ((mc + 1) + 1) : ℝ) * (2 * r_sf))) ≤
            δ_max)
        (_hθ_half : (1 + 2 * Real.exp δ_max) * (g * Real.exp (-(c_gain * β / 4))) ≤ 1 / 2)
        (U : Link4D Nf → G),
        let D_0 := annulusShellDim4D L hNf z₀ 0 ((mc + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := L_G * chainSlopeConst κ ℓ_c lam₀ mc / κ
        let Φ : (Link4D Nf → G) → ℝ := fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))
        let p_rough := g * Real.exp (-(c_gain * β / 4))
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S Φ Vc U -
            wideSliceRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β S Φ Vc| ≤
          2 * ε₁ + 4 * BΨ * (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
            ((1 + 2 * Real.exp δ_max) * p_rough) ^ (K + 1)) := by
  obtain ⟨_, _, r_sf, r_plaq, r_align, hrsf_pos, hrm100, hrm_lt, hrplaq_pos, hralign_pos,
      _, _, _, _, hball_w, hann_w⟩ :=
    choose_twoBlock_stride_radii L ha_pos
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, hjrw⟩ :=
    strideGroups_jointRough_allOutsides_freeOfSlice_le_pow L ha_pos ha_max
      hrsf_pos hrm_lt hrplaq_pos hralign_pos
  refine ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c,
    hrsf_pos, hrm100, hrplaq_pos, hralign_pos, hD₀_pos, hcg_pos, hTc_pos, hβc_1, ?_⟩
  intro Nc Nf _ _ hNf z₀ mc idx h0 hstep K g hg₀ hg S _ hS_nest hS₀ hS
    Vc T_c hTc_nn hTc_le hVc₀ hVc β hβ
    Ψ_in BΨ L_G δ_max hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hΨ_lip hδ_max hδ_le hθ_half U
    D_0 κ ℓ_c lam₀ ε₁ Φ p_rough
  have hβ_nn : 0 ≤ β := (zero_le_one.trans hβc_1).trans hβ
  have hB0 : 0 ≤ BΨ := (abs_nonneg _).trans (hΨ_bd (fun _ ↦ 1))
  have hg_nn : 0 ≤ g := (Nat.cast_nonneg _).trans hg₀
  have hp_nn : 0 ≤ p_rough := mul_nonneg hg_nn (Real.exp_pos _).le
  have h0_1 : 1 ≤ idx 0 := by omega
  have hinc : ∀ j : ℕ, idx j < idx (j + 1) := fun j ↦ by have := hstep j; omega
  let S_seq := nestedBallAnnulusLinkSlice4D hNf z₀ (mc + 1) idx
  have hmono_seq := nestedBallAnnulusLinkSlice4D_mono hNf z₀ (mc + 1) h0_1 hinc
  have hreg : ∀ {m m' : ℕ}, m ≤ m' → ∀ w : NonTreeLink4D Nc Nf,
      fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ (mc + 1) idx m →
      fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ (mc + 1) idx m' :=
    fun {m m'} hm w hw ↦ (nested_of_step S_seq hmono_seq hm w.1 ⟨w.2, hw⟩).2
  let S' : ℕ → Link4D Nf → Prop := fun m e ↦ if m ≤ K + 1 then S_seq m e else S e
  let hdecS' : ∀ m, DecidablePred (S' m) :=
    fun m e ↦ by dsimp only [S']; exact inferInstance
  have hS'_mono : ∀ (m : ℕ) (e : Link4D Nf), S' m e → S' (m + 1) e := fun m e hm ↦ by
    dsimp only [S'] at hm ⊢
    by_cases h1 : m + 1 ≤ K + 1
    · have h0m : m ≤ K + 1 := Nat.le_of_succ_le h1
      simp only [h0m, h1, ↓reduceIte] at hm ⊢
      exact hmono_seq m e hm
    · simp only [h1, ↓reduceIte]
      by_cases h0m : m ≤ K + 1
      · simp only [h0m, ↓reduceIte] at hm
        have heq : m = K + 1 := by omega
        rw [heq] at hm
        exact hS_nest e hm
      · simp only [h0m, ↓reduceIte] at hm
        exact hm
  have hS'_top : ∀ (m : ℕ) (e : Link4D Nf), S' m e → S e := fun m e hm ↦ by
    dsimp only [S'] at hm
    by_cases h0m : m ≤ K + 1
    · simp only [h0m, ↓reduceIte] at hm
      exact hS_nest e (nested_of_step S_seq hmono_seq h0m e hm)
    · simp only [h0m, ↓reduceIte] at hm
      exact hm
  let T := stepSetClassTower G L.carrier.continuous_wilsonPlaq (a_ker * β) β Vc
    S' hS'_mono S hS'_top (canonicalFineField hNf Vc)
  have hTE : ∀ (f : (Link4D Nf → G) → ℝ) (U' : Link4D Nf → G),
      T.E (K + 2) f U' =
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S f Vc U' :=
    fun f U' ↦ stepSetCondExpect_congr_set G L.carrier.wilsonPlaq (a_ker * β) β (S' (K + 2)) S
      (fun e ↦ by
        have hnot : ¬ (K + 2 ≤ K + 1) := by omega
        dsimp only [S']; simp only [hnot, ↓reduceIte]) f Vc U'
  have hΦ_c : Continuous Φ :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  have hΦ_adm : T.Adm Φ := ⟨hΦ_c.measurable, BΨ, fun U' ↦ hΨ_bd _⟩
  let B₀ := concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1)
  let χ₀ := cleanBallGroupCutoff4D L hNf z₀ (mc + 1) Vc r_sf r_plaq r_align
  let χ : ℕ → (Link4D Nf → G) → ℝ := fun k ↦
    strideAnnulusGroupCutoff4D L hNf z₀ (mc + 1) (idx k) Vc r_sf r_plaq r_align
  obtain ⟨hχ₀_m, hχ₀_r⟩ := cleanBallGroupCutoff4D_measurable_and_range L hNf z₀ (mc + 1) Vc
    hrsf_pos hrm_lt r_plaq r_align
  have hχ_mr := fun k : ℕ ↦ strideAnnulusGroupCutoff4D_measurable_and_range L hNf z₀ (mc + 1)
    (idx k) Vc hrsf_pos hrm_lt r_plaq r_align
  have hχ₀_adm : T.Adm χ₀ :=
    ⟨hχ₀_m, 1, fun U' ↦ by rw [abs_of_nonneg (hχ₀_r U').1]; exact (hχ₀_r U').2⟩
  have hχ_adm : ∀ k : ℕ, T.Adm (χ k) := fun k ↦
    ⟨(hχ_mr k).1, 1, fun U' ↦ by
      rw [abs_of_nonneg ((hχ_mr k).2 U').1]; exact ((hχ_mr k).2 U').2⟩
  have hz₀_mem : z₀ ∈ nestedBallAnnulusBlockRegion4D z₀ (mc + 1) idx 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, by rw [siteInfDist_self]; omega⟩
  have hΦ_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ (mc + 1) idx 1) Φ :=
    readsTreeGaugeOn_corePickup L hNf z₀ _
      (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩) Ψ_in hΨ_loc hΨ_inv
  have hχ₀_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ (mc + 1) idx 1) χ₀ :=
    readsTreeGaugeOn_cleanBallGroupCutoff4D L hNf z₀ (mc + 1) Vc r_sf r_plaq r_align _
      (ball_subset_nestedRegion_one z₀ (mc + 1) idx)
      (ballBuffer_subset_nestedRegion_one z₀ (mc + 1) idx)
  have hχ_reads : ∀ k : ℕ,
      ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ (mc + 1) idx (k + 2)) (χ k) :=
    fun k _ _ h ↦ (hann_w hNf z₀ (mc + 1) h0_1 hinc k Vc (fun _ ↦ (0 : ℝ)) (S_seq (k + 2))
      ha_max hβ_nn measurable_const (BF := 0) (fun _ ↦ le_of_eq abs_zero) (fun _ ↦ le_rfl)
      (fun _ ↦ rfl) (fun _ he ↦ he)).2.2.1 h
  have hB₀_buf_sub : ∀ e : Link4D Nf,
      regNonTreeLinkSet hNf (B₀ ∪ regTwoBlockBuffer4D Nc B₀) e → S' 1 e := fun e he ↦ by
    have h1 : 1 ≤ K + 1 := Nat.succ_le_succ (Nat.zero_le K)
    dsimp only [S']; simp only [h1, ↓reduceIte]
    refine ⟨he.1, ?_⟩
    rcases Finset.mem_union.mp he.2 with hB | hbuf
    · exact ball_subset_nestedRegion_one z₀ (mc + 1) idx hB
    · exact ballBuffer_subset_nestedRegion_one z₀ (mc + 1) idx hbuf
  obtain ⟨hc₀_bd, hclean_1⟩ := hball_w hNf z₀ mc Vc Ψ_in (S' 1) ha_max hβ_nn
    hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hB₀_buf_sub hΨ_lip
  let c₀ := cleanBallRefCenter4D L hNf z₀ (mc + 1) a_ker β r_sf r_plaq r_align Ψ_in Vc
  have hdiff_bd : ∀ U' : Link4D Nf → G, |Φ U' - c₀| ≤ 2 * BΨ := fun U' ↦
    (abs_sub _ _).trans (by linarith [hΨ_bd (fun e ↦ carrierOnto L (U' e)), hc₀_bd])
  let Ψ_pos : (Link4D Nf → G) → ℝ := fun U' ↦ max (Φ U' - c₀) 0 * (1 - χ₀ U')
  let Ψ_neg : (Link4D Nf → G) → ℝ := fun U' ↦ max (-(Φ U' - c₀)) 0 * (1 - χ₀ U')
  have hpos_m : Measurable Ψ_pos :=
    ((hΦ_c.sub continuous_const).measurable.max measurable_const).mul
      (measurable_const.sub hχ₀_m)
  have hneg_m : Measurable Ψ_neg :=
    ((hΦ_c.sub continuous_const).neg.measurable.max measurable_const).mul
      (measurable_const.sub hχ₀_m)
  have hpos_bd : ∀ U' : Link4D Nf → G,
      0 ≤ Ψ_pos U' ∧ Ψ_pos U' ≤ 2 * BΨ * (1 - χ₀ U') := fun U' ↦ by
    have h1 : 0 ≤ 1 - χ₀ U' := by linarith [(hχ₀_r U').2]
    have h3 : max (Φ U' - c₀) 0 ≤ 2 * BΨ :=
      max_le ((le_abs_self _).trans (hdiff_bd U')) (by linarith)
    exact ⟨mul_nonneg (le_max_right _ _) h1, mul_le_mul_of_nonneg_right h3 h1⟩
  have hneg_bd : ∀ U' : Link4D Nf → G,
      0 ≤ Ψ_neg U' ∧ Ψ_neg U' ≤ 2 * BΨ * (1 - χ₀ U') := fun U' ↦ by
    have h1 : 0 ≤ 1 - χ₀ U' := by linarith [(hχ₀_r U').2]
    have h3 : max (-(Φ U' - c₀)) 0 ≤ 2 * BΨ :=
      max_le ((neg_le_abs _).trans (hdiff_bd U')) (by linarith)
    exact ⟨mul_nonneg (le_max_right _ _) h1, mul_le_mul_of_nonneg_right h3 h1⟩
  have hpos_le : ∀ U' : Link4D Nf → G, Ψ_pos U' ≤ 2 * BΨ := fun U' ↦
    (hpos_bd U').2.trans (by nlinarith [mul_nonneg hB0 (hχ₀_r U').1])
  have hneg_le : ∀ U' : Link4D Nf → G, Ψ_neg U' ≤ 2 * BΨ := fun U' ↦
    (hneg_bd U').2.trans (by nlinarith [mul_nonneg hB0 (hχ₀_r U').1])
  have hpos_a : T.Adm Ψ_pos :=
    ⟨hpos_m, 2 * BΨ, fun U' ↦ by rw [abs_of_nonneg (hpos_bd U').1]; exact hpos_le U'⟩
  have hneg_a : T.Adm Ψ_neg :=
    ⟨hneg_m, 2 * BΨ, fun U' ↦ by rw [abs_of_nonneg (hneg_bd U').1]; exact hneg_le U'⟩
  have hΨ_decomp : ∀ U' : Link4D Nf → G,
      (Φ U' - c₀) * (1 - χ₀ U') = Ψ_pos U' - Ψ_neg U' := fun U' ↦ by
    dsimp only [Ψ_pos, Ψ_neg]
    rcases le_total 0 (Φ U' - c₀) with hnn | hnp
    · rw [max_eq_left hnn, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hnp, max_eq_left (by linarith)]; ring
  have hpos_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ (mc + 1) idx 1) Ψ_pos :=
    fun V₁ V₂ h ↦ by
      dsimp only [Ψ_pos]; rw [hΦ_reads V₁ V₂ h, hχ₀_reads V₁ V₂ h]
  have hneg_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ (mc + 1) idx 1) Ψ_neg :=
    fun V₁ V₂ h ↦ by
      dsimp only [Ψ_neg]; rw [hΦ_reads V₁ V₂ h, hχ₀_reads V₁ V₂ h]
  have hratio : ∀ (j : ℕ), j < K → ∀ (F : (Link4D Nf → G) → ℝ) (BF : ℝ), Measurable F →
      (∀ U', |F U'| ≤ BF) → (∀ U', 0 ≤ F U') →
      ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ (mc + 1) idx (j + 1)) F →
      ∃ μ ≥ 0, ∀ ω₀ : Link4D Nf → G,
        Real.exp (-δ_max) * μ * T.E (2 + j) (χ j) ω₀ ≤
            T.E (2 + j) (fun ω ↦ F ω * χ j ω) ω₀ ∧
          T.E (2 + j) (fun ω ↦ F ω * χ j ω) ω₀ ≤
            Real.exp δ_max * μ * T.E (2 + j) (χ j) ω₀ := by
    intro j hjK F BF hF_m hF_b hF_nn hF_reads
    have hsub : ∀ e : Link4D Nf,
        nestedBallAnnulusLinkSlice4D hNf z₀ (mc + 1) idx (j + 2) e → S' (2 + j) e := fun e he ↦ by
      have hle : 2 + j ≤ K + 1 := by omega
      dsimp only [S']; simp only [hle, ↓reduceIte]
      rw [Nat.add_comm]; exact he
    obtain ⟨_, _, _, _, μ, hμ_nn, hμ_bd⟩ := hann_w hNf z₀ (mc + 1) h0_1 hinc j Vc F (S' (2 + j))
      ha_max hβ_nn hF_m hF_b hF_nn (fun h ↦ hF_reads _ _ h) hsub
    refine ⟨μ, hμ_nn, fun ω₀ ↦ ?_⟩
    have hE_nn : 0 ≤ T.E (2 + j) (χ j) ω₀ :=
      T.E_nonneg (2 + j) (hχ_adm j) (fun x ↦ ((hχ_mr j).2 x).1) ω₀
    exact twoSided_weaken (hδ_le j hjK) hμ_nn hE_nn (hμ_bd ω₀)
  have hrange_props : ∀ a j : ℕ,
      Measurable (roughRangeProd χ a j) ∧
        ∀ ω, 0 ≤ roughRangeProd χ a j ω ∧ roughRangeProd χ a j ω ≤ 1 := fun a j ↦
    roughRangeProd_measurable_and_range χ a j (fun i _ _ ↦ (hχ_mr i).1)
      (fun i _ _ ↦ (hχ_mr i).2)
  have hrange_reads : ∀ a j : ℕ,
      ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ (mc + 1) idx (j + 1))
        (roughRangeProd χ a j) := fun a j ↦
    readsTreeGaugeOn_roughRangeProd hNf χ a j fun i _ _ ↦
      (hχ_reads i).mono (fun w hw ↦ hreg (by omega) w hw)
  have hrat_prod : ∀ a j, a ≤ j → j < K →
      ∃ μ ≥ 0, ∀ ω₀,
        Real.exp (-δ_max) * μ * T.E (2 + j) (χ j) ω₀ ≤
            T.E (2 + j) (fun ω ↦ roughRangeProd χ a j ω * χ j ω) ω₀ ∧
          T.E (2 + j) (fun ω ↦ roughRangeProd χ a j ω * χ j ω) ω₀ ≤
            Real.exp δ_max * μ * T.E (2 + j) (χ j) ω₀ := fun a j _ hjK ↦
    hratio j hjK (roughRangeProd χ a j) 1 (hrange_props a j).1
      (fun U' ↦ by
        rw [abs_of_nonneg ((hrange_props a j).2 U').1]; exact ((hrange_props a j).2 U').2)
      (fun U' ↦ ((hrange_props a j).2 U').1) (hrange_reads a j)
  have hrat_pos : ∀ k < K,
      ∃ μ ≥ 0, ∀ ω₀,
        Real.exp (-δ_max) * μ * T.E (2 + k) (χ k) ω₀ ≤
            T.E (2 + k) (fun ω ↦ (Ψ_pos ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ∧
          T.E (2 + k) (fun ω ↦ (Ψ_pos ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ≤
            Real.exp δ_max * μ * T.E (2 + k) (χ k) ω₀ := fun k hkK ↦
    hratio k hkK (fun ω ↦ Ψ_pos ω * roughRangeProd χ 0 k ω) (2 * BΨ)
      (hpos_m.mul (hrange_props 0 k).1)
      (fun U' ↦ by
        rw [abs_of_nonneg (mul_nonneg (hpos_bd U').1 ((hrange_props 0 k).2 U').1)]
        exact (mul_le_of_le_one_right (hpos_bd U').1 ((hrange_props 0 k).2 U').2).trans
          (hpos_le U'))
      (fun U' ↦ mul_nonneg (hpos_bd U').1 ((hrange_props 0 k).2 U').1)
      ((hpos_reads.mono (fun w hw ↦ hreg (by omega) w hw)).mul (hrange_reads 0 k))
  have hrat_neg : ∀ k < K,
      ∃ μ ≥ 0, ∀ ω₀,
        Real.exp (-δ_max) * μ * T.E (2 + k) (χ k) ω₀ ≤
            T.E (2 + k) (fun ω ↦ (Ψ_neg ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ∧
          T.E (2 + k) (fun ω ↦ (Ψ_neg ω * roughRangeProd χ 0 k ω) * χ k ω) ω₀ ≤
            Real.exp δ_max * μ * T.E (2 + k) (χ k) ω₀ := fun k hkK ↦
    hratio k hkK (fun ω ↦ Ψ_neg ω * roughRangeProd χ 0 k ω) (2 * BΨ)
      (hneg_m.mul (hrange_props 0 k).1)
      (fun U' ↦ by
        rw [abs_of_nonneg (mul_nonneg (hneg_bd U').1 ((hrange_props 0 k).2 U').1)]
        exact (mul_le_of_le_one_right (hneg_bd U').1 ((hrange_props 0 k).2 U').2).trans
          (hneg_le U'))
      (fun U' ↦ mul_nonneg (hneg_bd U').1 ((hrange_props 0 k).2 U').1)
      ((hneg_reads.mono (fun w hw ↦ hreg (by omega) w hw)).mul (hrange_reads 0 k))
  obtain ⟨q_U, hqU_pos, h2qU_le, hU_range, hU_joint⟩ :=
    hjrw hNf z₀ (mc + 1) h0 hstep K hg₀ hg S hS₀ hS Vc hTc_nn hTc_le hVc₀ hVc hβ U
  obtain ⟨q_C, hqC_pos, h2qC_le, hC_range, hC_joint⟩ :=
    hjrw hNf z₀ (mc + 1) h0 hstep K hg₀ hg S hS₀ hS Vc hTc_nn hTc_le hVc₀ hVc hβ
      (canonicalFineField hNf Vc)
  have hqU_p : g * (2 * q_U) ≤ p_rough := mul_le_mul_of_nonneg_left h2qU_le hg_nn
  have hqC_p : g * (2 * q_C) ≤ p_rough := mul_le_mul_of_nonneg_left h2qC_le hg_nn
  have hprod_bd : ∀ a b, a ≤ b → b ≤ K →
      T.globalE (roughRangeProd χ a b) ≤ p_rough ^ (b - a) ∧
        T.E (K + 2) (roughRangeProd χ a b) U ≤ p_rough ^ (b - a) := fun a b hab hbK ↦ by
    refine ⟨(hC_range a b hab hbK).trans
      (pow_le_pow_left₀ (by positivity) hqC_p (b - a)), ?_⟩
    rw [hTE (roughRangeProd χ a b) U]
    exact (hU_range a b hab hbK).trans (pow_le_pow_left₀ (by positivity) hqU_p (b - a))
  have hjoint0_bd : ∀ k ≤ K,
      T.globalE (fun ω ↦ (1 - χ₀ ω) * roughRangeProd χ 0 k ω) ≤ p_rough ^ (k + 1) ∧
        T.E (K + 2) (fun ω ↦ (1 - χ₀ ω) * roughRangeProd χ 0 k ω) U ≤ p_rough ^ (k + 1) :=
    fun k hkK ↦ by
      refine ⟨(hC_joint k hkK).trans (pow_le_pow_left₀ (by positivity) hqC_p (k + 1)), ?_⟩
      rw [hTE _ U]
      exact (hU_joint k hkK).trans (pow_le_pow_left₀ (by positivity) hqU_p (k + 1))
  have hcf := closedForm_signed_centred_contraction_on_class T 2 K (K + 2) (by omega)
    (by omega) hB0 hδ_max hp_nn hθ_half hΦ_adm hχ₀_adm hpos_a hneg_a (fun k _ ↦ hχ_adm k)
    (fun _ ↦ hΨ_bd _) hc₀_bd hχ₀_r (fun k _ ↦ (hχ_mr k).2)
    hclean_1 hΨ_decomp hpos_bd hneg_bd hrat_prod hrat_pos hrat_neg U hprod_bd hjoint0_bd
  have hfin : |T.E (K + 2) Φ U - T.globalE Φ| ≤
      2 * ε₁ + 4 * BΨ * (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
        ((1 + 2 * Real.exp δ_max) * p_rough) ^ (K + 1)) := hcf
  rw [hTE Φ U] at hfin
  exact hfin


/-! ## Section 2 (`SGS2`). The covariance of a two-block pickup across K stride groups -/

/-- **`SGS2` (`oneRung_twoBlockCore_strideGroups_cov_decay_all_outsides`).** Under the
    hypotheses of `SGS1`: the covariance of the pickup with any bounded measurable observable
    that is unchanged by a patch of the slice `S` is at most twice the shield's bound times
    `sup|Ψ'|`, under the one-rung mean of every slice that holds `S` and at every outside. -/
theorem oneRung_twoBlockCore_strideGroups_cov_decay_all_outsides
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
        (z₀ : Site4D Nc) (mc : ℕ) {idx : ℕ → ℕ}
        (_h0 : D₀ + 2 ≤ idx 0) (_hstep : ∀ j : ℕ, idx j + (D₀ + 2) ≤ idx (j + 1))
        (K : ℕ) {g : ℝ}
        (_hg₀ : ((regCollarBlocks Nc 3
            (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1))).card : ℝ) ≤ g)
        (_hg : ∀ i < K,
          ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ (mc + 1) (idx i))).card : ℝ) ≤ g)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_nest : ∀ e : Link4D Nf,
          nestedBallAnnulusLinkSlice4D hNf z₀ (mc + 1) idx (K + 1) e → S e)
        (_hS₀ : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈
            regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
              (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1))) → S e)
        (_hS : ∀ i < K, ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈
            regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
              (strideShellGroup4D z₀ (mc + 1) (idx i))) → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc₀ : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        (_hVc : ∀ i < K, ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (strideShellGroup4D z₀ (mc + 1) (idx i))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (Ψ_in : (Link4D Nf → carrierRange L) → ℝ) {BΨ L_G δ_max : ℝ}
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
            Fin (coalesceFatDim (annulusShellDim4D L hNf z₀ 0 (mc + 1 + 1)) mc 1 (mc + 1)) → ℝ,
          (∀ j, y j ∈ Set.Icc (-r_sf) r_sf) →
          (∀ j, y' j ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ mc 1 y)) -
              Ψ_in (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ mc 1 y'))| ≤
            L_G * Real.sqrt (∑ j, (y j - y' j) ^ 2))
        (_hδ_max : 0 ≤ δ_max)
        (_hδ_le : ∀ k < K,
          let r_in := idx k * ((mc + 1) + 9)
          let D_k := annulusShellDim4D L hNf z₀ r_in ((mc + 1) + 1)
          let κ_m := kappaStapledChart L a_ker β
          let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
          let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
          2 * (chainSlopeConst κ_m ℓ_c lam_k (mc + 1) *
              (Real.sqrt (D_k ((mc + 1) + 1) : ℝ) * (2 * r_sf))) ≤
            δ_max)
        (_hθ_half : (1 + 2 * Real.exp δ_max) * (g * Real.exp (-(c_gain * β / 4))) ≤ 1 / 2)
        (S' : Link4D Nf → Prop) [DecidablePred S']
        (_hSS' : ∀ e : Link4D Nf, S e → S' e)
        (Ψ' : (Link4D Nf → G) → ℝ) {B' : ℝ}
        (_hΨ'_m : Measurable Ψ') (_hΨ'_b : ∀ U' : Link4D Nf → G, |Ψ' U'| ≤ B')
        (_hΨ'_off : ∀ (U' : Link4D Nf → G) (u : Subtype S → G),
          Ψ' (patchLinks S u U') = Ψ' U')
        (U : Link4D Nf → G),
        let D_0 := annulusShellDim4D L hNf z₀ 0 ((mc + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := L_G * chainSlopeConst κ ℓ_c lam₀ mc / κ
        let Φ : (Link4D Nf → G) → ℝ := fun U' ↦ Ψ_in (fun e ↦ carrierOnto L (U' e))
        let p_rough := g * Real.exp (-(c_gain * β / 4))
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
              (fun U' ↦ Φ U' * Ψ' U') Vc U -
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
                Φ Vc U *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
                Ψ' Vc U| ≤
          2 * (2 * ε₁ + 4 * BΨ * (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
            ((1 + 2 * Real.exp δ_max) * p_rough) ^ (K + 1))) * B' := by
  obtain ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, h7, h8,
      hsh⟩ := oneRung_twoBlockCore_strideGroups_shield_all_outsides L ha_pos ha_max
  refine ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  intro Nc Nf _ _ hNf z₀ mc idx h0 hstep K g hg₀ hg S _ hS_nest hS₀ hS
    Vc T_c hTc_nn hTc_le hVc₀ hVc β hβ
    Ψ_in BΨ L_G δ_max hΨ_c hLG hΨ_bd hΨ_loc hΨ_inv hΨ_lip hδ_max hδ_le hθ_half
    S' _ hSS' Ψ' B' hΨ'_m hΨ'_b hΨ'_off U D_0 κ ℓ_c lam₀ ε₁ Φ p_rough
  have hΦ_c : Continuous Φ :=
    hΨ_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  exact stepSetCondExpect_cov_le_of_pinned G L.carrier.continuous_wilsonPlaq (a_ker * β) β
    S S' hSS' hΦ_c.measurable hΨ'_m (fun U' ↦ hΨ_bd _) hΨ'_b Vc hΨ'_off
    (fun U' ↦ hsh hNf z₀ mc h0 hstep K hg₀ hg S hS_nest hS₀ hS Vc hTc_nn hTc_le hVc₀ hVc hβ
      Ψ_in hΨ_c hLG hΨ_bd (fun {U₁ U₂} h ↦ hΨ_loc h) hΨ_inv hΨ_lip hδ_max hδ_le hθ_half U') U

/-! ## Section 3 (`SGS3`). The covariances of a kernel force across K stride groups -/

/-- **`SGS3` (`kernelForce_strideGroups_cov_decay_all_outsides`).** THE COVARIANCES OF A KERNEL
    FORCE ACROSS `K` STRIDE GROUPS: the bound of `SGS2` for the kernel force of the coarse link
    `(z₀, μ)` (the link action of the pairing with `A` at the unit coarse link, the sharpness
    `a`), with `B = |a| entrySum A` and the chart Lipschitz constant `15 |a| ‖A‖` of root 1052;
    no hypothesis on the pickup is left. -/
theorem kernelForce_strideGroups_cov_decay_all_outsides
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
        (z₀ : Site4D Nc) (μ : Fin 4) (mc : ℕ) {idx : ℕ → ℕ}
        (_h0 : D₀ + 2 ≤ idx 0) (_hstep : ∀ j : ℕ, idx j + (D₀ + 2) ≤ idx (j + 1))
        (K : ℕ) {g : ℝ}
        (_hg₀ : ((regCollarBlocks Nc 3
            (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1))).card : ℝ) ≤ g)
        (_hg : ∀ i < K,
          ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ (mc + 1) (idx i))).card : ℝ) ≤ g)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_nest : ∀ e : Link4D Nf,
          nestedBallAnnulusLinkSlice4D hNf z₀ (mc + 1) idx (K + 1) e → S e)
        (_hS₀ : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈
            regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
              (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1))) → S e)
        (_hS : ∀ i < K, ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈
            regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
              (strideShellGroup4D z₀ (mc + 1) (idx i))) → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc₀ : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (concentricBlockAnnulus4D z₀ 0 ((mc + 1) + 1))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        (_hVc : ∀ i < K, ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (strideShellGroup4D z₀ (mc + 1) (idx i))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (a : ℝ) {δ_max : ℝ}
        (_hδ_max : 0 ≤ δ_max)
        (_hδ_le : ∀ k < K,
          let r_in := idx k * ((mc + 1) + 9)
          let D_k := annulusShellDim4D L hNf z₀ r_in ((mc + 1) + 1)
          let κ_m := kappaStapledChart L a_ker β
          let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
          let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
          2 * (chainSlopeConst κ_m ℓ_c lam_k (mc + 1) *
              (Real.sqrt (D_k ((mc + 1) + 1) : ℝ) * (2 * r_sf))) ≤
            δ_max)
        (_hθ_half : (1 + 2 * Real.exp δ_max) * (g * Real.exp (-(c_gain * β / 4))) ≤ 1 / 2)
        (S' : Link4D Nf → Prop) [DecidablePred S']
        (_hSS' : ∀ e : Link4D Nf, S e → S' e)
        (Ψ' : (Link4D Nf → G) → ℝ) {B' : ℝ}
        (_hΨ'_m : Measurable Ψ') (_hΨ'_b : ∀ U' : Link4D Nf → G, |Ψ' U'| ≤ B')
        (_hΨ'_off : ∀ (U' : Link4D Nf → G) (u : Subtype S → G),
          Ψ' (patchLinks S u U') = Ψ' U')
        (U : Link4D Nf → G),
        let D_0 := annulusShellDim4D L hNf z₀ 0 ((mc + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := (15 * |a| * frobNorm A) * chainSlopeConst κ ℓ_c lam₀ mc / κ
        let Φ : (Link4D Nf → G) → ℝ := fun U' ↦
          stapledLinkAct (trPair L A) a (fun e ↦ carrierOnto L (U' e)) ((z₀, μ) : Link4D Nc) 1
        let p_rough := g * Real.exp (-(c_gain * β / 4))
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
              (fun U' ↦ Φ U' * Ψ' U') Vc U -
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
                Φ Vc U *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
                Ψ' Vc U| ≤
          2 * (2 * ε₁ + 4 * (|a| * entrySum A) *
            (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
              ((1 + 2 * Real.exp δ_max) * p_rough) ^ (K + 1))) * B' := by
  obtain ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, h7, h8,
      hdec⟩ := oneRung_twoBlockCore_strideGroups_cov_decay_all_outsides L ha_pos ha_max
  refine ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ mc idx h0 hstep K g hg₀ hg S _ hS_nest hS₀ hS
    Vc T_c hTc_nn hTc_le hVc₀ hVc β hβ A a δ_max hδ_max hδ_le hθ_half
    S' _ hSS' Ψ' B' hΨ'_m hΨ'_b hΨ'_off U D_0 κ ℓ_c lam₀ ε₁ Φ p_rough
  have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 := h2.trans (by norm_num)
  exact hdec hNf z₀ mc h0 hstep K hg₀ hg S hS_nest hS₀ hS Vc hTc_nn hTc_le hVc₀ hVc hβ
    (fun U_H : Link4D Nf → carrierRange L ↦
      stapledLinkAct (trPair L A) a U_H ((z₀, μ) : Link4D Nc) 1)
    (BΨ := |a| * entrySum A) (L_G := 15 * |a| * frobNorm A)
    (continuous_stapledLinkAct_fineField (continuous_trPair L A) a ((z₀, μ) : Link4D Nc) 1)
    (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg a)) (frobNorm_nonneg A))
    (fun U_H ↦ abs_stapledLinkAct_le (fun g' ↦ abs_trPair_le L A g') a U_H
      ((z₀, μ) : Link4D Nc) 1)
    (fun {U₁ U₂} hU ↦ stapledLinkAct_congr_of_twoBlocks hNf (trPair L A) a
      ((z₀, μ) : Link4D Nc) (fun e he ↦ hU e (by
        rcases he with he | he
        · have he' : fineBlock4D hNf e.1 = z₀ := he
          rw [he', siteInfDist_self]
          omega
        · have he' : fineBlock4D hNf e.1 = shiftSite4D z₀ μ := he
          rw [he']
          exact siteInfDist_shiftSite4D_le_one z₀ μ)) 1)
    (fun γ hγ U' ↦ stapledLinkAct_carrierOnto_gauge L hNf (trPair L A) a γ hγ U'
      ((z₀, μ) : Link4D Nc) 1)
    (fun y y' hy hy' ↦ kernelForce_fatCore_chart_lipschitz L hNf z₀ μ mc A a _ h1 hr16
      y y' hy hy')
    hδ_max hδ_le hθ_half S' hSS' Ψ' hΨ'_m hΨ'_b hΨ'_off U

end

end Aperanton.OneRungStrideGroupShieldForATwoBlockPickup4D
