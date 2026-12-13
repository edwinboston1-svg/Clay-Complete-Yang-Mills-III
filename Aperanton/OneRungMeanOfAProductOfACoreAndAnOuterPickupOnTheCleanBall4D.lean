/-
  Aperanton.OneRungMeanOfAProductOfACoreAndAnOuterPickupOnTheCleanBall4D
  The one-rung mean, against the clean-ball cutoff, of the product of a centred pickup of the
  core ball with a pickup of a block of outer shells is of the order of the product of the two
  chart Lipschitz constants over the modulus, with the factor of the shells between them, at
  every coarse field and over every slice that holds the ball with its buffer.
-/
import Aperanton.BoxCovarianceOfACorePickupAndAnOuterPickupOnTheCleanBall4D

set_option linter.style.header false

/-!
# The one-rung mean of a product of a core pickup and an outer pickup on the clean ball

## What it binds

The one-rung conditional mean over a slice (`stepSetCondExpect`), the clean-ball cutoff
(`cleanBallGroupCutoff4D`) with the clean buffer event (`regBufferCleanEvent4D`) of the ball of
radius `j + (n + 1) + 1 + 1` around `z₀`, the passage from a bound of the box mean to the
one-rung integral of `OneRungIntegralOnTheCleanChartEventFromABoundOfTheBoxMean4D`, the decay
of the box covariance on the clean ball of
`BoxCovarianceOfACorePickupAndAnOuterPickupOnTheCleanBall4D`, and the response of the box mean
of a fat-core pickup to the exterior of
`FatCentreCoalescingAndRecursiveRoughTailContraction4D`.

## What it proves

* `continuous_blockFibreGroupField_bg`: the chart field at a fixed background is continuous in
  the chart vector.
* `continuous_corePickup_fatCore`: a continuous pickup read on the fat-core chart is
  continuous.
* `corePickup_chart_eq`: THE CORE READING. A pickup that reads the fine links of the core ball,
  read on the chart field of the ball at any exterior, is the pickup read on the fat-core
  chart at the head of the flat vector.
* `concentricBall_buffered_stepSetCondExpect_prod_allVc`: THE PRODUCT ON THE CLEAN BALL. For a
  pickup `Ψ_F` of the core ball of radius one and a pickup `Ψ_G` of the `j + 1` outermost
  shells of the ball of radius `j + (n + 1) + 1 + 1`, there is a number `c`, `|c| ≤ B_F`, such
  that at every coarse field, over every slice that holds the ball with its buffer and at every
  fine configuration, the one-rung mean of `(Ψ_F - c) Ψ_G` against the clean-ball cutoff is at
  most `(L_F ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) L_H / κ + ε₁ B_G` in absolute value, and the
  one-rung mean of `Ψ_F - c` against the cutoff is at most `ε₁`,
  `ε₁ = L_F chainSlopeConst κ ℓ_c lam (j + (n + 1)) / κ`.

## How it meets the other roots

At a clean exterior the box mean of `(Ψ_F - c) Ψ_G` is the box covariance of the two pickups
plus `(m_F - c) m_G`, `m_F` and `m_G` their box means. The covariance is root 1195's bound: it
is of the order of the product of the two Lipschitz constants over the modulus and falls with
the `n + 1` shells between the outer block and the core. The second term is root 922's response
of the box mean of the core pickup to the exterior times the supremum of the outer pickup: it
falls with the whole cushion `j + (n + 1)` between the core and the exterior. Root 1194 carries
the two bounds to the one-rung integral on the clean chart event, and the passage to the
cutoff and to a larger slice is root 1190's. Roots 1051 and 1190 treat one pickup of the core;
here the second pickup sits inside the same chart, so the first term is not of the order of
the product of a supremum and a slope.

## Its strength

The means are taken against the clean-ball cutoff: the configurations whose ball is not in its
chart or whose buffer is not clean are outside the statement. The number `c` is the box mean of
`Ψ_F` at one clean reference exterior when the clean buffer event is not empty, and `0` when it
is empty.

## The domain of the theorems

`L` a compact connected simple Lie group with its carrier, `Nf = 2 Nc`, `0 < β`,
`0 < a_ker ≤ 1 / (10¹⁷ d²)`, the radii under the caps of root 922, continuous bounded pickups
that are unchanged by the gauge moves trivial on the coarse sites.
-/

set_option autoImplicit false

namespace Aperanton.OneRungMeanOfAProductOfACoreAndAnOuterPickupOnTheCleanBall4D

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
open Aperanton.SecondMomentOfATwoBlockPickupAtEveryOutsideWithPockets4D
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.CovarianceOfACorePickupAndAPickupOfAnOuterBlockOfLayersDecays4D
open Aperanton.OneRungIntegralOnTheCleanChartEventFromABoundOfTheBoxMean4D
open Aperanton.BoxCovarianceOfACorePickupAndAnOuterPickupOnTheCleanBall4D

open private dite_pos_fccr dite_neg_fccr fatOuterPairToFlatEquiv_fccr
  annulusChartEquivFlatDim_apply_eq_fatOuterPair_fccr fatOuterPair_val_lt_coreBlockDim
  coalesceFatDim_head from Aperanton.FatCentreCoalescingAndRecursiveRoughTailContraction4D

noncomputable section

/-! ## Section 0 (`PCB0`). The chart field and the core reading -/

/-- **`PCB0` (`continuous_blockFibreGroupField_bg`).** The chart field at a fixed background is
    continuous in the chart vector. -/
theorem continuous_blockFibreGroupField_bg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (Nc Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (V_bg₀ : Link4D Nf → carrierRange L) :
    Continuous (blockFibreGroupField L Nc Nf V_bg₀) := by
      refine continuous_pi fun ef ↦ ?_
      unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      by_cases he : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · simp_rw [dite_pos_fccr he]
        exact continuous_const.mul
          ((continuous_expEucl (carrierRange L) (isClosed_carrierRange L)).comp
            ((EuclideanSpace.equiv (Fin (blockFibreLieDim L)) ℝ).symm.continuous.comp
              (continuous_pi fun _ ↦ continuous_apply _)))
      · simp_rw [dite_neg_fccr he]; exact continuous_const

/-- **`PCB0` (`continuous_corePickup_fatCore`).** A continuous pickup read on the fat-core chart
    of the ball of radius `N + 1 + r_core` is continuous. -/
theorem continuous_corePickup_fatCore
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (N r_core : ℕ)
    (V_bg : Link4D Nf → carrierRange L)
    {Ψ_F : (Link4D Nf → carrierRange L) → ℝ} (hΨF_c : Continuous Ψ_F) :
    Continuous fun y : Fin (coalesceFatDim
        (annulusShellDim4D L hNf z₀ 0 (N + 1 + r_core)) N r_core (N + 1)) → ℝ ↦
      Ψ_F (blockFibreGroupField L Nc Nf V_bg (embedFatCoreVec L hNf z₀ N r_core y)) := by
  unfold embedFatCoreVec
  have happ_c : Continuous (fun y : Fin (coalesceFatDim
        (annulusShellDim4D L hNf z₀ 0 (N + 1 + r_core)) N r_core (N + 1)) → ℝ ↦
      fun i : Fin (regBlockFibreDim L hNf (concentricBlockAnnulus4D z₀ 0 (N + 1 + r_core))) ↦
        Fin.append y
          (0 : Fin (flatDim (coalesceFatDim
            (annulusShellDim4D L hNf z₀ 0 (N + 1 + r_core)) N r_core) N) → ℝ)
          ((coalesceFatEquiv (annulusShellDim4D L hNf z₀ 0 (N + 1 + r_core)) N r_core).symm
            (annulusChartEquivFlatDim L hNf z₀ 0 (N + 1 + r_core) i))) :=
    continuous_pi fun i ↦ (continuous_apply _).comp
      ((continuous_append_pair _ _).comp (continuous_id.prodMk continuous_const))
  exact hΨF_c.comp ((continuous_blockFibreGroupField_bg L Nc Nf V_bg).comp
    ((embedRegChartVec_laws L hNf (concentricBlockAnnulus4D z₀ 0 (N + 1 + r_core))).1.comp
      happ_c))

/-- **`PCB0` (`corePickup_chart_eq`).** THE CORE READING. A pickup that reads the fine links of
    the core ball of radius `r_core`, read on the chart field of the ball of radius
    `N + 1 + r_core` at any exterior, is the pickup read on the fat-core chart at the head of
    the flat vector of the chart. -/
theorem corePickup_chart_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) (N r_core : ℕ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (N + 1 + r_core)) → G)
    (W_out : NonTreeOut4D Nc Nf hNf (concentricBlockAnnulus4D z₀ 0 (N + 1 + r_core)) → G)
    (Ψ_F : (Link4D Nf → carrierRange L) → ℝ)
    (hΨF_loc : ∀ {U₁ U₂ : Link4D Nf → carrierRange L},
      (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ r_core → U₁ e = U₂ e) →
      Ψ_F U₁ = Ψ_F U₂)
    (x_Λ : Fin (regBlockFibreDim L hNf (concentricBlockAnnulus4D z₀ 0 (N + 1 + r_core))) → ℝ) :
    let M_tot := N + 1 + r_core
    let Λ_ann := concentricBlockAnnulus4D z₀ 0 M_tot
    let D := annulusShellDim4D L hNf z₀ 0 M_tot
    let D₁ := coalesceFatDim D N r_core
    let e := annulusChartEquivFlatDim L hNf z₀ 0 M_tot
    let eF := coalesceFatEquiv D N r_core
    Ψ_F (blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
        (embedRegChartVec L hNf Λ_ann x_Λ)) =
      Ψ_F (blockFibreGroupField L Nc Nf
        (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1)))
        (embedFatCoreVec L hNf z₀ N r_core
          (flatHead D₁ (N + 1) (fun idx ↦ x_Λ (e.symm (eF idx)))))) := by
  intro M_tot Λ_ann D D₁ e eF
  set V_bg₀ := nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))
  refine hΨF_loc fun ef hef_core ↦ ?_
  have hef_ann : fineBlock4D hNf ef.1 ∈ Λ_ann := by
    simp only [Λ_ann, concentricBlockAnnulus4D, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hbg_ef : nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out) ef =
      V_bg₀ ef := by
    dsimp only [V_bg₀]
    unfold nonTreeBgToGroupField extendTreeOne patchNonTree
    by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_pos_fccr hnt, dite_pos_fccr hnt]; dsimp only
      rw [dite_pos_fccr hef_ann, dite_pos_fccr hef_ann]
    · rw [dite_neg_fccr hnt, dite_neg_fccr hnt]
  by_cases hnt : ef ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · unfold blockFibreGroupField blockFibreEuclField extendTreeZero nonTreeVecToEucl
      embedFatCoreVec
    rw [dite_pos_fccr hnt, dite_pos_fccr hnt, hbg_ef,
      coordBlockSlice_embedRegChartVec_in L hNf Λ_ann x_Λ ⟨ef, hnt⟩ hef_ann,
      coordBlockSlice_embedRegChartVec_in L hNf Λ_ann _ ⟨ef, hnt⟩ hef_ann]
    congr 3; funext r
    let u_ann : NonTreeIn4D Nc Nf hNf Λ_ann := ⟨⟨ef, hnt⟩, hef_ann⟩
    change x_Λ (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)) =
      Fin.append (flatHead D₁ (N + 1) (fun idx ↦ x_Λ (e.symm (eF idx))))
        (0 : Fin (flatDim D₁ N) → ℝ)
        (eF.symm (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r))))
    have hu_out : fineBlock4D hNf ef.1 ∈ annulusOuterShells4D z₀ 0 M_tot M_tot :=
      (concentricBlockAnnulus_biUnion_disjoint z₀ 0 M_tot).2.symm ▸ hef_ann
    have he_def : e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)) =
        fatOuterPairToFlatEquiv_fccr L hNf z₀ 0 M_tot M_tot (⟨⟨ef, hnt⟩, hu_out⟩, r) :=
      annulusChartEquivFlatDim_apply_eq_fatOuterPair_fccr L hNf z₀ M_tot
        ef hnt hef_ann hu_out r
    have hval_lt : (eF.symm (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)))).val <
        D₁ (N + 1) := by
      change (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r))).val < D₁ (N + 1)
      dsimp only [D₁]
      rw [he_def, coalesceFatDim_head]
      exact fatOuterPair_val_lt_coreBlockDim L hNf z₀ M_tot (N + 1) r_core
        ⟨⟨ef, hnt⟩, hu_out⟩ r le_rfl (by dsimp [M_tot]; omega)
    set idx0 := eF.symm (e (annulusCoordPairEquiv4D L hNf Λ_ann (u_ann, r)))
    have hidx_eq : idx0 = Fin.castAdd (flatDim D₁ N) ⟨idx0.val, hval_lt⟩ := Fin.ext rfl
    rw [hidx_eq, Fin.append_left]
    change _ = x_Λ (e.symm (eF (Fin.castAdd (flatDim D₁ N) ⟨idx0.val, hval_lt⟩)))
    rw [← hidx_eq, eF.apply_symm_apply, e.symm_apply_apply]
  · unfold blockFibreGroupField blockFibreEuclField extendTreeZero
    rw [dite_neg_fccr hnt, dite_neg_fccr hnt, hbg_ef]

/-! ## Section 1 (`PCB1`). The product on the clean ball -/

private lemma abs_sub_le_of_eq_pcb (X Y X' Y' C : ℝ) (h1 : X = X') (h2 : Y = Y')
    (hC : |X' - Y'| ≤ C) : |X - Y| ≤ C := by
  rw [h1, h2]
  exact hC

/-- **`PCB1` (`concentricBall_buffered_stepSetCondExpect_prod_allVc`).** THE PRODUCT ON THE
    CLEAN BALL. For a pickup `Ψ_F` that reads the core ball of radius one and a pickup `Ψ_G`
    that reads the `j + 1` outermost shells of the ball of radius `j + (n + 1) + 1 + 1`, there
    is a number `c`, `|c| ≤ B_F`, such that at every coarse field and over every slice that
    holds the ball with its buffer the one-rung mean of `(Ψ_F - c) Ψ_G` against the clean-ball
    cutoff is at most `(L_F ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) L_H / κ + ε₁ B_G` in absolute
    value, and the one-rung mean of `Ψ_F - c` against the cutoff is at most `ε₁`. -/
theorem concentricBall_buffered_stepSetCondExpect_prod_allVc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (j n : ℕ)
        {a_ker β r_sf r_plaq r_align B_F B_G L_F L_H : ℝ}
        (Vc : Link4D Nc → G)
        (Ψ_F Ψ_G : (Link4D Nf → carrierRange L) → ℝ)
        (S : Link4D Nf → Prop) [DecidablePred S],
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 < β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        Continuous Ψ_F → Continuous Ψ_G → 0 ≤ L_F → 0 ≤ L_H →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_F U_H| ≤ B_F) →
        (∀ U_H : Link4D Nf → carrierRange L, |Ψ_G U_H| ≤ B_G) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ 1 → U₁ e = U₂ e) →
          Ψ_F U₁ = Ψ_F U₂) →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf,
            j + (n + 1) + 1 + 1 ≤ siteInfDist z₀ (fineBlock4D hNf e.1) + j →
            siteInfDist z₀ (fineBlock4D hNf e.1) ≤ j + (n + 1) + 1 + 1 →
            U₁ e = U₂ e) →
          Ψ_G U₁ = Ψ_G U₂) →
        (∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U : Link4D Nf → G,
            Ψ_F (fun e ↦ carrierOnto L (gaugeTransform4D γ U e)) =
              Ψ_F (fun e ↦ carrierOnto L (U e))) →
        (∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U : Link4D Nf → G,
            Ψ_G (fun e ↦ carrierOnto L (gaugeTransform4D γ U e)) =
              Ψ_G (fun e ↦ carrierOnto L (U e))) →
        (∀ e : Link4D Nf,
          regNonTreeLinkSet hNf
            (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1) ∪
              regTwoBlockBuffer4D Nc (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1))) e →
          S e) →
        let B₀ := concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1)
        let W_bg : NonTreeIn4D Nc Nf hNf B₀ → G := fun u ↦ canonicalCoarseBg hNf Vc u.1
        let D := annulusShellDim4D L hNf z₀ 0 (j + (n + 1) + 1 + 1)
        let D₁ := coalesceFatDim D (j + (n + 1)) 1
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D 0 : ℝ)
        let ε₁ := L_F * chainSlopeConst κ ℓ_c lam (j + (n + 1)) / κ
        let C_box := (L_F * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) * L_H / κ
        let χ₀ := cleanBallGroupCutoff4D L hNf z₀ (j + (n + 1) + 1) Vc r_sf r_plaq r_align
        let V_bg₀ := nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg (fun _ ↦ 1))
        (∀ y y' : Fin (D₁ (j + (n + 1) + 1)) → ℝ, (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, y' i ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_F (blockFibreGroupField L Nc Nf V_bg₀
                (embedFatCoreVec L hNf z₀ (j + (n + 1)) 1 y)) -
              Ψ_F (blockFibreGroupField L Nc Nf V_bg₀
                (embedFatCoreVec L hNf z₀ (j + (n + 1)) 1 y'))| ≤
            L_F * Real.sqrt (∑ i, (y i - y' i) ^ 2)) →
        (∀ x x' : Fin (flatDim D₁ j) → ℝ, (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_G (blockFibreGroupField L Nc Nf V_bg₀
                (embedOuterBlockVec L hNf z₀ j n 1 x)) -
              Ψ_G (blockFibreGroupField L Nc Nf V_bg₀
                (embedOuterBlockVec L hNf z₀ j n 1 x'))| ≤
            L_H * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
        ∃ c : ℝ, |c| ≤ B_F ∧
          ∀ U : Link4D Nf → G,
            |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
                (fun U' ↦ (Ψ_F (fun e ↦ carrierOnto L (U' e)) - c) *
                  Ψ_G (fun e ↦ carrierOnto L (U' e)) * χ₀ U') Vc U| ≤
              C_box + ε₁ * B_G ∧
            |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
                (fun U' ↦ (Ψ_F (fun e ↦ carrierOnto L (U' e)) - c) * χ₀ U') Vc U| ≤ ε₁ := by
  obtain ⟨r_A, hrA_pos, hrA_lt, hrA_100, hcov_thm⟩ :=
    concentricFatBall_boxCov_core_outerBlock_le L
  obtain ⟨r_B, hrB_pos, _, _, hfat_box⟩ :=
    concentricFatBall_twoCoarse_twoExteriors_lipschitzPickup_le L
  refine ⟨min r_A r_B, lt_min hrA_pos hrB_pos, lt_of_le_of_lt (min_le_left _ _) hrA_lt,
    (min_le_left _ _).trans hrA_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ j n a_ker β r_sf r_plaq r_align B_F B_G L_F L_H Vc Ψ_F Ψ_G S _
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap
    hΨF_c hΨG_c hLF hLH hΨF_bd hΨG_bd hΨF_loc hΨG_loc hΨF_inv hΨG_inv hS_sub
    B₀ W_bg D D₁ κ ℓ_c lam ε₁ C_box χ₀ V_bg₀ hΨF_lip hΨG_lip
  have hrmA : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_A :=
    hrm_le.trans (min_le_left _ _)
  have hrmB : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_B :=
    hrm_le.trans (min_le_right _ _)
  have hlt : -r_sf < r_sf := by linarith
  have hr_lt_chart : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L) :=
    lt_of_le_of_lt hrmA hrA_lt
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hBF0 : 0 ≤ B_F := (abs_nonneg _).trans (hΨF_bd (fun _ ↦ 1))
  have hBG0 : 0 ≤ B_G := (abs_nonneg _).trans (hΨG_bd (fun _ ↦ 1))
  have hκ_pos : 0 < κ := by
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
  have hε_nn : 0 ≤ ε₁ :=
    div_nonneg (mul_nonneg hLF (chainSlopeConst_nonneg hκ_pos hℓ_nn hlam_nn (j + (n + 1))))
      hκ_pos.le
  have hCbox_nn : 0 ≤ C_box :=
    div_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hLF hℓ_nn)
      (chainSlopeConst_nonneg hκ_pos hℓ_nn zero_le_one n)) hκ_pos.le) hLH) hκ_pos.le
  have hM1_nn : 0 ≤ C_box + ε₁ * B_G := add_nonneg hCbox_nn (mul_nonneg hε_nn hBG0)
  -- the clean-ball objects
  let Λ_buf := regTwoBlockBuffer4D Nc B₀
  let K := regBufferCleanEvent4D L hNf B₀ W_bg Vc r_plaq r_align
  let S₁ := regNonTreeLinkSet hNf (B₀ ∪ Λ_buf)
  let ΦF : (Link4D Nf → G) → ℝ := fun U' ↦ Ψ_F (fun e ↦ carrierOnto L (U' e))
  let ΦG : (Link4D Nf → G) → ℝ := fun U' ↦ Ψ_G (fun e ↦ carrierOnto L (U' e))
  have hΦF_c : Continuous ΦF :=
    hΨF_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  have hΦG_c : Continuous ΦG :=
    hΨG_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  obtain ⟨_, _, _, _, _, hκ_clean⟩ :=
    regBufferCleanCutoff4D_props L hNf B₀ W_bg Vc r_plaq r_align
  obtain ⟨hχ₀_m, hχ₀_r⟩ := cleanBallGroupCutoff4D_measurable_and_range L hNf z₀
    (j + (n + 1) + 1) Vc hrsf_pos hr_lt_chart r_plaq r_align
  have hK_m := measurableSet_regBufferCleanEvent4D L hNf B₀ W_bg Vc r_plaq r_align
  have hpos_of_mem : ∀ b ∈ K,
      0 < regBufferCleanCutoff4D L hNf B₀ W_bg Vc r_plaq r_align b := fun b hb ↦ by
    unfold regBufferCleanCutoff4D; rw [Set.indicator_of_mem hb]; exact zero_lt_one
  obtain ⟨_, _, hZbox_props, _⟩ :=
    condFluctExpect_regChartEvent_eq_nonTreeOut_boxProbExpect L hNf B₀ (a_ker * β) β W_bg
      hrsf_pos hr_lt_chart
  have hΦ_c : ∀ W : NonTreeOut4D Nc Nf hNf B₀ → G,
      Continuous (regStapledChartNegLogDensity L hNf B₀ (a_ker * β) β W_bg W Vc) :=
    fun W ↦ (hZbox_props W Vc).2
  -- the two pickups on the chart field
  have hFb_c : ∀ W : NonTreeOut4D Nc Nf hNf B₀ → G,
      Continuous fun x_Λ : Fin (regBlockFibreDim L hNf B₀) → ℝ ↦
        Ψ_F (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg W))
          (embedRegChartVec L hNf B₀ x_Λ)) := fun W ↦
    hΨF_c.comp ((continuous_blockFibreGroupField_bg L Nc Nf _).comp
      (embedRegChartVec_laws L hNf B₀).1)
  have hGb_c : ∀ W : NonTreeOut4D Nc Nf hNf B₀ → G,
      Continuous fun x_Λ : Fin (regBlockFibreDim L hNf B₀) → ℝ ↦
        Ψ_G (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg W))
          (embedRegChartVec L hNf B₀ x_Λ)) := fun W ↦
    hΨG_c.comp ((continuous_blockFibreGroupField_bg L Nc Nf _).comp
      (embedRegChartVec_laws L hNf B₀).1)
  have hmean_bd : ∀ (W : NonTreeOut4D Nc Nf hNf B₀ → G)
      (φ : (Fin (regBlockFibreDim L hNf B₀) → ℝ) → ℝ) (Bφ : ℝ), Continuous φ →
      (∀ x, |φ x| ≤ Bφ) →
      |boxProbExpect (regBlockFibreDim L hNf B₀) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf B₀ (a_ker * β) β W_bg W Vc) φ| ≤ Bφ :=
    fun W φ Bφ hφ hb ↦ by
      have hup := boxProbExpect_mono hlt (hΦ_c W) hφ (continuous_const (y := Bφ))
        (fun x _ ↦ (le_abs_self _).trans (hb x))
      have hlo := boxProbExpect_mono hlt (hΦ_c W) (continuous_const (y := -Bφ)) hφ
        (fun x _ ↦ (neg_le_neg (hb x)).trans (neg_abs_le _))
      rw [boxProbExpect_const hlt (hΦ_c W)] at hup hlo
      exact abs_le.mpr ⟨hlo, hup⟩
  -- the reference number
  obtain ⟨c, hc_bd, hc_ref⟩ : ∃ c : ℝ, |c| ≤ B_F ∧
      ∀ b ∈ K, ∃ b₀ ∈ K, c =
        boxProbExpect (regBlockFibreDim L hNf B₀) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf B₀ (a_ker * β) β W_bg
            (regGlueOut hNf B₀ Λ_buf b₀ (fun _ ↦ 1)) Vc)
          (fun x_Λ ↦ Ψ_F (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L
              (patchNonTree hNf B₀ W_bg (regGlueOut hNf B₀ Λ_buf b₀ (fun _ ↦ 1))))
            (embedRegChartVec L hNf B₀ x_Λ))) := by
    rcases Set.eq_empty_or_nonempty K with hKe | ⟨b₀, hb₀⟩
    · exact ⟨0, by rw [abs_zero]; exact hBF0,
        fun b hb ↦ ((Set.mem_empty_iff_false b).mp (hKe ▸ hb)).elim⟩
    · exact ⟨_, hmean_bd _ _ B_F (hFb_c _) (fun x ↦ hΨF_bd _), fun _ _ ↦ ⟨b₀, hb₀, rfl⟩⟩
  refine ⟨c, hc_bd, ?_⟩
  -- the box bounds at one clean exterior
  have hbox : ∀ b ∈ K, ∀ V : NonTreeOut4D Nc Nf hNf (B₀ ∪ Λ_buf) → G,
      |boxProbExpect (regBlockFibreDim L hNf B₀) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf B₀ (a_ker * β) β W_bg
            (regGlueOut hNf B₀ Λ_buf b V) Vc)
          (fun x_Λ ↦
            (Ψ_F (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L
                  (patchNonTree hNf B₀ W_bg (regGlueOut hNf B₀ Λ_buf b V)))
                (embedRegChartVec L hNf B₀ x_Λ)) - c) *
              Ψ_G (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L
                  (patchNonTree hNf B₀ W_bg (regGlueOut hNf B₀ Λ_buf b V)))
                (embedRegChartVec L hNf B₀ x_Λ)))| ≤ C_box + ε₁ * B_G ∧
        |boxProbExpect (regBlockFibreDim L hNf B₀) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf B₀ (a_ker * β) β W_bg
            (regGlueOut hNf B₀ Λ_buf b V) Vc)
          (fun x_Λ ↦
            Ψ_F (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L
                  (patchNonTree hNf B₀ W_bg (regGlueOut hNf B₀ Λ_buf b V)))
                (embedRegChartVec L hNf B₀ x_Λ)) - c)| ≤ ε₁ := by
    intro b hb V
    obtain ⟨b₀, hb₀, hcref⟩ := hc_ref b hb
    obtain ⟨W, hW⟩ : ∃ W : NonTreeOut4D Nc Nf hNf B₀ → G,
        W = regGlueOut hNf B₀ Λ_buf b V := ⟨_, rfl⟩
    obtain ⟨W₀, hW₀⟩ : ∃ W₀ : NonTreeOut4D Nc Nf hNf B₀ → G,
        W₀ = regGlueOut hNf B₀ Λ_buf b₀ (fun _ ↦ 1) := ⟨_, rfl⟩
    rw [← hW]
    rw [← hW₀] at hcref
    have hpl : ∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 B₀ →
        frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L
          (patchNonTree hNf B₀ W_bg W)) p).1.1 - 1) ≤ 2 * r_plaq := by
      rw [hW]; exact fun p hp ↦ (hκ_clean b (hpos_of_mem b hb) V).1 p hp
    have hal : ∀ ℓ ∈ regActiveCoarseLinks Nc B₀, ∀ η ∈ faceOffsets4D ℓ.2,
        ∀ σ : Equiv.Perm (Fin 4),
          frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L
            (patchNonTree hNf B₀ W_bg W)) ℓ η σ)⁻¹ * carrierOnto L (Vc ℓ)).1.1) - 1) ≤
            2 * r_align := by
      rw [hW]; exact fun ℓ hℓ η hη σ ↦ (hκ_clean b (hpos_of_mem b hb) V).2 ℓ hℓ η hη σ
    have hpl₀ : ∀ p : Plaquette4D Nf, fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 B₀ →
        frobNorm ((plaquetteHolonomy4D (nonTreeBgToGroupField L
          (patchNonTree hNf B₀ W_bg W₀)) p).1.1 - 1) ≤ 2 * r_plaq := by
      rw [hW₀]
      exact fun p hp ↦ (hκ_clean b₀ (hpos_of_mem b₀ hb₀) (fun _ ↦ 1)).1 p hp
    have hal₀ : ∀ ℓ ∈ regActiveCoarseLinks Nc B₀, ∀ η ∈ faceOffsets4D ℓ.2,
        ∀ σ : Equiv.Perm (Fin 4),
          frobNorm ((((stapledPathHolonomy (nonTreeBgToGroupField L
            (patchNonTree hNf B₀ W_bg W₀)) ℓ η σ)⁻¹ * carrierOnto L (Vc ℓ)).1.1) - 1) ≤
            2 * r_align := by
      rw [hW₀]
      exact fun ℓ hℓ η hη σ ↦ (hκ_clean b₀ (hpos_of_mem b₀ hb₀) (fun _ ↦ 1)).2 ℓ hℓ η hη σ
    obtain ⟨EF, hEF⟩ : ∃ t : ℝ, t = boxProbExpect (regBlockFibreDim L hNf B₀) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf B₀ (a_ker * β) β W_bg W Vc)
        (fun x_Λ ↦ Ψ_F (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg W))
          (embedRegChartVec L hNf B₀ x_Λ))) := ⟨_, rfl⟩
    obtain ⟨EG, hEG⟩ : ∃ t : ℝ, t = boxProbExpect (regBlockFibreDim L hNf B₀) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf B₀ (a_ker * β) β W_bg W Vc)
        (fun x_Λ ↦ Ψ_G (blockFibreGroupField L Nc Nf
          (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg W))
          (embedRegChartVec L hNf B₀ x_Λ))) := ⟨_, rfl⟩
    obtain ⟨EFG, hEFG⟩ : ∃ t : ℝ, t = boxProbExpect (regBlockFibreDim L hNf B₀) (-r_sf) r_sf
        (regStapledChartNegLogDensity L hNf B₀ (a_ker * β) β W_bg W Vc)
        (fun x_Λ ↦ Ψ_F (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg W))
            (embedRegChartVec L hNf B₀ x_Λ)) *
          Ψ_G (blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg W))
            (embedRegChartVec L hNf B₀ x_Λ))) := ⟨_, rfl⟩
    have hcov : |EFG - EF * EG| ≤ C_box := by
      rw [hEFG, hEF, hEG]
      exact hcov_thm hNf z₀ j n 1 W_bg W Vc Ψ_F Ψ_G ha_pos ha_max hβ hrsf_pos hrplaq hralign
        hrmA hr_cap hcollar_cap hpl hal hΨF_c hΨG_c hLF hLH hΨF_loc hΨG_loc hΨF_lip hΨG_lip
    have hresp : |EF - c| ≤ ε₁ := by
      have h := hfat_box hNf z₀ (j + (n + 1)) 1 W_bg W W₀ Vc Vc (fun _ _ ↦ rfl)
        ha_pos ha_max hβ.le hrsf_pos hrplaq hralign hrmB hr_cap hcollar_cap
        (fun W_out hWo p hp ↦ by
          rcases hWo with h | h
          · rw [h]; exact hpl p hp
          · rw [Set.mem_singleton_iff.mp h]; exact hpl₀ p hp)
        (fun ℓ hℓ η hη σ ↦ ⟨hal ℓ hℓ η hη σ, hal₀ ℓ hℓ η hη σ⟩)
        hLF (continuous_corePickup_fatCore L hNf z₀ (j + (n + 1)) 1 V_bg₀ hΨF_c) hΨF_lip
      have e1 : EF = _ := hEF.trans (congrArg
        (boxProbExpect (regBlockFibreDim L hNf B₀) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf B₀ (a_ker * β) β W_bg W Vc))
        (funext fun x_Λ ↦ corePickup_chart_eq L hNf z₀ (j + (n + 1)) 1 W_bg W Ψ_F
          hΨF_loc x_Λ))
      have e2 : c = _ := hcref.trans (congrArg
        (boxProbExpect (regBlockFibreDim L hNf B₀) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf B₀ (a_ker * β) β W_bg W₀ Vc))
        (funext fun x_Λ ↦ corePickup_chart_eq L hNf z₀ (j + (n + 1)) 1 W_bg W₀ Ψ_F
          hΨF_loc x_Λ))
      exact abs_sub_le_of_eq_pcb _ _ _ _ _ e1 e2 h
    have hEG_bd : |EG| ≤ B_G := by
      rw [hEG]; exact hmean_bd W _ B_G (hGb_c W) (fun x ↦ hΨG_bd _)
    have hY : |(EF - c) * EG| ≤ ε₁ * B_G := by
      rw [abs_mul]; exact mul_le_mul hresp hEG_bd (abs_nonneg _) hε_nn
    have hsplit : boxProbExpect (regBlockFibreDim L hNf B₀) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf B₀ (a_ker * β) β W_bg W Vc)
          (fun x_Λ ↦
            (Ψ_F (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg W))
                (embedRegChartVec L hNf B₀ x_Λ)) - c) *
              Ψ_G (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg W))
                (embedRegChartVec L hNf B₀ x_Λ))) =
        (EFG - EF * EG) + (EF - c) * EG := by
      have hfun : (fun x_Λ : Fin (regBlockFibreDim L hNf B₀) → ℝ ↦
            (Ψ_F (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg W))
                (embedRegChartVec L hNf B₀ x_Λ)) - c) *
              Ψ_G (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg W))
                (embedRegChartVec L hNf B₀ x_Λ))) =
          fun x_Λ ↦
            Ψ_F (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg W))
                (embedRegChartVec L hNf B₀ x_Λ)) *
              Ψ_G (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg W))
                (embedRegChartVec L hNf B₀ x_Λ)) -
            c * Ψ_G (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg W))
                (embedRegChartVec L hNf B₀ x_Λ)) := by
        funext x_Λ; ring
      have hprod_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf B₀) → ℝ ↦
          Ψ_F (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg W))
              (embedRegChartVec L hNf B₀ x_Λ)) *
            Ψ_G (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg W))
              (embedRegChartVec L hNf B₀ x_Λ))) := (hFb_c W).mul (hGb_c W)
      have hcG_c : Continuous (fun x_Λ : Fin (regBlockFibreDim L hNf B₀) → ℝ ↦
          c * Ψ_G (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg W))
              (embedRegChartVec L hNf B₀ x_Λ))) := continuous_const.mul (hGb_c W)
      rw [hfun, boxProbExpect_sub (hΦ_c W) hprod_c hcG_c,
        boxProbExpect_const_mul (hΦ_c W) (hGb_c W) c, ← hEFG, ← hEG]
      ring
    have hF_sub : boxProbExpect (regBlockFibreDim L hNf B₀) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf B₀ (a_ker * β) β W_bg W Vc)
          (fun x_Λ ↦
            Ψ_F (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf B₀ W_bg W))
                (embedRegChartVec L hNf B₀ x_Λ)) - c) = EF - c := by
      rw [boxProbExpect_sub (hΦ_c W) (hFb_c W) continuous_const,
        boxProbExpect_const hlt (hΦ_c W), ← hEF]
    refine ⟨?_, ?_⟩
    · rw [hsplit]
      have h1 := abs_le.mp hcov
      have h2 := abs_le.mp hY
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [hF_sub]; exact hresp
  -- the passage to the one-rung integrals
  have hneg_box : ∀ (W : NonTreeOut4D Nc Nf hNf B₀ → G)
      (φ : (Fin (regBlockFibreDim L hNf B₀) → ℝ) → ℝ), Continuous φ →
      boxProbExpect (regBlockFibreDim L hNf B₀) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf B₀ (a_ker * β) β W_bg W Vc)
          (fun x_Λ ↦ -φ x_Λ) =
        -boxProbExpect (regBlockFibreDim L hNf B₀) (-r_sf) r_sf
          (regStapledChartNegLogDensity L hNf B₀ (a_ker * β) β W_bg W Vc) φ :=
    fun W φ hφ ↦ by
      have hfun : (fun x_Λ : Fin (regBlockFibreDim L hNf B₀) → ℝ ↦ -φ x_Λ) =
          fun x_Λ ↦ (-1 : ℝ) * φ x_Λ := by
        funext x_Λ; ring
      rw [hfun, boxProbExpect_const_mul (hΦ_c W) hφ (-1)]
      ring
  have hL1 := abs_regChartEvent_stepSetIntegral_le_of_boxMean_le L hNf B₀ Λ_buf
    (∅ : Finset (Site4D Nc)) W_bg K Vc (fun U_H ↦ (Ψ_F U_H - c) * Ψ_G U_H)
    (disjoint_regTwoBlockBuffer4D Nc B₀) hK_m hrsf_pos hr_lt_chart
    ((hΨF_c.sub continuous_const).mul hΨG_c)
    (BΘ := 2 * B_F * B_G) (fun U_H ↦ by
      rw [abs_mul]
      have h1 : |Ψ_F U_H - c| ≤ 2 * B_F := by
        have ha := abs_le.mp (hΨF_bd U_H)
        have hb := abs_le.mp hc_bd
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_mul h1 (hΨG_bd U_H) (abs_nonneg _) (by linarith))
    hM1_nn (Finset.disjoint_empty_right (B₀ ∪ Λ_buf))
    (fun g hg U ↦ by
      rw [hΨF_inv g hg U, hΨG_inv g hg U])
    (fun b hb V ↦ (abs_le.mp (hbox b hb V).1).2)
    (fun b hb V ↦ by
      have h := (abs_le.mp (hbox b hb V).1).1
      have hn := hneg_box (regGlueOut hNf B₀ Λ_buf b V)
        (fun x_Λ ↦
          (Ψ_F (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L
                (patchNonTree hNf B₀ W_bg (regGlueOut hNf B₀ Λ_buf b V)))
              (embedRegChartVec L hNf B₀ x_Λ)) - c) *
            Ψ_G (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L
                (patchNonTree hNf B₀ W_bg (regGlueOut hNf B₀ Λ_buf b V)))
              (embedRegChartVec L hNf B₀ x_Λ)))
        (((hFb_c _).sub continuous_const).mul (hGb_c _))
      exact (le_of_eq hn).trans (by linarith))
  have hL2 := abs_regChartEvent_stepSetIntegral_le_of_boxMean_le L hNf B₀ Λ_buf
    (∅ : Finset (Site4D Nc)) W_bg K Vc (fun U_H ↦ Ψ_F U_H - c)
    (disjoint_regTwoBlockBuffer4D Nc B₀) hK_m hrsf_pos hr_lt_chart
    (hΨF_c.sub continuous_const)
    (BΘ := 2 * B_F) (fun U_H ↦ by
      have ha := abs_le.mp (hΨF_bd U_H)
      have hb := abs_le.mp hc_bd
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    hε_nn (Finset.disjoint_empty_right (B₀ ∪ Λ_buf))
    (fun g hg U ↦ by
      rw [hΨF_inv g hg U])
    (fun b hb V ↦ (abs_le.mp (hbox b hb V).2).2)
    (fun b hb V ↦ by
      have h := (abs_le.mp (hbox b hb V).2).1
      have hn := hneg_box (regGlueOut hNf B₀ Λ_buf b V)
        (fun x_Λ ↦
          Ψ_F (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L
                (patchNonTree hNf B₀ W_bg (regGlueOut hNf B₀ Λ_buf b V)))
              (embedRegChartVec L hNf B₀ x_Λ)) - c)
        ((hFb_c _).sub continuous_const)
      exact (le_of_eq hn).trans (by linarith))
  rw [Finset.union_empty] at hL1 hL2
  -- the cutoff
  have hG₁_eq : (fun U' : Link4D Nf → G ↦
      (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator (fun _ ↦ (1 : ℝ)) U' *
        K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * (1 : ℝ)) = χ₀ := by
    funext U'
    have hbuf : bufferValuesOf hNf Λ_buf U' = fun u ↦ treeGaugeFixedNonTree hNf U' u.1 := rfl
    rw [hbuf]
    dsimp only [χ₀, cleanBallGroupCutoff4D, regBufferCleanLift4D, regBufferCleanCutoff4D,
      K, B₀, W_bg, Λ_buf]
    ring
  have hind_eq : ∀ θ : (Link4D Nf → G) → ℝ,
      (fun U' : Link4D Nf → G ↦
        (regNonTreeChartEvent4D L hNf B₀ W_bg r_sf).indicator θ U' *
          K.indicator (fun _ ↦ (1 : ℝ)) (bufferValuesOf hNf Λ_buf U') * (1 : ℝ)) =
      fun U' ↦ θ U' * χ₀ U' := by
    intro θ
    funext U'
    have hbuf : bufferValuesOf hNf Λ_buf U' = fun u ↦ treeGaugeFixedNonTree hNf U' u.1 := rfl
    rw [hbuf]
    dsimp only [χ₀, cleanBallGroupCutoff4D, regBufferCleanLift4D, regBufferCleanCutoff4D,
      K, B₀, W_bg, Λ_buf]
    by_cases hU : U' ∈ regNonTreeChartEvent4D L hNf B₀ W_bg r_sf
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]; ring
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU]; ring
  have hχ₀_b : ∀ U' : Link4D Nf → G, |χ₀ U'| ≤ 1 := fun U' ↦ by
    rw [abs_of_nonneg (hχ₀_r U').1]; exact (hχ₀_r U').2
  -- from the one-rung integral on the ball's slice to the mean over every larger slice
  have hpass : ∀ (θ : (Link4D Nf → G) → ℝ) (Bθ M : ℝ), Measurable θ →
      (∀ U', |θ U'| ≤ Bθ) → 0 ≤ M →
      (∀ V : Link4D Nf → G,
        |stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
            (fun U' ↦ θ U' * χ₀ U') Vc V| ≤
          M * stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
            χ₀ Vc V) →
      ∀ U : Link4D Nf → G,
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
          (fun U' ↦ θ U' * χ₀ U') Vc U| ≤ M := by
    intro θ Bθ M hθ_m hθ_b hM hmain U
    have hBθ : 0 ≤ Bθ := (abs_nonneg _).trans (hθ_b U)
    have hg_m : Measurable (fun U' : Link4D Nf → G ↦ θ U' * χ₀ U') := hθ_m.mul hχ₀_m
    have hg_b : ∀ U' : Link4D Nf → G, |θ U' * χ₀ U'| ≤ Bθ := fun U' ↦ by
      rw [abs_mul]
      exact (mul_le_mul (hθ_b U') (hχ₀_b U') (abs_nonneg _) hBθ).trans_eq (mul_one Bθ)
    have hS₁_pt : ∀ U_var : Link4D Nf → G,
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
          (fun U' ↦ θ U' * χ₀ U') Vc U_var| ≤ M := fun U_var ↦ by
      have hP_pos := stepSetPartition_pos G hs_c (a_ker * β) β S₁ Vc U_var
      have hgu_le_Pu : stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq
            (a_ker * β) β S₁ χ₀ Vc U_var ≤
          stepSetPartition G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
            Vc U_var := by
        rw [stepSetPartition_eq_stepSetIntegral]
        exact stepSetIntegral_mono G hs_c (a_ker * β) β S₁ hχ₀_m measurable_const
          hχ₀_b (B₂ := 1) (fun _ ↦ le_of_eq abs_one) (fun U' ↦ (hχ₀_r U').2) Vc U_var
      rw [stepSetCondExpect_eq_div, abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos]
      exact (hmain U_var).trans (mul_le_mul_of_nonneg_left hgu_le_Pu hM)
    rw [← stepSetCondExpect_tower G hs_c (a_ker * β) β S₁ S hS_sub hg_m hg_b Vc U]
    exact abs_stepSetCondExpect_le G hs_c (a_ker * β) β S
      (measurable_stepSetCondExpect G hs_c (a_ker * β) β S₁ hg_m Vc) hS₁_pt Vc U
  intro U
  refine ⟨?_, ?_⟩
  · have hmain1 : ∀ V : Link4D Nf → G,
        |stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
            (fun U' ↦ ((ΦF U' - c) * ΦG U') * χ₀ U') Vc V| ≤
          (C_box + ε₁ * B_G) *
            stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
              χ₀ Vc V := fun V ↦ by
      rw [← hind_eq (fun U' ↦ (ΦF U' - c) * ΦG U'), ← hG₁_eq]
      exact hL1 V
    exact hpass (fun U' ↦ (ΦF U' - c) * ΦG U') (2 * B_F * B_G) _
      ((hΦF_c.sub continuous_const).mul hΦG_c).measurable
      (fun U' ↦ by
        rw [abs_mul]
        have h1 : |ΦF U' - c| ≤ 2 * B_F := by
          have ha := abs_le.mp (hΨF_bd (fun e ↦ carrierOnto L (U' e)))
          have hb := abs_le.mp hc_bd
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        exact mul_le_mul h1 (hΨG_bd _) (abs_nonneg _) (by linarith))
      hM1_nn hmain1 U
  · have hmain2 : ∀ V : Link4D Nf → G,
        |stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
            (fun U' ↦ (ΦF U' - c) * χ₀ U') Vc V| ≤
          ε₁ *
            stepSetIntegral G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S₁
              χ₀ Vc V := fun V ↦ by
      rw [← hind_eq (fun U' ↦ ΦF U' - c), ← hG₁_eq]
      exact hL2 V
    exact hpass (fun U' ↦ ΦF U' - c) (2 * B_F) _
      (hΦF_c.sub continuous_const).measurable
      (fun U' ↦ by
        have ha := abs_le.mp (hΨF_bd (fun e ↦ carrierOnto L (U' e)))
        have hb := abs_le.mp hc_bd
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
      hε_nn hmain2 U

end

end Aperanton.OneRungMeanOfAProductOfACoreAndAnOuterPickupOnTheCleanBall4D
