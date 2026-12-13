/-
  Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D
  The one-rung mean of the whole lattice is the fibre mean; the off-diagonal entry of the
  Hessian kernel of the integrated slice is minus a one-rung covariance of two kernel forces;
  hence the Hessian kernel decays across K stride groups.
-/
import Aperanton.OneRungStrideGroupShieldForATwoBlockPickup4D
import Aperanton.HessianKernelOfTheIntegratedSliceOnProfilesOfOneDirection4D

set_option linter.style.header false

/-!
# The Hessian kernel of the integrated slice decays across stride groups

* `HKD0` (`stepSetIntegral_true_eq`, `stepSetCondExpect_true_eq_softFibreMean`). The one-rung
  mean over ALL fine links is the fibre mean of Wilson's measure weighted by the block kernel.
* `HKD1` (`softFibreMean_matrixRange_eq_oneRung`). The fibre mean on the matrix range at the
  unit coarse field is the one-rung mean on the group of the function read through the map
  onto the range.
* `HKD2` (`hessKernel_offDiag_eq_oneRung`). The entry of root 1050's Hessian kernel at two
  different coarse links is minus the one-rung covariance of their two kernel forces.
* `HKD3` (`hessKernel_strideGroups_decay`). THE DECAY OF THE HESSIAN KERNEL: for a coarse link
  `(z₀, μ)` and a coarse link `e'` whose two blocks lie off a slice that holds the ball of
  `(z₀, μ)` and `K` stride groups around it, the entry of the Hessian kernel is at most
  `2 (2 ε₁ + 4 B (4 exp δ_max (exp δ_max − 1) + ((1 + 2 exp δ_max) p_rough)^(K + 1))) B`,
  `B = |a_ker β| entrySum X`, `ε₁ = 15 |a_ker β| ‖X‖ chainSlopeConst κ ℓ_c lam mc / κ`, FROM the
  bound `δ_max` of the groups' chart slopes and the smallness of the rough weight, on every
  compact connected simple Lie group, every doubled torus, along every tangent vector `X`.
-/

set_option autoImplicit false

namespace Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D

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

noncomputable section

/-! ## Section 0 (`HKD0`). The one-rung mean of the whole lattice is the fibre mean -/

/-- **`HKD0` (`stepSetIntegral_true_eq`).** The one-rung integral over all the fine links is
    the integral over the fine configurations. -/
theorem stepSetIntegral_true_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (h : (Link4D Nf → G) → ℝ) (Vc : Link4D Nc → G)
    (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (fun _ ↦ True) h Vc U =
      ∫ U' : Link4D Nf → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc *
        wilsonBoltzmann4D s β U' * h U' ∂(linkHaar4D G Nf) := by
  let e : Subtype (fun _ : Link4D Nf ↦ True) ≃ Link4D Nf :=
    Equiv.subtypeUnivEquiv (fun _ ↦ trivial)
  have hmp := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Link4D Nf ↦ probHaar G) e
  have hpatch : ∀ u : Subtype (fun _ : Link4D Nf ↦ True) → G,
      patchLinks (fun _ : Link4D Nf ↦ True) u U =
        MeasurableEquiv.piCongrLeft (fun _ : Link4D Nf ↦ G) e u := fun u ↦ by
    funext ℓ
    rw [patchLinks_of_pos (fun _ : Link4D Nf ↦ True) u U trivial]
    change u ⟨ℓ, trivial⟩ =
      Equiv.piCongrLeft (fun _ : Link4D Nf ↦ G) e u (e ⟨ℓ, trivial⟩)
    rw [Equiv.piCongrLeft_apply_apply]
  unfold stepSetIntegral linkHaar4D
  rw [← hmp.integral_comp' (fun U' : Link4D Nf → G ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc * wilsonBoltzmann4D s β U' * h U')]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [hpatch u]

/-- **`HKD0` (`stepSetCondExpect_true_eq_softFibreMean`).** THE ONE-RUNG MEAN OF THE WHOLE
    LATTICE IS THE FIBRE MEAN. -/
theorem stepSetCondExpect_true_eq_softFibreMean (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (h : (Link4D Nf → G) → ℝ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (fun _ ↦ True) h Vc U =
      softFibreMean G s β
        (fun U' ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc) h := by
  have hZ : wilsonPartition4D G s β Nf ≠ 0 := (wilsonPartition4D_pos G hs β Nf).ne'
  have hA : (∫ U' : Link4D Nf → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc *
        wilsonBoltzmann4D s β U' * h U' ∂(linkHaar4D G Nf)) =
      ∫ U' : Link4D Nf → G, wilsonBoltzmann4D s β U' *
        (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc * h U') ∂(linkHaar4D G Nf) :=
    integral_congr_ae (Eventually.of_forall fun U' ↦ by ring)
  have hB : (∫ U' : Link4D Nf → G, stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc *
        wilsonBoltzmann4D s β U' * (1 : ℝ) ∂(linkHaar4D G Nf)) =
      ∫ U' : Link4D Nf → G, wilsonBoltzmann4D s β U' *
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc ∂(linkHaar4D G Nf) :=
    integral_congr_ae (Eventually.of_forall fun U' ↦ by ring)
  rw [stepSetCondExpect_eq_div, stepSetPartition_eq_stepSetIntegral, stepSetIntegral_true_eq,
    stepSetIntegral_true_eq, hA, hB]
  unfold softFibreMean ymExpect4D
  field_simp

/-! ## Section 1 (`HKD1`). The fibre mean on the matrix range -/

/-- **`HKD1` (`softFibreMean_matrixRange_eq_oneRung`).** The fibre mean on the matrix range at
    the unit coarse field is the one-rung mean on the group, over all the fine links, of the
    function read through the map onto the range. -/
theorem softFibreMean_matrixRange_eq_oneRung {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (a β : ℝ)
    {F : (Link4D Nf → carrierRange L) → ℝ} (hF : Continuous F) (U : Link4D Nf → G) :
    softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          U_H (fun _ ↦ 1)) F =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β (fun _ ↦ True)
        (fun U' ↦ F (fun ℓ ↦ carrierOnto L (U' ℓ))) (fun _ ↦ 1) U := by
  have hker : ∀ U' : Link4D Nf → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U' (fun _ ↦ 1) =
        stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          (fun ℓ ↦ carrierOnto L (U' ℓ)) (fun _ ↦ 1) := fun U' ↦ by
    rw [stapledBlockKer_carrierOnto_eq L a U' (fun _ ↦ 1)]
    have hV : (fun _ : Link4D Nc ↦ carrierOnto L (1 : G)) = fun _ ↦ 1 := by
      funext ℓ
      exact map_one _
    rw [hV]
  have hκc : Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_H
        (fun _ ↦ 1)) :=
    continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc)
      (continuous_matrixPlaq L) a _
  have hprod : Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_H
        (fun _ ↦ 1) * F U_H) := hκc.mul hF
  rw [stepSetCondExpect_true_eq_softFibreMean G L.carrier.continuous_wilsonPlaq a β _ _ U]
  unfold softFibreMean
  dsimp only
  rw [← ymExpect4D_carrierOnto L (N := Nf) β hprod,
    ← ymExpect4D_carrierOnto L (N := Nf) β hκc]
  simp only [hker]

/-! ## Section 2 (`HKD2`). The Hessian kernel off the diagonal is a one-rung covariance -/

/-- **`HKD2` (`hessKernel_offDiag_eq_oneRung`).** The entry of the Hessian kernel of the
    integrated slice at two different coarse links is minus the covariance of their two kernel
    forces under the one-rung mean of the whole lattice at the unit coarse field. -/
theorem hessKernel_offDiag_eq_oneRung {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (a β : ℝ)
    (X : rangeTangent L) (e e' : Link4D Nc) (hne : e' ≠ e) (U : Link4D Nf → G) :
    hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X) e e' =
      -(stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β (fun _ ↦ True)
            (fun U' ↦
              stapledLinkAct (trPair L (X.1 * 1)) a (fun ℓ ↦ carrierOnto L (U' ℓ)) e 1 *
                stapledLinkAct (trPair L (X.1 * 1)) a (fun ℓ ↦ carrierOnto L (U' ℓ)) e' 1)
            (fun _ ↦ 1) U -
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β (fun _ ↦ True)
              (fun U' ↦
                stapledLinkAct (trPair L (X.1 * 1)) a (fun ℓ ↦ carrierOnto L (U' ℓ)) e 1)
              (fun _ ↦ 1) U *
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β (fun _ ↦ True)
              (fun U' ↦
                stapledLinkAct (trPair L (X.1 * 1)) a (fun ℓ ↦ carrierOnto L (U' ℓ)) e' 1)
              (fun _ ↦ 1) U) := by
  have hs1 : (simpleGroupOneParamRegular L X).s₁ = trPair L (X.1 * 1) := rfl
  have h0 : (if e' = e then (1 : ℝ) else 0) = 0 := by simp [hne]
  have hc : ∀ ℓ : Link4D Nc, Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledLinkAct (trPair L (X.1 * 1)) a U_H ℓ 1) := fun ℓ ↦
    continuous_stapledLinkAct_fineField (continuous_trPair L (X.1 * 1)) a ℓ 1
  have hcc : Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledLinkAct (trPair L (X.1 * 1)) a U_H e 1 *
        stapledLinkAct (trPair L (X.1 * 1)) a U_H e' 1) := (hc e).mul (hc e')
  rw [hessKernel_eq, hs1, h0, zero_mul, sub_zero,
    softFibreMean_matrixRange_eq_oneRung L a β hcc U,
    softFibreMean_matrixRange_eq_oneRung L a β (hc e) U,
    softFibreMean_matrixRange_eq_oneRung L a β (hc e') U]

/-! ## Section 3 (`HKD3`). The decay of the Hessian kernel across K stride groups -/

/-- **`HKD3` (`hessKernel_strideGroups_decay`).** THE DECAY OF THE HESSIAN KERNEL OF THE
    INTEGRATED SLICE ACROSS `K` STRIDE GROUPS, at the unit coarse field, along every tangent
    vector of the matrix range. -/
theorem hessKernel_strideGroups_decay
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
        {β : ℝ} (_hβ : β_c ≤ β)
        (X : rangeTangent L) {δ_max : ℝ}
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
        (e' : Link4D Nc)
        (_he'_off : ∀ ℓ' : Link4D Nf,
          (fineBlock4D hNf ℓ'.1 = e'.1 ∨ fineBlock4D hNf ℓ'.1 = shiftSite4D e'.1 e'.2) →
          ¬ S ℓ')
        (_hne : e' ≠ ((z₀, μ) : Link4D Nc)),
        let D_0 := annulusShellDim4D L hNf z₀ 0 ((mc + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := (15 * |a_ker * β| * frobNorm (X.1 * 1)) * chainSlopeConst κ ℓ_c lam₀ mc / κ
        let p_rough := g * Real.exp (-(c_gain * β / 4))
        let B := |a_ker * β| * entrySum (X.1 * 1)
        |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
            ((z₀, μ) : Link4D Nc) e'| ≤
          2 * (2 * ε₁ + 4 * B * (4 * Real.exp δ_max * (Real.exp δ_max - 1) +
            ((1 + 2 * Real.exp δ_max) * p_rough) ^ (K + 1))) * B := by
  obtain ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, h7, h8,
      hkf⟩ := kernelForce_strideGroups_cov_decay_all_outsides L ha_pos ha_max
  refine ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ mc idx h0 hstep K g hg₀ hg S _ hS_nest hS₀ hS β hβ X δ_max
    hδ_max hδ_le hθ_half e' he'_off hne D_0 κ ℓ_c lam₀ ε₁ p_rough B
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
  have hdec := hkf hNf z₀ μ mc h0 hstep K hg₀ hg S hS_nest hS₀ hS (fun _ ↦ 1)
    (T_c := 0) le_rfl h7.le (fun P_c _ ↦ hplaq P_c) (fun _ _ P_c _ ↦ hplaq P_c) hβ
    (X.1 * 1) (a_ker * β) hδ_max hδ_le hθ_half (fun _ ↦ True) (fun _ _ ↦ trivial)
    (fun U' ↦
      stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) (fun ℓ ↦ carrierOnto L (U' ℓ)) e' 1)
    (B' := |a_ker * β| * entrySum (X.1 * 1)) hΦc.measurable
    (fun U' ↦ abs_stapledLinkAct_le (fun g' ↦ abs_trPair_le L (X.1 * 1) g') (a_ker * β) _ e' 1)
    (fun U' u ↦ stapledLinkAct_congr_of_twoBlocks hNf (trPair L (X.1 * 1)) (a_ker * β) e'
      (fun ℓ' hℓ' ↦ by
        rw [patchLinks_of_neg S u U' (he'_off ℓ' hℓ')]) 1)
    (fun _ ↦ 1)
  rw [hessKernel_offDiag_eq_oneRung L (a_ker * β) β X ((z₀, μ) : Link4D Nc) e' hne
    (fun _ ↦ 1), abs_neg]
  exact hdec

end

end Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D
