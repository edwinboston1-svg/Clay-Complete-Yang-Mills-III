/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.MixedThirdCumulantAndSecondDifferenceOfAnOuterPickupOnTheCleanBall4D
import Aperanton.KernelForceVarianceAndTwoLinkEntryAtEveryCleanCoarseField4D
/-!
# The second difference in a coarse link of the mean of an outer pickup on the clean ball

Namespace
`Aperanton.SecondDifferenceInACoarseLinkOfTheMeanOfAnOuterPickupOnTheCleanBall4D`.

## What it binds

The chart density `regStapledChartNegLogDensity` of a block region, the block kernel
`stapledBlockKer` with its link kernels `stapledLinkKer` and link actions `stapledLinkAct`, the
pairing `trPair` with a matrix and the kernel force of a coarse link of root 1052 (its
Lipschitz constant in the fat-core chart coordinates, its two blocks, its bound), the force at
a value as the force at the unit of the turned matrix (root 1208), and the second difference of
the mean of an outer pickup under changes of the chart density by functions of the core
(root 1996).

## What it proves

* `stapledLinkAct_add_fun`, `stapledLinkAct_const_mul_fun`, `kernelForce_add`,
  `kernelForce_smul`: the link action is linear in its function, and the kernel force is linear
  in its matrix.
* `stapledLinkAct_matrixPlaq_sub_eq`: the link action of the plaquette function at two values
  `v'`, `v` of a coarse link differs by the kernel force, at the unit, of the matrix `v' - v`.
* `log_stapledLinkKer_sub_eq`: the logarithms of the link kernel at two values differ by the
  difference of the link actions.
* `regStapledChartNegLogDensity_change_at_link`: THE CHART DENSITY UNDER A CHANGE OF ONE COARSE
  LINK. If two coarse fields agree off the link `ℓ₀`, the chart densities of a region at the two
  fields differ by the difference of the link actions of `ℓ₀` at the two values, read on the
  chart field.
* `concentricBall_second_difference_in_coarseLink_outer_pickup_le`: THE SECOND DIFFERENCE IN A
  COARSE LINK. For every compact connected simple Lie group there is a radius `r_0 > 0` such
  that, on the chart of the ball of radius `j + (n + 1) + 1 + 1` around a coarse site `z₀` at an
  exterior that is clean at the coarse field `V`: if `V₊` and `V₋` agree with `V` off the link
  `(z₀, μ)`, with the matrices of the link `V₊ - V = t A₊`, `V₋ - V = t A₋` and
  `A₊ + A₋ = t A₂`, entry sums of `A₊`, `A₋` at most `e₁`, Frobenius norms at most `f₁`, `f₁`
  and `f₂`, then for a continuous pickup `Ψ_G` of the `j + 1` outermost shells that is
  `L_H`-Lipschitz in their chart coordinates and bounded by `a_G`, the box mean of `Ψ_G` under
  the chart density at `V₊` plus its box mean at `V₋` minus twice its box mean at `V` is at most
  `t² ((15 |a| f₂ + 4 (|a| e₁) (15 |a| f₁)) ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) L_H / κ
    + 12 a_G / R ^ 3`, with `a = a_ker β` the sharpness of the kernel, for `0 ≤ t`, `2 ≤ R` and
  `R t |a| e₁ ≤ 1/4`.

## How it is used

A move of the coarse link `(z₀, μ)` by `exp (t X)` and by `exp (-t X)` has
`A₊ = V (exp (t X) - 1) / t`, `A₋ = V (exp (-t X) - 1) / t` and
`A₂ = V (exp (t X) + exp (-t X) - 2) / t²`, with norms bounded in `t`. The statement is then
the second variation, in the coarse link, of the mean of a local term that sits `n + 1` shells
away: it is at most a constant times `chainSlopeConst κ ℓ_c 1 n`, which carries the factor
`√((ℓ_c² / (ℓ_c² + κ²)) ^ n)`, and the constant holds no size of the ball. Summed over the local
terms of a region with the series of root 1984 it bounds the second variation of the mean of an
extensive sum with no size of the region.

## Its strength

One exterior of the ball, clean at the coarse field `V` in the sense of roots 909 and 922; the
two moved coarse fields enter through their link matrices alone. The domain is the one of root
1195 with the core ball of radius one.
-/

set_option autoImplicit false

namespace Aperanton.SecondDifferenceInACoarseLinkOfTheMeanOfAnOuterPickupOnTheCleanBall4D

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
open Aperanton.BoxCovarianceOfACentrePickupAndAnOuterPickupDecaysThroughTheLayers4D
open Aperanton.CovarianceOfACorePickupAndAPickupOfAnOuterBlockOfLayersDecays4D
open Aperanton.HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D
open Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.BoxCovarianceOfACorePickupAndAnOuterPickupOnTheCleanBall4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.KernelForceVarianceAndTwoLinkEntryAtEveryCleanCoarseField4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.KillingCurvatureAndHalfTimeEntropy4D
open Aperanton.MixedThirdCumulantAndSecondDifferenceOfAnOuterPickupOnTheCleanBall4D

noncomputable section

/-! ## Section 1. The link action is linear in its function -/

/-- The link action is additive in its function. -/
theorem stapledLinkAct_add_fun {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    (s₁ s₂ : G → ℝ) (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkAct (fun g ↦ s₁ g + s₂ g) a U ℓ v =
      stapledLinkAct s₁ a U ℓ v + stapledLinkAct s₂ a U ℓ v := by
  rw [stapledLinkAct_def, stapledLinkAct_def, stapledLinkAct_def]
  simp only [Finset.sum_add_distrib]
  ring

/-- The link action is homogeneous in its function. -/
theorem stapledLinkAct_const_mul_fun {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    (c : ℝ) (s : G → ℝ) (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    stapledLinkAct (fun g ↦ c * s g) a U ℓ v = c * stapledLinkAct s a U ℓ v := by
  rw [stapledLinkAct_def, stapledLinkAct_def]
  simp only [← Finset.mul_sum]
  ring

/-- The kernel force is additive in its matrix. -/
theorem kernelForce_add {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    (A B : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (a : ℝ)
    (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (v : carrierRange L) :
    stapledLinkAct (trPair L (A + B)) a U ℓ v =
      stapledLinkAct (trPair L A) a U ℓ v + stapledLinkAct (trPair L B) a U ℓ v := by
  have e : trPair L (A + B) = fun g ↦ trPair L A g + trPair L B g :=
    funext fun g ↦ trPair_add (L := L) A B g
  rw [e, stapledLinkAct_add_fun]

/-- The kernel force is homogeneous in its matrix. -/
theorem kernelForce_smul {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    (r : ℝ) (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (a : ℝ)
    (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc) (v : carrierRange L) :
    stapledLinkAct (trPair L (r • A)) a U ℓ v = r * stapledLinkAct (trPair L A) a U ℓ v := by
  have e : trPair L (r • A) = fun g ↦ r * trPair L A g :=
    funext fun g ↦ trPair_smul (L := L) r A g
  rw [e, stapledLinkAct_const_mul_fun]

/-- **The link action of the plaquette function at two values of the coarse link** is the
    kernel force of the difference of the two matrices, at the unit. -/
theorem stapledLinkAct_matrixPlaq_sub_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → carrierRange L) (ℓ : Link4D Nc)
    (v v' : carrierRange L) :
    stapledLinkAct (matrixPlaq L) a U ℓ v' - stapledLinkAct (matrixPlaq L) a U ℓ v =
      stapledLinkAct (trPair L (v'.1.1 - v.1.1)) a U ℓ 1 := by
  have e : matrixPlaq L = trPair L 1 := funext fun g ↦ matrixPlaq_eq_trPair (L := L) g
  have hv : ∀ w : carrierRange L,
      stapledLinkAct (matrixPlaq L) a U ℓ w = stapledLinkAct (trPair L w.1.1) a U ℓ 1 :=
    fun w ↦ by
      rw [e, stapledLinkAct_trPair_value L 1 a U ℓ w, Matrix.mul_one]
  have hs : trPair L (v'.1.1 - v.1.1) =
      fun g ↦ trPair L v'.1.1 g + (-1) * trPair L v.1.1 g := funext fun g ↦ by
    rw [trPair_sub (L := L)]
    ring
  rw [hv v', hv v, hs, stapledLinkAct_add_fun, stapledLinkAct_const_mul_fun]
  ring

/-! ## Section 2. The chart density under a change of the coarse field at one link -/

/-- The logarithms of the link kernel at two values of the coarse link. -/
theorem log_stapledLinkKer_sub_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s) (a : ℝ) (U : Link4D Nf → G)
    (ℓ : Link4D Nc) (v v' : G) :
    Real.log (stapledLinkKer G s a U ℓ v') - Real.log (stapledLinkKer G s a U ℓ v) =
      stapledLinkAct s a U ℓ v' - stapledLinkAct s a U ℓ v := by
  have hN := stapledLinkNorm_pos G hs a U ℓ
  unfold stapledLinkKer
  rw [Real.log_div (Real.exp_pos _).ne' hN.ne', Real.log_div (Real.exp_pos _).ne' hN.ne',
    Real.log_exp, Real.log_exp]
  ring

/-- **The chart density under a change of the coarse field at one link.** If `V'` and `V`
    agree off the coarse link `ℓ₀`, the chart density of a region at `V'` is the chart density
    at `V` minus the difference of the link actions of `ℓ₀` at the two values. -/
theorem regStapledChartNegLogDensity_change_at_link
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (a β : ℝ)
    (W_bg_Λ : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    (V V' : Link4D Nc → G) (ℓ₀ : Link4D Nc) (hV : ∀ ℓ : Link4D Nc, ℓ ≠ ℓ₀ → V' ℓ = V ℓ)
    (x : Fin (regBlockFibreDim L hNf Λ) → ℝ) :
    regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V' x =
      regStapledChartNegLogDensity L hNf Λ a β W_bg_Λ W_out V x -
        (stapledLinkAct (matrixPlaq L) a
            (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
              (embedRegChartVec L hNf Λ x)) ℓ₀ (carrierOnto L (V' ℓ₀)) -
          stapledLinkAct (matrixPlaq L) a
            (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
              (embedRegChartVec L hNf Λ x)) ℓ₀ (carrierOnto L (V ℓ₀))) := by
  unfold regStapledChartNegLogDensity stapledChartNegLogDensity
  dsimp only
  set U := blockFibreGroupField L Nc Nf
    (nonTreeBgToGroupField L (patchNonTree hNf Λ W_bg_Λ W_out))
    (embedRegChartVec L hNf Λ x) with hU
  have hs := continuous_matrixPlaq L
  have hprod : ∀ W : Link4D Nc → G,
      Real.log (stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U
          (fun ℓ ↦ carrierOnto L (W ℓ))) =
        ∑ ℓ : Link4D Nc, Real.log (stapledLinkKer (carrierRange L) (matrixPlaq L) a U ℓ
          (carrierOnto L (W ℓ))) := fun W ↦ by
    unfold stapledBlockKer
    exact Real.log_prod fun ℓ _ ↦
      (stapledLinkKer_pos (carrierRange L) hs a U ℓ (carrierOnto L (W ℓ))).ne'
  have hlog : Real.log (stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L)
        a U (fun ℓ ↦ carrierOnto L (V' ℓ))) -
      Real.log (stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L)
        a U (fun ℓ ↦ carrierOnto L (V ℓ))) =
      stapledLinkAct (matrixPlaq L) a U ℓ₀ (carrierOnto L (V' ℓ₀)) -
        stapledLinkAct (matrixPlaq L) a U ℓ₀ (carrierOnto L (V ℓ₀)) := by
    rw [hprod V', hprod V, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single ℓ₀ (fun ℓ _ hℓ ↦ by rw [hV ℓ hℓ, sub_self])
        (fun h ↦ absurd (Finset.mem_univ ℓ₀) h)]
    exact log_stapledLinkKer_sub_eq (carrierRange L) hs a U ℓ₀ _ _
  linarith [hlog]

/-! ## Section 3. The second difference in a coarse link at the centre of the clean ball -/

/-- **The second difference, in the coarse link at the centre of the clean ball, of the mean
    of an outer pickup.** -/
theorem concentricBall_second_difference_in_coarseLink_outer_pickup_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ r_0 : ℝ, 0 < r_0 ∧
      r_0 < haarChartRadius (carrierRange L) (isClosed_carrierRange L) ∧
      r_0 ≤ 1 / 100 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) (j n : ℕ)
        {a_ker β r_sf r_plaq r_align L_H a_G R t e₁ f₁ f₂ : ℝ}
        (W_bg_Λ : NonTreeIn4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1)) → G)
        (W_out : NonTreeOut4D Nc Nf hNf
          (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1)) → G)
        (V Vp Vm : Link4D Nc → G)
        (Ap Am A₂ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
        (Ψ_G : (Link4D Nf → carrierRange L) → ℝ),
        0 < a_ker →
        a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2) →
        0 < β → 0 < r_sf → 0 ≤ r_plaq → 0 ≤ r_align →
        Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ r_0 →
        2 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf + r_plaq + r_align ≤
          sharpNonTreeCoercivityConst a_ker / (10 ^ 12 * (L.repDim : ℝ)) →
        2 * r_align + 15 * Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤
          cleanCollarPathRadius L →
        (∀ p : Plaquette4D Nf,
          fineBlock4D hNf p.1 ∈
            regCollarBlocks Nc 1
              (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1)) →
          frobNorm ((plaquetteHolonomy4D
            (nonTreeBgToGroupField L (patchNonTree hNf
              (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1)) W_bg_Λ W_out))
              p).1.1 - 1) ≤
            2 * r_plaq) →
        (∀ ℓ ∈ regActiveCoarseLinks Nc
            (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1)),
          ∀ η ∈ faceOffsets4D ℓ.2, ∀ σ : Equiv.Perm (Fin 4),
            frobNorm ((((stapledPathHolonomy
              (nonTreeBgToGroupField L (patchNonTree hNf
                (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1)) W_bg_Λ W_out))
                ℓ η σ)⁻¹ *
              carrierOnto L (V ℓ)).1.1) - 1) ≤ 2 * r_align) →
        Continuous Ψ_G → 0 ≤ L_H →
        (∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf,
            j + (n + 1) + 1 + 1 ≤ siteInfDist z₀ (fineBlock4D hNf e.1) + j →
            siteInfDist z₀ (fineBlock4D hNf e.1) ≤ j + (n + 1) + 1 + 1 →
            U₁ e = U₂ e) →
          Ψ_G U₁ = Ψ_G U₂) →
        (∀ U : Link4D Nf → carrierRange L, |Ψ_G U| ≤ a_G) →
        (∀ ℓ : Link4D Nc, ℓ ≠ ((z₀, μ) : Link4D Nc) → Vp ℓ = V ℓ) →
        (∀ ℓ : Link4D Nc, ℓ ≠ ((z₀, μ) : Link4D Nc) → Vm ℓ = V ℓ) →
        (carrierOnto L (Vp ((z₀, μ) : Link4D Nc))).1.1 -
            (carrierOnto L (V ((z₀, μ) : Link4D Nc))).1.1 = t • Ap →
        (carrierOnto L (Vm ((z₀, μ) : Link4D Nc))).1.1 -
            (carrierOnto L (V ((z₀, μ) : Link4D Nc))).1.1 = t • Am →
        Ap + Am = t • A₂ →
        entrySum Ap ≤ e₁ → entrySum Am ≤ e₁ →
        frobNorm Ap ≤ f₁ → frobNorm Am ≤ f₁ → frobNorm A₂ ≤ f₂ →
        0 ≤ t → 2 ≤ R → R * (t * (|a_ker * β| * e₁)) ≤ 1 / 4 →
        let M_tot := j + (n + 1) + 1 + 1
        let Λ_ann := concentricBlockAnnulus4D z₀ 0 M_tot
        let D := annulusShellDim4D L hNf z₀ 0 M_tot
        let D₁ := coalesceFatDim D (j + (n + 1)) 1
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let V_bg₀ := nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ (fun _ ↦ 1))
        (∀ x x' : Fin (flatDim D₁ j) → ℝ, (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_G (blockFibreGroupField L Nc Nf V_bg₀
                (embedOuterBlockVec L hNf z₀ j n 1 x)) -
              Ψ_G (blockFibreGroupField L Nc Nf V_bg₀
                (embedOuterBlockVec L hNf z₀ j n 1 x'))| ≤
            L_H * Real.sqrt (∑ i, (x i - x' i) ^ 2)) →
        let N_ch := regBlockFibreDim L hNf Λ_ann
        let fld : (Fin N_ch → ℝ) → Link4D Nf → carrierRange L := fun x_Λ ↦
          blockFibreGroupField L Nc Nf
            (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
            (embedRegChartVec L hNf Λ_ann x_Λ)
        |boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out Vp)
              (fun x ↦ Ψ_G (fld x)) +
            boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out Vm)
              (fun x ↦ Ψ_G (fld x)) -
            2 * boxProbExpect N_ch (-r_sf) r_sf
              (regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V)
              (fun x ↦ Ψ_G (fld x))| ≤
          t ^ 2 * (((15 * |a_ker * β| * f₂ +
                4 * (|a_ker * β| * e₁) * (15 * |a_ker * β| * f₁)) * ℓ_c *
              chainSlopeConst κ ℓ_c 1 n / κ) * L_H / κ) + 12 * a_G / R ^ 3 := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, hsd⟩ :=
    concentricFatBall_second_difference_outer_pickup_le L
  refine ⟨r₁, hr₁_pos, hr₁_lt, hr₁_100, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ j n a_ker β r_sf r_plaq r_align L_H a_G R t e₁ f₁ f₂
    W_bg_Λ W_out V Vp Vm Ap Am A₂ Ψ_G
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act
    hΨG_c hLH hΨG_loc haG hVp hVm hAp hAm hsumA hep hem hfp hfm hf₂ ht hR hRb
    M_tot Λ_ann D D₁ κ ℓ_c V_bg₀ hΨG_lip N_ch fld
  have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 :=
    (hrm_le.trans hr₁_100).trans (by norm_num)
  have ha0 : 0 ≤ 15 * |a_ker * β| := mul_nonneg (by norm_num) (abs_nonneg _)
  -- the kernel forces of the link `(z₀, μ)`: continuity, locality, bound, Lipschitz constant
  have hkf_c : ∀ A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      Continuous fun U : Link4D Nf → carrierRange L ↦
        stapledLinkAct (trPair L A) (a_ker * β) U ((z₀, μ) : Link4D Nc) 1 := fun A ↦
    continuous_stapledLinkAct_fineField (continuous_trPair L A) (a_ker * β)
      ((z₀, μ) : Link4D Nc) 1
  have hkf_loc : ∀ (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      {U₁ U₂ : Link4D Nf → carrierRange L},
      (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ 1 → U₁ e = U₂ e) →
      stapledLinkAct (trPair L A) (a_ker * β) U₁ ((z₀, μ) : Link4D Nc) 1 =
        stapledLinkAct (trPair L A) (a_ker * β) U₂ ((z₀, μ) : Link4D Nc) 1 :=
    fun A {U₁ U₂} hU ↦ stapledLinkAct_congr_of_twoBlocks hNf (trPair L A) (a_ker * β)
      ((z₀, μ) : Link4D Nc) (fun e he ↦ hU e (by
        rcases he with he | he
        · have he' : fineBlock4D hNf e.1 = z₀ := he
          rw [he', siteInfDist_self]
          omega
        · have he' : fineBlock4D hNf e.1 = shiftSite4D z₀ μ := he
          rw [he']
          exact siteInfDist_shiftSite4D_le_one z₀ μ)) 1
  have hkf_b : ∀ (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      (U : Link4D Nf → carrierRange L),
      |stapledLinkAct (trPair L A) (a_ker * β) U ((z₀, μ) : Link4D Nc) 1| ≤
        |a_ker * β| * entrySum A := fun A U ↦
    abs_stapledLinkAct_le (fun g ↦ abs_trPair_le L A g) (a_ker * β) U
      ((z₀, μ) : Link4D Nc) 1
  have hkf_lip : ∀ (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
      (y y' : Fin (D₁ (j + (n + 1) + 1)) → ℝ), (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      (∀ i, y' i ∈ Set.Icc (-r_sf) r_sf) →
      |stapledLinkAct (trPair L A) (a_ker * β)
            (blockFibreGroupField L Nc Nf V_bg₀
              (embedFatCoreVec L hNf z₀ (j + (n + 1)) 1 y)) ((z₀, μ) : Link4D Nc) 1 -
          stapledLinkAct (trPair L A) (a_ker * β)
            (blockFibreGroupField L Nc Nf V_bg₀
              (embedFatCoreVec L hNf z₀ (j + (n + 1)) 1 y')) ((z₀, μ) : Link4D Nc) 1| ≤
        (15 * |a_ker * β| * frobNorm A) * Real.sqrt (∑ i, (y i - y' i) ^ 2) :=
    fun A y y' hy hy' ↦ kernelForce_fatCore_chart_lipschitz L hNf z₀ μ (j + (n + 1)) A
      (a_ker * β) V_bg₀ hrsf_pos hr16 y y' hy hy'
  have hf₁0 : 0 ≤ f₁ := (frobNorm_nonneg Ap).trans hfp
  have hf₂0 : 0 ≤ f₂ := (frobNorm_nonneg A₂).trans hf₂
  -- the second difference under the three kernel forces (root 1996)
  have hres := hsd hNf z₀ j n 1 W_bg_Λ W_out V
    (fun U ↦ stapledLinkAct (trPair L Ap) (a_ker * β) U ((z₀, μ) : Link4D Nc) 1)
    (fun U ↦ stapledLinkAct (trPair L Am) (a_ker * β) U ((z₀, μ) : Link4D Nc) 1)
    (fun U ↦ stapledLinkAct (trPair L A₂) (a_ker * β) U ((z₀, μ) : Link4D Nc) 1) Ψ_G
    ha_pos ha_max hβ hrsf_pos hrplaq hralign hrm_le hr_cap hcollar_cap hplaq_col halign_act
    (hkf_c Ap) (hkf_c Am) (hkf_c A₂) hΨG_c
    (L₁ := 15 * |a_ker * β| * f₁) (L₂ := 15 * |a_ker * β| * f₂)
    (b := |a_ker * β| * e₁) (a_G := a_G) (R := R) (t := t)
    (mul_nonneg ha0 hf₁0) (mul_nonneg ha0 hf₂0) hLH
    (hkf_loc Ap) (hkf_loc Am) (hkf_loc A₂) hΨG_loc
    (fun U ↦ (hkf_b Ap U).trans (mul_le_mul_of_nonneg_left hep (abs_nonneg _)))
    (fun U ↦ (hkf_b Am U).trans (mul_le_mul_of_nonneg_left hem (abs_nonneg _)))
    haG
    (fun U ↦ by rw [← kernelForce_add, hsumA, kernelForce_smul])
    ht hR hRb
    (fun y y' hy hy' ↦ (hkf_lip Ap y y' hy hy').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfp ha0) (Real.sqrt_nonneg _)))
    (fun y y' hy hy' ↦ (hkf_lip Am y y' hy hy').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfm ha0) (Real.sqrt_nonneg _)))
    (fun y y' hy hy' ↦ (hkf_lip A₂ y y' hy hy').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf₂ ha0) (Real.sqrt_nonneg _)))
    hΨG_lip
  -- the chart densities at the two moved coarse fields
  have hchart : ∀ (V' : Link4D Nc → G) (A' : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
      (∀ ℓ : Link4D Nc, ℓ ≠ ((z₀, μ) : Link4D Nc) → V' ℓ = V ℓ) →
      (carrierOnto L (V' ((z₀, μ) : Link4D Nc))).1.1 -
          (carrierOnto L (V ((z₀, μ) : Link4D Nc))).1.1 = t • A' →
      regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V' =
        fun x ↦ regStapledChartNegLogDensity L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out V x -
          t * stapledLinkAct (trPair L A') (a_ker * β)
            (blockFibreGroupField L Nc Nf
              (nonTreeBgToGroupField L (patchNonTree hNf Λ_ann W_bg_Λ W_out))
              (embedRegChartVec L hNf Λ_ann x)) ((z₀, μ) : Link4D Nc) 1 := by
    intro V' A' hV' hA'
    funext x
    rw [regStapledChartNegLogDensity_change_at_link L hNf Λ_ann (a_ker * β) β W_bg_Λ W_out
        V V' ((z₀, μ) : Link4D Nc) hV' x,
      stapledLinkAct_matrixPlaq_sub_eq, hA', kernelForce_smul]
  rw [hchart Vp Ap hVp hAp, hchart Vm Am hVm hAm]
  exact hres

end

end Aperanton.SecondDifferenceInACoarseLinkOfTheMeanOfAnOuterPickupOnTheCleanBall4D
