/-
  Aperanton.OneRungCovarianceOfACoreAndAnOuterPickupAtEveryOutsideWithPockets4D
  The covariance, under the one-rung mean over a slice, of a pickup of the core ball with a
  pickup of a block of outer shells of a larger ball, at every outside of the slice and at
  every coarse field with small plaquettes near the ball: the bound of the clean ball plus the
  weight of the configurations whose ball is not clean.
-/
import Aperanton.OneRungMeanOfAProductOfACoreAndAnOuterPickupOnTheCleanBall4D

set_option linter.style.header false

/-!
# The one-rung covariance of a core pickup and an outer pickup at every outside, with pockets

## What it binds

The one-rung conditional mean over a slice (`stepSetCondExpect`), the clean-ball cutoff
(`cleanBallGroupCutoff4D`), the product on the clean ball of
`OneRungMeanOfAProductOfACoreAndAnOuterPickupOnTheCleanBall4D`, and the weight of the stride
groups at every outside (`strideGroups_jointRough_allOutsides_freeOfSlice_le_pow`).

## What it proves

* `stepSetCondExpect_sub_const`, `stepSetCondExpect_centred_mul`: the one-rung mean of `F - c`
  and of `(F - c) H`.
* `abs_stepSetCondExpect_sub_cutoff_le`: THE POCKET SPLIT. For a bounded measurable `θ`,
  `|θ| ≤ B`, and a measurable cutoff `χ` with values in `[0, 1]`, the one-rung means of `θ` and
  of `θ χ` differ by at most `B` times the one-rung mean of `1 - χ`.
* `oneRung_cleanBallCutoff_complement_le`: THE POCKETS OF A BALL AT EVERY OUTSIDE. For radii of
  the chart box and of the clean buffer there are `D₀`, `c_gain`, `T_c_max`, `β_c` such that on
  every doubled torus, for a slice that holds the ball of radius `m + 1 + D₀ + 4` around `z₀`,
  a coarse field with plaquette deficits at most `T_c ≤ T_c_max` four cells further and
  `β ≥ β_c`: the slice holds the ball of radius `m + 2` with its buffer, and the one-rung mean
  of one minus the clean-ball cutoff is at most `(2 (m + 1) + 9)⁴ exp(-c_gain β / 4)` at every
  outside.
* `oneRung_core_outerBlock_covariance_all_outsides`: THE COVARIANCE AT EVERY OUTSIDE. For a
  pickup `Ψ_F` of the core ball of radius one and a pickup `Ψ_G` of the `j + 1` outermost
  shells of the ball of radius `j + (n + 1) + 1 + 1`, under the same hypotheses on the slice,
  the coarse field and `β`: the covariance of the two under the one-rung mean is at most
  `(L_F ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) L_H / κ + 2 ε₁ B_G + 4 B_F B_G P`, with
  `ε₁ = L_F chainSlopeConst κ ℓ_c lam (j + (n + 1)) / κ` and
  `P = (2 (j + (n + 1) + 1) + 9)⁴ exp(-c_gain β / 4)`, at every outside.

## How it meets the other roots

With the number `c` of the clean ball, the covariance of `Φ_F` and `Φ_G` is the mean of
`(Φ_F - c) Φ_G` minus the mean of `Φ_F - c` times the mean of `Φ_G`. Each of the two centred
means is its part against the clean-ball cutoff, which root 1196 bounds, plus its part against
one minus the cutoff, which is at most the supremum of the function times the pocket weight.
The first term of the bound is of the order of the product of the two chart Lipschitz constants
over the modulus of the chart density and falls with the `n + 1` shells between the outer block
and the core; the two others carry the product of a supremum with a slope through the whole
cushion, and the product of the two suprema with the pocket weight. Roots 1051 and 1057 bound
the covariance of a core pickup with an observable off the ball by the last two kinds of term
alone. The pocket bound of a ball is the case of no stride group of the joint weight of the
stride groups; root 1190 uses it inside one proof, and here it is a statement.

## Its strength

The bound holds at every fine configuration outside the slice. The first term has no factor of
the suprema; the other two do. The statement is for one coarse field with small plaquette
deficits near the ball.

## The domain of the theorems

`L` a compact connected simple Lie group with its carrier, `Nf = 2 Nc`, `β ≥ β_c`,
`0 < a_ker ≤ 1 / (10¹⁷ d²)`, continuous bounded pickups that are unchanged by the gauge moves
trivial on the coarse sites.
-/

set_option autoImplicit false

namespace Aperanton.OneRungCovarianceOfACoreAndAnOuterPickupAtEveryOutsideWithPockets4D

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
open Aperanton.OneRungMeanOfAProductOfACoreAndAnOuterPickupOnTheCleanBall4D

open private card_regCollar3_ball_le_oswp3 blockFibreLieDim_pos_oswp3
  from Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

noncomputable section

/-! ## Section 0 (`CVP0`). The one-rung mean of a centred function, and the pocket split -/

/-- **`CVP0` (`stepSetCondExpect_sub_const`).** The one-rung mean of `F - c` is the mean of `F`
    minus `c`. -/
theorem stepSetCondExpect_sub_const (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {F : (Link4D Nf → G) → ℝ} (hF : Measurable F) {B : ℝ} (hb : ∀ U, |F U| ≤ B) (c : ℝ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ F U' - c) Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S F Vc U - c := by
  have hfun : (fun U' : Link4D Nf → G ↦ F U' - c) = fun U' ↦ F U' + -c := by
    funext U'; ring
  rw [hfun, stepSetCondExpect_add G hs a β S (h₂ := fun _ ↦ -c) hF measurable_const hb
      (B₂ := |c|) (fun _ ↦ le_of_eq (abs_neg c)) Vc U,
    stepSetCondExpect_const G hs a β S (-c) Vc U]
  ring

/-- **`CVP0` (`stepSetCondExpect_centred_mul`).** The one-rung mean of `(F - c) H` is the mean
    of `F H` minus `c` times the mean of `H`. -/
theorem stepSetCondExpect_centred_mul (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {F H : (Link4D Nf → G) → ℝ} (hF : Measurable F) (hH : Measurable H) {BF BH : ℝ}
    (hFb : ∀ U, |F U| ≤ BF) (hHb : ∀ U, |H U| ≤ BH) (c : ℝ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ (F U' - c) * H U') Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ F U' * H U') Vc U -
        c * stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S H Vc U := by
  have hBF : 0 ≤ BF := (abs_nonneg _).trans (hFb U)
  have hfun : (fun U' : Link4D Nf → G ↦ (F U' - c) * H U') =
      fun U' ↦ F U' * H U' + -c * H U' := by
    funext U'; ring
  have hFH_m : Measurable (fun U' : Link4D Nf → G ↦ F U' * H U') := hF.mul hH
  have hcH_m : Measurable (fun U' : Link4D Nf → G ↦ -c * H U') := hH.const_mul (-c)
  have hFH_b : ∀ U' : Link4D Nf → G, |F U' * H U'| ≤ BF * BH := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hFb U') (hHb U') (abs_nonneg _) hBF
  have hcH_b : ∀ U' : Link4D Nf → G, |-c * H U'| ≤ |c| * BH := fun U' ↦ by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (hHb U') (abs_nonneg _)
  rw [hfun, stepSetCondExpect_add G hs a β S hFH_m hcH_m hFH_b hcH_b Vc U,
    stepSetCondExpect_const_mul G s a β S (-c) H Vc U]
  ring

/-- **`CVP0` (`abs_stepSetCondExpect_sub_cutoff_le`).** THE POCKET SPLIT. For a bounded
    measurable `θ`, `|θ| ≤ B`, and a measurable cutoff `χ` with values in `[0, 1]`, the
    one-rung means of `θ` and of `θ χ` differ by at most `B` times the one-rung mean of
    `1 - χ`. -/
theorem abs_stepSetCondExpect_sub_cutoff_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {θ χ : (Link4D Nf → G) → ℝ} (hθ : Measurable θ) (hχ : Measurable χ) {B : ℝ}
    (hθb : ∀ U, |θ U| ≤ B) (hχr : ∀ U, 0 ≤ χ U ∧ χ U ≤ 1)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S θ Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ θ U' * χ U') Vc U| ≤
      B * stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ 1 - χ U') Vc U := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hθb U)
  have h1m_m : Measurable (fun U' : Link4D Nf → G ↦ 1 - χ U') := measurable_const.sub hχ
  have h1m_r : ∀ U' : Link4D Nf → G, 0 ≤ 1 - χ U' ∧ 1 - χ U' ≤ 1 := fun U' ↦
    ⟨sub_nonneg.mpr (hχr U').2, sub_le_self 1 (hχr U').1⟩
  have hcl_m : Measurable (fun U' : Link4D Nf → G ↦ θ U' * χ U') := hθ.mul hχ
  have hro_m : Measurable (fun U' : Link4D Nf → G ↦ θ U' * (1 - χ U')) := hθ.mul h1m_m
  have hcl_b : ∀ U' : Link4D Nf → G, |θ U' * χ U'| ≤ B := fun U' ↦ by
    rw [abs_mul, abs_of_nonneg (hχr U').1]
    exact (mul_le_mul (hθb U') (hχr U').2 (hχr U').1 hB).trans_eq (mul_one B)
  have hro_b : ∀ U' : Link4D Nf → G, |θ U' * (1 - χ U')| ≤ B := fun U' ↦ by
    rw [abs_mul, abs_of_nonneg (h1m_r U').1]
    exact (mul_le_mul (hθb U') (h1m_r U').2 (h1m_r U').1 hB).trans_eq (mul_one B)
  have hfun : θ = fun U' ↦ θ U' * χ U' + θ U' * (1 - χ U') := by
    funext U'; ring
  have hsplit : stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S θ Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ θ U' * χ U') Vc U +
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
          (fun U' ↦ θ U' * (1 - χ U')) Vc U :=
    (congrArg (fun f ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U) hfun).trans
      (stepSetCondExpect_add G hs a β S hcl_m hro_m hcl_b hro_b Vc U)
  have hw_b : ∀ U' : Link4D Nf → G, |B * (1 - χ U')| ≤ B := fun U' ↦ by
    rw [abs_mul, abs_of_nonneg hB, abs_of_nonneg (h1m_r U').1]
    exact (mul_le_mul_of_nonneg_left (h1m_r U').2 hB).trans_eq (mul_one B)
  have hro : |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        (fun U' ↦ θ U' * (1 - χ U')) Vc U| ≤
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ B * (1 - χ U')) Vc U :=
    abs_stepSetCondExpect_le_of_abs_le G hs a β S hro_m (h1m_m.const_mul B) hro_b hw_b
      (fun U' ↦ by
        rw [abs_mul, abs_of_nonneg (h1m_r U').1]
        exact mul_le_mul_of_nonneg_right (hθb U') (h1m_r U').1) Vc U
  rw [stepSetCondExpect_const_mul G s a β S B (fun U' ↦ 1 - χ U') Vc U] at hro
  rw [hsplit, add_sub_cancel_left]
  exact hro

/-! ## Section 1 (`CVP1`). The pockets of a ball at every outside -/

/-- **`CVP1` (`oneRung_cleanBallCutoff_complement_le`).** THE POCKETS OF A BALL AT EVERY
    OUTSIDE. For radii of the chart box and of the clean buffer there are `D₀`, `c_gain`,
    `T_c_max`, `β_c` such that on every doubled torus, for a slice that holds the ball of
    radius `m + 1 + D₀ + 4`, a coarse field with small plaquette deficits four cells further
    and `β ≥ β_c`: the slice holds the ball of radius `m + 2` with its buffer, and the
    one-rung mean of one minus the clean-ball cutoff is at most
    `(2 (m + 1) + 9)⁴ exp(-c_gain β / 4)` at every outside. -/
theorem oneRung_cleanBallCutoff_complement_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2))
    {r_sf r_plaq r_align : ℝ} (hrsf_pos : 0 < r_sf)
    (hrm_lt : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf <
      haarChartRadius (carrierRange L) (isClosed_carrierRange L))
    (hrplaq_pos : 0 < r_plaq) (hralign_pos : 0 < r_align) :
    ∃ (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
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
        {β : ℝ} (_hβ : β_c ≤ β),
        (∀ e : Link4D Nf,
          regNonTreeLinkSet hNf
            (concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1) ∪
              regTwoBlockBuffer4D Nc (concentricBlockAnnulus4D z₀ 0 ((m + 1) + 1))) e →
          S e) ∧
        ∀ U : Link4D Nf → G,
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
              (fun U' ↦ 1 - cleanBallGroupCutoff4D L hNf z₀ (m + 1) Vc r_sf r_plaq r_align U')
              Vc U ≤
            ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)) := by
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, hjrw⟩ :=
    strideGroups_jointRough_allOutsides_freeOfSlice_le_pow L ha_pos ha_max
      hrsf_pos hrm_lt hrplaq_pos hralign_pos
  refine ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, ?_⟩
  intro Nc Nf _ _ hNf z₀ m S _ hS_ball Vc T_c hTc_nn hTc_le hVc β hβ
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
  refine ⟨hS_buf, ?_⟩
  let χ₀ := cleanBallGroupCutoff4D L hNf z₀ (m + 1) Vc r_sf r_plaq r_align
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
  exact hrough_at

/-! ## Section 2 (`CVP2`). The covariance at every outside -/

/-- **`CVP2` (`oneRung_core_outerBlock_covariance_all_outsides`).** THE COVARIANCE OF A CORE
    PICKUP AND AN OUTER PICKUP AT EVERY OUTSIDE, WITH POCKETS. On every doubled torus, for a
    slice that holds the ball of radius `j + (n + 1) + 1 + D₀ + 4`, a coarse field with small
    plaquette deficits four cells further and `β ≥ β_c`: the covariance, under the one-rung
    mean, of a pickup of the core ball of radius one with a pickup of the `j + 1` outermost
    shells of the ball of radius `j + (n + 1) + 1 + 1` is at most
    `(L_F ℓ_c chainSlopeConst κ ℓ_c 1 n / κ) L_H / κ + 2 ε₁ B_G + 4 B_F B_G P` at EVERY
    outside. -/
theorem oneRung_core_outerBlock_covariance_all_outsides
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
        (z₀ : Site4D Nc) (j n : ℕ)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_ball : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈ concentricBlockBall4D z₀ ((j + (n + 1) + 1) + (D₀ + 4)) →
          S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ concentricBlockBall4D z₀ ((j + (n + 1) + 1) + (D₀ + 4) + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (Ψ_F Ψ_G : (Link4D Nf → carrierRange L) → ℝ) {B_F B_G L_F L_H : ℝ}
        (_hΨF_c : Continuous Ψ_F) (_hΨG_c : Continuous Ψ_G)
        (_hLF : 0 ≤ L_F) (_hLH : 0 ≤ L_H)
        (_hΨF_bd : ∀ U_H : Link4D Nf → carrierRange L, |Ψ_F U_H| ≤ B_F)
        (_hΨG_bd : ∀ U_H : Link4D Nf → carrierRange L, |Ψ_G U_H| ≤ B_G)
        (_hΨF_loc : ∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf, siteInfDist z₀ (fineBlock4D hNf e.1) ≤ 1 → U₁ e = U₂ e) →
          Ψ_F U₁ = Ψ_F U₂)
        (_hΨG_loc : ∀ {U₁ U₂ : Link4D Nf → carrierRange L},
          (∀ e : Link4D Nf,
            j + (n + 1) + 1 + 1 ≤ siteInfDist z₀ (fineBlock4D hNf e.1) + j →
            siteInfDist z₀ (fineBlock4D hNf e.1) ≤ j + (n + 1) + 1 + 1 →
            U₁ e = U₂ e) →
          Ψ_G U₁ = Ψ_G U₂)
        (_hΨF_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U' : Link4D Nf → G,
            Ψ_F (fun e ↦ carrierOnto L (gaugeTransform4D γ U' e)) =
              Ψ_F (fun e ↦ carrierOnto L (U' e)))
        (_hΨG_inv : ∀ γ : Site4D Nf → G, coarseGaugeOf (Nc := Nc) γ = 1 →
          ∀ U' : Link4D Nf → G,
            Ψ_G (fun e ↦ carrierOnto L (gaugeTransform4D γ U' e)) =
              Ψ_G (fun e ↦ carrierOnto L (U' e)))
        (_hΨF_lip : ∀ y y' : Fin (coalesceFatDim
              (annulusShellDim4D L hNf z₀ 0 (j + (n + 1) + 1 + 1)) (j + (n + 1)) 1
              (j + (n + 1) + 1)) → ℝ,
          (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, y' i ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_F (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ (j + (n + 1)) 1 y)) -
              Ψ_F (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedFatCoreVec L hNf z₀ (j + (n + 1)) 1 y'))| ≤
            L_F * Real.sqrt (∑ i, (y i - y' i) ^ 2))
        (_hΨG_lip : ∀ x x' : Fin (flatDim (coalesceFatDim
              (annulusShellDim4D L hNf z₀ 0 (j + (n + 1) + 1 + 1)) (j + (n + 1)) 1) j) → ℝ,
          (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) →
          (∀ i, x' i ∈ Set.Icc (-r_sf) r_sf) →
          |Ψ_G (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedOuterBlockVec L hNf z₀ j n 1 x)) -
              Ψ_G (blockFibreGroupField L Nc Nf
                (nonTreeBgToGroupField L (patchNonTree hNf
                  (concentricBlockAnnulus4D z₀ 0 (j + (n + 1) + 1 + 1))
                  (fun u ↦ canonicalCoarseBg hNf Vc u.1) (fun _ ↦ 1)))
                (embedOuterBlockVec L hNf z₀ j n 1 x'))| ≤
            L_H * Real.sqrt (∑ i, (x i - x' i) ^ 2)),
        let D_0 := annulusShellDim4D L hNf z₀ 0 (j + (n + 1) + 1 + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := L_F * chainSlopeConst κ ℓ_c lam₀ (j + (n + 1)) / κ
        let C_box := (L_F * ℓ_c * chainSlopeConst κ ℓ_c 1 n / κ) * L_H / κ
        let P := ((2 * (j + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4))
        let Φ_F : (Link4D Nf → G) → ℝ := fun U' ↦ Ψ_F (fun e ↦ carrierOnto L (U' e))
        let Φ_G : (Link4D Nf → G) → ℝ := fun U' ↦ Ψ_G (fun e ↦ carrierOnto L (U' e))
        ∀ U : Link4D Nf → G,
          |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
                (fun U' ↦ Φ_F U' * Φ_G U') Vc U -
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
                  Φ_F Vc U *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
                  Φ_G Vc U| ≤
            C_box + 2 * ε₁ * B_G + 4 * B_F * B_G * P := by
  obtain ⟨r_1, hr1_pos, hr1_lt, hr1_100, hball_thm⟩ :=
    concentricBall_buffered_stepSetCondExpect_prod_allVc L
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
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, hpk⟩ :=
    oneRung_cleanBallCutoff_complement_le L ha_pos ha_max hrsf_pos hrm_lt hrplaq_pos
      hralign_pos
  refine ⟨r_sf, D₀, c_gain, T_c_max, β_c, hrsf_pos, hrm100, hD₀_pos, hcg_pos, hTc_pos, hβc_1,
    ?_⟩
  intro Nc Nf _ _ hNf z₀ j n S _ hS_ball Vc T_c hTc_nn hTc_le hVc β hβ Ψ_F Ψ_G B_F B_G L_F L_H
    hΨF_c hΨG_c hLF hLH hΨF_bd hΨG_bd hΨF_loc hΨG_loc hΨF_inv hΨG_inv hΨF_lip hΨG_lip
    D_0 κ ℓ_c lam₀ ε₁ C_box P Φ_F Φ_G U
  have hs_c : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβc_1.trans hβ)
  have hBF0 : 0 ≤ B_F := (abs_nonneg _).trans (hΨF_bd (fun _ ↦ 1))
  have hBG0 : 0 ≤ B_G := (abs_nonneg _).trans (hΨG_bd (fun _ ↦ 1))
  obtain ⟨hS_buf, hpocket⟩ := hpk hNf z₀ (j + (n + 1)) S hS_ball Vc hTc_nn hTc_le hVc hβ
  obtain ⟨c, hc_bd, hclean⟩ := hball_thm hNf z₀ j n Vc Ψ_F Ψ_G S ha_pos ha_max hβ_pos
    hrsf_pos hrplaq_pos.le hralign_pos.le hrm1 hr_cap hcol_cap hΨF_c hΨG_c hLF hLH
    hΨF_bd hΨG_bd hΨF_loc hΨG_loc hΨF_inv hΨG_inv hS_buf hΨF_lip hΨG_lip
  let χ₀ := cleanBallGroupCutoff4D L hNf z₀ (j + (n + 1) + 1) Vc r_sf r_plaq r_align
  obtain ⟨hχ₀_m, hχ₀_r⟩ := cleanBallGroupCutoff4D_measurable_and_range L hNf z₀
    (j + (n + 1) + 1) Vc hrsf_pos hrm_lt r_plaq r_align
  have hΦF_c : Continuous Φ_F :=
    hΨF_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  have hΦG_c : Continuous Φ_G :=
    hΨG_c.comp (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  have hΦF_b : ∀ U' : Link4D Nf → G, |Φ_F U'| ≤ B_F := fun U' ↦ hΨF_bd _
  have hΦG_b : ∀ U' : Link4D Nf → G, |Φ_G U'| ≤ B_G := fun U' ↦ hΨG_bd _
  have hΘ₂_m : Measurable (fun U' : Link4D Nf → G ↦ Φ_F U' - c) :=
    (hΦF_c.sub continuous_const).measurable
  have hΘ₂_b : ∀ U' : Link4D Nf → G, |Φ_F U' - c| ≤ 2 * B_F := fun U' ↦ by
    have ha := abs_le.mp (hΦF_b U')
    have hb := abs_le.mp hc_bd
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hΘ₁_m : Measurable (fun U' : Link4D Nf → G ↦ (Φ_F U' - c) * Φ_G U') :=
    ((hΦF_c.sub continuous_const).mul hΦG_c).measurable
  have hΘ₁_b : ∀ U' : Link4D Nf → G, |(Φ_F U' - c) * Φ_G U'| ≤ 2 * B_F * B_G := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hΘ₂_b U') (hΦG_b U') (abs_nonneg _) (by linarith)
  -- the eight numbers
  obtain ⟨EFG, hEFG⟩ : ∃ t : ℝ, t = stepSetCondExpect G (Nf := Nf) (Nc := Nc)
      L.carrier.wilsonPlaq (a_ker * β) β S (fun U' ↦ Φ_F U' * Φ_G U') Vc U := ⟨_, rfl⟩
  obtain ⟨EF, hEF⟩ : ∃ t : ℝ, t = stepSetCondExpect G (Nf := Nf) (Nc := Nc)
      L.carrier.wilsonPlaq (a_ker * β) β S Φ_F Vc U := ⟨_, rfl⟩
  obtain ⟨EG, hEG⟩ : ∃ t : ℝ, t = stepSetCondExpect G (Nf := Nf) (Nc := Nc)
      L.carrier.wilsonPlaq (a_ker * β) β S Φ_G Vc U := ⟨_, rfl⟩
  obtain ⟨E₁, hE₁⟩ : ∃ t : ℝ, t = stepSetCondExpect G (Nf := Nf) (Nc := Nc)
      L.carrier.wilsonPlaq (a_ker * β) β S (fun U' ↦ (Φ_F U' - c) * Φ_G U') Vc U := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ t : ℝ, t = stepSetCondExpect G (Nf := Nf) (Nc := Nc)
      L.carrier.wilsonPlaq (a_ker * β) β S (fun U' ↦ Φ_F U' - c) Vc U := ⟨_, rfl⟩
  obtain ⟨E₁c, hE₁c⟩ : ∃ t : ℝ, t = stepSetCondExpect G (Nf := Nf) (Nc := Nc)
      L.carrier.wilsonPlaq (a_ker * β) β S (fun U' ↦ (Φ_F U' - c) * Φ_G U' * χ₀ U') Vc U :=
    ⟨_, rfl⟩
  obtain ⟨E₂c, hE₂c⟩ : ∃ t : ℝ, t = stepSetCondExpect G (Nf := Nf) (Nc := Nc)
      L.carrier.wilsonPlaq (a_ker * β) β S (fun U' ↦ (Φ_F U' - c) * χ₀ U') Vc U := ⟨_, rfl⟩
  obtain ⟨P₀, hP₀⟩ : ∃ t : ℝ, t = stepSetCondExpect G (Nf := Nf) (Nc := Nc)
      L.carrier.wilsonPlaq (a_ker * β) β S (fun U' ↦ 1 - χ₀ U') Vc U := ⟨_, rfl⟩
  have hsplit₁ : |E₁ - E₁c| ≤ 2 * B_F * B_G * P₀ := by
    rw [hE₁, hE₁c, hP₀]
    exact abs_stepSetCondExpect_sub_cutoff_le G hs_c (a_ker * β) β S hΘ₁_m hχ₀_m hΘ₁_b hχ₀_r
      Vc U
  have hsplit₂ : |E₂ - E₂c| ≤ 2 * B_F * P₀ := by
    rw [hE₂, hE₂c, hP₀]
    exact abs_stepSetCondExpect_sub_cutoff_le G hs_c (a_ker * β) β S hΘ₂_m hχ₀_m hΘ₂_b hχ₀_r
      Vc U
  have hcl₁ : |E₁c| ≤ C_box + ε₁ * B_G := by
    rw [hE₁c]
    exact (hclean U).1
  have hcl₂ : |E₂c| ≤ ε₁ := by
    rw [hE₂c]
    exact (hclean U).2
  have hP₀_le : P₀ ≤ P := by
    rw [hP₀]
    exact hpocket U
  have hE₁eq : E₁ = EFG - c * EG := by
    rw [hE₁, hEFG, hEG]
    exact stepSetCondExpect_centred_mul G hs_c (a_ker * β) β S hΦF_c.measurable
      hΦG_c.measurable hΦF_b hΦG_b c Vc U
  have hE₂eq : E₂ = EF - c := by
    rw [hE₂, hEF]
    exact stepSetCondExpect_sub_const G hs_c (a_ker * β) β S hΦF_c.measurable hΦF_b c Vc U
  have hEG_b : |EG| ≤ B_G := by
    rw [hEG]
    exact abs_stepSetCondExpect_le G hs_c (a_ker * β) β S hΦG_c.measurable hΦG_b Vc U
  have hX₁ : |E₁| ≤ C_box + ε₁ * B_G + 2 * B_F * B_G * P := by
    have h1 := abs_le.mp hsplit₁
    have h2 := abs_le.mp hcl₁
    have hp : 2 * B_F * B_G * P₀ ≤ 2 * B_F * B_G * P :=
      mul_le_mul_of_nonneg_left hP₀_le (by positivity)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hX₂ : |E₂| ≤ ε₁ + 2 * B_F * P := by
    have h1 := abs_le.mp hsplit₂
    have h2 := abs_le.mp hcl₂
    have hp : 2 * B_F * P₀ ≤ 2 * B_F * P :=
      mul_le_mul_of_nonneg_left hP₀_le (by positivity)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hX₂_nn : 0 ≤ ε₁ + 2 * B_F * P := (abs_nonneg _).trans hX₂
  have hprod : |E₂ * EG| ≤ (ε₁ + 2 * B_F * P) * B_G := by
    rw [abs_mul]
    exact mul_le_mul hX₂ hEG_b (abs_nonneg _) hX₂_nn
  have hid : EFG - EF * EG = E₁ - E₂ * EG := by
    rw [hE₁eq, hE₂eq]
    ring
  rw [← hEFG, ← hEF, ← hEG, hid]
  calc |E₁ - E₂ * EG| ≤ |E₁| + |E₂ * EG| := abs_sub _ _
    _ ≤ C_box + ε₁ * B_G + 2 * B_F * B_G * P + (ε₁ + 2 * B_F * P) * B_G :=
        add_le_add hX₁ hprod
    _ = C_box + 2 * ε₁ * B_G + 4 * B_F * B_G * P := by ring

end

end Aperanton.OneRungCovarianceOfACoreAndAnOuterPickupAtEveryOutsideWithPockets4D
