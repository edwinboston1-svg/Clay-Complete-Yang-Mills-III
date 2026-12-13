/-
  Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D
  The Hessian form of the integrated slice at every coarse field, along right moves with one
  one-parameter subgroup for every coarse link: the first and the second derivative along the
  move at every parameter, the kernel of the form in the fibre's words, and its entry at two
  different coarse links as a covariance under the one-rung mean of the whole lattice.
-/
import Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D

set_option linter.style.header false

/-!
# The Hessian of the integrated slice at every coarse field

## What it binds

Wilson's mean (`ymExpect4D`) of the stapled block kernel (`stapledBlockKer`) at a coarse field
`V`, the fibre mean (`softFibreMean`) under that kernel, the link action (`stapledLinkAct`), the
data of a one-parameter subgroup (`OneParamRegular`), the one-rung mean of the whole lattice
(`stepSetCondExpect` over all the fine links).

## What it proves

* `hasDerivAt_stapledLinkAct_mul_oneParam`: the derivative of the link action along a subgroup
  from any base value `v`: `τ ↦ act(v φ(c τ))`.
* `stapledBlockKer_eq_mul_exp_sum_at`: the block kernel at a coarse field `V'` is the block
  kernel at `V` times the exponential of the summed differences of the link actions.
* `rightMoveField`, `rayExpAt`, `weightedForceAt`, `forceSumAt`: the field `V ℓ φ_ℓ(B ℓ τ)`
  moved to the right along one subgroup `φ_ℓ` for every coarse link, the exponent of the kernel
  along the move, the forces along it, the forces at a coarse field.
* `hasDerivAt_neg_log_ymExpect4D_rightMove`: THE FIRST DERIVATIVE AT EVERY PARAMETER. The
  integrated slice along the move has at `t` the derivative minus the fibre mean, under the
  kernel at the moved field, of the force along `B` at the moved field.
* `hessFormAt`: THE HESSIAN FORM AT A COARSE FIELD: minus the fibre covariance of the two force
  sums, minus the fibre mean of the second force sum, under the kernel at `V`.
* `hasDerivAt_rightMove_force_mean`: THE SECOND DERIVATIVE AT EVERY PARAMETER is the Hessian
  form at the moved field; `hasDerivAt_rightMove_force_mean_zero`: at `0` it is the form at `V`.
* `hessKernelAt`, `hessFormAt_comm`, `hessFormAt_eq_sum_right`,
  `hessFormAt_eq_sum_hessKernelAt`, `hessKernelAt_eq`: the kernel of the form on the pairs of
  coarse links; the form is symmetric and is the form of its kernel; the kernel in the fibre's
  words.
* `hessFormAt_const_one`: at the unit coarse field, with one subgroup for all the links, the
  form is `hessForm`.
* `softFibreMean_matrixRange_eq_oneRung_at`, `hessKernelAt_offDiag_eq_oneRung`: on the matrix
  range of a simple group, at the image of every coarse field of the group and for every field
  of tangent vectors, the entry of the kernel at two different coarse links is minus the
  covariance of their two kernel forces under the one-rung mean of the whole lattice at that
  coarse field.

## How it meets the other roots

Root 1046's module holds the Hessian form at the unit coarse field along one subgroup, and
root 1054 its entry as a one-rung covariance; the bounds of the covariance of two kernel
forces (the product shield of root 1202, the clean ball of roots 1197 and 1198) are stated at
every coarse field with small plaquette deficits. This module is the object those bounds read
at such a field: item (iv′) of part (d1) of the rung tool, its first half.

## Its strength

Identities, with no hypothesis on the coarse field, the sharpness or the coupling. No bound of
an entry is proved here.

## The domain of the theorems

Every compact second countable Hausdorff group, every continuous plaquette function with the
data `OneParamRegular` at every coarse link (in particular the matrix range of every compact
connected simple Lie group with a field of tangent vectors), every pair of boxes, every
sharpness and coupling, every coarse field, every real link field.
-/

set_option autoImplicit false

namespace Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D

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
open Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D
open Aperanton.WardIdentityOfTheIntegratedSliceLayerTurnsAndFibreCovariance4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.FibreMeanSecondResponseToACoarseLinkIsAThirdCumulant4D

noncomputable section

/-! ## Section 0 (`HCF0`). The link action along a subgroup from a base value; the kernel at
two coarse fields -/

/-- **`HCF0` (`hasDerivAt_stapledLinkAct_mul_oneParam`).** THE DERIVATIVE OF THE LINK ACTION
    ALONG THE SUBGROUP FROM A BASE VALUE: for a pair `r`, `r'` with `d/dε r(g φ(ε)) = r'(g)` at
    `0`, the function `τ ↦ act_r(v φ(c τ))` has at `t` the derivative `c act_{r'}(v φ(c t))`. -/
theorem hasDerivAt_stapledLinkAct_mul_oneParam {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    (φ : Multiplicative ℝ →* G) {r r' : G → ℝ}
    (h : ∀ g : G, HasDerivAt (fun ε : ℝ ↦ r (g * φ (Multiplicative.ofAdd ε))) (r' g) 0)
    (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) (c t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ stapledLinkAct r a U ℓ (v * φ (Multiplicative.ofAdd (c * τ))))
      (c * stapledLinkAct r' a U ℓ (v * φ (Multiplicative.ofAdd (c * t)))) t := by
  simp only [stapledLinkAct_def]
  have hsum : HasDerivAt
      (fun τ : ℝ ↦ ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        r ((stapledPathHolonomy U ℓ η σ)⁻¹ * (v * φ (Multiplicative.ofAdd (c * τ)))))
      (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        c * r' ((stapledPathHolonomy U ℓ η σ)⁻¹ *
          (v * φ (Multiplicative.ofAdd (c * t))))) t :=
    HasDerivAt.fun_sum fun η _ ↦ HasDerivAt.fun_sum fun σ _ ↦ by
      have h1 := hasDerivAt_mul_oneParam φ h ((stapledPathHolonomy U ℓ η σ)⁻¹ * v) 0 c t
      simpa only [mul_assoc, zero_add] using h1
  refine (hsum.const_mul (a / 192)).congr_deriv ?_
  simp only [← Finset.mul_sum]
  ring

/-- **`HCF0` (`stapledBlockKer_eq_mul_exp_sum_at`).** THE BLOCK KERNEL AT TWO COARSE FIELDS:
    the kernel at `V'` is the kernel at `V` times the exponential of the summed differences
    of the link actions. -/
theorem stapledBlockKer_eq_mul_exp_sum_at (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (U : Link4D Nf → G) (V V' : Link4D Nc → G) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V' =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        Real.exp (∑ ℓ : Link4D Nc,
          (stapledLinkAct s a U ℓ (V' ℓ) - stapledLinkAct s a U ℓ (V ℓ))) := by
  rw [Real.exp_sum, stapledBlockKer_eq_mul_prod_linkKerRatio G hs a U V V']
  congr 1
  exact Finset.prod_congr rfl fun ℓ _ ↦ linkKerRatio_eq_exp_sub G hs a ℓ (V ℓ) (V' ℓ) U

/-! ## Section 1 (`HCF1`). The moved field, the exponent and the forces along the move -/

/-- **`HCF1` (`rightMoveField`).** The coarse field moved to the right: the link `ℓ` carries
    `V ℓ φ_ℓ(B ℓ τ)`, `φ_ℓ` the subgroup of the link. -/
def rightMoveField {G : Type*} [Group G] [TopologicalSpace G] {N : Fin 4 → ℕ} {s : G → ℝ}
    (R : Link4D N → OneParamRegular G s) (V : Link4D N → G) (B : Link4D N → ℝ) (τ : ℝ) :
    Link4D N → G :=
  fun ℓ ↦ V ℓ * (R ℓ).φ (Multiplicative.ofAdd (B ℓ * τ))

/-- **`HCF1` (`rightMoveField_zero`).** At the parameter `0` the moved field is the field. -/
theorem rightMoveField_zero {G : Type*} [Group G] [TopologicalSpace G] {N : Fin 4 → ℕ}
    {s : G → ℝ} (R : Link4D N → OneParamRegular G s) (V : Link4D N → G) (B : Link4D N → ℝ) :
    rightMoveField R V B 0 = V := by
  funext ℓ
  simp only [rightMoveField, mul_zero, ofAdd_zero, map_one, mul_one]

/-- **`HCF1` (`rayExpAt`).** The exponent of the kernel along the move from the field `V`: the
    summed differences of the link actions at the moved field and at `V`. -/
def rayExpAt {G : Type*} [Group G] [TopologicalSpace G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (a : ℝ) (R : Link4D Nc → OneParamRegular G s)
    (V : Link4D Nc → G) (B : Link4D Nc → ℝ) (τ : ℝ) (U : Link4D Nf → G) : ℝ :=
  ∑ ℓ : Link4D Nc,
    (stapledLinkAct s a U ℓ (V ℓ * (R ℓ).φ (Multiplicative.ofAdd (B ℓ * τ))) -
      stapledLinkAct s a U ℓ (V ℓ))

/-- **`HCF1` (`weightedForceAt`).** The sum over the coarse links, with the weights `X`, of
    the link actions of the functions `r ℓ` at the moved field. -/
def weightedForceAt {G : Type*} [Group G] [TopologicalSpace G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (r : Link4D Nc → G → ℝ) (a : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B X : Link4D Nc → ℝ) (τ : ℝ)
    (U : Link4D Nf → G) : ℝ :=
  ∑ ℓ : Link4D Nc,
    X ℓ * stapledLinkAct (r ℓ) a U ℓ (V ℓ * (R ℓ).φ (Multiplicative.ofAdd (B ℓ * τ)))

/-- **`HCF1` (`forceSumAt`).** The sum over the coarse links, with the weights `X`, of the
    link actions of the functions `r ℓ` at the coarse field `V`: for `r ℓ` the first
    derivative function of the link, the summed kernel forces at `V`. -/
def forceSumAt {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (r : Link4D Nc → G → ℝ) (a : ℝ) (V : Link4D Nc → G) (X : Link4D Nc → ℝ)
    (U : Link4D Nf → G) : ℝ :=
  ∑ ℓ : Link4D Nc, X ℓ * stapledLinkAct (r ℓ) a U ℓ (V ℓ)

/-- **`HCF1` (`weightedForceAt_eq_forceSumAt`).** The weighted force along the move is the
    force sum at the moved field. -/
theorem weightedForceAt_eq_forceSumAt {G : Type*} [Group G] [TopologicalSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (r : Link4D Nc → G → ℝ) (a : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B X : Link4D Nc → ℝ) (τ : ℝ)
    (U : Link4D Nf → G) :
    weightedForceAt r a R V B X τ U = forceSumAt r a (rightMoveField R V B τ) X U := rfl

/-- **`HCF1` (`rayExpAt_zero`).** At the parameter `0` the exponent is zero. -/
theorem rayExpAt_zero {G : Type*} [Group G] [TopologicalSpace G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (a : ℝ) (R : Link4D Nc → OneParamRegular G s)
    (V : Link4D Nc → G) (B : Link4D Nc → ℝ) (U : Link4D Nf → G) :
    rayExpAt a R V B 0 U = 0 := by
  unfold rayExpAt
  refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
  have h0 : (R ℓ).φ (Multiplicative.ofAdd (B ℓ * 0)) = 1 := by
    rw [mul_zero, ofAdd_zero, map_one]
  rw [h0, mul_one, sub_self]

/-- **`HCF1` (`hasDerivAt_rayExpAt`).** The exponent along the move has the derivative the
    force of the first derivative functions with the weights of the direction. -/
theorem hasDerivAt_rayExpAt {G : Type*} [Group G] [TopologicalSpace G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (a : ℝ) (R : Link4D Nc → OneParamRegular G s)
    (V : Link4D Nc → G) (B : Link4D Nc → ℝ) (U : Link4D Nf → G) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ rayExpAt a R V B τ U)
      (weightedForceAt (fun ℓ ↦ (R ℓ).s₁) a R V B B t U) t := by
  unfold rayExpAt weightedForceAt
  exact HasDerivAt.fun_sum fun ℓ _ ↦
    (hasDerivAt_stapledLinkAct_mul_oneParam (R ℓ).φ (R ℓ).deriv₁ a U ℓ (V ℓ) (B ℓ) t).sub_const _

/-- **`HCF1` (`hasDerivAt_weightedForceAt`).** The weighted force of the first derivative
    functions along the move has the derivative the weighted force of the second derivative
    functions with the weights `X B`. -/
theorem hasDerivAt_weightedForceAt {G : Type*} [Group G] [TopologicalSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (a : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B X : Link4D Nc → ℝ)
    (U : Link4D Nf → G) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ weightedForceAt (fun ℓ ↦ (R ℓ).s₁) a R V B X τ U)
      (weightedForceAt (fun ℓ ↦ (R ℓ).s₂) a R V B (fun ℓ ↦ X ℓ * B ℓ) t U) t := by
  unfold weightedForceAt
  refine (HasDerivAt.fun_sum fun ℓ _ ↦
    (hasDerivAt_stapledLinkAct_mul_oneParam (R ℓ).φ (R ℓ).deriv₂ a U ℓ (V ℓ) (B ℓ)
      t).const_mul (X ℓ)).congr_deriv ?_
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

/-- **`HCF1` (`continuous_rayExpAt`).** The exponent along the move is continuous in the fine
    field. -/
theorem continuous_rayExpAt {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B : Link4D Nc → ℝ) (τ : ℝ) :
    Continuous fun U : Link4D Nf → G ↦ rayExpAt a R V B τ U := by
  unfold rayExpAt
  exact continuous_finsetSum _ fun ℓ _ ↦
    (continuous_stapledLinkAct_fineField hs a ℓ _).sub
      (continuous_stapledLinkAct_fineField hs a ℓ (V ℓ))

/-- **`HCF1` (`continuous_weightedForceAt`).** The weighted force is continuous in the fine
    field. -/
theorem continuous_weightedForceAt {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ}
    {r : Link4D Nc → G → ℝ} (hr : ∀ ℓ, Continuous (r ℓ)) (a : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B X : Link4D Nc → ℝ) (τ : ℝ) :
    Continuous fun U : Link4D Nf → G ↦ weightedForceAt r a R V B X τ U := by
  unfold weightedForceAt
  exact continuous_finsetSum _ fun ℓ _ ↦
    continuous_const.mul (continuous_stapledLinkAct_fineField (hr ℓ) a ℓ _)

/-- **`HCF1` (`continuous_forceSumAt`).** The force sum at a coarse field is continuous in the
    fine field. -/
theorem continuous_forceSumAt {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {r : Link4D Nc → G → ℝ} (hr : ∀ ℓ, Continuous (r ℓ)) (a : ℝ) (V : Link4D Nc → G)
    (X : Link4D Nc → ℝ) : Continuous fun U : Link4D Nf → G ↦ forceSumAt r a V X U := by
  unfold forceSumAt
  exact continuous_finsetSum _ fun ℓ _ ↦
    continuous_const.mul (continuous_stapledLinkAct_fineField (hr ℓ) a ℓ (V ℓ))

/-- **`HCF1` (`abs_rayExpAt_le`).** The exponent along the move is bounded, uniformly in the
    parameter and in the fine field. -/
theorem abs_rayExpAt_le {G : Type*} [Group G] [TopologicalSpace G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} {C : ℝ} (hC : ∀ g : G, |s g| ≤ C) (a : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B : Link4D Nc → ℝ) (τ : ℝ)
    (U : Link4D Nf → G) :
    |rayExpAt a R V B τ U| ≤ (Fintype.card (Link4D Nc) : ℝ) * (2 * (|a| * C)) := by
  unfold rayExpAt
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ ℓ ∈ (Finset.univ : Finset (Link4D Nc)),
      |stapledLinkAct s a U ℓ (V ℓ * (R ℓ).φ (Multiplicative.ofAdd (B ℓ * τ))) -
        stapledLinkAct s a U ℓ (V ℓ)| ≤ 2 * (|a| * C) := by
    intro ℓ _
    have h1 := abs_stapledLinkAct_le hC a U ℓ
      (V ℓ * (R ℓ).φ (Multiplicative.ofAdd (B ℓ * τ)))
    have h2 := abs_stapledLinkAct_le hC a U ℓ (V ℓ)
    exact (abs_sub _ _).trans (by linarith)
  have hle := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  exact hle

/-- **`HCF1` (`abs_weightedForceAt_le`).** The weighted force is bounded, uniformly in the
    parameter and in the fine field. -/
theorem abs_weightedForceAt_le {G : Type*} [Group G] [TopologicalSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} {r : Link4D Nc → G → ℝ}
    {C : Link4D Nc → ℝ} (hC : ∀ (ℓ : Link4D Nc) (g : G), |r ℓ g| ≤ C ℓ) (a : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B X : Link4D Nc → ℝ) (τ : ℝ)
    (U : Link4D Nf → G) :
    |weightedForceAt r a R V B X τ U| ≤ ∑ ℓ : Link4D Nc, |X ℓ| * (|a| * C ℓ) := by
  unfold weightedForceAt
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_stapledLinkAct_le (hC ℓ) a U ℓ _) (abs_nonneg _)

/-- **`HCF1` (`stapledBlockKer_rightMoveField`).** The block kernel at the moved field is the
    block kernel at the field times the exponential of the exponent of the move. -/
theorem stapledBlockKer_rightMoveField (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B : Link4D Nc → ℝ) (τ : ℝ)
    (U : Link4D Nf → G) :
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B τ) =
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        Real.exp (1 * rayExpAt a R V B τ U) := by
  rw [one_mul]
  exact stapledBlockKer_eq_mul_exp_sum_at G hs a U V _

/-! ## Section 2 (`HCF2`). The first derivative of the integrated slice at every parameter -/

/-- **`HCF2` (`hasDerivAt_neg_log_ymExpect4D_rightMove`).** THE FIRST DERIVATIVE OF THE
    INTEGRATED SLICE ALONG A RIGHT MOVE, AT EVERY PARAMETER: `τ ↦ −log` of Wilson's mean of the
    kernel at the moved field has at `t` the derivative minus the fibre mean, under the kernel
    at the field moved to `t`, of the force along `B` at that field. -/
theorem hasDerivAt_neg_log_ymExpect4D_rightMove (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B : Link4D Nc → ℝ) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ -Real.log (ymExpect4D G s β Nf (fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B τ))))
      (-softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B t))
        (forceSumAt (Nf := Nf) (fun ℓ ↦ (R ℓ).s₁) a (rightMoveField R V B t) B)) t := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_continuous hs
  choose C1 hC1 using fun ℓ : Link4D Nc ↦ exists_abs_le_of_continuous (R ℓ).cont_s₁
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _
  have hD := hasDerivAt_fibreWeight (N := Nf) hs β 1 hκ
    (f := fun τ U ↦ rayExpAt a R V B τ U)
    (f1 := fun τ U ↦ weightedForceAt (fun ℓ ↦ (R ℓ).s₁) a R V B B τ U)
    (fun τ ↦ continuous_rayExpAt hs a R V B τ)
    (fun τ ↦ continuous_weightedForceAt (fun ℓ ↦ (R ℓ).cont_s₁) a R V B B τ)
    (fun τ U ↦ abs_rayExpAt_le hC a R V B τ U)
    (fun τ U ↦ abs_weightedForceAt_le hC1 a R V B B τ U)
    (fun t U ↦ hasDerivAt_rayExpAt a R V B U t) t
  have hW : ∀ τ : ℝ, (fun U : Link4D Nf → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          Real.exp (1 * rayExpAt a R V B τ U)) =
      fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B τ) :=
    fun τ ↦ funext fun U ↦ (stapledBlockKer_rightMoveField G hs a R V B τ U).symm
  have hZpos : 0 < ymExpect4D G s β Nf (fun U ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        Real.exp (1 * rayExpAt a R V B t U)) :=
    ymExpect4D_pos_of_pos hs β
      (hκ.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_rayExpAt hs a R V B t))))
      (fun U ↦ mul_pos (stapledBlockKer_pos G hs a U _) (Real.exp_pos _))
  have hlog := (hD.log hZpos.ne').neg
  have hfun2 : (fun τ : ℝ ↦ -Real.log (ymExpect4D G s β Nf (fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B τ)))) =
      fun τ ↦ -Real.log (ymExpect4D G s β Nf (fun U ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          Real.exp (1 * rayExpAt a R V B τ U))) := by
    funext τ
    rw [hW τ]
  rw [hfun2]
  refine hlog.congr_deriv ?_
  have hnum : (fun U : Link4D Nf → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          (Real.exp (1 * rayExpAt a R V B t U) *
            (1 * weightedForceAt (fun ℓ ↦ (R ℓ).s₁) a R V B B t U))) =
      fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B t) *
        forceSumAt (fun ℓ ↦ (R ℓ).s₁) a (rightMoveField R V B t) B U := by
    funext U
    rw [stapledBlockKer_rightMoveField G hs a R V B t U,
      ← weightedForceAt_eq_forceSumAt (fun ℓ ↦ (R ℓ).s₁) a R V B B t U]
    ring
  rw [hnum, hW t]
  rfl

/-! ## Section 3 (`HCF3`). The Hessian form at a coarse field; the second derivative -/

/-- **`HCF3` (`hessFormAt`).** THE HESSIAN FORM of the integrated slice AT THE COARSE FIELD `V`,
    along the subgroups of the links: minus the fibre covariance of the kernel forces summed
    with the weights `X` and `Y`, minus the fibre mean of the second forces summed with the
    weights `X Y`, under the kernel at `V`. -/
def hessFormAt (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (a β : ℝ)
    (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (R : Link4D Nc → OneParamRegular G s)
    (V : Link4D Nc → G) (X Y : Link4D Nc → ℝ) : ℝ :=
  -(softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
        (fun U ↦ forceSumAt (fun ℓ ↦ (R ℓ).s₁) a V X U *
          forceSumAt (fun ℓ ↦ (R ℓ).s₁) a V Y U) -
      softFibreMean G s β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
          (forceSumAt (Nf := Nf) (fun ℓ ↦ (R ℓ).s₁) a V X) *
        softFibreMean G s β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
          (forceSumAt (Nf := Nf) (fun ℓ ↦ (R ℓ).s₁) a V Y)) -
    softFibreMean G s β
      (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
      (forceSumAt (Nf := Nf) (fun ℓ ↦ (R ℓ).s₂) a V (fun ℓ ↦ X ℓ * Y ℓ))

/-- **`HCF3` (`hessFormAt_const_one`).** At the unit coarse field, with one subgroup for all
    the coarse links, the form is the Hessian form of the unit coarse field. -/
theorem hessFormAt_const_one (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (a β : ℝ) (R : OneParamRegular G s)
    (X Y : Link4D Nc → ℝ) :
    hessFormAt G a β Nf (fun _ ↦ R) (fun _ ↦ 1) X Y = hessForm G a β Nf R X Y := rfl

/-- **`HCF3` (`hasDerivAt_rightMove_force_mean`).** THE SECOND DERIVATIVE OF THE INTEGRATED
    SLICE ALONG A RIGHT MOVE, AT EVERY PARAMETER, IS THE HESSIAN FORM AT THE MOVED FIELD: the
    first derivative of `hasDerivAt_neg_log_ymExpect4D_rightMove` has at `t` the derivative
    `H_{V_t}(B, B)`, `V_t` the field moved to `t`. -/
theorem hasDerivAt_rightMove_force_mean (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B : Link4D Nc → ℝ) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ -softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B τ))
        (forceSumAt (Nf := Nf) (fun ℓ ↦ (R ℓ).s₁) a (rightMoveField R V B τ) B))
      (hessFormAt G a β Nf R (rightMoveField R V B t) B B) t := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_continuous hs
  choose C1 hC1 using fun ℓ : Link4D Nc ↦ exists_abs_le_of_continuous (R ℓ).cont_s₁
  choose C2 hC2 using fun ℓ : Link4D Nc ↦ exists_abs_le_of_continuous (R ℓ).cont_s₂
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _
  have hκpos : ∀ U : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    fun U ↦ stapledBlockKer_pos G hs a U _
  have hM := hasDerivAt_softFibreMean_moving_observable (N := Nf) hs β 1 hκ hκpos
    (f := fun τ U ↦ rayExpAt a R V B τ U)
    (f1 := fun τ U ↦ weightedForceAt (fun ℓ ↦ (R ℓ).s₁) a R V B B τ U)
    (g := fun τ U ↦ weightedForceAt (fun ℓ ↦ (R ℓ).s₁) a R V B B τ U)
    (g1 := fun τ U ↦ weightedForceAt (fun ℓ ↦ (R ℓ).s₂) a R V B (fun ℓ ↦ B ℓ * B ℓ) τ U)
    (fun τ ↦ continuous_rayExpAt hs a R V B τ)
    (fun τ ↦ continuous_weightedForceAt (fun ℓ ↦ (R ℓ).cont_s₁) a R V B B τ)
    (fun τ ↦ continuous_weightedForceAt (fun ℓ ↦ (R ℓ).cont_s₁) a R V B B τ)
    (fun τ ↦ continuous_weightedForceAt (fun ℓ ↦ (R ℓ).cont_s₂) a R V B _ τ)
    (fun τ U ↦ abs_rayExpAt_le hC a R V B τ U)
    (fun τ U ↦ abs_weightedForceAt_le hC1 a R V B B τ U)
    (fun τ U ↦ abs_weightedForceAt_le hC1 a R V B B τ U)
    (fun τ U ↦ abs_weightedForceAt_le hC2 a R V B _ τ U)
    (fun t U ↦ hasDerivAt_rayExpAt a R V B U t)
    (fun t U ↦ hasDerivAt_weightedForceAt a R V B B U t) t
  have hW : ∀ τ : ℝ, (fun U : Link4D Nf → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          Real.exp (1 * rayExpAt a R V B τ U)) =
      fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B τ) :=
    fun τ ↦ funext fun U ↦ (stapledBlockKer_rightMoveField G hs a R V B τ U).symm
  have hfun : (fun τ : ℝ ↦ -softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B τ))
        (forceSumAt (Nf := Nf) (fun ℓ ↦ (R ℓ).s₁) a (rightMoveField R V B τ) B)) =
      fun τ ↦ -softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
          Real.exp (1 * rayExpAt a R V B τ U))
        (fun U ↦ weightedForceAt (fun ℓ ↦ (R ℓ).s₁) a R V B B τ U) := by
    funext τ
    rw [hW τ]
    rfl
  rw [hfun]
  refine hM.neg.congr_deriv ?_
  have hf1 : (fun U : Link4D Nf → G ↦
        weightedForceAt (fun ℓ ↦ (R ℓ).s₁) a R V B B t U) =
      forceSumAt (Nf := Nf) (fun ℓ ↦ (R ℓ).s₁) a (rightMoveField R V B t) B := rfl
  have hg1 : (fun U : Link4D Nf → G ↦
        weightedForceAt (fun ℓ ↦ (R ℓ).s₂) a R V B (fun ℓ ↦ B ℓ * B ℓ) t U) =
      forceSumAt (Nf := Nf) (fun ℓ ↦ (R ℓ).s₂) a (rightMoveField R V B t)
        (fun ℓ ↦ B ℓ * B ℓ) := rfl
  have hgf : (fun U : Link4D Nf → G ↦
        weightedForceAt (fun ℓ ↦ (R ℓ).s₁) a R V B B t U *
          weightedForceAt (fun ℓ ↦ (R ℓ).s₁) a R V B B t U) =
      fun U ↦ forceSumAt (fun ℓ ↦ (R ℓ).s₁) a (rightMoveField R V B t) B U *
        forceSumAt (fun ℓ ↦ (R ℓ).s₁) a (rightMoveField R V B t) B U := rfl
  rw [hW t, hgf, hg1, hf1]
  unfold hessFormAt
  ring

/-- **`HCF3` (`hasDerivAt_rightMove_force_mean_zero`).** At the parameter `0` the second
    derivative of the integrated slice along the move is the Hessian form at the field. -/
theorem hasDerivAt_rightMove_force_mean_zero (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (B : Link4D Nc → ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ -softFibreMean G s β
        (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (rightMoveField R V B τ))
        (forceSumAt (Nf := Nf) (fun ℓ ↦ (R ℓ).s₁) a (rightMoveField R V B τ) B))
      (hessFormAt G a β Nf R V B B) 0 := by
  have h := hasDerivAt_rightMove_force_mean G (Nf := Nf) hs a β R V B 0
  rwa [rightMoveField_zero] at h

/-! ## Section 4 (`HCF4`). The kernel of the Hessian form at a coarse field -/

/-- **`HCF4` (`softFibreMean_forceSumAt`).** The fibre mean of a force sum is the weighted sum
    of the fibre means of the link actions. -/
theorem softFibreMean_forceSumAt {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ : (Link4D Nf → G) → ℝ} (hκ : Continuous κ) {r : Link4D Nc → G → ℝ}
    (hr : ∀ ℓ, Continuous (r ℓ)) (a : ℝ) (V : Link4D Nc → G) (Y : Link4D Nc → ℝ) :
    softFibreMean G s β κ (forceSumAt (Nf := Nf) r a V Y) =
      ∑ e' : Link4D Nc, Y e' *
        softFibreMean G s β κ (fun U ↦ stapledLinkAct (r e') a U e' (V e')) := by
  have h := softFibreMean_finset_sum hs β hκ Finset.univ
    (fun (e' : Link4D Nc) (U : Link4D Nf → G) ↦ Y e' * stapledLinkAct (r e') a U e' (V e'))
    (fun e' _ ↦ continuous_const.mul
      (continuous_stapledLinkAct_fineField (hr e') a e' (V e')))
  change softFibreMean G s β κ
    (fun U ↦ ∑ e' : Link4D Nc, Y e' * stapledLinkAct (r e') a U e' (V e')) = _
  rw [h]
  exact Finset.sum_congr rfl fun e' _ ↦ softFibreMean_const_mul s β κ (Y e') _

/-- **`HCF4` (`softFibreMean_mul_forceSumAt`).** The fibre mean of a continuous function times
    a force sum is the weighted sum of the fibre means of the function times the link
    actions. -/
theorem softFibreMean_mul_forceSumAt {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {κ : (Link4D Nf → G) → ℝ} (hκ : Continuous κ) {F : (Link4D Nf → G) → ℝ}
    (hF : Continuous F) {r : Link4D Nc → G → ℝ} (hr : ∀ ℓ, Continuous (r ℓ)) (a : ℝ)
    (V : Link4D Nc → G) (Y : Link4D Nc → ℝ) :
    softFibreMean G s β κ (fun U ↦ F U * forceSumAt r a V Y U) =
      ∑ e' : Link4D Nc, Y e' *
        softFibreMean G s β κ (fun U ↦ F U * stapledLinkAct (r e') a U e' (V e')) := by
  have hfun : (fun U : Link4D Nf → G ↦ F U * forceSumAt r a V Y U) =
      fun U ↦ ∑ e' : Link4D Nc, Y e' * (F U * stapledLinkAct (r e') a U e' (V e')) := by
    funext U
    unfold forceSumAt
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    ring
  have h := softFibreMean_finset_sum hs β hκ Finset.univ
    (fun (e' : Link4D Nc) (U : Link4D Nf → G) ↦
      Y e' * (F U * stapledLinkAct (r e') a U e' (V e')))
    (fun e' _ ↦ continuous_const.mul
      (hF.mul (continuous_stapledLinkAct_fineField (hr e') a e' (V e'))))
  rw [hfun, h]
  exact Finset.sum_congr rfl fun e' _ ↦ softFibreMean_const_mul s β κ (Y e') _

/-- **`HCF4` (`forceSumAt_linkDelta`).** The force sum with the weights of one link is the
    link action of that link at the value of the coarse field there. -/
theorem forceSumAt_linkDelta {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (r : Link4D Nc → G → ℝ) (a : ℝ) (V : Link4D Nc → G) (e : Link4D Nc)
    (U : Link4D Nf → G) :
    forceSumAt r a V (linkDelta e) U = stapledLinkAct (r e) a U e (V e) := by
  simp only [forceSumAt, linkDelta]
  rw [Finset.sum_eq_single e]
  · rw [ite_eq_left rfl, one_mul]
  · intro ℓ _ hℓ
    rw [ite_eq_right hℓ, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ e) h

/-- **`HCF4` (`forceSumAt_mul_linkDelta`).** The force sum with the weights `X` times the
    weights of one link is the weight of that link times its link action. -/
theorem forceSumAt_mul_linkDelta {G : Type*} [Group G] {Nf Nc : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (r : Link4D Nc → G → ℝ) (a : ℝ) (V : Link4D Nc → G)
    (X : Link4D Nc → ℝ) (e : Link4D Nc) (U : Link4D Nf → G) :
    forceSumAt r a V (fun ℓ ↦ X ℓ * linkDelta e ℓ) U =
      X e * stapledLinkAct (r e) a U e (V e) := by
  simp only [forceSumAt, linkDelta]
  rw [Finset.sum_eq_single e]
  · rw [ite_eq_left rfl, mul_one]
  · intro ℓ _ hℓ
    rw [ite_eq_right hℓ, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ e) h

/-- **`HCF4` (`hessKernelAt`).** THE KERNEL OF THE HESSIAN FORM AT A COARSE FIELD on the pairs
    of coarse links: the form at the two link fields of one link each. -/
def hessKernelAt (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (a β : ℝ)
    (Nf : Fin 4 → ℕ) [∀ μ, NeZero (Nf μ)] (R : Link4D Nc → OneParamRegular G s)
    (V : Link4D Nc → G) (e e' : Link4D Nc) : ℝ :=
  hessFormAt G a β Nf R V (linkDelta e) (linkDelta e')

/-- **`HCF4` (`hessFormAt_comm`).** The Hessian form at a coarse field is symmetric. -/
theorem hessFormAt_comm (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (a β : ℝ) (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G)
    (X Y : Link4D Nc → ℝ) :
    hessFormAt G a β Nf R V X Y = hessFormAt G a β Nf R V Y X := by
  unfold hessFormAt
  have h1 : (fun U : Link4D Nf → G ↦ forceSumAt (fun ℓ ↦ (R ℓ).s₁) a V X U *
        forceSumAt (fun ℓ ↦ (R ℓ).s₁) a V Y U) =
      fun U ↦ forceSumAt (fun ℓ ↦ (R ℓ).s₁) a V Y U *
        forceSumAt (fun ℓ ↦ (R ℓ).s₁) a V X U := by
    funext U
    ring
  have h2 : (fun ℓ : Link4D Nc ↦ X ℓ * Y ℓ) = fun ℓ ↦ Y ℓ * X ℓ := by
    funext ℓ
    ring
  rw [h1, h2]
  ring

/-- **`HCF4` (`hessFormAt_linkDelta_right`).** The Hessian form at a coarse field against the
    field of one link, in the fibre's words. -/
theorem hessFormAt_linkDelta_right (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (a β : ℝ) (R : Link4D Nc → OneParamRegular G s)
    (V : Link4D Nc → G) (X : Link4D Nc → ℝ) (e' : Link4D Nc) :
    hessFormAt G a β Nf R V X (linkDelta e') =
      -(softFibreMean G s β
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
            (fun U ↦ forceSumAt (fun ℓ ↦ (R ℓ).s₁) a V X U *
              stapledLinkAct (R e').s₁ a U e' (V e')) -
          softFibreMean G s β
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
              (forceSumAt (Nf := Nf) (fun ℓ ↦ (R ℓ).s₁) a V X) *
            softFibreMean G s β
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
              (fun U ↦ stapledLinkAct (R e').s₁ a U e' (V e'))) -
        X e' * softFibreMean G s β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
          (fun U ↦ stapledLinkAct (R e').s₂ a U e' (V e')) := by
  unfold hessFormAt
  have h1 : (fun U : Link4D Nf → G ↦
        forceSumAt (fun ℓ ↦ (R ℓ).s₁) a V X U *
          forceSumAt (fun ℓ ↦ (R ℓ).s₁) a V (linkDelta e') U) =
      fun U ↦ forceSumAt (fun ℓ ↦ (R ℓ).s₁) a V X U *
        stapledLinkAct (R e').s₁ a U e' (V e') := by
    funext U
    rw [forceSumAt_linkDelta]
  have h2 : forceSumAt (Nf := Nf) (fun ℓ ↦ (R ℓ).s₁) a V (linkDelta e') =
      fun U ↦ stapledLinkAct (R e').s₁ a U e' (V e') :=
    funext fun U ↦ forceSumAt_linkDelta (fun ℓ ↦ (R ℓ).s₁) a V e' U
  have h3 : forceSumAt (Nf := Nf) (fun ℓ ↦ (R ℓ).s₂) a V (fun ℓ ↦ X ℓ * linkDelta e' ℓ) =
      fun U ↦ X e' * stapledLinkAct (R e').s₂ a U e' (V e') :=
    funext fun U ↦ forceSumAt_mul_linkDelta (fun ℓ ↦ (R ℓ).s₂) a V X e' U
  rw [h1, h2, h3, softFibreMean_const_mul]

/-- **`HCF4` (`hessFormAt_eq_sum_right`).** THE HESSIAN FORM AT A COARSE FIELD IS LINEAR IN ITS
    SECOND SLOT: it is the sum over the coarse links of the form against the field of one
    link, times the value of the second field at that link. -/
theorem hessFormAt_eq_sum_right (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (X Y : Link4D Nc → ℝ) :
    hessFormAt G a β Nf R V X Y =
      ∑ e' : Link4D Nc, hessFormAt G a β Nf R V X (linkDelta e') * Y e' := by
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _
  have hA1 := softFibreMean_mul_forceSumAt (Nf := Nf) hs β hκ
    (continuous_forceSumAt (fun ℓ ↦ (R ℓ).cont_s₁) a V X) (fun ℓ ↦ (R ℓ).cont_s₁) a V Y
  have hA2 := softFibreMean_forceSumAt (Nf := Nf) hs β hκ (fun ℓ ↦ (R ℓ).cont_s₁) a V Y
  have hA3 := softFibreMean_forceSumAt (Nf := Nf) hs β hκ (fun ℓ ↦ (R ℓ).cont_s₂) a V
    (fun ℓ ↦ X ℓ * Y ℓ)
  rw [Finset.sum_congr rfl fun e' _ ↦
    congrArg (· * Y e') (hessFormAt_linkDelta_right G a β R V X e')]
  unfold hessFormAt
  rw [hA1, hA2, hA3, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  ring

/-- **`HCF4` (`hessFormAt_eq_sum_hessKernelAt`).** THE HESSIAN FORM AT A COARSE FIELD IS THE
    FORM OF ITS KERNEL: `H_V(X, Y) = Σ_{e'} (Σ_e K_V(e', e) X_e) Y_{e'}`. -/
theorem hessFormAt_eq_sum_hessKernelAt (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    [∀ μ, NeZero (Nf μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G) (X Y : Link4D Nc → ℝ) :
    hessFormAt G a β Nf R V X Y =
      ∑ e' : Link4D Nc, (∑ e : Link4D Nc, hessKernelAt G a β Nf R V e' e * X e) * Y e' := by
  rw [hessFormAt_eq_sum_right G hs a β R V X Y]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  rw [hessFormAt_comm G a β R V X (linkDelta e'),
    hessFormAt_eq_sum_right G hs a β R V (linkDelta e') X]
  rfl

/-- **`HCF4` (`hessKernelAt_eq`).** THE KERNEL AT A COARSE FIELD IN THE FIBRE'S WORDS: minus the
    fibre covariance of the two kernel forces at the values of the coarse field, minus the
    fibre mean of the second force on the diagonal. -/
theorem hessKernelAt_eq (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (a β : ℝ) (R : Link4D Nc → OneParamRegular G s) (V : Link4D Nc → G)
    (e e' : Link4D Nc) :
    hessKernelAt G a β Nf R V e e' =
      -(softFibreMean G s β
            (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
            (fun U ↦ stapledLinkAct (R e).s₁ a U e (V e) *
              stapledLinkAct (R e').s₁ a U e' (V e')) -
          softFibreMean G s β
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
              (fun U ↦ stapledLinkAct (R e).s₁ a U e (V e)) *
            softFibreMean G s β
              (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
              (fun U ↦ stapledLinkAct (R e').s₁ a U e' (V e'))) -
        (if e' = e then 1 else 0) * softFibreMean G s β
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
          (fun U ↦ stapledLinkAct (R e').s₂ a U e' (V e')) := by
  unfold hessKernelAt
  rw [hessFormAt_linkDelta_right G a β R V (linkDelta e) e']
  have h1 : (fun U : Link4D Nf → G ↦
        forceSumAt (fun ℓ ↦ (R ℓ).s₁) a V (linkDelta e) U *
          stapledLinkAct (R e').s₁ a U e' (V e')) =
      fun U ↦ stapledLinkAct (R e).s₁ a U e (V e) *
        stapledLinkAct (R e').s₁ a U e' (V e') := by
    funext U
    rw [forceSumAt_linkDelta]
  have h2 : forceSumAt (Nf := Nf) (fun ℓ ↦ (R ℓ).s₁) a V (linkDelta e) =
      fun U ↦ stapledLinkAct (R e).s₁ a U e (V e) :=
    funext fun U ↦ forceSumAt_linkDelta (fun ℓ ↦ (R ℓ).s₁) a V e U
  rw [h1, h2]
  rfl

/-! ## Section 5 (`HCF5`). On the matrix range: the entry at two different links is a one-rung
covariance at the coarse field -/

/-- **`HCF5` (`softFibreMean_matrixRange_eq_oneRung_at`).** The fibre mean on the matrix range
    at the image of a coarse field of the group is the one-rung mean on the group, over all
    the fine links, at that coarse field, of the function read through the map onto the
    range. -/
theorem softFibreMean_matrixRange_eq_oneRung_at {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (a β : ℝ)
    (Vc : Link4D Nc → G)
    {F : (Link4D Nf → carrierRange L) → ℝ} (hF : Continuous F) (U : Link4D Nf → G) :
    softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          U_H (fun ℓ ↦ carrierOnto L (Vc ℓ))) F =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β (fun _ ↦ True)
        (fun U' ↦ F (fun ℓ ↦ carrierOnto L (U' ℓ))) Vc U := by
  have hker : ∀ U' : Link4D Nf → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a U' Vc =
        stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          (fun ℓ ↦ carrierOnto L (U' ℓ)) (fun ℓ ↦ carrierOnto L (Vc ℓ)) := fun U' ↦
    stapledBlockKer_carrierOnto_eq L a U' Vc
  have hκc : Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_H
        (fun ℓ ↦ carrierOnto L (Vc ℓ))) :=
    continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc)
      (continuous_matrixPlaq L) a _
  have hprod : Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_H
        (fun ℓ ↦ carrierOnto L (Vc ℓ)) * F U_H) := hκc.mul hF
  rw [stepSetCondExpect_true_eq_softFibreMean G L.carrier.continuous_wilsonPlaq a β _ _ U]
  unfold softFibreMean
  dsimp only
  rw [← ymExpect4D_carrierOnto L (N := Nf) β hprod,
    ← ymExpect4D_carrierOnto L (N := Nf) β hκc]
  simp only [hker]

/-- **`HCF5` (`hessKernelAt_offDiag_eq_oneRung`).** THE ENTRY OF THE HESSIAN KERNEL AT TWO
    DIFFERENT COARSE LINKS, AT EVERY COARSE FIELD: on the matrix range of a simple group, at
    the image of a coarse field `Vc` of the group and for a field `Xf` of tangent vectors, the
    entry is minus the covariance of the two kernel forces, each at the value of the coarse
    field at its link, under the one-rung mean of the whole lattice at `Vc`. -/
theorem hessKernelAt_offDiag_eq_oneRung {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (a β : ℝ)
    (Xf : Link4D Nc → rangeTangent L) (Vc : Link4D Nc → G) (e e' : Link4D Nc)
    (hne : e' ≠ e) (U : Link4D Nf → G) :
    hessKernelAt (carrierRange L) a β Nf (fun ℓ ↦ simpleGroupOneParamRegular L (Xf ℓ))
        (fun ℓ ↦ carrierOnto L (Vc ℓ)) e e' =
      -(stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β (fun _ ↦ True)
            (fun U' ↦
              stapledLinkAct (trPair L ((Xf e).1 * 1)) a (fun ℓ ↦ carrierOnto L (U' ℓ)) e
                  (carrierOnto L (Vc e)) *
                stapledLinkAct (trPair L ((Xf e').1 * 1)) a (fun ℓ ↦ carrierOnto L (U' ℓ)) e'
                  (carrierOnto L (Vc e')))
            Vc U -
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β (fun _ ↦ True)
              (fun U' ↦
                stapledLinkAct (trPair L ((Xf e).1 * 1)) a (fun ℓ ↦ carrierOnto L (U' ℓ)) e
                  (carrierOnto L (Vc e)))
              Vc U *
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β (fun _ ↦ True)
              (fun U' ↦
                stapledLinkAct (trPair L ((Xf e').1 * 1)) a (fun ℓ ↦ carrierOnto L (U' ℓ)) e'
                  (carrierOnto L (Vc e')))
              Vc U) := by
  have hs1 : ∀ ℓ : Link4D Nc,
      (simpleGroupOneParamRegular L (Xf ℓ)).s₁ = trPair L ((Xf ℓ).1 * 1) := fun _ ↦ rfl
  have h0 : (if e' = e then (1 : ℝ) else 0) = 0 := by simp [hne]
  have hc : ∀ ℓ : Link4D Nc, Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledLinkAct (trPair L ((Xf ℓ).1 * 1)) a U_H ℓ (carrierOnto L (Vc ℓ))) := fun ℓ ↦
    continuous_stapledLinkAct_fineField (continuous_trPair L ((Xf ℓ).1 * 1)) a ℓ _
  have hcc : Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledLinkAct (trPair L ((Xf e).1 * 1)) a U_H e (carrierOnto L (Vc e)) *
        stapledLinkAct (trPair L ((Xf e').1 * 1)) a U_H e' (carrierOnto L (Vc e'))) :=
    (hc e).mul (hc e')
  rw [hessKernelAt_eq, h0, zero_mul, sub_zero, hs1 e, hs1 e',
    softFibreMean_matrixRange_eq_oneRung_at L a β Vc hcc U,
    softFibreMean_matrixRange_eq_oneRung_at L a β Vc (hc e) U,
    softFibreMean_matrixRange_eq_oneRung_at L a β Vc (hc e') U]

end

end Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D
