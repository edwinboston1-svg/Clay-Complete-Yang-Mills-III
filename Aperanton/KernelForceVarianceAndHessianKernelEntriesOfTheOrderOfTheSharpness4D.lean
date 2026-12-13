/-
  Aperanton.KernelForceVarianceAndHessianKernelEntriesOfTheOrderOfTheSharpness4D
  The variance of the kernel force of one coarse link under the fibre at the unit coarse field
  is of the order of the kernel's sharpness `a_ker β`, and so is every entry of the Hessian
  kernel of the integrated slice, up to a term that falls geometrically with a radius that may
  be taken up to a constant times the coupling.
-/
import Aperanton.SecondMomentOfATwoBlockPickupAtEveryOutsideWithPockets4D
import Aperanton.HessianKernelBoundAtEveryDistanceFromOneFixedBall4D
import Aperanton.IntegratedSliceSofteningByOneLinkFlowCramerRao4D

set_option linter.style.header false

/-!
# The variance of a kernel force and the entries of the Hessian kernel: the order `a_ker β`

## What it binds

The fibre mean `softFibreMean` and the fibre variance `softFibreVar` of Wilson's measure weighted
by the stapled kernel at the unit coarse field, on the matrix range of the carrier; the kernel
force `stapledLinkAct (trPair L A) a U_H e 1` of a coarse link (root 1052); the Hessian kernel
`hessKernel` of the integrated slice (root 1050) with its formula in the fibre means
(`hessKernel_eq`); the one-rung mean of the whole lattice (root 1054); the second moment of a
two-block pickup at every outside (root 1190,
`oneRung_twoBlockCore_secondMoment_all_outsides`).

## What it proves

* `KFV0` (`softFibreMean_add`, `softFibreMean_const`, `softFibreMean_sq_sub_const`,
  `softFibreMean_mul_sub_const`, `softFibreVar_le_secondMoment_sub_const`,
  `softFibreMean_cov_sq_le`). The fibre mean is
  additive; the fibre variance is at most the second moment about any number; THE SQUARE OF A
  FIBRE COVARIANCE IS AT MOST THE PRODUCT OF THE TWO FIBRE VARIANCES.
* `KFV1` (`kernelForce_secondMoment_all_outsides`). THE SECOND MOMENT OF A KERNEL FORCE AT
  EVERY OUTSIDE: on every doubled torus, for a slice that holds the ball of radius
  `m + 1 + D₀ + 4`, a coarse field with small plaquettes four cells further and `β ≥ β_c`,
  there is a number `c` with
  `stepSetCondExpect S ((F − c)²) ≤ (15 |a| ‖A‖)² / κ + ε₁² +
  (2 |a| entrySum A)² (2 (m + 1) + 9)⁴ exp(−c_gain β / 4)` at every outside.
* `KFV2` (`kernelForce_fibreVar_unit_le`). THE FIBRE VARIANCE AT THE UNIT COARSE FIELD: the
  variance of the kernel force of the coarse link `(z₀, μ)` of sharpness `a_ker β` under the
  fibre of the whole lattice has the bound of `KFV1`, for every cushion `m` and `β ≥ β_c`.
* `KFV3` (`abs_hessKernel_le_of_fibreVar_le`). FROM a bound `B` of the fibre variances of the
  kernel forces of two coarse links: `|hessKernel e e'| ≤ B`, plus `|a| entrySum (X X)` on the
  diagonal (the mean of the second force).
* `KFV4` (`hessKernel_abs_le_orderOfSharpness`). THE ENTRIES OF THE HESSIAN KERNEL IN CLOSED
  FORM: there are `c_sw, β_sh, C_v, θ_v` (`θ_v < 1`, free of the coupling and of the
  torus) such that on every doubled torus, for every radius `1 ≤ ρ ≤ c_sw β`, every `β ≥ β_sh`,
  every tangent vector `X` and EVERY two coarse links `e`, `e'`:
  `|hessKernel e e'| ≤ V₁ (a_ker β) ‖X‖² + (a_ker β)² (‖X‖ + E)² C_v θ_v^ρ`, plus
  `(a_ker β) entrySum (X X)` when `e' = e`; `V₁ = 1800 a_ker / min(1/364, a_ker/64)`.

## How it meets the other roots

Roots 1057, 1063 and 1178 bound the entries of the Hessian kernel by the square of the
sharpness: `(a_ker β)² E (F + E) C_sh θ_sh^ρ` beyond a ball, and `(a_ker β)²` times a constant
inside it. `KFV4` bounds every entry, at every distance, by a multiple of `a_ker β` up to a
term of the form of root 1057's that is taken at a radius of the order of `β`. The stiffness of
the integrated slice and its second number `r` (roots 1186, 1187) are moments of these entries.
This is the item "the order `β` for `β²`" of Task B1 (the plan page's entry of 2026-12-11
06:1x): the variance of the force of one coarse link under the fibre is at most a constant
times `a_ker β`. The count read from root 961 stays seven.

## Its strength

`KFV0` and `KFV3` hold on every compact group and for every numbers; `KFV1`, `KFV2`, `KFV4`
with no hypothesis beyond `0 < a_ker ≤ 1 / (10¹⁷ d²)` and `β ≥ β_c`. `KFV4` bounds every
entry by one number: it carries no decay in the distance of the two links at the order
`a_ker β`; the decay at the order `(a_ker β)²` is root 1057's.

## The domain of the theorems

`KFV0`: every compact second countable Hausdorff group, every continuous positive weight,
every continuous functions. `KFV1`, `KFV2`, `KFV4`: every compact connected simple Lie group,
every doubled four-dimensional torus. `KFV3`: the matrix range of every such group, every
sharpness and coupling.
-/

set_option autoImplicit false

namespace Aperanton.KernelForceVarianceAndHessianKernelEntriesOfTheOrderOfTheSharpness4D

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
open Aperanton.HessianKernelBoundAtEveryDistanceFromOneFixedBall4D
open Aperanton.SecondMomentOfATwoBlockPickupAtEveryOutsideWithPockets4D
open Aperanton.IntegratedSliceSofteningByOneLinkFlowCramerRao4D (softFibreMean_cauchy_schwarz)
open private annulusShellDim4D_zero_le_oswp3 poly_pow_le_const_mul_mid_pow_oswp3 from
  Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

noncomputable section

/-! ## Section 0 (`KFV0`). The fibre mean: additivity, variance and covariance -/

/-- **`KFV0` (`softFibreMean_add`).** The fibre mean of a sum of two continuous functions is
    the sum of the fibre means. -/
theorem softFibreMean_add {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ F H : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hF : Continuous F) (hH : Continuous H) :
    softFibreMean G s β κ (fun U ↦ F U + H U) =
      softFibreMean G s β κ F + softFibreMean G s β κ H := by
  have hfun : (fun U : Link4D N → G ↦ κ U * (F U + H U)) =
      fun U ↦ κ U * F U + κ U * H U := by
    funext U
    ring
  change ymExpect4D G s β N (fun U ↦ κ U * (F U + H U)) / ymExpect4D G s β N κ =
    ymExpect4D G s β N (fun U ↦ κ U * F U) / ymExpect4D G s β N κ +
      ymExpect4D G s β N (fun U ↦ κ U * H U) / ymExpect4D G s β N κ
  rw [hfun, WilsonTimeSymmetries4D.ymExpect4D_add G hs β N (F := fun U ↦ κ U * F U)
    (F' := fun U ↦ κ U * H U) (hκ.mul hF) (hκ.mul hH), add_div]

/-- **`KFV0` (`softFibreMean_const`).** The fibre mean of a constant is the constant. -/
theorem softFibreMean_const {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) (c : ℝ) :
    softFibreMean G s β κ (fun _ ↦ c) = c := by
  have hD : 0 < ymExpect4D G s β N κ := ymExpect4D_pos_of_pos hs β hκ hκpos
  have hfun : (fun U : Link4D N → G ↦ κ U * c) = fun U ↦ c * κ U := by
    funext U
    ring
  change ymExpect4D G s β N (fun U ↦ κ U * c) / ymExpect4D G s β N κ = c
  rw [hfun, WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N c κ, mul_div_assoc,
    div_self hD.ne', mul_one]

/-- **`KFV0` (`softFibreMean_sq_sub_const`).** The fibre mean of `(F − c)²`. -/
theorem softFibreMean_sq_sub_const {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ F : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) (hF : Continuous F) (c : ℝ) :
    softFibreMean G s β κ (fun U ↦ (F U - c) ^ 2) =
      softFibreMean G s β κ (fun U ↦ F U ^ 2) + (-2 * c) * softFibreMean G s β κ F +
        c ^ 2 := by
  have hexp : (fun U : Link4D N → G ↦ (F U - c) ^ 2) =
      fun U ↦ (F U ^ 2 + (-2 * c) * F U) + c ^ 2 := by
    funext U
    ring
  rw [hexp,
    softFibreMean_add hs β hκ (F := fun U ↦ F U ^ 2 + (-2 * c) * F U) (H := fun _ ↦ c ^ 2)
      ((hF.pow 2).add (continuous_const.mul hF)) continuous_const,
    softFibreMean_const hs β hκ hκpos (c ^ 2),
    softFibreMean_add hs β hκ (F := fun U ↦ F U ^ 2) (H := fun U ↦ (-2 * c) * F U)
      (hF.pow 2) (continuous_const.mul hF),
    softFibreMean_const_mul s β κ (-2 * c) F]

/-- **`KFV0` (`softFibreMean_mul_sub_const`).** The fibre mean of `(F − c) (H − d)`. -/
theorem softFibreMean_mul_sub_const {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ F H : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) (hF : Continuous F) (hH : Continuous H) (c d : ℝ) :
    softFibreMean G s β κ (fun U ↦ (F U - c) * (H U - d)) =
      softFibreMean G s β κ (fun U ↦ F U * H U) +
          ((-d) * softFibreMean G s β κ F + (-c) * softFibreMean G s β κ H) + c * d := by
  have hexp : (fun U : Link4D N → G ↦ (F U - c) * (H U - d)) =
      fun U ↦ (F U * H U + ((-d) * F U + (-c) * H U)) + c * d := by
    funext U
    ring
  rw [hexp,
    softFibreMean_add hs β hκ
      (F := fun U ↦ F U * H U + ((-d) * F U + (-c) * H U)) (H := fun _ ↦ c * d)
      ((hF.mul hH).add ((continuous_const.mul hF).add (continuous_const.mul hH)))
      continuous_const,
    softFibreMean_const hs β hκ hκpos (c * d),
    softFibreMean_add hs β hκ (F := fun U ↦ F U * H U)
      (H := fun U ↦ (-d) * F U + (-c) * H U) (hF.mul hH)
      ((continuous_const.mul hF).add (continuous_const.mul hH)),
    softFibreMean_add hs β hκ (F := fun U ↦ (-d) * F U) (H := fun U ↦ (-c) * H U)
      (continuous_const.mul hF) (continuous_const.mul hH),
    softFibreMean_const_mul s β κ (-d) F, softFibreMean_const_mul s β κ (-c) H]

/-- **`KFV0` (`softFibreVar_le_secondMoment_sub_const`).** The fibre variance is at most the
    second moment about any number. -/
theorem softFibreVar_le_secondMoment_sub_const {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ F : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) (hF : Continuous F) (c : ℝ) :
    softFibreVar G s β κ F ≤ softFibreMean G s β κ (fun U ↦ (F U - c) ^ 2) := by
  rw [softFibreMean_sq_sub_const hs β hκ hκpos hF c]
  unfold softFibreVar
  nlinarith [sq_nonneg (softFibreMean G s β κ F - c)]

/-- **`KFV0` (`softFibreMean_cov_sq_le`).** THE SQUARE OF A FIBRE COVARIANCE IS AT MOST THE
    PRODUCT OF THE TWO FIBRE VARIANCES. -/
theorem softFibreMean_cov_sq_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) {κ F H : (Link4D N → G) → ℝ} (hκ : Continuous κ)
    (hκpos : ∀ U, 0 < κ U) (hF : Continuous F) (hH : Continuous H) :
    (softFibreMean G s β κ (fun U ↦ F U * H U) -
        softFibreMean G s β κ F * softFibreMean G s β κ H) ^ 2 ≤
      softFibreVar G s β κ F * softFibreVar G s β κ H := by
  obtain ⟨mF, hmF⟩ : ∃ m : ℝ, m = softFibreMean G s β κ F := ⟨_, rfl⟩
  obtain ⟨mH, hmH⟩ : ∃ m : ℝ, m = softFibreMean G s β κ H := ⟨_, rfl⟩
  have hcs := softFibreMean_cauchy_schwarz hs β hκ hκpos
    (F := fun U ↦ F U - mF) (H := fun U ↦ H U - mH)
    (hF.sub continuous_const) (hH.sub continuous_const)
  rw [softFibreMean_mul_sub_const hs β hκ hκpos hF hH mF mH,
    softFibreMean_sq_sub_const hs β hκ hκpos hF mF,
    softFibreMean_sq_sub_const hs β hκ hκpos hH mH, ← hmF, ← hmH] at hcs
  unfold softFibreVar
  rw [← hmF, ← hmH]
  calc (softFibreMean G s β κ (fun U ↦ F U * H U) - mF * mH) ^ 2
      = (softFibreMean G s β κ (fun U ↦ F U * H U) + (-mH * mF + -mF * mH) + mF * mH) ^ 2 := by
        ring
    _ ≤ (softFibreMean G s β κ (fun U ↦ F U ^ 2) + -2 * mF * mF + mF ^ 2) *
          (softFibreMean G s β κ (fun U ↦ H U ^ 2) + -2 * mH * mH + mH ^ 2) := hcs
    _ = (softFibreMean G s β κ (fun U ↦ F U ^ 2) - mF ^ 2) *
          (softFibreMean G s β κ (fun U ↦ H U ^ 2) - mH ^ 2) := by ring

/-! ## Section 1 (`KFV1`). The second moment of a kernel force at every outside -/

/-- **`KFV1` (`kernelForce_secondMoment_all_outsides`).** THE SECOND MOMENT OF A KERNEL FORCE
    AT EVERY OUTSIDE: root 1190's second moment of a two-block pickup, for the link action of
    the pairing with a matrix `A` at the unit coarse link, with the chart Lipschitz constant
    `15 |a| ‖A‖` of root 1052 and the bound `|a| entrySum A`. -/
theorem kernelForce_secondMoment_all_outsides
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
        (z₀ : Site4D Nc) (μ : Fin 4) (m : ℕ)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_ball : ∀ e : Link4D Nf,
          e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
          fineBlock4D hNf e.1 ∈ concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4)) → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4) + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (a : ℝ),
        let D_0 := annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := (15 * |a| * frobNorm A) * chainSlopeConst κ ℓ_c lam₀ m / κ
        let Φ : (Link4D Nf → G) → ℝ := fun U' ↦
          stapledLinkAct (trPair L A) a (fun e ↦ carrierOnto L (U' e)) ((z₀, μ) : Link4D Nc) 1
        ∃ c : ℝ, |c| ≤ |a| * entrySum A ∧
          ∀ U : Link4D Nf → G,
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
                (fun U' ↦ (Φ U' - c) ^ 2) Vc U ≤
              (15 * |a| * frobNorm A) ^ 2 / κ + ε₁ ^ 2 +
                (2 * (|a| * entrySum A)) ^ 2 * (((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 *
                  Real.exp (-(c_gain * β / 4))) := by
  obtain ⟨r_sf, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, hsm⟩ :=
    oneRung_twoBlockCore_secondMoment_all_outsides L ha_pos ha_max
  refine ⟨r_sf, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ m S _ hS_ball Vc T_c hTc_nn hTc_le hVc β hβ A a
    D_0 κ ℓ_c lam₀ ε₁ Φ
  have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 := h2.trans (by norm_num)
  exact hsm hNf z₀ m S hS_ball Vc hTc_nn hTc_le hVc hβ
    (fun U_H : Link4D Nf → carrierRange L ↦
      stapledLinkAct (trPair L A) a U_H ((z₀, μ) : Link4D Nc) 1)
    (BΨ := |a| * entrySum A) (L_G := 15 * |a| * frobNorm A)
    (continuous_stapledLinkAct_fineField (continuous_trPair L A) a ((z₀, μ) : Link4D Nc) 1)
    (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg a)) (frobNorm_nonneg A))
    (fun U_H ↦ abs_stapledLinkAct_le (fun g ↦ abs_trPair_le L A g) a U_H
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
    (fun y y' hy hy' ↦ kernelForce_fatCore_chart_lipschitz L hNf z₀ μ m A a _ h1 hr16
      y y' hy hy')

/-! ## Section 2 (`KFV2`). The fibre variance of a kernel force at the unit coarse field -/

/-- **`KFV2` (`kernelForce_fibreVar_unit_le`).** THE FIBRE VARIANCE OF A KERNEL FORCE AT THE
    UNIT COARSE FIELD, on every doubled torus, for every cushion `m` and `β ≥ β_c`: the
    variance of the kernel force of sharpness `a_ker β` of the coarse link `(z₀, μ)`, under
    Wilson's measure of the whole fine lattice weighted by the stapled kernel at the unit
    coarse field, has the bound of `KFV1`. -/
theorem kernelForce_fibreVar_unit_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (c_gain β_c : ℝ), 0 < D₀ ∧ 0 < c_gain ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) (m : ℕ) {β : ℝ} (_hβ : β_c ≤ β)
        (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
        let D_0 := annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := (15 * |a_ker * β| * frobNorm A) * chainSlopeConst κ ℓ_c lam₀ m / κ
        softFibreVar (carrierRange L) (matrixPlaq L) β
            (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L)
              (a_ker * β) U_H (fun _ ↦ 1))
            (fun U_H ↦ stapledLinkAct (trPair L A) (a_ker * β) U_H
              ((z₀, μ) : Link4D Nc) 1) ≤
          (15 * |a_ker * β| * frobNorm A) ^ 2 / κ + ε₁ ^ 2 +
            (2 * (|a_ker * β| * entrySum A)) ^ 2 * (((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 *
              Real.exp (-(c_gain * β / 4))) := by
  obtain ⟨r_sf, D₀, c_gain, T_c_max, β_c, _, _, hD₀, hcg, hTc_pos, hβc, hkf⟩ :=
    kernelForce_secondMoment_all_outsides L ha_pos ha_max
  refine ⟨D₀, c_gain, β_c, hD₀, hcg, hβc, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ m β hβ A D_0 κ ℓ_c lam₀ ε₁
  have hplaq : ∀ P_c : Plaquette4D Nc,
      pairDeficit L.carrier.rep 1
        (plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) P_c) ≤ 0 := fun P_c ↦ by
    have h1' : plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) P_c = 1 := by
      simp [plaquetteHolonomy4D]
    rw [h1', pairDeficit_self]
  obtain ⟨c, _, hc⟩ := hkf hNf z₀ μ m (fun _ ↦ True) (fun _ _ _ ↦ trivial) (fun _ ↦ 1)
    (T_c := 0) le_rfl hTc_pos.le (fun P_c _ ↦ hplaq P_c) hβ A (a_ker * β)
  have hF_c : Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledLinkAct (trPair L A) (a_ker * β) U_H ((z₀, μ) : Link4D Nc) 1) :=
    continuous_stapledLinkAct_fineField (continuous_trPair L A) (a_ker * β)
      ((z₀, μ) : Link4D Nc) 1
  have hκc : Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) (a_ker * β) U_H
        (fun _ ↦ 1)) :=
    continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc)
      (continuous_matrixPlaq L) (a_ker * β) _
  have hκpos : ∀ U_H : Link4D Nf → carrierRange L,
      0 < stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) (a_ker * β)
        U_H (fun _ ↦ 1) := fun U_H ↦
    stapledBlockKer_pos (carrierRange L) (continuous_matrixPlaq L) (a_ker * β) U_H _
  have h1 := softFibreVar_le_secondMoment_sub_const (continuous_matrixPlaq L) β hκc hκpos
    hF_c c
  rw [softFibreMean_matrixRange_eq_oneRung L (a_ker * β) β
    (F := fun U_H ↦
      (stapledLinkAct (trPair L A) (a_ker * β) U_H ((z₀, μ) : Link4D Nc) 1 - c) ^ 2)
    ((hF_c.sub continuous_const).pow 2) (fun _ ↦ 1)] at h1
  exact h1.trans (hc (fun _ ↦ 1))

/-! ## Section 3 (`KFV3`). The entries of the Hessian kernel from the fibre variances -/

/-- **`KFV3` (`abs_hessKernel_le_of_fibreVar_le`).** FROM a bound `B` of the fibre variances of
    the kernel forces of two coarse links, the entry of the Hessian kernel at the two links is
    at most `B`, plus the bound `|a| entrySum (X X)` of the mean of the second force when the
    two links are equal. -/
theorem abs_hessKernel_le_of_fibreVar_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (a β : ℝ)
    (X : rangeTangent L) (e e' : Link4D Nc) {B : ℝ} (hB : 0 ≤ B)
    (hVe : softFibreVar (carrierRange L) (matrixPlaq L) β
        (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          U_H (fun _ ↦ 1))
        (fun U_H ↦ stapledLinkAct (trPair L (X.1 * 1)) a U_H e 1) ≤ B)
    (hVe' : softFibreVar (carrierRange L) (matrixPlaq L) β
        (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          U_H (fun _ ↦ 1))
        (fun U_H ↦ stapledLinkAct (trPair L (X.1 * 1)) a U_H e' 1) ≤ B) :
    |hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X) e e'| ≤
      B + (if e' = e then |a| * entrySum (X.1 * (X.1 * 1)) else 0) := by
  have hs1 : (simpleGroupOneParamRegular L X).s₁ = trPair L (X.1 * 1) := rfl
  have hs2 : (simpleGroupOneParamRegular L X).s₂ = trPair L (X.1 * (X.1 * 1)) := rfl
  have hc : ∀ ℓ : Link4D Nc, Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledLinkAct (trPair L (X.1 * 1)) a U_H ℓ 1) := fun ℓ ↦
    continuous_stapledLinkAct_fineField (continuous_trPair L (X.1 * 1)) a ℓ 1
  have hκc : Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U_H
        (fun _ ↦ 1)) :=
    continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc)
      (continuous_matrixPlaq L) a _
  have hκpos : ∀ U_H : Link4D Nf → carrierRange L,
      0 < stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
        U_H (fun _ ↦ 1) := fun U_H ↦
    stapledBlockKer_pos (carrierRange L) (continuous_matrixPlaq L) a U_H _
  have hcov := softFibreMean_cov_sq_le (continuous_matrixPlaq L) β hκc hκpos (hc e) (hc e')
  have hVe'0 := softFibreVar_nonneg (continuous_matrixPlaq L) β hκc hκpos (hc e')
  have hcov_abs : |softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          U_H (fun _ ↦ 1))
        (fun U_H ↦ stapledLinkAct (trPair L (X.1 * 1)) a U_H e 1 *
          stapledLinkAct (trPair L (X.1 * 1)) a U_H e' 1) -
      softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
            U_H (fun _ ↦ 1))
          (fun U_H ↦ stapledLinkAct (trPair L (X.1 * 1)) a U_H e 1) *
        softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
            U_H (fun _ ↦ 1))
          (fun U_H ↦ stapledLinkAct (trPair L (X.1 * 1)) a U_H e' 1)| ≤ B := by
    refine abs_le_of_sq_le_sq ?_ hB
    exact hcov.trans ((mul_le_mul hVe hVe' hVe'0 hB).trans_eq (by ring))
  have hsec : |softFibreMean (carrierRange L) (matrixPlaq L) β
        (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          U_H (fun _ ↦ 1))
        (fun U_H ↦ stapledLinkAct (trPair L (X.1 * (X.1 * 1))) a U_H e' 1)| ≤
      |a| * entrySum (X.1 * (X.1 * 1)) := by
    have hc2 : Continuous (fun U_H : Link4D Nf → carrierRange L ↦
        stapledLinkAct (trPair L (X.1 * (X.1 * 1))) a U_H e' 1) :=
      continuous_stapledLinkAct_fineField (continuous_trPair L (X.1 * (X.1 * 1))) a e' 1
    have hm2 : Measurable (fun U' : Link4D Nf → G ↦
        stapledLinkAct (trPair L (X.1 * (X.1 * 1))) a (fun ℓ ↦ carrierOnto L (U' ℓ)) e' 1) :=
      (hc2.comp (continuous_pi fun ℓ ↦
        (continuous_carrierOnto L).comp (continuous_apply ℓ))).measurable
    rw [softFibreMean_matrixRange_eq_oneRung L a β hc2 (fun _ ↦ 1)]
    exact abs_stepSetCondExpect_le G L.carrier.continuous_wilsonPlaq a β (fun _ ↦ True)
      hm2
      (fun U' ↦ abs_stapledLinkAct_le (fun g ↦ abs_trPair_le L (X.1 * (X.1 * 1)) g) a _ e' 1)
      (fun _ ↦ 1) (fun _ ↦ 1)
  rw [hessKernel_eq, hs1, hs2]
  by_cases h : e' = e
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ hsec)
    rw [abs_neg]
    exact hcov_abs
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, sub_zero, abs_neg, add_zero]
    exact hcov_abs

/-! ## Section 4 (`KFV4`). The entries of the Hessian kernel in closed form -/

/-- The arithmetic of the two small terms of the variance: the square of the slope term and the
    pocket term, each at most a power of `θ`. -/
private lemma small_terms_arith_kfv {A F E Tκ P ex Cs Cd r Cp θp rm : ℝ}
    (hF : 0 ≤ F) (hE : 0 ≤ E) (hP : 0 ≤ P) (hCs : 0 ≤ Cs) (hCd : 0 ≤ Cd)
    (hCp : 0 ≤ Cp) (hr : 0 < r) (hTκ0 : 0 ≤ Tκ) (hT : Tκ ≤ Cs * (Cd * P) * rm)
    (hex : ex ≤ rm * r) (hPr : P * (rm * r) ≤ Cp * θp) (hθ0 : 0 ≤ θp) (hθ1 : θp ≤ 1) :
    (15 * A * F * Tκ) ^ 2 + (2 * (A * E)) ^ 2 * (P * ex) ≤
      A ^ 2 * (F + E) ^ 2 * ((225 * Cs ^ 2 * Cd ^ 2 * Cp ^ 2 / r ^ 2 + 4 * Cp) * θp) := by
  have hCC : 0 ≤ Cs * Cd := mul_nonneg hCs hCd
  have hPrm : P * rm ≤ Cp * θp / r := by
    rw [le_div_iff₀ hr, mul_assoc]
    exact hPr
  have hY0 : 0 ≤ Cs * Cd * (Cp * θp / r) :=
    mul_nonneg hCC (div_nonneg (mul_nonneg hCp hθ0) hr.le)
  have hTY : Tκ ≤ Cs * Cd * (Cp * θp / r) := by
    have h1 : Cs * (Cd * P) * rm = Cs * Cd * (P * rm) := by ring
    rw [h1] at hT
    exact hT.trans (mul_le_mul_of_nonneg_left hPrm hCC)
  have hTsq : Tκ ^ 2 ≤ (Cs * Cd * (Cp * θp / r)) ^ 2 := pow_le_pow_left₀ hTκ0 hTY 2
  have hθsq : θp ^ 2 ≤ θp := by nlinarith only [hθ0, hθ1]
  have hYsq : (Cs * Cd * (Cp * θp / r)) ^ 2 ≤ Cs ^ 2 * Cd ^ 2 * Cp ^ 2 / r ^ 2 * θp := by
    have h1 : (Cs * Cd * (Cp * θp / r)) ^ 2 = Cs ^ 2 * Cd ^ 2 * Cp ^ 2 / r ^ 2 * θp ^ 2 := by
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left hθsq (by positivity)
  have hPex : P * ex ≤ Cp * θp := (mul_le_mul_of_nonneg_left hex hP).trans hPr
  have hK0 : 0 ≤ Cs ^ 2 * Cd ^ 2 * Cp ^ 2 / r ^ 2 * θp := by positivity
  have hAF : 0 ≤ (15 * A * F) ^ 2 := sq_nonneg _
  have hAE : 0 ≤ (2 * (A * E)) ^ 2 := sq_nonneg _
  have h1 : (15 * A * F * Tκ) ^ 2 ≤
      (15 * A * F) ^ 2 * (Cs ^ 2 * Cd ^ 2 * Cp ^ 2 / r ^ 2 * θp) := by
    have e1 : (15 * A * F * Tκ) ^ 2 = (15 * A * F) ^ 2 * Tκ ^ 2 := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left (hTsq.trans hYsq) hAF
  have h2 : (2 * (A * E)) ^ 2 * (P * ex) ≤ (2 * (A * E)) ^ 2 * (Cp * θp) :=
    mul_le_mul_of_nonneg_left hPex hAE
  have hFle : F ^ 2 ≤ (F + E) ^ 2 := pow_le_pow_left₀ hF (by linarith) 2
  have hEle : E ^ 2 ≤ (F + E) ^ 2 := pow_le_pow_left₀ hE (by linarith) 2
  have hCpθ : 0 ≤ Cp * θp := mul_nonneg hCp hθ0
  have h3 : (15 * A * F) ^ 2 * (Cs ^ 2 * Cd ^ 2 * Cp ^ 2 / r ^ 2 * θp) ≤
      A ^ 2 * (F + E) ^ 2 * (225 * (Cs ^ 2 * Cd ^ 2 * Cp ^ 2 / r ^ 2 * θp)) := by
    have e1 : (15 * A * F) ^ 2 * (Cs ^ 2 * Cd ^ 2 * Cp ^ 2 / r ^ 2 * θp) =
        A ^ 2 * F ^ 2 * (225 * (Cs ^ 2 * Cd ^ 2 * Cp ^ 2 / r ^ 2 * θp)) := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hFle (sq_nonneg A)) (by positivity)
  have h4 : (2 * (A * E)) ^ 2 * (Cp * θp) ≤ A ^ 2 * (F + E) ^ 2 * (4 * (Cp * θp)) := by
    have e1 : (2 * (A * E)) ^ 2 * (Cp * θp) = A ^ 2 * E ^ 2 * (4 * (Cp * θp)) := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hEle (sq_nonneg A)) (by positivity)
  calc (15 * A * F * Tκ) ^ 2 + (2 * (A * E)) ^ 2 * (P * ex)
      ≤ A ^ 2 * (F + E) ^ 2 * (225 * (Cs ^ 2 * Cd ^ 2 * Cp ^ 2 / r ^ 2 * θp)) +
          A ^ 2 * (F + E) ^ 2 * (4 * (Cp * θp)) :=
        add_le_add (h1.trans h3) (h2.trans h4)
    _ = A ^ 2 * (F + E) ^ 2 * ((225 * Cs ^ 2 * Cd ^ 2 * Cp ^ 2 / r ^ 2 + 4 * Cp) * θp) := by
        ring

/-- The arithmetic of the leading term: the square of the Lipschitz constant over the modulus
    of the chart density is a multiple of the sharpness. -/
private lemma main_term_arith_kfv {a_ker β F κ c_a : ℝ} (ha : 0 < a_ker) (hβ : 0 < β)
    (hc : 0 < c_a) (hκ : (β / 8) * c_a ≤ κ) :
    (15 * |a_ker * β| * F) ^ 2 / κ ≤ 1800 * a_ker / c_a * (a_ker * β) * F ^ 2 := by
  have hab : |a_ker * β| = a_ker * β := abs_of_nonneg (mul_nonneg ha.le hβ.le)
  have hlow : 0 < (β / 8) * c_a := mul_pos (by linarith) hc
  have h1 : (15 * |a_ker * β| * F) ^ 2 / κ ≤ (15 * |a_ker * β| * F) ^ 2 / ((β / 8) * c_a) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hlow hκ
  have h2 : (15 * |a_ker * β| * F) ^ 2 / ((β / 8) * c_a) =
      1800 * a_ker / c_a * (a_ker * β) * F ^ 2 := by
    have hβne : β ≠ 0 := hβ.ne'
    have hcne : c_a ≠ 0 := hc.ne'
    rw [hab]
    field_simp
    ring
  exact h1.trans_eq h2

/-- **`KFV4` (`hessKernel_abs_le_orderOfSharpness`).** THE ENTRIES OF THE HESSIAN KERNEL OF THE
    INTEGRATED SLICE ARE OF THE ORDER OF THE SHARPNESS, on every doubled torus, at the unit
    coarse field: for every radius `1 ≤ ρ ≤ c_sw β`, every `β ≥ β_sh`, every tangent vector `X`
    and every two coarse links. -/
theorem hessKernel_abs_le_orderOfSharpness
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (c_sw β_sh C_v θ_v : ℝ),
      0 < c_sw ∧ 1 ≤ β_sh ∧ 0 < C_v ∧ 0 < θ_v ∧ θ_v < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {ρ : ℕ} (_hρ : 1 ≤ ρ) {β : ℝ} (_hβ : β_sh ≤ β) (_hρ_sw : (ρ : ℝ) ≤ c_sw * β)
        (X : rangeTangent L) (e e' : Link4D Nc),
        |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
            e e'| ≤
          1800 * a_ker / sharpNonTreeCoercivityConst a_ker * (a_ker * β) *
              frobNorm (X.1 * 1) ^ 2 +
            (a_ker * β) ^ 2 * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
              (C_v * θ_v ^ ρ) +
            (if e' = e then a_ker * β * entrySum (X.1 * (X.1 * 1)) else 0) := by
  obtain ⟨D₀, c_gain, β_c, _, hcg_pos, hβc_1, hvar⟩ :=
    kernelForce_fibreVar_unit_le L ha_pos ha_max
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
  let C_v : ℝ := 225 * C_slope ^ 2 * C_dim ^ 2 * C_poly ^ 2 / r_clean ^ 2 + 4 * C_poly
  have hCv_pos : 0 < C_v := by
    have h1 : 0 ≤ 225 * C_slope ^ 2 * C_dim ^ 2 * C_poly ^ 2 / r_clean ^ 2 := by positivity
    have h2 : 0 < 4 * C_poly := by linarith only [hCpoly_pos]
    exact add_pos_of_nonneg_of_pos h1 h2
  refine ⟨c_gain / 8, β_c, C_v, θ_sh, div_pos hcg_pos (by norm_num), hβc_1, hCv_pos, hθ_pos,
    hθ_lt1, ?_⟩
  intro Nc Nf _ _ hNf ρ hρ β hβ hρ_sw X e e'
  obtain ⟨m, rfl⟩ : ∃ m, ρ = m + 1 := ⟨ρ - 1, by omega⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβc_1.trans hβ)
  have hE_nn : 0 ≤ entrySum (X.1 * 1) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hF_nn : 0 ≤ frobNorm (X.1 * 1) := frobNorm_nonneg _
  have hab : |a_ker * β| = a_ker * β := abs_of_nonneg (mul_nonneg ha_pos.le hβ_pos.le)
  -- the bound of the fibre variance of the kernel force of every coarse link
  have hB : ∀ (z₀ : Site4D Nc) (μ : Fin 4),
      softFibreVar (carrierRange L) (matrixPlaq L) β
          (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L)
            (a_ker * β) U_H (fun _ ↦ 1))
          (fun U_H ↦ stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) U_H
            ((z₀, μ) : Link4D Nc) 1) ≤
        1800 * a_ker / sharpNonTreeCoercivityConst a_ker * (a_ker * β) *
            frobNorm (X.1 * 1) ^ 2 +
          (a_ker * β) ^ 2 * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
            (C_v * θ_sh ^ (m + 1)) := by
    intro z₀ μ
    let κ : ℝ := kappaStapledChart L a_ker β
    let T : ℝ := chainSlopeConst κ (annulusCleanCrossConst L (a_ker * β) β)
      ((72 * Real.sqrt (L.repDim : ℝ) * β + 480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) *
        Real.sqrt ((annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1) 0 : ℕ) : ℝ)) m
    let P : ℝ := ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4
    let ex : ℝ := Real.exp (-(c_gain * β / 4))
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
    have hv : softFibreVar (carrierRange L) (matrixPlaq L) β
          (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L)
            (a_ker * β) U_H (fun _ ↦ 1))
          (fun U_H ↦ stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) U_H
            ((z₀, μ) : Link4D Nc) 1) ≤
        (15 * |a_ker * β| * frobNorm (X.1 * 1)) ^ 2 / κ +
            ((15 * |a_ker * β| * frobNorm (X.1 * 1)) * T / κ) ^ 2 +
          (2 * (|a_ker * β| * entrySum (X.1 * 1))) ^ 2 * (P * ex) :=
      hvar hNf z₀ μ m hβ (X.1 * 1)
    have hκ_ge : (β / 8) * sharpNonTreeCoercivityConst a_ker ≤ κ := by
      have hkr : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
      change (β / 8) * sharpNonTreeCoercivityConst a_ker ≤
        (β / 8) * sharpNonTreeCoercivityConst a_ker + killingRatio L / 48
      linarith
    have hκ_pos : 0 < κ :=
      lt_of_lt_of_le (mul_pos (by linarith) hc_a_pos) hκ_ge
    have hmain := main_term_arith_kfv (F := frobNorm (X.1 * 1)) ha_pos hβ_pos hc_a_pos hκ_ge
    have hT_nn : 0 ≤ T / κ := by
      have hℓ_nn : 0 ≤ annulusCleanCrossConst L (a_ker * β) β := by
        unfold annulusCleanCrossConst
        have hc := (cleanStapledKerCrossConst_pos L).le
        positivity
      exact div_nonneg (chainSlopeConst_nonneg hκ_pos hℓ_nn (by positivity) m) hκ_pos.le
    have hex_r : ex ≤ r_clean ^ m * r_clean := by
      rw [← pow_succ]
      exact hexp_pow
    have hsmall0 := small_terms_arith_kfv (A := |a_ker * β|) (F := frobNorm (X.1 * 1))
      (E := entrySum (X.1 * 1)) (Tκ := T / κ) (P := P) (ex := ex) (Cs := C_slope)
      (Cd := C_dim) (r := r_clean) (Cp := C_poly) (θp := θ_sh ^ (m + 1)) (rm := r_clean ^ m)
      hF_nn hE_nn hP_nn hCslope_pos.le hCdim_nn hCpoly_pos.le hr_pos hT_nn hT_le hex_r hPr
      (pow_nonneg hθ_pos.le _) (pow_le_one₀ hθ_pos.le hθ_lt1.le)
    have hrew : (15 * |a_ker * β| * frobNorm (X.1 * 1)) * T / κ =
        15 * |a_ker * β| * frobNorm (X.1 * 1) * (T / κ) := mul_div_assoc _ _ _
    rw [hrew] at hv
    have hA_sq : |a_ker * β| ^ 2 = (a_ker * β) ^ 2 := sq_abs _
    rw [hA_sq] at hsmall0
    have hsmall : (15 * |a_ker * β| * frobNorm (X.1 * 1) * (T / κ)) ^ 2 +
          (2 * (|a_ker * β| * entrySum (X.1 * 1))) ^ 2 * (P * ex) ≤
        (a_ker * β) ^ 2 * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
          (C_v * θ_sh ^ (m + 1)) := hsmall0
    linarith only [hv, hmain, hsmall]
  have hBnn : 0 ≤ 1800 * a_ker / sharpNonTreeCoercivityConst a_ker * (a_ker * β) *
        frobNorm (X.1 * 1) ^ 2 +
      (a_ker * β) ^ 2 * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
        (C_v * θ_sh ^ (m + 1)) := by
    have h1 : 0 ≤ 1800 * a_ker / sharpNonTreeCoercivityConst a_ker * (a_ker * β) *
        frobNorm (X.1 * 1) ^ 2 := by positivity
    have h2 : 0 ≤ (a_ker * β) ^ 2 * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
        (C_v * θ_sh ^ (m + 1)) := by positivity
    linarith only [h1, h2]
  have h := abs_hessKernel_le_of_fibreVar_le L (a_ker * β) β X e e' hBnn
    (hB e.1 e.2) (hB e'.1 e'.2)
  rw [hab] at h
  exact h

end

end Aperanton.KernelForceVarianceAndHessianKernelEntriesOfTheOrderOfTheSharpness4D
