/-
  Aperanton.MomentsOfTheHessianKernelAtTheOrderOfTheSharpnessUpToDoublyExponentialSides4D
  The moments of the Hessian kernel of the integrated slice are multiples of the sharpness on
  every torus whose sides are at most doubly exponential in the coupling: the arithmetic that
  reads the bound of the moments with the decay below the pocket floor at a number of strides
  that the cap of the pockets admits.
-/
import Aperanton.MomentsOfTheHessianKernelUniformlyInTheTorusBelowThePocketFloor4D

set_option linter.style.header false

/-!
# The moments of the Hessian kernel at the order of the sharpness, up to doubly exponential sides

## What it binds

The bound of the moments of the Hessian kernel of the integrated slice with the decay below the
pocket floor (`hessMomentBoundUniform`, `hessKernel_moment_le_uniform`), the radius of the
strides (`strideRadius`), the weight of a ball (`ballMomentWeight`), the series of a power times
a geometric sequence (`powGeomSum`), the bound of the stiffness tensor by the second moment of a
kernel (`abs_stiffTensor_le`) and the bound of a power against an exponential
(`LorentzForwardTube4D.pow_mul_exp_neg_le`).

## What it proves

Write `a = a_ker β` for the sharpness, `R_J = strideRadius D₀ ⌈C_n β⌉₊ J` for the radius of `J`
strides and `c₄ = c_gain / 32`.

* `strideRadius_cast_le`: for `β ≥ 1`, `R_J ≤ 4 (D₀ + 2)(C_n + 10)(J + 1) β`.
* `ballMomentWeight_le_of_le`: the weight of a ball of radius at most `x`, `x ≥ 1`, is at most
  `81 · 4 ^ p · x ^ (p + 4)`.
* `hessMomentBoundUniform_le_orderOfSharpness`: THE ARITHMETIC OF THE MOMENT BOUND. For the
  constants of the bound and every `p` there are `β_T ≥ 1` and `C_T > 0` such that for every
  `β ≥ β_T` the numbers of strides `J₁ = ⌈β⌉₊` and
  `m = ⌈2 a + 4 p + 2 (p + 4) exp(c₄ β)⌉₊` satisfy the cap
  `(2 R_{J₁ + m} + 1)⁴ exp(−c_gain β / 4) ≤ 1 / 16`, and for every `F₁, E₁, E₂ ≥ 0` and every
  `S ≤ 4 ^ p exp(exp(c₄ β)) ^ (p + 4)`:
  `hessMomentBoundUniform … J₁ m S ≤ a C_T ((F₁ + E₁)² + E₂)`.
* `sum_centredNorm_pow_le_of_sides_le`: on a torus whose four sides are at most `B`, the `p`-th
  moment of the torus is at most `4 ^ p B ^ (p + 4)`.
* `exp_mul_le_exp_exp`: for every real `γ` there is `β₂` with `exp(γ β) ≤ exp(exp(c₄ β))` for
  `β ≥ β₂`.
* `hessKernel_moment_le_orderOfSharpness_of_sides_le_expExp`: THE MOMENTS. For every `p ≥ 1`
  there are `c₄`, `β_T`, `C_T`, free of the coupling and of the torus, such that on every
  doubled torus whose four coarse sides are at most `exp(exp(c₄ β))`, for `β ≥ β_T`, the `p`-th
  moment of the kernel of one direction is at most `a C_T ((F + E)² + E₂)`.
* `hessKernel_moment_le_orderOfSharpness_of_sides_le_exp`: the same on every torus whose sides
  are at most `exp(γ β)`, for every real `γ`.
* `abs_stiffTensor_hessKernel_le_of_sides_le_expExp`: every entry of the stiffness tensor at
  the first rung is at most `a C_T ((F + E)² + E₂) / 2` on those tori.

## How it meets the other roots

Root 1204 bounds the moments by `hessMomentBoundUniform` for every `J₁`, `m` under the cap of
the pockets and leaves the strides free; its fourth term carries the `p`-th moment of the torus
with the coefficient `4 a² E² (1/2)^(J₁ + m)`. Here the strides are chosen and the four terms
are read:

* the first term is `a` times a constant;
* the second term holds the pocket floor `exp(−c_f β)` against the weight of the ball of
  `J₁ = ⌈β⌉₊` strides, a polynomial of the degree `2 (p + 4)` in `β`;
* in the third term the stride `J₁ + i` holds `(1/2)^(J₁ + i) ≤ exp(−(J₁ + i) / 2)` against the
  weight of the ball of `J₁ + i + 1` strides, a polynomial in `J₁ + i` and `β`: the sum over `i`
  is at most a geometric series times `β ^ (p + 4) exp(−β / 4)`, and one more factor `a` is paid
  by that exponential;
* in the fourth term `m` is such that `a (1/2)^(J₁ + m) 4 ^ p exp(exp(c₄ β)) ^ (p + 4) ≤ 1`.

The cap admits these strides: `J₁ + m + 1 ≤ (2 a_ker + 6 p + 12) β exp(c₄ β)`, so the fourth
power of `2 R_{J₁ + m} + 1` is at most a constant times `β⁸ exp(c_gain β / 8)`, which
`exp(−c_gain β / 4)` pays for `β ≥ β_T`.

Root 1201 holds the moments with the pocket floor `exp(−c_f β)` as the coefficient of the
`p`-th moment of the torus: a multiple of the sharpness on the tori with
`Σ_z ‖z‖ ^ p ≤ exp(c_f β)`. Here the sides may be `exp(γ β)` for every `γ`, and
`exp(exp(c₄ β))`.

## Its strength

The unit coarse field of the first rung, as root 1204. The tori are those whose four coarse
sides are at most `exp(exp(c₄ β))`: a torus with a larger moment asks more strides than the cap
of the pockets of one group admits, and beyond the radius of the cap the stride groups hold
pockets. No statement of this module reaches those tori.

## The domain of the theorems

`L` a compact connected simple Lie group with its carrier, `Nf = 2 Nc`, `p ≥ 1`, `β ≥ β_T`,
`0 < a_ker ≤ 1 / (10¹⁷ d²)`.
-/

set_option autoImplicit false

namespace Aperanton.MomentsOfTheHessianKernelAtTheOrderOfTheSharpnessUpToDoublyExponentialSides4D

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
open Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton.ContinuumO4Restoration4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.HotOrbitAndSoftBlock4D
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
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.OneRungStrideGroupShieldForATwoBlockPickup4D
open Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D
open Aperanton.HessianKernelBoundAtEveryDistanceFromOneFixedBall4D
open Aperanton.SecondMomentOfATwoBlockPickupAtEveryOutsideWithPockets4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.MassCoefficientOfTheHessianFormIsAtMostTheFarLayerSum4D
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
open Aperanton.KernelForceVarianceAndHessianKernelEntriesOfTheOrderOfTheSharpness4D
open Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D
open Aperanton.MomentsOfTheHessianKernelAtTheOrderOfTheSharpness4D
open Aperanton.HessianKernelEntriesAndMomentsDownToThePocketFloor4D
open Aperanton.OneRungShieldInProductFormAcrossCleanStrideGroups4D
open Aperanton.HessianKernelEntriesHalvePerStrideUpToAnExponentialRadius4D
open Aperanton.MomentsOfTheHessianKernelUniformlyInTheTorusBelowThePocketFloor4D

noncomputable section

/-! ## Section 0 (`MDS0`). The arithmetic of the bound of the moments -/

/-- **`MDS0` (`strideRadius_cast_le`).** The radius of `J` strides with `⌈C_n β⌉₊` shells in a
    group is at most `4 (D₀ + 2)(C_n + 10)(J + 1) β`, for `β ≥ 1`. -/
theorem strideRadius_cast_le (D₀ : ℕ) {C_n β : ℝ} (hCn : 0 < C_n) (hβ : 1 ≤ β) (J : ℕ) :
    ((strideRadius D₀ ⌈C_n * β⌉₊ J : ℕ) : ℝ) ≤
      4 * ((D₀ : ℝ) + 2) * (C_n + 10) * ((J : ℝ) + 1) * β := by
  unfold strideRadius
  have hβ0 : 0 ≤ β := le_trans zero_le_one hβ
  have hn : ((⌈C_n * β⌉₊ : ℕ) : ℝ) ≤ C_n * β + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hCn.le hβ0)).le
  have hn9 : ((⌈C_n * β⌉₊ : ℕ) : ℝ) + 9 ≤ (C_n + 10) * β := by
    have e : (C_n + 10) * β = C_n * β + 10 * β := by ring
    rw [e]
    linarith only [hn, hβ]
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have h3 : 3 * (J : ℝ) + 1 ≤ 4 * ((J : ℝ) + 1) := by linarith only [hJ0]
  have hD : (0 : ℝ) ≤ (D₀ : ℝ) + 2 := by positivity
  have hn0 : (0 : ℝ) ≤ ((⌈C_n * β⌉₊ : ℕ) : ℝ) + 9 := by positivity
  push_cast
  calc ((D₀ : ℝ) + 2) * (3 * (J : ℝ) + 1) * (((⌈C_n * β⌉₊ : ℕ) : ℝ) + 9)
      ≤ ((D₀ : ℝ) + 2) * (4 * ((J : ℝ) + 1)) * ((C_n + 10) * β) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h3 hD) hn9 hn0
          (mul_nonneg hD (by linarith only [hJ0]))
    _ = 4 * ((D₀ : ℝ) + 2) * (C_n + 10) * ((J : ℝ) + 1) * β := by ring

/-- **`MDS0` (`ballMomentWeight_le_of_le`).** The weight of a ball of radius at most `x`,
    `x ≥ 1`, is at most `81 · 4 ^ p · x ^ (p + 4)`. -/
theorem ballMomentWeight_le_of_le (p : ℕ) {R : ℕ} {x : ℝ} (hx : 1 ≤ x) (hR : (R : ℝ) ≤ x) :
    ballMomentWeight p R ≤ 81 * 4 ^ p * x ^ (p + 4) := by
  unfold ballMomentWeight
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hx0 : (0 : ℝ) ≤ x := le_trans zero_le_one hx
  have h1 : (((2 * R + 1 : ℕ)) : ℝ) ≤ 3 * x := by
    push_cast
    linarith only [hR, hx]
  have h2 : 4 * (R : ℝ) ≤ 4 * x := by linarith only [hR]
  calc ((2 * R + 1 : ℕ) : ℝ) ^ 4 * (4 * (R : ℝ)) ^ p
      ≤ (3 * x) ^ 4 * (4 * x) ^ p :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4)
          (pow_le_pow_left₀ (mul_nonneg (by norm_num) hR0) h2 p)
          (pow_nonneg (mul_nonneg (by norm_num) hR0) p)
          (pow_nonneg (mul_nonneg (by norm_num) hx0) 4)
    _ = 81 * 4 ^ p * x ^ (p + 4) := by
        rw [mul_pow, mul_pow, pow_add]
        ring

/-- **`MDS0` (`hessMomentBoundUniform_le_orderOfSharpness`).** THE MOMENT BOUND WITH THE DECAY
    BELOW THE POCKET FLOOR IS A MULTIPLE OF THE SHARPNESS. For the constants of that bound
    (`C`, `θ`, `c_f`, `D`, the stride constants `D₀`, `C_n`, the rate `c_gain` of the cap) and
    every `p` there are `β_T ≥ 1` and `C_T > 0` such that for every `β ≥ β_T` there are numbers
    of strides `J₁`, `m` that the cap admits and for which, for every `F₁, E₁, E₂ ≥ 0` and every
    `S ≤ 4 ^ p exp(exp(c_gain β / 32)) ^ (p + 4)`, the bound at the sharpness `a_ker β` is at
    most `(a_ker β) C_T ((F₁ + E₁)² + E₂)`. The strides: `J₁ = ⌈β⌉₊` and
    `m = ⌈2 a_ker β + 4 p + 2 (p + 4) exp(c_gain β / 32)⌉₊`. -/
theorem hessMomentBoundUniform_le_orderOfSharpness (D₀ D p : ℕ)
    {a_ker C θ c_f C_n c_gain : ℝ} (ha : 0 < a_ker) (hC : 0 < C) (hθ0 : 0 < θ)
    (hcf : 0 < c_f) (hCn : 0 < C_n) (hcg : 0 < c_gain) :
    ∃ β_T C_T : ℝ, 1 ≤ β_T ∧ 0 < C_T ∧ ∀ β : ℝ, β_T ≤ β → ∃ J₁ m : ℕ,
      ((2 * strideRadius D₀ ⌈C_n * β⌉₊ (J₁ + m) + 1 : ℕ) : ℝ) ^ 4 *
          Real.exp (-(c_gain * β / 4)) ≤ 1 / 16 ∧
      ∀ F₁ E₁ E₂ S : ℝ, 0 ≤ F₁ → 0 ≤ E₁ → 0 ≤ E₂ →
        S ≤ 4 ^ p * Real.exp (Real.exp (c_gain / 32 * β)) ^ (p + 4) →
        hessMomentBoundUniform F₁ E₁ E₂ (a_ker * β) C θ c_f β D p
            (strideRadius D₀ ⌈C_n * β⌉₊) J₁ m S ≤
          (a_ker * β) * (C_T * ((F₁ + E₁) ^ 2 + E₂)) := by
  -- the constants
  obtain ⟨cR, hcR⟩ : ∃ x : ℝ, x = 4 * ((D₀ : ℝ) + 2) * (C_n + 10) := ⟨_, rfl⟩
  have hD₀0 : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg D₀
  have hcR1 : 1 ≤ cR := by
    rw [hcR]
    nlinarith [mul_nonneg hD₀0 hCn.le]
  have hcR0 : 0 ≤ cR := le_trans zero_le_one hcR1
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  obtain ⟨G, hG⟩ : ∃ x : ℝ, x = powGeomSum (p + 4) θ := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    rw [hG]
    unfold powGeomSum
    exact tsum_nonneg fun d ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg d) _) (pow_nonneg hθ0.le d)
  obtain ⟨M, hM⟩ : ∃ x : ℝ, x = max (2 * C) 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact le_max_right _ _
  have hM2 : 2 * C ≤ M := by rw [hM]; exact le_max_left _ _
  have hθD : 0 < θ ^ (D + 1) := pow_pos hθ0 _
  have h4p : (0 : ℝ) ≤ 81 * 4 ^ p := by positivity
  obtain ⟨K₁, hK₁⟩ : ∃ x : ℝ, x = M / θ ^ (D + 1) * (81 * 4 ^ p * G) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    exact mul_nonneg (div_nonneg (le_trans zero_le_one hM1) hθD.le) (mul_nonneg h4p hG0)
  obtain ⟨H₂, hH₂⟩ : ∃ x : ℝ, x = (((2 * (p + 4) : ℕ) : ℝ) / c_f) ^ (2 * (p + 4)) := ⟨_, rfl⟩
  have hH₂0 : 0 ≤ H₂ := by
    rw [hH₂]
    exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) hcf.le) _
  obtain ⟨K₂, hK₂⟩ : ∃ x : ℝ, x = C / θ * (81 * 4 ^ p * (3 * cR) ^ (p + 4)) * H₂ := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]
    exact mul_nonneg (mul_nonneg (div_nonneg hC.le hθ0.le)
      (mul_nonneg h4p (pow_nonneg (mul_nonneg (by norm_num) hcR0) _))) hH₂0
  obtain ⟨Cs, hCs⟩ : ∃ x : ℝ,
      x = (((p + 4 : ℕ) : ℝ) / (1 / 4)) ^ (p + 4) * Real.exp (1 / 2) := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by
    rw [hCs]
    exact mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) _)
      (Real.exp_pos _).le
  obtain ⟨H₃, hH₃⟩ : ∃ x : ℝ, x = (((p + 5 : ℕ) : ℝ) / (1 / 4)) ^ (p + 5) := ⟨_, rfl⟩
  have hH₃0 : 0 ≤ H₃ := by
    rw [hH₃]
    exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) _
  obtain ⟨K₃, hK₃⟩ : ∃ x : ℝ,
      x = 4 * a_ker * (81 * 4 ^ p * cR ^ (p + 4)) * Cs * 5 * H₃ := ⟨_, rfl⟩
  have hK₃0 : 0 ≤ K₃ := by
    rw [hK₃]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha.le)
      (mul_nonneg h4p (pow_nonneg hcR0 _))) hCs0) (by norm_num)) hH₃0
  obtain ⟨KJ, hKJ⟩ : ∃ x : ℝ, x = 2 * a_ker + 6 * (p : ℝ) + 12 := ⟨_, rfl⟩
  have hKJ1 : 1 ≤ KJ := by rw [hKJ]; linarith only [ha, hp0]
  obtain ⟨H₉, hH₉⟩ : ∃ x : ℝ, x = (((9 : ℕ) : ℝ) / (c_gain / 8)) ^ 9 := ⟨_, rfl⟩
  obtain ⟨β_c, hβ_c⟩ : ∃ x : ℝ, x = 16 * ((3 * (cR * KJ)) ^ 4 * H₉) := ⟨_, rfl⟩
  refine ⟨max 1 β_c, K₁ + K₂ + K₃ + 4, le_max_left _ _, by linarith only [hK₁0, hK₂0, hK₃0], ?_⟩
  intro β hβ
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβc : β_c ≤ β := (le_max_right _ _).trans hβ
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos hβ1
  have ha0 : 0 ≤ a_ker * β := mul_nonneg ha.le hβ0.le
  -- the exponential of the side and the numbers of strides
  obtain ⟨e4, he4⟩ : ∃ x : ℝ, x = Real.exp (c_gain / 32 * β) := ⟨_, rfl⟩
  have he41 : 1 ≤ e4 := by
    rw [he4]
    exact Real.one_le_exp (mul_nonneg (div_nonneg hcg.le (by norm_num)) hβ0.le)
  have he40 : 0 ≤ e4 := le_trans zero_le_one he41
  obtain ⟨Y, hY⟩ : ∃ x : ℝ,
      x = 2 * (a_ker * β) + 4 * (p : ℝ) + 2 * (((p : ℝ) + 4) * e4) := ⟨_, rfl⟩
  have hp4e : 0 ≤ ((p : ℝ) + 4) * e4 := mul_nonneg (by linarith only [hp0]) he40
  have hY0 : 0 ≤ Y := by rw [hY]; linarith only [ha0, hp0, hp4e]
  have hJ₁le : ((⌈β⌉₊ : ℕ) : ℝ) ≤ β + 1 := (Nat.ceil_lt_add_one hβ0.le).le
  have hJ₁ge : β ≤ ((⌈β⌉₊ : ℕ) : ℝ) := Nat.le_ceil β
  have hmle : ((⌈Y⌉₊ : ℕ) : ℝ) ≤ Y + 1 := (Nat.ceil_lt_add_one hY0).le
  have hmge : Y ≤ ((⌈Y⌉₊ : ℕ) : ℝ) := Nat.le_ceil Y
  -- the weight of the ball of `J` strides
  have hW : ∀ J : ℕ, ballMomentWeight p (strideRadius D₀ ⌈C_n * β⌉₊ J) ≤
      81 * 4 ^ p * (cR * ((J : ℝ) + 1) * β) ^ (p + 4) := fun J ↦ by
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    refine ballMomentWeight_le_of_le p ?_ ?_
    · have h1 : 1 ≤ cR * ((J : ℝ) + 1) := by nlinarith only [hcR1, hJ0]
      nlinarith only [h1, hβ1]
    · rw [hcR]
      exact strideRadius_cast_le D₀ hCn hβ1 J
  refine ⟨⌈β⌉₊, ⌈Y⌉₊, ?_, ?_⟩
  · -- the cap
    obtain ⟨w, hw⟩ : ∃ x : ℝ, x = β * e4 := ⟨_, rfl⟩
    have hw1 : β ≤ w := by rw [hw]; nlinarith only [hβ0, he41]
    have hw2 : 1 ≤ w := hβ1.trans hw1
    have hw3 : e4 ≤ w := by rw [hw]; nlinarith only [hβ1, he40]
    have h_a : a_ker * β ≤ a_ker * w := mul_le_mul_of_nonneg_left hw1 ha.le
    have h_p : (p : ℝ) ≤ (p : ℝ) * w := by nlinarith only [hp0, hw2]
    have h_e : ((p : ℝ) + 4) * e4 ≤ (p : ℝ) * w + 4 * w := by
      have h := mul_le_mul_of_nonneg_left hw3 (by linarith only [hp0] : (0 : ℝ) ≤ (p : ℝ) + 4)
      linarith only [h]
    have hKw : KJ * β * e4 = 2 * (a_ker * w) + 6 * ((p : ℝ) * w) + 12 * w := by
      rw [hKJ, hw]; ring
    have hJt : (((⌈β⌉₊ + ⌈Y⌉₊ : ℕ) : ℝ)) + 1 ≤ KJ * β * e4 := by
      rw [hKw]
      push_cast
      linarith only [hJ₁le, hmle, hY, h_a, h_p, h_e, hw1, hw2]
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = cR * (KJ * β * e4) * β := ⟨_, rfl⟩
    have hKβe : 1 ≤ KJ * β * e4 := by
      have h1 : 1 ≤ KJ * β := by nlinarith only [hKJ1, hβ1]
      nlinarith only [h1, he41]
    have hx1 : 1 ≤ x := by
      rw [hx]
      have h1 : 1 ≤ cR * (KJ * β * e4) := by nlinarith only [hcR1, hKβe]
      nlinarith only [h1, hβ1]
    have hR : ((strideRadius D₀ ⌈C_n * β⌉₊ (⌈β⌉₊ + ⌈Y⌉₊) : ℕ) : ℝ) ≤ x := by
      have h := strideRadius_cast_le D₀ hCn hβ1 (⌈β⌉₊ + ⌈Y⌉₊)
      rw [← hcR] at h
      rw [hx]
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hJt hcR0) hβ0.le)
    have hcast : (((2 * strideRadius D₀ ⌈C_n * β⌉₊ (⌈β⌉₊ + ⌈Y⌉₊) + 1 : ℕ)) : ℝ) ≤ 3 * x := by
      push_cast
      linarith only [hR, hx1]
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 4
    have hH := Aperanton.LorentzForwardTube4D.pow_mul_exp_neg_le
      (by positivity : (0 : ℝ) < c_gain / 8) hβ0.le 9
    rw [neg_mul, ← hH₉] at hH
    have he : Real.exp (-(c_gain / 8 * β)) = e4 ^ 4 * Real.exp (-(c_gain * β / 4)) := by
      rw [he4, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hA0 : 0 ≤ (3 * (cR * KJ)) ^ 4 :=
      pow_nonneg (mul_nonneg (by norm_num) (mul_nonneg hcR0 (le_trans zero_le_one hKJ1))) 4
    have hmain : (3 * x) ^ 4 * Real.exp (-(c_gain * β / 4)) ≤ 1 / 16 := by
      have e1 : (3 * x) ^ 4 * Real.exp (-(c_gain * β / 4)) =
          (3 * (cR * KJ)) ^ 4 * β ^ 8 * (e4 ^ 4 * Real.exp (-(c_gain * β / 4))) := by
        rw [hx]; ring
      rw [e1, ← he]
      have h1 := mul_le_mul_of_nonneg_left hH hA0
      have e2 : β * ((3 * (cR * KJ)) ^ 4 * β ^ 8 * Real.exp (-(c_gain / 8 * β))) =
          (3 * (cR * KJ)) ^ 4 * (β ^ 9 * Real.exp (-(c_gain / 8 * β))) := by ring
      have h2 : β * ((3 * (cR * KJ)) ^ 4 * β ^ 8 * Real.exp (-(c_gain / 8 * β))) ≤
          β * (1 / 16) := by
        rw [e2]
        rw [hβ_c] at hβc
        linarith only [h1, hβc]
      exact le_of_mul_le_mul_left h2 hβ0
    exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans hmain
  · intro F₁ E₁ E₂ S hF hE hE₂ hS
    obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = (F₁ + E₁) ^ 2 := ⟨_, rfl⟩
    have hQ0 : 0 ≤ Q := by rw [hQ]; exact sq_nonneg _
    have hEQ : E₁ ^ 2 ≤ Q := by
      rw [hQ]
      exact pow_le_pow_left₀ hE (by linarith only [hF]) 2
    have hE20 : 0 ≤ E₁ ^ 2 := sq_nonneg _
    unfold hessMomentBoundUniform
    rw [← hQ, ← hG]
    -- the first term: the decay at the order of the sharpness
    have hT1 : a_ker * β * ((2 * C * Q + E₂) / θ ^ (D + 1) * (81 * 4 ^ p * G)) ≤
        a_ker * β * (K₁ * (Q + E₂)) := by
      have hnum : 2 * C * Q + E₂ ≤ M * (Q + E₂) := by
        have h1 := mul_le_mul_of_nonneg_right hM2 hQ0
        have h2 := mul_le_mul_of_nonneg_right hM1 hE₂
        linarith only [h1, h2]
      have h3 : (2 * C * Q + E₂) / θ ^ (D + 1) * (81 * 4 ^ p * G) ≤
          M * (Q + E₂) / θ ^ (D + 1) * (81 * 4 ^ p * G) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum hθD.le)
          (mul_nonneg h4p hG0)
      have e : K₁ * (Q + E₂) = M * (Q + E₂) / θ ^ (D + 1) * (81 * 4 ^ p * G) := by
        rw [hK₁]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h3 ha0
    -- the second term: the floor on the ball of `J₁` strides
    have hT2 : a_ker * β * (C * Q) * (Real.exp (-(c_f * β)) / θ) *
          ballMomentWeight p (strideRadius D₀ ⌈C_n * β⌉₊ ⌈β⌉₊) ≤
        a_ker * β * (K₂ * Q) := by
      have hW₁ : ballMomentWeight p (strideRadius D₀ ⌈C_n * β⌉₊ ⌈β⌉₊) ≤
          81 * 4 ^ p * ((3 * cR) ^ (p + 4) * β ^ (2 * (p + 4))) := by
        refine (hW ⌈β⌉₊).trans ?_
        have hle : cR * (((⌈β⌉₊ : ℕ) : ℝ) + 1) * β ≤ 3 * cR * β ^ 2 := by
          have h1 : ((⌈β⌉₊ : ℕ) : ℝ) + 1 ≤ 3 * β := by linarith only [hJ₁le, hβ1]
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hcR0) hβ0.le
          have e : cR * (3 * β) * β = 3 * cR * β ^ 2 := by ring
          rw [e] at h2
          exact h2
        have h0 : 0 ≤ cR * (((⌈β⌉₊ : ℕ) : ℝ) + 1) * β :=
          mul_nonneg (mul_nonneg hcR0 (by positivity)) hβ0.le
        have h3 := pow_le_pow_left₀ h0 hle (p + 4)
        have e : (3 * cR * β ^ 2) ^ (p + 4) = (3 * cR) ^ (p + 4) * β ^ (2 * (p + 4)) := by
          rw [mul_pow, ← pow_mul]
        rw [e] at h3
        exact mul_le_mul_of_nonneg_left h3 h4p
      have hexp := Aperanton.LorentzForwardTube4D.pow_mul_exp_neg_le hcf hβ0.le (2 * (p + 4))
      rw [neg_mul, ← hH₂] at hexp
      have hpre : 0 ≤ a_ker * β * (C * Q) * (Real.exp (-(c_f * β)) / θ) :=
        mul_nonneg (mul_nonneg ha0 (mul_nonneg hC.le hQ0))
          (div_nonneg (Real.exp_pos _).le hθ0.le)
      have h1 := mul_le_mul_of_nonneg_left hW₁ hpre
      have e1 : a_ker * β * (C * Q) * (Real.exp (-(c_f * β)) / θ) *
            (81 * 4 ^ p * ((3 * cR) ^ (p + 4) * β ^ (2 * (p + 4)))) =
          a_ker * β * Q * (C / θ * (81 * 4 ^ p * (3 * cR) ^ (p + 4))) *
            (β ^ (2 * (p + 4)) * Real.exp (-(c_f * β))) := by ring
      have hpre2 : 0 ≤ a_ker * β * Q * (C / θ * (81 * 4 ^ p * (3 * cR) ^ (p + 4))) :=
        mul_nonneg (mul_nonneg ha0 hQ0) (mul_nonneg (div_nonneg hC.le hθ0.le)
          (mul_nonneg h4p (pow_nonneg (mul_nonneg (by norm_num) hcR0) _)))
      have h2 := mul_le_mul_of_nonneg_left hexp hpre2
      have e2 : a_ker * β * Q * (C / θ * (81 * 4 ^ p * (3 * cR) ^ (p + 4))) * H₂ =
          a_ker * β * (K₂ * Q) := by rw [hK₂]; ring
      rw [e1] at h1
      rw [e2] at h2
      exact h1.trans h2
    -- the third term: the halving strides up to `J₁ + m`
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
      linarith only [h]
    have hρ : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
      have h := Real.add_one_le_exp (1 / 4 : ℝ)
      have h54 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith only [h]
      rw [Real.exp_neg]
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 4) h54
      have e : ((5 / 4 : ℝ))⁻¹ = 4 / 5 := by norm_num
      rw [e] at h2
      exact h2
    obtain ⟨B₃, hB₃⟩ : ∃ x : ℝ,
        x = 81 * 4 ^ p * (cR ^ (p + 4) * β ^ (p + 4)) * Cs * Real.exp (-(1 / 4 * β)) :=
      ⟨_, rfl⟩
    have hB₃0 : 0 ≤ B₃ := by
      rw [hB₃]
      exact mul_nonneg (mul_nonneg (mul_nonneg h4p
        (mul_nonneg (pow_nonneg hcR0 _) (pow_nonneg hβ0.le _))) hCs0) (Real.exp_pos _).le
    have hterm : ∀ i : ℕ, (1 / 2 : ℝ) ^ (⌈β⌉₊ + i) *
          ballMomentWeight p (strideRadius D₀ ⌈C_n * β⌉₊ (⌈β⌉₊ + i + 1)) ≤
        B₃ * Real.exp (-(1 / 4 : ℝ)) ^ i := fun i ↦ by
      obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌈β⌉₊ + i := ⟨_, rfl⟩
      rw [← hj]
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hjβ : β + (i : ℝ) ≤ (j : ℝ) := by
        rw [hj]
        push_cast
        linarith only [hJ₁ge]
      -- the weight
      have hWj := hW (j + 1)
      have ecast : (((j + 1 : ℕ) : ℝ)) + 1 = (j : ℝ) + 2 := by push_cast; ring
      rw [ecast] at hWj
      have e1 : (cR * ((j : ℝ) + 2) * β) ^ (p + 4) =
          cR ^ (p + 4) * β ^ (p + 4) * ((j : ℝ) + 2) ^ (p + 4) := by
        rw [mul_pow, mul_pow]; ring
      rw [e1] at hWj
      -- the power of one half
      have hhj : (1 / 2 : ℝ) ^ j ≤ Real.exp (-(1 / 2)) ^ j :=
        pow_le_pow_left₀ (by norm_num) hhalf j
      have e2 : Real.exp (-(1 / 2)) ^ j =
          Real.exp (-(1 / 4 * ((j : ℝ) + 2))) * Real.exp (1 / 2) *
            Real.exp (-(1 / 4 * (j : ℝ))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hhelp := Aperanton.LorentzForwardTube4D.pow_mul_exp_neg_le
        (by norm_num : (0 : ℝ) < 1 / 4) (by linarith only [hj0] : (0 : ℝ) ≤ (j : ℝ) + 2) (p + 4)
      rw [neg_mul] at hhelp
      have hjexp : Real.exp (-(1 / 4 * (j : ℝ))) ≤
          Real.exp (-(1 / 4 * β)) * Real.exp (-(1 / 4 : ℝ)) ^ i := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith only [hjβ]
      -- the product
      have hj2 : 0 ≤ ((j : ℝ) + 2) ^ (p + 4) := pow_nonneg (by linarith only [hj0]) _
      have hcβ : 0 ≤ cR ^ (p + 4) * β ^ (p + 4) :=
        mul_nonneg (pow_nonneg hcR0 _) (pow_nonneg hβ0.le _)
      have step1 : (1 / 2 : ℝ) ^ j *
            ballMomentWeight p (strideRadius D₀ ⌈C_n * β⌉₊ (j + 1)) ≤
          Real.exp (-(1 / 2)) ^ j *
            (81 * 4 ^ p * (cR ^ (p + 4) * β ^ (p + 4) * ((j : ℝ) + 2) ^ (p + 4))) :=
        mul_le_mul hhj hWj (ballMomentWeight_nonneg p _) (pow_nonneg (Real.exp_pos _).le j)
      have e3 : Real.exp (-(1 / 2)) ^ j *
            (81 * 4 ^ p * (cR ^ (p + 4) * β ^ (p + 4) * ((j : ℝ) + 2) ^ (p + 4))) =
          81 * 4 ^ p * (cR ^ (p + 4) * β ^ (p + 4)) * Real.exp (1 / 2) *
            Real.exp (-(1 / 4 * (j : ℝ))) *
            (((j : ℝ) + 2) ^ (p + 4) * Real.exp (-(1 / 4 * ((j : ℝ) + 2)))) := by
        rw [e2]; ring
      have hpre : 0 ≤ 81 * 4 ^ p * (cR ^ (p + 4) * β ^ (p + 4)) * Real.exp (1 / 2) *
            Real.exp (-(1 / 4 * (j : ℝ))) :=
        mul_nonneg (mul_nonneg (mul_nonneg h4p hcβ) (Real.exp_pos _).le) (Real.exp_pos _).le
      have step2 := mul_le_mul_of_nonneg_left hhelp hpre
      have hpre3 : 0 ≤ 81 * 4 ^ p * (cR ^ (p + 4) * β ^ (p + 4)) * Real.exp (1 / 2) *
            (((p + 4 : ℕ) : ℝ) / (1 / 4)) ^ (p + 4) :=
        mul_nonneg (mul_nonneg (mul_nonneg h4p hcβ) (Real.exp_pos _).le)
          (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) _)
      have step3 := mul_le_mul_of_nonneg_left hjexp hpre3
      have e4' : 81 * 4 ^ p * (cR ^ (p + 4) * β ^ (p + 4)) * Real.exp (1 / 2) *
            Real.exp (-(1 / 4 * (j : ℝ))) * (((p + 4 : ℕ) : ℝ) / (1 / 4)) ^ (p + 4) =
          81 * 4 ^ p * (cR ^ (p + 4) * β ^ (p + 4)) * Real.exp (1 / 2) *
            (((p + 4 : ℕ) : ℝ) / (1 / 4)) ^ (p + 4) * Real.exp (-(1 / 4 * (j : ℝ))) := by ring
      have e5 : 81 * 4 ^ p * (cR ^ (p + 4) * β ^ (p + 4)) * Real.exp (1 / 2) *
            (((p + 4 : ℕ) : ℝ) / (1 / 4)) ^ (p + 4) *
            (Real.exp (-(1 / 4 * β)) * Real.exp (-(1 / 4 : ℝ)) ^ i) =
          B₃ * Real.exp (-(1 / 4 : ℝ)) ^ i := by
        rw [hB₃, hCs]; ring
      rw [e3] at step1
      rw [e4'] at step2
      rw [e5] at step3
      exact step1.trans (step2.trans step3)
    have hgeom : ∑ i ∈ Finset.range ⌈Y⌉₊, Real.exp (-(1 / 4 : ℝ)) ^ i ≤ 5 := by
      have h1 := geom_sum_mul_neg (Real.exp (-(1 / 4 : ℝ))) ⌈Y⌉₊
      have hs0 : 0 ≤ ∑ i ∈ Finset.range ⌈Y⌉₊, Real.exp (-(1 / 4 : ℝ)) ^ i :=
        Finset.sum_nonneg fun i _ ↦ pow_nonneg (Real.exp_pos _).le i
      have hpm : 0 ≤ Real.exp (-(1 / 4 : ℝ)) ^ ⌈Y⌉₊ := pow_nonneg (Real.exp_pos _).le _
      nlinarith only [h1, hs0, hpm, hρ]
    have hsum : ∑ i ∈ Finset.range ⌈Y⌉₊, (1 / 2 : ℝ) ^ (⌈β⌉₊ + i) *
          ballMomentWeight p (strideRadius D₀ ⌈C_n * β⌉₊ (⌈β⌉₊ + i + 1)) ≤ B₃ * 5 := by
      calc ∑ i ∈ Finset.range ⌈Y⌉₊, (1 / 2 : ℝ) ^ (⌈β⌉₊ + i) *
            ballMomentWeight p (strideRadius D₀ ⌈C_n * β⌉₊ (⌈β⌉₊ + i + 1))
          ≤ ∑ i ∈ Finset.range ⌈Y⌉₊, B₃ * Real.exp (-(1 / 4 : ℝ)) ^ i :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = B₃ * ∑ i ∈ Finset.range ⌈Y⌉₊, Real.exp (-(1 / 4 : ℝ)) ^ i := by
            rw [Finset.mul_sum]
        _ ≤ B₃ * 5 := mul_le_mul_of_nonneg_left hgeom hB₃0
    have hT3 : 4 * (a_ker * β) ^ 2 * E₁ ^ 2 *
          ∑ i ∈ Finset.range ⌈Y⌉₊, (1 / 2 : ℝ) ^ (⌈β⌉₊ + i) *
            ballMomentWeight p (strideRadius D₀ ⌈C_n * β⌉₊ (⌈β⌉₊ + i + 1)) ≤
        a_ker * β * (K₃ * E₁ ^ 2) := by
      have hpre : 0 ≤ 4 * (a_ker * β) ^ 2 * E₁ ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hE20
      have h1 := mul_le_mul_of_nonneg_left hsum hpre
      have hexp := Aperanton.LorentzForwardTube4D.pow_mul_exp_neg_le
        (by norm_num : (0 : ℝ) < 1 / 4) hβ0.le (p + 5)
      rw [neg_mul, ← hH₃] at hexp
      have e1 : 4 * (a_ker * β) ^ 2 * E₁ ^ 2 * (B₃ * 5) =
          a_ker * β * E₁ ^ 2 * (4 * a_ker * (81 * 4 ^ p * cR ^ (p + 4)) * Cs * 5) *
            (β ^ (p + 5) * Real.exp (-(1 / 4 * β))) := by
        rw [hB₃]; ring
      have hpre2 : 0 ≤ a_ker * β * E₁ ^ 2 * (4 * a_ker * (81 * 4 ^ p * cR ^ (p + 4)) * Cs * 5) :=
        mul_nonneg (mul_nonneg ha0 hE20) (mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (by norm_num) ha.le) (mul_nonneg h4p (pow_nonneg hcR0 _))) hCs0)
          (by norm_num))
      have h2 := mul_le_mul_of_nonneg_left hexp hpre2
      have e2 : a_ker * β * E₁ ^ 2 * (4 * a_ker * (81 * 4 ^ p * cR ^ (p + 4)) * Cs * 5) * H₃ =
          a_ker * β * (K₃ * E₁ ^ 2) := by rw [hK₃]; ring
      rw [e1] at h1
      rw [e2] at h2
      exact h1.trans h2
    -- the fourth term: the moment of the torus
    have hT4 : 4 * (a_ker * β) ^ 2 * E₁ ^ 2 * (1 / 2 : ℝ) ^ (⌈β⌉₊ + ⌈Y⌉₊) * S ≤
        a_ker * β * (4 * E₁ ^ 2) := by
      have hc0 : 0 ≤ 4 * (a_ker * β) ^ 2 * E₁ ^ 2 * (1 / 2 : ℝ) ^ (⌈β⌉₊ + ⌈Y⌉₊) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hE20)
          (pow_nonneg (by norm_num) _)
      have h1 := mul_le_mul_of_nonneg_left hS hc0
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        have h := Real.add_one_le_exp (1 : ℝ)
        linarith only [h]
      have h4e : (4 : ℝ) ≤ Real.exp 2 := by
        have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [e]
        nlinarith only [h2e]
      have hA : a_ker * β ≤ Real.exp (a_ker * β) := by
        have h := Real.add_one_le_exp (a_ker * β)
        linarith only [h]
      have hB : (1 / 2 : ℝ) ^ (⌈β⌉₊ + ⌈Y⌉₊) ≤
          Real.exp (((⌈β⌉₊ + ⌈Y⌉₊ : ℕ) : ℝ) * -(1 / 2)) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) hhalf _
      have hC4 : (4 : ℝ) ^ p ≤ Real.exp ((p : ℝ) * 2) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) h4e p
      have hD4 : Real.exp (Real.exp (c_gain / 32 * β)) ^ (p + 4) =
          Real.exp (((p + 4 : ℕ) : ℝ) * e4) := by
        rw [Real.exp_nat_mul, he4]
      have hkey : a_ker * β * (1 / 2 : ℝ) ^ (⌈β⌉₊ + ⌈Y⌉₊) *
          (4 ^ p * Real.exp (Real.exp (c_gain / 32 * β)) ^ (p + 4)) ≤ 1 := by
        rw [hD4]
        have h3 : a_ker * β * (1 / 2 : ℝ) ^ (⌈β⌉₊ + ⌈Y⌉₊) *
              (4 ^ p * Real.exp (((p + 4 : ℕ) : ℝ) * e4)) ≤
            Real.exp (a_ker * β) * Real.exp (((⌈β⌉₊ + ⌈Y⌉₊ : ℕ) : ℝ) * -(1 / 2)) *
              (Real.exp ((p : ℝ) * 2) * Real.exp (((p + 4 : ℕ) : ℝ) * e4)) :=
          mul_le_mul (mul_le_mul hA hB (pow_nonneg (by norm_num) _) (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_right hC4 (Real.exp_pos _).le)
            (mul_nonneg (pow_nonneg (by norm_num) _) (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        refine h3.trans ?_
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_one_iff.mpr
        push_cast
        have hJ0 : (0 : ℝ) ≤ ((⌈β⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith only [hmge, hY, hJ0]
      have e1 : 4 * (a_ker * β) ^ 2 * E₁ ^ 2 * (1 / 2 : ℝ) ^ (⌈β⌉₊ + ⌈Y⌉₊) *
            (4 ^ p * Real.exp (Real.exp (c_gain / 32 * β)) ^ (p + 4)) =
          a_ker * β * (4 * E₁ ^ 2) * (a_ker * β * (1 / 2 : ℝ) ^ (⌈β⌉₊ + ⌈Y⌉₊) *
            (4 ^ p * Real.exp (Real.exp (c_gain / 32 * β)) ^ (p + 4))) := by ring
      have hpre : 0 ≤ a_ker * β * (4 * E₁ ^ 2) :=
        mul_nonneg ha0 (mul_nonneg (by norm_num) hE20)
      have h2 := mul_le_mul_of_nonneg_left hkey hpre
      rw [mul_one] at h2
      rw [e1] at h1
      exact h1.trans h2
    -- the sum
    have hfin : a_ker * β * (K₁ * (Q + E₂)) + a_ker * β * (K₂ * Q) +
          a_ker * β * (K₃ * E₁ ^ 2) + a_ker * β * (4 * E₁ ^ 2) ≤
        a_ker * β * ((K₁ + K₂ + K₃ + 4) * (Q + E₂)) := by
      have hQE : Q ≤ Q + E₂ := by linarith only [hE₂]
      have h2 := mul_le_mul_of_nonneg_left hQE hK₂0
      have h3 := mul_le_mul_of_nonneg_left (hEQ.trans hQE) hK₃0
      have h4 : 4 * E₁ ^ 2 ≤ 4 * (Q + E₂) := by linarith only [hEQ, hQE]
      have hin : K₁ * (Q + E₂) + K₂ * Q + K₃ * E₁ ^ 2 + 4 * E₁ ^ 2 ≤
          (K₁ + K₂ + K₃ + 4) * (Q + E₂) := by
        have e : (K₁ + K₂ + K₃ + 4) * (Q + E₂) =
            K₁ * (Q + E₂) + K₂ * (Q + E₂) + K₃ * (Q + E₂) + 4 * (Q + E₂) := by ring
        rw [e]
        linarith only [h2, h3, h4]
      have h5 := mul_le_mul_of_nonneg_left hin ha0
      have e : a_ker * β * (K₁ * (Q + E₂) + K₂ * Q + K₃ * E₁ ^ 2 + 4 * E₁ ^ 2) =
          a_ker * β * (K₁ * (Q + E₂)) + a_ker * β * (K₂ * Q) +
            a_ker * β * (K₃ * E₁ ^ 2) + a_ker * β * (4 * E₁ ^ 2) := by ring
      rw [e] at h5
      exact h5
    exact (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4).trans hfin

/-! ## Section 1 (`MDS1`). The moments and the stiffness tensor on large tori -/

/-- **`MDS1` (`sum_centredNorm_pow_le_of_sides_le`).** On a torus whose four sides are at most
    `B`, the `p`-th moment of the torus is at most `4 ^ p B ^ (p + 4)`. -/
theorem sum_centredNorm_pow_le_of_sides_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {B : ℝ}
    (hB : ∀ ν : Fin 4, (N ν : ℝ) ≤ B) (p : ℕ) :
    ∑ z : Site4D N, centredNorm z ^ p ≤ 4 ^ p * B ^ (p + 4) := by
  have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg (N 0)) (hB 0)
  have hcoord : ∀ (z : Site4D N) (α : Fin 4), |centredCoord (z α)| ≤ B := fun z α ↦ by
    unfold centredCoord
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact (Nat.cast_le.mpr
      ((ZMod.natAbs_valMinAbs_le (z α)).trans (Nat.div_le_self _ _))).trans (hB α)
  have hnorm : ∀ z : Site4D N, centredNorm z ≤ 4 * B := fun z ↦ by
    unfold centredNorm
    calc ∑ α : Fin 4, |centredCoord (z α)| ≤ ∑ _α : Fin 4, B :=
          Finset.sum_le_sum fun α _ ↦ hcoord z α
      _ = 4 * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  have hcard : (Fintype.card (Site4D N) : ℝ) ≤ B ^ 4 := by
    rw [card_site4D]
    push_cast
    rw [Fin.prod_univ_four]
    have n1 : (0 : ℝ) ≤ (N 1 : ℝ) := Nat.cast_nonneg _
    have n2 : (0 : ℝ) ≤ (N 2 : ℝ) := Nat.cast_nonneg _
    have n3 : (0 : ℝ) ≤ (N 3 : ℝ) := Nat.cast_nonneg _
    calc (N 0 : ℝ) * (N 1 : ℝ) * (N 2 : ℝ) * (N 3 : ℝ) ≤ B * B * B * B :=
          mul_le_mul
            (mul_le_mul (mul_le_mul (hB 0) (hB 1) n1 hB0) (hB 2) n2 (mul_nonneg hB0 hB0))
            (hB 3) n3 (mul_nonneg (mul_nonneg hB0 hB0) hB0)
      _ = B ^ 4 := by ring
  calc ∑ z : Site4D N, centredNorm z ^ p ≤ ∑ _z : Site4D N, (4 * B) ^ p :=
        Finset.sum_le_sum fun z _ ↦ pow_le_pow_left₀ (centredNorm_nonneg z) (hnorm z) p
    _ = (Fintype.card (Site4D N) : ℝ) * (4 * B) ^ p := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ B ^ 4 * (4 * B) ^ p :=
        mul_le_mul_of_nonneg_right hcard (pow_nonneg (mul_nonneg (by norm_num) hB0) p)
    _ = 4 ^ p * B ^ (p + 4) := by rw [mul_pow, pow_add]; ring

/-- **`MDS1` (`exp_mul_le_exp_exp`).** For every real `γ` there is `β₂` with
    `exp(γ β) ≤ exp(exp(c₄ β))` for every `β ≥ β₂`. -/
theorem exp_mul_le_exp_exp {c₄ : ℝ} (hc₄ : 0 < c₄) (γ : ℝ) :
    ∃ β₂ : ℝ, 1 ≤ β₂ ∧ ∀ β : ℝ, β₂ ≤ β →
      Real.exp (γ * β) ≤ Real.exp (Real.exp (c₄ * β)) := by
  refine ⟨max 1 (2 * γ / c₄ ^ 2), le_max_left _ _, fun β hβ ↦ ?_⟩
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ2 : 2 * γ / c₄ ^ 2 ≤ β := (le_max_right _ _).trans hβ
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos hβ1
  apply Real.exp_le_exp.mpr
  have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc₄.le hβ0.le)
  have h1 : 2 * γ ≤ β * c₄ ^ 2 := (div_le_iff₀ (by positivity)).mp hβ2
  have h2 := mul_le_mul_of_nonneg_right h1 hβ0.le
  have h3 := mul_pos hc₄ hβ0
  have e2 : (c₄ * β) ^ 2 / 2 = β * c₄ ^ 2 * β / 2 := by ring
  rw [e2] at hq
  linarith

/-- **`MDS1` (`hessKernel_moment_le_orderOfSharpness_of_sides_le_expExp`).** THE MOMENTS OF THE
    HESSIAN KERNEL ON EVERY TORUS OF SIDES AT MOST `exp(exp(c₄ β))`. For every `p ≥ 1` there
    are `c₄`, `β_T`, `C_T`, free of the coupling and of the torus, such that on every doubled
    torus whose four coarse sides are at most `exp(exp(c₄ β))`, for every direction, every
    `β ≥ β_T` and every tangent vector `X`, the `p`-th moment of the kernel of that direction
    is at most `(a_ker β) C_T ((F + E)² + E₂)`: a multiple of the sharpness. -/
theorem hessKernel_moment_le_orderOfSharpness_of_sides_le_expExp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (c₄ β_T C_T : ℝ), 0 < c₄ ∧ 1 ≤ β_T ∧ 0 < C_T ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ : Fin 4) {β : ℝ} (_hβ : β_T ≤ β)
        (_hside : ∀ ν : Fin 4, (Nc ν : ℝ) ≤ Real.exp (Real.exp (c₄ * β)))
        (X : rangeTangent L),
        ∑ z : Site4D Nc, |dirKernel
            (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X))
            μ z| * centredNorm z ^ p ≤
          (a_ker * β) *
            (C_T * ((frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 +
              entrySum (X.1 * (X.1 * 1)))) := by
  obtain ⟨D_m, c_m, β_m, C_m, θ_m, c_f, D₀, C_n, c_gain, _, hcm, _, hCm, hθ0, _, hcf, _, hCn,
    hcg, hmom⟩ := hessKernel_moment_le_uniform L ha_pos ha_max
  obtain ⟨β_A, C_T, hβA, hCT, harith⟩ :=
    hessMomentBoundUniform_le_orderOfSharpness D₀ D_m p ha_pos hCm hθ0 hcf hCn hcg
  refine ⟨c_gain / 32, max (max β_m (1 / c_m)) β_A, C_T, by positivity,
    le_max_of_le_right hβA, hCT, ?_⟩
  intro Nc Nf _ _ hNf μ β hβ hside X
  have hβ_m : β_m ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have hβ_c : 1 / c_m ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have hβ_A : β_A ≤ β := (le_max_right _ _).trans hβ
  have hβc1 : 1 ≤ c_m * β := by
    have h := mul_le_mul_of_nonneg_left hβ_c hcm.le
    rwa [mul_one_div_cancel hcm.ne'] at h
  obtain ⟨J₁, m, hcap, hbound⟩ := harith β hβ_A
  have hF_nn : 0 ≤ frobNorm (X.1 * 1) := frobNorm_nonneg _
  have hE_nn : 0 ≤ entrySum (X.1 * 1) := (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hE2_nn : 0 ≤ entrySum (X.1 * (X.1 * 1)) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * (X.1 * 1)) 1)
  exact (hmom hNf μ hβ_m hβc1 J₁ m hcap X p hp).trans
    (hbound _ _ _ _ hF_nn hE_nn hE2_nn (sum_centredNorm_pow_le_of_sides_le hside p))

/-- **`MDS1` (`hessKernel_moment_le_orderOfSharpness_of_sides_le_exp`).** THE MOMENTS OF THE
    HESSIAN KERNEL ON EVERY TORUS OF SIDES AT MOST `exp(γ β)`, FOR EVERY `γ`. For every real
    `γ` and every `p ≥ 1` there are `β_T` and `C_T`, free of the coupling and of the torus,
    such that on every doubled torus whose four coarse sides are at most `exp(γ β)`, for every
    direction, every `β ≥ β_T` and every tangent vector `X`, the `p`-th moment of the kernel
    of that direction is at most `(a_ker β) C_T ((F + E)² + E₂)`. -/
theorem hessKernel_moment_le_orderOfSharpness_of_sides_le_exp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) (γ : ℝ) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (β_T C_T : ℝ), 1 ≤ β_T ∧ 0 < C_T ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ : Fin 4) {β : ℝ} (_hβ : β_T ≤ β)
        (_hside : ∀ ν : Fin 4, (Nc ν : ℝ) ≤ Real.exp (γ * β)) (X : rangeTangent L),
        ∑ z : Site4D Nc, |dirKernel
            (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X))
            μ z| * centredNorm z ^ p ≤
          (a_ker * β) *
            (C_T * ((frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 +
              entrySum (X.1 * (X.1 * 1)))) := by
  obtain ⟨c₄, β_T, C_T, hc₄, hβT, hCT, hmom⟩ :=
    hessKernel_moment_le_orderOfSharpness_of_sides_le_expExp L ha_pos ha_max p hp
  obtain ⟨β₂, _, hexp⟩ := exp_mul_le_exp_exp hc₄ γ
  refine ⟨max β_T β₂, C_T, le_max_of_le_left hβT, hCT, ?_⟩
  intro Nc Nf _ _ hNf μ β hβ hside X
  exact hmom hNf μ ((le_max_left _ _).trans hβ)
    (fun ν ↦ (hside ν).trans (hexp β ((le_max_right _ _).trans hβ))) X

/-- **`MDS1` (`abs_stiffTensor_hessKernel_le_of_sides_le_expExp`).** EVERY ENTRY OF THE
    STIFFNESS TENSOR of the integrated slice at the first rung IS OF THE ORDER OF THE SHARPNESS
    ON EVERY TORUS OF SIDES AT MOST `exp(exp(c₄ β))`: there are `c₄`, `β_T`, `C_T`, free of the
    coupling and of the torus, with `|stiffTensor| ≤ (a_ker β) C_T ((F + E)² + E₂) / 2`. -/
theorem abs_stiffTensor_hessKernel_le_of_sides_le_expExp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (c₄ β_T C_T : ℝ), 0 < c₄ ∧ 1 ≤ β_T ∧ 0 < C_T ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ ν ρ : Fin 4) {β : ℝ} (_hβ : β_T ≤ β)
        (_hside : ∀ α : Fin 4, (Nc α : ℝ) ≤ Real.exp (Real.exp (c₄ * β)))
        (X : rangeTangent L),
        |stiffTensor (N := Nc) (dirKernel
            (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X))
            μ) ν ρ| ≤
          1 / 2 * ((a_ker * β) *
            (C_T * ((frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 +
              entrySum (X.1 * (X.1 * 1))))) := by
  obtain ⟨c₄, β_T, C_T, hc₄, hβT, hCT, hmom⟩ :=
    hessKernel_moment_le_orderOfSharpness_of_sides_le_expExp L ha_pos ha_max 2 (by norm_num)
  refine ⟨c₄, β_T, C_T, hc₄, hβT, hCT, ?_⟩
  intro Nc Nf _ _ hNf μ ν ρ β hβ hside X
  have h1 := abs_stiffTensor_le (N := Nc) (dirKernel
    (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)) μ) ν ρ
  have h3 := hmom hNf μ hβ hside X
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))

end

end Aperanton.MomentsOfTheHessianKernelAtTheOrderOfTheSharpnessUpToDoublyExponentialSides4D
