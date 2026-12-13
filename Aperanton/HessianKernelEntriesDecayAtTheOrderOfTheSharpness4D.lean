/-
  Aperanton.HessianKernelEntriesDecayAtTheOrderOfTheSharpness4D
  The entries of the Hessian kernel of the integrated slice decay in the distance of the two
  coarse links at the order of the sharpness: a constant times `a_ker β` times a power of a
  rate below one, with the constant and the rate free of the coupling and of the torus.
-/
import Aperanton.CovarianceOfTheKernelForcesOfTwoCoarseLinksInOneCleanBall4D

set_option linter.style.header false

/-!
# The entries of the Hessian kernel decay at the order of the sharpness

## What it binds

The Hessian kernel of the integrated slice at the unit coarse field (`hessKernel`), the bound
of its entry at two links of one ball of
`CovarianceOfTheKernelForcesOfTwoCoarseLinksInOneCleanBall4D`, the bound beyond one fixed ball
of `HessianKernelBoundAtEveryDistanceFromOneFixedBall4D`, and the constants of the chart: the
modulus `kappaStapledChart`, the cross constant `annulusCleanCrossConst`, the contraction ratio
`annulusCleanContractionRatio`.

## What it proves

* `hessKernel_abs_le_decay_orderOfSharpness`: THE DECAY AT THE ORDER OF THE SHARPNESS. There
  are `D_v`, `c_v`, `β_v`, `C_v`, `θ_v < 1`, free of the coupling and of the torus, such that
  on every doubled torus, for every direction, every `β ≥ β_v`, every radius `1 ≤ ρ ≤ c_v β`,
  every tangent vector `X` and every coarse link `e'` whose site is farther than `ρ + D_v`
  from `z₀`:
  `|hessKernel (z₀, μ) e'| ≤ (a_ker β) (‖X‖ + entrySum X)² C_v θ_v ^ ρ`.

## How it meets the other roots

Root 1057 bounds the entry beyond one fixed ball by `(a_ker β)² E (‖X‖ + E) C θ ^ ρ`: the
square of the sharpness. Root 1198 bounds it, for two links of one ball, by a first term
`225 a² ‖X‖² / κ` times `(ℓ_c / κ)²` times the factor of the shells between the two links, and
two terms with the square of the sharpness, a slope through the cushion `j` and the pocket
weight. Here the cushion is `j = 2 K + 2` with `K = ⌊c_v β⌋`: since `κ ≥ β c_a / 8`, the first
term is `1800 a_ker / c_a · (8 C_ℓ / c_a)² · (a_ker β) ‖X‖² r ^ n`; in the other two the
second factor of the sharpness is at most `(a_ker / c_v) (K + 1)` and is paid by `r ^ K` of the
cushion, respectively of the pocket weight. For a link farther than `2 K + D_sh + 1` the ball
would be too large for its pocket weight, and root 1057's bound at the radius `2 K` is used:
one factor `θ ^ K` pays the second factor of the sharpness.

## Its strength

The statement is at the unit coarse field of the first rung, for radii up to `c_v β`; a link
at any larger distance has the bound of the radius `⌊c_v β⌋`. The constant `C_v` and the rate
`θ_v` do not depend on `β`, on the torus, on the direction or on `X`.

## The domain of the theorems

`L` a compact connected simple Lie group with its carrier, `Nf = 2 Nc`, `β ≥ β_v`,
`0 < a_ker ≤ 1 / (10¹⁷ d²)`.
-/

set_option autoImplicit false

namespace Aperanton.HessianKernelEntriesDecayAtTheOrderOfTheSharpness4D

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
open Aperanton.CovarianceOfTheKernelForcesOfTwoCoarseLinksInOneCleanBall4D
open Aperanton.KernelForceVarianceAndHessianKernelEntriesOfTheOrderOfTheSharpness4D

open private annulusShellDim4D_zero_le_oswp3 poly_pow_le_const_mul_mid_pow_oswp3 from
  Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

noncomputable section

/-! ## Section 0 (`HKD0`). The arithmetic of the three terms -/

/-- The leading term: the product of the two chart Lipschitz constants over the modulus, with
    the cross constant over the modulus twice, is a multiple of the sharpness. -/
private lemma main_arith_hkd {a_ker β F κ c_a ℓ T Cℓ rn M₀ ϱ : ℝ} (ha : 0 < a_ker)
    (hβ : 0 < β) (hc : 0 < c_a) (hκ : (β / 8) * c_a ≤ κ) (hCℓ : 0 ≤ Cℓ) (hℓ : ℓ = Cℓ * β)
    (hM₀ : M₀ * c_a = 1800 * a_ker) (hϱ : ϱ * c_a = 8 * Cℓ)
    (hT0 : 0 ≤ T) (hT : T ≤ ℓ / κ * rn) (hrn : 0 ≤ rn) :
    ((15 * |a_ker * β| * F) * ℓ * T / κ) * (15 * |a_ker * β| * F) / κ ≤
      M₀ * ϱ ^ 2 * ((a_ker * β) * F ^ 2 * rn) := by
  have hab : |a_ker * β| = a_ker * β := abs_of_nonneg (mul_nonneg ha.le hβ.le)
  have hlow : 0 < (β / 8) * c_a := mul_pos (by linarith) hc
  have hκ_pos : 0 < κ := lt_of_lt_of_le hlow hκ
  have hℓ_nn : 0 ≤ ℓ := by rw [hℓ]; exact mul_nonneg hCℓ hβ.le
  have hM₀_eq : M₀ = 1800 * a_ker / c_a := by rw [eq_div_iff hc.ne']; exact hM₀
  have hϱ_eq : ϱ = 8 * Cℓ / c_a := by rw [eq_div_iff hc.ne']; exact hϱ
  have hM₀_nn : 0 ≤ M₀ := by rw [hM₀_eq]; positivity
  have hϱ_nn : 0 ≤ ϱ := by rw [hϱ_eq]; positivity
  have hratio_nn : 0 ≤ ℓ / κ := div_nonneg hℓ_nn hκ_pos.le
  have hratio : ℓ / κ ≤ ϱ := by
    have h1 : ℓ / κ ≤ ℓ / ((β / 8) * c_a) := div_le_div_of_nonneg_left hℓ_nn hlow hκ
    have h2 : ℓ / ((β / 8) * c_a) ≤ ϱ := by
      rw [div_le_iff₀ hlow]
      exact le_of_eq (by rw [hℓ]; linear_combination (-(β / 8)) * hϱ)
    exact h1.trans h2
  have h2f : ℓ * T / κ ≤ ϱ ^ 2 * rn := by
    have e1 : ℓ * T / κ = ℓ / κ * T := by ring
    rw [e1]
    calc ℓ / κ * T ≤ ℓ / κ * (ℓ / κ * rn) := mul_le_mul_of_nonneg_left hT hratio_nn
      _ ≤ ϱ * (ϱ * rn) :=
          mul_le_mul hratio (mul_le_mul_of_nonneg_right hratio hrn)
            (mul_nonneg hratio_nn hrn) hϱ_nn
      _ = ϱ ^ 2 * rn := by ring
  have h2f_nn : 0 ≤ ℓ * T / κ := div_nonneg (mul_nonneg hℓ_nn hT0) hκ_pos.le
  have hY_nn : 0 ≤ M₀ * ((a_ker * β) * F ^ 2) := by positivity
  have h1f : (15 * |a_ker * β| * F) ^ 2 / κ ≤ M₀ * ((a_ker * β) * F ^ 2) := by
    rw [div_le_iff₀ hκ_pos, hab]
    have e2 : (15 * (a_ker * β) * F) ^ 2 = M₀ * ((a_ker * β) * F ^ 2) * ((β / 8) * c_a) := by
      linear_combination (-(a_ker * β ^ 2 * F ^ 2 / 8)) * hM₀
    rw [e2]
    exact mul_le_mul_of_nonneg_left hκ hY_nn
  have e0 : ((15 * |a_ker * β| * F) * ℓ * T / κ) * (15 * |a_ker * β| * F) / κ =
      ((15 * |a_ker * β| * F) ^ 2 / κ) * (ℓ * T / κ) := by ring
  rw [e0]
  calc ((15 * |a_ker * β| * F) ^ 2 / κ) * (ℓ * T / κ)
      ≤ (M₀ * ((a_ker * β) * F ^ 2)) * (ϱ ^ 2 * rn) := mul_le_mul h1f h2f h2f_nn hY_nn
    _ = M₀ * ϱ ^ 2 * ((a_ker * β) * F ^ 2 * rn) := by ring

/-- The two terms with the square of the sharpness: the slope through the cushion and the
    pocket weight, each paid by a power of the rate. -/
private lemma near_arith_hkd {a F E Tκ P ex Cs Cd CD PK rK rρ rm Ca Cp : ℝ}
    (ha : 0 ≤ a) (hF : 0 ≤ F) (hE : 0 ≤ E) (hCs : 0 ≤ Cs) (hCd : 0 ≤ Cd) (hCD : 0 ≤ CD)
    (hPK : 0 ≤ PK) (hrK : 0 ≤ rK) (hrρ : 0 ≤ rρ) (hCa : 0 ≤ Ca) (hCp : 0 ≤ Cp)
    (hrm0 : 0 ≤ rm) (hex0 : 0 ≤ ex)
    (hT : Tκ ≤ Cs * (Cd * P) * rm) (hP : P ≤ CD * PK)
    (hrm : rm ≤ rK * rK * rρ) (hex : ex ≤ rK * rK * rρ)
    (haK : a * rK ≤ Ca) (hPrK : PK * rK ≤ Cp) :
    2 * (15 * a * F * Tκ) * (a * E) + 4 * (a * E) * (a * E) * (P * ex) ≤
      a * (F + E) ^ 2 * ((30 * Cs * Cd + 4) * CD * Ca * Cp * rρ) := by
  have hW0 : 0 ≤ CD * Ca * Cp * rρ := by positivity
  have hkey : ∀ y : ℝ, 0 ≤ y → y ≤ rK * rK * rρ → a * (P * y) ≤ CD * Ca * Cp * rρ := by
    intro y hy0 hy
    have h1 : P * y ≤ (CD * PK) * (rK * rK * rρ) := mul_le_mul hP hy hy0 (mul_nonneg hCD hPK)
    have h2 : a * (P * y) ≤ a * ((CD * PK) * (rK * rK * rρ)) :=
      mul_le_mul_of_nonneg_left h1 ha
    have h5 : (a * rK) * (PK * rK) ≤ Ca * Cp := mul_le_mul haK hPrK (mul_nonneg hPK hrK) hCa
    have h6 : CD * ((a * rK) * (PK * rK)) ≤ CD * (Ca * Cp) := mul_le_mul_of_nonneg_left h5 hCD
    calc a * (P * y) ≤ a * ((CD * PK) * (rK * rK * rρ)) := h2
      _ = CD * ((a * rK) * (PK * rK)) * rρ := by ring
      _ ≤ CD * (Ca * Cp) * rρ := mul_le_mul_of_nonneg_right h6 hrρ
      _ = CD * Ca * Cp * rρ := by ring
  have hA1 := hkey rm hrm0 hrm
  have hA2 := hkey ex hex0 hex
  have hT' : a * Tκ ≤ Cs * Cd * (CD * Ca * Cp * rρ) := by
    calc a * Tκ ≤ a * (Cs * (Cd * P) * rm) := mul_le_mul_of_nonneg_left hT ha
      _ = Cs * Cd * (a * (P * rm)) := by ring
      _ ≤ Cs * Cd * (CD * Ca * Cp * rρ) := mul_le_mul_of_nonneg_left hA1 (mul_nonneg hCs hCd)
  have hFE : F * E ≤ (F + E) ^ 2 := by nlinarith [mul_nonneg hF hE, sq_nonneg F, sq_nonneg E]
  have hEE : E * E ≤ (F + E) ^ 2 := by nlinarith [mul_nonneg hF hE, sq_nonneg F]
  have hfirst : 2 * (15 * a * F * Tκ) * (a * E) ≤
      a * (F + E) ^ 2 * (30 * Cs * Cd * (CD * Ca * Cp * rρ)) := by
    have hCC : 0 ≤ Cs * Cd * (CD * Ca * Cp * rρ) := mul_nonneg (mul_nonneg hCs hCd) hW0
    calc 2 * (15 * a * F * Tκ) * (a * E) = 30 * (a * (F * E)) * (a * Tκ) := by ring
      _ ≤ 30 * (a * (F * E)) * (Cs * Cd * (CD * Ca * Cp * rρ)) :=
          mul_le_mul_of_nonneg_left hT' (by positivity)
      _ ≤ 30 * (a * (F + E) ^ 2) * (Cs * Cd * (CD * Ca * Cp * rρ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFE ha) (by norm_num)) hCC
      _ = a * (F + E) ^ 2 * (30 * Cs * Cd * (CD * Ca * Cp * rρ)) := by ring
  have hsecond : 4 * (a * E) * (a * E) * (P * ex) ≤
      a * (F + E) ^ 2 * (4 * (CD * Ca * Cp * rρ)) := by
    calc 4 * (a * E) * (a * E) * (P * ex) = 4 * (a * (E * E)) * (a * (P * ex)) := by ring
      _ ≤ 4 * (a * (E * E)) * (CD * Ca * Cp * rρ) :=
          mul_le_mul_of_nonneg_left hA2 (by positivity)
      _ ≤ 4 * (a * (F + E) ^ 2) * (CD * Ca * Cp * rρ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEE ha) (by norm_num)) hW0
      _ = a * (F + E) ^ 2 * (4 * (CD * Ca * Cp * rρ)) := by ring
  calc 2 * (15 * a * F * Tκ) * (a * E) + 4 * (a * E) * (a * E) * (P * ex)
      ≤ a * (F + E) ^ 2 * (30 * Cs * Cd * (CD * Ca * Cp * rρ)) +
          a * (F + E) ^ 2 * (4 * (CD * Ca * Cp * rρ)) := add_le_add hfirst hsecond
    _ = a * (F + E) ^ 2 * ((30 * Cs * Cd + 4) * CD * Ca * Cp * rρ) := by ring

/-- The bound beyond the fixed ball at twice the radius: one power of the rate pays the second
    factor of the sharpness. -/
private lemma far_arith_hkd {a F E Csh θK θρ Ca2 : ℝ} (ha : 0 ≤ a) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hCsh : 0 ≤ Csh) (hθK : 0 ≤ θK) (hKρ : θK ≤ θρ) (haK : a * θK ≤ Ca2) (hCa2 : 0 ≤ Ca2) :
    a ^ 2 * (E * (F + E)) * (Csh * (θK * θK)) ≤ a * (F + E) ^ 2 * (Csh * Ca2 * θρ) := by
  have hEF : E * (F + E) ≤ (F + E) ^ 2 := by nlinarith [mul_nonneg hF hE, sq_nonneg F]
  have h1 : (a * θK) * θK ≤ Ca2 * θρ := mul_le_mul haK hKρ hθK hCa2
  have h2 : 0 ≤ Ca2 * θρ := mul_nonneg hCa2 (hθK.trans hKρ)
  calc a ^ 2 * (E * (F + E)) * (Csh * (θK * θK))
      = a * (E * (F + E)) * (Csh * ((a * θK) * θK)) := by ring
    _ ≤ a * (E * (F + E)) * (Csh * (Ca2 * θρ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCsh)
          (mul_nonneg ha (mul_nonneg hE (add_nonneg hF hE)))
    _ ≤ a * (F + E) ^ 2 * (Csh * (Ca2 * θρ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEF ha) (mul_nonneg hCsh h2)
    _ = a * (F + E) ^ 2 * (Csh * Ca2 * θρ) := by ring

/-! ## Section 1 (`HKD1`). The decay at the order of the sharpness -/

set_option maxHeartbeats 800000 in
-- One proof holds the case of two links in one ball and the case of a link beyond it, with
-- the constants of both; at the default limit of 200,000 its elaboration ended in a
-- heartbeat timeout (scratch record `unify/hand_20261210b/hkd1.out`, 2026-12-11).
/-- **`HKD1` (`hessKernel_abs_le_decay_orderOfSharpness`).** THE ENTRIES OF THE HESSIAN KERNEL
    OF THE INTEGRATED SLICE DECAY AT THE ORDER OF THE SHARPNESS. There are `D_v`, `c_v`, `β_v`,
    `C_v`, `θ_v < 1`, free of the coupling and of the torus, such that on every doubled torus,
    for every direction, every `β ≥ β_v`, every radius `1 ≤ ρ ≤ c_v β`, every tangent vector
    `X` and every coarse link whose site is farther than `ρ + D_v` from `z₀`, the entry of the
    kernel at `(z₀, μ)` and that link is at most
    `(a_ker β) (‖X‖ + entrySum X)² C_v θ_v ^ ρ`. -/
theorem hessKernel_abs_le_decay_orderOfSharpness
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_v : ℕ) (c_v β_v C_v θ_v : ℝ),
      0 < D_v ∧ 0 < c_v ∧ 1 ≤ β_v ∧ 0 < C_v ∧ 0 < θ_v ∧ θ_v < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) {ρ : ℕ} (_hρ : 1 ≤ ρ)
        {β : ℝ} (_hβ : β_v ≤ β) (_hρ_sw : (ρ : ℝ) ≤ c_v * β)
        (X : rangeTangent L) (e' : Link4D Nc)
        (_hfar : ρ + D_v < siteInfDist z₀ e'.1),
        |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
            ((z₀, μ) : Link4D Nc) e'| ≤
          (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
            (C_v * θ_v ^ ρ) := by
  obtain ⟨c_gain, β_c, hcg, hβc, hnear⟩ := hessKernel_abs_le_twoLinks_inOneBall L ha_pos ha_max
  obtain ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, _, hc_sw, _, hC_sh, hθsh0, hθsh1, hfarthm⟩ :=
    hessKernel_abs_le_of_far_oneBall L ha_pos ha_max
  obtain ⟨hq_nn, hq_lt1, hq_le⟩ := annulusCleanContractionRatio_beta_independent L ha_pos
  let q_clean : ℝ := annulusCleanContractionRatio L a_ker
  have hsq_lt1 : Real.sqrt q_clean < 1 :=
    (Real.sqrt_lt_sqrt hq_nn hq_lt1).trans_eq Real.sqrt_one
  let r : ℝ := max (Real.sqrt q_clean) (Real.exp (-2))
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hr_lt1 : r < 1 :=
    max_lt hsq_lt1 (Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0))
  obtain ⟨C_poly, hCpoly_pos, hCpoly_le⟩ := poly_pow_le_const_mul_mid_pow_oswp3 hr_pos hr_lt1
  obtain ⟨C_poly2, hCpoly2_pos, hCpoly2_le⟩ :=
    poly_pow_le_const_mul_mid_pow_oswp3 hθsh0 hθsh1
  let c_v : ℝ := min (c_sw / 2) (c_gain / 24)
  have hcv_pos : 0 < c_v := lt_min (by linarith) (by linarith)
  let θ_v : ℝ := max r θ_sh
  have hθv_pos : 0 < θ_v := lt_of_lt_of_le hr_pos (le_max_left _ _)
  have hθv_lt1 : θ_v < 1 := max_lt hr_lt1 hθsh1
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  have hd_pos : 0 < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hck_pos := cleanStapledKerCrossConst_pos L
  let Cℓ : ℝ := 54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker
  have hCℓ_nn : 0 ≤ Cℓ := by dsimp [Cℓ]; positivity
  let C_slope : ℝ :=
    (54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker) *
      (72 * Real.sqrt (L.repDim : ℝ) + 480 * Real.sqrt (L.repDim : ℝ) * a_ker) /
      ((1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker) ^ 2
  have hCslope_pos : 0 < C_slope := by dsimp [C_slope]; positivity
  let C_dim : ℝ := Real.sqrt ((49 * blockFibreLieDim L : ℕ) : ℝ)
  have hCdim_nn : 0 ≤ C_dim := Real.sqrt_nonneg _
  let CD : ℝ := ((2 * D_sh + 11 : ℕ) : ℝ) ^ 4
  have hCD_nn : 0 ≤ CD := pow_nonneg (Nat.cast_nonneg _) 4
  let Ca : ℝ := a_ker / c_v * C_poly
  have hCa_nn : 0 ≤ Ca := by dsimp [Ca]; positivity
  let Ca2 : ℝ := a_ker / c_v * C_poly2
  have hCa2_nn : 0 ≤ Ca2 := by dsimp [Ca2]; positivity
  let M₀ : ℝ := 1800 * a_ker / sharpNonTreeCoercivityConst a_ker
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  let ϱ : ℝ := 8 * Cℓ / sharpNonTreeCoercivityConst a_ker
  have hϱ_nn : 0 ≤ ϱ := by dsimp [ϱ]; positivity
  let C_near : ℝ := M₀ * ϱ ^ 2 + (30 * C_slope * C_dim + 4) * CD * Ca * C_poly
  have hCnear_nn : 0 ≤ C_near := by dsimp [C_near]; positivity
  let C_far : ℝ := C_sh * Ca2
  have hCfar_nn : 0 ≤ C_far := by dsimp [C_far]; positivity
  have hCfar_eq : C_far = C_sh * Ca2 := rfl
  have hCv_pos : 0 < C_near + C_far + 1 := by linarith
  refine ⟨D_sh + 4, c_v, max β_c β_sh, C_near + C_far + 1, θ_v, by omega, hcv_pos,
    le_max_of_le_left hβc, hCv_pos, hθv_pos, hθv_lt1, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ ρ hρ β hβ hρ_sw X e' hfar
  have hβ_c : β_c ≤ β := (le_max_left _ _).trans hβ
  have hβ_s : β_sh ≤ β := (le_max_right _ _).trans hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβc.trans hβ_c)
  have hA_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ_pos.le
  have hab : |a_ker * β| = a_ker * β := abs_of_nonneg hA_nn
  have hE_nn : 0 ≤ entrySum (X.1 * 1) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hF_nn : 0 ≤ frobNorm (X.1 * 1) := frobNorm_nonneg _
  -- the integer part of `c_v β`
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊c_v * β⌋₊ := ⟨_, rfl⟩
  have hcvβ_nn : 0 ≤ c_v * β := mul_nonneg hcv_pos.le hβ_pos.le
  have hK_le : (K : ℝ) ≤ c_v * β := by rw [hK]; exact Nat.floor_le hcvβ_nn
  have hK_lt : c_v * β < (K : ℝ) + 1 := by rw [hK]; exact Nat.lt_floor_add_one _
  have hρK : ρ ≤ K := by rw [hK]; exact Nat.le_floor hρ_sw
  have hPK_ge : (K : ℝ) + 1 ≤ ((2 * K + 9 : ℕ) : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ ((2 * K + 9 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * K + 9 by omega)
    have h2 : (K : ℝ) + 1 ≤ ((2 * K + 9 : ℕ) : ℝ) := by
      exact_mod_cast (show K + 1 ≤ 2 * K + 9 by omega)
    have h3 : ((2 * K + 9 : ℕ) : ℝ) ≤ ((2 * K + 9 : ℕ) : ℝ) ^ 4 := by
      have hx3 : (1 : ℝ) ≤ ((2 * K + 9 : ℕ) : ℝ) ^ 3 := one_le_pow₀ h1
      calc ((2 * K + 9 : ℕ) : ℝ) = ((2 * K + 9 : ℕ) : ℝ) * 1 := (mul_one _).symm
        _ ≤ ((2 * K + 9 : ℕ) : ℝ) * ((2 * K + 9 : ℕ) : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left hx3 (by linarith)
        _ = ((2 * K + 9 : ℕ) : ℝ) ^ 4 := by ring
    exact h2.trans h3
  have hPK_nn : 0 ≤ ((2 * K + 9 : ℕ) : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg _) 4
  have ha_le : a_ker * β ≤ a_ker / c_v * ((K : ℝ) + 1) := by
    have h1 : β ≤ ((K : ℝ) + 1) / c_v := by
      rw [le_div_iff₀ hcv_pos]
      linarith only [hK_lt]
    calc a_ker * β ≤ a_ker * (((K : ℝ) + 1) / c_v) := mul_le_mul_of_nonneg_left h1 ha_pos.le
      _ = a_ker / c_v * ((K : ℝ) + 1) := by ring
  have hakc_nn : 0 ≤ a_ker / c_v := div_nonneg ha_pos.le hcv_pos.le
  -- the sharpness times a power of a rate
  have habs_pow : ∀ {s Cs : ℝ}, 0 ≤ s → s ≤ 1 →
      ((2 * K + 9 : ℕ) : ℝ) ^ 4 * s ^ K ≤ Cs * ((1 + s) / 2) ^ K → 0 ≤ Cs →
      ((2 * K + 9 : ℕ) : ℝ) ^ 4 * s ^ K ≤ Cs ∧ a_ker * β * s ^ K ≤ a_ker / c_v * Cs := by
    intro s Cs hs0 hs1 hpoly hCs
    have hmid : ((1 + s) / 2) ^ K ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hP1 : ((2 * K + 9 : ℕ) : ℝ) ^ 4 * s ^ K ≤ Cs :=
      hpoly.trans ((mul_le_mul_of_nonneg_left hmid hCs).trans_eq (mul_one Cs))
    have hsK : 0 ≤ s ^ K := pow_nonneg hs0 K
    refine ⟨hP1, ?_⟩
    calc a_ker * β * s ^ K ≤ a_ker / c_v * ((K : ℝ) + 1) * s ^ K :=
          mul_le_mul_of_nonneg_right ha_le hsK
      _ ≤ a_ker / c_v * (((2 * K + 9 : ℕ) : ℝ) ^ 4) * s ^ K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPK_ge hakc_nn) hsK
      _ = a_ker / c_v * (((2 * K + 9 : ℕ) : ℝ) ^ 4 * s ^ K) := by ring
      _ ≤ a_ker / c_v * Cs := mul_le_mul_of_nonneg_left hP1 hakc_nn
  -- the distance of the shifted site
  have hd'_up : siteInfDist z₀ (shiftSite4D e'.1 e'.2) ≤ siteInfDist z₀ e'.1 + 1 := by
    have h1 := siteInfDist_triangle z₀ e'.1 (shiftSite4D e'.1 e'.2)
    have h2 := siteInfDist_shiftSite4D_le_one e'.1 e'.2
    omega
  have hd'_lo : siteInfDist z₀ e'.1 ≤ siteInfDist z₀ (shiftSite4D e'.1 e'.2) + 1 := by
    have h1 := siteInfDist_triangle z₀ (shiftSite4D e'.1 e'.2) e'.1
    have h2 : siteInfDist (shiftSite4D e'.1 e'.2) e'.1 ≤ 1 := by
      rw [siteInfDist_symm]
      exact siteInfDist_shiftSite4D_le_one e'.1 e'.2
    omega
  have hθρ_r : r ^ ρ ≤ θ_v ^ ρ := pow_le_pow_left₀ hr_pos.le (le_max_left _ _) ρ
  have hθρ_s : θ_sh ^ ρ ≤ θ_v ^ ρ := pow_le_pow_left₀ hθsh0.le (le_max_right _ _) ρ
  have hFE2_nn : 0 ≤ (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 :=
    mul_nonneg hA_nn (sq_nonneg _)
  by_cases hcase : siteInfDist z₀ e'.1 ≤ 2 * K + D_sh + 1
  · -- the two links in one ball
    obtain ⟨n, hn⟩ : ∃ n : ℕ, siteInfDist z₀ e'.1 = n + 4 :=
      ⟨siteInfDist z₀ e'.1 - 4, by omega⟩
    have hn_ge : ρ ≤ n := by omega
    have hn_le : n + 3 ≤ 2 * K + D_sh := by omega
    let κ : ℝ := kappaStapledChart L a_ker β
    let ℓc : ℝ := annulusCleanCrossConst L (a_ker * β) β
    let T₁ : ℝ := chainSlopeConst κ ℓc 1 n
    let T₂ : ℝ := chainSlopeConst κ ℓc
      ((72 * Real.sqrt (L.repDim : ℝ) * β + 480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) *
        Real.sqrt ((annulusShellDim4D L hNf z₀ 0 (2 * K + 2 + (n + 1) + 1 + 1) 0 : ℕ) : ℝ))
      (2 * K + 2 + (n + 1))
    let P : ℝ := ((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 4
    let ex : ℝ := Real.exp (-(c_gain * β / 4))
    have hP_nn : 0 ≤ P := pow_nonneg (Nat.cast_nonneg _) 4
    have hv : |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
          ((z₀, μ) : Link4D Nc) e'| ≤
        ((15 * |a_ker * β| * frobNorm (X.1 * 1)) * ℓc * T₁ / κ) *
            (15 * |a_ker * β| * frobNorm (X.1 * 1)) / κ +
          2 * ((15 * |a_ker * β| * frobNorm (X.1 * 1)) * T₂ / κ) *
            (|a_ker * β| * entrySum (X.1 * 1)) +
          4 * (|a_ker * β| * entrySum (X.1 * 1)) * (|a_ker * β| * entrySum (X.1 * 1)) *
            (P * ex) :=
      hnear hNf z₀ μ (2 * K + 2) n e' (by omega) (by omega) (by omega) (by omega) hβ_c X
    have hκ_ge : (β / 8) * sharpNonTreeCoercivityConst a_ker ≤ κ := by
      have hkr : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
      change (β / 8) * sharpNonTreeCoercivityConst a_ker ≤
        (β / 8) * sharpNonTreeCoercivityConst a_ker + killingRatio L / 48
      linarith
    have hκ_pos : 0 < κ := lt_of_lt_of_le (mul_pos (by linarith) hc_a_pos) hκ_ge
    have hℓ_eq : ℓc = Cℓ * β := by
      dsimp only [ℓc, Cℓ]
      unfold annulusCleanCrossConst
      ring
    have hℓ_nn : 0 ≤ ℓc := by rw [hℓ_eq]; exact mul_nonneg hCℓ_nn hβ_pos.le
    have hq_pow : ∀ k : ℕ, Real.sqrt (q_clean ^ k) ≤ r ^ k := by
      intro k
      have hsp : ∀ i : ℕ, Real.sqrt (q_clean ^ i) = (Real.sqrt q_clean) ^ i := by
        intro i
        induction i with
        | zero => simp
        | succ i ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hq_nn i), ih, pow_succ]
      rw [hsp k]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) k
    -- the leading term
    have hT₁_nn : 0 ≤ T₁ := chainSlopeConst_nonneg hκ_pos hℓ_nn zero_le_one n
    have hT₁_le : T₁ ≤ ℓc / κ * r ^ n := by
      have hqβ_nn : 0 ≤ ℓc ^ 2 / (ℓc ^ 2 + κ ^ 2) :=
        div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hqβ_le : ℓc ^ 2 / (ℓc ^ 2 + κ ^ 2) ≤ q_clean := hq_le hβ_pos.le
      have h1 : Real.sqrt ((ℓc ^ 2 / (ℓc ^ 2 + κ ^ 2)) ^ n) ≤ Real.sqrt (q_clean ^ n) :=
        Real.sqrt_le_sqrt (pow_le_pow_left₀ hqβ_nn hqβ_le n)
      have hℓκ_nn : 0 ≤ ℓc / κ := div_nonneg hℓ_nn hκ_pos.le
      calc T₁ = ℓc * 1 / κ * Real.sqrt ((ℓc ^ 2 / (ℓc ^ 2 + κ ^ 2)) ^ n) := rfl
        _ = ℓc / κ * Real.sqrt ((ℓc ^ 2 / (ℓc ^ 2 + κ ^ 2)) ^ n) := by rw [mul_one]
        _ ≤ ℓc / κ * r ^ n := mul_le_mul_of_nonneg_left (h1.trans (hq_pow n)) hℓκ_nn
    have hmain := main_arith_hkd (F := frobNorm (X.1 * 1)) (M₀ := M₀) (ϱ := ϱ) ha_pos hβ_pos
      hc_a_pos hκ_ge hCℓ_nn hℓ_eq (div_mul_cancel₀ _ hc_a_pos.ne')
      (div_mul_cancel₀ _ hc_a_pos.ne') hT₁_nn hT₁_le (pow_nonneg hr_pos.le n)
    -- the slope through the cushion
    have hslope := chainSlopeConst_div_kappa_le_betaFree L ha_pos hβ_pos
      (D₀ := ((annulusShellDim4D L hNf z₀ 0 (2 * K + 2 + (n + 1) + 1 + 1) 0 : ℕ) : ℝ))
      (2 * K + 2 + (n + 1))
    have hD0_sqrt :
        Real.sqrt ((annulusShellDim4D L hNf z₀ 0 (2 * K + 2 + (n + 1) + 1 + 1) 0 : ℕ) : ℝ) ≤
          C_dim * P := by
      have hD := annulusShellDim4D_zero_le_oswp3 L hNf z₀ (2 * K + 2 + (n + 1) + 1)
      have hsq := Real.sqrt_le_sqrt hD
      rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hsq
      have hpow2 : Real.sqrt (((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 4) =
          ((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 2 := by
        have h4 : (((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 4) =
            (((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 2) ^ 2 := by ring
        rw [h4, Real.sqrt_sq (sq_nonneg _)]
      rw [hpow2] at hsq
      have h1 : (1 : ℝ) ≤ ((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ 2 * (2 * K + 2 + (n + 1) + 1) + 9 by omega)
      have h2_le_4 : ((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 2 ≤
          ((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 4 := by
        have hsq1 : (1 : ℝ) ≤ ((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ^ 2 := by
          nlinarith only [h1]
        nlinarith only [hsq1]
      exact hsq.trans (mul_le_mul_of_nonneg_left h2_le_4 (Real.sqrt_nonneg _))
    have hT₂_le : T₂ / κ ≤ C_slope * (C_dim * P) * r ^ (2 * K + 2 + (n + 1)) :=
      hslope.trans (mul_le_mul (mul_le_mul_of_nonneg_left hD0_sqrt hCslope_pos.le)
        (hq_pow _) (Real.sqrt_nonneg _)
        (mul_nonneg hCslope_pos.le (mul_nonneg hCdim_nn hP_nn)))
    -- the polynomial of the ball against the polynomial of `K`
    have hP_le : P ≤ CD * ((2 * K + 9 : ℕ) : ℝ) ^ 4 := by
      have hexp : (2 * D_sh + 11) * (2 * K + 9) =
          4 * (D_sh * K) + 18 * D_sh + 22 * K + 99 := by ring
      have hnat : 2 * (2 * K + 2 + (n + 1) + 1) + 9 ≤ (2 * D_sh + 11) * (2 * K + 9) := by
        rw [hexp]
        omega
      have hcast : ((2 * (2 * K + 2 + (n + 1) + 1) + 9 : ℕ) : ℝ) ≤
          (((2 * D_sh + 11) * (2 * K + 9) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      calc P ≤ (((2 * D_sh + 11) * (2 * K + 9) : ℕ) : ℝ) ^ 4 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 4
        _ = CD * ((2 * K + 9 : ℕ) : ℝ) ^ 4 := by
            dsimp only [CD]
            rw [Nat.cast_mul, mul_pow]
    -- the powers of the rate
    have hrK_nn : 0 ≤ r ^ K := pow_nonneg hr_pos.le K
    have hrρ_nn : 0 ≤ r ^ ρ := pow_nonneg hr_pos.le ρ
    have hrm_le : r ^ (2 * K + 2 + (n + 1)) ≤ r ^ K * r ^ K * r ^ ρ := by
      have h1 : r ^ (2 * K + 2 + (n + 1)) ≤ r ^ (K + K + ρ) :=
        pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)
      have e3 : r ^ (K + K + ρ) = r ^ K * r ^ K * r ^ ρ := by rw [pow_add, pow_add]
      exact h1.trans_eq e3
    have hex_le : ex ≤ r ^ K * r ^ K * r ^ ρ := by
      have hcv2 : c_v ≤ c_gain / 24 := min_le_right _ _
      have hcvβ : c_v * β ≤ c_gain / 24 * β := mul_le_mul_of_nonneg_right hcv2 hβ_pos.le
      have h1 : -(c_gain * β / 4) ≤ ((3 * K : ℕ) : ℝ) * (-2) := by
        push_cast
        linarith only [hK_le, hcvβ]
      calc ex ≤ Real.exp (((3 * K : ℕ) : ℝ) * (-2)) := Real.exp_le_exp.mpr h1
        _ = (Real.exp (-2)) ^ (3 * K) := Real.exp_nat_mul (-2) (3 * K)
        _ ≤ r ^ (3 * K) := pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) (3 * K)
        _ = r ^ K * r ^ K * r ^ K := by ring
        _ ≤ r ^ K * r ^ K * r ^ ρ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr_pos.le hr_lt1.le hρK)
              (mul_nonneg hrK_nn hrK_nn)
    obtain ⟨hPrK, haK⟩ := habs_pow hr_pos.le hr_lt1.le (hCpoly_le K) hCpoly_pos.le
    have hT₂_nn : 0 ≤ T₂ / κ := by
      refine div_nonneg (chainSlopeConst_nonneg hκ_pos hℓ_nn ?_ _) hκ_pos.le
      positivity
    have hsmall0 := near_arith_hkd (a := |a_ker * β|) (F := frobNorm (X.1 * 1))
      (E := entrySum (X.1 * 1)) (Tκ := T₂ / κ) (P := P) (ex := ex) (Cs := C_slope)
      (Cd := C_dim) (CD := CD) (PK := ((2 * K + 9 : ℕ) : ℝ) ^ 4) (rK := r ^ K)
      (rρ := r ^ ρ) (rm := r ^ (2 * K + 2 + (n + 1))) (Ca := Ca) (Cp := C_poly)
      (abs_nonneg _) hF_nn hE_nn hCslope_pos.le hCdim_nn hCD_nn hPK_nn hrK_nn hrρ_nn hCa_nn
      hCpoly_pos.le (pow_nonneg hr_pos.le _) (Real.exp_pos _).le hT₂_le hP_le hrm_le hex_le
      (by rw [hab]; exact haK) hPrK
    rw [hab] at hsmall0
    have hrew : (15 * |a_ker * β| * frobNorm (X.1 * 1)) * T₂ / κ =
        15 * |a_ker * β| * frobNorm (X.1 * 1) * (T₂ / κ) := mul_div_assoc _ _ _
    rw [hrew, hab] at hv
    rw [hab] at hmain
    have hrn_le : r ^ n ≤ r ^ ρ := pow_le_pow_of_le_one hr_pos.le hr_lt1.le hn_ge
    have hFle : frobNorm (X.1 * 1) ^ 2 ≤ (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 :=
      pow_le_pow_left₀ hF_nn (by linarith) 2
    have hmain2 : M₀ * ϱ ^ 2 * ((a_ker * β) * frobNorm (X.1 * 1) ^ 2 * r ^ n) ≤
        (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
          (M₀ * ϱ ^ 2 * r ^ ρ) := by
      have h1 : (a_ker * β) * frobNorm (X.1 * 1) ^ 2 * r ^ n ≤
          (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 * r ^ ρ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hFle hA_nn) hrn_le (pow_nonneg hr_pos.le n)
          hFE2_nn
      calc M₀ * ϱ ^ 2 * ((a_ker * β) * frobNorm (X.1 * 1) ^ 2 * r ^ n)
          ≤ M₀ * ϱ ^ 2 *
              ((a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 * r ^ ρ) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hM₀_pos.le (sq_nonneg _))
        _ = (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
              (M₀ * ϱ ^ 2 * r ^ ρ) := by ring
    have hsum : |hessKernel (carrierRange L) (a_ker * β) β Nf
          (simpleGroupOneParamRegular L X) ((z₀, μ) : Link4D Nc) e'| ≤
        (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 * (C_near * r ^ ρ) := by
      have e1 : (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
            (C_near * r ^ ρ) =
          (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
              (M₀ * ϱ ^ 2 * r ^ ρ) +
            (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
              ((30 * C_slope * C_dim + 4) * CD * Ca * C_poly * r ^ ρ) := by
        dsimp only [C_near]
        ring
      rw [e1]
      linarith only [hv, hmain, hmain2, hsmall0]
    refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hFE2_nn)
    exact mul_le_mul (by linarith) hθρ_r hrρ_nn (by linarith)
  · -- the second link beyond the ball
    have hK1 : 1 ≤ K := hρ.trans hρK
    have h2K_sw : ((2 * K : ℕ) : ℝ) ≤ c_sw * β := by
      have hcv1 : c_v ≤ c_sw / 2 := min_le_left _ _
      have hcvβ : c_v * β ≤ c_sw / 2 * β := mul_le_mul_of_nonneg_right hcv1 hβ_pos.le
      push_cast
      linarith only [hK_le, hcvβ]
    have h := hfarthm hNf z₀ μ (ρ := 2 * K) (by omega) hβ_s h2K_sw X e' (by omega) (by omega)
    obtain ⟨_, haK2⟩ := habs_pow hθsh0.le hθsh1.le (hCpoly2_le K) hCpoly2_pos.le
    have hθK_nn : 0 ≤ θ_sh ^ K := pow_nonneg hθsh0.le K
    have hθKρ : θ_sh ^ K ≤ θ_sh ^ ρ := pow_le_pow_of_le_one hθsh0.le hθsh1.le hρK
    have hfar_ar := far_arith_hkd (a := a_ker * β) (F := frobNorm (X.1 * 1))
      (E := entrySum (X.1 * 1)) (Csh := C_sh) (θK := θ_sh ^ K) (θρ := θ_sh ^ ρ) (Ca2 := Ca2)
      hA_nn hF_nn hE_nn hC_sh.le hθK_nn hθKρ haK2 hCa2_nn
    have e2 : θ_sh ^ (2 * K) = θ_sh ^ K * θ_sh ^ K := by ring
    rw [e2] at h
    refine (h.trans hfar_ar).trans (mul_le_mul_of_nonneg_left ?_ hFE2_nn)
    have hθρs_nn : 0 ≤ θ_sh ^ ρ := pow_nonneg hθsh0.le ρ
    exact mul_le_mul (by linarith) hθρ_s hθρs_nn (by linarith)

end

end Aperanton.HessianKernelEntriesDecayAtTheOrderOfTheSharpness4D
