/-
  Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D
  The moments of the Hessian kernel of the integrated slice of one block step, from the decay
  of the kernel, and with them the quadratic clause of the stiffness at the first rung with no
  hypothesis: mass, stiffness and a remainder whose constant is written out.
-/
import Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
import Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
import Aperanton.MassCoefficientOfTheHessianFormIsAtMostTheFarLayerSum4D
import Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D

set_option linter.style.header false

/-!
# The moments of the Hessian kernel from its decay, and the quadratic clause in closed form

## What it binds
The Hessian form `hessForm` of the integrated slice of one block step at the unit coarse field
and its kernel `hessKernel` (Wilson's mean of the stapled kernel read through a one-parameter
subgroup); the bound of the kernel at every distance from one fixed ball
(`hessKernel_abs_le_of_far_oneBall`); the stiffness tensor `stiffTensor` with its plane-wave
statement, and the form on a profile of one coordinate with `stiffnessCoeff` and
`fourthMoment`; the distance `siteInfDist` of the torus and the centred norm `centredNorm`.

## What it proves
* `HKM1` (`natAbs_valMinAbs_le_torusCoordDist`, `abs_centredCoord_le_siteInfDist`,
  `centredNorm_nonneg`, `abs_centredCoord_le_centredNorm`,
  `centredNorm_le_four_mul_siteInfDist`). The centred coordinates of a site are at most its
  distance from the origin, and the centred norm is at most four times that distance.
* `HKM2` (`sum_comp_siteInfDist_le`). The sum over the torus of a non-negative function of the
  distance is at most the sum over the distances `d` of `(2 d + 1)⁴` times the function.
* `HKM3` (`powGeomSum`, `summable_pow_mul_pow`, `powGeomSum_nonneg`, `sum_range_shell_le`). The
  series `Σ_d d ^ k θ ^ d` and the bound of the sum over the shells by it.
* `HKM4` (`sum_abs_mul_centredNorm_pow_le`). THE MOMENTS OF A KERNEL FROM ITS DECAY: FROM
  `|k z| ≤ K₀` everywhere and `|k z| ≤ A θ ^ ρ` beyond the distance `ρ + D` for `1 ≤ ρ ≤ R`,
  the `p`-th moment `Σ_z |k z| ‖z‖ ^ p`, `p ≥ 1`, is at most
  `(K₀ + A) / θ ^ (D + 1) · 81 · 4 ^ p · Σ_d d ^ (p + 4) θ ^ d + A θ ^ R Σ_z ‖z‖ ^ p`.
* `HKM5` (`abs_cov_form_le`, `abs_hessKernel_le`, `stiffnessCoeff_eq_stiffTensor`,
  `fourthMoment_le_sum_centredNorm`, `abs_stiffTensor_le`). Every entry of the Hessian kernel
  is at most `2 (|a| C₁)² + |a| C₂`; THE TWO NAMES OF THE STIFFNESS ARE ONE NUMBER:
  `stiffnessCoeff q μ ν = stiffTensor (dirKernel q μ) ν ν`; the fourth moment along one
  coordinate is at most the fourth moment in the centred norm; an entry of the stiffness
  tensor is at most half the second moment.
* `HKM6` (`hessMomentBound`, `hessKernel_moment_le`). THE MOMENTS OF THE HESSIAN KERNEL OF THE
  INTEGRATED SLICE ON WILSON'S MEASURE, on every doubled torus, for `β ≥ β_sh` with
  `c_sw β ≥ 1`, along every tangent vector `X` of every compact connected simple Lie group:
  the `p`-th moment is at most `hessMomentBound`, whose first term does not read the torus and
  whose second is `(a_ker β)² E (F + E) C_sh θ_sh ^ ⌊c_sw β⌋ Σ_z ‖z‖ ^ p`.
* `HKM7` (`abs_hessForm_coordProfile_sub_le_closedForm`,
  `abs_hessForm_waveCos_sub_le_closedForm`, `abs_stiffTensor_hessKernel_le_closedForm`). THE
  QUADRATIC CLAUSE AT THE FIRST RUNG WITH NO HYPOTHESIS: on a profile of one coordinate the
  second derivative of the integrated slice is the total of the kernel times the squared
  norm plus the stiffness times the squared increments, within one eighth of
  `hessMomentBound` at `p = 4` times the squared second increments; on a cosine wave it is
  the mass plus the stiffness tensor on the momentum, within `½ P⁴` times the same number;
  every entry of the stiffness tensor is at most half of `hessMomentBound` at `p = 2`.

## How it meets the other roots
The plane-wave statement of the stiffness tensor and the statement on a profile of one
coordinate carry the fourth moment of the kernel on their right sides. The bound of the kernel
at every distance from one fixed ball falls with the radius up to `c_sw β` and is flat beyond.
`HKM4` sums it: the near part of a moment is a number free of the torus, and the far part is
the flat value `θ_sh ^ ⌊c_sw β⌋` times the moment of the torus itself. On a torus of side `n`
the far part of the fourth moment is at most `(a_ker β)² E (F + E) C_sh θ_sh ^ ⌊c_sw β⌋ n⁸`
up to a constant: it is small as long as `n⁸ θ_sh ^ (c_sw β)` is. The decay across stride
groups in closed form reaches farther; its sum is the same lemma `HKM4` with its rate.

## Its strength
`HKM1` to `HKM5` take no named hypothesis. `HKM6` and `HKM7` take none either: the decay is
the library's theorem. The constants are of the order `(a_ker β)²`, the square of the size of
a kernel force; the fibre variance of a kernel force, which is of the order of `β`, is not
used. The value of the stiffness and the reflection half of the symmetry of its tensor are
not treated here. The count read from the finish line of the named statements stays seven.

## The domain of the theorems
`HKM1` to `HKM4`: every four-dimensional torus with nonzero sides. `HKM5`: every compact
second-countable Hausdorff group with a regular one-parameter subgroup; every kernel. `HKM6`,
`HKM7`: every compact connected simple Lie group, the kernel's sharpness `a_ker β` with
`0 < a_ker ≤ 1 / (10¹⁷ d²)`, every doubled torus.
-/

set_option autoImplicit false

namespace Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D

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
open Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D
open Aperanton.HessianKernelBoundAtEveryDistanceFromOneFixedBall4D
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.MassCoefficientOfTheHessianFormIsAtMostTheFarLayerSum4D
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D

noncomputable section

/-! ## Section 1 (`HKM1`). The centred norm against the distance of the torus -/

/-- **`HKM1` (`natAbs_valMinAbs_le_torusCoordDist`).** The absolute value of the centred
    representative of a point of the circle is at most its distance from `0`. -/
theorem natAbs_valMinAbs_le_torusCoordDist {n : ℕ} [NeZero n] (t : ZMod n) :
    t.valMinAbs.natAbs ≤ torusCoordDist n 0 t := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  unfold torusCoordDist
  rw [zero_sub, sub_zero, ZMod.neg_val]
  split_ifs with h
  · subst h
    simp
  · exact le_of_eq (min_comm _ _)

/-- **`HKM1` (`abs_centredCoord_le_siteInfDist`).** Every centred coordinate of a site is at
    most the distance of the site from the origin. -/
theorem abs_centredCoord_le_siteInfDist {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (z : Site4D N)
    (α : Fin 4) : |centredCoord (z α)| ≤ (siteInfDist (0 : Site4D N) z : ℝ) := by
  have h1 := natAbs_valMinAbs_le_torusCoordDist (z α)
  have h2 := torusCoordDist_zero_le_siteInfDist α z
  have h3 : |centredCoord (z α)| = (((z α).valMinAbs.natAbs : ℕ) : ℝ) := by
    unfold centredCoord
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h3]
  exact_mod_cast h1.trans h2

/-- **`HKM1` (`centredNorm_nonneg`).** The centred norm is not negative. -/
theorem centredNorm_nonneg {N : Fin 4 → ℕ} (z : Site4D N) : 0 ≤ centredNorm z := by
  unfold centredNorm
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- **`HKM1` (`abs_centredCoord_le_centredNorm`).** A centred coordinate is at most the centred
    norm. -/
theorem abs_centredCoord_le_centredNorm {N : Fin 4 → ℕ} (z : Site4D N) (α : Fin 4) :
    |centredCoord (z α)| ≤ centredNorm z := by
  unfold centredNorm
  exact Finset.single_le_sum (f := fun γ : Fin 4 ↦ |centredCoord (z γ)|)
    (fun γ _ ↦ abs_nonneg _) (Finset.mem_univ α)

/-- **`HKM1` (`centredNorm_le_four_mul_siteInfDist`).** The centred norm of a site is at most
    four times its distance from the origin. -/
theorem centredNorm_le_four_mul_siteInfDist {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (z : Site4D N) : centredNorm z ≤ 4 * (siteInfDist (0 : Site4D N) z : ℝ) := by
  unfold centredNorm
  calc ∑ α : Fin 4, |centredCoord (z α)|
      ≤ ∑ _α : Fin 4, (siteInfDist (0 : Site4D N) z : ℝ) :=
        Finset.sum_le_sum fun α _ ↦ abs_centredCoord_le_siteInfDist z α
    _ = 4 * (siteInfDist (0 : Site4D N) z : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

/-! ## Section 2 (`HKM2`). A sum over the torus of a function of the distance -/

/-- **`HKM2` (`sum_comp_siteInfDist_le`).** The sum over the torus of a non-negative function of
    the distance from the origin is at most the sum over the distances `d` of `(2 d + 1)⁴`
    times the function. -/
theorem sum_comp_siteInfDist_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (F : ℕ → ℝ)
    (hF : ∀ d, 0 ≤ F d) (J : ℕ) (hJ : ∀ z : Site4D N, siteInfDist (0 : Site4D N) z ≤ J) :
    ∑ z : Site4D N, F (siteInfDist (0 : Site4D N) z) ≤
      ∑ d ∈ Finset.range (J + 1), ((2 * d + 1 : ℕ) : ℝ) ^ 4 * F d := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Site4D N)))
    (t := Finset.range (J + 1)) (g := siteInfDist (0 : Site4D N))
    (fun z _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hJ z)))
    (fun z : Site4D N ↦ F (siteInfDist (0 : Site4D N) z))
  rw [← hfib]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hsub : (Finset.univ.filter fun z : Site4D N ↦ siteInfDist (0 : Site4D N) z = d) ⊆
      concentricBlockBall4D (0 : Site4D N) d := fun z hz ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_of_eq (Finset.mem_filter.mp hz).2⟩
  have hcard : ((Finset.univ.filter
      fun z : Site4D N ↦ siteInfDist (0 : Site4D N) z = d).card : ℝ) ≤
      ((2 * d + 1 : ℕ) : ℝ) ^ 4 := by
    exact_mod_cast (Finset.card_le_card hsub).trans
      (card_concentricBlockBall4D_le_orp2b (0 : Site4D N) d)
  calc ∑ z ∈ Finset.univ.filter (fun z : Site4D N ↦ siteInfDist (0 : Site4D N) z = d),
        F (siteInfDist (0 : Site4D N) z)
      = ∑ _z ∈ Finset.univ.filter (fun z : Site4D N ↦ siteInfDist (0 : Site4D N) z = d),
          F d :=
        Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]
    _ = ((Finset.univ.filter
          fun z : Site4D N ↦ siteInfDist (0 : Site4D N) z = d).card : ℝ) * F d := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * d + 1 : ℕ) : ℝ) ^ 4 * F d := mul_le_mul_of_nonneg_right hcard (hF d)

/-! ## Section 3 (`HKM3`). The series of a power times a geometric sequence -/

/-- **`HKM3` (`powGeomSum`).** The sum over `d` of `d ^ k θ ^ d`. -/
def powGeomSum (k : ℕ) (θ : ℝ) : ℝ := ∑' d : ℕ, (d : ℝ) ^ k * θ ^ d

/-- **`HKM3` (`summable_pow_mul_pow`).** For `0 ≤ θ < 1` the series is summable. -/
theorem summable_pow_mul_pow (k : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    Summable fun d : ℕ ↦ (d : ℝ) ^ k * θ ^ d :=
  summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_eq_abs, abs_of_nonneg h0])

/-- **`HKM3` (`powGeomSum_nonneg`).** The sum is not negative. -/
theorem powGeomSum_nonneg (k : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) : 0 ≤ powGeomSum k θ :=
  tsum_nonneg fun d ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg d) k) (pow_nonneg h0 d)

/-- **`HKM3` (`sum_range_shell_le`).** The sum over the distances of the count of a shell, the
    `p`-th power of four times the distance and `θ ^ d` is at most `81 · 4 ^ p` times the
    series of the power `p + 4`, for `p ≥ 1`. -/
theorem sum_range_shell_le (p : ℕ) (hp : 1 ≤ p) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (J : ℕ) :
    ∑ d ∈ Finset.range (J + 1), ((2 * d + 1 : ℕ) : ℝ) ^ 4 * ((4 * (d : ℝ)) ^ p * θ ^ d) ≤
      81 * 4 ^ p * powGeomSum (p + 4) θ := by
  have hp0 : p ≠ 0 := by omega
  have hterm : ∀ d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 * ((4 * (d : ℝ)) ^ p * θ ^ d) ≤
      81 * 4 ^ p * ((d : ℝ) ^ (p + 4) * θ ^ d) := by
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have e1 : (4 * ((0 : ℕ) : ℝ)) ^ p = 0 := by rw [Nat.cast_zero, mul_zero, zero_pow hp0]
      have e2 : (((0 : ℕ) : ℝ)) ^ (p + 4) = 0 := by rw [Nat.cast_zero, zero_pow (by omega)]
      rw [e1, e2]
      simp
    · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have h3 : ((2 * d + 1 : ℕ) : ℝ) ≤ 3 * (d : ℝ) := by
        push_cast
        linarith
      have h3' : ((2 * d + 1 : ℕ) : ℝ) ^ 4 ≤ (3 * (d : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h3 4
      have hθ : 0 ≤ θ ^ d := pow_nonneg h0 d
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      calc ((2 * d + 1 : ℕ) : ℝ) ^ 4 * ((4 * (d : ℝ)) ^ p * θ ^ d)
          ≤ (3 * (d : ℝ)) ^ 4 * ((4 * (d : ℝ)) ^ p * θ ^ d) :=
            mul_le_mul_of_nonneg_right h3'
              (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) hd0) p) hθ)
        _ = 81 * 4 ^ p * ((d : ℝ) ^ (p + 4) * θ ^ d) := by
            rw [mul_pow, mul_pow, pow_add]
            ring
  calc ∑ d ∈ Finset.range (J + 1), ((2 * d + 1 : ℕ) : ℝ) ^ 4 * ((4 * (d : ℝ)) ^ p * θ ^ d)
      ≤ ∑ d ∈ Finset.range (J + 1), 81 * 4 ^ p * ((d : ℝ) ^ (p + 4) * θ ^ d) :=
        Finset.sum_le_sum fun d _ ↦ hterm d
    _ = 81 * 4 ^ p * ∑ d ∈ Finset.range (J + 1), (d : ℝ) ^ (p + 4) * θ ^ d := by
        rw [Finset.mul_sum]
    _ ≤ 81 * 4 ^ p * powGeomSum (p + 4) θ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (summable_pow_mul_pow (p + 4) h0 h1).sum_le_tsum _
          (fun d _ ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg d) _) (pow_nonneg h0 d))

/-! ## Section 4 (`HKM4`). The moments of a kernel from a bound of its entries and a decay -/

/-- **`HKM4` (`sum_abs_mul_centredNorm_pow_le`).** THE MOMENTS OF A KERNEL FROM ITS DECAY. Let
    `k` be a function on the torus with `|k z| ≤ K₀` at every site and `|k z| ≤ A θ ^ ρ` at
    every site farther than `ρ + D` from the origin, for every `1 ≤ ρ ≤ R`. Then for `p ≥ 1`
    the `p`-th moment `Σ_z |k z| ‖z‖ ^ p` is at most
    `(K₀ + A) / θ ^ (D + 1) · 81 · 4 ^ p · Σ_d d ^ (p + 4) θ ^ d + A θ ^ R Σ_z ‖z‖ ^ p`. -/
theorem sum_abs_mul_centredNorm_pow_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (k : Site4D N → ℝ) {K₀ A θ : ℝ} (hK₀ : 0 ≤ K₀) (hA : 0 ≤ A) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (D R : ℕ) (hR : 1 ≤ R) (hprior : ∀ z : Site4D N, |k z| ≤ K₀)
    (hdecay : ∀ (z : Site4D N) (ρ : ℕ), 1 ≤ ρ → ρ ≤ R →
      ρ + D < siteInfDist (0 : Site4D N) z → |k z| ≤ A * θ ^ ρ)
    (p : ℕ) (hp : 1 ≤ p) :
    ∑ z : Site4D N, |k z| * centredNorm z ^ p ≤
      (K₀ + A) / θ ^ (D + 1) * (81 * 4 ^ p * powGeomSum (p + 4) θ) +
        A * θ ^ R * ∑ z : Site4D N, centredNorm z ^ p := by
  have hθd : 0 < θ ^ (D + 1) := pow_pos hθ0 _
  have hKA : 0 ≤ (K₀ + A) / θ ^ (D + 1) := div_nonneg (add_nonneg hK₀ hA) hθd.le
  have hpt : ∀ z : Site4D N, |k z| ≤
      (K₀ + A) / θ ^ (D + 1) * θ ^ siteInfDist (0 : Site4D N) z + A * θ ^ R := by
    intro z
    have hAR : 0 ≤ A * θ ^ R := mul_nonneg hA (pow_nonneg hθ0.le R)
    by_cases hd : siteInfDist (0 : Site4D N) z ≤ D + 1
    · have h1 : θ ^ (D + 1) ≤ θ ^ siteInfDist (0 : Site4D N) z :=
        pow_le_pow_of_le_one hθ0.le hθ1.le hd
      have h2 : K₀ ≤ (K₀ + A) / θ ^ (D + 1) * θ ^ siteInfDist (0 : Site4D N) z := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hθd]
        calc K₀ * θ ^ (D + 1) ≤ K₀ * θ ^ siteInfDist (0 : Site4D N) z :=
              mul_le_mul_of_nonneg_left h1 hK₀
          _ ≤ (K₀ + A) * θ ^ siteInfDist (0 : Site4D N) z :=
              mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hθ0.le _)
      linarith [hprior z]
    · rw [not_le] at hd
      have hρ1 : 1 ≤ min (siteInfDist (0 : Site4D N) z - D - 1) R := le_min (by omega) hR
      have hρR : min (siteInfDist (0 : Site4D N) z - D - 1) R ≤ R := min_le_right _ _
      have hρd : min (siteInfDist (0 : Site4D N) z - D - 1) R + D <
          siteInfDist (0 : Site4D N) z := by
        have := min_le_left (siteInfDist (0 : Site4D N) z - D - 1) R
        omega
      have hk := hdecay z _ hρ1 hρR hρd
      have hsplit : θ ^ (siteInfDist (0 : Site4D N) z - D - 1) =
          θ ^ siteInfDist (0 : Site4D N) z / θ ^ (D + 1) := by
        rw [eq_div_iff hθd.ne', ← pow_add]
        congr 1
        omega
      have hmin : θ ^ min (siteInfDist (0 : Site4D N) z - D - 1) R ≤
          θ ^ siteInfDist (0 : Site4D N) z / θ ^ (D + 1) + θ ^ R := by
        rcases min_choice (siteInfDist (0 : Site4D N) z - D - 1) R with h | h
        · rw [h, hsplit]
          exact le_add_of_nonneg_right (pow_nonneg hθ0.le R)
        · rw [h]
          exact le_add_of_nonneg_left (div_nonneg (pow_nonneg hθ0.le _) hθd.le)
      have hmono : A / θ ^ (D + 1) * θ ^ siteInfDist (0 : Site4D N) z ≤
          (K₀ + A) / θ ^ (D + 1) * θ ^ siteInfDist (0 : Site4D N) z :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) hθd.le) (pow_nonneg hθ0.le _)
      calc |k z| ≤ A * θ ^ min (siteInfDist (0 : Site4D N) z - D - 1) R := hk
        _ ≤ A * (θ ^ siteInfDist (0 : Site4D N) z / θ ^ (D + 1) + θ ^ R) :=
            mul_le_mul_of_nonneg_left hmin hA
        _ = A / θ ^ (D + 1) * θ ^ siteInfDist (0 : Site4D N) z + A * θ ^ R := by ring
        _ ≤ (K₀ + A) / θ ^ (D + 1) * θ ^ siteInfDist (0 : Site4D N) z + A * θ ^ R := by
            linarith
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ z : Site4D N, siteInfDist (0 : Site4D N) z ≤ J :=
    ⟨Finset.univ.sup fun z : Site4D N ↦ siteInfDist (0 : Site4D N) z, fun z ↦
      Finset.le_sup (f := fun z : Site4D N ↦ siteInfDist (0 : Site4D N) z)
        (Finset.mem_univ z)⟩
  have hnorm : ∀ z : Site4D N,
      centredNorm z ^ p ≤ (4 * (siteInfDist (0 : Site4D N) z : ℝ)) ^ p := fun z ↦
    pow_le_pow_left₀ (centredNorm_nonneg z) (centredNorm_le_four_mul_siteInfDist z) p
  have hfirst : ∑ z : Site4D N, θ ^ siteInfDist (0 : Site4D N) z * centredNorm z ^ p ≤
      81 * 4 ^ p * powGeomSum (p + 4) θ := by
    calc ∑ z : Site4D N, θ ^ siteInfDist (0 : Site4D N) z * centredNorm z ^ p
        ≤ ∑ z : Site4D N, (4 * (siteInfDist (0 : Site4D N) z : ℝ)) ^ p *
            θ ^ siteInfDist (0 : Site4D N) z :=
          Finset.sum_le_sum fun z _ ↦ by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hnorm z) (pow_nonneg hθ0.le _)
      _ ≤ ∑ d ∈ Finset.range (J + 1),
            ((2 * d + 1 : ℕ) : ℝ) ^ 4 * ((4 * (d : ℝ)) ^ p * θ ^ d) :=
          sum_comp_siteInfDist_le (fun d ↦ (4 * (d : ℝ)) ^ p * θ ^ d)
            (fun d ↦ mul_nonneg
              (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) p)
              (pow_nonneg hθ0.le d)) J hJ
      _ ≤ 81 * 4 ^ p * powGeomSum (p + 4) θ := sum_range_shell_le p hp hθ0.le hθ1 J
  calc ∑ z : Site4D N, |k z| * centredNorm z ^ p
      ≤ ∑ z : Site4D N, ((K₀ + A) / θ ^ (D + 1) *
            (θ ^ siteInfDist (0 : Site4D N) z * centredNorm z ^ p) +
          A * θ ^ R * centredNorm z ^ p) :=
        Finset.sum_le_sum fun z _ ↦ by
          have h := mul_le_mul_of_nonneg_right (hpt z) (pow_nonneg (centredNorm_nonneg z) p)
          calc |k z| * centredNorm z ^ p
              ≤ ((K₀ + A) / θ ^ (D + 1) * θ ^ siteInfDist (0 : Site4D N) z + A * θ ^ R) *
                  centredNorm z ^ p := h
            _ = (K₀ + A) / θ ^ (D + 1) *
                  (θ ^ siteInfDist (0 : Site4D N) z * centredNorm z ^ p) +
                A * θ ^ R * centredNorm z ^ p := by ring
    _ = (K₀ + A) / θ ^ (D + 1) *
            ∑ z : Site4D N, θ ^ siteInfDist (0 : Site4D N) z * centredNorm z ^ p +
          A * θ ^ R * ∑ z : Site4D N, centredNorm z ^ p := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (K₀ + A) / θ ^ (D + 1) * (81 * 4 ^ p * powGeomSum (p + 4) θ) +
          A * θ ^ R * ∑ z : Site4D N, centredNorm z ^ p := by
        linarith [mul_le_mul_of_nonneg_left hfirst hKA]

/-! ## Section 5 (`HKM5`). The entries of the Hessian kernel, and the two names of the stiffness -/

/-- **`HKM5` (`abs_cov_form_le`).** A covariance minus a multiple of a mean, from the bounds of
    its four means. -/
theorem abs_cov_form_le {m12 m1 m2 m4 c B B2 : ℝ} (h12 : |m12| ≤ B ^ 2) (h1 : |m1| ≤ B)
    (h2 : |m2| ≤ B) (h4 : |m4| ≤ B2) (hc : |c| ≤ 1) :
    |-(m12 - m1 * m2) - c * m4| ≤ 2 * B ^ 2 + B2 := by
  have hB : 0 ≤ B := (abs_nonneg _).trans h1
  have e1 : |m1 * m2| ≤ B ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul h1 h2 (abs_nonneg _) hB
  have e2 : |c * m4| ≤ B2 := by
    rw [abs_mul]
    calc |c| * |m4| ≤ 1 * B2 := mul_le_mul hc h4 (abs_nonneg _) zero_le_one
      _ = B2 := one_mul _
  have e3 : |m12 - m1 * m2| ≤ |m12| + |m1 * m2| := abs_sub _ _
  calc |-(m12 - m1 * m2) - c * m4| ≤ |-(m12 - m1 * m2)| + |c * m4| := abs_sub _ _
    _ = |m12 - m1 * m2| + |c * m4| := by rw [abs_neg]
    _ ≤ 2 * B ^ 2 + B2 := by linarith

/-- **`HKM5` (`abs_hessKernel_le`).** EVERY ENTRY OF THE HESSIAN KERNEL of the integrated slice
    is at most `2 (|a| C₁)² + |a| C₂`, where `C₁` and `C₂` bound the first and the second
    derivative function of the plaquette function along the subgroup. -/
theorem abs_hessKernel_le (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] {s : G → ℝ}
    (hs : Continuous s) (a β : ℝ) (R : OneParamRegular G s) {C₁ C₂ : ℝ}
    (hC₁ : ∀ g : G, |R.s₁ g| ≤ C₁) (hC₂ : ∀ g : G, |R.s₂ g| ≤ C₂) (e e' : Link4D Nc) :
    |hessKernel G a β Nf R e e'| ≤ 2 * (|a| * C₁) ^ 2 + |a| * C₂ := by
  rw [hessKernel_eq]
  have hκ : Continuous fun U : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a _
  have hκpos : ∀ U : Link4D Nf → G,
      0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (fun _ ↦ 1) :=
    fun U ↦ stapledBlockKer_pos G hs a U _
  have hact : ∀ (U : Link4D Nf → G) (ℓ : Link4D Nc), |stapledLinkAct R.s₁ a U ℓ 1| ≤ |a| * C₁ :=
    fun U ℓ ↦
      HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D.abs_stapledLinkAct_le
        hC₁ a U ℓ 1
  have hB : 0 ≤ |a| * C₁ :=
    (abs_nonneg _).trans (hact (fun _ ↦ 1) e)
  have h12 := abs_softFibreMean_le (N := Nf) hs β hκ hκpos
    (F := fun U ↦ stapledLinkAct R.s₁ a U e 1 * stapledLinkAct R.s₁ a U e' 1)
    ((continuous_stapledLinkAct_fineField R.cont_s₁ a e 1).mul
      (continuous_stapledLinkAct_fineField R.cont_s₁ a e' 1))
    (B := (|a| * C₁) ^ 2) (fun U ↦ by
      rw [abs_mul, sq]
      exact mul_le_mul (hact U e) (hact U e') (abs_nonneg _) hB)
  have h1 := abs_softFibreMean_le (N := Nf) hs β hκ hκpos
    (F := fun U ↦ stapledLinkAct R.s₁ a U e 1)
    (continuous_stapledLinkAct_fineField R.cont_s₁ a e 1) (B := |a| * C₁)
    (fun U ↦ hact U e)
  have h2 := abs_softFibreMean_le (N := Nf) hs β hκ hκpos
    (F := fun U ↦ stapledLinkAct R.s₁ a U e' 1)
    (continuous_stapledLinkAct_fineField R.cont_s₁ a e' 1) (B := |a| * C₁)
    (fun U ↦ hact U e')
  have h4 := abs_softFibreMean_le (N := Nf) hs β hκ hκpos
    (F := fun U ↦ stapledLinkAct R.s₂ a U e' 1)
    (continuous_stapledLinkAct_fineField R.cont_s₂ a e' 1) (B := |a| * C₂)
    (fun U ↦
      HessianOfTheIntegratedSliceAlongAOneParameterSubgroupIsGaugeNull4D.abs_stapledLinkAct_le
        hC₂ a U e' 1)
  have hc : |(if e' = e then (1 : ℝ) else 0)| ≤ 1 := by
    split_ifs
    · rw [abs_one]
    · rw [abs_zero]
      exact zero_le_one
  exact abs_cov_form_le h12 h1 h2 h4 hc

/-- **`HKM5` (`stiffnessCoeff_eq_stiffTensor`).** THE TWO NAMES OF THE STIFFNESS: the stiffness
    of a kernel of the direction `μ` along the coordinate `ν` is the diagonal entry `(ν, ν)`
    of the stiffness tensor of that kernel. -/
theorem stiffnessCoeff_eq_stiffTensor {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ) (μ ν : Fin 4) :
    stiffnessCoeff q μ ν = stiffTensor (dirKernel q μ) ν ν := by
  unfold stiffnessCoeff stiffTensor
  congr 1
  exact Finset.sum_congr rfl fun z _ ↦ by ring

/-- **`HKM5` (`fourthMoment_le_sum_centredNorm`).** The fourth moment along one coordinate is
    at most the fourth moment in the centred norm. -/
theorem fourthMoment_le_sum_centredNorm {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (q : Link4D N → Link4D N → ℝ) (μ ν : Fin 4) :
    fourthMoment q μ ν ≤ ∑ z : Site4D N, |dirKernel q μ z| * centredNorm z ^ 4 := by
  unfold fourthMoment
  refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h := abs_centredCoord_le_centredNorm z ν
  calc centredCoord (z ν) ^ 4 = |centredCoord (z ν)| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    _ ≤ centredNorm z ^ 4 := pow_le_pow_left₀ (abs_nonneg _) h 4

/-- **`HKM5` (`abs_stiffTensor_le`).** Every entry of the stiffness tensor of a kernel is at
    most half its second moment in the centred norm. -/
theorem abs_stiffTensor_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (k : Site4D N → ℝ)
    (ν ρ : Fin 4) :
    |stiffTensor k ν ρ| ≤ 1 / 2 * ∑ z : Site4D N, |k z| * centredNorm z ^ 2 := by
  unfold stiffTensor
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
  rw [abs_mul, abs_mul, mul_assoc, sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (abs_centredCoord_le_centredNorm z ν) (abs_centredCoord_le_centredNorm z ρ)
      (abs_nonneg _) (centredNorm_nonneg z)) (abs_nonneg _)

/-! ## Section 6 (`HKM6`). The moments of the Hessian kernel of the integrated slice -/

/-- **`HKM6` (`hessMomentBound`).** The bound of the `p`-th moment of the Hessian kernel: `E₁`,
    `E₂`, `F₁` are the entry sums of `X` and of `X X` and the Frobenius norm of `X`, `a` the
    sharpness, `C` and `θ` the constant and the rate of the decay, `D` its offset, `R` its
    largest radius and `S` the `p`-th moment of the torus itself. -/
def hessMomentBound (E₁ E₂ F₁ a C θ : ℝ) (D R p : ℕ) (S : ℝ) : ℝ :=
  (2 * (|a| * E₁) ^ 2 + |a| * E₂ + a ^ 2 * (E₁ * (F₁ + E₁)) * C) / θ ^ (D + 1 + 1) *
      (81 * 4 ^ p * powGeomSum (p + 4) θ) +
    a ^ 2 * (E₁ * (F₁ + E₁)) * C * θ ^ R * S

/-- **`HKM6` (`hessKernel_moment_le`).** THE MOMENTS OF THE HESSIAN KERNEL OF THE INTEGRATED
    SLICE, ON WILSON'S MEASURE. There are `D_sh`, `c_sw`, `β_sh`, `C_sh`, `θ_sh < 1`, free of
    the coupling and of the torus, such that on every doubled torus, for every direction,
    every coupling `β ≥ β_sh` with `c_sw β ≥ 1`, every tangent vector `X` and every `p ≥ 1`,
    the `p`-th moment of the kernel of that direction is at most `hessMomentBound`. -/
theorem hessKernel_moment_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_sh : ℕ) (c_sw β_sh C_sh θ_sh : ℝ),
      0 < D_sh ∧ 0 < c_sw ∧ 1 ≤ β_sh ∧ 0 < C_sh ∧ 0 < θ_sh ∧ θ_sh < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ : Fin 4) {β : ℝ} (_hβ : β_sh ≤ β)
        (_hβc : 1 ≤ c_sw * β) (X : rangeTangent L) (p : ℕ) (_hp : 1 ≤ p),
        ∑ z : Site4D Nc, |dirKernel
            (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X))
            μ z| * centredNorm z ^ p ≤
          hessMomentBound (entrySum (X.1 * 1)) (entrySum (X.1 * (X.1 * 1)))
            (frobNorm (X.1 * 1)) (a_ker * β) C_sh θ_sh D_sh ⌊c_sw * β⌋₊ p
            (∑ z : Site4D Nc, centredNorm z ^ p) := by
  obtain ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, hball⟩ :=
    hessKernel_abs_le_of_far_oneBall L ha_pos ha_max
  refine ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, ?_⟩
  intro Nc Nf _ _ hNf μ β hβ hβc X p hp
  have hE_nn : 0 ≤ entrySum (X.1 * 1) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hE2_nn : 0 ≤ entrySum (X.1 * (X.1 * 1)) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * (X.1 * 1)) 1)
  have hA : 0 ≤ (a_ker * β) ^ 2 *
      (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) * C_sh :=
    mul_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg hE_nn (add_nonneg (frobNorm_nonneg _) hE_nn))) hC.le
  have hK₀ : 0 ≤ 2 * (|a_ker * β| * entrySum (X.1 * 1)) ^ 2 +
      |a_ker * β| * entrySum (X.1 * (X.1 * 1)) :=
    add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (abs_nonneg _) hE2_nn)
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβ1.trans hβ)
  have hR : 1 ≤ ⌊c_sw * β⌋₊ := Nat.le_floor (by exact_mod_cast hβc)
  have hprior : ∀ z : Site4D Nc,
      |dirKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
          (simpleGroupOneParamRegular L X)) μ z| ≤
        2 * (|a_ker * β| * entrySum (X.1 * 1)) ^ 2 +
          |a_ker * β| * entrySum (X.1 * (X.1 * 1)) := fun z ↦
    abs_hessKernel_le (carrierRange L) (continuous_matrixPlaq L) (a_ker * β) β
      (simpleGroupOneParamRegular L X) (fun g ↦ abs_trPair_le L (X.1 * 1) g)
      (fun g ↦ abs_trPair_le L (X.1 * (X.1 * 1)) g) _ _
  have hdecay : ∀ (z : Site4D Nc) (ρ : ℕ), 1 ≤ ρ → ρ ≤ ⌊c_sw * β⌋₊ →
      ρ + (D_sh + 1) < siteInfDist (0 : Site4D Nc) z →
      |dirKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
          (simpleGroupOneParamRegular L X)) μ z| ≤
        (a_ker * β) ^ 2 *
          (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) * C_sh *
          θ_sh ^ ρ := by
    intro z ρ hρ1 hρR hfar
    have hρ_sw : (ρ : ℝ) ≤ c_sw * β :=
      (Nat.cast_le.mpr hρR).trans (Nat.floor_le (mul_nonneg hc.le hβ_pos.le))
    have hfar₁ : ρ + D_sh < siteInfDist (0 : Site4D Nc) z := by omega
    have hfar₂ : ρ + D_sh < siteInfDist (0 : Site4D Nc) (shiftSite4D z μ) := by
      have h1 := siteInfDist_triangle (0 : Site4D Nc) (shiftSite4D z μ) z
      have h2 : siteInfDist (shiftSite4D z μ) z ≤ 1 := by
        rw [siteInfDist_symm]
        exact siteInfDist_shiftSite4D_le_one z μ
      omega
    have h := hball hNf (0 : Site4D Nc) μ hρ1 hβ hρ_sw X ((z, μ) : Link4D Nc) hfar₁ hfar₂
    calc |dirKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
            (simpleGroupOneParamRegular L X)) μ z|
        ≤ (a_ker * β) ^ 2 *
            (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) *
            (C_sh * θ_sh ^ ρ) := h
      _ = (a_ker * β) ^ 2 *
            (entrySum (X.1 * 1) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1))) * C_sh *
            θ_sh ^ ρ := by ring
  exact sum_abs_mul_centredNorm_pow_le _ hK₀ hA hθ0 hθ1 (D_sh + 1) ⌊c_sw * β⌋₊ hR hprior
    hdecay p hp

/-! ## Section 7 (`HKM7`). The quadratic clause at the first rung in closed form -/

/-- **`HKM7` (`abs_hessForm_coordProfile_sub_le_closedForm`).** THE SECOND DERIVATIVE OF THE
    INTEGRATED SLICE ON A PROFILE OF ONE COORDINATE, IN CLOSED FORM: the total of the kernel
    times the squared norm plus the stiffness times the squared increments, within one eighth
    of `hessMomentBound` at `p = 4` times the squared second increments. -/
theorem abs_hessForm_coordProfile_sub_le_closedForm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_sh : ℕ) (c_sw β_sh C_sh θ_sh : ℝ),
      0 < D_sh ∧ 0 < c_sw ∧ 1 ≤ β_sh ∧ 0 < C_sh ∧ 0 < θ_sh ∧ θ_sh < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ ν : Fin 4) {β : ℝ} (_hβ : β_sh ≤ β)
        (_hβc : 1 ≤ c_sw * β) (X : rangeTangent L) (u : Site4D Nc → ℝ)
        (_hu : ∀ x y : Site4D Nc, x ν = y ν → u x = u y),
        |hessForm (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
              (profileField μ u) (profileField μ u) -
            ((∑ z : Site4D Nc, dirKernel
                (hessKernel (carrierRange L) (a_ker * β) β Nf
                  (simpleGroupOneParamRegular L X)) μ z) * ∑ x : Site4D Nc, u x ^ 2 +
              stiffnessCoeff (N := Nc)
                  (hessKernel (carrierRange L) (a_ker * β) β Nf
                    (simpleGroupOneParamRegular L X)) μ ν *
                incSq u (coordStep ν))| ≤
          1 / 8 * (hessMomentBound (entrySum (X.1 * 1)) (entrySum (X.1 * (X.1 * 1)))
            (frobNorm (X.1 * 1)) (a_ker * β) C_sh θ_sh D_sh ⌊c_sw * β⌋₊ 4
            (∑ z : Site4D Nc, centredNorm z ^ 4) * inc2Sq u (coordStep ν)) := by
  obtain ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, hmom⟩ :=
    hessKernel_moment_le L ha_pos ha_max
  refine ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, ?_⟩
  intro Nc Nf _ _ hNf μ ν β hβ hβc X u hu
  have h1 := abs_hessForm_coordProfile_sub_le_simpleGroup L hNf (a_ker * β) β X μ ν u hu
  have h2 := fourthMoment_le_sum_centredNorm (N := Nc)
    (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)) μ ν
  have h3 := hmom hNf μ hβ hβc X 4 (by norm_num)
  have hI : 0 ≤ inc2Sq u (coordStep ν) := by
    unfold inc2Sq
    exact Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  refine h1.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact mul_le_mul_of_nonneg_right (h2.trans h3) hI

/-- **`HKM7` (`abs_hessForm_waveCos_sub_le_closedForm`).** THE SECOND DERIVATIVE OF THE
    INTEGRATED SLICE ON A PLANE WAVE, IN CLOSED FORM: the mass plus the stiffness tensor on
    the momentum, within `½ P⁴` times `hessMomentBound` at `p = 4`, for a cosine wave whose
    momentum has every component at most `P`. -/
theorem abs_hessForm_waveCos_sub_le_closedForm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_sh : ℕ) (c_sw β_sh C_sh θ_sh : ℝ),
      0 < D_sh ∧ 0 < c_sw ∧ 1 ≤ β_sh ∧ 0 < C_sh ∧ 0 < θ_sh ∧ θ_sh < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ : Fin 4) {β : ℝ} (_hβ : β_sh ≤ β)
        (_hβc : 1 ≤ c_sw * β) (X : rangeTangent L) (n : Fin 4 → ℤ) {P : ℝ}
        (_hP : ∀ ν : Fin 4, |2 * Real.pi * (n ν : ℝ) / (Nc ν : ℝ)| ≤ P),
        |hessForm (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
              (profileField μ (waveCos (N := Nc) n)) (profileField μ (waveCos (N := Nc) n)) -
            (∑ z : Site4D Nc, dirKernel
                (hessKernel (carrierRange L) (a_ker * β) β Nf
                  (simpleGroupOneParamRegular L X)) μ z +
              ∑ ν : Fin 4, ∑ ρ : Fin 4,
                (2 * Real.pi * (n ν : ℝ) / (Nc ν : ℝ)) *
                    (2 * Real.pi * (n ρ : ℝ) / (Nc ρ : ℝ)) *
                  stiffTensor (N := Nc) (dirKernel
                    (hessKernel (carrierRange L) (a_ker * β) β Nf
                      (simpleGroupOneParamRegular L X)) μ) ν ρ) *
              ∑ x : Site4D Nc, waveCos n x ^ 2| ≤
          1 / 2 * P ^ 4 * hessMomentBound (entrySum (X.1 * 1)) (entrySum (X.1 * (X.1 * 1)))
            (frobNorm (X.1 * 1)) (a_ker * β) C_sh θ_sh D_sh ⌊c_sw * β⌋₊ 4
            (∑ z : Site4D Nc, centredNorm z ^ 4) * ∑ x : Site4D Nc, waveCos n x ^ 2 := by
  obtain ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, hmom⟩ :=
    hessKernel_moment_le L ha_pos ha_max
  refine ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, ?_⟩
  intro Nc Nf _ _ hNf μ β hβ hβc X n P hP
  rw [hessForm_profileField (carrierRange L) (continuous_matrixPlaq L) (a_ker * β) β
    (simpleGroupOneParamRegular L X) μ (waveCos n)]
  have h1 := abs_dirForm_waveCos_sub_mass_add_stiffness_le
    (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X))
    (fun z x y μ ν ↦ hessKernel_translation (carrierRange L) hNf (a_ker * β) β
      (simpleGroupOneParamRegular L X) z x y μ ν) μ n hP
  have h3 := hmom hNf μ hβ hβc X 4 (by norm_num)
  have hS : 0 ≤ ∑ x : Site4D Nc, waveCos n x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have hP4 : 0 ≤ 1 / 2 * P ^ 4 := by positivity
  refine h1.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hP4) hS

/-- **`HKM7` (`abs_stiffTensor_hessKernel_le_closedForm`).** EVERY ENTRY OF THE STIFFNESS TENSOR
    of the integrated slice at the first rung is at most half of `hessMomentBound` at
    `p = 2`. -/
theorem abs_stiffTensor_hessKernel_le_closedForm
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_sh : ℕ) (c_sw β_sh C_sh θ_sh : ℝ),
      0 < D_sh ∧ 0 < c_sw ∧ 1 ≤ β_sh ∧ 0 < C_sh ∧ 0 < θ_sh ∧ θ_sh < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ ν ρ : Fin 4) {β : ℝ} (_hβ : β_sh ≤ β)
        (_hβc : 1 ≤ c_sw * β) (X : rangeTangent L),
        |stiffTensor (N := Nc) (dirKernel
            (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X))
            μ) ν ρ| ≤
          1 / 2 * hessMomentBound (entrySum (X.1 * 1)) (entrySum (X.1 * (X.1 * 1)))
            (frobNorm (X.1 * 1)) (a_ker * β) C_sh θ_sh D_sh ⌊c_sw * β⌋₊ 2
            (∑ z : Site4D Nc, centredNorm z ^ 2) := by
  obtain ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, hmom⟩ :=
    hessKernel_moment_le L ha_pos ha_max
  refine ⟨D_sh, c_sw, β_sh, C_sh, θ_sh, hD, hc, hβ1, hC, hθ0, hθ1, ?_⟩
  intro Nc Nf _ _ hNf μ ν ρ β hβ hβc X
  have h1 := abs_stiffTensor_le (N := Nc) (dirKernel
    (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)) μ) ν ρ
  have h3 := hmom hNf μ hβ hβc X 2 (by norm_num)
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))

end

end Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D
