/-
  Aperanton.MomentsOfTheHessianKernelAtTheOrderOfTheSharpness4D
  The moments of the Hessian kernel of the integrated slice at the first rung are of the order
  of the sharpness `a_ker β`, with constants free of the coupling and of the torus; the
  quadratic clause and the stiffness tensor in closed form with these moments.
-/
import Aperanton.HessianKernelEntriesDecayAtTheOrderOfTheSharpness4D
import Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D

set_option linter.style.header false

/-!
# The moments of the Hessian kernel at the order of the sharpness

## What it binds

The Hessian kernel of the integrated slice at the unit coarse field (`hessKernel`), its kernel
of one direction (`dirKernel`), the moments of a kernel from a bound of its entries and a decay
(`sum_abs_mul_centredNorm_pow_le`), the entries of the order of the sharpness of
`KernelForceVarianceAndHessianKernelEntriesOfTheOrderOfTheSharpness4D`, and their decay at that
order of `HessianKernelEntriesDecayAtTheOrderOfTheSharpness4D`.

## What it proves

* `hessKernel_abs_le_orderOfSharpness_uniform`: EVERY ENTRY IS AT MOST A MULTIPLE OF THE
  SHARPNESS, with no radius in the bound: `(a_ker β) (C_p (‖X‖ + E)² + entrySum (X X))` for
  every two coarse links, `β ≥ β_p` and `c_p β ≥ 1`.
* `hessMomentBoundSharp`: the bound of the `p`-th moment,
  `a ((2 C (F + E)² + E₂) / θ ^ (D + 1) · 81 · 4 ^ p · Σ_d d ^ (p + 4) θ ^ d +
  C (F + E)² θ ^ R S)`.
* `hessKernel_moment_le_orderOfSharpness`: THE MOMENTS AT THE ORDER OF THE SHARPNESS. There are
  `D_m`, `c_m`, `β_m`, `C_m`, `θ_m < 1`, free of the coupling and of the torus, such that on
  every doubled torus, for every direction, `β ≥ β_m` with `c_m β ≥ 1`, every tangent vector
  `X` and every `p ≥ 1`, the `p`-th moment of the kernel of that direction is at most
  `hessMomentBoundSharp` at `a = a_ker β`, `R = ⌊c_m β⌋` and `S` the `p`-th moment of the
  torus.
* `abs_hessForm_coordProfile_sub_le_sharp`, `abs_hessForm_waveCos_sub_le_sharp`,
  `abs_stiffTensor_hessKernel_le_sharp`: the quadratic clause on a profile of one coordinate
  and on a plane wave, and every entry of the stiffness tensor, with these moments.

## How it meets the other roots

Root 1178 bounds the moments by `hessMomentBound`, whose terms carry the square of the
sharpness: its prior of the entries is `2 (a E)² + a E₂` and its decay is `a² E (F + E) C θ^ρ`.
Root 1191 gives a prior of the order of the sharpness up to a term `a² (F + E)² C θ ^ ρ` at a
free radius; at the radius `⌊c β⌋` one factor of the sharpness is paid by the power of the
rate, which gives the uniform prior. Root 1199 gives the decay at the order of the sharpness.
With the two, root 1178's summation over the torus gives moments that are a multiple of
`a_ker β`. The three closed forms are root 1178's with this bound of the moments.

## Its strength

The statement is at the unit coarse field of the first rung. The last term of the bound,
`a C (F + E)² θ ^ ⌊c_m β⌋` times the `p`-th moment of the torus, grows with the torus: beyond
the radius `c_m β` every entry has the bound of that radius.

## The domain of the theorems

`L` a compact connected simple Lie group with its carrier, `Nf = 2 Nc`, `β ≥ β_m`,
`c_m β ≥ 1`, `0 < a_ker ≤ 1 / (10¹⁷ d²)`.
-/

set_option autoImplicit false

namespace Aperanton.MomentsOfTheHessianKernelAtTheOrderOfTheSharpness4D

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
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.MassCoefficientOfTheHessianFormIsAtMostTheFarLayerSum4D
open Aperanton.SymbolOfTheHessianFormOnPlaneWavesAndFourthMomentRemainder4D
open Aperanton.StiffnessOfTheIntegratedSliceIsASecondMomentOfItsHessianKernel4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
open Aperanton.KernelForceOfACoarseLinkIsATwoBlockPickup4D
open Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D
open Aperanton.KernelForceVarianceAndHessianKernelEntriesOfTheOrderOfTheSharpness4D
open Aperanton.HessianKernelEntriesDecayAtTheOrderOfTheSharpness4D

open private poly_pow_le_const_mul_mid_pow_oswp3 from
  Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

noncomputable section

/-! ## Section 0 (`HMS0`). Every entry at the order of the sharpness, with no radius -/

/-- The sharpness times the `K`-th power of a rate, for `K` the integer part of `c β`. -/
private lemma sharp_mul_pow_le_hms {a_ker β c s Cs : ℝ} {K : ℕ} (ha : 0 ≤ a_ker) (hc : 0 < c)
    (hK_lt : c * β < (K : ℝ) + 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hCs : 0 ≤ Cs)
    (hpoly : ((2 * K + 9 : ℕ) : ℝ) ^ 4 * s ^ K ≤ Cs * ((1 + s) / 2) ^ K) :
    a_ker * β * s ^ K ≤ a_ker / c * Cs := by
  have hmid : ((1 + s) / 2) ^ K ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hP1 : ((2 * K + 9 : ℕ) : ℝ) ^ 4 * s ^ K ≤ Cs :=
    hpoly.trans ((mul_le_mul_of_nonneg_left hmid hCs).trans_eq (mul_one Cs))
  have hsK : 0 ≤ s ^ K := pow_nonneg hs0 K
  have hakc_nn : 0 ≤ a_ker / c := div_nonneg ha hc.le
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
  have hβ_le : β ≤ ((K : ℝ) + 1) / c := by
    rw [le_div_iff₀ hc]
    linarith only [hK_lt]
  calc a_ker * β * s ^ K ≤ a_ker * (((K : ℝ) + 1) / c) * s ^ K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_le ha) hsK
    _ = a_ker / c * ((K : ℝ) + 1) * s ^ K := by ring
    _ ≤ a_ker / c * (((2 * K + 9 : ℕ) : ℝ) ^ 4) * s ^ K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h2.trans h3) hakc_nn) hsK
    _ = a_ker / c * (((2 * K + 9 : ℕ) : ℝ) ^ 4 * s ^ K) := by ring
    _ ≤ a_ker / c * Cs := mul_le_mul_of_nonneg_left hP1 hakc_nn

/-- **`HMS0` (`hessKernel_abs_le_orderOfSharpness_uniform`).** EVERY ENTRY OF THE HESSIAN KERNEL
    OF THE INTEGRATED SLICE IS AT MOST A MULTIPLE OF THE SHARPNESS, with no radius in the
    bound: on every doubled torus, for `β ≥ β_p` with `c_p β ≥ 1`, every tangent vector `X` and
    every two coarse links, the entry is at most
    `(a_ker β) (C_p (‖X‖ + entrySum X)² + entrySum (X X))`. -/
theorem hessKernel_abs_le_orderOfSharpness_uniform
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (c_p β_p C_p : ℝ), 0 < c_p ∧ 1 ≤ β_p ∧ 0 < C_p ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β : ℝ} (_hβ : β_p ≤ β)
        (_hβc : 1 ≤ c_p * β) (X : rangeTangent L) (e e' : Link4D Nc),
        |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
            e e'| ≤
          (a_ker * β) * (C_p * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 +
            entrySum (X.1 * (X.1 * 1))) := by
  obtain ⟨c_sw, β_sh, C_v, θ_v, hc, hβ1, hC, hθ0, hθ1, hent⟩ :=
    hessKernel_abs_le_orderOfSharpness L ha_pos ha_max
  obtain ⟨C_poly, hCp_pos, hCp_le⟩ := poly_pow_le_const_mul_mid_pow_oswp3 hθ0 hθ1
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  let M₀ : ℝ := 1800 * a_ker / sharpNonTreeCoercivityConst a_ker
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  let C_p : ℝ := M₀ + C_v * (a_ker / c_sw * C_poly)
  have hCp_pos' : 0 < C_p := by dsimp [C_p]; positivity
  refine ⟨c_sw, β_sh, C_p, hc, hβ1, hCp_pos', ?_⟩
  intro Nc Nf _ _ hNf β hβ hβc X e e'
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβ1.trans hβ)
  have hA_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ_pos.le
  have hE_nn : 0 ≤ entrySum (X.1 * 1) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hF_nn : 0 ≤ frobNorm (X.1 * 1) := frobNorm_nonneg _
  have hE2_nn : 0 ≤ entrySum (X.1 * (X.1 * 1)) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * (X.1 * 1)) 1)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊c_sw * β⌋₊ := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; exact Nat.le_floor (by exact_mod_cast hβc)
  have hK_le : (K : ℝ) ≤ c_sw * β := by
    rw [hK]; exact Nat.floor_le (mul_nonneg hc.le hβ_pos.le)
  have hK_lt : c_sw * β < (K : ℝ) + 1 := by rw [hK]; exact Nat.lt_floor_add_one _
  have h := hent hNf hK1 hβ hK_le X e e'
  have haK : a_ker * β * θ_v ^ K ≤ a_ker / c_sw * C_poly :=
    sharp_mul_pow_le_hms ha_pos.le hc hK_lt hθ0.le hθ1.le hCp_pos.le (hCp_le K)
  have hF2 : frobNorm (X.1 * 1) ^ 2 ≤ (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 :=
    pow_le_pow_left₀ hF_nn (by linarith) 2
  have hite : (if e' = e then a_ker * β * entrySum (X.1 * (X.1 * 1)) else 0) ≤
      a_ker * β * entrySum (X.1 * (X.1 * 1)) := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hA_nn hE2_nn
  have h1 : M₀ * (a_ker * β) * frobNorm (X.1 * 1) ^ 2 ≤
      (a_ker * β) * (M₀ * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) := by
    calc M₀ * (a_ker * β) * frobNorm (X.1 * 1) ^ 2
        = (a_ker * β) * (M₀ * frobNorm (X.1 * 1) ^ 2) := by ring
      _ ≤ (a_ker * β) * (M₀ * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF2 hM₀_pos.le) hA_nn
  have h2 : (a_ker * β) ^ 2 * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
        (C_v * θ_v ^ K) ≤
      (a_ker * β) * (C_v * (a_ker / c_sw * C_poly) *
        (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) := by
    calc (a_ker * β) ^ 2 * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 * (C_v * θ_v ^ K)
        = (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 * C_v *
            (a_ker * β * θ_v ^ K) := by ring
      _ ≤ (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 * C_v *
            (a_ker / c_sw * C_poly) := mul_le_mul_of_nonneg_left haK (by positivity)
      _ = (a_ker * β) * (C_v * (a_ker / c_sw * C_poly) *
            (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) := by ring
  calc |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X) e e'|
      ≤ M₀ * (a_ker * β) * frobNorm (X.1 * 1) ^ 2 +
          (a_ker * β) ^ 2 * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
            (C_v * θ_v ^ K) +
          (if e' = e then a_ker * β * entrySum (X.1 * (X.1 * 1)) else 0) := h
    _ ≤ (a_ker * β) * (M₀ * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) +
          (a_ker * β) * (C_v * (a_ker / c_sw * C_poly) *
            (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) +
          a_ker * β * entrySum (X.1 * (X.1 * 1)) := add_le_add (add_le_add h1 h2) hite
    _ = (a_ker * β) * (C_p * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 +
          entrySum (X.1 * (X.1 * 1))) := by
        dsimp only [C_p]
        ring

/-! ## Section 1 (`HMS1`). The moments at the order of the sharpness -/

/-- **`HMS1` (`hessMomentBoundSharp`).** The bound of the `p`-th moment of the Hessian kernel at
    the order of the sharpness: `F₁`, `E₁`, `E₂` are the Frobenius norm of `X`, the entry sum
    of `X` and the entry sum of `X X`, `a` the sharpness, `C` and `θ` the constant and the
    rate, `D` the offset of the decay, `R` its largest radius and `S` the `p`-th moment of the
    torus itself. -/
def hessMomentBoundSharp (F₁ E₁ E₂ a C θ : ℝ) (D R p : ℕ) (S : ℝ) : ℝ :=
  a * ((2 * C * (F₁ + E₁) ^ 2 + E₂) / θ ^ (D + 1) * (81 * 4 ^ p * powGeomSum (p + 4) θ) +
    C * (F₁ + E₁) ^ 2 * θ ^ R * S)

/-- **`HMS1` (`hessKernel_moment_le_orderOfSharpness`).** THE MOMENTS OF THE HESSIAN KERNEL OF
    THE INTEGRATED SLICE AT THE ORDER OF THE SHARPNESS. There are `D_m`, `c_m`, `β_m`, `C_m`,
    `θ_m < 1`, free of the coupling and of the torus, such that on every doubled torus, for
    every direction, every `β ≥ β_m` with `c_m β ≥ 1`, every tangent vector `X` and every
    `p ≥ 1`, the `p`-th moment of the kernel of that direction is at most
    `hessMomentBoundSharp`: a multiple of `a_ker β`. -/
theorem hessKernel_moment_le_orderOfSharpness
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_m : ℕ) (c_m β_m C_m θ_m : ℝ),
      0 < D_m ∧ 0 < c_m ∧ 1 ≤ β_m ∧ 0 < C_m ∧ 0 < θ_m ∧ θ_m < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ : Fin 4) {β : ℝ} (_hβ : β_m ≤ β)
        (_hβc : 1 ≤ c_m * β) (X : rangeTangent L) (p : ℕ) (_hp : 1 ≤ p),
        ∑ z : Site4D Nc, |dirKernel
            (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X))
            μ z| * centredNorm z ^ p ≤
          hessMomentBoundSharp (frobNorm (X.1 * 1)) (entrySum (X.1 * 1))
            (entrySum (X.1 * (X.1 * 1))) (a_ker * β) C_m θ_m D_m ⌊c_m * β⌋₊ p
            (∑ z : Site4D Nc, centredNorm z ^ p) := by
  obtain ⟨c_p, β_p, C_p, hcp, hβp, hCp, hprior⟩ :=
    hessKernel_abs_le_orderOfSharpness_uniform L ha_pos ha_max
  obtain ⟨D_v, c_v, β_v, C_v, θ_v, hD, hcv, _, hCv, hθ0, hθ1, hdec⟩ :=
    hessKernel_abs_le_decay_orderOfSharpness L ha_pos ha_max
  refine ⟨D_v, min c_p c_v, max β_p β_v, C_p + C_v, θ_v, hD, lt_min hcp hcv,
    le_max_of_le_left hβp, by linarith, hθ0, hθ1, ?_⟩
  intro Nc Nf _ _ hNf μ β hβ hβc X p hp
  have hβ_p : β_p ≤ β := (le_max_left _ _).trans hβ
  have hβ_v : β_v ≤ β := (le_max_right _ _).trans hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβp.trans hβ_p)
  have hA_nn : 0 ≤ a_ker * β := mul_nonneg ha_pos.le hβ_pos.le
  have hFE_nn : 0 ≤ (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 := sq_nonneg _
  have hE2_nn : 0 ≤ entrySum (X.1 * (X.1 * 1)) :=
    (abs_nonneg _).trans (abs_trPair_le L (X.1 * (X.1 * 1)) 1)
  have hcm_pos : 0 < min c_p c_v := lt_min hcp hcv
  have hβc_p : 1 ≤ c_p * β :=
    hβc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hβ_pos.le)
  have hR : 1 ≤ ⌊min c_p c_v * β⌋₊ := Nat.le_floor (by exact_mod_cast hβc)
  have hCC_nn : 0 ≤ (C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 :=
    mul_nonneg (by linarith) hFE_nn
  have hK₀ : 0 ≤ (a_ker * β) *
      ((C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 +
        entrySum (X.1 * (X.1 * 1))) := mul_nonneg hA_nn (by linarith)
  have hA : 0 ≤ (a_ker * β) *
      ((C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) :=
    mul_nonneg hA_nn hCC_nn
  have hprior' : ∀ z : Site4D Nc,
      |dirKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
          (simpleGroupOneParamRegular L X)) μ z| ≤
        (a_ker * β) * ((C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 +
          entrySum (X.1 * (X.1 * 1))) := fun z ↦ by
    have h := hprior hNf hβ_p hβc_p X ((0, μ) : Link4D Nc) ((z, μ) : Link4D Nc)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hA_nn)
    have h1 : C_p * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 ≤
        (C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hFE_nn
    linarith
  have hdecay' : ∀ (z : Site4D Nc) (ρ : ℕ), 1 ≤ ρ → ρ ≤ ⌊min c_p c_v * β⌋₊ →
      ρ + D_v < siteInfDist (0 : Site4D Nc) z →
      |dirKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
          (simpleGroupOneParamRegular L X)) μ z| ≤
        (a_ker * β) * ((C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) *
          θ_v ^ ρ := by
    intro z ρ hρ1 hρR hfar
    have hρ_sw : (ρ : ℝ) ≤ c_v * β :=
      ((Nat.cast_le.mpr hρR).trans (Nat.floor_le (mul_nonneg hcm_pos.le hβ_pos.le))).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hβ_pos.le)
    have h := hdec hNf (0 : Site4D Nc) μ hρ1 hβ_v hρ_sw X ((z, μ) : Link4D Nc) hfar
    calc |dirKernel (hessKernel (carrierRange L) (a_ker * β) β Nf
            (simpleGroupOneParamRegular L X)) μ z|
        ≤ (a_ker * β) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2 *
            (C_v * θ_v ^ ρ) := h
      _ = (a_ker * β) * (C_v * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) *
            θ_v ^ ρ := by ring
      _ ≤ (a_ker * β) * ((C_p + C_v) * (frobNorm (X.1 * 1) + entrySum (X.1 * 1)) ^ 2) *
            θ_v ^ ρ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) hFE_nn) hA_nn)
            (pow_nonneg hθ0.le ρ)
  have hmain := sum_abs_mul_centredNorm_pow_le _ hK₀ hA hθ0 hθ1 D_v ⌊min c_p c_v * β⌋₊ hR
    hprior' hdecay' p hp
  unfold hessMomentBoundSharp
  refine hmain.trans (le_of_eq ?_)
  ring

/-! ## Section 2 (`HMS2`). The quadratic clause and the stiffness with these moments -/

/-- **`HMS2` (`abs_hessForm_coordProfile_sub_le_sharp`).** THE SECOND DERIVATIVE OF THE
    INTEGRATED SLICE ON A PROFILE OF ONE COORDINATE: the total of the kernel times the squared
    norm plus the stiffness times the squared increments, within one eighth of
    `hessMomentBoundSharp` at `p = 4` times the squared second increments. -/
theorem abs_hessForm_coordProfile_sub_le_sharp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_m : ℕ) (c_m β_m C_m θ_m : ℝ),
      0 < D_m ∧ 0 < c_m ∧ 1 ≤ β_m ∧ 0 < C_m ∧ 0 < θ_m ∧ θ_m < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ ν : Fin 4) {β : ℝ} (_hβ : β_m ≤ β)
        (_hβc : 1 ≤ c_m * β) (X : rangeTangent L) (u : Site4D Nc → ℝ)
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
          1 / 8 * (hessMomentBoundSharp (frobNorm (X.1 * 1)) (entrySum (X.1 * 1))
            (entrySum (X.1 * (X.1 * 1))) (a_ker * β) C_m θ_m D_m ⌊c_m * β⌋₊ 4
            (∑ z : Site4D Nc, centredNorm z ^ 4) * inc2Sq u (coordStep ν)) := by
  obtain ⟨D_m, c_m, β_m, C_m, θ_m, hD, hc, hβ1, hC, hθ0, hθ1, hmom⟩ :=
    hessKernel_moment_le_orderOfSharpness L ha_pos ha_max
  refine ⟨D_m, c_m, β_m, C_m, θ_m, hD, hc, hβ1, hC, hθ0, hθ1, ?_⟩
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

/-- **`HMS2` (`abs_hessForm_waveCos_sub_le_sharp`).** THE SECOND DERIVATIVE OF THE INTEGRATED
    SLICE ON A PLANE WAVE: the mass plus the stiffness tensor on the momentum, within `½ P⁴`
    times `hessMomentBoundSharp` at `p = 4`, for a cosine wave whose momentum has every
    component at most `P`. -/
theorem abs_hessForm_waveCos_sub_le_sharp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_m : ℕ) (c_m β_m C_m θ_m : ℝ),
      0 < D_m ∧ 0 < c_m ∧ 1 ≤ β_m ∧ 0 < C_m ∧ 0 < θ_m ∧ θ_m < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ : Fin 4) {β : ℝ} (_hβ : β_m ≤ β)
        (_hβc : 1 ≤ c_m * β) (X : rangeTangent L) (n : Fin 4 → ℤ) {P : ℝ}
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
          1 / 2 * P ^ 4 * hessMomentBoundSharp (frobNorm (X.1 * 1)) (entrySum (X.1 * 1))
            (entrySum (X.1 * (X.1 * 1))) (a_ker * β) C_m θ_m D_m ⌊c_m * β⌋₊ 4
            (∑ z : Site4D Nc, centredNorm z ^ 4) * ∑ x : Site4D Nc, waveCos n x ^ 2 := by
  obtain ⟨D_m, c_m, β_m, C_m, θ_m, hD, hc, hβ1, hC, hθ0, hθ1, hmom⟩ :=
    hessKernel_moment_le_orderOfSharpness L ha_pos ha_max
  refine ⟨D_m, c_m, β_m, C_m, θ_m, hD, hc, hβ1, hC, hθ0, hθ1, ?_⟩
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

/-- **`HMS2` (`abs_stiffTensor_hessKernel_le_sharp`).** EVERY ENTRY OF THE STIFFNESS TENSOR of
    the integrated slice at the first rung is at most half of `hessMomentBoundSharp` at
    `p = 2`: a multiple of `a_ker β`. -/
theorem abs_stiffTensor_hessKernel_le_sharp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_m : ℕ) (c_m β_m C_m θ_m : ℝ),
      0 < D_m ∧ 0 < c_m ∧ 1 ≤ β_m ∧ 0 < C_m ∧ 0 < θ_m ∧ θ_m < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (μ ν ρ : Fin 4) {β : ℝ} (_hβ : β_m ≤ β)
        (_hβc : 1 ≤ c_m * β) (X : rangeTangent L),
        |stiffTensor (N := Nc) (dirKernel
            (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X))
            μ) ν ρ| ≤
          1 / 2 * hessMomentBoundSharp (frobNorm (X.1 * 1)) (entrySum (X.1 * 1))
            (entrySum (X.1 * (X.1 * 1))) (a_ker * β) C_m θ_m D_m ⌊c_m * β⌋₊ 2
            (∑ z : Site4D Nc, centredNorm z ^ 2) := by
  obtain ⟨D_m, c_m, β_m, C_m, θ_m, hD, hc, hβ1, hC, hθ0, hθ1, hmom⟩ :=
    hessKernel_moment_le_orderOfSharpness L ha_pos ha_max
  refine ⟨D_m, c_m, β_m, C_m, θ_m, hD, hc, hβ1, hC, hθ0, hθ1, ?_⟩
  intro Nc Nf _ _ hNf μ ν ρ β hβ hβc X
  have h1 := abs_stiffTensor_le (N := Nc) (dirKernel
    (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)) μ) ν ρ
  have h3 := hmom hNf μ hβ hβc X 2 (by norm_num)
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))

end

end Aperanton.MomentsOfTheHessianKernelAtTheOrderOfTheSharpness4D
