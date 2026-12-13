/-
  Aperanton.HessianKernelEntriesOfTheOrderOfTheSharpnessAtEveryCleanCoarseField4D
  At every coarse field with small plaquette deficits in the balls of two coarse links: the
  fibre variance of a kernel force and the entry of the Hessian kernel of the integrated slice
  at the two links are of the order of the sharpness, in closed form in the radius.
-/
import Aperanton.KernelForceVarianceAndTwoLinkEntryAtEveryCleanCoarseField4D

set_option linter.style.header false

/-!
# The entries of the Hessian kernel at a clean coarse field are of the order of the sharpness

## What it binds

The kernel of the Hessian form at a coarse field (`hessKernelAt`), the fibre variance of the
kernel force of a coarse link at a clean coarse field (`kernelForce_fibreVar_at_le`), the entry
of the kernel from two fibre variances (`abs_hessKernelAt_le_of_fibreVar_le`), the chart
stiffness of a rung (`kappaStapledChart`), the constant of the sharp coercivity
(`sharpNonTreeCoercivityConst`), the Frobenius norm and the entry sum of a matrix.

## What it proves

* `kernelForce_fibreVar_at_le_orderOfSharpness`: THE FIBRE VARIANCE OF A KERNEL FORCE AT A CLEAN
  COARSE FIELD IS OF THE ORDER OF THE SHARPNESS. There are `D₀`, `c_sw`, `T_c_max`, `β_sh`,
  `C_v`, `θ_v < 1`, free of the coupling and of the torus, such that on every doubled torus, for
  `β ≥ β_sh`, every radius `1 ≤ ρ ≤ c_sw β`, every coarse field whose plaquettes in the ball of
  radius `ρ + (D₀ + 4) + 4` of the link have pair deficits at most `T_c_max`, and every matrix
  `A`: the fibre variance of the force of `A` at the link is at most
  `(1800 a_ker / c_a)(a_ker β) ‖A‖² + (a_ker β)² (‖A‖ + entrySum A)² C_v θ_v^ρ`.
* `hessKernelAt_abs_le_orderOfSharpness`: THE ENTRIES AT A CLEAN COARSE FIELD. With the same
  constants, for every field of tangent vectors and every two coarse links whose two balls are
  clean, the entry of the Hessian kernel at the coarse field is at most the sum of the two
  bounds of the variances, with the Frobenius norms of the two tangent vectors and the entry
  sums of the two matrices turned by the values of the coarse field, plus the bound of the mean
  of the second force when the two links are equal.

## How it meets the other roots

Root 1191 holds the statement at the unit coarse field; its arithmetic of the radius is carried
over line for line and its two arithmetic lemmas are called. Root 1208 holds the variance at a
clean coarse field for a general matrix and the entry from two variances; root 1205 holds the
Hessian kernel at every coarse field. It is item (iv′) of part (d1) of the rung tool for the
near entries, in closed form in the radius; the far entries are root 1206's.

## Its strength

The coarse field is asked small deficits in the two balls of radius `ρ + (D₀ + 4) + 4` and
nothing elsewhere. The first term is linear in the sharpness `a_ker β` with a constant free of
the radius; the second carries the square of the sharpness with the factor `θ_v^ρ`, and the
radius is at most `c_sw β`.

## The domain of the theorems

Every compact connected simple Lie group, `0 < a_ker ≤ 1 / (10¹⁷ d²)`, every doubled torus,
`β ≥ β_sh`, `1 ≤ ρ ≤ c_sw β`, every such coarse field, every field of tangent vectors of the
matrix range.
-/

set_option autoImplicit false

namespace Aperanton.HessianKernelEntriesOfTheOrderOfTheSharpnessAtEveryCleanCoarseField4D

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
open Aperanton.KernelForceVarianceAndHessianKernelEntriesOfTheOrderOfTheSharpness4D
open Aperanton.CovarianceOfTheKernelForcesOfTwoCoarseLinksInOneCleanBall4D
open Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D
open Aperanton.KernelForceVarianceAndTwoLinkEntryAtEveryCleanCoarseField4D
open private annulusShellDim4D_zero_le_oswp3 poly_pow_le_const_mul_mid_pow_oswp3 from
  Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open private small_terms_arith_kfv main_term_arith_kfv from
  Aperanton.KernelForceVarianceAndHessianKernelEntriesOfTheOrderOfTheSharpness4D

noncomputable section

/-! ## Section 1 (`HKC1`). The fibre variance of a kernel force at a clean coarse field -/

/-- **`HKC1` (`kernelForce_fibreVar_at_le_orderOfSharpness`).** THE FIBRE VARIANCE OF A KERNEL
    FORCE AT A CLEAN COARSE FIELD IS OF THE ORDER OF THE SHARPNESS: for every radius
    `1 ≤ ρ ≤ c_sw β`, every `β ≥ β_sh`, every coarse field whose plaquettes in the ball of
    radius `ρ + (D₀ + 4) + 4` of the link have pair deficits at most `T_c_max`, and every
    matrix. -/
theorem kernelForce_fibreVar_at_le_orderOfSharpness
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (c_sw T_c_max β_sh C_v θ_v : ℝ),
      0 < D₀ ∧ 0 < c_sw ∧ 0 < T_c_max ∧ 1 ≤ β_sh ∧ 0 < C_v ∧ 0 < θ_v ∧ θ_v < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) {ρ : ℕ} (_hρ : 1 ≤ ρ) (Vc : Link4D Nc → G)
        (_hVc : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ concentricBlockBall4D z₀ (ρ + (D₀ + 4) + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c_max)
        {β : ℝ} (_hβ : β_sh ≤ β) (_hρ_sw : (ρ : ℝ) ≤ c_sw * β)
        (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ),
        softFibreVar (carrierRange L) (matrixPlaq L) β
            (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L)
              (a_ker * β) U_H (fun ℓ ↦ carrierOnto L (Vc ℓ)))
            (fun U_H ↦ stapledLinkAct (trPair L A) (a_ker * β) U_H
              ((z₀, μ) : Link4D Nc) 1) ≤
          1800 * a_ker / sharpNonTreeCoercivityConst a_ker * (a_ker * β) * frobNorm A ^ 2 +
            (a_ker * β) ^ 2 * (frobNorm A + entrySum A) ^ 2 * (C_v * θ_v ^ ρ) := by
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀, hcg_pos, hTc_pos, hβc_1, hvar⟩ :=
    kernelForce_fibreVar_at_le L ha_pos ha_max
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
  refine ⟨D₀, c_gain / 8, T_c_max, β_c, C_v, θ_sh, hD₀, div_pos hcg_pos (by norm_num), hTc_pos,
    hβc_1, hCv_pos, hθ_pos, hθ_lt1, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ ρ hρ Vc hVc β hβ hρ_sw A
  obtain ⟨m, rfl⟩ : ∃ m, ρ = m + 1 := ⟨ρ - 1, by omega⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβc_1.trans hβ)
  have hE_nn : 0 ≤ entrySum A := (abs_nonneg _).trans (abs_trPair_le L A 1)
  have hF_nn : 0 ≤ frobNorm A := frobNorm_nonneg _
  have hab : |a_ker * β| = a_ker * β := abs_of_nonneg (mul_nonneg ha_pos.le hβ_pos.le)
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
          (a_ker * β) U_H (fun ℓ ↦ carrierOnto L (Vc ℓ)))
        (fun U_H ↦ stapledLinkAct (trPair L A) (a_ker * β) U_H
          ((z₀, μ) : Link4D Nc) 1) ≤
      (15 * |a_ker * β| * frobNorm A) ^ 2 / κ +
          ((15 * |a_ker * β| * frobNorm A) * T / κ) ^ 2 +
        (2 * (|a_ker * β| * entrySum A)) ^ 2 * (P * ex) :=
    hvar hNf z₀ μ m Vc hVc hβ A
  have hκ_ge : (β / 8) * sharpNonTreeCoercivityConst a_ker ≤ κ := by
    have hkr : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
    change (β / 8) * sharpNonTreeCoercivityConst a_ker ≤
      (β / 8) * sharpNonTreeCoercivityConst a_ker + killingRatio L / 48
    linarith
  have hκ_pos : 0 < κ :=
    lt_of_lt_of_le (mul_pos (by linarith) hc_a_pos) hκ_ge
  have hmain := main_term_arith_kfv (F := frobNorm A) ha_pos hβ_pos hc_a_pos hκ_ge
  have hT_nn : 0 ≤ T / κ := by
    have hℓ_nn : 0 ≤ annulusCleanCrossConst L (a_ker * β) β := by
      unfold annulusCleanCrossConst
      have hc := (cleanStapledKerCrossConst_pos L).le
      positivity
    exact div_nonneg (chainSlopeConst_nonneg hκ_pos hℓ_nn (by positivity) m) hκ_pos.le
  have hex_r : ex ≤ r_clean ^ m * r_clean := by
    rw [← pow_succ]
    exact hexp_pow
  have hsmall0 := small_terms_arith_kfv (A := |a_ker * β|) (F := frobNorm A)
    (E := entrySum A) (Tκ := T / κ) (P := P) (ex := ex) (Cs := C_slope)
    (Cd := C_dim) (r := r_clean) (Cp := C_poly) (θp := θ_sh ^ (m + 1)) (rm := r_clean ^ m)
    hF_nn hE_nn hP_nn hCslope_pos.le hCdim_nn hCpoly_pos.le hr_pos hT_nn hT_le hex_r hPr
    (pow_nonneg hθ_pos.le _) (pow_le_one₀ hθ_pos.le hθ_lt1.le)
  have hrew : (15 * |a_ker * β| * frobNorm A) * T / κ =
      15 * |a_ker * β| * frobNorm A * (T / κ) := mul_div_assoc _ _ _
  rw [hrew] at hv
  have hA_sq : |a_ker * β| ^ 2 = (a_ker * β) ^ 2 := sq_abs _
  rw [hA_sq] at hsmall0
  have hsmall : (15 * |a_ker * β| * frobNorm A * (T / κ)) ^ 2 +
        (2 * (|a_ker * β| * entrySum A)) ^ 2 * (P * ex) ≤
      (a_ker * β) ^ 2 * (frobNorm A + entrySum A) ^ 2 *
        (C_v * θ_sh ^ (m + 1)) := hsmall0
  linarith only [hv, hmain, hsmall]

/-! ## Section 2 (`HKC2`). The entries of the Hessian kernel at a clean coarse field -/

/-- **`HKC2` (`hessKernelAt_abs_le_orderOfSharpness`).** THE ENTRIES OF THE HESSIAN KERNEL OF THE
    INTEGRATED SLICE AT A CLEAN COARSE FIELD ARE OF THE ORDER OF THE SHARPNESS: on every doubled
    torus, for every radius `1 ≤ ρ ≤ c_sw β`, every `β ≥ β_sh`, every field of tangent vectors
    and every two coarse links, at every coarse field whose plaquettes in the two balls of
    radius `ρ + (D₀ + 4) + 4` of the two links have pair deficits at most `T_c_max`. -/
theorem hessKernelAt_abs_le_orderOfSharpness
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (c_sw T_c_max β_sh C_v θ_v : ℝ),
      0 < D₀ ∧ 0 < c_sw ∧ 0 < T_c_max ∧ 1 ≤ β_sh ∧ 0 < C_v ∧ 0 < θ_v ∧ θ_v < 1 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        {ρ : ℕ} (_hρ : 1 ≤ ρ) {β : ℝ} (_hβ : β_sh ≤ β) (_hρ_sw : (ρ : ℝ) ≤ c_sw * β)
        (Vc : Link4D Nc → G) (Xf : Link4D Nc → rangeTangent L) (e e' : Link4D Nc)
        (_hVe : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ concentricBlockBall4D e.1 (ρ + (D₀ + 4) + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c_max)
        (_hVe' : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ concentricBlockBall4D e'.1 (ρ + (D₀ + 4) + 4) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c_max),
        |hessKernelAt (carrierRange L) (a_ker * β) β Nf
            (fun ℓ ↦ simpleGroupOneParamRegular L (Xf ℓ)) (fun ℓ ↦ carrierOnto L (Vc ℓ))
            e e'| ≤
          (1800 * a_ker / sharpNonTreeCoercivityConst a_ker * (a_ker * β) *
                frobNorm ((Xf e).1 * 1) ^ 2 +
              (a_ker * β) ^ 2 * (frobNorm ((Xf e).1 * 1) +
                entrySum ((carrierOnto L (Vc e)).1.1 * ((Xf e).1 * 1))) ^ 2 *
                (C_v * θ_v ^ ρ)) +
            (1800 * a_ker / sharpNonTreeCoercivityConst a_ker * (a_ker * β) *
                frobNorm ((Xf e').1 * 1) ^ 2 +
              (a_ker * β) ^ 2 * (frobNorm ((Xf e').1 * 1) +
                entrySum ((carrierOnto L (Vc e')).1.1 * ((Xf e').1 * 1))) ^ 2 *
                (C_v * θ_v ^ ρ)) +
            (if e' = e then a_ker * β * entrySum ((Xf e').1 * ((Xf e').1 * 1)) else 0) := by
  obtain ⟨D₀, c_sw, T_c_max, β_sh, C_v, θ_v, hD₀, hcsw, hTc, hβsh, hCv, hθ0, hθ1, hvar⟩ :=
    kernelForce_fibreVar_at_le_orderOfSharpness L ha_pos ha_max
  refine ⟨D₀, c_sw, T_c_max, β_sh, C_v, θ_v, hD₀, hcsw, hTc, hβsh, hCv, hθ0, hθ1, ?_⟩
  intro Nc Nf _ _ hNf ρ hρ β hβ hρ_sw Vc Xf e e' hVe hVe'
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (hβsh.trans hβ)
  have hab : |a_ker * β| = a_ker * β := abs_of_nonneg (mul_nonneg ha_pos.le hβ_pos.le)
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  -- the bound of the fibre variance of the kernel force of a link with a clean ball
  have hB : ∀ x : Link4D Nc,
      (∀ P_c : Plaquette4D Nc, P_c.1 ∈ concentricBlockBall4D x.1 (ρ + (D₀ + 4) + 4) →
        pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c_max) →
      softFibreVar (carrierRange L) (matrixPlaq L) β
          (fun U_H ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L)
            (a_ker * β) U_H (fun ℓ ↦ carrierOnto L (Vc ℓ)))
          (fun U_H ↦ stapledLinkAct (trPair L ((Xf x).1 * 1)) (a_ker * β) U_H x
            (carrierOnto L (Vc x))) ≤
        1800 * a_ker / sharpNonTreeCoercivityConst a_ker * (a_ker * β) *
            frobNorm ((Xf x).1 * 1) ^ 2 +
          (a_ker * β) ^ 2 * (frobNorm ((Xf x).1 * 1) +
            entrySum ((carrierOnto L (Vc x)).1.1 * ((Xf x).1 * 1))) ^ 2 *
            (C_v * θ_v ^ ρ) := by
    intro x hx
    have h := hvar hNf x.1 x.2 hρ Vc hx hβ hρ_sw
      ((carrierOnto L (Vc x)).1.1 * ((Xf x).1 * 1))
    rw [frobNorm_unitary_mul_left (carrierOnto L (Vc x)).1 ((Xf x).1 * 1)] at h
    have hΦ : (fun U_H : Link4D Nf → carrierRange L ↦
          stapledLinkAct (trPair L ((Xf x).1 * 1)) (a_ker * β) U_H x
            (carrierOnto L (Vc x))) =
        fun U_H ↦ stapledLinkAct
          (trPair L ((carrierOnto L (Vc x)).1.1 * ((Xf x).1 * 1))) (a_ker * β) U_H x 1 :=
      funext fun U_H ↦ stapledLinkAct_trPair_value L _ (a_ker * β) _ _ _
    rw [hΦ]
    exact h
  have hnn : ∀ F E : ℝ,
      0 ≤ 1800 * a_ker / sharpNonTreeCoercivityConst a_ker * (a_ker * β) * F ^ 2 +
        (a_ker * β) ^ 2 * (F + E) ^ 2 * (C_v * θ_v ^ ρ) := by
    intro F E
    have h1 : 0 ≤ 1800 * a_ker / sharpNonTreeCoercivityConst a_ker * (a_ker * β) * F ^ 2 := by
      positivity
    have h2 : 0 ≤ (a_ker * β) ^ 2 * (F + E) ^ 2 * (C_v * θ_v ^ ρ) := by positivity
    linarith only [h1, h2]
  have h := abs_hessKernelAt_le_of_fibreVar_le L (a_ker * β) β Xf Vc e e'
    (B := (1800 * a_ker / sharpNonTreeCoercivityConst a_ker * (a_ker * β) *
          frobNorm ((Xf e).1 * 1) ^ 2 +
        (a_ker * β) ^ 2 * (frobNorm ((Xf e).1 * 1) +
          entrySum ((carrierOnto L (Vc e)).1.1 * ((Xf e).1 * 1))) ^ 2 *
          (C_v * θ_v ^ ρ)) +
      (1800 * a_ker / sharpNonTreeCoercivityConst a_ker * (a_ker * β) *
          frobNorm ((Xf e').1 * 1) ^ 2 +
        (a_ker * β) ^ 2 * (frobNorm ((Xf e').1 * 1) +
          entrySum ((carrierOnto L (Vc e')).1.1 * ((Xf e').1 * 1))) ^ 2 *
          (C_v * θ_v ^ ρ)))
    (add_nonneg (hnn _ _) (hnn _ _))
    ((hB e hVe).trans (le_add_of_nonneg_right (hnn _ _)))
    ((hB e' hVe').trans (le_add_of_nonneg_left (hnn _ _)))
  rw [hab] at h
  exact h

end

end Aperanton.HessianKernelEntriesOfTheOrderOfTheSharpnessAtEveryCleanCoarseField4D
