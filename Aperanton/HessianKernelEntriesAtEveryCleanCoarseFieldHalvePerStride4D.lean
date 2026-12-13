/-
  Aperanton.HessianKernelEntriesAtEveryCleanCoarseFieldHalvePerStride4D
  At every coarse field whose plaquettes within the radius of the strides have small deficits,
  the entries of the Hessian kernel of the integrated slice at that field halve with every
  stride of three stride groups, for every field of tangent vectors on the coarse links.
-/
import Aperanton.HessianKernelEntriesHalvePerStrideUpToAnExponentialRadius4D
import Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D

set_option linter.style.header false

/-!
# The entries of the Hessian kernel at every clean coarse field halve per stride

## What it binds

The kernel of the Hessian form at a coarse field (`hessKernelAt`), its entry at two different
coarse links as a one-rung covariance (`hessKernelAt_offDiag_eq_oneRung`), the product shield
of one rung with an observable off the slice
(`oneRung_strideGroups_productShield_cov_all_outsides`), the pair deficit of a coarse
plaquette (`pairDeficit` of `plaquetteHolonomy4D`), the kernel force of a coarse link at the
value of the coarse field (`stapledLinkAct` of `trPair`).

## What it proves

* `hessKernelAt_abs_le_half_pow_of_strides`: THE ENTRIES AT A CLEAN COARSE FIELD HALVE PER
  STRIDE. There are `D₀`, `C_n`, `c_gain`, `T_c_max`, `β_p`, free of the coupling and of the
  torus, such that with `n = ⌈C_n β⌉` shells in a group and the radius
  `R_J = (D₀ + 2)(3 J + 1)(n + 9)`: for `β ≥ β_p`, every `J` with
  `(2 R_J + 1)⁴ exp(−c_gain β / 4) ≤ 1 / 16`, every coarse field `Vc` whose plaquettes based
  within `R_J` of `z₀` have pair deficits at most `T_c_max`, every field `Xf` of tangent
  vectors and every coarse link `e'` farther than `R_J` from `z₀`,
  `|K_{Vc}((z₀, μ), e')| ≤ 4 (a_ker β)² entrySum(Xf (z₀, μ)) entrySum(Xf e') (1 / 2)^J`.

## How it meets the other roots

Root 1203 holds this bound at the unit coarse field with one tangent vector for all the
links. The product shield of root 1202 is stated at every coarse field with small deficits at
the collars of the stride groups, and root 1205 holds the Hessian kernel at every coarse
field with its entry as a one-rung covariance: here the two meet. The choice of the groups
and the bound of the chart slope of a group are root 1203's, carried over line for line; the
collars of the ball and of the groups lie within `R_J` of `z₀`. It is item (iv′) of part (d1)
of the rung tool for the far entries.

## Its strength

The coarse field is asked small deficits on the plaquettes within the radius `R_J` of the
link and nothing elsewhere; the outside of that ball may hold any field. The bound carries the
square of the sharpness and one halving per `3 (D₀ + 2)(n + 9)` lattice units, `n` linear in
`β`; the cap admits radii up to `exp(c_gain β / 16) / 4`. The first rung (Wilson's weight as
the fine weight).

## The domain of the theorems

Every compact connected simple Lie group, `0 < a_ker ≤ 1 / (10¹⁷ d²)`, every doubled torus,
every site and direction, `β ≥ β_p`, every `J` under the cap, every such coarse field, every
field of tangent vectors of the matrix range.
-/

set_option autoImplicit false

namespace Aperanton.HessianKernelEntriesAtEveryCleanCoarseFieldHalvePerStride4D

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
open Aperanton.OneRungShieldInProductFormAcrossCleanStrideGroups4D
open Aperanton.HessianKernelEntriesHalvePerStrideUpToAnExponentialRadius4D
open Aperanton.HessianOfTheIntegratedSliceAtEveryCoarseField4D

open private card_regCollar3_ball_le_oswp3 from
  Aperanton.OneRungShieldWithPocketsAtEveryOutside4D
open private sqrt_pow_hkh annulusShellDim4D_le_ball_hkh stride_arith_hkh exp_eighth_le_hkh from
  Aperanton.HessianKernelEntriesHalvePerStrideUpToAnExponentialRadius4D

noncomputable section

/-! ## Section 0 (`HKC0`). The collars of the ball and of the stride groups lie in the ball of
the strides -/

private lemma col_arith_hkc (D₀ n : ℕ) : n + D₀ + 8 ≤ (D₀ + 2) * (n + 9) := by
  have h1 : D₀ ≤ D₀ * (n + 9) := Nat.le_mul_of_pos_right D₀ (by omega)
  have h2 : (D₀ + 2) * (n + 9) = D₀ * (n + 9) + 2 * (n + 9) := by ring
  omega

private lemma stride_collar_arith_hkc (D₀ n : ℕ) {i J : ℕ} (hi : i < 3 * J) :
    (D₀ + 2) * (i + 1) * (n + 9) + (n + D₀ + 8) ≤ (D₀ + 2) * (3 * J + 1) * (n + 9) := by
  have h1 : (D₀ + 2) * (i + 1) + (D₀ + 2) ≤ (D₀ + 2) * (3 * J + 1) := by
    have h2 : (D₀ + 2) * (i + 2) ≤ (D₀ + 2) * (3 * J + 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (D₀ + 2) * (i + 2) = (D₀ + 2) * (i + 1) + (D₀ + 2) := by ring
    omega
  calc (D₀ + 2) * (i + 1) * (n + 9) + (n + D₀ + 8)
      ≤ (D₀ + 2) * (i + 1) * (n + 9) + (D₀ + 2) * (n + 9) :=
        Nat.add_le_add_left (col_arith_hkc D₀ n) _
    _ = ((D₀ + 2) * (i + 1) + (D₀ + 2)) * (n + 9) := by ring
    _ ≤ (D₀ + 2) * (3 * J + 1) * (n + 9) := Nat.mul_le_mul_right (n + 9) h1

/-- **`HKC0` (`siteInfDist_le_of_mem_collar_collar`).** A site of the `d`-collar of the
    3-collar of a set of sites within `ρ` of `z₀` is within `ρ + 3 + d` of `z₀`. -/
theorem siteInfDist_le_of_mem_collar_collar {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (d ρ : ℕ) (Λ : Finset (Site4D Nc))
    (hΛ : ∀ x ∈ Λ, siteInfDist z₀ x ≤ ρ) {w : Site4D Nc}
    (hw : w ∈ regCollarBlocks Nc d (regCollarBlocks Nc 3 Λ)) :
    siteInfDist z₀ w ≤ ρ + 3 + d := by
  obtain ⟨_, y, hy, hwy⟩ := Finset.mem_filter.mp hw
  obtain ⟨_, x, hx, hyx⟩ := Finset.mem_filter.mp hy
  have hd := hΛ x hx
  have hxy : siteInfDist x y ≤ 3 := by rwa [siteInfDist_symm]
  have hyw : siteInfDist y w ≤ d := by rwa [siteInfDist_symm]
  have h1 := siteInfDist_triangle z₀ x y
  have h2 := siteInfDist_triangle z₀ y w
  omega

/-! ## Section 1 (`HKC1`). The entries at a clean coarse field halve per stride -/

set_option maxHeartbeats 1000000 in
-- One proof holds the choice of the groups, the bound of the chart slope of every group, the
-- counts and the places of the collars, the geometry of the slice and the tree-gauge reading
-- of the force; the default limit of 200,000 heartbeats is raised fivefold for it.
/-- **`HKC1` (`hessKernelAt_abs_le_half_pow_of_strides`).** THE ENTRIES OF THE HESSIAN KERNEL OF
    THE INTEGRATED SLICE AT A CLEAN COARSE FIELD HALVE WITH EVERY STRIDE OF THREE STRIDE
    GROUPS. There are `D₀`, `C_n`, `c_gain`, `T_c_max`, `β_p`, free of the coupling and of the
    torus, such that on every doubled torus, for every direction, `β ≥ β_p`, every `J` with
    `(2 R_J + 1)⁴ exp(−c_gain β / 4) ≤ 1 / 16`, `R_J = (D₀ + 2)(3 J + 1)(⌈C_n β⌉ + 9)`, every
    coarse field whose plaquettes based within `R_J` of `z₀` have pair deficits at most
    `T_c_max`, every field `Xf` of tangent vectors and every coarse link whose site is farther
    than `R_J` from `z₀`, the entry of the kernel at that coarse field at `(z₀, μ)` and that
    link is at most `4 (a_ker β)² entrySum(Xf (z₀, μ)) entrySum(Xf e') (1 / 2)^J`. -/
theorem hessKernelAt_abs_le_half_pow_of_strides
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (C_n c_gain T_c_max β_p : ℝ),
      0 < D₀ ∧ 0 < C_n ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_p ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) {β : ℝ} (_hβ : β_p ≤ β) (J : ℕ)
        (_hcap : ((2 * ((D₀ + 2) * (3 * J + 1) * (⌈C_n * β⌉₊ + 9)) + 1 : ℕ) : ℝ) ^ 4 *
            Real.exp (-(c_gain * β / 4)) ≤ 1 / 16)
        (Vc : Link4D Nc → G)
        (_hVc : ∀ P_c : Plaquette4D Nc,
          siteInfDist z₀ P_c.1 ≤ (D₀ + 2) * (3 * J + 1) * (⌈C_n * β⌉₊ + 9) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c_max)
        (Xf : Link4D Nc → rangeTangent L) (e' : Link4D Nc)
        (_hfar : (D₀ + 2) * (3 * J + 1) * (⌈C_n * β⌉₊ + 9) < siteInfDist z₀ e'.1),
        |hessKernelAt (carrierRange L) (a_ker * β) β Nf
            (fun ℓ ↦ simpleGroupOneParamRegular L (Xf ℓ)) (fun ℓ ↦ carrierOnto L (Vc ℓ))
            ((z₀, μ) : Link4D Nc) e'| ≤
          4 * (a_ker * β) ^ 2 * entrySum ((Xf ((z₀, μ) : Link4D Nc)).1 * 1) *
            entrySum ((Xf e').1 * 1) * (1 / 2 : ℝ) ^ J := by
  obtain ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, hrsf_pos, _, _, _,
      hD₀_pos, hcg_pos, hTc_pos, hβc_1, hcov⟩ :=
    oneRung_strideGroups_productShield_cov_all_outsides L ha_pos ha_max
  obtain ⟨hq_nn, hq_lt1, hq_le⟩ := annulusCleanContractionRatio_beta_independent L ha_pos
  let r : ℝ := max (Real.sqrt (annulusCleanContractionRatio L a_ker)) (1 / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr_lt1 : r < 1 :=
    max_lt ((Real.sqrt_lt_sqrt hq_nn hq_lt1).trans_eq Real.sqrt_one) (by norm_num)
  have hΛ_pos : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr_pos).mpr hr_lt1)
  have hd_pos : 0 < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
  have hc_a_pos : 0 < sharpNonTreeCoercivityConst a_ker :=
    lt_min (by norm_num) (div_pos ha_pos (by norm_num))
  obtain ⟨Cℓ, hCℓ_def⟩ : ∃ x : ℝ,
      x = 54 * Real.sqrt (L.repDim : ℝ) + 18 * cleanStapledKerCrossConst L * a_ker := ⟨_, rfl⟩
  obtain ⟨Clam, hClam_def⟩ : ∃ x : ℝ,
      x = 72 * Real.sqrt (L.repDim : ℝ) + 480 * Real.sqrt (L.repDim : ℝ) * a_ker := ⟨_, rfl⟩
  obtain ⟨Cκ, hCκ_def⟩ : ∃ x : ℝ,
      x = (1 / 8 : ℝ) * sharpNonTreeCoercivityConst a_ker := ⟨_, rfl⟩
  have hCκ_pos : 0 < Cκ := by rw [hCκ_def]; positivity
  have hCℓ_pos : 0 < Cℓ := by
    have hck := cleanStapledKerCrossConst_pos L; rw [hCℓ_def]; positivity
  have hClam_pos : 0 < Clam := by rw [hClam_def]; positivity
  have hbf_pos : 0 < blockFibreLieDim L :=
    lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L)
  have hm49_pos : 0 < ((49 * blockFibreLieDim L : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by decide) hbf_pos)
  obtain ⟨A₀, hA₀_def⟩ : ∃ x : ℝ,
      x = 4 * (Cℓ / Cκ) * Clam * r_sf * ((49 * blockFibreLieDim L : ℕ) : ℝ) := ⟨_, rfl⟩
  have hA₀_pos : 0 < A₀ := by rw [hA₀_def]; positivity
  let C_n : ℝ := (c_gain / 4 + A₀) / Real.log (1 / r)
  have hCn_pos : 0 < C_n := div_pos (by positivity) hΛ_pos
  refine ⟨D₀, C_n, c_gain, T_c_max, max β_c 1, hD₀_pos, hCn_pos, hcg_pos, hTc_pos,
    le_max_right _ _, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ β hβ J hcap Vc hVc Xf e' hfar
  have hβ_c : β_c ≤ β := (le_max_left _ _).trans hβ
  have hβ_1 : 1 ≤ β := (le_max_right _ _).trans hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ_1
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = ⌈C_n * β⌉₊ := ⟨_, rfl⟩
  rw [← hn_def] at hcap hfar
  obtain ⟨R, hR_def⟩ : ∃ R : ℕ, R = (D₀ + 2) * (3 * J + 1) * (n + 9) := ⟨_, rfl⟩
  rw [← hR_def] at hcap hfar
  have hn_ge : C_n * β ≤ (n : ℝ) := by rw [hn_def]; exact Nat.le_ceil _
  let idx : ℕ → ℕ := fun k ↦ (D₀ + 2) * (k + 1)
  have h0 : D₀ + 2 ≤ idx 0 := by dsimp only [idx]; omega
  have hstep : ∀ j : ℕ, idx j + (D₀ + 2) ≤ idx (j + 1) := fun j ↦ by
    dsimp only [idx]
    exact Nat.le_of_eq (by ring)
  have hR_ge : n + 9 ≤ R := by
    rw [hR_def]
    exact Nat.le_mul_of_pos_left (n + 9) (Nat.mul_pos (by omega) (by omega))
  have hg₀ : ((regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1))).card : ℝ) ≤
      ((2 * R + 1 : ℕ) : ℝ) ^ 4 :=
    (card_regCollar3_ball_le_oswp3 z₀ n).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) 4)
  have hg : ∀ i < 3 * J,
      ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))).card : ℝ) ≤
        ((2 * R + 1 : ℕ) : ℝ) ^ 4 := fun i hi ↦
    card_regCollar3_strideGroup_le z₀ n (idx i) R (by
      have h1 := stride_arith_hkh D₀ n hi
      dsimp only [idx]
      rw [hR_def]
      omega)
  -- the common bounds of the chart slope of a group
  have hκ_ge : Cκ * β ≤ kappaStapledChart L a_ker β := by
    have hkr_pos : 0 < killingRatio L / 48 := div_pos (killingRatio_pos L) (by norm_num)
    rw [hCκ_def]; unfold kappaStapledChart; linarith only [hkr_pos]
  have hℓ_eq : annulusCleanCrossConst L (a_ker * β) β = Cℓ * β := by
    rw [hCℓ_def]; unfold annulusCleanCrossConst; ring
  have hrat_le : annulusCleanCrossConst L (a_ker * β) β / kappaStapledChart L a_ker β ≤
      Cℓ / Cκ := by
    rw [hℓ_eq]
    have h1 : (Cℓ * β) / kappaStapledChart L a_ker β ≤ (Cℓ * β) / (Cκ * β) :=
      div_le_div_of_nonneg_left (mul_nonneg hCℓ_pos.le hβ_pos.le) (mul_pos hCκ_pos hβ_pos) hκ_ge
    refine h1.trans_eq ?_
    field_simp [hβ_pos.ne', hCκ_pos.ne']
  have hrate_n :
      Real.sqrt (((annulusCleanCrossConst L (a_ker * β) β) ^ 2 /
        ((annulusCleanCrossConst L (a_ker * β) β) ^ 2 +
          (kappaStapledChart L a_ker β) ^ 2)) ^ n) ≤ r ^ n := by
    have h1 := pow_le_pow_left₀
      (div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (hq_le hβ_pos.le) n
    calc Real.sqrt (((annulusCleanCrossConst L (a_ker * β) β) ^ 2 /
            ((annulusCleanCrossConst L (a_ker * β) β) ^ 2 +
              (kappaStapledChart L a_ker β) ^ 2)) ^ n)
        ≤ Real.sqrt (annulusCleanContractionRatio L a_ker ^ n) := Real.sqrt_le_sqrt h1
      _ = (Real.sqrt (annulusCleanContractionRatio L a_ker)) ^ n := sqrt_pow_hkh hq_nn n
      _ ≤ r ^ n := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) n
  have hmaster : A₀ * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * r ^ n ≤ 1 / 16 := by
    have hlogr : Real.log r = -Real.log (1 / r) := by rw [one_div, Real.log_inv, neg_neg]
    have hCnΛ : C_n * Real.log (1 / r) = c_gain / 4 + A₀ := div_mul_cancel₀ _ hΛ_pos.ne'
    have hexp_n : r ^ n ≤ Real.exp (-(c_gain * β / 4)) * Real.exp (-(A₀ * β)) := by
      have h1 : (n : ℝ) * Real.log r ≤ -(c_gain * β / 4) + -(A₀ * β) := by
        rw [hlogr]
        have h2 : C_n * β * Real.log (1 / r) ≤ (n : ℝ) * Real.log (1 / r) :=
          mul_le_mul_of_nonneg_right hn_ge hΛ_pos.le
        have h3 : C_n * β * Real.log (1 / r) = (c_gain / 4 + A₀) * β := by
          rw [mul_right_comm, hCnΛ]
        linarith
      calc r ^ n = (Real.exp (Real.log r)) ^ n := by rw [Real.exp_log hr_pos]
        _ = Real.exp ((n : ℝ) * Real.log r) := (Real.exp_nat_mul _ n).symm
        _ ≤ Real.exp (-(c_gain * β / 4) + -(A₀ * β)) := Real.exp_le_exp.mpr h1
        _ = Real.exp (-(c_gain * β / 4)) * Real.exp (-(A₀ * β)) := Real.exp_add _ _
    have hAβ : A₀ * β * Real.exp (-(A₀ * β)) ≤ 1 := by
      have h1 : A₀ * β ≤ Real.exp (A₀ * β) := by linarith [Real.add_one_le_exp (A₀ * β)]
      have h2 : Real.exp (A₀ * β) * Real.exp (-(A₀ * β)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc A₀ * β * Real.exp (-(A₀ * β)) ≤ Real.exp (A₀ * β) * Real.exp (-(A₀ * β)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := h2
    have hAβ_nn : 0 ≤ A₀ * β := mul_nonneg hA₀_pos.le hβ_pos.le
    have hg_nn : 0 ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 4 := by positivity
    calc A₀ * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * r ^ n
        ≤ A₀ * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4 *
            (Real.exp (-(c_gain * β / 4)) * Real.exp (-(A₀ * β))) :=
          mul_le_mul_of_nonneg_left hexp_n (mul_nonneg hAβ_nn hg_nn)
      _ = (((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4))) *
            (A₀ * β * Real.exp (-(A₀ * β))) := by ring
      _ ≤ (1 / 16) * 1 :=
          mul_le_mul hcap hAβ (mul_nonneg hAβ_nn (Real.exp_pos _).le) (by norm_num)
      _ = 1 / 16 := mul_one _
  have hδ_le : ∀ k < 3 * J,
      let r_in := idx k * (n + 9)
      let D_k := annulusShellDim4D L hNf z₀ r_in (n + 1)
      let κ_m := kappaStapledChart L a_ker β
      let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
      let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
        480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
      2 * (chainSlopeConst κ_m ℓ_c lam_k n * (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf))) ≤
        (1 / 16 : ℝ) := by
    intro k hk r_in D_k κ_m ℓ_c lam_k
    have hr_in_le : r_in + (n + 1) ≤ R := by
      have h1 := stride_arith_hkh D₀ n hk
      dsimp only [r_in, idx]
      rw [hR_def]
      omega
    have hD0 := annulusShellDim4D_le_ball_hkh L hNf z₀ r_in n 0 R hr_in_le
    have hDn := annulusShellDim4D_le_ball_hkh L hNf z₀ r_in n (n + 1) R hr_in_le
    have hsqrt_prod : Real.sqrt (D_k 0 : ℝ) * Real.sqrt (D_k (n + 1) : ℝ) ≤
        ((49 * blockFibreLieDim L : ℕ) : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ 4 := by
      have hm1 := mul_le_mul (Real.sqrt_le_sqrt hD0) (Real.sqrt_le_sqrt hDn)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      exact hm1.trans_eq (Real.mul_self_sqrt (by positivity))
    have hlam_eq : lam_k = Clam * β * Real.sqrt (D_k 0 : ℝ) := by
      dsimp only [lam_k]; rw [hClam_def]; ring
    have hrew : 2 * (chainSlopeConst κ_m ℓ_c lam_k n *
          (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf))) =
        4 * (ℓ_c / κ_m) * Clam * r_sf * β *
          (Real.sqrt (D_k 0 : ℝ) * Real.sqrt (D_k (n + 1) : ℝ)) *
          Real.sqrt ((ℓ_c ^ 2 / (ℓ_c ^ 2 + κ_m ^ 2)) ^ n) := by
      dsimp only [κ_m, ℓ_c]
      rw [hlam_eq]; unfold chainSlopeConst; ring
    rw [hrew]
    have h1 : 4 * (ℓ_c / κ_m) * Clam * r_sf * β ≤ 4 * (Cℓ / Cκ) * Clam * r_sf * β := by
      have ha : ℓ_c / κ_m ≤ Cℓ / Cκ := hrat_le
      have hnn : 0 ≤ 4 * Clam * r_sf * β := by positivity
      calc 4 * (ℓ_c / κ_m) * Clam * r_sf * β = (ℓ_c / κ_m) * (4 * Clam * r_sf * β) := by ring
        _ ≤ (Cℓ / Cκ) * (4 * Clam * r_sf * β) := mul_le_mul_of_nonneg_right ha hnn
        _ = 4 * (Cℓ / Cκ) * Clam * r_sf * β := by ring
    have h1_nn : 0 ≤ 4 * (Cℓ / Cκ) * Clam * r_sf * β := by positivity
    have h12 := mul_le_mul h1 hsqrt_prod
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h1_nn
    have h12_nn : 0 ≤ 4 * (Cℓ / Cκ) * Clam * r_sf * β *
        (((49 * blockFibreLieDim L : ℕ) : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ 4) := by positivity
    have h123 := mul_le_mul h12 hrate_n (Real.sqrt_nonneg _) h12_nn
    refine h123.trans (le_trans (le_of_eq ?_) hmaster)
    rw [hA₀_def]; ring
  -- the slice and the far link
  have hreg_le : ∀ z : Site4D Nc,
      z ∈ nestedBallAnnulusBlockRegion4D z₀ n idx (3 * J) → siteInfDist z₀ z + 1 ≤ R := by
    intro z hz
    cases J with
    | zero => simp [nestedBallAnnulusBlockRegion4D] at hz
    | succ j =>
        have e3 : 3 * (j + 1) = (3 * j + 1) + 2 := by omega
        rw [e3] at hz
        have hd : siteInfDist z₀ z ≤ idx (3 * j + 1) * (n + 9) + n + 3 :=
          (Finset.mem_filter.mp hz).2
        have h1 := stride_arith_hkh D₀ n (i := 3 * j + 1) (J := j + 1) (by omega)
        dsimp only [idx] at hd
        rw [hR_def]
        omega
  have he'_off : ∀ ℓ' : Link4D Nf,
      (fineBlock4D hNf ℓ'.1 = e'.1 ∨ fineBlock4D hNf ℓ'.1 = shiftSite4D e'.1 e'.2) →
      ¬ nestedBallAnnulusLinkSlice4D hNf z₀ n idx (3 * J) ℓ' := by
    intro ℓ' hℓ' hS
    have hmem := hreg_le _ hS.2
    rcases hℓ' with h | h
    · rw [h] at hmem
      omega
    · rw [h] at hmem
      have h1 := siteInfDist_triangle z₀ (shiftSite4D e'.1 e'.2) e'.1
      have h2 : siteInfDist (shiftSite4D e'.1 e'.2) e'.1 ≤ 1 := by
        rw [siteInfDist_symm]
        exact siteInfDist_shiftSite4D_le_one e'.1 e'.2
      omega
  have hne : e' ≠ ((z₀, μ) : Link4D Nc) := fun h ↦ by
    have h2 : siteInfDist z₀ e'.1 = 0 := by rw [h]; exact siteInfDist_self z₀
    omega
  -- the coarse field is clean on the collars of the ball and of the groups
  rw [← hn_def] at hVc
  rw [← hR_def] at hVc
  have hVc₀ : ∀ P_c : Plaquette4D Nc,
      P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
        (concentricBlockAnnulus4D z₀ 0 (n + 1))) →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c_max := by
    intro P_c hP
    refine hVc P_c ?_
    have h1 := siteInfDist_le_of_mem_collar_collar z₀ (D₀ + 4) (0 + (n + 1))
      (concentricBlockAnnulus4D z₀ 0 (n + 1))
      (fun x hx ↦ (Finset.mem_filter.mp hx).2.2) hP
    have h2 := col_arith_hkc D₀ n
    have h3 : (D₀ + 2) * (n + 9) ≤ R := by
      rw [hR_def]
      exact Nat.mul_le_mul_right (n + 9) (Nat.le_mul_of_pos_right (D₀ + 2) (by omega))
    omega
  have hVcg : ∀ i < 3 * J, ∀ P_c : Plaquette4D Nc,
      P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
        (strideShellGroup4D z₀ n (idx i))) →
      pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c_max := by
    intro i hi P_c hP
    refine hVc P_c ?_
    have h1 := siteInfDist_le_of_mem_collar_collar z₀ (D₀ + 4)
      (idx i * (n + 9) + (n + 1)) (strideShellGroup4D z₀ n (idx i))
      (fun x hx ↦ (Finset.mem_filter.mp hx).2.2) hP
    have h2 := stride_collar_arith_hkc D₀ n hi
    dsimp only [idx] at h1
    rw [hR_def]
    omega
  -- the two kernel forces at the values of the coarse field
  have hΦc : Continuous (fun U' : Link4D Nf → G ↦
      stapledLinkAct (trPair L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) (a_ker * β)
        (fun ℓ ↦ carrierOnto L (U' ℓ)) ((z₀, μ) : Link4D Nc)
        (carrierOnto L (Vc ((z₀, μ) : Link4D Nc)))) :=
    (continuous_stapledLinkAct_fineField
      (continuous_trPair L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) (a_ker * β)
      ((z₀, μ) : Link4D Nc) _).comp
      (continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp (continuous_apply ℓ))
  have hΦ'c : Continuous (fun U' : Link4D Nf → G ↦
      stapledLinkAct (trPair L ((Xf e').1 * 1)) (a_ker * β)
        (fun ℓ ↦ carrierOnto L (U' ℓ)) e' (carrierOnto L (Vc e'))) :=
    (continuous_stapledLinkAct_fineField (continuous_trPair L ((Xf e').1 * 1)) (a_ker * β)
      e' _).comp
      (continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp (continuous_apply ℓ))
  have hΦ_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1)
      (fun U' : Link4D Nf → G ↦
        stapledLinkAct (trPair L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) (a_ker * β)
          (fun ℓ ↦ carrierOnto L (U' ℓ)) ((z₀, μ) : Link4D Nc)
          (carrierOnto L (Vc ((z₀, μ) : Link4D Nc)))) :=
    readsTreeGaugeOn_corePickup L hNf z₀ _
      (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩)
      (fun U_H : Link4D Nf → carrierRange L ↦
        stapledLinkAct (trPair L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) (a_ker * β) U_H
          ((z₀, μ) : Link4D Nc) (carrierOnto L (Vc ((z₀, μ) : Link4D Nc))))
      (fun {U₁ U₂} hU ↦ stapledLinkAct_congr_of_twoBlocks hNf
        (trPair L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) (a_ker * β)
        ((z₀, μ) : Link4D Nc) (fun e he ↦ hU e (by
          rcases he with he | he
          · have hb : fineBlock4D hNf e.1 = z₀ := he
            rw [hb, siteInfDist_self]
            omega
          · have hb : fineBlock4D hNf e.1 = shiftSite4D z₀ μ := he
            rw [hb]
            exact siteInfDist_shiftSite4D_le_one z₀ μ))
        (carrierOnto L (Vc ((z₀, μ) : Link4D Nc))))
      (fun γ hγ U' ↦ stapledLinkAct_carrierOnto_gauge L hNf
        (trPair L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) (a_ker * β)
        γ hγ U' ((z₀, μ) : Link4D Nc) (carrierOnto L (Vc ((z₀, μ) : Link4D Nc))))
  have hdec := hcov hNf z₀ n (idx := idx) h0 hstep J (g := ((2 * R + 1 : ℕ) : ℝ) ^ 4)
    hg₀ hg (nestedBallAnnulusLinkSlice4D hNf z₀ n idx (3 * J)) (fun e he ↦ he) Vc
    (T_c := T_c_max) hTc_pos.le le_rfl hVc₀ hVcg hβ_c
    (fun U' : Link4D Nf → G ↦
      stapledLinkAct (trPair L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) (a_ker * β)
        (fun ℓ ↦ carrierOnto L (U' ℓ)) ((z₀, μ) : Link4D Nc)
        (carrierOnto L (Vc ((z₀, μ) : Link4D Nc))))
    (BΦ := |a_ker * β| * entrySum ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) hΦc.measurable
    (fun U' ↦ abs_stapledLinkAct_le
      (fun g' ↦ abs_trPair_le L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1) g') (a_ker * β) _
      ((z₀, μ) : Link4D Nc) _)
    hΦ_reads (δ_max := 1 / 16) (by norm_num) hδ_le (lt_of_le_of_lt hcap (by norm_num))
    (fun _ ↦ True) (fun _ _ ↦ trivial)
    (fun U' ↦
      stapledLinkAct (trPair L ((Xf e').1 * 1)) (a_ker * β)
        (fun ℓ ↦ carrierOnto L (U' ℓ)) e' (carrierOnto L (Vc e')))
    (B' := |a_ker * β| * entrySum ((Xf e').1 * 1)) hΦ'c.measurable
    (fun U' ↦ abs_stapledLinkAct_le (fun g' ↦ abs_trPair_le L ((Xf e').1 * 1) g')
      (a_ker * β) _ e' _)
    (fun U' u ↦ stapledLinkAct_congr_of_twoBlocks hNf (trPair L ((Xf e').1 * 1))
      (a_ker * β) e'
      (fun ℓ' hℓ' ↦ by
        rw [patchLinks_of_neg (nestedBallAnnulusLinkSlice4D hNf z₀ n idx (3 * J)) u U'
          (he'_off ℓ' hℓ')]) (carrierOnto L (Vc e')))
    (fun _ ↦ 1)
  have hE1_nn : 0 ≤ entrySum ((Xf ((z₀, μ) : Link4D Nc)).1 * 1) :=
    (abs_nonneg _).trans (abs_trPair_le L ((Xf ((z₀, μ) : Link4D Nc)).1 * 1) 1)
  have hE2_nn : 0 ≤ entrySum ((Xf e').1 * 1) :=
    (abs_nonneg _).trans (abs_trPair_le L ((Xf e').1 * 1) 1)
  have hB1_nn : 0 ≤ |a_ker * β| * entrySum ((Xf ((z₀, μ) : Link4D Nc)).1 * 1) :=
    mul_nonneg (abs_nonneg _) hE1_nn
  have hB2_nn : 0 ≤ |a_ker * β| * entrySum ((Xf e').1 * 1) :=
    mul_nonneg (abs_nonneg _) hE2_nn
  have hlam_le : Real.exp (2 * (1 / 16 : ℝ)) - 1 +
      2 * (((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4))) ≤ 1 / 2 := by
    linarith [exp_eighth_le_hkh, hcap]
  have hlam_nn : 0 ≤ Real.exp (2 * (1 / 16 : ℝ)) - 1 +
      2 * (((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4))) := by
    have h1 : 1 ≤ Real.exp (2 * (1 / 16 : ℝ)) := Real.one_le_exp (by norm_num)
    have h2 : 0 ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)) := by positivity
    linarith
  have hpow := pow_le_pow_left₀ hlam_nn hlam_le J
  have hsq : |a_ker * β| ^ 2 = (a_ker * β) ^ 2 := sq_abs _
  rw [hessKernelAt_offDiag_eq_oneRung L (a_ker * β) β Xf Vc ((z₀, μ) : Link4D Nc) e' hne
    (fun _ ↦ 1), abs_neg]
  refine hdec.trans ?_
  calc 2 * (2 * (|a_ker * β| * entrySum ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) *
          (Real.exp (2 * (1 / 16 : ℝ)) - 1 +
            2 * (((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)))) ^ J) *
          (|a_ker * β| * entrySum ((Xf e').1 * 1))
      ≤ 2 * (2 * (|a_ker * β| * entrySum ((Xf ((z₀, μ) : Link4D Nc)).1 * 1)) *
          (1 / 2 : ℝ) ^ J) * (|a_ker * β| * entrySum ((Xf e').1 * 1)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hB1_nn))
            (by norm_num)) hB2_nn
    _ = 4 * |a_ker * β| ^ 2 * entrySum ((Xf ((z₀, μ) : Link4D Nc)).1 * 1) *
          entrySum ((Xf e').1 * 1) * (1 / 2 : ℝ) ^ J := by ring
    _ = 4 * (a_ker * β) ^ 2 * entrySum ((Xf ((z₀, μ) : Link4D Nc)).1 * 1) *
          entrySum ((Xf e').1 * 1) * (1 / 2 : ℝ) ^ J := by rw [hsq]

end

end Aperanton.HessianKernelEntriesAtEveryCleanCoarseFieldHalvePerStride4D
