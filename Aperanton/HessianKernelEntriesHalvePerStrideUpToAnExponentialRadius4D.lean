/-
  Aperanton.HessianKernelEntriesHalvePerStrideUpToAnExponentialRadius4D
  The entries of the Hessian kernel of the integrated slice halve with every stride of three
  stride groups, for every number of strides whose radius the weight of the pockets allows:
  the radius may be exponentially large in the coupling.
-/
import Aperanton.OneRungShieldInProductFormAcrossCleanStrideGroups4D

set_option linter.style.header false

/-!
# The entries of the Hessian kernel halve per stride, up to an exponential radius

## What it binds

The entry of the Hessian kernel across `3 J` stride groups in product form
(`hessKernel_strideGroups_productDecay`), the contraction ratio of the shells
(`annulusCleanContractionRatio`), the chart modulus (`kappaStapledChart`), the cross constant
(`annulusCleanCrossConst`), the slope of a chain of shells (`chainSlopeConst`), the count of a
block ball (`card_concentricBlockBall4D_le_orp2b`).

## What it proves

* `card_regCollar3_strideGroup_le`: the 3-collar of a stride group lies in a ball; its count.
* `hessKernel_abs_le_half_pow_of_strides`: THE ENTRIES HALVE PER STRIDE. There are `D₀`, `C_n`,
  `c_gain`, `β_p`, free of the coupling and of the torus, such that with `n = ⌈C_n β⌉` shells in
  a group and the radius `R_J = (D₀ + 2)(3 J + 1)(n + 9)`: for `β ≥ β_p`, every `J` with
  `(2 R_J + 1)⁴ exp(−c_gain β / 4) ≤ 1 / 16` and every coarse link farther than `R_J` from `z₀`,
  `|hessKernel (z₀, μ) e'| ≤ 4 (a_ker β)² (entrySum X)² (1 / 2)^J`.

## How it meets the other roots

Root 1202 holds the entry with the factor `e^{2 δ_max} − 1 + 2 p` to the power `J`, FROM a
bound `δ_max` of the chart slopes of the groups and the weight `p = g e^{−c_gain β / 4}` of a
rough group. Here the groups are chosen: the group `k` sits at the radius
`(D₀ + 2)(k + 1)(n + 9)`, every group has `n = ⌈C_n β⌉` shells, `g = (2 R_J + 1)⁴` counts the
collar of every group, and `C_n` is such that `r^n ≤ exp(−c_gain β / 4) exp(−A₀ β)`, `r` the
rate of one shell: the chart slope of every group is then at most `1/16` and the factor at
most `1/2`. The cap `(2 R_J + 1)⁴ exp(−c_gain β / 4) ≤ 1/16` is the weight of the pockets of
one group: it admits radii up to `exp(c_gain β / 16) / 4`, so the number of halvings is
exponentially large in `β` and the bound at the last admitted radius is doubly exponentially
small.

## Its strength

The unit coarse field of the first rung; the square of the sharpness; one halving per
`3 (D₀ + 2)(n + 9)` lattice units, a stride that grows linearly with `β`. Roots 1199 and 1201
hold the decay at the order of the sharpness, with a rate free of `β`, down to the pocket
floor; this root holds the decay below that floor.

## The domain of the theorems

`L` a compact connected simple Lie group with its carrier, `Nf = 2 Nc`, `β ≥ β_p`,
`0 < a_ker ≤ 1 / (10¹⁷ d²)`.
-/

set_option autoImplicit false

namespace Aperanton.HessianKernelEntriesHalvePerStrideUpToAnExponentialRadius4D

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

open private card_regCollar3_ball_le_oswp3 from
  Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

noncomputable section

/-! ## Section 0 (`HKH0`). Counts, the square root of a power, the arithmetic of the strides -/

private lemma sqrt_pow_hkh {x : ℝ} (hx : 0 ≤ x) :
    ∀ m : ℕ, Real.sqrt (x ^ m) = Real.sqrt x ^ m
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, Real.sqrt_mul (pow_nonneg hx m), sqrt_pow_hkh hx m, pow_succ]

private lemma annulusShellDim4D_le_ball_hkh
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (z₀ : Site4D Nc) (r_in n k R : ℕ) (hR : r_in + (n + 1) ≤ R) :
    (annulusShellDim4D L hNf z₀ r_in (n + 1) k : ℝ) ≤
      ((49 * blockFibreLieDim L : ℕ) : ℝ) * ((2 * R + 1 : ℕ) : ℝ) ^ 4 := by
  have hsub : annulusBlockShell4D z₀ r_in (n + 1) k ⊆ concentricBlockBall4D z₀ R := by
    intro w hw
    unfold annulusBlockShell4D at hw
    by_cases hk : k ≤ n + 1
    · rw [ite_eq_left hk] at hw
      have hdist : siteInfDist z₀ w = r_in + (n + 1 - k) := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
    · rw [ite_eq_right hk] at hw
      exact absurd hw (Finset.notMem_empty w)
  have hc : (annulusBlockShell4D z₀ r_in (n + 1) k).card ≤ (2 * R + 1) ^ 4 :=
    (Finset.card_le_card hsub).trans (card_concentricBlockBall4D_le_orp2b z₀ R)
  have hdim : annulusShellDim4D L hNf z₀ r_in (n + 1) k =
      (49 * blockFibreLieDim L) * (annulusBlockShell4D z₀ r_in (n + 1) k).card := by
    change Fintype.card (NonTreeIn4D Nc Nf hNf (annulusBlockShell4D z₀ r_in (n + 1) k)) *
        blockFibreLieDim L = _
    rw [card_nonTreeIn4D_eq_fortyNine_mul hNf]; ring
  have hnat : annulusShellDim4D L hNf z₀ r_in (n + 1) k ≤
      (49 * blockFibreLieDim L) * (2 * R + 1) ^ 4 := by
    rw [hdim]; exact Nat.mul_le_mul_left _ hc
  exact_mod_cast hnat

/-- **`HKH0` (`card_regCollar3_strideGroup_le`).** The 3-collar of the stride group of the index
    `q` lies in the ball of every radius `R ≥ q (n + 9) + n + 4`; it has at most `(2 R + 1)⁴`
    blocks. -/
theorem card_regCollar3_strideGroup_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n q R : ℕ) (hR : q * (n + 9) + n + 4 ≤ R) :
    ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n q)).card : ℝ) ≤
      ((2 * R + 1 : ℕ) : ℝ) ^ 4 := by
  have hsub : regCollarBlocks Nc 3 (strideShellGroup4D z₀ n q) ⊆ concentricBlockBall4D z₀ R :=
    fun w hw ↦ by
      obtain ⟨_, x, hx, hwx⟩ := Finset.mem_filter.mp hw
      have hd : siteInfDist z₀ x ≤ q * (n + 9) + (n + 1) := (Finset.mem_filter.mp hx).2.2
      have hxw : siteInfDist x w ≤ 3 := by rwa [siteInfDist_symm]
      have h1 := siteInfDist_triangle z₀ x w
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
  have hc : (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n q)).card ≤ (2 * R + 1) ^ 4 :=
    (Finset.card_le_card hsub).trans (card_concentricBlockBall4D_le_orp2b z₀ R)
  exact_mod_cast hc

private lemma stride_arith_hkh (D₀ n : ℕ) {i J : ℕ} (hi : i < 3 * J) :
    (D₀ + 2) * (i + 1) * (n + 9) + (n + 9) ≤ (D₀ + 2) * (3 * J + 1) * (n + 9) := by
  have h1 : (D₀ + 2) * (i + 1) + 1 ≤ (D₀ + 2) * (3 * J + 1) := by
    have h2 : (D₀ + 2) * (i + 1) ≤ (D₀ + 2) * (3 * J) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (D₀ + 2) * (3 * J + 1) = (D₀ + 2) * (3 * J) + (D₀ + 2) := by ring
    omega
  calc (D₀ + 2) * (i + 1) * (n + 9) + (n + 9)
      = ((D₀ + 2) * (i + 1) + 1) * (n + 9) := by ring
    _ ≤ (D₀ + 2) * (3 * J + 1) * (n + 9) := Nat.mul_le_mul_right (n + 9) h1

private lemma exp_eighth_le_hkh : Real.exp (2 * (1 / 16 : ℝ)) ≤ 8 / 7 := by
  have h1 : (-(1 / 8 : ℝ)) + 1 ≤ Real.exp (-(1 / 8)) := Real.add_one_le_exp _
  have h2 : Real.exp (1 / 8 : ℝ) * Real.exp (-(1 / 8)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : 0 < Real.exp (1 / 8 : ℝ) := Real.exp_pos _
  have h4 : (2 * (1 / 16 : ℝ)) = 1 / 8 := by norm_num
  have h5 := mul_le_mul_of_nonneg_left h1 h3.le
  rw [h2] at h5
  rw [h4]
  linarith

/-! ## Section 1 (`HKH1`). The entries halve per stride -/

set_option maxHeartbeats 800000 in
-- One proof holds the choice of the groups, the bound of the chart slope of every group, the
-- counts of the collars and the geometry of the slice; the default limit of 200,000 heartbeats
-- is raised fourfold for it.
/-- **`HKH1` (`hessKernel_abs_le_half_pow_of_strides`).** THE ENTRIES OF THE HESSIAN KERNEL OF
    THE INTEGRATED SLICE HALVE WITH EVERY STRIDE OF THREE STRIDE GROUPS. There are `D₀`, `C_n`,
    `c_gain`, `β_p`, free of the coupling and of the torus, such that on every doubled torus,
    at the unit coarse field, for every direction, `β ≥ β_p`, every `J` with
    `(2 R_J + 1)⁴ exp(−c_gain β / 4) ≤ 1 / 16`, `R_J = (D₀ + 2)(3 J + 1)(⌈C_n β⌉ + 9)`, every
    tangent vector `X` and every coarse link whose site is farther than `R_J` from `z₀`, the
    entry of the kernel at `(z₀, μ)` and that link is at most
    `4 (a_ker β)² (entrySum X)² (1 / 2)^J`. -/
theorem hessKernel_abs_le_half_pow_of_strides
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D₀ : ℕ) (C_n c_gain β_p : ℝ),
      0 < D₀ ∧ 0 < C_n ∧ 0 < c_gain ∧ 1 ≤ β_p ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (_hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) {β : ℝ} (_hβ : β_p ≤ β) (J : ℕ)
        (_hcap : ((2 * ((D₀ + 2) * (3 * J + 1) * (⌈C_n * β⌉₊ + 9)) + 1 : ℕ) : ℝ) ^ 4 *
            Real.exp (-(c_gain * β / 4)) ≤ 1 / 16)
        (X : rangeTangent L) (e' : Link4D Nc)
        (_hfar : (D₀ + 2) * (3 * J + 1) * (⌈C_n * β⌉₊ + 9) < siteInfDist z₀ e'.1),
        |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
            ((z₀, μ) : Link4D Nc) e'| ≤
          4 * (a_ker * β) ^ 2 * entrySum (X.1 * 1) ^ 2 * (1 / 2 : ℝ) ^ J := by
  obtain ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, hrsf_pos, _, _, _,
      hD₀_pos, hcg_pos, _, hβc_1, hprod⟩ :=
    hessKernel_strideGroups_productDecay L ha_pos ha_max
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
  refine ⟨D₀, C_n, c_gain, max β_c 1, hD₀_pos, hCn_pos, hcg_pos, le_max_right _ _, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ β hβ J hcap X e' hfar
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
  have hdec := hprod hNf z₀ μ n (idx := idx) h0 hstep J (g := ((2 * R + 1 : ℕ) : ℝ) ^ 4)
    hg₀ hg (nestedBallAnnulusLinkSlice4D hNf z₀ n idx (3 * J)) (fun e he ↦ he) hβ_c X
    (δ_max := 1 / 16) (by norm_num) hδ_le (lt_of_le_of_lt hcap (by norm_num)) e' he'_off hne
  have hE_nn : 0 ≤ entrySum (X.1 * 1) := (abs_nonneg _).trans (abs_trPair_le L (X.1 * 1) 1)
  have hB_nn : 0 ≤ |a_ker * β| * entrySum (X.1 * 1) := mul_nonneg (abs_nonneg _) hE_nn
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
  calc |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
          ((z₀, μ) : Link4D Nc) e'|
      ≤ 2 * (2 * (|a_ker * β| * entrySum (X.1 * 1)) *
          (Real.exp (2 * (1 / 16 : ℝ)) - 1 +
            2 * (((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_gain * β / 4)))) ^ J) *
          (|a_ker * β| * entrySum (X.1 * 1)) := hdec
    _ ≤ 2 * (2 * (|a_ker * β| * entrySum (X.1 * 1)) * (1 / 2 : ℝ) ^ J) *
          (|a_ker * β| * entrySum (X.1 * 1)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hB_nn))
            (by norm_num)) hB_nn
    _ = 4 * |a_ker * β| ^ 2 * entrySum (X.1 * 1) ^ 2 * (1 / 2 : ℝ) ^ J := by ring
    _ = 4 * (a_ker * β) ^ 2 * entrySum (X.1 * 1) ^ 2 * (1 / 2 : ℝ) ^ J := by rw [hsq]

end

end Aperanton.HessianKernelEntriesHalvePerStrideUpToAnExponentialRadius4D
