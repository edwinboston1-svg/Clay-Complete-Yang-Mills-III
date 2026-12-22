/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D

/-!
# Relative mixing under interior changes of the Wilson block

Integrate over the annulus before charging failures of its cutoff.
An arbitrary nonnegative insertion in the central ball then pays
in proportion to its own integral. The first comparison changes the
cost of subsequent contractions from a supremum to an expectation.

At a fixed retained field V, changing the observations in a ball
multiplies the density by a positive function of the interior fine
links. Apply the relative comparison to this likelihood ratio. No
condition is imposed on the replacement field in the ball.

For SU(2), integrate the squared change under the actual retained
Wilson measure. The main term costs the original second moment of
the exterior observable, and the exceptional term can be given any
fixed exponential rate at large coupling. The estimates use the
separation and size conditions in wilson_erase.
-/

set_option autoImplicit false

namespace Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D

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
open Aperanton.HessianKernelEntriesAtEveryCleanCoarseFieldHalvePerStride4D

open Aperanton.SeparatedWilsonInsertionsAcrossSelectedAnnuli4D
open private choose_shield_radii_oswp3 from
  Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

open Aperanton.CovarianceThroughTheSecondMomentOfTheSliceMeanAndFarHessianKernelEntries4D
open Aperanton.HessianKernelEntriesHalvePerStrideUpToAnExponentialRadius4D
open private exp_eighth_le_hkh annulusShellDim4D_le_ball_hkh sqrt_pow_hkh from
  Aperanton.HessianKernelEntriesHalvePerStrideUpToAnExponentialRadius4D

noncomputable section

section Block

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
  {s : G → ℝ} {a β : ℝ} {V : Link4D Nc → G}
  {F H : (Link4D Nf → G) → ℝ} {X Y : ℝ}

local notation "Ω" => Link4D Nf → G
local notation "P" => stepSetCondExpect G s a β

/-! ## Passing an interval through a larger slice -/

/-- The factor outside the slice is allowed to have arbitrarily small mean. -/
theorem weighted_enclosure (hs : Continuous s)
    (S T : Link4D Nf → Prop) [DecidablePred S] [DecidablePred T]
    (hst : ∀ e, S e → T e) (hf : Measurable F) (hx : ∀ U, |F U| ≤ X)
    (hh : Measurable H) (hy : ∀ U, |H U| ≤ Y) (hp : ∀ U, 0 ≤ H U)
    (ho : ∀ U (u : Subtype S → G), H (patchLinks S u U) = H U)
    {l r : ℝ} (he : ∀ U, l ≤ P S F V U ∧ P S F V U ≤ r) (U : Ω) :
    l * P T H V U ≤ P T (fun W ↦ F W * H W) V U ∧
      P T (fun W ↦ F W * H W) V U ≤ r * P T H V U := by
  have hn : 0 ≤ Y := (abs_nonneg _).trans (hy U)
  have hf' := measurable_stepSetCondExpect G hs a β S hf V
  have hx' := abs_stepSetCondExpect_le G hs a β S hf hx V
  have hb (W : Ω) : |F W * H W| ≤ X * Y := by
    rw [abs_mul]
    exact mul_le_mul (hx W) (hy W) (abs_nonneg _) ((abs_nonneg _).trans (hx W))
  have hb' (W : Ω) : |H W * P S F V W| ≤ Y * X := by
    rw [abs_mul]
    exact mul_le_mul (hy W) (hx' W) (abs_nonneg _) hn
  have hc (c : ℝ) (W : Ω) : |c * H W| ≤ |c| * Y := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hy W) (abs_nonneg _)
  have hq : P T (fun W ↦ F W * H W) V U = P T (fun W ↦ H W * P S F V W) V U := by
    rw [← stepSetCondExpect_tower G hs a β S T hst (f := fun W ↦ F W * H W)
      (hf.mul hh) hb V U]
    exact congrArg (fun f ↦ P T f V U) (funext fun W ↦
      stepSetCondExpect_pull_out_off_set G s a β S F H V W (ho W))
  rw [hq, ← stepSetCondExpect_const_mul G s a β T l,
    ← stepSetCondExpect_const_mul G s a β T r]
  constructor
  · refine stepSetCondExpect_mono G hs a β T (hh.const_mul l) (hh.mul hf') (hc l) hb' ?_ V U
    intro W
    rw [mul_comm l]
    exact mul_le_mul_of_nonneg_left (he W).1 (hp W)
  · refine stepSetCondExpect_mono G hs a β T (hh.mul hf') (hh.const_mul r) hb' (hc r) ?_ V U
    intro W
    rw [mul_comm r]
    exact mul_le_mul_of_nonneg_left (he W).2 (hp W)

theorem larger_enclosure (hs : Continuous s)
    (S T : Link4D Nf → Prop) [DecidablePred S] [DecidablePred T]
    (hst : ∀ e, S e → T e) (hf : Measurable F) (hx : ∀ U, |F U| ≤ X)
    {l r : ℝ} (he : ∀ U, l ≤ P S F V U ∧ P S F V U ≤ r) (U : Ω) :
    l ≤ P T F V U ∧ P T F V U ≤ r := by
  simpa only [mul_one, stepSetCondExpect_const G hs] using
    weighted_enclosure hs S T hst hf hx (H := fun _ ↦ 1) measurable_const
      (fun _ ↦ le_refl |(1 : ℝ)|) (fun _ ↦ zero_le_one) (fun _ _ ↦ rfl) he U

/-- The probability of losing the cutoff is small even after insertion
of an arbitrary nonnegative observable on the inside. This gives an
estimate proportional to its mean, independent of its maximum. -/
theorem first_comparison (hs : Continuous s)
    (S T : Link4D Nf → Prop) [DecidablePred S] [DecidablePred T]
    (hst : ∀ e, S e → T e) (hf : Measurable F) (hx : ∀ U, |F U| ≤ X)
    (hn : ∀ U, 0 ≤ F U) (ho : ∀ U (u : Subtype S → G), F (patchLinks S u U) = F U)
    (hh : Measurable H) (hy : ∀ U, 0 ≤ H U ∧ H U ≤ 1)
    (hp : ∀ U, P S (fun W ↦ 1 - H W) V U ≤ 1 / 16)
    {μ δ : ℝ} (hm : 0 ≤ μ) (hd : δ ≤ 1 / 16)
    (hr : ∀ U, Real.exp (-δ) * μ * P T H V U ≤ P T (fun W ↦ F W * H W) V U ∧
      P T (fun W ↦ F W * H W) V U ≤ Real.exp δ * μ * P T H V U)
    (U U₀ : Ω) : P T F V U ≤ 4 * P T F V U₀ := by
  have hb (W : Ω) : |H W| ≤ 1 := (abs_of_nonneg (hy W).1).le.trans (hy W).2
  have he (W : Ω) : 15 / 16 ≤ P S H V W ∧ P S H V W ≤ 1 := by
    have h := hp W
    rw [stepSetCondExpect_sub G hs a β S measurable_const hh
      (fun _ ↦ le_refl |(1 : ℝ)|) hb, stepSetCondExpect_const G hs] at h
    exact ⟨by linarith only [h],
      (le_abs_self _).trans (abs_stepSetCondExpect_le G hs a β S hh hb V W)⟩
  have hχ := larger_enclosure hs S T hst hh hb he
  have hfχ := weighted_enclosure hs S T hst hh hb hf hx hn ho he
  have hu := (hfχ U).1
  have hl := (hfχ U₀).2
  have ht : (fun W ↦ H W * F W) = fun W ↦ F W * H W := funext fun _ ↦ mul_comm _ _
  rw [ht] at hu
  rw [ht,one_mul] at hl
  have h₁ : 15 / 16 * P T F V U ≤ Real.exp δ * μ :=
    (hu.trans (hr U).2).trans ((mul_le_of_le_one_right (by positivity) (hχ U).2))
  have h₂ : Real.exp (-δ) * μ * (15 / 16) ≤ P T F V U₀ :=
    (mul_le_mul_of_nonneg_left (hχ U₀).1 (by positivity)).trans ((hr U₀).1.trans hl)
  have h₃ : Real.exp δ * μ ≤ 2 * (Real.exp (-δ) * μ) := by
    have h₄ : Real.exp (2 * δ) ≤ 2 :=
      (Real.exp_le_exp.mpr (show 2 * δ ≤ 2 * (1 / 16) by linarith only [hd])).trans
        (by linarith only [exp_eighth_le_hkh])
    rw [show Real.exp δ = Real.exp (2 * δ) * Real.exp (-δ) by
      rw [← Real.exp_add]; congr 1; ring, mul_assoc]
    exact mul_le_mul_of_nonneg_right h₄ (by positivity)
  linarith only [h₁,h₂,h₃,stepSetCondExpect_nonneg G hs a β T hf hx hn V U₀]

omit [T2Space G] [SecondCountableTopology G] in
/-- The support of the rough-event estimate leaves the entire inner
tree-gauge region fixed, even for non-product interior observables. -/
theorem patch_away {z : Site4D Nc} {n D : ℕ} {idx : ℕ → ℕ}
    (h : ∀ μ, Nf μ = 2 * Nc μ) (hg : idx 0 + (D + 2) ≤ idx 1)
    (hi : ReadsTreeGaugeOn h (nestedBallAnnulusBlockRegion4D z n idx 2) F) :
    let Λ := regCollarBlocks Nc D (regCollarBlocks Nc 3 (strideShellGroup4D z n (idx 1)))
    ∀ (U : Ω) (u : Subtype (regNonTreeLinkSet h Λ) → G),
      F (patchLinks (regNonTreeLinkSet h Λ) u U) = F U := by
  intro Λ U u
  apply hi
  intro w hw
  apply treeGaugeFixedNonTree_patchLinks_of_notMem G h Λ u U
  intro hx
  obtain ⟨_,y,hy,hwy⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,x,hx,hyx⟩ := Finset.mem_filter.mp hy
  have hb : idx 1 * (n + 9) ≤ siteInfDist z x := (Finset.mem_filter.mp hx).2.1
  have ht : siteInfDist z (fineBlock4D h w.1.1) ≤ idx 0 * (n + 9) + n + 3 :=
    (Finset.mem_filter.mp hw).2
  have hu := Nat.mul_le_mul_right (n + 9) hg
  rw [Nat.add_mul] at hu
  have hv : D + n + 7 ≤ (D + 2) * (n + 9) := by nlinarith
  have h₁ := siteInfDist_triangle z (fineBlock4D h w.1.1) y
  have h₂ := siteInfDist_triangle z y x
  omega

variable {L : IsCompactConnectedSimpleLieGroup G}
  {hNf : ∀ i, Nf i = 2 * Nc i} {z : Site4D Nc} {I R J : ℕ}

/-! ## One annulus at a prescribed width -/

/-- The exponent in the two-sided estimate, before any insertion is chosen. -/
theorem exponent_bound (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker r_sf : ℝ} (ha_pos : 0 < a_ker) (hrsf_pos : 0 < r_sf) :
    ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ r < 1 ∧
    ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
      (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z₀ : Site4D Nc) {β : ℝ}, 0 < β →
      ∀ (i n R : ℕ), i * (n + 9) + (n + 1) ≤ R →
      let r_in := i * (n + 9)
      let D_k := annulusShellDim4D L hNf z₀ r_in (n + 1)
      let κ_m := kappaStapledChart L a_ker β
      let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
      let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
        480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
      2 * (chainSlopeConst κ_m ℓ_c lam_k n * (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf))) ≤
        A * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * r ^ n := by
  obtain ⟨hq_nn, hq_lt1, hq_le⟩ := annulusCleanContractionRatio_beta_independent L ha_pos
  let r : ℝ := max (Real.sqrt (annulusCleanContractionRatio L a_ker)) (1 / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr_lt1 : r < 1 :=
    max_lt ((Real.sqrt_lt_sqrt hq_nn hq_lt1).trans_eq Real.sqrt_one) (by norm_num)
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
  refine ⟨A₀,r,hA₀_pos,hr_pos,hr_lt1,?_⟩
  intro Nc Nf _ _ hNf z₀ β hβ_pos i n R hr_in_le r_in D_k κ_m ℓ_c lam_k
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
  refine h123.trans_eq ?_
  rw [hA₀_def]
  ring

/-- Within the first three selected groups, the conditional mean
of every nonnegative insertion stays within a factor four of its
value at every other exterior. -/
theorem first_groups (L : IsCompactConnectedSimpleLieGroup G)
    (ha : 0 < a) (ha' : a ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D : ℕ) (A r c τ b : ℝ),
      0 < D ∧ 0 < A ∧ 0 < r ∧ r < 1 ∧ 0 < c ∧ 0 < τ ∧ 1 ≤ b ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [∀ i, NeZero (Nf i)]
        (h : ∀ i, Nf i = 2 * Nc i) (z : Site4D Nc) {β : ℝ}, b ≤ β →
        ∀ (n R : ℕ) (idx : ℕ → ℕ), D + 2 ≤ idx 0 →
        (∀ i, idx i + (D + 2) ≤ idx (i + 1)) → idx 1 * (n + 9) + n + 4 ≤ R →
        ((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c * β / 4)) ≤ 1 / 16 →
        A * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * r ^ n ≤ 1 / 16 →
        ∀ V : Link4D Nc → G,
        (∀ p : Plaquette4D Nc, p.1 ∈ collar z n D (idx 1) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D V p) ≤ τ) →
        ∀ (F : (Link4D Nf → G) → ℝ) {X : ℝ}, Measurable F → (∀ U, |F U| ≤ X) →
        (∀ U, 0 ≤ F U) → ReadsTreeGaugeOn h (nestedBallAnnulusBlockRegion4D z n idx 2) F →
        let S := nestedBallAnnulusLinkSlice4D h z n idx 4
        ∀ U U₀, stepSetCondExpect G L.carrier.wilsonPlaq (a * β) β S F V U ≤
          4 * stepSetCondExpect G L.carrier.wilsonPlaq (a * β) β S F V U₀ := by
  obtain ⟨_,_,sf,pl,al,hf,_,ht,hpl,hal,_,_,_,_,_,hratio⟩ :=
    choose_shield_radii_oswp3 L ha
  obtain ⟨D,c,τ,b,hD,hc,hτ,hb,hcut⟩ := annular_cost L ha ha' hf ht hpl hal
  obtain ⟨A,r,hA,hr,hr',hexp⟩ := exponent_bound L ha hf
  refine ⟨D,A,r,c,τ,b,hD,hA,hr,hr',hc,hτ,hb,?_⟩
  intro Nc Nf _ _ h z β hβ n R idx h₀ hs hR hcap hsmall V hV F X hm hx hn hi S U U₀
  have hp : 0 < β := zero_lt_one.trans_le (hb.trans hβ)
  let Λ := regCollarBlocks Nc D (regCollarBlocks Nc 3 (strideShellGroup4D z n (idx 1)))
  let T := regNonTreeLinkSet h Λ
  have hsub : ∀ e, T e → S e := fun _ he ↦
    ⟨he.1,regCollarD0_group_subset_nestedRegion z n 2 (hs 1) he.2⟩
  have hinc : ∀ i, idx i < idx (i + 1) := fun i ↦ by have := hs i; omega
  obtain ⟨hχ,hχr,_,_,μ,hμ,hrat⟩ := hratio h z n (idx := idx)
    (by omega) hinc 1 V F S ha' hp.le hm hx hn (fun h ↦ hi _ _ h)
    (nestedBallAnnulusLinkSlice4D_mono h z n (by omega) hinc 3)
  have hd := (hexp h z hp (idx 1) n R (by omega)).trans hsmall
  refine first_comparison L.carrier.continuous_wilsonPlaq T S hsub hm hx hn
    (patch_away h (hs 0) hi) hχ hχr ?_ hμ hd hrat U U₀
  intro W
  exact (hcut h z n (idx 1) T (fun _ ht' he ↦ ⟨ht',he⟩)
    V hτ.le le_rfl hV hβ W).trans ((mul_le_mul_of_nonneg_right
      (card_regCollar3_strideGroup_le z n _ R hR) (Real.exp_pos _).le).trans hcap)

/-! ## Amplification of the relative comparison -/

/-- Compare the mean at a slice with that at any larger slice. -/
def Relative (L : IsCompactConnectedSimpleLieGroup G) (a β : ℝ)
    (h : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z : Site4D Nc) (I R J : ℕ)
    (V : Link4D Nc → G) : Prop :=
  ∀ (S T : Link4D Nf → Prop) [DecidablePred S] [DecidablePred T],
    (∀ e, regNonTreeLinkSet h (concentricBlockBall4D z R) e → S e) →
    (∀ e, S e → T e) →
    ∀ (F : (Link4D Nf → G) → ℝ) {X : ℝ}, Measurable F → (∀ U, |F U| ≤ X) →
      (∀ U, 0 ≤ F U) → ReadsTreeGaugeOn h (concentricBlockBall4D z (I + 3)) F →
      ∀ U U₀,
        |stepSetCondExpect G L.carrier.wilsonPlaq (a * β) β S F V U -
          stepSetCondExpect G L.carrier.wilsonPlaq (a * β) β T F V U₀| ≤
        8 * (1 / 2 : ℝ) ^ J * stepSetCondExpect G L.carrier.wilsonPlaq (a * β) β T F V U₀

theorem amplify {m : ℕ} (hm : m ≤ R) (hi : I ≤ m)
    (hp : Pin L a β hNf z m R J V)
    (hc : ∀ (F : Ω → ℝ) {X : ℝ}, Measurable F → (∀ U, |F U| ≤ X) →
      (∀ U, 0 ≤ F U) → ReadsTreeGaugeOn hNf (concentricBlockBall4D z (I + 3)) F →
      let A := regNonTreeLinkSet hNf (concentricBlockBall4D z m)
      ∀ U U₀, stepSetCondExpect G L.carrier.wilsonPlaq (a * β) β A F V U ≤
        4 * stepSetCondExpect G L.carrier.wilsonPlaq (a * β) β A F V U₀) :
    Relative L a β hNf z I R J V := by
  intro S T _ _ hS hst F X hf hx hn hr U U₀
  let A := regNonTreeLinkSet hNf (concentricBlockBall4D z m)
  let s₀ := L.carrier.wilsonPlaq
  have hs := L.carrier.continuous_wilsonPlaq
  let B := stepSetCondExpect G s₀ (a * β) β A F V
  let M := stepSetCondExpect G s₀ (a * β) β T F V U₀
  have has : ∀ e, A e → S e := fun e he ↦ hS e
    ⟨he.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he.2).2.trans hm⟩⟩
  have hat : ∀ e, A e → T e := fun e he ↦ hst _ (has e he)
  have hB : ∀ W, |B W| ≤ 4 * M := by
    intro W
    have hn' : 0 ≤ B W := stepSetCondExpect_nonneg G hs (a * β) β A hf hx hn V W
    rw [abs_of_nonneg hn']
    have hu (Y : Ω) : B W ≤ 4 * B Y := hc F hf hx hn hr W Y
    have h := stepSetCondExpect_mono G hs (a * β) β T
      (h₁ := fun _ ↦ B W) measurable_const
      ((measurable_stepSetCondExpect G hs (a * β) β A hf V).const_mul 4)
      (fun _ ↦ le_refl |B W|) (B₂ := |(4 : ℝ)| * X)
      (fun Y ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_stepSetCondExpect_le G hs _ _ A hf hx V Y)
          (abs_nonneg _)) hu V U₀
    rw [stepSetCondExpect_const G hs,stepSetCondExpect_const_mul,
      stepSetCondExpect_tower G hs _ _ _ _ hat hf hx] at h
    exact h
  have hBr : ReadsTreeGaugeOn hNf (concentricBlockBall4D z (m + 3)) B := by
    refine readsTreeGaugeOn_stepSetCondExpect_regNonTree G hNf hs
      L.carrier.wilsonPlaq_conj (a * β) β (concentricBlockBall4D z m) _ ?_ ?_ V
    · intro w hw
      obtain ⟨_,t,ht,hw'⟩ := Finset.mem_filter.mp hw
      have ht' : siteInfDist z t ≤ m := (Finset.mem_filter.mp ht).2
      have htw : siteInfDist t w ≤ 2 := by rwa [siteInfDist_symm]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (siteInfDist_triangle z t w).trans (by omega)⟩
    · exact hr.mono fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hw).2.trans (Nat.add_le_add_right hi 3)⟩
  have heq (W : Ω) : stepSetCondExpect G s₀ (a * β) β S B V W =
      stepSetCondExpect G s₀ (a * β) β S F V W :=
    stepSetCondExpect_tower G hs _ _ A S has hf hx V W
  have he (W : Ω) :
      |stepSetCondExpect G s₀ (a * β) β S F V U -
        stepSetCondExpect G s₀ (a * β) β S F V W| ≤ 8 * (1 / 2 : ℝ) ^ J * M := by
    rw [← heq,← heq]
    exact (hp S hS B (measurable_stepSetCondExpect G hs _ _ A hf V)
      hB hBr U W).trans_eq (by ring)
  let x := stepSetCondExpect G s₀ (a * β) β S F V U
  let d := 8 * (1 / 2 : ℝ) ^ J * M
  have hlow (W : Ω) : x - d ≤ stepSetCondExpect G s₀ (a * β) β S F V W ∧
      stepSetCondExpect G s₀ (a * β) β S F V W ≤ x + d := by
    have h := abs_le.mp (he W)
    exact ⟨sub_le_comm.mp h.2,by dsimp only [x,d]; linarith only [h.1]⟩
  have ht : x - d ≤ M ∧ M ≤ x + d := larger_enclosure hs S T hst hf hx hlow U₀
  change |x - M| ≤ d
  rw [abs_le]
  constructor <;> linarith only [ht.1,ht.2]

theorem collar_inclusion {D D' n i : ℕ} (hd : D ≤ D') :
    collar z n D i ⊆ collar z n D' i := by
  intro w hw
  obtain ⟨h,t,ht,hh⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨h,t,ht,hh.trans (Nat.add_le_add_right hd _)⟩

/-- The same collar tests as for bounded oscillations, reserving
the first three groups to remove the supremum norm. -/
theorem relative_selection (L : IsCompactConnectedSimpleLieGroup G)
    (ha : 0 < a) (ha' : a ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D : ℕ) (A r c τ b : ℝ),
      0 < D ∧ 0 < A ∧ 0 < r ∧ r < 1 ∧ 0 < c ∧ 0 < τ ∧ 1 ≤ b ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [∀ i, NeZero (Nf i)]
        (h : ∀ i, Nf i = 2 * Nc i) (z : Site4D Nc) {β : ℝ}, b ≤ β →
        ∀ (n R J : ℕ) (idx : ℕ → ℕ), D + 2 ≤ idx 0 →
        (∀ i, idx i + (D + 2) ≤ idx (i + 1)) →
        (∀ i < 3 * (J + 1) + 1, idx i * (n + 9) + n + 4 ≤ R) →
        ((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c * β / 4)) ≤ 1 / 16 →
        A * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * r ^ n ≤ 1 / 16 →
        ∀ V : Link4D Nc → G, (∀ i < 3 * (J + 1) + 1, ∀ p : Plaquette4D Nc,
          p.1 ∈ collar z n D (idx i) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D V p) ≤ τ) →
        ∀ I : ℕ, I ≤ idx 0 * (n + 9) + n → Relative L a β h z I R J V := by
  obtain ⟨D₁,A₁,r₁,c₁,t₁,b₁,hD₁,hA₁,hr₁,hr₁',hc₁,ht₁,hb₁,hfirst⟩ := first_groups L ha ha'
  obtain ⟨D₂,A₂,r₂,c₂,t₂,b₂,hD₂,hA₂,hr₂,hr₂',hc₂,ht₂,hb₂,hrest⟩ :=
    decay_by_selection L ha ha'
  let D := max D₁ D₂
  let A := max A₁ A₂
  let r := max r₁ r₂
  let c := min c₁ c₂
  let t := min t₁ t₂
  refine ⟨D,A,r,c,t,max b₁ b₂,hD₁.trans_le (le_max_left _ _),hA₁.trans_le (le_max_left _ _),
    hr₁.trans_le (le_max_left _ _),max_lt hr₁' hr₂',lt_min hc₁ hc₂,lt_min ht₁ ht₂,
    hb₁.trans (le_max_left _ _),?_⟩
  intro Nc Nf _ _ h z β hb n R J idx h₀ hs hR hcap hsmall V hV I hI
  have hd₁ : D₁ ≤ D := le_max_left _ _
  have hd₂ : D₂ ≤ D := le_max_right _ _
  have hb' := max_le_iff.mp hb
  have hβ := zero_lt_one.trans_le (hb₁.trans hb'.1)
  have hA : 0 < A := hA₁.trans_le (le_max_left _ _)
  have he {c' : ℝ} (hcc : c ≤ c') :
      ((2 * R + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(c' * β / 4)) ≤ 1 / 16 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by positivity)) hcap
    linarith only [mul_le_mul_of_nonneg_right hcc hβ.le]
  have hw {A' r' : ℝ} (haa : A' ≤ A) (hrr : r' ≤ r) (hp : 0 < r') :
      A' * β * ((2 * R + 1 : ℕ) : ℝ) ^ 4 * r' ^ n ≤ 1 / 16 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haa hβ.le)
      (by positivity)) (pow_le_pow_left₀ hp.le hrr _) (by positivity) (by positivity)).trans hsmall
  have hinc : Monotone idx := monotone_nat_of_le_succ fun i ↦ by have := hs i; omega
  let m := idx 2 * (n + 9) + n + 3
  have hm : m ≤ R := by have := hR 2 (by omega); unfold m; omega
  have hi : I ≤ m := by
    have := Nat.mul_le_mul_right (n + 9) (hinc (show 0 ≤ 2 by decide))
    unfold m
    omega
  have hm' : m ≤ idx 3 * (n + 9) + n := by
    have hg := Nat.mul_le_mul_right (n + 9) (hs 2)
    rw [Nat.add_mul,show (2 + 1 : ℕ) = 3 by decide] at hg
    have hp : 3 ≤ (D + 2) * (n + 9) := by nlinarith
    unfold m
    omega
  refine amplify hm hi ?_ ?_
  · refine hrest h z hb'.2 n R J (fun i ↦ idx (i + 3))
      ((Nat.add_le_add_right hd₂ 2).trans (h₀.trans (hinc (by decide))))
      (fun i ↦ ?_) (fun i hi' ↦ hR (i + 3) (by omega)) (he (min_le_right _ _))
      (hw (le_max_right _ _) (le_max_right _ _) hr₂) V
      (fun i hi' p hh ↦ (hV (i + 3) (by omega) p (collar_inclusion hd₂ hh)).trans
        (min_le_right _ _)) m hm'
    exact (Nat.add_le_add_left (Nat.add_le_add_right hd₂ 2) _).trans (hs (i + 3))
  intro F X hf hx hn hr S U U₀
  refine hfirst h z hb'.1 n R idx (by omega)
    (fun i ↦ (Nat.add_le_add_left (Nat.add_le_add_right hd₁ 2) _).trans (hs i))
    (hR 1 (by omega)) (he (min_le_left _ _)) (hw (le_max_left _ _) (le_max_left _ _) hr₁)
    V (fun p hh ↦ (hV 1 (by omega) p (collar_inclusion hd₁ hh)).trans (min_le_left _ _))
    F hf hx hn (hr.mono ?_) U U₀
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.mem_filter.mp hw).2.trans (Nat.add_le_add_right hI 3)⟩

/-! ## Interior changes of density -/

open Aperanton.OneRungCentredReductionAndRoughStepOnLattice4D

/-- An L¹ estimate on the covariance at fixed retained links. The
interior insertion can be any bounded nonnegative likelihood ratio. -/
theorem Relative.product_bound (hp : Relative L a β hNf z I R J V)
    (S T : Link4D Nf → Prop) [DecidablePred S] [DecidablePred T]
    (hS : ∀ e, regNonTreeLinkSet hNf (concentricBlockBall4D z R) e → S e)
    (hst : ∀ e, S e → T e)
    (hf : Measurable F) (hx : ∀ U, |F U| ≤ X) (hn : ∀ U, 0 ≤ F U)
    (hi : ReadsTreeGaugeOn hNf (concentricBlockBall4D z (I + 3)) F)
    (hh : Measurable H) (hy : ∀ U, |H U| ≤ Y)
    (ho : ∀ U (u : Subtype S → G), H (patchLinks S u U) = H U) (U : Ω) :
    let Q := fun f ↦ stepSetCondExpect G L.carrier.wilsonPlaq (a * β) β T f V U
    |Q (fun W ↦ F W * H W) - Q F * Q H| ≤
      8 * (1 / 2 : ℝ) ^ J * Q F * Q (fun W ↦ |H W|) := by
  intro Q
  let B := stepSetCondExpect G L.carrier.wilsonPlaq (a * β) β S F V
  let d := 8 * (1 / 2 : ℝ) ^ J * Q F
  have hs := L.carrier.continuous_wilsonPlaq
  have hb : Measurable B := measurable_stepSetCondExpect G hs _ _ S hf V
  have hb' : ∀ W, |B W| ≤ X := abs_stepSetCondExpect_le G hs _ _ S hf hx V
  have he : Q (fun W ↦ F W * H W) - Q F * Q H =
      Q (fun W ↦ (B W - Q F) * H W) := by
    have heq : Q B = Q F := stepSetCondExpect_tower G hs _ _ S T hst hf hx V U
    have h₁ : Q (fun W ↦ F W * H W) - Q F * Q H =
        Q (fun W ↦ B W * H W) - Q B * Q H :=
      stepSetCondExpect_cov_eq_cov_sliceMean G hs _ _ S T hst hf hh hx hy V ho U
    rw [h₁,heq]
    simpa only [sub_zero,zero_mul,mul_zero,add_zero] using
      (stepSetCondExpect_mul_sub_const G hs (a * β) β T hb hh hb' hy (Q F) 0 V U).symm
  rw [he]
  have h₁ (W : Ω) : |(B W - Q F) * H W| ≤ (X + |Q F|) * Y := by
    rw [abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hb' W) le_rfl)) (hy W)
      (abs_nonneg _) (add_nonneg ((abs_nonneg _).trans (hb' W)) (abs_nonneg _))
  have h₂ (W : Ω) : |d * (|H W|)| ≤ |d| * Y := by
    rw [abs_mul,abs_abs]
    exact mul_le_mul_of_nonneg_left (hy W) (abs_nonneg _)
  have h₃ (W : Ω) : |(B W - Q F) * H W| ≤ d * |H W| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hp S T hS hst F hf hx hn hi W U) (abs_nonneg _)
  refine le_trans (b := Q (fun W ↦ d * |H W|)) ?_
    (stepSetCondExpect_const_mul G _ _ _ T d (fun W ↦ |H W|) V U).le
  exact abs_stepSetCondExpect_le_of_abs_le G hs _ _ T
    ((hb.sub measurable_const).mul hh) (hh.abs.const_mul d) h₁ h₂ h₃ V U

theorem Relative.tilt (hp : Relative L a β hNf z I R J V)
    (S T : Link4D Nf → Prop) [DecidablePred S] [DecidablePred T]
    (hS : ∀ e, regNonTreeLinkSet hNf (concentricBlockBall4D z R) e → S e)
    (hst : ∀ e, S e → T e)
    (hf : Measurable F) (hx : ∀ U, |F U| ≤ X) (hn : ∀ U, 0 ≤ F U)
    (hi : ReadsTreeGaugeOn hNf (concentricBlockBall4D z (I + 3)) F)
    (hh : Measurable H) (hy : ∀ U, |H U| ≤ Y)
    (ho : ∀ U (u : Subtype S → G), H (patchLinks S u U) = H U) (U : Ω) :
    let Q := fun f ↦ stepSetCondExpect G L.carrier.wilsonPlaq (a * β) β T f V U
    0 < Q F → |Q (fun W ↦ F W * H W) / Q F - Q H| ≤
      8 * (1 / 2 : ℝ) ^ J * Q (fun W ↦ |H W|) := by
  intro Q h
  rw [div_sub' h.ne',abs_div,abs_of_pos h,div_le_iff₀ h]
  have ht : |Q (fun W ↦ F W * H W) - Q F * Q H| ≤
      8 * (1 / 2 : ℝ) ^ J * Q F * Q (fun W ↦ |H W|) :=
    hp.product_bound S T hS hst hf hx hn hi hh hy ho U
  rw [mul_right_comm] at ht
  simpa only [mul_comm (Q H) (Q F)] using ht

end Block

/-! ## Replacing the entire interior of the retained field -/

open Aperanton.RightMoveInTheBlockTreeGaugeAndPlaquetteFirstDifferenceFromTheCurl4D

section Density

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
  {s : G → ℝ} {a : ℝ} {V V' : Link4D Nc → G}

/-- Ratio of the two normalized observation densities on the original fine links. -/
def likelihood (s : G → ℝ) (a : ℝ) (V V' : Link4D Nc → G) (U : Link4D Nf → G) :=
  stapledBlockKer G s a U V' / stapledBlockKer G s a U V

omit [∀ μ, NeZero (Nf μ)] in
theorem likelihood_pos (hs : Continuous s) (a : ℝ) (V V' : Link4D Nc → G)
    (U : Link4D Nf → G) : 0 < likelihood s a V V' U :=
  div_pos (stapledBlockKer_pos G hs a U V') (stapledBlockKer_pos G hs a U V)

theorem likelihood_continuous [T2Space G] [SecondCountableTopology G]
    (hs : Continuous s) (a : ℝ) (V V' : Link4D Nc → G) :
    Continuous (likelihood (Nf := Nf) s a V V') :=
  (continuous_stapledBlockKer_left G hs a V').div
    (continuous_stapledBlockKer_left G hs a V) fun U ↦ (stapledBlockKer_pos G hs a U V).ne'

theorem likelihood_reads (h : ∀ i, Nf i = 2 * Nc i)
    (hs : Continuous s) (a : ℝ) {z : Site4D Nc} {I : ℕ}
    (ha : ∀ e, I + 2 < siteInfDist z e.1 → V' e = V e) :
    ReadsTreeGaugeOn h (concentricBlockBall4D z (I + 3)) (likelihood s a V V') := by
  intro U W hu
  unfold likelihood stapledBlockKer
  rw [← Finset.prod_div_distrib,← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  by_cases he : I + 2 < siteInfDist z e.1
  · rw [ha e he,div_self (stapledLinkKer_pos G hs _ _ _ _).ne',
      div_self (stapledLinkKer_pos G hs _ _ _ _).ne']
  have hag (f : Link4D Nf)
      (hf : fineBlock4D h f.1 = e.1 ∨ fineBlock4D h f.1 = shiftSite4D e.1 e.2) :
      treeGaugeConfig h U f = treeGaugeConfig h W f := by
    by_cases ht : f ∈ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [treeGaugeConfig_eq_one_of_mem_treeLinkFinset h U f ht,
        treeGaugeConfig_eq_one_of_mem_treeLinkFinset h W f ht]
    refine hu ⟨f,ht⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
    change siteInfDist z (fineBlock4D h f.1) ≤ I + 3
    rcases hf with h₁|h₁
    · rw [h₁]
      omega
    rw [h₁]
    exact (siteInfDist_triangle _ e.1 _).trans
      (by have := siteInfDist_shiftSite4D_le_one e.1 e.2; omega)
  have hi (v) : stapledLinkAct s a U e v = stapledLinkAct s a W e v := by
    rw [← stapledLinkAct_treeGaugeConfig h s a U,
      ← stapledLinkAct_treeGaugeConfig h s a W]
    exact stapledLinkAct_congr_of_twoBlocks h s a e hag v
  have hnorm : stapledLinkNorm G s a U e = stapledLinkNorm G s a W e := by
    unfold stapledLinkNorm
    simp_rw [hi]
  unfold stapledLinkKer
  rw [hi,hi,hnorm]

end Density

open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D

local notation "G₂" => SU2Group
local notation "L₂" => su2IsCompactConnectedSimpleLieGroup

section Replacement

variable {N M : Fin 4 → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (M i)]
  {a β : ℝ} {V V' : Link4D M → G₂}
  {h : ∀ i, N i = 2 * M i} {z : Site4D M} {I R J : ℕ}
  {H : (Link4D N → G₂) → ℝ} {Y : ℝ}

local notation "Ω" => Link4D N → G₂

theorem likelihood_insert (a β : ℝ) (V V' : Link4D M → G₂) (H : Ω → ℝ) :
    pickup a β (fun W ↦ likelihood chi (a * β) V V' W * H W) V =
      stepStapledWeight G₂ chi (a * β) (fun U ↦ wilsonBoltzmann4D chi β U * H U) V' /
        retainedWeight a β N V := by
  rw [pickup_eq]
  unfold stepStapledWeight
  refine congrArg (· / _) (integral_congr_ae (Eventually.of_forall fun U ↦ ?_))
  dsimp only [likelihood]
  have hne := (stapledBlockKer_pos G₂ (continuous_charPlaq G₂ su2FundRep) (a * β) U V).ne'
  field_simp

theorem likelihood_mass (a β : ℝ) (V V' : Link4D M → G₂) :
    pickup (N := N) a β (likelihood chi (a * β) V V') V =
      retainedWeight a β N V' / retainedWeight a β N V := by
  simpa only [mul_one,retainedWeight] using likelihood_insert a β V V' (fun _ : Ω ↦ 1)

theorem retained_positive (a β : ℝ) (V : Link4D M → G₂) :
    0 < retainedWeight a β N V :=
  stepStapledWeight_pos G₂ (continuous_charPlaq G₂ su2FundRep) (a * β)
    (continuous_wilsonBoltzmann4D G₂ (continuous_charPlaq G₂ su2FundRep) β)
    (wilsonBoltzmann4D_pos _ _) V

theorem likelihood_change (a β : ℝ) (V V' : Link4D M → G₂) (H : Ω → ℝ) :
    pickup a β (fun W ↦ likelihood chi (a * β) V V' W * H W) V /
      pickup (N := N) a β (likelihood chi (a * β) V V') V = pickup a β H V' := by
  rw [likelihood_insert,likelihood_mass,pickup_eq]
  have hn := (retained_positive (N := N) a β V).ne'
  have hn' := (retained_positive (N := N) a β V').ne'
  field_simp

/-- Change every retained link in the inner ball at once. Only the
first field has to pass the annulus tests. The replacement field is
unrestricted on this ball. -/
theorem Relative.replace (hp : Relative L₂ a β h z I R J V)
    (S : Link4D N → Prop) [DecidablePred S]
    (hS : ∀ e, regNonTreeLinkSet h (concentricBlockBall4D z R) e → S e)
    (hh : Measurable H) (hy : ∀ U, |H U| ≤ Y)
    (ho : ∀ U (u : Subtype S → G₂), H (patchLinks S u U) = H U)
    (ha : ∀ e, I + 2 < siteInfDist z e.1 → V' e = V e) :
    |pickup a β H V' - pickup a β H V| ≤
      8 * (1 / 2 : ℝ) ^ J * pickup a β (fun U ↦ |H U|) V := by
  have hs : Continuous chi := continuous_charPlaq G₂ su2FundRep
  have hf := likelihood_continuous (Nf := N) hs (a * β) V V'
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hx (U : Ω) : |likelihood chi (a * β) V V' U| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact hB U (Set.mem_univ U)
  have hn : 0 < pickup (N := N) a β (likelihood chi (a * β) V V') V := by
    rw [likelihood_mass]
    exact div_pos (retained_positive a β V') (retained_positive a β V)
  rw [← likelihood_change a β V V' H]
  exact hp.tilt S (fun _ ↦ True) hS (fun _ _ ↦ trivial) hf.measurable hx
    (fun W ↦ (likelihood_pos hs _ _ _ W).le)
    (likelihood_reads h hs (a * β) ha) hh hy ho 1 hn

/-- Simultaneous relative mixing at all centres and all admissible
scales under the actual retained Wilson law. -/
theorem simultaneous (ha : 0 < a)
    (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2)) :
    ∃ δ L : ℝ, ∃ D : ℕ, 0 < δ ∧ 0 < L ∧ 0 < D ∧
      ∀ ρ p : ℝ, ∃ B : ℕ, ∀ᶠ β : ℝ in atTop,
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [∀ i, NeZero (Nf i)]
        (h : ∀ μ, Nf μ = 2 * Nc μ),
      (Fintype.card (Site4D Nc) : ℝ) ≤ Real.exp (ρ * β) →
      ∃ E : Set (Link4D Nc → G₂), IsClosed E ∧
        (∀ V ∉ E, ∀ (z : Site4D Nc) (J : ℕ), (↑(J + 1) : ℝ) + 1 ≤ Real.exp (δ * β) →
          ∀ I : ℕ, (I : ℝ) ≤ (β * (↑(J + 1) + 1 : ℝ)) ^ 2 →
          let n := width L β (J + 1)
          Relative L₂ a β h z I (I + reach D B n (J + 1)) J V) ∧
        ∀ (m : Fin 4 → ℕ), (∀ i, Nc i = 2 * m i) → (∀ i, β ≤ Nf i) →
          discarded (retainedWeight (M := Nc) a β Nf) (fun _ ↦ 1) E ≤ Real.exp (-(p * β)) := by
  let u := pickupRate a
  have hu : 0 < u := pickupRate_pos ha
  obtain ⟨D,A,r,c,τ,b,hd,hA,hr,hr',hc,ht,hb,H⟩ := relative_selection L₂ ha ha'
  obtain ⟨L,hL,hw⟩ := log_width hr hr'
  let δ := min (c / 128) (u * τ / 64)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have h₁ : 128 * δ ≤ c := by linarith only [show δ ≤ c / 128 from min_le_left _ _]
  have h₂ : 64 * δ ≤ u * τ := by linarith only [show δ ≤ u * τ / 64 from min_le_right _ _]
  refine ⟨δ, L, D, hδ, hL, hd, fun ρ p ↦ ?_⟩
  obtain ⟨B,hB⟩ := exists_nat_gt ((ρ + p) / δ)
  have hk : ρ + p ≤ ((B + 1 : ℕ) : ℝ) * δ := by
    push_cast
    linarith only [(div_lt_iff₀ hδ).mp hB, hδ]
  refine ⟨B, ?_⟩
  filter_upwards [eventually_ge_atTop b, width_volume D B hA hL hw hr, horizon_bounds hδ,
    horizon_rates hδ h₁ h₂ ht] with β hβ hwidth hcap hrate
  intro Nc Nf _ _ h hvol
  refine ⟨crowded τ (horizon δ β) (B + 1), crowded_closed _ _ _, ?_, ?_⟩
  · intro V hV z J hJ I hI n
    have hR : I + reach D B n (J + 1) ≤ horizon δ β :=
      Nat.cast_le.mp ((hwidth (J + 1) I hI).1.trans (hcap.2 (J + 1) hJ))
    have hV' := uncrowded hR hV z
    obtain ⟨idx,h₀,hi,hs,hr',hg⟩ := choose_groups z n D (J + 1) I _ hV'
    refine H h z hβ n _ J idx h₀ hs hr' (hrate _ hR).1 (hwidth (J + 1) I hI).2 V
      (fun i hi' p hp ↦ smooth_face p ?_) I hi
    exact Finset.disjoint_left.mp (hg i hi') hp
  · intro m hm hN
    have hp : 0 ≤ β := zero_le_one.trans (hb.trans hβ)
    have hz : 0 ≤ u * β := mul_nonneg hu.le hp
    have hW := retained_control ha h m hm hp hN
    have h₃ := discard_crowded hW
      (bounded_source measurable_const zero_le_one (fun _ ↦ by simp)
        (f := fun _ ↦ 1)) hz τ (horizon δ β) (B + 1)
    rw [Finset.card_empty,pow_zero,one_mul,one_mul] at h₃
    refine h₃.trans ?_
    exact exp_tail hk hp hvol (mul_nonneg (by positivity) (toll_pos _ _).le)
      ((hrate _ le_rfl).2 0 (by positivity))

/-- Erase every retained link based in the specified ball. -/
def eraseInside (z : Site4D M) (r : ℕ) (V : Link4D M → G₂) (e : Link4D M) :=
  if siteInfDist z e.1 ≤ r then 1 else V e

omit [∀ i, NeZero (M i)] in
theorem continuous_erase (z : Site4D M) (r : ℕ) : Continuous (eraseInside z r) := by
  refine continuous_pi fun e ↦ ?_
  unfold eraseInside
  split_ifs
  · exact continuous_const
  · exact continuous_apply e

omit [∀ i, NeZero (M i)] in
theorem erase_congr (r : ℕ) (ha : ∀ e, r < siteInfDist z e.1 → V' e = V e) :
    eraseInside z r V' = eraseInside z r V := by
  funext e
  unfold eraseInside
  split
  · rfl
  · exact ha _ (by omega)

theorem pickup_sq (a β : ℝ) (hh : Measurable H) (hy : ∀ U, |H U| ≤ Y)
    (V : Link4D M → G₂) :
    pickup a β (fun W ↦ |H W|) V ^ 2 ≤ pickup a β (fun W ↦ H W ^ 2) V := by
  have hs : Continuous chi := continuous_charPlaq G₂ su2FundRep
  have hh' : ∀ W, |(|H W|)| ≤ Y := fun W ↦ (abs_abs _).le.trans (hy W)
  unfold pickup
  simpa only [mul_one,one_pow,sq_abs,stepSetCondExpect_const G₂ hs] using
    stepSetCondExpect_mul_sq_le G₂ hs (a * β) β (fun _ ↦ True)
      (g := fun W ↦ |H W|) (h := fun _ ↦ 1) hh.abs measurable_const hh'
      (fun _ ↦ le_refl |(1 : ℝ)|) V (1 : Ω)

theorem average_times {f W : (Link4D M → G₂) → ℝ} (c : ℝ) :
    average W (fun V ↦ c * f V) = c * average W f := by
  unfold LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.average
  rw [← mul_div_assoc,← integral_const_mul]
  exact congrArg (· / _) (integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring))

/-- The L² cost of erasing the retained interior, averaged with the
actual retained weight. The main term uses the fine second moment of H.
The sup norm enters only on the exceptional event. -/
theorem integrated_change {E : Set (Link4D M → G₂)} {u : ℝ} (hE : MeasurableSet E)
    (hw : Controlled (retainedWeight (M := M) a β N) u)
    (hp : ∀ V ∉ E, Relative L₂ a β h z I R J V)
    (S : Link4D N → Prop) [DecidablePred S]
    (hS : ∀ e, regNonTreeLinkSet h (concentricBlockBall4D z R) e → S e)
    (hh : Continuous H) (hy : ∀ U, |H U| ≤ Y)
    (ho : ∀ U (u : Subtype S → G₂), H (patchLinks S u U) = H U) :
    average (retainedWeight (M := M) a β N) (fun V ↦
      (pickup a β H (eraseInside z (I + 2) V) - pickup a β H V) ^ 2) ≤
      (8 * (1 / 2 : ℝ) ^ J) ^ 2 * ymExpect4D G₂ chi β N (fun U ↦ H U ^ 2) +
      (2 * Y) ^ 2 * discarded (retainedWeight (M := M) a β N) (fun _ ↦ 1) E := by
  have hs : Continuous chi := continuous_charPlaq G₂ su2FundRep
  have hsq : Continuous (fun U ↦ H U ^ 2) := hh.pow 2
  rw [← average_pickup M a β hsq, ← average_times]
  refine le_trans (le_abs_self _) (average_with_exception hw hE
    (continuous_const.mul (pickup_continuous a β hsq)) (fun V ↦
      mul_nonneg (sq_nonneg _) (pickup_nonneg a β hh.measurable hy V)) ?_ ?_)
  · intro V hv
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    have ht := (hp V hv).replace S hS hh.measurable hy ho
      (V' := eraseInside z (I + 2) V) (fun e he ↦ ite_eq_right (not_le.mpr he))
    refine (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pickup_sq _ _ hh.measurable hy V) (sq_nonneg _)
  intro V
  have ht (W : Link4D M → G₂) : |pickup a β H W| ≤ Y :=
    abs_stepSetCondExpect_le G₂ hs (a * β) β (fun _ ↦ True) hh.measurable hy W 1
  rw [abs_of_nonneg (sq_nonneg _),← sq_abs,two_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (ht _) (ht _))) 2

/-- Uniform in the doubled box, the centre, the exterior field observable
and the size of the erased ball. The coefficient of the exceptional
probability can be specified before choosing the width. -/
theorem wilson_erase (ha : 0 < a)
    (ha' : a ≤ 1 / (10 ^ 17 * ((L₂).repDim : ℝ) ^ 2)) :
    ∃ δ L : ℝ, ∃ D : ℕ, 0 < δ ∧ 0 < L ∧ 0 < D ∧
      ∀ ρ p : ℝ, ∃ B : ℕ, ∀ᶠ β : ℝ in atTop,
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [∀ i, NeZero (Nf i)]
        (h : ∀ μ, Nf μ = 2 * Nc μ) (m : Fin 4 → ℕ), (∀ i, Nc i = 2 * m i) →
        (∀ i, β ≤ Nf i) → (Fintype.card (Site4D Nc) : ℝ) ≤ Real.exp (ρ * β) →
        ∀ (z : Site4D Nc) (J : ℕ), (↑(J + 1) : ℝ) + 1 ≤ Real.exp (δ * β) →
        ∀ I : ℕ, (I : ℝ) ≤ (β * (↑(J + 1) + 1 : ℝ)) ^ 2 →
        let n := width L β (J + 1)
        let R := I + reach D B n (J + 1)
        ∀ (S : Link4D Nf → Prop) [DecidablePred S],
        (∀ e, regNonTreeLinkSet h (concentricBlockBall4D z R) e → S e) →
        ∀ (H : (Link4D Nf → G₂) → ℝ) {Y : ℝ}, Continuous H → (∀ U, |H U| ≤ Y) →
        (∀ U (u : Subtype S → G₂), H (patchLinks S u U) = H U) →
        average (retainedWeight (M := Nc) a β Nf) (fun V ↦
          (pickup a β H (eraseInside z (I + 2) V) - pickup a β H V) ^ 2) ≤
          (8 * (1 / 2 : ℝ) ^ J) ^ 2 * ymExpect4D G₂ chi β Nf (fun U ↦ H U ^ 2) +
          (2 * Y) ^ 2 * Real.exp (-(p * β)) := by
  obtain ⟨δ,L,D,hδ,hL,hD,H⟩ := simultaneous ha ha'
  refine ⟨δ,L,D,hδ,hL,hD,fun ρ p ↦ ?_⟩
  obtain ⟨B,hB⟩ := H ρ p
  refine ⟨B,?_⟩
  filter_upwards [hB,eventually_ge_atTop 0] with β hβ h₀
  intro Nc Nf _ _ h m hm hN hv z J hJ I hI n R S _ hS H Y hh hy ho
  obtain ⟨E,hE,hp,hw⟩ := hβ h hv
  exact (integrated_change hE.measurableSet (retained_control ha h m hm h₀ hN)
    (fun V hV ↦ hp V hV z J hJ I hI) S hS hh hy ho).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw m hm hN) (sq_nonneg _)))

end Replacement

end
end Aperanton.RelativeMixingUnderInteriorChangesOfTheWilsonBlock4D
