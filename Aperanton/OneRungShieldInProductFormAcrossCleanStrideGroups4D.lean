/-
  Aperanton.OneRungShieldInProductFormAcrossCleanStrideGroups4D
  The shield of one rung in product form: every third clean stride group contracts, by one
  factor, the dependence of a one-rung conditional mean on its outside. The covariance of a
  pickup with an observable off the groups and the entry of the Hessian kernel of the
  integrated slice at two coarse links carry the product of the factors.
-/
import Aperanton.HessianKernelOfTheIntegratedSliceDecaysAcrossStrideGroups4D

set_option linter.style.header false

/-!
# The shield of one rung in product form across clean stride groups

## What it binds

The class tower of the one-rung conditional means over nested slices (`stepSetClassTower`), the
two-sided ratio of a clean stride group at every coarse field
(`strideAnnulusGroup_stepSetCondExpect_two_sided`), the weight of a rough group at every outside
(`strideGroups_jointRough_allOutsides_freeOfSlice_le_pow`), the locality of a one-rung mean in
its exterior (`stepSetCondExpect_regNonTree_congr_exterior`), its gauge law
(`stepSetCondExpect_gaugeTransform`), and the Hessian kernel of the integrated slice
(`hessKernel`).

## What it proves

* `classTower_oneGroup_bounds`: ON A CLASS TOWER, ONE CLEAN GROUP CONTRACTS THE RANGE. For a
  function with values in `[lo, hi]`, a cutoff `χ` whose conditional mean is at least `1 − p` at
  every outside, and the two-sided ratio `e^{±δ}` of `(h − lo) χ` against `χ`: the conditional
  mean of `h` has its values in an interval of length `(hi − lo)(e^{2δ} − 1 + 2p)`.
* `classTower_product_contraction`, `classTower_product_contraction_abs`: THE PRODUCT. Along
  levels `lev 0 ≤ lev 1 ≤ …` with one group between consecutive levels, the conditional mean of
  the level `lev J` has its values in an interval of length `2 B (e^{2δ} − 1 + 2p)^J`; every
  higher conditional mean and the mean of the tower differ by at most that.
* `readsTreeGaugeOn_stepSetCondExpect_regNonTree`: THE CONDITIONAL MEAN OF A FUNCTION THAT READS
  THE TREE GAUGE ON A REGION, over the non-tree links of a region whose 2-collar lies in it,
  reads the tree gauge on that region.
* `regCollar2_nestedRegion_subset_succ`, `regCollarD0_ball_subset_nestedRegion`,
  `regCollarD0_group_subset_nestedRegion`: the collars of the nested regions.
* `oneRung_strideGroups_productShield_all_outsides`: THE SHIELD IN PRODUCT FORM. For `3 J`
  stride groups around `z₀` on a coarse field whose plaquettes at their collars have small
  deficits, every bounded measurable `Φ` that reads the tree gauge on the first region, every
  slice that holds the nested slice of the index `3 J` and every two outsides `U`, `U₀`:
  `|E_S[Φ](U) − E_S[Φ](U₀)| ≤ 2 B (e^{2 δ_max} − 1 + 2 p)^J`, `p = g e^{−c_gain β / 4}`.
* `oneRung_strideGroups_productShield_cov_all_outsides`: the covariance of `Φ` with a bounded
  measurable observable that no patch of the slice changes is at most twice that bound times
  the bound of the observable, under the one-rung mean of every larger slice.
* `hessKernel_strideGroups_productDecay`: THE ENTRY OF THE HESSIAN KERNEL at the unit coarse
  field, at `(z₀, μ)` and a coarse link whose two blocks lie off the slice, is at most
  `4 (a_ker β)² E² (e^{2 δ_max} − 1 + 2 p)^J`, `E` the entry sum of the tangent vector.

## How it meets the other roots

Root 1008's shield across stride groups (`oneRung_strideGroups_shield_all_outsides`) and root
1054's decay of the Hessian kernel carry ONE factor of the clean ratio, `4 e^δ (e^δ − 1)`, and
the power `((1 + 2 e^δ) p)^(K + 1)` of the rough weight: the first clean group is used once.
Here every third group is used: the conditional mean over the slice of the group `3 i` reads
its outside in the 2-collar of that slice alone, which lies inside the group `3 i + 3`; the
ratio of that group, applied to the conditional mean itself, contracts its range once more. No
Lipschitz bound of the pickup and no cutoff of the core ball enter. The weights of the rough
groups are used at every outside of every nested slice, one group at a time.

## Its strength

The factor is `e^{2 δ_max} − 1 + 2 p`: it is small when the chart slope `δ_max` of the groups
and the weight `p` of a rough group are. The statement holds at every coarse field with small
plaquette deficits at the collars; the entry of the Hessian kernel is at the unit coarse field
of the first rung, with the square of the sharpness.

## The domain of the theorems

`L` a compact connected simple Lie group with its carrier, `Nf = 2 Nc`, `β ≥ β_c`,
`0 < a_ker ≤ 1 / (10¹⁷ d²)`.
-/

set_option autoImplicit false

namespace Aperanton.OneRungShieldInProductFormAcrossCleanStrideGroups4D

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

open private choose_shield_radii_oswp3 from
  Aperanton.OneRungShieldWithPocketsAtEveryOutside4D

noncomputable section

/-! ## Section 0 (`PSG0`). The contraction through clean groups, on a class tower -/

/-- **`PSG0` (`classTower_oneGroup_bounds`).** ONE CLEAN GROUP CONTRACTS THE RANGE: for an
    admissible `h` with values in `[lo, hi]`, a cutoff `χ` with values in `[0, 1]` whose
    conditional mean of the level `M` is at least `1 − p` everywhere, and a number `μ ≥ 0` with
    `e^{−δ} μ E_M[χ] ≤ E_M[(h − lo) χ] ≤ e^δ μ E_M[χ]` everywhere, the conditional mean of `h`
    of the level `M` has its values in an interval of length
    `(hi − lo)(e^{2δ} − 1 + 2p)`. -/
theorem classTower_oneGroup_bounds {Ω : Type*} (T : ClassCondExpectTower Ω) (M : ℕ)
    {h χ : Ω → ℝ} {lo hi δ p μ : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hp1 : p < 1) (hμ : 0 ≤ μ)
    (hha : T.Adm h) (hχa : T.Adm χ)
    (hh : ∀ ω, lo ≤ h ω ∧ h ω ≤ hi)
    (hχ : ∀ ω, 0 ≤ χ ω ∧ χ ω ≤ 1)
    (hrat : ∀ ω,
      Real.exp (-δ) * μ * T.E M χ ω ≤ T.E M (fun ω' ↦ (h ω' - lo) * χ ω') ω ∧
        T.E M (fun ω' ↦ (h ω' - lo) * χ ω') ω ≤ Real.exp δ * μ * T.E M χ ω)
    (hclean : ∀ ω, 1 - p ≤ T.E M χ ω) (ω₀ : Ω) :
    ∃ lo' hi' : ℝ, hi' - lo' ≤ (hi - lo) * (Real.exp (2 * δ) - 1 + 2 * p) ∧
      ∀ ω, lo' ≤ T.E M h ω ∧ T.E M h ω ≤ hi' := by
  have hw_nn : 0 ≤ hi - lo := by linarith [(hh ω₀).1, (hh ω₀).2]
  have hga : T.Adm (fun ω ↦ h ω - lo) := T.adm_sub hha (T.adm_const lo)
  have hρa : T.Adm (fun ω ↦ 1 - χ ω) := T.adm_sub (T.adm_const 1) hχa
  have hAa : T.Adm (fun ω ↦ (h ω - lo) * χ ω) := T.adm_mul hga hχa
  have hRa : T.Adm (fun ω ↦ (h ω - lo) * (1 - χ ω)) := T.adm_mul hga hρa
  have hEg : ∀ ω, T.E M (fun x ↦ h x - lo) ω = T.E M h ω - lo := fun ω ↦ by
    rw [T.E_sub M hha (T.adm_const lo) ω, T.E_const]
  have hfun : (fun x ↦ h x - lo) = fun x ↦ (h x - lo) * χ x + (h x - lo) * (1 - χ x) := by
    funext x
    ring
  have hsplit : ∀ ω, T.E M (fun x ↦ h x - lo) ω =
      T.E M (fun x ↦ (h x - lo) * χ x) ω + T.E M (fun x ↦ (h x - lo) * (1 - χ x)) ω :=
    fun ω ↦ by
      have h1 := T.E_add M hAa hRa ω
      rw [← hfun] at h1
      exact h1
  have hR_nn : ∀ ω, 0 ≤ T.E M (fun x ↦ (h x - lo) * (1 - χ x)) ω := fun ω ↦
    T.E_nonneg M hRa
      (fun x ↦ mul_nonneg (by linarith [(hh x).1]) (by linarith [(hχ x).2])) ω
  have hR_le : ∀ ω, T.E M (fun x ↦ (h x - lo) * (1 - χ x)) ω ≤
      (hi - lo) * (1 - T.E M χ ω) := fun ω ↦ by
    have h1 : T.E M (fun x ↦ (h x - lo) * (1 - χ x)) ω ≤
        T.E M (fun x ↦ (hi - lo) * (1 - χ x)) ω :=
      T.E_mono M hRa (T.adm_smul (hi - lo) hρa)
        (fun x ↦ mul_le_mul_of_nonneg_right (by linarith [(hh x).2])
          (by linarith [(hχ x).2])) ω
    have h2 : T.E M (fun x ↦ (hi - lo) * (1 - χ x)) ω = (hi - lo) * (1 - T.E M χ ω) := by
      rw [T.E_smul M (hi - lo) hρa ω, T.E_sub M (T.adm_const 1) hχa ω, T.E_const]
    linarith
  have hA_le : ∀ ω, T.E M (fun x ↦ (h x - lo) * χ x) ω ≤ (hi - lo) * T.E M χ ω := fun ω ↦ by
    have h1 : T.E M (fun x ↦ (h x - lo) * χ x) ω ≤ T.E M (fun x ↦ (hi - lo) * χ x) ω :=
      T.E_mono M hAa (T.adm_smul (hi - lo) hχa)
        (fun x ↦ mul_le_mul_of_nonneg_right (by linarith [(hh x).2]) (hχ x).1) ω
    rw [T.E_smul M (hi - lo) hχa ω] at h1
    exact h1
  have hc_le : ∀ ω, T.E M χ ω ≤ 1 := fun ω ↦ T.E_le_one M hχa (fun x ↦ (hχ x).2) ω
  have hc0_pos : 0 < T.E M χ ω₀ := by linarith [hclean ω₀]
  have hμ_le : μ ≤ (hi - lo) * Real.exp δ := by
    have h1 : Real.exp (-δ) * μ * T.E M χ ω₀ ≤ (hi - lo) * T.E M χ ω₀ :=
      (hrat ω₀).1.trans (hA_le ω₀)
    have h2 : Real.exp (-δ) * μ ≤ hi - lo := le_of_mul_le_mul_right h1 hc0_pos
    have h3 : Real.exp δ * (Real.exp (-δ) * μ) ≤ Real.exp δ * (hi - lo) :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos δ).le
    have h4 : Real.exp δ * (Real.exp (-δ) * μ) = μ := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  have hE1 : Real.exp δ * Real.exp δ = Real.exp (2 * δ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE2 : Real.exp δ * Real.exp (-δ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hdiff_nn : 0 ≤ Real.exp δ - Real.exp (-δ) := by
    have h1 : Real.exp (-δ) ≤ Real.exp δ := Real.exp_le_exp.mpr (by linarith)
    linarith
  have ht1 : μ * (Real.exp δ - Real.exp (-δ)) ≤
      (hi - lo) * Real.exp δ * (Real.exp δ - Real.exp (-δ)) :=
    mul_le_mul_of_nonneg_right hμ_le hdiff_nn
  have ht2 : μ * (Real.exp (-δ) * p) ≤ (hi - lo) * Real.exp δ * (Real.exp (-δ) * p) :=
    mul_le_mul_of_nonneg_right hμ_le (mul_nonneg (Real.exp_pos _).le hp)
  have e1 : (hi - lo) * Real.exp δ * (Real.exp δ - Real.exp (-δ)) =
      (hi - lo) * (Real.exp (2 * δ) - 1) := by
    have h1 : (hi - lo) * Real.exp δ * (Real.exp δ - Real.exp (-δ)) =
        (hi - lo) * (Real.exp δ * Real.exp δ - Real.exp δ * Real.exp (-δ)) := by ring
    rw [h1, hE1, hE2]
  have e2 : (hi - lo) * Real.exp δ * (Real.exp (-δ) * p) = (hi - lo) * p := by
    have h1 : (hi - lo) * Real.exp δ * (Real.exp (-δ) * p) =
        (hi - lo) * p * (Real.exp δ * Real.exp (-δ)) := by ring
    rw [h1, hE2, mul_one]
  refine ⟨lo + Real.exp (-δ) * μ * (1 - p), lo + Real.exp δ * μ + (hi - lo) * p, ?_,
    fun ω ↦ ⟨?_, ?_⟩⟩
  · have e3 : lo + Real.exp δ * μ + (hi - lo) * p - (lo + Real.exp (-δ) * μ * (1 - p)) =
        μ * (Real.exp δ - Real.exp (-δ)) + μ * (Real.exp (-δ) * p) + (hi - lo) * p := by ring
    have e4 : (hi - lo) * (Real.exp (2 * δ) - 1 + 2 * p) =
        (hi - lo) * (Real.exp (2 * δ) - 1) + (hi - lo) * p + (hi - lo) * p := by ring
    rw [e3, e4]
    linarith
  · have hA := (hrat ω).1
    have h1 : Real.exp (-δ) * μ * (1 - p) ≤ Real.exp (-δ) * μ * T.E M χ ω :=
      mul_le_mul_of_nonneg_left (hclean ω) (mul_nonneg (Real.exp_pos _).le hμ)
    have h2 := hEg ω
    have h3 := hsplit ω
    have h4 := hR_nn ω
    linarith
  · have hA := (hrat ω).2
    have h1 : Real.exp δ * μ * T.E M χ ω ≤ Real.exp δ * μ := by
      have h0 := mul_le_mul_of_nonneg_left (hc_le ω) (mul_nonneg (Real.exp_pos δ).le hμ)
      rwa [mul_one] at h0
    have h5 : (hi - lo) * (1 - T.E M χ ω) ≤ (hi - lo) * p :=
      mul_le_mul_of_nonneg_left (by linarith [hclean ω]) hw_nn
    have h2 := hEg ω
    have h3 := hsplit ω
    have h4 := hR_le ω
    linarith

/-- **`PSG0` (`classTower_product_contraction`).** THE PRODUCT OF THE CONTRACTIONS: along the
    levels `lev 0 ≤ lev 1 ≤ …`, FROM the two-sided ratio of the group `i` at the level
    `lev (i + 1)` for the conditional mean of the level `lev i` shifted to be nonnegative, and
    the weight `1 − p` of the group at every outside, the conditional mean of `Φ` of the level
    `lev J` has its values in an interval of length `2 B (e^{2δ} − 1 + 2p)^J`. -/
theorem classTower_product_contraction {Ω : Type*} (T : ClassCondExpectTower Ω)
    (lev : ℕ → ℕ) (hlev : ∀ i, lev i ≤ lev (i + 1)) (J : ℕ)
    {Φ : Ω → ℝ} {χ : ℕ → Ω → ℝ} {B δ p : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hp1 : p < 1)
    (hΦa : T.Adm Φ) (hΦ_bd : ∀ ω, |Φ ω| ≤ B)
    (hχa : ∀ i < J, T.Adm (χ i))
    (hχ : ∀ i < J, ∀ ω, 0 ≤ χ i ω ∧ χ i ω ≤ 1)
    (hrat : ∀ i < J, ∀ lo : ℝ, (∀ ω, lo ≤ T.E (lev i) Φ ω) →
      ∃ μ : ℝ, 0 ≤ μ ∧ ∀ ω,
        Real.exp (-δ) * μ * T.E (lev (i + 1)) (χ i) ω ≤
            T.E (lev (i + 1)) (fun ω' ↦ (T.E (lev i) Φ ω' - lo) * χ i ω') ω ∧
          T.E (lev (i + 1)) (fun ω' ↦ (T.E (lev i) Φ ω' - lo) * χ i ω') ω ≤
            Real.exp δ * μ * T.E (lev (i + 1)) (χ i) ω)
    (hclean : ∀ i < J, ∀ ω, 1 - p ≤ T.E (lev (i + 1)) (χ i) ω) (ω₀ : Ω) :
    ∃ lo hi : ℝ, hi - lo ≤ 2 * B * (Real.exp (2 * δ) - 1 + 2 * p) ^ J ∧
      ∀ ω, lo ≤ T.E (lev J) Φ ω ∧ T.E (lev J) Φ ω ≤ hi := by
  induction J with
  | zero =>
      refine ⟨-B, B, ?_, fun ω ↦ ?_⟩
      · rw [pow_zero, mul_one]
        linarith
      · have h := abs_le.mp (T.abs_E_le (lev 0) hΦa hΦ_bd ω)
        exact ⟨h.1, h.2⟩
  | succ J ih =>
      obtain ⟨lo, hi, hw, hb⟩ := ih (fun i hi ↦ hχa i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hχ i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hrat i (Nat.lt_succ_of_lt hi))
        (fun i hi ↦ hclean i (Nat.lt_succ_of_lt hi))
      obtain ⟨μ, hμ, hμr⟩ := hrat J (Nat.lt_succ_self J) lo (fun ω ↦ (hb ω).1)
      obtain ⟨lo', hi', hw', hb'⟩ := classTower_oneGroup_bounds T (lev (J + 1)) hδ hp hp1 hμ
        (T.adm_E (lev J) hΦa) (hχa J (Nat.lt_succ_self J)) hb (hχ J (Nat.lt_succ_self J))
        hμr (hclean J (Nat.lt_succ_self J)) ω₀
      have hlam_nn : 0 ≤ Real.exp (2 * δ) - 1 + 2 * p := by
        have h1 : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by linarith)
        linarith
      refine ⟨lo', hi', ?_, fun ω ↦ ?_⟩
      · calc hi' - lo' ≤ (hi - lo) * (Real.exp (2 * δ) - 1 + 2 * p) := hw'
          _ ≤ 2 * B * (Real.exp (2 * δ) - 1 + 2 * p) ^ J *
              (Real.exp (2 * δ) - 1 + 2 * p) := mul_le_mul_of_nonneg_right hw hlam_nn
          _ = 2 * B * (Real.exp (2 * δ) - 1 + 2 * p) ^ (J + 1) := by rw [pow_succ]; ring
      · have ht := T.E_tower (hlev J) hΦa ω
        rw [← ht]
        exact hb' ω

/-- **`PSG0` (`classTower_product_contraction_abs`).** Under the hypotheses of
    `classTower_product_contraction`, the conditional mean of every level above `lev J`, at
    every point, and the mean of the tower differ by at most `2 B (e^{2δ} − 1 + 2p)^J`. -/
theorem classTower_product_contraction_abs {Ω : Type*} (T : ClassCondExpectTower Ω)
    (lev : ℕ → ℕ) (hlev : ∀ i, lev i ≤ lev (i + 1)) (J : ℕ)
    {Φ : Ω → ℝ} {χ : ℕ → Ω → ℝ} {B δ p : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hp1 : p < 1)
    (hΦa : T.Adm Φ) (hΦ_bd : ∀ ω, |Φ ω| ≤ B)
    (hχa : ∀ i < J, T.Adm (χ i))
    (hχ : ∀ i < J, ∀ ω, 0 ≤ χ i ω ∧ χ i ω ≤ 1)
    (hrat : ∀ i < J, ∀ lo : ℝ, (∀ ω, lo ≤ T.E (lev i) Φ ω) →
      ∃ μ : ℝ, 0 ≤ μ ∧ ∀ ω,
        Real.exp (-δ) * μ * T.E (lev (i + 1)) (χ i) ω ≤
            T.E (lev (i + 1)) (fun ω' ↦ (T.E (lev i) Φ ω' - lo) * χ i ω') ω ∧
          T.E (lev (i + 1)) (fun ω' ↦ (T.E (lev i) Φ ω' - lo) * χ i ω') ω ≤
            Real.exp δ * μ * T.E (lev (i + 1)) (χ i) ω)
    (hclean : ∀ i < J, ∀ ω, 1 - p ≤ T.E (lev (i + 1)) (χ i) ω)
    (M : ℕ) (hM : lev J ≤ M) (ω : Ω) :
    |T.E M Φ ω - T.globalE Φ| ≤ 2 * B * (Real.exp (2 * δ) - 1 + 2 * p) ^ J := by
  obtain ⟨lo, hi, hw, hb⟩ := classTower_product_contraction T lev hlev J hδ hp hp1 hΦa hΦ_bd
    hχa hχ hrat hclean ω
  have hEa : T.Adm (T.E (lev J) Φ) := T.adm_E (lev J) hΦa
  have h1 : T.E M (T.E (lev J) Φ) ω = T.E M Φ ω := T.E_tower hM hΦa ω
  have h2 : T.globalE (T.E (lev J) Φ) = T.globalE Φ := T.globalE_tower (lev J) hΦa
  have hlo : lo ≤ T.E M (T.E (lev J) Φ) ω := by
    have h := T.E_mono M (T.adm_const lo) hEa (fun x ↦ (hb x).1) ω
    rwa [T.E_const] at h
  have hhi : T.E M (T.E (lev J) Φ) ω ≤ hi := by
    have h := T.E_mono M hEa (T.adm_const hi) (fun x ↦ (hb x).2) ω
    rwa [T.E_const] at h
  have glo : lo ≤ T.globalE (T.E (lev J) Φ) := by
    have h := T.globalE_mono (T.adm_const lo) hEa (fun x ↦ (hb x).1)
    rwa [T.globalE_const] at h
  have ghi : T.globalE (T.E (lev J) Φ) ≤ hi := by
    have h := T.globalE_mono hEa (T.adm_const hi) (fun x ↦ (hb x).2)
    rwa [T.globalE_const] at h
  rw [← h1, ← h2]
  exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans hw

/-! ## Section 1 (`PSG1`). The conditional mean reads the tree gauge near its slice -/

/-- **`PSG1` (`readsTreeGaugeOn_stepSetCondExpect_regNonTree`).** THE ONE-RUNG CONDITIONAL MEAN
    OVER THE NON-TREE LINKS OF A REGION `Λ₀`, of a function that reads the tree gauge on a
    region `Λ₁` that holds the 2-collar of `Λ₀`, reads the tree gauge on `Λ₁`. -/
theorem readsTreeGaugeOn_stepSetCondExpect_regNonTree (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a β : ℝ)
    (Λ₀ Λ₁ : Finset (Site4D Nc)) (hcol : regCollarBlocks Nc 2 Λ₀ ⊆ Λ₁)
    {F : (Link4D Nf → G) → ℝ} (hF : ReadsTreeGaugeOn hNf Λ₁ F) (Vc : Link4D Nc → G) :
    ReadsTreeGaugeOn hNf Λ₁ (fun U ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ₀) F Vc U) := by
  intro U₁ U₂ hagree
  have hF_inv : ∀ (γ : Site4D Nf → G), coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U' : Link4D Nf → G, F (gaugeTransform4D γ U') = F U' := fun γ hγ U' ↦
    hF _ _ fun w _ ↦ by rw [(treeGaugeFixedNonTree_props G hNf).2.1 γ hγ U']
  have hrec : ∀ U : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ₀) F Vc U =
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ₀) F Vc
          (extendTreeOne (treeGaugeFixedNonTree hNf U)) := fun U ↦ by
    have hγ := coarseGaugeOf_intraBlockTreeGauge (G := G) hNf U
    have h1 := stepSetCondExpect_gaugeTransform G hNf hs hs_conj a β
      (regNonTreeLinkSet hNf Λ₀) F (intraBlockTreeGauge hNf U) Vc U
    have hfun : (fun U' : Link4D Nf → G ↦
        F (gaugeTransform4D (intraBlockTreeGauge hNf U) U')) = F :=
      funext fun U' ↦ hF_inv _ hγ U'
    rw [hγ, gaugeTransform4D_one, (treeGaugeFixedNonTree_props G hNf).2.2.2 U, hfun] at h1
    exact h1.symm
  change stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ₀) F Vc U₁ =
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ₀) F Vc U₂
  rw [hrec U₁, hrec U₂]
  have hext : ∀ e : Link4D Nf, fineBlock4D hNf e.1 ∈ Λ₁ →
      extendTreeOne (treeGaugeFixedNonTree hNf U₁) e =
        extendTreeOne (treeGaugeFixedNonTree hNf U₂) e := fun e he ↦ by
    by_cases hnt : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · have h1 : extendTreeOne (treeGaugeFixedNonTree hNf U₁) e =
          treeGaugeFixedNonTree hNf U₁ ⟨e, hnt⟩ :=
        extendTreeOne_nonTree (treeGaugeFixedNonTree hNf U₁) ⟨e, hnt⟩
      have h2 : extendTreeOne (treeGaugeFixedNonTree hNf U₂) e =
          treeGaugeFixedNonTree hNf U₂ ⟨e, hnt⟩ :=
        extendTreeOne_nonTree (treeGaugeFixedNonTree hNf U₂) ⟨e, hnt⟩
      rw [h1, h2]
      exact hagree ⟨e, hnt⟩ he
    · rw [extendTreeOne_tree _ hnt, extendTreeOne_tree _ hnt]
  have htr : intraBlockTreeGauge hNf (extendTreeOne (treeGaugeFixedNonTree hNf U₁)) =
      intraBlockTreeGauge hNf (extendTreeOne (treeGaugeFixedNonTree hNf U₂)) :=
    intraBlockTreeGauge_eq_of_tree_eq hNf fun e he ↦ by
      rw [extendTreeOne_tree _ (not_not.mpr he), extendTreeOne_tree _ (not_not.mpr he)]
  refine stepSetCondExpect_regNonTree_congr_exterior G hNf hs a β Λ₀ F Vc
    (fun e he ↦ hext e (hcol he)) (fun u ↦ hF _ _ fun w hw ↦ ?_)
  have hp1 := (treeGaugeFixedNonTree_patchLinks_regNonTree G hNf Λ₀ u
    (extendTreeOne (treeGaugeFixedNonTree hNf U₁))).1
  have hp2 := (treeGaugeFixedNonTree_patchLinks_regNonTree G hNf Λ₀ u
    (extendTreeOne (treeGaugeFixedNonTree hNf U₂))).1
  have hlink : patchLinks (regNonTreeLinkSet hNf Λ₀) u
        (extendTreeOne (treeGaugeFixedNonTree hNf U₁)) w.1 =
      patchLinks (regNonTreeLinkSet hNf Λ₀) u
        (extendTreeOne (treeGaugeFixedNonTree hNf U₂)) w.1 := by
    by_cases hS : regNonTreeLinkSet hNf Λ₀ w.1
    · rw [patchLinks_of_pos _ u _ hS, patchLinks_of_pos _ u _ hS]
    · rw [patchLinks_of_neg _ u _ hS, patchLinks_of_neg _ u _ hS]
      exact hext w.1 hw
  have hval : ∀ V : Link4D Nf → G, treeGaugeFixedNonTree hNf V w =
      intraBlockTreeGauge hNf V w.1.1 * V w.1 *
        (intraBlockTreeGauge hNf V (shiftSite4D w.1.1 w.1.2))⁻¹ := fun V ↦ rfl
  rw [hval, hval, hp1, hp2, htr, hlink]

/-- **`PSG1` (`regCollar2_nestedRegion_subset_succ`).** The 2-collar of a nested region lies in
    the next nested region. -/
theorem regCollar2_nestedRegion_subset_succ {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
    (h0 : 1 ≤ idx 0) (hinc : ∀ k : ℕ, idx k < idx (k + 1)) (m : ℕ) :
    regCollarBlocks Nc 2 (nestedBallAnnulusBlockRegion4D z₀ n idx m) ⊆
      nestedBallAnnulusBlockRegion4D z₀ n idx (m + 1) := fun z hz ↦ by
  obtain ⟨_, y, hy, hzy⟩ := Finset.mem_filter.mp hz
  have hyz : siteInfDist y z ≤ 2 := by rwa [siteInfDist_symm]
  have htri := siteInfDist_triangle z₀ y z
  cases m with
  | zero => simp [nestedBallAnnulusBlockRegion4D] at hy
  | succ m' =>
      cases m' with
      | zero =>
          have hd : siteInfDist z₀ y ≤ n + 3 := (Finset.mem_filter.mp hy).2
          have hm : 1 * (n + 9) ≤ idx 0 * (n + 9) := Nat.mul_le_mul_right (n + 9) h0
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
          change siteInfDist z₀ z ≤ idx 0 * (n + 9) + n + 3
          omega
      | succ k =>
          have hd : siteInfDist z₀ y ≤ idx k * (n + 9) + n + 3 := (Finset.mem_filter.mp hy).2
          have hm : idx k * (n + 9) + 1 * (n + 9) ≤ idx (k + 1) * (n + 9) := by
            rw [← Nat.add_mul]
            exact Nat.mul_le_mul_right (n + 9) (Nat.succ_le_of_lt (hinc k))
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
          omega

/-- **`PSG1` (`regCollarD0_ball_subset_nestedRegion`).** The `D₀`-collar of the 3-collar of the
    ball lies in every nested region of an index `k + 2` with `D₀ + 2 ≤ idx k`. -/
theorem regCollarD0_ball_subset_nestedRegion {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ} {D₀ : ℕ} (k : ℕ) (hk : D₀ + 2 ≤ idx k) :
    regCollarBlocks Nc D₀ (regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1))) ⊆
      nestedBallAnnulusBlockRegion4D z₀ n idx (k + 2) := fun z hz ↦ by
  obtain ⟨_, y, hy, hzy⟩ := Finset.mem_filter.mp hz
  obtain ⟨_, x, hx, hyx⟩ := Finset.mem_filter.mp hy
  have hd : siteInfDist z₀ x ≤ 0 + (n + 1) := (Finset.mem_filter.mp hx).2.2
  have hxy : siteInfDist x y ≤ 3 := by rwa [siteInfDist_symm]
  have hyz : siteInfDist y z ≤ D₀ := by rwa [siteInfDist_symm]
  have h1 := siteInfDist_triangle z₀ x y
  have h2 := siteInfDist_triangle z₀ y z
  have hm : idx k ≤ idx k * (n + 9) := Nat.le_mul_of_pos_right (idx k) (by omega)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
  omega

/-- **`PSG1` (`regCollarD0_group_subset_nestedRegion`).** The `D₀`-collar of the 3-collar of the
    stride group of the index `q` lies in every nested region of an index `k + 2` with
    `q + (D₀ + 2) ≤ idx k`. -/
theorem regCollarD0_group_subset_nestedRegion {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ} {D₀ q : ℕ} (k : ℕ) (hq : q + (D₀ + 2) ≤ idx k) :
    regCollarBlocks Nc D₀ (regCollarBlocks Nc 3 (strideShellGroup4D z₀ n q)) ⊆
      nestedBallAnnulusBlockRegion4D z₀ n idx (k + 2) := fun z hz ↦ by
  obtain ⟨_, y, hy, hzy⟩ := Finset.mem_filter.mp hz
  obtain ⟨_, x, hx, hyx⟩ := Finset.mem_filter.mp hy
  have hd : siteInfDist z₀ x ≤ q * (n + 9) + (n + 1) := (Finset.mem_filter.mp hx).2.2
  have hxy : siteInfDist x y ≤ 3 := by rwa [siteInfDist_symm]
  have hyz : siteInfDist y z ≤ D₀ := by rwa [siteInfDist_symm]
  have h1 := siteInfDist_triangle z₀ x y
  have h2 := siteInfDist_triangle z₀ y z
  have hm : q * (n + 9) + (D₀ + 2) * (n + 9) ≤ idx k * (n + 9) := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right (n + 9) hq
  have hm2 : D₀ + 2 ≤ (D₀ + 2) * (n + 9) := Nat.le_mul_of_pos_right (D₀ + 2) (by omega)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
  omega

/-! ## Section 2 (`PSG2`). The shield of one rung in product form -/

/-- **`PSG2` (`oneRung_strideGroups_productShield_all_outsides`).** THE SHIELD IN PRODUCT FORM
    ACROSS `3 J` STRIDE GROUPS, AT EVERY TWO OUTSIDES: for a bounded measurable `Φ` that reads
    the tree gauge on the first nested region, every slice `S` that holds the nested slice of
    the index `3 J`, a coarse field whose plaquettes at the collars of the ball and of the
    groups have deficits at most `T_c`, and `β ≥ β_c`,
    `|E_S[Φ](U) − E_S[Φ](U₀)| ≤ 2 B (e^{2 δ_max} − 1 + 2 p)^J` with
    `p = g e^{−c_gain β / 4}`. -/
theorem oneRung_strideGroups_productShield_all_outsides
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf r_plaq r_align : ℝ) (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < r_sf ∧ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      0 < r_plaq ∧ 0 < r_align ∧
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
        (_h0 : D₀ + 2 ≤ idx 0) (_hstep : ∀ j : ℕ, idx j + (D₀ + 2) ≤ idx (j + 1))
        (J : ℕ) {g : ℝ}
        (_hg₀ : ((regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1))).card : ℝ) ≤ g)
        (_hg : ∀ i < 3 * J,
          ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))).card : ℝ) ≤ g)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_nest : ∀ e : Link4D Nf,
          nestedBallAnnulusLinkSlice4D hNf z₀ n idx (3 * J) e → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc₀ : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (concentricBlockAnnulus4D z₀ 0 (n + 1))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        (_hVc : ∀ i < 3 * J, ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (strideShellGroup4D z₀ n (idx i))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (Φ : (Link4D Nf → G) → ℝ) {BΦ δ_max : ℝ}
        (_hΦ_m : Measurable Φ) (_hΦ_bd : ∀ U' : Link4D Nf → G, |Φ U'| ≤ BΦ)
        (_hΦ_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1) Φ)
        (_hδ_max : 0 ≤ δ_max)
        (_hδ_le : ∀ k < 3 * J,
          let r_in := idx k * (n + 9)
          let D_k := annulusShellDim4D L hNf z₀ r_in (n + 1)
          let κ_m := kappaStapledChart L a_ker β
          let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
          let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
          2 * (chainSlopeConst κ_m ℓ_c lam_k n * (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf))) ≤
            δ_max)
        (_hp_lt : g * Real.exp (-(c_gain * β / 4)) < 1)
        (U U₀ : Link4D Nf → G),
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
              Φ Vc U -
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
              Φ Vc U₀| ≤
          2 * BΦ * (Real.exp (2 * δ_max) - 1 + 2 * (g * Real.exp (-(c_gain * β / 4)))) ^ J := by
  obtain ⟨_, _, r_sf, r_plaq, r_align, hrsf_pos, hrm100, hrm_lt, hrplaq_pos, hralign_pos,
      _, _, _, _, _, hann_w⟩ := choose_shield_radii_oswp3 L ha_pos
  obtain ⟨D₀, c_gain, T_c_max, β_c, hD₀_pos, hcg_pos, hTc_pos, hβc_1, hjrw⟩ :=
    strideGroups_jointRough_allOutsides_freeOfSlice_le_pow L ha_pos ha_max
      hrsf_pos hrm_lt hrplaq_pos hralign_pos
  refine ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c,
    hrsf_pos, hrm100, hrplaq_pos, hralign_pos, hD₀_pos, hcg_pos, hTc_pos, hβc_1, ?_⟩
  intro Nc Nf _ _ hNf z₀ n idx h0 hstep J g hg₀ hg S _ hS_nest
    Vc T_c hTc_nn hTc_le hVc₀ hVc β hβ Φ BΦ δ_max hΦ_m hΦ_bd hΦ_reads hδ_max hδ_le hp_lt U U₀
  have hβ_nn : 0 ≤ β := (zero_le_one.trans hβc_1).trans hβ
  have hg_nn : 0 ≤ g := (Nat.cast_nonneg _).trans hg₀
  have hp_nn : 0 ≤ g * Real.exp (-(c_gain * β / 4)) := mul_nonneg hg_nn (Real.exp_pos _).le
  have h0_1 : 1 ≤ idx 0 := by omega
  have hinc : ∀ j : ℕ, idx j < idx (j + 1) := fun j ↦ by have := hstep j; omega
  have hidx_mono : Monotone idx := monotone_nat_of_le_succ fun j ↦ (hinc j).le
  let S_seq := nestedBallAnnulusLinkSlice4D hNf z₀ n idx
  have hmono_seq := nestedBallAnnulusLinkSlice4D_mono hNf z₀ n h0_1 hinc
  have hreg : ∀ {m m' : ℕ}, m ≤ m' → ∀ w : NonTreeLink4D Nc Nf,
      fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ n idx m →
      fineBlock4D hNf w.1.1 ∈ nestedBallAnnulusBlockRegion4D z₀ n idx m' :=
    fun {m m'} hm w hw ↦ (nested_of_step S_seq hmono_seq hm w.1 ⟨w.2, hw⟩).2
  let S' : ℕ → Link4D Nf → Prop := fun m e ↦ if m ≤ 3 * J then S_seq m e else S e
  let hdecS' : ∀ m, DecidablePred (S' m) :=
    fun m e ↦ by dsimp only [S']; exact inferInstance
  have hS'_mono : ∀ (m : ℕ) (e : Link4D Nf), S' m e → S' (m + 1) e := fun m e hm ↦ by
    dsimp only [S'] at hm ⊢
    by_cases h1 : m + 1 ≤ 3 * J
    · have h0m : m ≤ 3 * J := Nat.le_of_succ_le h1
      simp only [h0m, h1, ↓reduceIte] at hm ⊢
      exact hmono_seq m e hm
    · simp only [h1, ↓reduceIte]
      by_cases h0m : m ≤ 3 * J
      · simp only [h0m, ↓reduceIte] at hm
        have heq : m = 3 * J := by omega
        rw [heq] at hm
        exact hS_nest e hm
      · simp only [h0m, ↓reduceIte] at hm
        exact hm
  have hS'_top : ∀ (m : ℕ) (e : Link4D Nf), S' m e → S e := fun m e hm ↦ by
    dsimp only [S'] at hm
    by_cases h0m : m ≤ 3 * J
    · simp only [h0m, ↓reduceIte] at hm
      exact hS_nest e (nested_of_step S_seq hmono_seq h0m e hm)
    · simp only [h0m, ↓reduceIte] at hm
      exact hm
  let T := stepSetClassTower G L.carrier.continuous_wilsonPlaq (a_ker * β) β Vc
    S' hS'_mono S hS'_top U₀
  have hTE_top : ∀ (f : (Link4D Nf → G) → ℝ) (U' : Link4D Nf → G),
      T.E (3 * J + 1) f U' =
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
          f Vc U' :=
    fun f U' ↦ stepSetCondExpect_congr_set G L.carrier.wilsonPlaq (a_ker * β) β
      (S' (3 * J + 1)) S
      (fun e ↦ by
        have hnot : ¬ (3 * J + 1 ≤ 3 * J) := by omega
        dsimp only [S']; simp only [hnot, ↓reduceIte]) f Vc U'
  have hTE_low : ∀ m : ℕ, m ≤ 3 * J → ∀ (f : (Link4D Nf → G) → ℝ) (U' : Link4D Nf → G),
      T.E m f U' =
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
          (regNonTreeLinkSet hNf (nestedBallAnnulusBlockRegion4D z₀ n idx m)) f Vc U' :=
    fun m hm f U' ↦ stepSetCondExpect_congr_set G L.carrier.wilsonPlaq (a_ker * β) β (S' m)
      (regNonTreeLinkSet hNf (nestedBallAnnulusBlockRegion4D z₀ n idx m))
      (fun e ↦ (ite_eq_left hm : S' m e = S_seq m e).to_iff) f Vc U'
  have hΦ_adm : T.Adm Φ := ⟨hΦ_m, BΦ, hΦ_bd⟩
  let χ : ℕ → (Link4D Nf → G) → ℝ := fun k ↦
    strideAnnulusGroupCutoff4D L hNf z₀ n (idx k) Vc r_sf r_plaq r_align
  have hχ_mr := fun k : ℕ ↦ strideAnnulusGroupCutoff4D_measurable_and_range L hNf z₀ n
    (idx k) Vc hrsf_pos hrm_lt r_plaq r_align
  have hχ_adm : ∀ k : ℕ, T.Adm (χ k) := fun k ↦
    ⟨(hχ_mr k).1, 1, fun U' ↦ by
      rw [abs_of_nonneg ((hχ_mr k).2 U').1]; exact ((hχ_mr k).2 U').2⟩
  have hratio : ∀ (j : ℕ), j + 3 ≤ 3 * J → ∀ (F : (Link4D Nf → G) → ℝ) (BF : ℝ),
      Measurable F → (∀ U', |F U'| ≤ BF) → (∀ U', 0 ≤ F U') →
      ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (j + 1)) F →
      ∃ μ ≥ 0, ∀ ω₀ : Link4D Nf → G,
        Real.exp (-δ_max) * μ * T.E (j + 3) (χ j) ω₀ ≤
            T.E (j + 3) (fun ω ↦ F ω * χ j ω) ω₀ ∧
          T.E (j + 3) (fun ω ↦ F ω * χ j ω) ω₀ ≤
            Real.exp δ_max * μ * T.E (j + 3) (χ j) ω₀ := by
    intro j hj F BF hF_m hF_b hF_nn hF_reads
    have hsub : ∀ e : Link4D Nf,
        nestedBallAnnulusLinkSlice4D hNf z₀ n idx (j + 2) e → S' (j + 3) e := fun e he ↦ by
      dsimp only [S']; simp only [hj, ↓reduceIte]
      exact hmono_seq (j + 2) e he
    obtain ⟨_, _, _, _, μ, hμ_nn, hμ_bd⟩ := hann_w hNf z₀ n h0_1 hinc j Vc F (S' (j + 3))
      ha_max hβ_nn hF_m hF_b hF_nn (fun h ↦ hF_reads _ _ h) hsub
    refine ⟨μ, hμ_nn, fun ω₀ ↦ ?_⟩
    have hE_nn : 0 ≤ T.E (j + 3) (χ j) ω₀ :=
      T.E_nonneg (j + 3) (hχ_adm j) (fun x ↦ ((hχ_mr j).2 x).1) ω₀
    exact twoSided_weaken (hδ_le j (by omega)) hμ_nn hE_nn (hμ_bd ω₀)
  have hloc : ∀ i : ℕ, i ≤ J → ReadsTreeGaugeOn hNf
      (nestedBallAnnulusBlockRegion4D z₀ n idx (3 * i + 1)) (T.E (3 * i) Φ) := by
    intro i hi U₁ U₂ hag
    have hle : 3 * i ≤ 3 * J := by omega
    have hΦ_r : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (3 * i + 1)) Φ :=
      hΦ_reads.mono fun w hw ↦ hreg (by omega) w hw
    have h := readsTreeGaugeOn_stepSetCondExpect_regNonTree G hNf
      L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj (a_ker * β) β
      (nestedBallAnnulusBlockRegion4D z₀ n idx (3 * i))
      (nestedBallAnnulusBlockRegion4D z₀ n idx (3 * i + 1))
      (regCollar2_nestedRegion_subset_succ z₀ n h0_1 hinc (3 * i)) hΦ_r Vc U₁ U₂ hag
    rw [hTE_low (3 * i) hle Φ U₁, hTE_low (3 * i) hle Φ U₂]
    exact h
  have hrat_abs : ∀ i < J, ∀ lo : ℝ, (∀ ω, lo ≤ T.E (3 * i) Φ ω) →
      ∃ μ : ℝ, 0 ≤ μ ∧ ∀ ω,
        Real.exp (-δ_max) * μ * T.E (3 * (i + 1)) (χ (3 * i)) ω ≤
            T.E (3 * (i + 1)) (fun ω' ↦ (T.E (3 * i) Φ ω' - lo) * χ (3 * i) ω') ω ∧
          T.E (3 * (i + 1)) (fun ω' ↦ (T.E (3 * i) Φ ω' - lo) * χ (3 * i) ω') ω ≤
            Real.exp δ_max * μ * T.E (3 * (i + 1)) (χ (3 * i)) ω := by
    intro i hi lo hlo
    have e3 : 3 * (i + 1) = 3 * i + 3 := by omega
    rw [e3]
    obtain ⟨hEm, BE, hBE⟩ := T.adm_E (3 * i) hΦ_adm
    obtain ⟨μ, hμ, hμb⟩ := hratio (3 * i) (by omega) (fun ω' ↦ T.E (3 * i) Φ ω' - lo)
      (BE + |lo|) (hEm.sub measurable_const)
      (fun U' ↦ (abs_sub _ _).trans (add_le_add (hBE U') le_rfl))
      (fun U' ↦ by linarith [hlo U'])
      (fun U₁ U₂ hag ↦ by
        have h := hloc i hi.le U₁ U₂ hag
        change T.E (3 * i) Φ U₁ - lo = T.E (3 * i) Φ U₂ - lo
        rw [h])
    exact ⟨μ, hμ, hμb⟩
  have hclean : ∀ i < J, ∀ ω : Link4D Nf → G,
      1 - g * Real.exp (-(c_gain * β / 4)) ≤ T.E (3 * (i + 1)) (χ (3 * i)) ω := by
    intro i hi ω
    have e3 : 3 * (i + 1) = 3 * i + 1 + 2 := by omega
    rw [e3]
    have hidx1 : D₀ + 2 ≤ idx (3 * i + 1) := h0.trans (hidx_mono (Nat.zero_le _))
    have hS₀' : ∀ e : Link4D Nf, e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
        fineBlock4D hNf e.1 ∈ regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
          (concentricBlockAnnulus4D z₀ 0 (n + 1))) →
        regNonTreeLinkSet hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (3 * i + 1 + 2)) e :=
      fun e hnt he ↦ ⟨hnt, regCollarD0_ball_subset_nestedRegion z₀ n (3 * i + 1) hidx1 he⟩
    have hS' : ∀ i' < 3 * i + 1, ∀ e : Link4D Nf,
        e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) →
        fineBlock4D hNf e.1 ∈ regCollarBlocks Nc D₀ (regCollarBlocks Nc 3
          (strideShellGroup4D z₀ n (idx i'))) →
        regNonTreeLinkSet hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (3 * i + 1 + 2)) e :=
      fun i' hi' e hnt he ↦ ⟨hnt, regCollarD0_group_subset_nestedRegion z₀ n (3 * i + 1)
        ((Nat.add_le_add_right (hidx_mono (by omega : i' ≤ 3 * i)) (D₀ + 2)).trans
          (hstep (3 * i))) he⟩
    obtain ⟨q₀, _, h2q₀, hrange, _⟩ := hjrw hNf z₀ n h0 hstep (3 * i + 1) hg₀
      (fun i' hi' ↦ hg i' (by omega))
      (regNonTreeLinkSet hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (3 * i + 1 + 2)))
      hS₀' hS' Vc hTc_nn hTc_le hVc₀ (fun i' hi' ↦ hVc i' (by omega)) hβ ω
    have h1 := hrange (3 * i) (3 * i + 1) (Nat.le_succ _) le_rfl
    rw [Nat.add_sub_cancel_left, pow_one] at h1
    have hsingle : roughRangeProd χ (3 * i) (3 * i + 1) = fun ω' ↦ 1 - χ (3 * i) ω' := by
      funext ω'
      unfold roughRangeProd
      rw [Nat.Ico_succ_singleton, Finset.prod_singleton]
    have h1' : stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
        (regNonTreeLinkSet hNf (nestedBallAnnulusBlockRegion4D z₀ n idx (3 * i + 1 + 2)))
        (fun ω' ↦ 1 - χ (3 * i) ω') Vc ω ≤ g * (2 * q₀) := by
      rw [← hsingle]
      exact h1
    have h2 : T.E (3 * i + 1 + 2) (fun ω' ↦ 1 - χ (3 * i) ω') ω ≤ g * (2 * q₀) := by
      rw [hTE_low (3 * i + 1 + 2) (by omega) _ ω]
      exact h1'
    have h3 : T.E (3 * i + 1 + 2) (fun ω' ↦ 1 - χ (3 * i) ω') ω =
        1 - T.E (3 * i + 1 + 2) (χ (3 * i)) ω := by
      rw [T.E_sub (3 * i + 1 + 2) (T.adm_const 1) (hχ_adm (3 * i)) ω, T.E_const]
    have h4 : g * (2 * q₀) ≤ g * Real.exp (-(c_gain * β / 4)) :=
      mul_le_mul_of_nonneg_left h2q₀ hg_nn
    linarith
  have hfin := classTower_product_contraction_abs T (fun i ↦ 3 * i)
    (fun i ↦ by omega) J (χ := fun i ↦ χ (3 * i))
    hδ_max hp_nn hp_lt hΦ_adm hΦ_bd (fun i _ ↦ hχ_adm (3 * i))
    (fun i _ ↦ (hχ_mr (3 * i)).2) hrat_abs hclean (3 * J + 1)
    (by omega) U
  rw [hTE_top Φ U] at hfin
  exact hfin

/-! ## Section 3 (`PSG3`). The covariance with an observable off the groups -/

/-- **`PSG3` (`oneRung_strideGroups_productShield_cov_all_outsides`).** Under the hypotheses of
    `PSG2`: the covariance of `Φ` with any bounded measurable observable that no patch of the
    slice `S` changes is at most twice the bound of `PSG2` times the bound of the observable,
    under the one-rung mean of every slice that holds `S` and at every outside. -/
theorem oneRung_strideGroups_productShield_cov_all_outsides
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf r_plaq r_align : ℝ) (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < r_sf ∧ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      0 < r_plaq ∧ 0 < r_align ∧
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (n : ℕ) {idx : ℕ → ℕ}
        (_h0 : D₀ + 2 ≤ idx 0) (_hstep : ∀ j : ℕ, idx j + (D₀ + 2) ≤ idx (j + 1))
        (J : ℕ) {g : ℝ}
        (_hg₀ : ((regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1))).card : ℝ) ≤ g)
        (_hg : ∀ i < 3 * J,
          ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))).card : ℝ) ≤ g)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_nest : ∀ e : Link4D Nf,
          nestedBallAnnulusLinkSlice4D hNf z₀ n idx (3 * J) e → S e)
        (Vc : Link4D Nc → G) {T_c : ℝ} (_hTc_nn : 0 ≤ T_c) (_hTc_le : T_c ≤ T_c_max)
        (_hVc₀ : ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (concentricBlockAnnulus4D z₀ 0 (n + 1))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        (_hVc : ∀ i < 3 * J, ∀ P_c : Plaquette4D Nc,
          P_c.1 ∈ regCollarBlocks Nc (D₀ + 4) (regCollarBlocks Nc 3
            (strideShellGroup4D z₀ n (idx i))) →
          pairDeficit L.carrier.rep 1 (plaquetteHolonomy4D Vc P_c) ≤ T_c)
        {β : ℝ} (_hβ : β_c ≤ β)
        (Φ : (Link4D Nf → G) → ℝ) {BΦ δ_max : ℝ}
        (_hΦ_m : Measurable Φ) (_hΦ_bd : ∀ U' : Link4D Nf → G, |Φ U'| ≤ BΦ)
        (_hΦ_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1) Φ)
        (_hδ_max : 0 ≤ δ_max)
        (_hδ_le : ∀ k < 3 * J,
          let r_in := idx k * (n + 9)
          let D_k := annulusShellDim4D L hNf z₀ r_in (n + 1)
          let κ_m := kappaStapledChart L a_ker β
          let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
          let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
          2 * (chainSlopeConst κ_m ℓ_c lam_k n * (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf))) ≤
            δ_max)
        (_hp_lt : g * Real.exp (-(c_gain * β / 4)) < 1)
        (S' : Link4D Nf → Prop) [DecidablePred S']
        (_hSS' : ∀ e : Link4D Nf, S e → S' e)
        (Ψ' : (Link4D Nf → G) → ℝ) {B' : ℝ}
        (_hΨ'_m : Measurable Ψ') (_hΨ'_b : ∀ U' : Link4D Nf → G, |Ψ' U'| ≤ B')
        (_hΨ'_off : ∀ (U' : Link4D Nf → G) (u : Subtype S → G),
          Ψ' (patchLinks S u U') = Ψ' U')
        (U : Link4D Nf → G),
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
              (fun U' ↦ Φ U' * Ψ' U') Vc U -
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
                Φ Vc U *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
                Ψ' Vc U| ≤
          2 * (2 * BΦ *
            (Real.exp (2 * δ_max) - 1 + 2 * (g * Real.exp (-(c_gain * β / 4)))) ^ J) * B' := by
  obtain ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, h7, h8,
      hsh⟩ := oneRung_strideGroups_productShield_all_outsides L ha_pos ha_max
  refine ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  intro Nc Nf _ _ hNf z₀ n idx h0 hstep J g hg₀ hg S _ hS_nest
    Vc T_c hTc_nn hTc_le hVc₀ hVc β hβ Φ BΦ δ_max hΦ_m hΦ_bd hΦ_reads hδ_max hδ_le hp_lt
    S' _ hSS' Ψ' B' hΨ'_m hΨ'_b hΨ'_off U
  exact stepSetCondExpect_cov_le_of_pinned G L.carrier.continuous_wilsonPlaq (a_ker * β) β
    S S' hSS' hΦ_m hΨ'_m hΦ_bd hΨ'_b Vc hΨ'_off
    (fun U' ↦ hsh hNf z₀ n h0 hstep J hg₀ hg S hS_nest Vc hTc_nn hTc_le hVc₀ hVc hβ
      Φ hΦ_m hΦ_bd hΦ_reads hδ_max hδ_le hp_lt U' U) U

/-! ## Section 4 (`PSG4`). The Hessian kernel across `3 J` stride groups, in product form -/

/-- **`PSG4` (`hessKernel_strideGroups_productDecay`).** THE ENTRY OF THE HESSIAN KERNEL OF THE
    INTEGRATED SLICE ACROSS `3 J` STRIDE GROUPS, IN PRODUCT FORM, at the unit coarse field,
    along every tangent vector of the matrix range: for a coarse link `e'` whose two blocks lie
    off a slice that holds the nested slice of the index `3 J` around `z₀`, the entry at
    `(z₀, μ)` and `e'` is at most `2 (2 B (e^{2 δ_max} − 1 + 2 p)^J) B`,
    `B = |a_ker β| entrySum X`. -/
theorem hessKernel_strideGroups_productDecay
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (r_sf r_plaq r_align : ℝ) (D₀ : ℕ) (c_gain T_c_max β_c : ℝ),
      0 < r_sf ∧ Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 100 ∧
      0 < r_plaq ∧ 0 < r_align ∧
      0 < D₀ ∧ 0 < c_gain ∧ 0 < T_c_max ∧ 1 ≤ β_c ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) (n : ℕ) {idx : ℕ → ℕ}
        (_h0 : D₀ + 2 ≤ idx 0) (_hstep : ∀ j : ℕ, idx j + (D₀ + 2) ≤ idx (j + 1))
        (J : ℕ) {g : ℝ}
        (_hg₀ : ((regCollarBlocks Nc 3 (concentricBlockAnnulus4D z₀ 0 (n + 1))).card : ℝ) ≤ g)
        (_hg : ∀ i < 3 * J,
          ((regCollarBlocks Nc 3 (strideShellGroup4D z₀ n (idx i))).card : ℝ) ≤ g)
        (S : Link4D Nf → Prop) [DecidablePred S]
        (_hS_nest : ∀ e : Link4D Nf,
          nestedBallAnnulusLinkSlice4D hNf z₀ n idx (3 * J) e → S e)
        {β : ℝ} (_hβ : β_c ≤ β)
        (X : rangeTangent L) {δ_max : ℝ}
        (_hδ_max : 0 ≤ δ_max)
        (_hδ_le : ∀ k < 3 * J,
          let r_in := idx k * (n + 9)
          let D_k := annulusShellDim4D L hNf z₀ r_in (n + 1)
          let κ_m := kappaStapledChart L a_ker β
          let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
          let lam_k := (72 * Real.sqrt (L.repDim : ℝ) * β +
            480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_k 0 : ℝ)
          2 * (chainSlopeConst κ_m ℓ_c lam_k n * (Real.sqrt (D_k (n + 1) : ℝ) * (2 * r_sf))) ≤
            δ_max)
        (_hp_lt : g * Real.exp (-(c_gain * β / 4)) < 1)
        (e' : Link4D Nc)
        (_he'_off : ∀ ℓ' : Link4D Nf,
          (fineBlock4D hNf ℓ'.1 = e'.1 ∨ fineBlock4D hNf ℓ'.1 = shiftSite4D e'.1 e'.2) →
          ¬ S ℓ')
        (_hne : e' ≠ ((z₀, μ) : Link4D Nc)),
        |hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
            ((z₀, μ) : Link4D Nc) e'| ≤
          2 * (2 * (|a_ker * β| * entrySum (X.1 * 1)) *
            (Real.exp (2 * δ_max) - 1 + 2 * (g * Real.exp (-(c_gain * β / 4)))) ^ J) *
            (|a_ker * β| * entrySum (X.1 * 1)) := by
  obtain ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, h7, h8,
      hcov⟩ := oneRung_strideGroups_productShield_cov_all_outsides L ha_pos ha_max
  refine ⟨r_sf, r_plaq, r_align, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ n idx h0 hstep J g hg₀ hg S _ hS_nest β hβ X δ_max
    hδ_max hδ_le hp_lt e' he'_off hne
  have hplaq : ∀ P_c : Plaquette4D Nc,
      pairDeficit L.carrier.rep 1
        (plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) P_c) ≤ 0 := fun P_c ↦ by
    have h1' : plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) P_c = 1 := by
      simp [plaquetteHolonomy4D]
    rw [h1', pairDeficit_self]
  have hΨc : Continuous (fun U_H : Link4D Nf → carrierRange L ↦
      stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) U_H ((z₀, μ) : Link4D Nc) 1) :=
    continuous_stapledLinkAct_fineField (continuous_trPair L (X.1 * 1)) (a_ker * β)
      ((z₀, μ) : Link4D Nc) 1
  have hΦc : Continuous (fun U' : Link4D Nf → G ↦
      stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) (fun ℓ ↦ carrierOnto L (U' ℓ))
        ((z₀, μ) : Link4D Nc) 1) :=
    hΨc.comp (continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp (continuous_apply ℓ))
  have hΦ'c : Continuous (fun U' : Link4D Nf → G ↦
      stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) (fun ℓ ↦ carrierOnto L (U' ℓ)) e' 1) :=
    (continuous_stapledLinkAct_fineField (continuous_trPair L (X.1 * 1)) (a_ker * β) e' 1).comp
      (continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp (continuous_apply ℓ))
  have hΦ_reads : ReadsTreeGaugeOn hNf (nestedBallAnnulusBlockRegion4D z₀ n idx 1)
      (fun U' : Link4D Nf → G ↦
        stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) (fun ℓ ↦ carrierOnto L (U' ℓ))
          ((z₀, μ) : Link4D Nc) 1) :=
    readsTreeGaugeOn_corePickup L hNf z₀ _
      (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩)
      (fun U_H : Link4D Nf → carrierRange L ↦
        stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) U_H ((z₀, μ) : Link4D Nc) 1)
      (fun {U₁ U₂} hU ↦ stapledLinkAct_congr_of_twoBlocks hNf (trPair L (X.1 * 1)) (a_ker * β)
        ((z₀, μ) : Link4D Nc) (fun e he ↦ hU e (by
          rcases he with he | he
          · have he' : fineBlock4D hNf e.1 = z₀ := he
            rw [he', siteInfDist_self]
            omega
          · have he' : fineBlock4D hNf e.1 = shiftSite4D z₀ μ := he
            rw [he']
            exact siteInfDist_shiftSite4D_le_one z₀ μ)) 1)
      (fun γ hγ U' ↦ stapledLinkAct_carrierOnto_gauge L hNf (trPair L (X.1 * 1)) (a_ker * β)
        γ hγ U' ((z₀, μ) : Link4D Nc) 1)
  have hdec := hcov hNf z₀ n h0 hstep J hg₀ hg S hS_nest (fun _ ↦ 1)
    (T_c := 0) le_rfl h7.le (fun P_c _ ↦ hplaq P_c) (fun _ _ P_c _ ↦ hplaq P_c) hβ
    (fun U' : Link4D Nf → G ↦
      stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) (fun ℓ ↦ carrierOnto L (U' ℓ))
        ((z₀, μ) : Link4D Nc) 1)
    (BΦ := |a_ker * β| * entrySum (X.1 * 1)) hΦc.measurable
    (fun U' ↦ abs_stapledLinkAct_le (fun g' ↦ abs_trPair_le L (X.1 * 1) g') (a_ker * β) _
      ((z₀, μ) : Link4D Nc) 1)
    hΦ_reads hδ_max hδ_le hp_lt (fun _ ↦ True) (fun _ _ ↦ trivial)
    (fun U' ↦
      stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) (fun ℓ ↦ carrierOnto L (U' ℓ)) e' 1)
    (B' := |a_ker * β| * entrySum (X.1 * 1)) hΦ'c.measurable
    (fun U' ↦ abs_stapledLinkAct_le (fun g' ↦ abs_trPair_le L (X.1 * 1) g') (a_ker * β) _ e' 1)
    (fun U' u ↦ stapledLinkAct_congr_of_twoBlocks hNf (trPair L (X.1 * 1)) (a_ker * β) e'
      (fun ℓ' hℓ' ↦ by
        rw [patchLinks_of_neg S u U' (he'_off ℓ' hℓ')]) 1)
    (fun _ ↦ 1)
  rw [hessKernel_offDiag_eq_oneRung L (a_ker * β) β X ((z₀, μ) : Link4D Nc) e' hne
    (fun _ ↦ 1), abs_neg]
  exact hdec

end

end Aperanton.OneRungShieldInProductFormAcrossCleanStrideGroups4D
