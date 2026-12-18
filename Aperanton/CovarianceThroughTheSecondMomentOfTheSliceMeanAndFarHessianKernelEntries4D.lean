/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KernelForceVarianceAndHessianKernelEntriesOfTheOrderOfTheSharpness4D

/-!
# The covariance through the second moment of the slice mean, and the entries of the
# Hessian kernel

Namespace `Aperanton.CovarianceThroughTheSecondMomentOfTheSliceMeanAndFarHessianKernelEntries4D`.

Under the one-rung mean of a slice, the covariance of two bounded functions is the mean of
their covariance inside a smaller slice plus the covariance of their two means over the
smaller slice; the square of the second term is at most the second moment of the slice mean
of the one about any number times the second moment of the other about any number. With the
shield of one ball and the second moment of a kernel force: beyond the ball the square of an
entry of the Hessian kernel of the integrated slice is at most the square of the shield's
bound times the second moment of one kernel force, and every off-diagonal entry differs from
minus the mean of the covariance of the two forces inside the ball by at most that much.

## What it binds

The one-rung conditional mean `stepSetCondExpect` over a set of fine links (root 894), with its
rules on bounded measurable functions (root 914: the constant, the sum, the constant multiple,
the order, the tower rule) and the pull-out of a function that a patch of the slice does not
change (root 922); the shield of one ball for a two-block pickup at every outside, with pockets
(root 1051, `oneRung_twoBlockCore_shield_all_outsides`); the kernel force
`stapledLinkAct (trPair L A) a U_H e 1` of a coarse link with its three properties (root 1052);
the second moment of a kernel force at every outside (root 1191,
`kernelForce_secondMoment_all_outsides`); the Hessian kernel `hessKernel` of the integrated
slice as a covariance of two kernel forces under the one-rung mean of the whole lattice (root
1054, `hessKernel_offDiag_eq_oneRung`).

## What it proves

* `CSQ0` (`stepSetCondExpect_nonneg`, `stepSetCondExpect_sub`, `stepSetCondExpect_mul_sq_le`,
  `stepSetCondExpect_sq_sub_const`, `stepSetCondExpect_sq_sub_const_nonneg`,
  `stepSetCondExpect_sub_const_sq_le`, `stepSetCondExpect_sq_sub_const_le_of_abs_le`,
  `stepSetCondExpect_mul_sub_const`, `stepSetCondExpect_cov_sq_le`,
  `stepSetCondExpect_cov_sub_mean_centred_sq_le`). The one-rung mean of a nonnegative function
  is nonnegative; the mean of a difference; THE CAUCHY-SCHWARZ INEQUALITY OF THE ONE-RUNG
  MEAN; the second moment about a number in the mean of the square and the mean, its sign, and
  its bound from a bound of the distance; the square of the distance of the mean from a number
  is at most the second moment about it; THE SQUARE OF A COVARIANCE UNDER THE ONE-RUNG MEAN IS
  AT MOST THE PRODUCT OF THE SECOND MOMENTS OF THE TWO FUNCTIONS ABOUT ANY TWO NUMBERS; the
  covariance is the mean of the centred product `(f - p) (h - q)` up to the distance of the
  mean of `f` from `p` times the root of the second moment of `h` about `q`.
* `CSQ1` (`stepSetCondExpect_cov_eq_cov_sliceMean`,
  `stepSetCondExpect_cov_sq_le_of_sliceMean`, `stepSetCondExpect_cov_sq_le_of_pinned`). For a
  slice `S` that holds `S_a` and a `Ψ` that a patch of `S_a` does not change: the covariance of
  `Φ` and `Ψ` under the mean of `S` IS the covariance of the slice mean of `Φ` over `S_a` and
  `Ψ`; its square is at most the second moment of that slice mean about any number `c` times
  the second moment of `Ψ` about any number `d`; and, FROM a bound `ε` of the distance of the
  slice mean from `c` at every outside, at most `ε²` times the second moment of `Ψ` about `d`.
* `CSQ2` (`stepSetCondExpect_cov_eq_mean_sliceCov_add_cov_sliceMeans`,
  `stepSetCondExpect_cov_sub_mean_sliceCov_sq_le`,
  `stepSetCondExpect_cov_sub_mean_sliceCov_sq_le_of_pinned`). For a slice `S` that holds `S_a`
  and ANY two bounded measurable functions: THE LAW OF TOTAL COVARIANCE (the covariance under
  the mean of `S` is the mean of the covariance under the mean of `S_a` plus the covariance of
  the two slice means); the square of the covariance less the mean of the slice covariance is
  at most the second moment of the slice mean of `Φ` about `c` times the second moment of `Ψ`
  about `d`; and the form FROM a bound `ε` of the distance of the slice mean of `Φ` from `c`.
* `CSQ3` (`kernelForce_sliceMean_pinned_all_outsides`,
  `kernelForce_cov_sq_decay_all_outsides`, `kernelForce_cov_sub_mean_ballCov_sq_le`). The
  slice mean of the kernel force of a coarse link over a slice that holds one ball is within
  the shield's bound of its reference pickup at every outside (root 1051's shield, read on the
  kernel force); hence the two laws of `CSQ1` and `CSQ2` for a kernel force with the shield's
  bound in the place of `ε`: with an observable off the ball's slice, and with any observable.
* `CSQ4` (`hessKernel_sq_le_of_sliceMean_secondMoment`, `hessKernel_sq_le_beyond_oneBall`,
  `hessKernel_add_mean_ballCov_sq_le`). FROM a bound `M₂` of the second moment of the slice
  mean of the force of `e` about a number and a bound `V` of the second moment of the force of
  `e'` about a number: `hessKernel e e' ^ 2 ≤ M₂ V`. With no hypothesis: beyond one ball the
  square of the entry is at most the square of the shield's bound of the cushion `m` times the
  bound of root 1191 of the second moment of the force of `e'` at any cushion `m'`. With no
  hypothesis and for EVERY other coarse link `e'`: the entry plus the mean over the outsides
  of the covariance of the two forces inside the ball is, in square, at most the same product.

## How it meets the other roots

Root 1051's `stepSetCondExpect_cov_le_of_pinned` bounds the covariance by `2 ε sup|Ψ|`, and
root 1057 reads it on two kernel forces: `ε` and `sup|Ψ|` are each of the order of the
sharpness `a_ker β`, so the bound of a far entry is of the order of its square. `CSQ1` puts
the root of the second moment of `Ψ` in the place of `2 sup|Ψ|`. By root 1191 that second
moment is of the order of the sharpness, so `hessKernel_sq_le_beyond_oneBall` bounds a far
entry by the shield's bound times the root of a number of the order of the sharpness: the
power `3/2` in the place of the power `2`, with the decay of the shield.

Roots 1192, 1193 and 1195 bound, at one clean exterior of a ball, the covariance under the
chart density of the ball of a pickup of the core with a pickup of a block of outer shells by
the product of their two Lipschitz constants over the modulus, times the contraction of the
shells between: the order `a_ker β` with decay. Roots 1196 and 1197 carry that bound to the
one-rung mean at every outside, with pockets, for two pickups that are Lipschitz in their
charts; the dependence on the exterior enters root 1197's bound as the shield's slope of the
core pickup times the supremum of the outer pickup. `CSQ2` is a statement about that
dependence for ANY second observable: the covariance under the mean of the whole lattice is
the mean over the outsides of the covariance inside the ball plus the covariance of the two
ball means, and the second term is at most the shield's bound of the pickup of the core times
the root of the second moment of the other observable, whatever it reads.
`hessKernel_add_mean_ballCov_sq_le` reads it on the Hessian kernel. The order `a_ker β` with
decay for the entries themselves, up to a radius of the order of `β`, is roots 1198 and 1199
(root 1197 read on two kernel forces). Root 1197's rules
`stepSetCondExpect_sub_const` and
`stepSetCondExpect_centred_mul` are the cases of a constant second function and of `q = 0` of
`stepSetCondExpect_sub` and `stepSetCondExpect_mul_sub_const` here; the two modules were
written the same day and neither imports the other.

## Its strength

`CSQ0`, `CSQ1` and `CSQ2` hold on every compact group, for every sharpness, coupling, coarse
field, slices and bounded measurable functions, at every outside. `CSQ3` and the second and
third statements of `CSQ4` hold with no hypothesis beyond `0 < a_ker ≤ 1 / (10¹⁷ d²)` and a
threshold of the coupling; their bounds are the explicit bounds of roots 1051 and 1191, at
every cushion. The first statement of `CSQ4` is a reduction: its two bounds are hypotheses.
The bounds of `CSQ3` and `CSQ4` decay in the cushion `m` only while the pocket term
`(2 (m + 1) + 9)⁴ exp(−c β / 4)` is the smaller one.

## The domain of the theorems

`CSQ0`, `CSQ1`, `CSQ2`: every compact second countable Hausdorff group. `CSQ3`: every compact
connected simple Lie group, every doubled four-dimensional torus, every coarse field with
small plaquettes around the ball. `CSQ4`: the same groups and tori, the unit coarse field.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceThroughTheSecondMomentOfTheSliceMeanAndFarHessianKernelEntries4D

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
open Aperanton.KernelForceVarianceAndHessianKernelEntriesOfTheOrderOfTheSharpness4D

noncomputable section

/-! ## Section 0 (`CSQ0`). The one-rung mean: Cauchy-Schwarz and the square of a covariance -/

/-- The arithmetic of the Cauchy-Schwarz inequality: a quadratic in `t` that is nonnegative at
    every `t` has a nonpositive discriminant. -/
private lemma sq_le_mul_of_quadratic_nonneg_csq {A B C : ℝ} (hA : 0 ≤ A)
    (h : ∀ t : ℝ, 0 ≤ C + 2 * t * B + t ^ 2 * A) : B ^ 2 ≤ C * A := by
  rcases hA.eq_or_lt with hA0 | hApos
  · have hB : B = 0 := by
      by_contra hB
      have h1 := h (-(C + 1) / (2 * B))
      have h2 : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by
        field_simp
      rw [h2, ← hA0, mul_zero, add_zero] at h1
      linarith only [h1]
    rw [hB, ← hA0]
    norm_num
  · have h1 := h (-B / A)
    have h2 : C + 2 * (-B / A) * B + (-B / A) ^ 2 * A = C - B ^ 2 / A := by
      field_simp
      ring
    rw [h2] at h1
    have h3 : B ^ 2 / A ≤ C := by linarith only [h1]
    exact (div_le_iff₀ hApos).mp h3

/-- **`CSQ0` (`stepSetCondExpect_nonneg`).** The one-rung mean of a nonnegative bounded
    measurable function is nonnegative. -/
theorem stepSetCondExpect_nonneg (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {f : (Link4D Nf → G) → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ U, |f U| ≤ B)
    (hnn : ∀ U, 0 ≤ f U) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    0 ≤ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U := by
  have h := stepSetCondExpect_mono G hs a β S (h₁ := fun _ ↦ (0 : ℝ)) (h₂ := f)
    measurable_const hf (B₁ := 0) (fun _ ↦ le_of_eq abs_zero) hb hnn Vc U
  rwa [stepSetCondExpect_const G hs a β S 0 Vc U] at h

/-- **`CSQ0` (`stepSetCondExpect_sub`).** The one-rung mean of a difference of two bounded
    measurable functions is the difference of their one-rung means. -/
theorem stepSetCondExpect_sub (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {h₁ h₂ : (Link4D Nf → G) → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    {B₁ B₂ : ℝ} (hb₁ : ∀ U, |h₁ U| ≤ B₁) (hb₂ : ∀ U, |h₂ U| ≤ B₂)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ h₁ U' - h₂ U') Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h₁ Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h₂ Vc U := by
  have hfun : (fun U' : Link4D Nf → G ↦ h₁ U' - h₂ U') =
      fun U' ↦ h₁ U' + (-1 : ℝ) * h₂ U' := by
    funext U'
    ring
  have hn_m : Measurable (fun U' : Link4D Nf → G ↦ (-1 : ℝ) * h₂ U') := hh₂.const_mul _
  have hn_b : ∀ U' : Link4D Nf → G, |(-1 : ℝ) * h₂ U'| ≤ B₂ := fun U' ↦ by
    rw [neg_one_mul, abs_neg]
    exact hb₂ U'
  rw [hfun, stepSetCondExpect_add G hs a β S hh₁ hn_m hb₁ hn_b Vc U,
    stepSetCondExpect_const_mul G s a β S (-1) h₂ Vc U]
  ring

/-- **`CSQ0` (`stepSetCondExpect_mul_sq_le`).** THE CAUCHY-SCHWARZ INEQUALITY OF THE ONE-RUNG
    MEAN, for two bounded measurable functions, over every slice, at every coarse field and
    every outside. -/
theorem stepSetCondExpect_mul_sq_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {g h : (Link4D Nf → G) → ℝ} (hg : Measurable g) (hh : Measurable h)
    {Bg Bh : ℝ} (hgb : ∀ U, |g U| ≤ Bg) (hhb : ∀ U, |h U| ≤ Bh)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ g U' * h U') Vc U ^ 2 ≤
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ g U' ^ 2) Vc U *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ h U' ^ 2) Vc U := by
  have hBg : 0 ≤ Bg := (abs_nonneg _).trans (hgb U)
  have hgg_m : Measurable (fun U' : Link4D Nf → G ↦ g U' ^ 2) := hg.pow_const 2
  have hhh_m : Measurable (fun U' : Link4D Nf → G ↦ h U' ^ 2) := hh.pow_const 2
  have hgh_m : Measurable (fun U' : Link4D Nf → G ↦ g U' * h U') := hg.mul hh
  have hgg_b : ∀ U' : Link4D Nf → G, |g U' ^ 2| ≤ Bg ^ 2 := fun U' ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgb U') 2
  have hhh_b : ∀ U' : Link4D Nf → G, |h U' ^ 2| ≤ Bh ^ 2 := fun U' ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hhb U') 2
  have hgh_b : ∀ U' : Link4D Nf → G, |g U' * h U'| ≤ Bg * Bh := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hgb U') (hhb U') (abs_nonneg _) hBg
  have hA_nn : 0 ≤ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
      (fun U' ↦ h U' ^ 2) Vc U :=
    stepSetCondExpect_nonneg G hs a β S hhh_m hhh_b (fun U' ↦ sq_nonneg (h U')) Vc U
  refine sq_le_mul_of_quadratic_nonneg_csq hA_nn fun t ↦ ?_
  have h1m : Measurable (fun U' : Link4D Nf → G ↦ 2 * t * (g U' * h U')) :=
    hgh_m.const_mul _
  have h1b : ∀ U' : Link4D Nf → G, |2 * t * (g U' * h U')| ≤ |2 * t| * (Bg * Bh) :=
    fun U' ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hgh_b U') (abs_nonneg _)
  have h2m : Measurable (fun U' : Link4D Nf → G ↦ t ^ 2 * h U' ^ 2) := hhh_m.const_mul _
  have h2b : ∀ U' : Link4D Nf → G, |t ^ 2 * h U' ^ 2| ≤ |t ^ 2| * Bh ^ 2 := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hhh_b U') (abs_nonneg _)
  have h12m : Measurable (fun U' : Link4D Nf → G ↦ g U' ^ 2 + 2 * t * (g U' * h U')) :=
    hgg_m.add h1m
  have h12b : ∀ U' : Link4D Nf → G,
      |g U' ^ 2 + 2 * t * (g U' * h U')| ≤ Bg ^ 2 + |2 * t| * (Bg * Bh) := fun U' ↦
    (abs_add_le _ _).trans (add_le_add (hgg_b U') (h1b U'))
  have hall_m : Measurable (fun U' : Link4D Nf → G ↦
      g U' ^ 2 + 2 * t * (g U' * h U') + t ^ 2 * h U' ^ 2) := h12m.add h2m
  have hall_b : ∀ U' : Link4D Nf → G,
      |g U' ^ 2 + 2 * t * (g U' * h U') + t ^ 2 * h U' ^ 2| ≤
        Bg ^ 2 + |2 * t| * (Bg * Bh) + |t ^ 2| * Bh ^ 2 := fun U' ↦
    (abs_add_le _ _).trans (add_le_add (h12b U') (h2b U'))
  have hnn : 0 ≤ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
      (fun U' ↦ g U' ^ 2 + 2 * t * (g U' * h U') + t ^ 2 * h U' ^ 2) Vc U :=
    stepSetCondExpect_nonneg G hs a β S hall_m hall_b
      (fun U' ↦ by nlinarith [sq_nonneg (g U' + t * h U')]) Vc U
  rw [stepSetCondExpect_add G hs a β S h12m h2m h12b h2b Vc U,
    stepSetCondExpect_add G hs a β S hgg_m h1m hgg_b h1b Vc U,
    stepSetCondExpect_const_mul G s a β S (2 * t) (fun U' ↦ g U' * h U') Vc U,
    stepSetCondExpect_const_mul G s a β S (t ^ 2) (fun U' ↦ h U' ^ 2) Vc U] at hnn
  exact hnn

/-- **`CSQ0` (`stepSetCondExpect_sq_sub_const`).** The second moment about a number `p`, in
    the mean of the square and the mean. -/
theorem stepSetCondExpect_sq_sub_const (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {f : (Link4D Nf → G) → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ U, |f U| ≤ B) (p : ℝ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ (f U' - p) ^ 2) Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ f U' ^ 2) Vc U -
        2 * p * stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U + p ^ 2 := by
  have hfun : (fun U' : Link4D Nf → G ↦ (f U' - p) ^ 2) =
      fun U' ↦ f U' ^ 2 + (-(2 * p) * f U' + p ^ 2) := by
    funext U'
    ring
  have hff_m : Measurable (fun U' : Link4D Nf → G ↦ f U' ^ 2) := hf.pow_const 2
  have hff_b : ∀ U' : Link4D Nf → G, |f U' ^ 2| ≤ B ^ 2 := fun U' ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb U') 2
  have hpf_m : Measurable (fun U' : Link4D Nf → G ↦ -(2 * p) * f U') := hf.const_mul _
  have hpf_b : ∀ U' : Link4D Nf → G, |-(2 * p) * f U'| ≤ |-(2 * p)| * B := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb U') (abs_nonneg _)
  have hrest_m : Measurable (fun U' : Link4D Nf → G ↦ -(2 * p) * f U' + p ^ 2) :=
    hpf_m.add measurable_const
  have hrest_b : ∀ U' : Link4D Nf → G,
      |-(2 * p) * f U' + p ^ 2| ≤ |-(2 * p)| * B + |p ^ 2| := fun U' ↦
    (abs_add_le _ _).trans (add_le_add (hpf_b U') le_rfl)
  rw [hfun, stepSetCondExpect_add G hs a β S hff_m hrest_m hff_b hrest_b Vc U,
    stepSetCondExpect_add G hs a β S (h₁ := fun U' ↦ -(2 * p) * f U') (h₂ := fun _ ↦ p ^ 2)
      hpf_m measurable_const hpf_b (B₂ := |p ^ 2|) (fun _ ↦ le_rfl) Vc U,
    stepSetCondExpect_const_mul G s a β S (-(2 * p)) f Vc U,
    stepSetCondExpect_const G hs a β S (p ^ 2) Vc U]
  ring

/-- **`CSQ0` (`stepSetCondExpect_sq_sub_const_nonneg`).** The second moment about a number is
    nonnegative. -/
theorem stepSetCondExpect_sq_sub_const_nonneg (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {f : (Link4D Nf → G) → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ U, |f U| ≤ B) (p : ℝ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    0 ≤ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ (f U' - p) ^ 2) Vc U :=
  stepSetCondExpect_nonneg G hs a β S ((hf.sub measurable_const).pow_const 2)
    (B := (B + |p|) ^ 2)
    (fun U' ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hb U') le_rfl)) 2)
    (fun U' ↦ sq_nonneg _) Vc U

/-- **`CSQ0` (`stepSetCondExpect_sub_const_sq_le`).** THE SQUARE OF THE DISTANCE OF THE ONE-RUNG
    MEAN FROM A NUMBER `p` IS AT MOST THE SECOND MOMENT ABOUT `p`. -/
theorem stepSetCondExpect_sub_const_sq_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {f : (Link4D Nf → G) → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ U, |f U| ≤ B) (p : ℝ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U - p) ^ 2 ≤
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ (f U' - p) ^ 2) Vc U := by
  have hcs := stepSetCondExpect_mul_sq_le G hs a β S hf (h := fun _ ↦ (1 : ℝ))
    measurable_const hb (Bh := 1) (fun _ ↦ le_of_eq abs_one) Vc U
  have h1 : (fun U' : Link4D Nf → G ↦ f U' * 1) = f := by
    funext U'
    ring
  have h2 : (fun _ : Link4D Nf → G ↦ (1 : ℝ) ^ 2) = fun _ ↦ (1 : ℝ) := by
    funext _
    ring
  rw [h1, h2, stepSetCondExpect_const G hs a β S 1 Vc U, mul_one] at hcs
  rw [stepSetCondExpect_sq_sub_const G hs a β S hf hb p Vc U]
  nlinarith only [hcs]

/-- **`CSQ0` (`stepSetCondExpect_sq_sub_const_le_of_abs_le`).** The second moment about `c` of a
    measurable function that stays within `ε` of `c` is at most `ε²`. -/
theorem stepSetCondExpect_sq_sub_const_le_of_abs_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {g : (Link4D Nf → G) → ℝ} (hg : Measurable g) {c ε : ℝ} (hpin : ∀ U, |g U - c| ≤ ε)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ (g U' - c) ^ 2) Vc U ≤
      ε ^ 2 := by
  have hg_m : Measurable (fun U' : Link4D Nf → G ↦ (g U' - c) ^ 2) :=
    (hg.sub measurable_const).pow_const 2
  have hg_b : ∀ U' : Link4D Nf → G, |(g U' - c) ^ 2| ≤ ε ^ 2 := fun U' ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hpin U') 2
  have h := stepSetCondExpect_mono G hs a β S
    (h₁ := fun U' ↦ (g U' - c) ^ 2) (h₂ := fun _ ↦ ε ^ 2) hg_m measurable_const hg_b
    (B₂ := |ε ^ 2|) (fun _ ↦ le_rfl) (fun U' ↦ (le_abs_self _).trans (hg_b U')) Vc U
  rwa [stepSetCondExpect_const G hs a β S (ε ^ 2) Vc U] at h

/-- **`CSQ0` (`stepSetCondExpect_mul_sub_const`).** The mean of the product of two shifted
    functions, in the mean of the product and the two means. -/
theorem stepSetCondExpect_mul_sub_const (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {f h : (Link4D Nf → G) → ℝ} (hf : Measurable f) (hh : Measurable h)
    {Bf Bh : ℝ} (hfb : ∀ U, |f U| ≤ Bf) (hhb : ∀ U, |h U| ≤ Bh) (p q : ℝ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        (fun U' ↦ (f U' - p) * (h U' - q)) Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ f U' * h U') Vc U -
          q * stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U -
        p * stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h Vc U + p * q := by
  have hBf : 0 ≤ Bf := (abs_nonneg _).trans (hfb U)
  have hfun : (fun U' : Link4D Nf → G ↦ (f U' - p) * (h U' - q)) =
      fun U' ↦ f U' * h U' + (-q * f U' + (-p * h U' + p * q)) := by
    funext U'
    ring
  have hfh_m : Measurable (fun U' : Link4D Nf → G ↦ f U' * h U') := hf.mul hh
  have hfh_b : ∀ U' : Link4D Nf → G, |f U' * h U'| ≤ Bf * Bh := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hfb U') (hhb U') (abs_nonneg _) hBf
  have hqf_m : Measurable (fun U' : Link4D Nf → G ↦ -q * f U') := hf.const_mul _
  have hqf_b : ∀ U' : Link4D Nf → G, |-q * f U'| ≤ |-q| * Bf := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hfb U') (abs_nonneg _)
  have hph_m : Measurable (fun U' : Link4D Nf → G ↦ -p * h U') := hh.const_mul _
  have hph_b : ∀ U' : Link4D Nf → G, |-p * h U'| ≤ |-p| * Bh := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hhb U') (abs_nonneg _)
  have hr2_m : Measurable (fun U' : Link4D Nf → G ↦ -p * h U' + p * q) :=
    hph_m.add measurable_const
  have hr2_b : ∀ U' : Link4D Nf → G, |-p * h U' + p * q| ≤ |-p| * Bh + |p * q| := fun U' ↦
    (abs_add_le _ _).trans (add_le_add (hph_b U') le_rfl)
  have hr1_m : Measurable (fun U' : Link4D Nf → G ↦ -q * f U' + (-p * h U' + p * q)) :=
    hqf_m.add hr2_m
  have hr1_b : ∀ U' : Link4D Nf → G,
      |-q * f U' + (-p * h U' + p * q)| ≤ |-q| * Bf + (|-p| * Bh + |p * q|) := fun U' ↦
    (abs_add_le _ _).trans (add_le_add (hqf_b U') (hr2_b U'))
  rw [hfun, stepSetCondExpect_add G hs a β S hfh_m hr1_m hfh_b hr1_b Vc U,
    stepSetCondExpect_add G hs a β S hqf_m hr2_m hqf_b hr2_b Vc U,
    stepSetCondExpect_add G hs a β S (h₁ := fun U' ↦ -p * h U') (h₂ := fun _ ↦ p * q)
      hph_m measurable_const hph_b (B₂ := |p * q|) (fun _ ↦ le_rfl) Vc U,
    stepSetCondExpect_const_mul G s a β S (-q) f Vc U,
    stepSetCondExpect_const_mul G s a β S (-p) h Vc U,
    stepSetCondExpect_const G hs a β S (p * q) Vc U]
  ring

/-- **`CSQ0` (`stepSetCondExpect_cov_sq_le`).** THE SQUARE OF A COVARIANCE UNDER THE ONE-RUNG
    MEAN IS AT MOST THE PRODUCT OF THE SECOND MOMENTS OF THE TWO FUNCTIONS ABOUT ANY TWO
    NUMBERS `c` AND `d`. -/
theorem stepSetCondExpect_cov_sq_le (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {f h : (Link4D Nf → G) → ℝ} (hf : Measurable f) (hh : Measurable h)
    {Bf Bh : ℝ} (hfb : ∀ U, |f U| ≤ Bf) (hhb : ∀ U, |h U| ≤ Bh) (c d : ℝ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ f U' * h U') Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h Vc U) ^ 2 ≤
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ (f U' - c) ^ 2) Vc U *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ (h U' - d) ^ 2) Vc U := by
  obtain ⟨mf, hmf⟩ : ∃ m : ℝ, m = stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U :=
    ⟨_, rfl⟩
  obtain ⟨mh, hmh⟩ : ∃ m : ℝ, m = stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h Vc U :=
    ⟨_, rfl⟩
  have hfc_m : Measurable (fun U' : Link4D Nf → G ↦ f U' - mf) := hf.sub measurable_const
  have hhc_m : Measurable (fun U' : Link4D Nf → G ↦ h U' - mh) := hh.sub measurable_const
  have hfc_b : ∀ U' : Link4D Nf → G, |f U' - mf| ≤ Bf + |mf| := fun U' ↦
    (abs_sub _ _).trans (add_le_add (hfb U') le_rfl)
  have hhc_b : ∀ U' : Link4D Nf → G, |h U' - mh| ≤ Bh + |mh| := fun U' ↦
    (abs_sub _ _).trans (add_le_add (hhb U') le_rfl)
  have hcs := stepSetCondExpect_mul_sq_le G hs a β S hfc_m hhc_m hfc_b hhc_b Vc U
  have hvf := stepSetCondExpect_sq_sub_const_nonneg G hs a β S hf hfb mf Vc U
  have hvh := stepSetCondExpect_sq_sub_const_nonneg G hs a β S hh hhb mh Vc U
  rw [stepSetCondExpect_mul_sub_const G hs a β S hf hh hfb hhb mf mh Vc U,
    stepSetCondExpect_sq_sub_const G hs a β S hf hfb mf Vc U,
    stepSetCondExpect_sq_sub_const G hs a β S hh hhb mh Vc U, ← hmf, ← hmh] at hcs
  rw [stepSetCondExpect_sq_sub_const G hs a β S hf hfb mf Vc U, ← hmf] at hvf
  rw [stepSetCondExpect_sq_sub_const G hs a β S hh hhb mh Vc U, ← hmh] at hvh
  rw [stepSetCondExpect_sq_sub_const G hs a β S hf hfb c Vc U,
    stepSetCondExpect_sq_sub_const G hs a β S hh hhb d Vc U, ← hmf, ← hmh]
  obtain ⟨Efh, hEfh⟩ : ∃ x : ℝ, x = stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
      (fun U' ↦ f U' * h U') Vc U := ⟨_, rfl⟩
  obtain ⟨Ef2, hEf2⟩ : ∃ x : ℝ, x = stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
      (fun U' ↦ f U' ^ 2) Vc U := ⟨_, rfl⟩
  obtain ⟨Eh2, hEh2⟩ : ∃ x : ℝ, x = stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
      (fun U' ↦ h U' ^ 2) Vc U := ⟨_, rfl⟩
  rw [← hEfh, ← hEf2, ← hEh2] at hcs
  rw [← hEf2] at hvf
  rw [← hEh2] at hvh
  rw [← hEfh, ← hEf2, ← hEh2]
  have h1 : Ef2 - 2 * mf * mf + mf ^ 2 ≤ Ef2 - 2 * c * mf + c ^ 2 := by
    nlinarith only [sq_nonneg (mf - c)]
  have h2 : Eh2 - 2 * mh * mh + mh ^ 2 ≤ Eh2 - 2 * d * mh + d ^ 2 := by
    nlinarith only [sq_nonneg (mh - d)]
  have h3 : (Efh - mf * mh) ^ 2 = (Efh - mh * mf - mf * mh + mf * mh) ^ 2 := by ring
  rw [h3]
  exact hcs.trans (mul_le_mul h1 h2 hvh (hvf.trans h1))

/-- **`CSQ0` (`stepSetCondExpect_cov_sub_mean_centred_sq_le`).** THE COVARIANCE IS THE MEAN OF
    THE CENTRED PRODUCT, UP TO THE DISTANCE OF ONE MEAN FROM ITS CENTRE TIMES THE ROOT OF THE
    SECOND MOMENT OF THE OTHER FUNCTION. For every two numbers `p`, `q`: the square of the
    difference between the covariance of `f` and `h` and the mean of `(f - p) (h - q)` is at
    most the square of the distance of the mean of `f` from `p` times the second moment of `h`
    about `q`. -/
theorem stepSetCondExpect_cov_sub_mean_centred_sq_le (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {f h : (Link4D Nf → G) → ℝ} (hf : Measurable f) (hh : Measurable h)
    {Bf Bh : ℝ} (hfb : ∀ U, |f U| ≤ Bf) (hhb : ∀ U, |h U| ≤ Bh) (p q : ℝ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ f U' * h U') Vc U -
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U *
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S h Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
          (fun U' ↦ (f U' - p) * (h U' - q)) Vc U) ^ 2 ≤
      (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U - p) ^ 2 *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ (h U' - q) ^ 2) Vc U := by
  have hJ := stepSetCondExpect_sub_const_sq_le G hs a β S hh hhb q Vc U
  have hid : ∀ x y z : ℝ,
      (x - y * z - (x - q * y - p * z + p * q)) ^ 2 = (y - p) ^ 2 * (z - q) ^ 2 :=
    fun x y z ↦ by ring
  rw [stepSetCondExpect_mul_sub_const G hs a β S hf hh hfb hhb p q Vc U, hid]
  exact mul_le_mul_of_nonneg_left hJ (sq_nonneg _)

/-! ## Section 1 (`CSQ1`). The covariance through the slice mean -/

/-- **`CSQ1` (`stepSetCondExpect_cov_eq_cov_sliceMean`).** THE COVARIANCE IS THE COVARIANCE OF
    THE SLICE MEAN. For a slice `S` that holds `S_a` and a bounded measurable `Ψ` that is
    unchanged by a patch of `S_a`: the covariance of `Φ` and `Ψ` under the one-rung mean of `S`
    is the covariance of the one-rung mean of `Φ` over `S_a` and `Ψ`, at every outside of
    `S`. -/
theorem stepSetCondExpect_cov_eq_cov_sliceMean (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {Φ Ψ : (Link4D Nf → G) → ℝ} (hΦ_m : Measurable Φ) (hΨ_m : Measurable Ψ)
    {BΦ BΨ : ℝ} (hΦ_b : ∀ U, |Φ U| ≤ BΦ) (hΨ_b : ∀ U, |Ψ U| ≤ BΨ)
    (Vc : Link4D Nc → G)
    (hΨ_off : ∀ (U' : Link4D Nf → G) (u : Subtype S_a → G),
      Ψ (patchLinks S_a u U') = Ψ U')
    (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ Φ U' * Ψ U') Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ Vc U *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Ψ Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
          (fun U' ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' * Ψ U') Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
            (fun U' ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U') Vc U *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Ψ Vc U := by
  have hBΦ : 0 ≤ BΦ := (abs_nonneg _).trans (hΦ_b U)
  have hΦΨ_m : Measurable (fun U' : Link4D Nf → G ↦ Φ U' * Ψ U') := hΦ_m.mul hΨ_m
  have hΦΨ_b : ∀ U' : Link4D Nf → G, |Φ U' * Ψ U'| ≤ BΦ * BΨ := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hΦ_b U') (hΨ_b U') (abs_nonneg _) hBΦ
  have hpull : (fun U' : Link4D Nf → G ↦
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a (fun U'' ↦ Φ U'' * Ψ U'') Vc U') =
      fun U' ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' * Ψ U' := by
    funext U'
    rw [stepSetCondExpect_pull_out_off_set G s a β S_a Φ Ψ Vc U' (hΨ_off U'), mul_comm]
  have hT2 : stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ Φ U' * Ψ U') Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        (fun U' ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' * Ψ U') Vc U := by
    rw [← stepSetCondExpect_tower G hs a β S_a S hsub hΦΨ_m hΦΨ_b Vc U, hpull]
  have hT1 : stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        (fun U' ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U') Vc U :=
    (stepSetCondExpect_tower G hs a β S_a S hsub hΦ_m hΦ_b Vc U).symm
  rw [hT2, hT1]

/-- **`CSQ1` (`stepSetCondExpect_cov_sq_le_of_sliceMean`).** THE COVARIANCE THROUGH THE SECOND
    MOMENT OF THE SLICE MEAN. For a slice `S` that holds `S_a` and a bounded measurable `Ψ`
    that is unchanged by a patch of `S_a`: the square of the covariance of `Φ` and `Ψ` under
    the one-rung mean of `S` is at most the second moment about any number `c` of the one-rung
    mean of `Φ` over `S_a`, times the second moment of `Ψ` about any number `d`, both under
    the one-rung mean of `S`, at every outside of `S`. -/
theorem stepSetCondExpect_cov_sq_le_of_sliceMean (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {Φ Ψ : (Link4D Nf → G) → ℝ} (hΦ_m : Measurable Φ) (hΨ_m : Measurable Ψ)
    {BΦ BΨ : ℝ} (hΦ_b : ∀ U, |Φ U| ≤ BΦ) (hΨ_b : ∀ U, |Ψ U| ≤ BΨ)
    (Vc : Link4D Nc → G)
    (hΨ_off : ∀ (U' : Link4D Nf → G) (u : Subtype S_a → G),
      Ψ (patchLinks S_a u U') = Ψ U')
    (c d : ℝ) (U : Link4D Nf → G) :
    (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ Φ U' * Ψ U') Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ Vc U *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Ψ Vc U) ^ 2 ≤
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
          (fun U' ↦ (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c) ^ 2)
          Vc U *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ (Ψ U' - d) ^ 2) Vc U := by
  have hΘ_m : Measurable (fun U' : Link4D Nf → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U') :=
    measurable_stepSetCondExpect G (Nf := Nf) (Nc := Nc) hs a β S_a hΦ_m Vc
  have hΘ_b : ∀ U' : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U'| ≤ BΦ := fun U' ↦
    abs_stepSetCondExpect_le G hs a β S_a hΦ_m hΦ_b Vc U'
  rw [stepSetCondExpect_cov_eq_cov_sliceMean G hs a β S_a S hsub hΦ_m hΨ_m hΦ_b hΨ_b Vc
    hΨ_off U]
  exact stepSetCondExpect_cov_sq_le G hs a β S hΘ_m hΨ_m hΘ_b hΨ_b c d Vc U

/-- **`CSQ1` (`stepSetCondExpect_cov_sq_le_of_pinned`).** THE COVARIANCE OF A PINNED PICKUP IN
    THE SECOND MOMENT OF THE OBSERVABLE. FROM a bound `ε` of the distance of the one-rung mean
    of `Φ` over the slice `S_a` from one number `c`, at every outside: for every slice `S`
    that holds `S_a` and every bounded measurable `Ψ` that is unchanged by a patch of `S_a`,
    the square of the covariance of `Φ` and `Ψ` under the one-rung mean of `S` is at most
    `ε²` times the second moment of `Ψ` about any number `d`, at every outside of `S`. -/
theorem stepSetCondExpect_cov_sq_le_of_pinned (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {Φ Ψ : (Link4D Nf → G) → ℝ} (hΦ_m : Measurable Φ) (hΨ_m : Measurable Ψ)
    {BΦ BΨ c ε : ℝ} (hΦ_b : ∀ U, |Φ U| ≤ BΦ) (hΨ_b : ∀ U, |Ψ U| ≤ BΨ)
    (Vc : Link4D Nc → G)
    (hΨ_off : ∀ (U' : Link4D Nf → G) (u : Subtype S_a → G),
      Ψ (patchLinks S_a u U') = Ψ U')
    (hpin : ∀ U' : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c| ≤ ε)
    (d : ℝ) (U : Link4D Nf → G) :
    (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ Φ U' * Ψ U') Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ Vc U *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Ψ Vc U) ^ 2 ≤
      ε ^ 2 *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ (Ψ U' - d) ^ 2) Vc U := by
  have hΘ_m : Measurable (fun U' : Link4D Nf → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U') :=
    measurable_stepSetCondExpect G (Nf := Nf) (Nc := Nc) hs a β S_a hΦ_m Vc
  exact (stepSetCondExpect_cov_sq_le_of_sliceMean G hs a β S_a S hsub hΦ_m hΨ_m hΦ_b hΨ_b Vc
    hΨ_off c d U).trans (mul_le_mul_of_nonneg_right
      (stepSetCondExpect_sq_sub_const_le_of_abs_le G hs a β S hΘ_m hpin Vc U)
      (stepSetCondExpect_sq_sub_const_nonneg G hs a β S hΨ_m hΨ_b d Vc U))

/-! ## Section 2 (`CSQ2`). The total covariance at a slice inside the slice -/

/-- **`CSQ2` (`stepSetCondExpect_cov_eq_mean_sliceCov_add_cov_sliceMeans`).** THE LAW OF TOTAL
    COVARIANCE OF THE ONE-RUNG MEANS. For a slice `S` that holds `S_a` and two bounded
    measurable functions `Φ`, `Ψ`: the covariance of `Φ` and `Ψ` under the one-rung mean of `S`
    is the mean, over the outsides of `S_a`, of their covariance under the one-rung mean of
    `S_a`, plus the covariance of their two one-rung means over `S_a`, at every outside of
    `S`. -/
theorem stepSetCondExpect_cov_eq_mean_sliceCov_add_cov_sliceMeans (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {Φ Ψ : (Link4D Nf → G) → ℝ} (hΦ_m : Measurable Φ) (hΨ_m : Measurable Ψ)
    {BΦ BΨ : ℝ} (hΦ_b : ∀ U, |Φ U| ≤ BΦ) (hΨ_b : ∀ U, |Ψ U| ≤ BΨ)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ Φ U' * Ψ U') Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ Vc U *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Ψ Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
          (fun U' ↦
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a
                (fun U'' ↦ Φ U'' * Ψ U'') Vc U' -
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Ψ Vc U') Vc U +
        (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
            (fun U' ↦
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Ψ Vc U') Vc U -
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
              (fun U' ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U') Vc U *
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
              (fun U' ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Ψ Vc U') Vc U) := by
  have hBΦ : 0 ≤ BΦ := (abs_nonneg _).trans (hΦ_b U)
  have hΦΨ_m : Measurable (fun U' : Link4D Nf → G ↦ Φ U' * Ψ U') := hΦ_m.mul hΨ_m
  have hΦΨ_b : ∀ U' : Link4D Nf → G, |Φ U' * Ψ U'| ≤ BΦ * BΨ := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hΦ_b U') (hΨ_b U') (abs_nonneg _) hBΦ
  have hΘΦ_m : Measurable (fun U' : Link4D Nf → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U') :=
    measurable_stepSetCondExpect G (Nf := Nf) (Nc := Nc) hs a β S_a hΦ_m Vc
  have hΘΨ_m : Measurable (fun U' : Link4D Nf → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Ψ Vc U') :=
    measurable_stepSetCondExpect G (Nf := Nf) (Nc := Nc) hs a β S_a hΨ_m Vc
  have hΘΦΨ_m : Measurable (fun U' : Link4D Nf → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a (fun U'' ↦ Φ U'' * Ψ U'') Vc U') :=
    measurable_stepSetCondExpect G (Nf := Nf) (Nc := Nc) hs a β S_a hΦΨ_m Vc
  have hΘΦ_b : ∀ U' : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U'| ≤ BΦ := fun U' ↦
    abs_stepSetCondExpect_le G hs a β S_a hΦ_m hΦ_b Vc U'
  have hΘΨ_b : ∀ U' : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Ψ Vc U'| ≤ BΨ := fun U' ↦
    abs_stepSetCondExpect_le G hs a β S_a hΨ_m hΨ_b Vc U'
  have hΘΦΨ_b : ∀ U' : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a (fun U'' ↦ Φ U'' * Ψ U'') Vc U'| ≤
        BΦ * BΨ := fun U' ↦
    abs_stepSetCondExpect_le G hs a β S_a hΦΨ_m hΦΨ_b Vc U'
  have hprod_m : Measurable (fun U' : Link4D Nf → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Ψ Vc U') := hΘΦ_m.mul hΘΨ_m
  have hprod_b : ∀ U' : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Ψ Vc U'| ≤ BΦ * BΨ := fun U' ↦ by
    rw [abs_mul]
    exact mul_le_mul (hΘΦ_b U') (hΘΨ_b U') (abs_nonneg _) hBΦ
  rw [stepSetCondExpect_sub G hs a β S hΘΦΨ_m hprod_m hΘΦΨ_b hprod_b Vc U,
    stepSetCondExpect_tower G hs a β S_a S hsub hΦΨ_m hΦΨ_b Vc U,
    stepSetCondExpect_tower G hs a β S_a S hsub hΦ_m hΦ_b Vc U,
    stepSetCondExpect_tower G hs a β S_a S hsub hΨ_m hΨ_b Vc U]
  ring

/-- **`CSQ2` (`stepSetCondExpect_cov_sub_mean_sliceCov_sq_le`).** THE COVARIANCE, LESS THE MEAN
    OF THE SLICE COVARIANCE, THROUGH TWO SECOND MOMENTS. For a slice `S` that holds `S_a` and
    two bounded measurable functions `Φ`, `Ψ` (no hypothesis on where `Ψ` reads): the square
    of the difference between the covariance of `Φ` and `Ψ` under the one-rung mean of `S` and
    the mean over the outsides of `S_a` of their covariance under the one-rung mean of `S_a`
    is at most the second moment about any number `c` of the one-rung mean of `Φ` over `S_a`,
    times the second moment of `Ψ` about any number `d`, at every outside of `S`. -/
theorem stepSetCondExpect_cov_sub_mean_sliceCov_sq_le (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {Φ Ψ : (Link4D Nf → G) → ℝ} (hΦ_m : Measurable Φ) (hΨ_m : Measurable Ψ)
    {BΦ BΨ : ℝ} (hΦ_b : ∀ U, |Φ U| ≤ BΦ) (hΨ_b : ∀ U, |Ψ U| ≤ BΨ)
    (Vc : Link4D Nc → G) (c d : ℝ) (U : Link4D Nf → G) :
    (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ Φ U' * Ψ U') Vc U -
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ Vc U *
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Ψ Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
          (fun U' ↦
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a
                (fun U'' ↦ Φ U'' * Ψ U'') Vc U' -
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Ψ Vc U') Vc U) ^ 2 ≤
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
          (fun U' ↦ (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c) ^ 2)
          Vc U *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ (Ψ U' - d) ^ 2) Vc U := by
  have hΘΦ_m : Measurable (fun U' : Link4D Nf → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U') :=
    measurable_stepSetCondExpect G (Nf := Nf) (Nc := Nc) hs a β S_a hΦ_m Vc
  have hΘΨ_m : Measurable (fun U' : Link4D Nf → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Ψ Vc U') :=
    measurable_stepSetCondExpect G (Nf := Nf) (Nc := Nc) hs a β S_a hΨ_m Vc
  have hΘΦ_b : ∀ U' : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U'| ≤ BΦ := fun U' ↦
    abs_stepSetCondExpect_le G hs a β S_a hΦ_m hΦ_b Vc U'
  have hΘΨ_b : ∀ U' : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Ψ Vc U'| ≤ BΨ := fun U' ↦
    abs_stepSetCondExpect_le G hs a β S_a hΨ_m hΨ_b Vc U'
  have hΨd_m : Measurable (fun U' : Link4D Nf → G ↦ (Ψ U' - d) ^ 2) :=
    (hΨ_m.sub measurable_const).pow_const 2
  have hΨd_b : ∀ U' : Link4D Nf → G, |(Ψ U' - d) ^ 2| ≤ (BΨ + |d|) ^ 2 := fun U' ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (hΨ_b U') le_rfl)) 2
  -- the second moment of the slice mean of `Ψ` is at most the second moment of `Ψ`
  have hJ : stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        (fun U' ↦ (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Ψ Vc U' - d) ^ 2)
        Vc U ≤
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ (Ψ U' - d) ^ 2) Vc U := by
    have hmono := stepSetCondExpect_mono G hs a β S
      (h₁ := fun U' ↦
        (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Ψ Vc U' - d) ^ 2)
      (h₂ := fun U' ↦
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a (fun U'' ↦ (Ψ U'' - d) ^ 2) Vc U')
      ((hΘΨ_m.sub measurable_const).pow_const 2)
      (measurable_stepSetCondExpect G (Nf := Nf) (Nc := Nc) hs a β S_a hΨd_m Vc)
      (B₁ := (BΨ + |d|) ^ 2)
      (fun U' ↦ by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (hΘΨ_b U') le_rfl)) 2)
      (B₂ := (BΨ + |d|) ^ 2)
      (fun U' ↦ abs_stepSetCondExpect_le G hs a β S_a hΨd_m hΨd_b Vc U')
      (fun U' ↦ stepSetCondExpect_sub_const_sq_le G hs a β S_a hΨ_m hΨ_b d Vc U') Vc U
    rwa [stepSetCondExpect_tower G hs a β S_a S hsub hΨd_m hΨd_b Vc U] at hmono
  have hcancel : ∀ x y : ℝ, x + y - x = y := fun x y ↦ by ring
  rw [stepSetCondExpect_cov_eq_mean_sliceCov_add_cov_sliceMeans G hs a β S_a S hsub hΦ_m hΨ_m
    hΦ_b hΨ_b Vc U, hcancel]
  exact (stepSetCondExpect_cov_sq_le G hs a β S hΘΦ_m hΘΨ_m hΘΦ_b hΘΨ_b c d Vc U).trans
    (mul_le_mul_of_nonneg_left hJ
      (stepSetCondExpect_sq_sub_const_nonneg G hs a β S hΘΦ_m hΘΦ_b c Vc U))

/-- **`CSQ2` (`stepSetCondExpect_cov_sub_mean_sliceCov_sq_le_of_pinned`).** THE COVARIANCE OF A
    PINNED PICKUP WITH ANY OBSERVABLE, LESS THE MEAN OF THE SLICE COVARIANCE. FROM a bound `ε`
    of the distance of the one-rung mean of `Φ` over the slice `S_a` from one number `c`, at
    every outside: for every slice `S` that holds `S_a` and every bounded measurable `Ψ`, the
    square of the difference between the covariance of `Φ` and `Ψ` under the one-rung mean of
    `S` and the mean over the outsides of `S_a` of their covariance under the one-rung mean of
    `S_a` is at most `ε²` times the second moment of `Ψ` about any number `d`, at every
    outside of `S`. -/
theorem stepSetCondExpect_cov_sub_mean_sliceCov_sq_le_of_pinned (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {Φ Ψ : (Link4D Nf → G) → ℝ} (hΦ_m : Measurable Φ) (hΨ_m : Measurable Ψ)
    {BΦ BΨ c ε : ℝ} (hΦ_b : ∀ U, |Φ U| ≤ BΦ) (hΨ_b : ∀ U, |Ψ U| ≤ BΨ)
    (Vc : Link4D Nc → G)
    (hpin : ∀ U' : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' - c| ≤ ε)
    (d : ℝ) (U : Link4D Nf → G) :
    (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ Φ U' * Ψ U') Vc U -
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ Vc U *
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Ψ Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
          (fun U' ↦
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a
                (fun U'' ↦ Φ U'' * Ψ U'') Vc U' -
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Ψ Vc U') Vc U) ^ 2 ≤
      ε ^ 2 *
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ (Ψ U' - d) ^ 2) Vc U := by
  have hΘ_m : Measurable (fun U' : Link4D Nf → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U') :=
    measurable_stepSetCondExpect G (Nf := Nf) (Nc := Nc) hs a β S_a hΦ_m Vc
  exact (stepSetCondExpect_cov_sub_mean_sliceCov_sq_le G hs a β S_a S hsub hΦ_m hΨ_m hΦ_b
    hΨ_b Vc c d U).trans (mul_le_mul_of_nonneg_right
      (stepSetCondExpect_sq_sub_const_le_of_abs_le G hs a β S hΘ_m hpin Vc U)
      (stepSetCondExpect_sq_sub_const_nonneg G hs a β S hΨ_m hΨ_b d Vc U))

/-! ## Section 3 (`CSQ3`). The kernel force: its slice mean is pinned, and its covariances -/

/-- **`CSQ3` (`kernelForce_sliceMean_pinned_all_outsides`).** THE SLICE MEAN OF A KERNEL FORCE
    IS PINNED AT EVERY OUTSIDE. On every doubled torus, at a coarse field with small plaquettes
    around `z₀`, for a slice `S` that holds the ball of radius `m + 1 + D₀ + 4`: the one-rung
    mean over `S` of the kernel force of the coarse link `(z₀, μ)` is within
    `2 ε₁ + 4 |a| entrySum A (2 (m + 1) + 9)⁴ exp(−c_gain β / 4)` of its reference pickup, a
    number that does not depend on the outside, with
    `ε₁ = 15 |a| ‖A‖ chainSlopeConst κ ℓ_c lam m / κ`. Root 1051's shield, read on the kernel
    force with the three properties of root 1052. -/
theorem kernelForce_sliceMean_pinned_all_outsides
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
        (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (a : ℝ)
        (U : Link4D Nf → G),
        let D_0 := annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := (15 * |a| * frobNorm A) * chainSlopeConst κ ℓ_c lam₀ m / κ
        let Φ : (Link4D Nf → G) → ℝ := fun U' ↦
          stapledLinkAct (trPair L A) a (fun e ↦ carrierOnto L (U' e)) ((z₀, μ) : Link4D Nc) 1
        |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S Φ Vc U -
            wideSliceRefPickup G hNf L.carrier.wilsonPlaq (a_ker * β) β S Φ Vc| ≤
          2 * ε₁ + 4 * (|a| * entrySum A) * ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 *
            Real.exp (-(c_gain * β / 4)) := by
  obtain ⟨r_sf, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, hsh⟩ :=
    oneRung_twoBlockCore_shield_all_outsides L ha_pos ha_max
  refine ⟨r_sf, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ m S _ hS_ball Vc T_c hTc_nn hTc_le hVc β hβ A a U
    D_0 κ ℓ_c lam₀ ε₁ Φ
  have hr16 : Real.sqrt (blockFibreLieDim L : ℝ) * r_sf ≤ 1 / 16 := h2.trans (by norm_num)
  exact hsh hNf z₀ m S hS_ball Vc hTc_nn hTc_le hVc hβ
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
    U

/-- **`CSQ3` (`kernelForce_cov_sq_decay_all_outsides`).** THE DECAY OF THE COVARIANCES OF A
    KERNEL FORCE, IN THE SECOND MOMENT OF THE OBSERVABLE. On every doubled torus, at a coarse
    field with small plaquettes around `z₀`: for a slice `S` that holds the ball of radius
    `m + 1 + D₀ + 4`, every slice `S'` that holds `S` and every bounded measurable `Ψ'` that
    is unchanged by a patch of `S`, the square of the covariance of the kernel force of the
    coarse link `(z₀, μ)` and `Ψ'` under the one-rung mean of `S'` is at most
    `(2 ε₁ + 4 |a| entrySum A (2 (m + 1) + 9)⁴ exp(−c_gain β / 4))²` times the second moment
    of `Ψ'` about any number `d`, at every outside of `S'`. -/
theorem kernelForce_cov_sq_decay_all_outsides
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
        (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (a : ℝ)
        (S' : Link4D Nf → Prop) [DecidablePred S']
        (_hSS' : ∀ e : Link4D Nf, S e → S' e)
        (Ψ' : (Link4D Nf → G) → ℝ) {B' : ℝ}
        (_hΨ'_m : Measurable Ψ') (_hΨ'_b : ∀ U' : Link4D Nf → G, |Ψ' U'| ≤ B')
        (_hΨ'_off : ∀ (U' : Link4D Nf → G) (u : Subtype S → G),
          Ψ' (patchLinks S u U') = Ψ' U')
        (d : ℝ) (U : Link4D Nf → G),
        let D_0 := annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := (15 * |a| * frobNorm A) * chainSlopeConst κ ℓ_c lam₀ m / κ
        let Φ : (Link4D Nf → G) → ℝ := fun U' ↦
          stapledLinkAct (trPair L A) a (fun e ↦ carrierOnto L (U' e)) ((z₀, μ) : Link4D Nc) 1
        (stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
              (fun U' ↦ Φ U' * Ψ' U') Vc U -
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
                Φ Vc U *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
                Ψ' Vc U) ^ 2 ≤
          (2 * ε₁ + 4 * (|a| * entrySum A) * ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 *
              Real.exp (-(c_gain * β / 4))) ^ 2 *
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
              (fun U' ↦ (Ψ' U' - d) ^ 2) Vc U := by
  obtain ⟨r_sf, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, hpin⟩ :=
    kernelForce_sliceMean_pinned_all_outsides L ha_pos ha_max
  refine ⟨r_sf, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ m S _ hS_ball Vc T_c hTc_nn hTc_le hVc β hβ A a S' _ hSS'
    Ψ' B' hΨ'_m hΨ'_b hΨ'_off d U D_0 κ ℓ_c lam₀ ε₁ Φ
  have hΦ_c : Continuous Φ :=
    (continuous_stapledLinkAct_fineField (continuous_trPair L A) a ((z₀, μ) : Link4D Nc) 1).comp
      (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  exact stepSetCondExpect_cov_sq_le_of_pinned G L.carrier.continuous_wilsonPlaq (a_ker * β) β
    S S' hSS' hΦ_c.measurable hΨ'_m (BΦ := |a| * entrySum A)
    (fun U' : Link4D Nf → G ↦ abs_stapledLinkAct_le (fun g ↦ abs_trPair_le L A g) a
      (fun e ↦ carrierOnto L (U' e)) ((z₀, μ) : Link4D Nc) 1)
    hΨ'_b Vc hΨ'_off
    (fun U' ↦ hpin hNf z₀ μ m S hS_ball Vc hTc_nn hTc_le hVc hβ A a U') d U

/-- **`CSQ3` (`kernelForce_cov_sub_mean_ballCov_sq_le`).** THE COVARIANCE OF A KERNEL FORCE WITH
    ANY OBSERVABLE, LESS THE MEAN OF THEIR COVARIANCE INSIDE THE BALL. On every doubled torus,
    at a coarse field with small plaquettes around `z₀`: for a slice `S` that holds the ball of
    radius `m + 1 + D₀ + 4`, every slice `S'` that holds `S` and every bounded measurable `Ψ'`
    (no hypothesis on where `Ψ'` reads): the square of the difference between the covariance of
    the kernel force of `(z₀, μ)` and `Ψ'` under the one-rung mean of `S'` and the mean over
    the outsides of `S` of their covariance under the one-rung mean of `S` is at most
    `(2 ε₁ + 4 |a| entrySum A (2 (m + 1) + 9)⁴ exp(−c_gain β / 4))²` times the second moment
    of `Ψ'` about any number `d`, at every outside of `S'`. -/
theorem kernelForce_cov_sub_mean_ballCov_sq_le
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
        (A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (a : ℝ)
        (S' : Link4D Nf → Prop) [DecidablePred S']
        (_hSS' : ∀ e : Link4D Nf, S e → S' e)
        (Ψ' : (Link4D Nf → G) → ℝ) {B' : ℝ}
        (_hΨ'_m : Measurable Ψ') (_hΨ'_b : ∀ U' : Link4D Nf → G, |Ψ' U'| ≤ B')
        (d : ℝ) (U : Link4D Nf → G),
        let D_0 := annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1)
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := (15 * |a| * frobNorm A) * chainSlopeConst κ ℓ_c lam₀ m / κ
        let Φ : (Link4D Nf → G) → ℝ := fun U' ↦
          stapledLinkAct (trPair L A) a (fun e ↦ carrierOnto L (U' e)) ((z₀, μ) : Link4D Nc) 1
        (stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
                (fun U' ↦ Φ U' * Ψ' U') Vc U -
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
                  Φ Vc U *
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
                  Ψ' Vc U -
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
              (fun U' ↦
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
                    (fun U'' ↦ Φ U'' * Ψ' U'') Vc U' -
                  stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S
                      Φ Vc U' *
                    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                      S Ψ' Vc U') Vc U) ^ 2 ≤
          (2 * ε₁ + 4 * (|a| * entrySum A) * ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 *
              Real.exp (-(c_gain * β / 4))) ^ 2 *
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β S'
              (fun U' ↦ (Ψ' U' - d) ^ 2) Vc U := by
  obtain ⟨r_sf, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, hpin⟩ :=
    kernelForce_sliceMean_pinned_all_outsides L ha_pos ha_max
  refine ⟨r_sf, D₀, c_gain, T_c_max, β_c, h1, h2, h3, h4, h5, h6, ?_⟩
  intro Nc Nf _ _ hNf z₀ μ m S _ hS_ball Vc T_c hTc_nn hTc_le hVc β hβ A a S' _ hSS'
    Ψ' B' hΨ'_m hΨ'_b d U D_0 κ ℓ_c lam₀ ε₁ Φ
  have hΦ_c : Continuous Φ :=
    (continuous_stapledLinkAct_fineField (continuous_trPair L A) a ((z₀, μ) : Link4D Nc) 1).comp
      (continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e))
  exact stepSetCondExpect_cov_sub_mean_sliceCov_sq_le_of_pinned G
    L.carrier.continuous_wilsonPlaq (a_ker * β) β
    S S' hSS' hΦ_c.measurable hΨ'_m (BΦ := |a| * entrySum A)
    (fun U' : Link4D Nf → G ↦ abs_stapledLinkAct_le (fun g ↦ abs_trPair_le L A g) a
      (fun e ↦ carrierOnto L (U' e)) ((z₀, μ) : Link4D Nc) 1)
    hΨ'_b Vc
    (fun U' ↦ hpin hNf z₀ μ m S hS_ball Vc hTc_nn hTc_le hVc hβ A a U') d U

/-! ## Section 4 (`CSQ4`). The entries of the Hessian kernel -/

/-- **`CSQ4` (`hessKernel_sq_le_of_sliceMean_secondMoment`).** THE REDUCTION OF AN ENTRY OF THE
    HESSIAN KERNEL TO TWO SECOND MOMENTS, at the unit coarse field, for every sharpness and
    coupling. For two different coarse links `e`, `e'` and a slice `S` whose patches do not
    change the kernel force of `e'`: FROM a bound `M₂` of the second moment about a number `c`
    of the one-rung mean over `S` of the kernel force of `e`, and a bound `V` of the second
    moment about a number `d` of the kernel force of `e'`, both under the one-rung mean of the
    whole lattice at one outside `U`: `hessKernel e e' ^ 2 ≤ M₂ V`. -/
theorem hessKernel_sq_le_of_sliceMean_secondMoment {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)] (a β : ℝ)
    (X : rangeTangent L) (e e' : Link4D Nc) (hne : e' ≠ e)
    (S : Link4D Nf → Prop) [DecidablePred S]
    (hoff : ∀ (U' : Link4D Nf → G) (u : Subtype S → G),
      stapledLinkAct (trPair L (X.1 * 1)) a
          (fun ℓ ↦ carrierOnto L (patchLinks S u U' ℓ)) e' 1 =
        stapledLinkAct (trPair L (X.1 * 1)) a (fun ℓ ↦ carrierOnto L (U' ℓ)) e' 1)
    (c d : ℝ) {M₂ V : ℝ} (U : Link4D Nf → G)
    (hM₂ : stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β (fun _ ↦ True)
        (fun U' ↦
          (stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β S
              (fun U'' ↦
                stapledLinkAct (trPair L (X.1 * 1)) a (fun ℓ ↦ carrierOnto L (U'' ℓ)) e 1)
              (fun _ ↦ 1) U' - c) ^ 2)
        (fun _ ↦ 1) U ≤ M₂)
    (hV : stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β (fun _ ↦ True)
        (fun U' ↦
          (stapledLinkAct (trPair L (X.1 * 1)) a (fun ℓ ↦ carrierOnto L (U' ℓ)) e' 1 - d) ^ 2)
        (fun _ ↦ 1) U ≤ V) :
    hessKernel (carrierRange L) a β Nf (simpleGroupOneParamRegular L X) e e' ^ 2 ≤
      M₂ * V := by
  have hΦc : ∀ ℓ₀ : Link4D Nc, Continuous (fun U' : Link4D Nf → G ↦
      stapledLinkAct (trPair L (X.1 * 1)) a (fun ℓ ↦ carrierOnto L (U' ℓ)) ℓ₀ 1) := fun ℓ₀ ↦
    (continuous_stapledLinkAct_fineField (continuous_trPair L (X.1 * 1)) a ℓ₀ 1).comp
      (continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp (continuous_apply ℓ))
  have hΦb : ∀ (ℓ₀ : Link4D Nc) (U' : Link4D Nf → G),
      |stapledLinkAct (trPair L (X.1 * 1)) a (fun ℓ ↦ carrierOnto L (U' ℓ)) ℓ₀ 1| ≤
        |a| * entrySum (X.1 * 1) := fun ℓ₀ U' ↦
    abs_stapledLinkAct_le (fun g' ↦ abs_trPair_le L (X.1 * 1) g') a _ ℓ₀ 1
  have hcov := stepSetCondExpect_cov_sq_le_of_sliceMean G L.carrier.continuous_wilsonPlaq a β
    S (fun _ ↦ True) (fun _ _ ↦ trivial) (hΦc e).measurable (hΦc e').measurable
    (hΦb e) (hΦb e') (fun _ : Link4D Nc ↦ (1 : G)) hoff c d U
  have hΘ_m : Measurable (fun U' : Link4D Nf → G ↦
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β S
        (fun U'' ↦ stapledLinkAct (trPair L (X.1 * 1)) a (fun ℓ ↦ carrierOnto L (U'' ℓ)) e 1)
        (fun _ ↦ 1) U') :=
    measurable_stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.continuous_wilsonPlaq a β S
      (hΦc e).measurable (fun _ ↦ 1)
  have hΘ_b : ∀ U' : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β S
        (fun U'' ↦ stapledLinkAct (trPair L (X.1 * 1)) a (fun ℓ ↦ carrierOnto L (U'' ℓ)) e 1)
        (fun _ ↦ 1) U'| ≤ |a| * entrySum (X.1 * 1) := fun U' ↦
    abs_stepSetCondExpect_le G L.carrier.continuous_wilsonPlaq a β S (hΦc e).measurable
      (hΦb e) (fun _ ↦ 1) U'
  have hM_nn := stepSetCondExpect_sq_sub_const_nonneg G L.carrier.continuous_wilsonPlaq a β
    (fun _ ↦ True) hΘ_m hΘ_b c (fun _ : Link4D Nc ↦ (1 : G)) U
  have hV_nn := stepSetCondExpect_sq_sub_const_nonneg G L.carrier.continuous_wilsonPlaq a β
    (fun _ ↦ True) (hΦc e').measurable (hΦb e') d (fun _ : Link4D Nc ↦ (1 : G)) U
  rw [hessKernel_offDiag_eq_oneRung L a β X e e' hne U, neg_sq]
  exact hcov.trans (mul_le_mul hM₂ hV hV_nn (hM_nn.trans hM₂))

/-- **`CSQ4` (`hessKernel_sq_le_beyond_oneBall`).** THE SQUARE OF AN ENTRY OF THE HESSIAN
    KERNEL BEYOND ONE BALL, on every doubled torus, at the unit coarse field: for the coarse
    link `(z₀, μ)` and every coarse link `e'` whose two blocks lie beyond the ball of radius
    `m + 1 + D_sh` around `z₀`, the square of the entry is at most the square of the shield's
    bound of the cushion `m` times the bound of root 1191 of the second moment of the kernel
    force of `e'` at the cushion `m'`, for every two cushions and every `β ≥ β_0`. -/
theorem hessKernel_sq_le_beyond_oneBall
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_sh : ℕ) (c_p c_v β_0 : ℝ), 0 < D_sh ∧ 0 < c_p ∧ 0 < c_v ∧ 1 ≤ β_0 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) (m m' : ℕ) {β : ℝ} (_hβ : β_0 ≤ β)
        (X : rangeTangent L) (e' : Link4D Nc)
        (_hfar₁ : m + 1 + D_sh < siteInfDist z₀ e'.1)
        (_hfar₂ : m + 1 + D_sh < siteInfDist z₀ (shiftSite4D e'.1 e'.2)),
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let D_0 := annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1)
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := (15 * |a_ker * β| * frobNorm (X.1 * 1)) * chainSlopeConst κ ℓ_c lam₀ m / κ
        let D_0' := annulusShellDim4D L hNf e'.1 0 ((m' + 1) + 1)
        let lam₀' := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0' 0 : ℝ)
        let ε₁' := (15 * |a_ker * β| * frobNorm (X.1 * 1)) *
          chainSlopeConst κ ℓ_c lam₀' m' / κ
        hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
            ((z₀, μ) : Link4D Nc) e' ^ 2 ≤
          (2 * ε₁ + 4 * (|a_ker * β| * entrySum (X.1 * 1)) *
              ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_p * β / 4))) ^ 2 *
            ((15 * |a_ker * β| * frobNorm (X.1 * 1)) ^ 2 / κ + ε₁' ^ 2 +
              (2 * (|a_ker * β| * entrySum (X.1 * 1))) ^ 2 *
                (((2 * (m' + 1) + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_v * β / 4)))) := by
  obtain ⟨r_sf, D₀, c_gain, T_c_max, β_c, _, _, _, hcg_pos, hTc_pos, hβc_1, hkf⟩ :=
    kernelForce_cov_sq_decay_all_outsides L ha_pos ha_max
  obtain ⟨r_sf', D₀', c_gain', T_c_max', β_c', _, _, _, hcg_pos', hTc_pos', _, hsm⟩ :=
    kernelForce_secondMoment_all_outsides L ha_pos ha_max
  refine ⟨D₀ + 4, c_gain, c_gain', max β_c β_c', Nat.succ_pos _, hcg_pos, hcg_pos',
    hβc_1.trans (le_max_left _ _), ?_⟩
  intro Nc Nf _ _ hNf z₀ μ m m' β hβ X e' hfar₁ hfar₂ κ ℓ_c D_0 lam₀ ε₁ D_0' lam₀' ε₁'
  have hβ1 : β_c ≤ β := (le_max_left _ _).trans hβ
  have hβ2 : β_c' ≤ β := (le_max_right _ _).trans hβ
  have hoff : ∀ ℓ' : Link4D Nf,
      (fineBlock4D hNf ℓ'.1 = e'.1 ∨ fineBlock4D hNf ℓ'.1 = shiftSite4D e'.1 e'.2) →
      ¬ regNonTreeLinkSet hNf (concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4))) ℓ' := by
    intro ℓ' hℓ' hS
    obtain ⟨_, hmem⟩ := hS
    have hd := (Finset.mem_filter.mp hmem).2
    rcases hℓ' with h | h
    · rw [h] at hd; omega
    · rw [h] at hd; omega
  have hne : e' ≠ ((z₀, μ) : Link4D Nc) := by
    intro h
    have h0 : siteInfDist z₀ e'.1 = 0 := by rw [h]; exact siteInfDist_self z₀
    omega
  have hplaq : ∀ P_c : Plaquette4D Nc,
      pairDeficit L.carrier.rep 1
        (plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) P_c) ≤ 0 := fun P_c ↦ by
    have h1' : plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) P_c = 1 := by
      simp [plaquetteHolonomy4D]
    rw [h1', pairDeficit_self]
  have hΦc : Continuous (fun U' : Link4D Nf → G ↦
      stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) (fun ℓ ↦ carrierOnto L (U' ℓ)) e' 1) :=
    (continuous_stapledLinkAct_fineField (continuous_trPair L (X.1 * 1)) (a_ker * β) e' 1).comp
      (continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp (continuous_apply ℓ))
  obtain ⟨d, _, hd⟩ := hsm hNf e'.1 e'.2 m' (fun _ ↦ True) (fun _ _ _ ↦ trivial) (fun _ ↦ 1)
    (T_c := 0) le_rfl hTc_pos'.le (fun P_c _ ↦ hplaq P_c) hβ2 (X.1 * 1) (a_ker * β)
  have hcov := hkf hNf z₀ μ m
    (regNonTreeLinkSet hNf (concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4))))
    (fun e he hb ↦ And.intro he hb) (fun _ ↦ 1)
    (T_c := 0) le_rfl hTc_pos.le (fun P_c _ ↦ hplaq P_c) hβ1
    (X.1 * 1) (a_ker * β) (fun _ ↦ True) (fun _ _ ↦ trivial)
    (fun U' ↦
      stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) (fun ℓ ↦ carrierOnto L (U' ℓ)) e' 1)
    (B' := |a_ker * β| * entrySum (X.1 * 1)) hΦc.measurable
    (fun U' ↦ abs_stapledLinkAct_le (fun g' ↦ abs_trPair_le L (X.1 * 1) g') (a_ker * β) _ e' 1)
    (fun U' u ↦ stapledLinkAct_congr_of_twoBlocks hNf (trPair L (X.1 * 1)) (a_ker * β) e'
      (fun ℓ' hℓ' ↦ by
        rw [patchLinks_of_neg _ u U' (hoff ℓ' hℓ')]) 1)
    d (fun _ ↦ 1)
  have hV := hd (fun _ ↦ 1)
  rw [hessKernel_offDiag_eq_oneRung L (a_ker * β) β X ((z₀, μ) : Link4D Nc) e' hne
    (fun _ ↦ 1), neg_sq]
  exact hcov.trans (mul_le_mul_of_nonneg_left hV (sq_nonneg _))

/-- **`CSQ4` (`hessKernel_add_mean_ballCov_sq_le`).** EVERY OFF-DIAGONAL ENTRY OF THE HESSIAN
    KERNEL IS, UP TO THE SHIELD'S BOUND TIMES THE ROOT OF A SECOND MOMENT, MINUS THE MEAN OVER
    THE OUTSIDES OF THE COVARIANCE OF THE TWO KERNEL FORCES INSIDE ONE BALL. On every doubled
    torus, at the unit coarse field, for the coarse link `(z₀, μ)` and EVERY other coarse link
    `e'` (inside the ball or beyond it), with `S_b` the links of the ball of radius
    `m + 1 + D_sh` around `z₀` off the tree: the square of the sum of the entry and of the
    one-rung mean of the whole lattice of the covariance of the two forces under the one-rung
    mean of `S_b` is at most the square of the shield's bound of the cushion `m` times the
    bound of root 1191 of the second moment of the kernel force of `e'` at the cushion `m'`,
    for every two cushions and every `β ≥ β_0`. -/
theorem hessKernel_add_mean_ballCov_sq_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {a_ker : ℝ} (ha_pos : 0 < a_ker)
    (ha_max : a_ker ≤ 1 / (10 ^ 17 * (L.repDim : ℝ) ^ 2)) :
    ∃ (D_sh : ℕ) (c_p c_v β_0 : ℝ), 0 < D_sh ∧ 0 < c_p ∧ 0 < c_v ∧ 1 ≤ β_0 ∧
      ∀ {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
        (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
        (z₀ : Site4D Nc) (μ : Fin 4) (m m' : ℕ) {β : ℝ} (_hβ : β_0 ≤ β)
        (X : rangeTangent L) (e' : Link4D Nc) (_hne : e' ≠ ((z₀, μ) : Link4D Nc)),
        let κ := kappaStapledChart L a_ker β
        let ℓ_c := annulusCleanCrossConst L (a_ker * β) β
        let D_0 := annulusShellDim4D L hNf z₀ 0 ((m + 1) + 1)
        let lam₀ := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0 0 : ℝ)
        let ε₁ := (15 * |a_ker * β| * frobNorm (X.1 * 1)) * chainSlopeConst κ ℓ_c lam₀ m / κ
        let D_0' := annulusShellDim4D L hNf e'.1 0 ((m' + 1) + 1)
        let lam₀' := (72 * Real.sqrt (L.repDim : ℝ) * β +
          480 * Real.sqrt (L.repDim : ℝ) * (a_ker * β)) * Real.sqrt (D_0' 0 : ℝ)
        let ε₁' := (15 * |a_ker * β| * frobNorm (X.1 * 1)) *
          chainSlopeConst κ ℓ_c lam₀' m' / κ
        (hessKernel (carrierRange L) (a_ker * β) β Nf (simpleGroupOneParamRegular L X)
              ((z₀, μ) : Link4D Nc) e' +
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
              (fun _ ↦ True)
              (fun U' ↦
                stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                    (regNonTreeLinkSet hNf (concentricBlockBall4D z₀ ((m + 1) + D_sh)))
                    (fun U'' ↦
                      stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β)
                          (fun ℓ ↦ carrierOnto L (U'' ℓ)) ((z₀, μ) : Link4D Nc) 1 *
                        stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β)
                          (fun ℓ ↦ carrierOnto L (U'' ℓ)) e' 1)
                    (fun _ ↦ 1) U' -
                  stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                      (regNonTreeLinkSet hNf (concentricBlockBall4D z₀ ((m + 1) + D_sh)))
                      (fun U'' ↦
                        stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β)
                          (fun ℓ ↦ carrierOnto L (U'' ℓ)) ((z₀, μ) : Link4D Nc) 1)
                      (fun _ ↦ 1) U' *
                    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq (a_ker * β) β
                      (regNonTreeLinkSet hNf (concentricBlockBall4D z₀ ((m + 1) + D_sh)))
                      (fun U'' ↦
                        stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β)
                          (fun ℓ ↦ carrierOnto L (U'' ℓ)) e' 1)
                      (fun _ ↦ 1) U')
              (fun _ ↦ 1) (fun _ ↦ 1)) ^ 2 ≤
          (2 * ε₁ + 4 * (|a_ker * β| * entrySum (X.1 * 1)) *
              ((2 * (m + 1) + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_p * β / 4))) ^ 2 *
            ((15 * |a_ker * β| * frobNorm (X.1 * 1)) ^ 2 / κ + ε₁' ^ 2 +
              (2 * (|a_ker * β| * entrySum (X.1 * 1))) ^ 2 *
                (((2 * (m' + 1) + 9 : ℕ) : ℝ) ^ 4 * Real.exp (-(c_v * β / 4)))) := by
  obtain ⟨r_sf, D₀, c_gain, T_c_max, β_c, _, _, _, hcg_pos, hTc_pos, hβc_1, hkf⟩ :=
    kernelForce_cov_sub_mean_ballCov_sq_le L ha_pos ha_max
  obtain ⟨r_sf', D₀', c_gain', T_c_max', β_c', _, _, _, hcg_pos', hTc_pos', _, hsm⟩ :=
    kernelForce_secondMoment_all_outsides L ha_pos ha_max
  refine ⟨D₀ + 4, c_gain, c_gain', max β_c β_c', Nat.succ_pos _, hcg_pos, hcg_pos',
    hβc_1.trans (le_max_left _ _), ?_⟩
  intro Nc Nf _ _ hNf z₀ μ m m' β hβ X e' hne κ ℓ_c D_0 lam₀ ε₁ D_0' lam₀' ε₁'
  have hβ1 : β_c ≤ β := (le_max_left _ _).trans hβ
  have hβ2 : β_c' ≤ β := (le_max_right _ _).trans hβ
  have hplaq : ∀ P_c : Plaquette4D Nc,
      pairDeficit L.carrier.rep 1
        (plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) P_c) ≤ 0 := fun P_c ↦ by
    have h1' : plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) P_c = 1 := by
      simp [plaquetteHolonomy4D]
    rw [h1', pairDeficit_self]
  have hΦc : Continuous (fun U' : Link4D Nf → G ↦
      stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) (fun ℓ ↦ carrierOnto L (U' ℓ)) e' 1) :=
    (continuous_stapledLinkAct_fineField (continuous_trPair L (X.1 * 1)) (a_ker * β) e' 1).comp
      (continuous_pi fun ℓ ↦ (continuous_carrierOnto L).comp (continuous_apply ℓ))
  obtain ⟨d, _, hd⟩ := hsm hNf e'.1 e'.2 m' (fun _ ↦ True) (fun _ _ _ ↦ trivial) (fun _ ↦ 1)
    (T_c := 0) le_rfl hTc_pos'.le (fun P_c _ ↦ hplaq P_c) hβ2 (X.1 * 1) (a_ker * β)
  have hcov := hkf hNf z₀ μ m
    (regNonTreeLinkSet hNf (concentricBlockBall4D z₀ ((m + 1) + (D₀ + 4))))
    (fun e he hb ↦ And.intro he hb) (fun _ ↦ 1)
    (T_c := 0) le_rfl hTc_pos.le (fun P_c _ ↦ hplaq P_c) hβ1
    (X.1 * 1) (a_ker * β) (fun _ ↦ True) (fun _ _ ↦ trivial)
    (fun U' ↦
      stapledLinkAct (trPair L (X.1 * 1)) (a_ker * β) (fun ℓ ↦ carrierOnto L (U' ℓ)) e' 1)
    (B' := |a_ker * β| * entrySum (X.1 * 1)) hΦc.measurable
    (fun U' ↦ abs_stapledLinkAct_le (fun g' ↦ abs_trPair_le L (X.1 * 1) g') (a_ker * β) _ e' 1)
    d (fun _ ↦ 1)
  have hV := hd (fun _ ↦ 1)
  have hflip : ∀ x y : ℝ, (-x + y) ^ 2 = (x - y) ^ 2 := fun x y ↦ by ring
  rw [hessKernel_offDiag_eq_oneRung L (a_ker * β) β X ((z₀, μ) : Link4D Nc) e' hne
    (fun _ ↦ 1), hflip]
  exact hcov.trans (mul_le_mul_of_nonneg_left hV (sq_nonneg _))

end

end Aperanton.CovarianceThroughTheSecondMomentOfTheSliceMeanAndFarHessianKernelEntries4D
