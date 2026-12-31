/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FormOfTheTowerIsUnchangedByThePermutationsOfTheAxesAndItsKernelIsSymmetricNull4D
import Aperanton.FormOfTheNextLevelAtTheUnitFieldFromTheFormOfTheLevelBelowWithASquaredError4D
import Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D
/-!
# The error of the form of a level comes back halved, and the sharpness is its curl number

Namespace
`Aperanton.ErrorOfTheFormOfALevelComesBackHalvedAndTheSharpnessIsItsCurlNumber4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`SymNullKernel`, `kerForm`, `margCurl`, `margAniso`, `irrFactor`, `irrConst`, `irrKer_bounds`,
`abs_gaugeNull_lifts_sub_marginal_le`, `abs_curlPair_lifts_le`, `abs_anisoPair_lifts_le` (root
2782): a symmetric kernel null on gradients, its form along the lifts of two links, its two
marginal numbers and the contraction of the rest; `TailedLift` (root 2780): a lift with an
exponential tail; `TreeLift` (root 2805), `IsLinkLift` (the module of the form at the unit
field): the lifts of a ladder with the stapled average; `symNullKernel_combo`,
`margCurl_combo`, `margAniso_combo` (the module of the permutations of the axes);
`towerKernel` (root 2786), `towerPow` (the module of the second derivative near the unit
field).

## What it proves

1. `kerForm_add_grad`, `GaugedTail`, `curlNum`, `anisoNum`, `abs_kerForm_gaugedTails_le`: THE
   FORM OF A KERNEL NULL ON GRADIENTS ALONG THE LIFTS OF TWO LINKS READS THEM UP TO THEIR
   GAUGES: its irrelevant part contracts with `irrFactor`, its two marginal numbers carry a
   number of the lifts.
2. `levelSharp`, `levelErr`, `margCurl_levelErr`: THE SHARPNESS OF A LEVEL IS THE CURL NUMBER OF ITS
   KERNEL OVER THE ONE OF THE EXACT TOWER AT ITS DEPTH, and with it the curl number of the error of
   the form is zero. `margAniso_levelErr`: its second number.
3. `margNumbers_near`, `abs_levelSharp_sub_le`, `half_le_levelSharp`, `abs_levelErr_le`: the
   sharpness and the error of the form of the next level from the distance of its kernel to a
   multiple of the one of the tower.
4. `exists_form_recursion`: THE ERROR OF THE FORM OF A LEVEL COMES BACK WITH HALF ITS SIZE
   AFTER `m` BLOCK STEPS, AND THE SHARPNESS MOVES BY A SMALL PART OF ITSELF, FOR ANY AVERAGE
   WHOSE LIFTS ARE TAILED: the curl number of the error is zero by the choice of the
   sharpness, its second number is at most `ρ₀ ε`, and the rest contracts.
   `exists_ladder_form_recursion`: the same between two levels of a ladder of block steps with
   the stapled average.

## The row

Root 2782 contracts the part of a kernel beyond its two marginal numbers. A recursion of the form
also has to say what the two numbers do. Here the first is absorbed into the sharpness of the level,
exactly, and the second is a hypothesis with its number, which the reflections of the axes make zero
for the average over them.

## The constants at the values the hypotheses force

At `amin = 1 / 2`, `amax = 2` (`qa_const.cjs` beside the module's text in the working folder): the
error over the distance of the kernels is at most `2 + 1280 P`, `P = towerPow = 10 ^ 252`; the least
`m` with `irrFactor irrConst <= 1 / 4` is `1577`, and at `m = 3765` it is `10 ^ (-652)`;
`anisoNum = 10 ^ 382`. AGAINST THE QUANTITY THEY ARE USED WITH: the contraction is asked below
`1 / (8 (2 + 1280 P))`, which `m` provides, and `ρ₀` below the inverse of `anisoNum` and of
`2 + 1280 P`; the numbers are free of the box and of the depth.

## The controls

`E = 0`: the sharpness stays within `κ ρ₀ ε` and the error is what is fresh. `K = c Q`: the
sharpness is `c` and the error is zero. A kernel with the curl number of `Q` alone moves the
sharpness and leaves no error; one with the second number alone is the case the hypothesis on
it bounds.

## The field it works towards

The member `form` of the class of a level (`LevelBounds`, root 2727; the plan page of the wall,
sections 24.80 to 24.83) at every level by induction on the depth, with the sharpness of every level
defined by its kernel. With it the chart modulus of the weight of every level (the ingredient
(iii-a) of root 845) through `su2_chartModulusOfLevelWeights` (root 2727), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`kerForm_grad_right`; `kerForm_comm_of_symNull`; `kerForm_add_right`; `kerForm_add_grad`;
`GaugedTail`; `curlNum`; `anisoNum`; `anisoNum_nonneg`; `irrConst_pos`;
`abs_kerForm_gaugedTails_le`; `levelSharp`; `levelErr`; `kernel_eq_sharp_mul`;
`symNullKernel_levelErr`; `margCurl_levelErr`; `margAniso_levelErr`; `margNumbers_near`;
`abs_levelSharp_sub_le`; `half_le_levelSharp`; `abs_levelErr_le`; `exists_irrFactor_le`;
`exists_form_recursion`; `corner_eq_cornerSeq`; `gaugedTail_of_treeLift`;
`exists_ladder_form_recursion`.

## The domain of the statements

Real kernels of the links of cubic boxes of four dimensions with at least two sites on a side;
sections 1 to 3 for every average whose lifts are tailed, with their numbers `A`, `S`, `γ`; the last
statement for the ladder with the stapled average and sharpnesses in an interval of positive
numbers; the curl number of the kernel of the tower is at least one half, a hypothesis.
-/

set_option autoImplicit false

namespace Aperanton.ErrorOfTheFormOfALevelComesBackHalvedAndTheSharpnessIsItsCurlNumber4D

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.ChartFieldsOfARegionAgainstTheirBackgroundTheirLiftsAndTheSumsOfAChartTriple4D
open Aperanton.NearlyCriticalPointsAndExactLiftsFromAModelOfTheSecondDerivativeOfAPotential4D
open Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D

noncomputable section

open Aperanton.LatticeGaugeModel4D
open Aperanton.Peristrophe (cube4)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D scaleBox4D_apply)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist)
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.CurlsAndNormsOfThePotentialsOfAChainAtEveryLevelInWeightedNorms4D (cornerSeq)
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D
  (chainConst)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D (curlPair)
open Aperanton.GaugeNullFormOfTwoLinkFieldsIsTwoInvariantsPlusOneMoreDifference4D (anisoPair)
open Aperanton.FormOfALevelAlongTheLiftsOfTwoCoarseLinksInTheWeightsOfTheirDistance4D
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (TailedLift distPow liftAmp liftRate liftRate_pos liftRate_le)
open Aperanton.TheExactLiftOfOneCoarseLinkThroughAChainIsTheSmoothLiftInTheTreeGauge4D
  (TreeLift scaleBox4D_add)
open Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D
  (pairPow pairPow_pos distPow_sub_eq)
open Aperanton.SecondDerivativeOfALevelNearTheUnitAgainstTheKernelOfTheTowerUpToAGaugeChange4D
  (towerPow towerPow_nonneg abs_towerKernel_le_pairPow)
open Aperanton.OrderOfTheConstantsOfAStepAndTheThirdOrderOfTheNextLevelWithHalfItsConstant4D
  (exists_factor_le)
open Aperanton.FormOfTheTowerIsUnchangedByThePermutationsOfTheAxesAndItsKernelIsSymmetricNull4D
  (symNullKernel_combo margCurl_combo margAniso_combo)
open Aperanton.FormOfTheNextLevelAtTheUnitFieldFromTheFormOfTheLevelBelowWithASquaredError4D
  (IsLinkLift)

/-! ## Section 1. The form of a gauge-null kernel along the lifts of two coarse links -/

section Lifts

section Gradients

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {q : Link4D N → Link4D N → ℝ}

/-- The form of a kernel null on gradients vanishes at a gradient in the second place. -/
theorem kerForm_grad_right (hq : SymNullKernel q) (X : Link4D N → ℝ) (φ : Site4D N → ℝ) :
    kerForm q X (latticeGrad4D φ) = 0 := by
  unfold kerForm
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have e1 : ∑ e' : Link4D N, q e e' * X e * latticeGrad4D φ e' =
      X e * ∑ e' : Link4D N, q e e' * (φ (shiftSite4D e'.1 e'.2) - φ e'.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    change q e e' * X e * (φ (shiftSite4D e'.1 e'.2) - φ e'.1) = _
    ring
  rw [e1, hq.gaugeNull φ e, mul_zero]

theorem kerForm_comm_of_symNull (hq : SymNullKernel q) (X Y : Link4D N → ℝ) :
    kerForm q X Y = kerForm q Y X := by
  unfold kerForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_
  rw [hq.symm e' e]
  ring

theorem kerForm_add_right (q : Link4D N → Link4D N → ℝ) (X Y Z : Link4D N → ℝ) :
    kerForm q X (Y + Z) = kerForm q X Y + kerForm q X Z := by
  unfold kerForm
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- **The form of a kernel null on gradients reads two link fields up to their gauges.** -/
theorem kerForm_add_grad (hq : SymNullKernel q) (X Y : Link4D N → ℝ) (φ ψ : Site4D N → ℝ) :
    kerForm q (X + latticeGrad4D φ) (Y + latticeGrad4D ψ) = kerForm q X Y := by
  rw [kerForm_add_right, kerForm_grad_right hq, add_zero, kerForm_comm_of_symNull hq,
    kerForm_add_right, kerForm_grad_right hq, add_zero, kerForm_comm_of_symNull hq]

end Gradients

section Scale

variable {N' : Fin 4 → ℕ} [∀ μ, NeZero (N' μ)] {m : ℕ} {A S γ : ℝ}

/-- **`w` IS A LIFT OF THE LINK `e₀` THROUGH `m` DOUBLINGS UP TO A GAUGE**: a tailed lift plus the
    gradient of a site function. -/
def GaugedTail (N' : Fin 4 → ℕ) [∀ μ, NeZero (N' μ)] (m : ℕ) (A S γ : ℝ) (e₀ : Link4D N')
    (w : Link4D (scaleBox4D m N') → ℝ) : Prop :=
  ∃ (v : Link4D (scaleBox4D m N') → ℝ) (χ : Site4D (scaleBox4D m N') → ℝ),
    TailedLift N' m A S γ e₀ v ∧ w = v + latticeGrad4D χ

/-- The number of the pairing of the curls of two lifts in the weight of their distance. -/
def curlNum (A S γ : ℝ) (m : ℕ) : ℝ :=
  nearPairFactor γ m * A ^ 2 + farPairConst S γ * (1 / 2) ^ m * (24 * 3 ^ 20)

/-- The number of the second invariant of two lifts in the weight of their distance. -/
def anisoNum (A S γ : ℝ) (m : ℕ) : ℝ :=
  nearPairFactor γ m * (8 * A ^ 2) + farPairConst S γ * (1 / 2) ^ m * (192 * 3 ^ 20)

theorem anisoNum_nonneg (hγ : 0 < γ) (A S : ℝ) (m : ℕ) : 0 ≤ anisoNum A S γ m := by
  have h1 := nearPairFactor_nonneg hγ m
  have h2 := farPairConst_nonneg hγ S
  unfold anisoNum
  positivity

theorem irrConst_pos : 0 < irrConst := by
  unfold irrConst
  positivity

/-- **THE FORM OF A GAUGE-NULL KERNEL ALONG THE LIFTS OF TWO LINKS, UP TO THEIR GAUGES**: the
    irrelevant part contracts, the two marginal parts carry a number of the lifts. -/
theorem abs_kerForm_gaugedTails_le {M : ℕ} (hN' : ∀ μ, N' μ = M) (hS : 0 ≤ S) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1 / 64) (hm1 : 1 ≤ m) {e₁ e₂ : Link4D N'} {w₁ w₂ : Link4D (scaleBox4D m N') → ℝ}
    (l₁ : GaugedTail N' m A S γ e₁ w₁) (l₂ : GaugedTail N' m A S γ e₂ w₂)
    {q : Link4D (scaleBox4D m N') → Link4D (scaleBox4D m N') → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hs : SymNullKernel q) (hq : ∀ e e', |q e e'| ≤ η * pairPow 20 e.1 e'.1) :
    |kerForm q w₁ w₂| ≤ (irrFactor A S γ m * (irrConst * η) + |margCurl q| * curlNum A S γ m +
      |margAniso q| * anisoNum A S γ m) * pairPow 20 e₁.1 e₂.1 := by
  obtain ⟨v₁, χ₁, y₁, rfl⟩ := l₁
  obtain ⟨v₂, χ₂, y₂, rfl⟩ := l₂
  have hA : 0 ≤ A := y₁.size.curl_nonneg
  have k1 := abs_gaugeNull_lifts_sub_marginal_le hN' hA hS hγ hγ1 hm1 y₁ y₂ hη hs
    fun e e' ↦ by
      rw [distPow_sub_eq]
      exact hq e e'
  have k2 := abs_curlPair_lifts_le hS hγ hγ1 hm1 y₁ y₂
  have k3 := abs_anisoPair_lifts_le hS hγ hγ1 hm1 y₁ y₂
  rw [distPow_sub_eq] at k1 k2 k3
  rw [kerForm_add_grad hs]
  obtain ⟨a, ha⟩ : ∃ x, x = kerForm q v₁ v₂ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ x, x = margCurl q * curlPair v₁ v₂ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ x, x = margAniso q * anisoPair v₁ v₂ := ⟨_, rfl⟩
  have j2 : |b| ≤ |margCurl q| * (curlNum A S γ m * pairPow 20 e₁.1 e₂.1) := by
    rw [hb, abs_mul]
    exact mul_le_mul_of_nonneg_left k2 (abs_nonneg _)
  have j3 : |d| ≤ |margAniso q| * (anisoNum A S γ m * pairPow 20 e₁.1 e₂.1) := by
    rw [hd, abs_mul]
    exact mul_le_mul_of_nonneg_left k3 (abs_nonneg _)
  rw [← ha, ← hb, ← hd] at k1
  rw [← ha]
  have j4 : |a| ≤ |a - (b - d)| + (|b| + |d|) := by
    have e1 : a = a - (b - d) + (b - d) := by ring
    calc |a| = |a - (b - d) + (b - d)| := by rw [← e1]
      _ ≤ |a - (b - d)| + |b - d| := abs_add_le _ _
      _ ≤ |a - (b - d)| + (|b| + |d|) := add_le_add le_rfl (abs_sub b d)
  refine j4.trans ((add_le_add k1 (add_le_add j2 j3)).trans (le_of_eq ?_))
  ring

end Scale

end Lifts

/-! ## Section 2. The sharpness of a level is the curl number of its kernel -/

section Sharpness

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **THE SHARPNESS OF A LEVEL**: the curl number of its kernel over the one of the kernel of the
    exact tower at its depth. -/
def levelSharp (K Q : Link4D N → Link4D N → ℝ) : ℝ := margCurl K / margCurl Q

/-- **THE ERROR OF THE FORM OF A LEVEL**: its kernel over its sharpness, less the kernel of the
    exact tower. -/
def levelErr (K Q : Link4D N → Link4D N → ℝ) (e e' : Link4D N) : ℝ :=
  (levelSharp K Q)⁻¹ * K e e' + -1 * Q e e'

variable {K Q : Link4D N → Link4D N → ℝ}

theorem kernel_eq_sharp_mul (hs : levelSharp K Q ≠ 0) (e e' : Link4D N) :
    K e e' = levelSharp K Q * (Q e e' + levelErr K Q e e') := by
  have h1 : levelSharp K Q * (levelSharp K Q)⁻¹ = 1 := mul_inv_cancel₀ hs
  unfold levelErr
  linear_combination -(K e e') * h1

theorem symNullKernel_levelErr (hK : SymNullKernel K) (hQ : SymNullKernel Q) :
    SymNullKernel (levelErr K Q) :=
  symNullKernel_combo hK hQ (levelSharp K Q)⁻¹ (-1)

/-- **The curl number of the error of the form of a level is zero.** -/
theorem margCurl_levelErr (hs : levelSharp K Q ≠ 0) : margCurl (levelErr K Q) = 0 := by
  have e1 : margCurl (levelErr K Q) = (levelSharp K Q)⁻¹ * margCurl K + -1 * margCurl Q :=
    margCurl_combo K Q (levelSharp K Q)⁻¹ (-1)
  have h1 : margCurl K ≠ 0 := fun h ↦ hs (by unfold levelSharp; rw [h, zero_div])
  rw [e1]
  unfold levelSharp
  rw [inv_div, div_mul_cancel₀ _ h1]
  ring

theorem margAniso_levelErr (K Q : Link4D N → Link4D N → ℝ) :
    margAniso (levelErr K Q) = (levelSharp K Q)⁻¹ * margAniso K - margAniso Q := by
  have e1 : margAniso (levelErr K Q) = (levelSharp K Q)⁻¹ * margAniso K + -1 * margAniso Q :=
    margAniso_combo K Q (levelSharp K Q)⁻¹ (-1)
  rw [e1]
  ring

/-- The two marginal numbers of two kernels near each other in the power weight. -/
theorem margNumbers_near {M : ℕ} [NeZero M] (hN : N = cube4 M) (hM : 2 ≤ M)
    (hK : SymNullKernel K) (hQ : SymNullKernel Q) {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 ≤ δ)
    (h : ∀ e e', |K e e' - κ * Q e e'| ≤ κ * δ * pairPow 20 e.1 e'.1) :
    |margCurl K - κ * margCurl Q| ≤ 320 * (κ * δ) ∧
      |margAniso K - κ * margAniso Q| ≤ 128 * (κ * δ) := by
  have hq : ∀ e e', |1 * K e e' + -κ * Q e e'| ≤ κ * δ * distPow 20 (e'.1 - e.1) := fun e e' ↦ by
    rw [distPow_sub_eq, one_mul, neg_mul, ← sub_eq_add_neg]
    exact h e e'
  obtain ⟨⟨h1, h2⟩, -⟩ := irrKer_bounds hN hM (mul_nonneg hκ hδ)
    (symNullKernel_combo hK hQ 1 (-κ)) hq
  rw [margCurl_combo, one_mul, neg_mul, ← sub_eq_add_neg] at h1
  rw [margAniso_combo, one_mul, neg_mul, ← sub_eq_add_neg] at h2
  exact ⟨h1, h2⟩

variable {κ δ : ℝ}

/-- **THE SHARPNESS OF THE NEXT LEVEL IS NEAR THE ONE OF THE LEVEL BELOW**, by the error of the
    kernel in the power weight. -/
theorem abs_levelSharp_sub_le {M : ℕ} [NeZero M] (hN : N = cube4 M) (hM : 2 ≤ M)
    (hK : SymNullKernel K) (hQ : SymNullKernel Q) (hQ1 : 1 / 2 ≤ margCurl Q) (hκ : 0 ≤ κ)
    (hδ : 0 ≤ δ) (h : ∀ e e', |K e e' - κ * Q e e'| ≤ κ * δ * pairPow 20 e.1 e'.1) :
    |levelSharp K Q - κ| ≤ κ * (640 * δ) := by
  have h1 := (margNumbers_near hN hM hK hQ hκ hδ h).1
  have hQ0 : 0 < margCurl Q := by linarith
  have e1 : levelSharp K Q - κ = (margCurl K - κ * margCurl Q) / margCurl Q := by
    unfold levelSharp
    rw [sub_div, mul_div_assoc, div_self hQ0.ne', mul_one]
  rw [e1, abs_div, abs_of_pos hQ0, div_le_iff₀ hQ0]
  have h2 := mul_le_mul_of_nonneg_left hQ1 (mul_nonneg hκ (by positivity : 0 ≤ 640 * δ))
  linarith [(by ring : κ * (640 * δ) * (1 / 2) = 320 * (κ * δ))]

theorem half_le_levelSharp {M : ℕ} [NeZero M] (hN : N = cube4 M) (hM : 2 ≤ M)
    (hK : SymNullKernel K) (hQ : SymNullKernel Q) (hQ1 : 1 / 2 ≤ margCurl Q) (hκ : 0 ≤ κ)
    (hδ : 0 ≤ δ) (hδ1 : 1280 * δ ≤ 1)
    (h : ∀ e e', |K e e' - κ * Q e e'| ≤ κ * δ * pairPow 20 e.1 e'.1) :
    κ / 2 ≤ levelSharp K Q := by
  have h1 := (abs_le.mp (abs_levelSharp_sub_le hN hM hK hQ hQ1 hκ hδ h)).1
  have h2 := mul_le_mul_of_nonneg_left (by linarith : 640 * δ ≤ 1 / 2) hκ
  linarith

/-- **THE ERROR OF THE FORM OF THE NEXT LEVEL IN THE POWER WEIGHT**: from the error of its kernel
    against the sharpness of the level below, with a number of the exact tower. -/
theorem abs_levelErr_le {M : ℕ} [NeZero M] (hN : N = cube4 M) (hM : 2 ≤ M)
    (hK : SymNullKernel K) (hQ : SymNullKernel Q) (hQ1 : 1 / 2 ≤ margCurl Q) (hκ : 0 < κ)
    (hδ : 0 ≤ δ) (hδ1 : 1280 * δ ≤ 1)
    (h : ∀ e e', |K e e' - κ * Q e e'| ≤ κ * δ * pairPow 20 e.1 e'.1) {P : ℝ}
    (hP : ∀ e e', |Q e e'| ≤ P * pairPow 20 e.1 e'.1) (e e' : Link4D N) :
    |levelErr K Q e e'| ≤ (2 + 1280 * P) * δ * pairPow 20 e.1 e'.1 := by
  have h1 := abs_levelSharp_sub_le hN hM hK hQ hQ1 hκ.le hδ h
  have h2 := half_le_levelSharp hN hM hK hQ hQ1 hκ.le hδ hδ1 h
  obtain ⟨s, hs⟩ : ∃ s, s = levelSharp K Q := ⟨_, rfl⟩
  have e0 : levelErr K Q e e' = s⁻¹ * K e e' + -1 * Q e e' := by
    rw [hs]
    rfl
  rw [← hs] at h1 h2
  have hs0 : 0 < s := by linarith
  have h3 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs0.ne'
  have e1 : s⁻¹ * K e e' + -1 * Q e e' =
      s⁻¹ * ((K e e' - κ * Q e e') + (κ - s) * Q e e') := by
    linear_combination Q e e' * h3
  have hp := pairPow_pos 20 e.1 e'.1
  have h4 : |(K e e' - κ * Q e e') + (κ - s) * Q e e'| ≤
      κ * δ * pairPow 20 e.1 e'.1 + κ * (640 * δ) * (P * pairPow 20 e.1 e'.1) := by
    refine (abs_add_le _ _).trans (add_le_add (h e e') ?_)
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul h1 (hP e e') (abs_nonneg _) (by positivity)
  have h5 : s⁻¹ * κ ≤ 2 := by
    rw [inv_mul_le_iff₀ hs0]
    linarith
  have h6 : 0 ≤ (δ + 640 * δ * P) * pairPow 20 e.1 e'.1 := by
    have k1 : 0 ≤ κ * ((δ + 640 * δ * P) * pairPow 20 e.1 e'.1) := by
      refine le_trans (abs_nonneg _) (h4.trans (le_of_eq ?_))
      ring
    exact nonneg_of_mul_nonneg_right k1 hκ
  rw [e0, e1, abs_mul, abs_of_pos (inv_pos.mpr hs0)]
  refine (mul_le_mul_of_nonneg_left h4 (inv_pos.mpr hs0).le).trans ?_
  calc s⁻¹ * (κ * δ * pairPow 20 e.1 e'.1 + κ * (640 * δ) * (P * pairPow 20 e.1 e'.1)) =
      s⁻¹ * κ * ((δ + 640 * δ * P) * pairPow 20 e.1 e'.1) := by ring
    _ ≤ 2 * ((δ + 640 * δ * P) * pairPow 20 e.1 e'.1) := mul_le_mul_of_nonneg_right h5 h6
    _ = (2 + 1280 * P) * δ * pairPow 20 e.1 e'.1 := by ring

end Sharpness

/-! ## Section 3. The error of the form comes back with half its size -/

section Recursion

/-- The factor of an irrelevant form is, from some number of steps on, at most any positive
    number. -/
theorem exists_irrFactor_le {A S γ ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → irrFactor A S γ m ≤ ε := by
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * A ^ 2 * (1 + 128 / γ) ^ 20 + farPairConst S γ := ⟨_, rfl⟩
  have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 20 * (1 / 2) ^ (n + 1))
      Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ (n : ℝ) ^ 20 * (1 / 2) ^ n) 1).mpr
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one 20 (by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        norm_num))
  have h2 := h1.const_mul (2 * C)
  rw [mul_zero] at h2
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (h2.eventually (gt_mem_nhds hε))
  refine ⟨m₀, fun m hm ↦ le_trans (le_of_eq ?_) (hm₀ m hm).le⟩
  unfold irrFactor
  rw [← hC, pow_succ (1 / 2 : ℝ) m]
  push_cast
  ring

/-- **THE ERROR OF THE FORM OF A LEVEL COMES BACK WITH HALF ITS SIZE AFTER `m` BLOCK STEPS, AND THE
    SHARPNESS MOVES BY A SMALL PART OF ITSELF, FOR ANY AVERAGE WHOSE LIFTS ARE TAILED.** The numbers
    `A`, `S`, `γ` are those of the lifts, `P` the one of the kernel of the exact tower in the power
    weight. The constants are chosen in this order: a number `m` of steps; a number `K₀` of the
    square of the error; the size `ε₀` of the error and the small part `ρ₀`. THEN on every cubic box
    and at every sharpness `κ`: let `E` be the error of the form of the level `m` steps below, a
    symmetric kernel null on gradients whose curl number is zero, whose second number is at most
    `ρ₀ ε`, and which is at most `ε` times the power weight; let `K` be the kernel of the level, `Q`
    the kernel of the exact tower there, both symmetric and null on gradients, the curl number of
    `Q` at least one half. If at every two links `K` is `κ` times `Q` plus the form of `E` along
    lifts of the two links, up to `κ (K₀ ε ^ 2 + ρ₀ ε)` times the power weight, or `κ Q` up to
    `κ ρ₀ ε` times it, then the sharpness `margCurl K / margCurl Q` of the level is within `κ ε` of
    `κ`, and the error of its form is a symmetric kernel null on gradients with curl number zero, at
    most `ε / 2` times the power weight. -/
theorem exists_form_recursion {A S γ P : ℝ} (hS : 0 ≤ S) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64)
    (hP0 : 0 ≤ P) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ K₀ : ℝ, 0 ≤ K₀ → ∃ ε₀ ρ₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      0 < ρ₀ ∧ ∀ (N' : Fin 4 → ℕ) [∀ μ, NeZero (N' μ)] (M : ℕ), (∀ μ, N' μ = M) → 2 ≤ M →
        ∀ κ ε : ℝ, 0 < κ → 0 ≤ ε → ε ≤ ε₀ →
          ∀ (E : Link4D (scaleBox4D m N') → Link4D (scaleBox4D m N') → ℝ)
            (K Q : Link4D N' → Link4D N' → ℝ),
            SymNullKernel E → margCurl E = 0 → |margAniso E| ≤ ρ₀ * ε →
            (∀ i j, |E i j| ≤ ε * pairPow 20 i.1 j.1) → SymNullKernel K → SymNullKernel Q →
            1 / 2 ≤ margCurl Q → (∀ i j, |Q i j| ≤ P * pairPow 20 i.1 j.1) →
            (∀ e₂ e₁ : Link4D N',
              |K e₂ e₁ - κ * Q e₂ e₁| ≤ κ * (ρ₀ * ε) * pairPow 20 e₂.1 e₁.1 ∨
              ∃ w₁ w₂ : Link4D (scaleBox4D m N') → ℝ,
                GaugedTail N' m A S γ e₁ w₁ ∧ GaugedTail N' m A S γ e₂ w₂ ∧
                |K e₂ e₁ - κ * (Q e₂ e₁ + kerForm E w₂ w₁)| ≤
                  κ * (K₀ * ε ^ 2 + ρ₀ * ε) * pairPow 20 e₂.1 e₁.1) →
            |levelSharp K Q - κ| ≤ κ * ε ∧ κ / 2 ≤ levelSharp K Q ∧
              SymNullKernel (levelErr K Q) ∧ margCurl (levelErr K Q) = 0 ∧
              ∀ i j, |levelErr K Q i j| ≤ ε / 2 * pairPow 20 i.1 j.1 := by
  have hI := irrConst_pos
  obtain ⟨C, hC⟩ : ∃ x, x = 1282 + 1280 * P := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  obtain ⟨m₁, hm₁⟩ := exists_irrFactor_le (A := A) (S := S) (γ := γ)
    (by positivity : 0 < 1 / (8 * (irrConst * C)))
  refine ⟨max 1 m₁, le_max_left _ _, fun m hm K₀ hK₀ ↦ ?_⟩
  obtain ⟨hm1, hmm⟩ := max_le_iff.mp hm
  obtain ⟨u, hu⟩ : ∃ x, x = irrFactor A S γ m * irrConst := ⟨_, rfl⟩
  have hu1 : u * C ≤ 1 / 8 := by
    have k1 := hm₁ m hmm
    rw [le_div_iff₀ (by positivity)] at k1
    rw [hu]
    linarith [(by ring : irrFactor A S γ m * (8 * (irrConst * C)) =
      8 * (irrFactor A S γ m * irrConst * C))]
  have hu0 : 0 ≤ u := by
    have k1 := farPairConst_nonneg hγ S
    rw [hu]
    unfold irrFactor
    positivity
  obtain ⟨a, ha⟩ : ∃ x, x = anisoNum A S γ m := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact anisoNum_nonneg hγ _ _ m
  obtain ⟨ρ₀, hρ0, -, hρ⟩ := exists_factor_le (by positivity : 0 ≤ (a + 1) * C)
    (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨ε₀, hε0, hε1, hε⟩ := exists_factor_le (by positivity : 0 ≤ K₀ * C)
    (by norm_num : (0 : ℝ) < 1 / 8)
  refine ⟨ε₀, ρ₀, hε0, hε1, hρ0, ?_⟩
  intro N' _ M hN' hM κ ε hκ hε2 hε3 E K Q hE hE0 hEa hEp hK hQ hQ1 hQP hnear
  have hN : N' = cube4 M := funext fun μ ↦ hN' μ
  let _ : NeZero M := ⟨by omega⟩
  -- the size of the error of the kernel
  obtain ⟨δ, hδ⟩ : ∃ x, x = (u + (a + 1) * ρ₀ + K₀ * ε₀) * ε := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδC : C * δ ≤ ε / 2 := by
    have k1 : (u + (a + 1) * ρ₀ + K₀ * ε₀) * C ≤ 1 / 2 := by linarith
    have k2 := mul_le_mul_of_nonneg_right k1 hε2
    rw [hδ]
    linarith
  have hδ2 : 1282 * δ + 1280 * (P * δ) ≤ ε / 2 := by
    have k1 : C * δ = 1282 * δ + 1280 * (P * δ) := by rw [hC]; ring
    rwa [k1] at hδC
  have hPδ : 0 ≤ P * δ := mul_nonneg hP0 hδ0
  have hnear' : ∀ e e', |K e e' - κ * Q e e'| ≤ κ * δ * pairPow 20 e.1 e'.1 := fun e e' ↦ by
    have hp := (pairPow_pos 20 e.1 e'.1).le
    have r1 : 0 ≤ u * ε := mul_nonneg hu0 hε2
    have r2 : 0 ≤ a * (ρ₀ * ε) := by positivity
    have r3 : 0 ≤ K₀ * ε₀ * ε := by positivity
    have r4 : δ = u * ε + a * (ρ₀ * ε) + ρ₀ * ε + K₀ * ε₀ * ε := by rw [hδ]; ring
    rcases hnear e e' with h1 | ⟨w₁, w₂, l₁, l₂, h1⟩
    · refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hκ.le) hp)
      linarith
    · have h2 := abs_kerForm_gaugedTails_le hN' hS hγ hγ1 hm1 l₂ l₁ hε2 hE hEp
      rw [hE0, abs_zero, zero_mul, add_zero, ← ha] at h2
      obtain ⟨f, hf⟩ : ∃ x, x = kerForm E w₂ w₁ := ⟨_, rfl⟩
      rw [← hf] at h1 h2
      have h3 : |f| ≤ (u * ε + a * (ρ₀ * ε)) * pairPow 20 e.1 e'.1 := by
        refine h2.trans (mul_le_mul_of_nonneg_right (add_le_add (le_of_eq ?_) ?_) hp)
        · rw [hu]
          ring
        · rw [mul_comm a]
          exact mul_le_mul_of_nonneg_right hEa ha0
      have h4 : K₀ * ε ^ 2 ≤ K₀ * ε₀ * ε := by
        have k1 := mul_le_mul_of_nonneg_right hε3 hε2
        have k2 := mul_le_mul_of_nonneg_left k1 hK₀
        linarith [(by ring : K₀ * ε ^ 2 = K₀ * (ε * ε)),
          (by ring : K₀ * ε₀ * ε = K₀ * (ε₀ * ε))]
      have e1 : K e e' - κ * Q e e' = K e e' - κ * (Q e e' + f) + κ * f := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul κ f, abs_of_pos hκ]
      refine (add_le_add h1 (mul_le_mul_of_nonneg_left h3 hκ.le)).trans ?_
      have h5 : K₀ * ε ^ 2 + ρ₀ * ε + (u * ε + a * (ρ₀ * ε)) ≤ δ := by
        rw [r4]
        linarith
      calc κ * (K₀ * ε ^ 2 + ρ₀ * ε) * pairPow 20 e.1 e'.1 +
            κ * ((u * ε + a * (ρ₀ * ε)) * pairPow 20 e.1 e'.1) =
          κ * (K₀ * ε ^ 2 + ρ₀ * ε + (u * ε + a * (ρ₀ * ε))) * pairPow 20 e.1 e'.1 := by ring
        _ ≤ κ * δ * pairPow 20 e.1 e'.1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hκ.le) hp
  have hδ1 : 1280 * δ ≤ 1 := by linarith
  have q1 := abs_levelSharp_sub_le hN hM hK hQ hQ1 hκ.le hδ0 hnear'
  have q2 := half_le_levelSharp hN hM hK hQ hQ1 hκ.le hδ0 hδ1 hnear'
  have hs0 : levelSharp K Q ≠ 0 := ((half_pos hκ).trans_le q2).ne'
  refine ⟨q1.trans (mul_le_mul_of_nonneg_left (by linarith) hκ.le), q2,
    symNullKernel_levelErr hK hQ, margCurl_levelErr hs0, fun i j ↦ ?_⟩
  refine (abs_levelErr_le hN hM hK hQ hQ1 hκ hδ0 hδ1 hnear' hQP i j).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (pairPow_pos 20 _ _).le
  linarith [(by ring : (2 + 1280 * P) * δ = 2 * δ + 1280 * (P * δ))]

end Recursion

/-! ## Section 4. The recursion for the ladder of the stapled average -/

section Ladder

variable {N' : Fin 4 → ℕ} [∀ μ, NeZero (N' μ)] {J : ℕ} {bSeq : ℕ → ℝ} {Amp S₀ γ : ℝ}

theorem corner_eq_cornerSeq {e₀ : Link4D N'} {h v : ∀ i : ℕ, Link4D (scaleBox4D i N') → ℝ}
    {χ : ∀ i : ℕ, Site4D (scaleBox4D i N') → ℝ} {c : ∀ i : ℕ, Site4D (scaleBox4D i N')}
    (t : TreeLift (fun i ↦ scaleBox4D i N') J bSeq Amp S₀ γ e₀ h v χ c) :
    ∀ m : ℕ, c m = cornerSeq N' e₀.1 m
  | 0 => t.corner_zero
  | m + 1 => by
    rw [t.corner_succ m, corner_eq_cornerSeq t m]
    rfl

/-- **The lift of a link in the tree gauge is a tailed lift up to a gauge.** -/
theorem gaugedTail_of_treeLift {e₀ : Link4D N'} {h v : ∀ i : ℕ, Link4D (scaleBox4D i N') → ℝ}
    {χ : ∀ i : ℕ, Site4D (scaleBox4D i N') → ℝ} {c : ∀ i : ℕ, Site4D (scaleBox4D i N')}
    (t : TreeLift (fun i ↦ scaleBox4D i N') J bSeq Amp S₀ γ e₀ h v χ c) {m : ℕ} (hm : m ≤ J) :
    GaugedTail N' m Amp S₀ γ e₀ (v m + latticeGrad4D (χ m)) := by
  refine ⟨v m, χ m, ⟨t.size m hm, fun ℓ ↦ ?_⟩, rfl⟩
  have k1 := t.tail m hm ℓ
  rw [corner_eq_cornerSeq t m] at k1
  exact k1

/-- **THE RECURSION OF THE FORM ALONG A LADDER OF BLOCK STEPS WITH THE STAPLED AVERAGE**: the
    statement of `exists_form_recursion` between the levels `k + m` and `k` of a ladder with
    sharpnesses in an interval, along the lifts in the sense of `IsLinkLift`, with the kernel of the
    exact tower at the level `k`. -/
theorem exists_ladder_form_recursion {amin amax : ℝ} (h0 : 0 < amin) (h01 : amin ≤ amax) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ K₀ : ℝ, 0 ≤ K₀ → ∃ ε₀ ρ₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      0 < ρ₀ ∧ ∀ (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (Mc : ℕ), (∀ μ, Nc μ = Mc) → 2 ≤ Mc →
        ∀ bSeq : ℕ → ℝ, (∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax) → ∀ r k : ℕ, k + m ≤ r →
          ∀ κ ε : ℝ, 0 < κ → 0 ≤ ε → ε ≤ ε₀ →
            ∀ (E : Link4D (scaleBox4D (k + m) Nc) → Link4D (scaleBox4D (k + m) Nc) → ℝ)
              (K : Link4D (scaleBox4D k Nc) → Link4D (scaleBox4D k Nc) → ℝ),
              SymNullKernel E → margCurl E = 0 → |margAniso E| ≤ ρ₀ * ε →
              (∀ i j, |E i j| ≤ ε * pairPow 20 i.1 j.1) → SymNullKernel K →
              SymNullKernel (towerKernel bSeq (r - k) (scaleBox4D k Nc)) →
              1 / 2 ≤ margCurl (towerKernel bSeq (r - k) (scaleBox4D k Nc)) →
              (∀ ℓ₂ ℓ₁ : Link4D (scaleBox4D k Nc),
                |K ℓ₂ ℓ₁ - κ * towerKernel bSeq (r - k) (scaleBox4D k Nc) ℓ₂ ℓ₁| ≤
                    κ * (ρ₀ * ε) * pairPow 20 ℓ₂.1 ℓ₁.1 ∨
                ∃ w₁ w₂ : ∀ i : ℕ, Link4D (scaleBox4D (k + i) Nc) → ℝ,
                  IsLinkLift amin amax bSeq Nc r k ℓ₁ w₁ ∧ IsLinkLift amin amax bSeq Nc r k ℓ₂ w₂ ∧
                  |K ℓ₂ ℓ₁ - κ * (towerKernel bSeq (r - k) (scaleBox4D k Nc) ℓ₂ ℓ₁ +
                      kerForm E (w₂ m) (w₁ m))| ≤
                    κ * (K₀ * ε ^ 2 + ρ₀ * ε) * pairPow 20 ℓ₂.1 ℓ₁.1) →
              |levelSharp K (towerKernel bSeq (r - k) (scaleBox4D k Nc)) - κ| ≤ κ * ε ∧
                κ / 2 ≤ levelSharp K (towerKernel bSeq (r - k) (scaleBox4D k Nc)) ∧
                SymNullKernel (levelErr K (towerKernel bSeq (r - k) (scaleBox4D k Nc))) ∧
                margCurl (levelErr K (towerKernel bSeq (r - k) (scaleBox4D k Nc))) = 0 ∧
                ∀ i j, |levelErr K (towerKernel bSeq (r - k) (scaleBox4D k Nc)) i j| ≤
                  ε / 2 * pairPow 20 i.1 j.1 := by
  obtain ⟨m₀, hm₀, hrec⟩ := exists_form_recursion (A := liftAmp amin amax)
    (Real.sqrt_nonneg (chainConst amin amax)) (liftRate_pos h0 h01) (liftRate_le h0 h01)
    (towerPow_nonneg h0 h01)
  refine ⟨m₀, hm₀, fun m hm K₀ hK₀ ↦ ?_⟩
  obtain ⟨ε₀, ρ₀, hε0, hε1, hρ0, hgen⟩ := hrec m hm K₀ hK₀
  refine ⟨ε₀, ρ₀, hε0, hε1, hρ0, ?_⟩
  intro Nc _ Mc hNc hMc bSeq hb r k hkm κ ε hκ hε2 hε3 E K hE hE0 hEa hEp hK hQ hQ1 hnear
  have hN' : ∀ μ, scaleBox4D k Nc μ = 2 ^ k * Mc := fun μ ↦ by rw [scaleBox4D_apply, hNc μ]
  have hM2 : 2 ≤ 2 ^ k * Mc := hMc.trans (Nat.le_mul_of_pos_left _ (by positivity))
  -- the statement for the boxes above the level, any family equal to the doublings of its box
  have key : ∀ (B : ℕ → Fin 4 → ℕ) [∀ i μ, NeZero (B i μ)],
      B = (fun i ↦ scaleBox4D i (scaleBox4D k Nc)) →
      ∀ (E : Link4D (B m) → Link4D (B m) → ℝ) (K Q : Link4D (B 0) → Link4D (B 0) → ℝ),
        SymNullKernel E → margCurl E = 0 → |margAniso E| ≤ ρ₀ * ε →
        (∀ i j, |E i j| ≤ ε * pairPow 20 i.1 j.1) → SymNullKernel K → SymNullKernel Q →
        1 / 2 ≤ margCurl Q → (∀ i j, |Q i j| ≤ towerPow amin amax * pairPow 20 i.1 j.1) →
        (∀ e₂ e₁ : Link4D (B 0),
          |K e₂ e₁ - κ * Q e₂ e₁| ≤ κ * (ρ₀ * ε) * pairPow 20 e₂.1 e₁.1 ∨
          ∃ (h₁ v₁ h₂ v₂ : ∀ i : ℕ, Link4D (B i) → ℝ) (χ₁ χ₂ : ∀ i : ℕ, Site4D (B i) → ℝ)
            (c₁ c₂ : ∀ i : ℕ, Site4D (B i)),
            TreeLift B (r - k) bSeq (liftAmp amin amax) √(chainConst amin amax)
              (liftRate amin amax) e₁ h₁ v₁ χ₁ c₁ ∧
            TreeLift B (r - k) bSeq (liftAmp amin amax) √(chainConst amin amax)
              (liftRate amin amax) e₂ h₂ v₂ χ₂ c₂ ∧
            |K e₂ e₁ - κ * (Q e₂ e₁ + kerForm E (v₂ m + latticeGrad4D (χ₂ m))
              (v₁ m + latticeGrad4D (χ₁ m)))| ≤
              κ * (K₀ * ε ^ 2 + ρ₀ * ε) * pairPow 20 e₂.1 e₁.1) →
        |levelSharp K Q - κ| ≤ κ * ε ∧ κ / 2 ≤ levelSharp K Q ∧
          SymNullKernel (levelErr K Q) ∧ margCurl (levelErr K Q) = 0 ∧
          ∀ i j, |levelErr K Q i j| ≤ ε / 2 * pairPow 20 i.1 j.1 := by
    intro B _ hB
    subst hB
    intro E K Q hE hE0 hEa hEp hK hQ hQ1 hQP hpair
    refine hgen (scaleBox4D k Nc) (2 ^ k * Mc) hN' hM2 κ ε hκ hε2 hε3 E K Q hE hE0 hEa hEp hK hQ
      hQ1 hQP fun e₂ e₁ ↦ ?_
    rcases hpair e₂ e₁ with h1 | ⟨h₁, v₁, h₂, v₂, χ₁, χ₂, c₁, c₂, t₁, t₂, h1⟩
    · exact Or.inl h1
    · exact Or.inr ⟨_, _, gaugedTail_of_treeLift t₁ (by omega), gaugedTail_of_treeLift t₂
        (by omega), h1⟩
  refine key (fun i ↦ scaleBox4D (k + i) Nc) (scaleBox4D_add Nc k) E K
    (towerKernel bSeq (r - k) (scaleBox4D k Nc)) hE hE0 hEa hEp hK hQ hQ1
    (abs_towerKernel_le_pairPow h0 hb (r - k) (scaleBox4D k Nc)) fun ℓ₂ ℓ₁ ↦ ?_
  rcases hnear ℓ₂ ℓ₁ with h1 | ⟨w₁, w₂, ⟨h₁, v₁, χ₁, c₁, t₁, d₁⟩, ⟨h₂, v₂, χ₂, c₂, t₂, d₂⟩, h1⟩
  · exact Or.inl h1
  · rw [d₁ m, d₂ m] at h1
    exact Or.inr ⟨h₁, v₁, h₂, v₂, χ₁, χ₂, c₁, c₂, t₁, t₂, h1⟩

end Ladder

end

end Aperanton.ErrorOfTheFormOfALevelComesBackHalvedAndTheSharpnessIsItsCurlNumber4D
