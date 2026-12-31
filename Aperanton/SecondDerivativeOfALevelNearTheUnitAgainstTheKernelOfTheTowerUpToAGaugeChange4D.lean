/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThirdDerivativeOfTheFreeEnergyOfAChainOfBlockStepsInTheTreeFormAtTheNextLevel4D
import Aperanton.TheExactLiftOfOneCoarseLinkThroughAChainIsTheSmoothLiftInTheTreeGauge4D
/-!
# The second derivative of a level near the unit field against the kernel of the tower

Namespace
`Aperanton.SecondDerivativeOfALevelNearTheUnitAgainstTheKernelOfTheTowerUpToAGaugeChange4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`GaugeFun`, `BoundTwo`, `BoundThree` (root 2688): a gauge function of a link field and its local
bounds at one link; `treeW`, `pairPow` (root 2804): the power weights of three and of two places;
`NearMat` (root 2794): the second derivative at a field near a multiple of a kernel; `matForm`,
`towerKernel`, `towerSize`, `lowMat` (root 2786): the form of a real matrix, the kernel of the
exact tower and the matrix of the finest level of a chain; `chainPow` (root 2798); `siteTurn`,
`rightDers_turn`, `ExpSites` (the module of the third derivative of a chain in the tree form): the
derivatives at a field that a gauge transformation near the unit moves.

## What it proves

1. `sum_treeW_left_le`: the tree form summed over one of its places keeps the power weight of the
   two others. `abs_matForm_sub_le`, `abs_matForm_le`: the form of a kernel under the power weight.
2. `expField`: the field of the group whose values are the exponentials of a field of directions.
   `abs_second_sub_unit_le`: THE SECOND DERIVATIVE AT A FIELD WITHIN `ρ` OF THE UNIT DIFFERS FROM
   THE ONE AT THE UNIT FIELD by the third order times the distance, under the power weight.
3. `boundTwo_of_form_and_three`: THE LOCAL BOUND OF THE SECOND ORDER FROM THE FORM AT THE UNIT FIELD
   AND THE THIRD ORDER, with the number `κ (Q + ε) + B₃ (2 ρ) (2 ^ 20 + 1) 256`.
4. `nearNum`, `nearMat_of_turn`: THE SECOND DERIVATIVE AT A FIELD THAT A GAUGE CHANGE NEAR THE UNIT
   BRINGS NEAR THE UNIT FIELD is `κ` times the form of the matrix of the unit field, up to
   `nearNum` times the power weight.
5. `sum_lowMat_pair_row_le`, `sum_lowMat_pair_col_le`, `sum_lowMat_pair_chainPow_le`: the rows, the
   columns and the sums against the weight of a place of such a kernel at the finest level of a
   chain. `towerPow`, `abs_towerKernel_le_pairPow`: THE KERNEL OF THE EXACT TOWER UNDER THE POWER
   WEIGHT, at every depth, with a number of the sharpnesses alone.

## The row

Root 2786 gives the exponential decay of the kernel of the exact tower at every depth, root 2794
the second derivative of the joint potential of a chain at a field near the unit from the one of
its finest level there. Joined here: the finest level is known at the unit field alone, by its form,
and its third order brings the second derivative to every field near the unit up to a gauge.

## The constants at the values the hypotheses force

At `amin = 1 / 2`, `amax = 2` (`qa_const.cjs` beside the module's text in the working folder):
`towerPow = 10 ^ 252`. AGAINST THE QUANTITY IT IS USED WITH, the sharpness `κ`: `nearNum` over `κ`
is `ε + 4 σ Q + (B₃ / κ) (2 ρ) (2 ^ 20 + 1) 256`, so with `B₃ = κ C₃` it is as small as the error
`ε` of the form, the size `σ` of the gauge and the radius `ρ` are chosen, free of `κ`.

## The controls

`ρ = 0` and `σ = 0`: `nearNum = κ ε`, the error of the form at the unit field. `B₃ = 0`: the
second derivative is constant and the bound reads the turn alone. `Q = 0`: a level with no form.

## The field it works towards

The members `two` and `form` of the class of a level (`LevelBounds`, root 2727; the plan page of
the wall, sections 24.80 to 24.83) at every level: the second derivative at the background of a
coarse field, from the form of the level at the unit field. With them the chart modulus of the
weight of every level (the ingredient (iii-a) of root 845) through
`su2_chartModulusOfLevelWeights` (root 2727), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`sum_treeW_left_le`; `abs_matForm_sub_le`; `abs_matForm_le`; `expField`; `expField_val`;
`norm_expField_sub_one_le`; `abs_second_sub_unit_le`; `boundTwo_of_form_and_three`; `nearNum`;
`nearNum_nonneg`; `nearMat_of_turn`; `sum_lowMat_pair_row_le`; `sum_lowMat_pair_col_le`;
`sum_lowMat_pair_chainPow_le`; `towerPow`; `towerPow_nonneg`; `abs_towerKernel_le_pairPow`.

## The domain of the statements

Every compact connected simple Lie group of matrices; every lattice of four dimensions with nonzero
sides, and for section 5 every family of lattices of a chain; every smooth gauge function with the
local bound of the third order within `r₀` of the unit; every sequence of sharpnesses in an
interval of positive numbers.
-/

set_option autoImplicit false

namespace Aperanton.SecondDerivativeOfALevelNearTheUnitAgainstTheKernelOfTheTowerUpToAGaugeChange4D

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

open scoped ContDiff
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.PlaquetteBCHSymanzikExpansion4D (abs_frobInner_le_frobNorm_mul)
open Aperanton.UVCurvedFibreAndCoarseCumulant4D (siteInfDist siteInfDist_symm)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDer rightDers contDiff_rightDers hasDerivAt_rightMove exp_link)
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D
  (slopeCap slopeCap_pos)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (GaugeFun BoundTwo BoundThree sumTwo atLink atLink_same atLink_ne atLink_mem)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm carrierSet frobNorm_exp_sub_one_le_of_mem exists_log_of_near_unit)
open Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
  (ChainIdx)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (distPow powExpConst powExpConst_pos)
open Aperanton.TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
open Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D
  (chainPow chainPow_pos)
open Aperanton.TheExactLiftOfOneCoarseLinkThroughAChainIsTheSmoothLiftInTheTreeGauge4D
  (exp_le_powExpConst_mul)
open Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D
open Aperanton.ThirdDerivativeOfTheFreeEnergyOfAChainOfBlockStepsInTheTreeFormAtTheNextLevel4D

/-! ## Section 1. Sums over pairs of links under the power weight -/

section Sums

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The tree form summed over one of its places keeps the power weight of the two others. -/
theorem sum_treeW_left_le {s : ℕ} (hs : 6 ≤ s) (x y : Site4D N) :
    ∑ e₀ : Link4D N, treeW s e₀.1 x y ≤ (2 ^ s + 1) * 256 * pairPow s x y := by
  have h1 := sum_pair_conv_le hs x y
  have h2 := sum_pairPow_le hs x
  have h3 := sum_pairPow_le hs y
  have hp := (pairPow_pos s x y).le
  have e : ∑ e₀ : Link4D N, treeW s e₀.1 x y =
      ∑ e₀ : Link4D N, pairPow s e₀.1 x * pairPow s e₀.1 y +
        pairPow s x y *
          (∑ e₀ : Link4D N, pairPow s e₀.1 x + ∑ e₀ : Link4D N, pairPow s e₀.1 y) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
    unfold treeW
    ring
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hp
  rw [e]
  linarith

/-- **The form of a kernel under the power weight at two directions and at two near ones.** -/
theorem abs_matForm_sub_le {d : ℕ} {K : Link4D N → Link4D N → ℝ} {Q τ : ℝ} (hQ : 0 ≤ Q)
    (hK : ∀ i j, |K i j| ≤ Q * pairPow 20 i.1 j.1)
    {x y x' y' : Link4D N → Matrix (Fin d) (Fin d) ℂ} (hy : ∀ j, ‖y' j‖ = ‖y j‖)
    (dx : ∀ i, ‖x' i - x i‖ ≤ τ * ‖x i‖) (dy : ∀ j, ‖y' j - y j‖ ≤ τ * ‖y j‖) :
    |matForm (frobBil d) K x' y' - matForm (frobBil d) K x y| ≤
      ∑ i : Link4D N, ∑ j : Link4D N,
        2 * τ * Q * pairPow 20 i.1 j.1 * (‖x i‖ * ‖y j‖) := by
  unfold matForm
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have e1 : K i j * frobBil d (x' i) (y' j) - K i j * frobBil d (x i) (y j) =
      K i j * (frobInner (x' i - x i) (y' j) + frobInner (x i) (y' j - y j)) := by
    rw [frobBil_apply, frobBil_apply, frobInner_sub_left, frobInner_sub_right]
    ring
  have k1 : |frobInner (x' i - x i) (y' j)| ≤ τ * ‖x i‖ * ‖y j‖ := by
    refine (abs_frobInner_le_frobNorm_mul _ _).trans ?_
    rw [← ringNorm_eq_frobNorm, ← ringNorm_eq_frobNorm, hy]
    exact mul_le_mul_of_nonneg_right (dx i) (norm_nonneg _)
  have k2 : |frobInner (x i) (y' j - y j)| ≤ ‖x i‖ * (τ * ‖y j‖) := by
    refine (abs_frobInner_le_frobNorm_mul _ _).trans ?_
    rw [← ringNorm_eq_frobNorm, ← ringNorm_eq_frobNorm]
    exact mul_le_mul_of_nonneg_left (dy j) (norm_nonneg _)
  have k3 := (abs_add_le _ _).trans (add_le_add k1 k2)
  rw [e1, abs_mul]
  refine (mul_le_mul (hK i j) k3 (abs_nonneg _)
    (mul_nonneg hQ (pairPow_pos 20 i.1 j.1).le)).trans (le_of_eq ?_)
  ring

/-- The form of a kernel under the power weight. -/
theorem abs_matForm_le {d : ℕ} {K : Link4D N → Link4D N → ℝ} {Q : ℝ}
    (hK : ∀ i j, |K i j| ≤ Q * pairPow 20 i.1 j.1)
    (x y : Link4D N → Matrix (Fin d) (Fin d) ℂ) :
    |matForm (frobBil d) K x y| ≤
      ∑ i : Link4D N, ∑ j : Link4D N, Q * pairPow 20 i.1 j.1 * (‖x i‖ * ‖y j‖) := by
  unfold matForm
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have k1 : |frobInner (x i) (y j)| ≤ ‖x i‖ * ‖y j‖ := by
    have k := abs_frobInner_le_frobNorm_mul (x i) (y j)
    rwa [← ringNorm_eq_frobNorm, ← ringNorm_eq_frobNorm] at k
  rw [abs_mul, frobBil_apply]
  exact mul_le_mul (hK i j) k1 (abs_nonneg _) ((abs_nonneg _).trans (hK i j))

end Sums

/-! ## Section 2. The second derivative between the unit field and a field near it -/

section Group

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)

/-- The field of the group whose values are the exponentials of a field of directions. -/
def expField {J : Type*} (X : J → 𝓜) (hX : ∀ j, X j ∈ 𝔤) : J → carrierRange L :=
  fun j ↦ ⟨expUnitary (X j) (hX j).1, lieTangent_exp_one_mem (hX j)⟩

theorem expField_val {J : Type*} (X : J → 𝓜) (hX : ∀ j, X j ∈ 𝔤) (j : J) :
    (expField L X hX j).1.1 = NormedSpace.exp (X j) := rfl

theorem norm_expField_sub_one_le {J : Type*} (X : J → 𝓜) (hX : ∀ j, X j ∈ 𝔤) (j : J) :
    ‖(expField L X hX j).1.1 - 1‖ ≤ ‖X j‖ := by
  rw [expField_val, ringNorm_eq_frobNorm, ringNorm_eq_frobNorm]
  exact frobNorm_exp_sub_one_le_of_mem L (hX j)

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **THE SECOND DERIVATIVE BETWEEN THE UNIT FIELD AND A FIELD NEAR IT**, from the local bound of
    the third order in the tree form at the fields within `r₀` of the unit: a kernel under the
    power weight times the distance. -/
theorem abs_second_sub_unit_le {F : (Link4D N → 𝓜) → ℝ} (hF : GaugeFun F (carrierSet L) 𝔤)
    {r₀ B₃ ρ : ℝ} (h3 : ∀ U : Link4D N → carrierRange L, (∀ e, ‖(U e).1.1 - 1‖ ≤ r₀) → ∀ e₀,
      BoundThree F 𝔤 (carrierMatField L U) e₀ fun e e' ↦ B₃ * treeW 20 e₀.1 e.1 e'.1)
    (hB₃ : 0 ≤ B₃) (hρ0 : 0 ≤ ρ) (hρ : ρ < expSurjDelta L) (hr : 2 * ρ ≤ r₀)
    {W : Link4D N → carrierRange L} (hW : ∀ e, ‖(W e).1.1 - 1‖ ≤ ρ) {x y : Link4D N → 𝓜}
    (hx : ∀ e, x e ∈ 𝔤) (hy : ∀ e, y e ∈ 𝔤) :
    |rightDers [x, y] F (carrierMatField L W) - rightDers [x, y] F 1| ≤
      ∑ i : Link4D N, ∑ j : Link4D N,
        B₃ * (2 * ρ) * ((2 ^ 20 + 1) * 256) * pairPow 20 i.1 j.1 * (‖x i‖ * ‖y j‖) := by
  obtain ⟨X, hX, hXρ, -, hXe⟩ := exists_log_of_near_unit L (U := W) (B := Set.univ) hρ0 hρ
    (fun e _ ↦ by
      rw [← ringNorm_eq_frobNorm]
      exact hW e) fun e he ↦ absurd (Set.mem_univ e) he
  have hG := contDiff_rightDers hF.smooth [x, y]
  have hsX : ∀ (s : ℝ) (e : Link4D N), (s • X) e ∈ 𝔤 := fun s e ↦ Submodule.smul_mem _ s (hX e)
  have hp : ∀ s : ℝ, (1 : Link4D N → 𝓜) * NormedSpace.exp (s • X) =
      carrierMatField L (expField L (s • X) (hsX s)) := fun s ↦ funext fun e ↦ by
    change (1 : 𝓜) * NormedSpace.exp (s • X) e = NormedSpace.exp ((s • X) e)
    rw [one_mul]
    exact exp_link (s • X) e
  have key : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |rightDers [X, x, y] F (carrierMatField L (expField L (s • X) (hsX s)))| ≤
        ∑ i : Link4D N, ∑ j : Link4D N,
          B₃ * (2 * ρ) * ((2 ^ 20 + 1) * 256) * pairPow 20 i.1 j.1 * (‖x i‖ * ‖y j‖) := by
    intro s hs
    have hU : ∀ e, ‖(expField L (s • X) (hsX s) e).1.1 - 1‖ ≤ r₀ := fun e ↦ by
      refine (norm_expField_sub_one_le L _ _ e).trans (le_trans ?_ hr)
      change ‖s • X e‖ ≤ 2 * ρ
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, ringNorm_eq_frobNorm]
      exact (mul_le_of_le_one_left (frobNorm_nonneg _) hs.2).trans (hXρ e)
    refine (abs_rightDers_three_le_treeSum hF.smooth (h3 _ hU) hX hx hy).trans ?_
    have h1 : ∀ e₀ e e' : Link4D N, treeW 20 e₀.1 e.1 e'.1 * (‖X e₀‖ * (‖x e‖ * ‖y e'‖)) ≤
        treeW 20 e₀.1 e.1 e'.1 * (2 * ρ * (‖x e‖ * ‖y e'‖)) := fun e₀ e e' ↦ by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (treeW_pos 20 _ _ _).le
      rw [ringNorm_eq_frobNorm]
      exact hXρ e₀
    have h2 : ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        treeW 20 e₀.1 e.1 e'.1 * (‖X e₀‖ * (‖x e‖ * ‖y e'‖)) ≤
        ∑ i : Link4D N, ∑ j : Link4D N,
          2 * ρ * ((2 ^ 20 + 1) * 256) * pairPow 20 i.1 j.1 * (‖x i‖ * ‖y j‖) := by
      refine (Finset.sum_le_sum fun e₀ _ ↦ Finset.sum_le_sum fun e _ ↦
        Finset.sum_le_sum fun e' _ ↦ h1 e₀ e e').trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun e' _ ↦ ?_
      rw [← Finset.sum_mul]
      have h0 : 0 ≤ 2 * ρ * (‖x e‖ * ‖y e'‖) := by positivity
      refine (mul_le_mul_of_nonneg_right (sum_treeW_left_le (by norm_num) e.1 e'.1) h0).trans
        (le_of_eq ?_)
      ring
    refine (mul_le_mul_of_nonneg_left h2 hB₃).trans (le_of_eq ?_)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s : ℝ ↦ rightDers [x, y] F (1 * NormedSpace.exp (s • X)))
      (rightDer X (rightDers [x, y] F) (1 * NormedSpace.exp (s • X))) (Set.Icc 0 1) s :=
    fun s _ ↦ (hasDerivAt_rightMove hG 1 X s).hasDerivWithinAt
  have hB : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      ‖rightDer X (rightDers [x, y] F) (1 * NormedSpace.exp (s • X))‖ ≤
        ∑ i : Link4D N, ∑ j : Link4D N,
          B₃ * (2 * ρ) * ((2 ^ 20 + 1) * 256) * pairPow 20 i.1 j.1 * (‖x i‖ * ‖y j‖) :=
    fun s hs ↦ by
      rw [Real.norm_eq_abs, hp s]
      exact key s (Set.Ico_subset_Icc_self hs)
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hB
  have e1 : (1 : Link4D N → 𝓜) * NormedSpace.exp ((1 : ℝ) • X) = carrierMatField L W := by
    rw [hp 1, hXe]
    funext e
    change NormedSpace.exp ((1 : ℝ) • X e) = _
    rw [one_smul]
  have e0 : (1 : Link4D N → 𝓜) * NormedSpace.exp ((0 : ℝ) • X) = 1 := by
    rw [zero_smul, NormedSpace.exp_zero, mul_one]
  rw [e1, e0, Real.norm_eq_abs] at h1
  exact h1

/-- **THE LOCAL BOUND OF THE SECOND ORDER FROM THE FORM AT THE UNIT FIELD AND THE THIRD ORDER**: at
    a field within `ρ` of the unit. -/
theorem boundTwo_of_form_and_three {F : (Link4D N → 𝓜) → ℝ}
    (hF : GaugeFun F (carrierSet L) 𝔤) {r₀ B₃ ρ : ℝ}
    (h3 : ∀ U : Link4D N → carrierRange L, (∀ e, ‖(U e).1.1 - 1‖ ≤ r₀) → ∀ e₀,
      BoundThree F 𝔤 (carrierMatField L U) e₀ fun e e' ↦ B₃ * treeW 20 e₀.1 e.1 e'.1)
    (hB₃ : 0 ≤ B₃) (hρ0 : 0 ≤ ρ) (hρ : ρ < expSurjDelta L) (hr : 2 * ρ ≤ r₀) {κ Q ε : ℝ}
    (hκ : 0 ≤ κ) {q : Link4D N → Link4D N → ℝ} (hq : ∀ i j, |q i j| ≤ Q * pairPow 20 i.1 j.1)
    (hform : NearMat L F 1 κ q fun i j ↦ κ * ε * pairPow 20 i.1 j.1)
    {W : Link4D N → carrierRange L} (hW : ∀ e, ‖(W e).1.1 - 1‖ ≤ ρ) (e₀ : Link4D N) :
    BoundTwo F 𝔤 (carrierMatField L W) e₀ fun e ↦
      (κ * (Q + ε) + B₃ * (2 * ρ) * ((2 ^ 20 + 1) * 256)) * distPow 20 (e.1 - e₀.1) := by
  intro a ha Y hY
  have hX := atLink_mem (T₀ := 𝔤) e₀ ha
  have k1 := abs_second_sub_unit_le L hF h3 hB₃ hρ0 hρ hr hW hX hY
  have k2 := hform (atLink e₀ a) Y hX hY
  have k3 := mul_le_mul_of_nonneg_left (abs_matForm_le hq (atLink e₀ a) Y) hκ
  -- only the link `e₀` stands in the first slot
  have one : ∀ c : ℝ, ∑ i : Link4D N, ∑ j : Link4D N,
      c * pairPow 20 i.1 j.1 * (‖atLink e₀ a i‖ * ‖Y j‖) =
        ‖a‖ * ∑ j : Link4D N, c * pairPow 20 e₀.1 j.1 * ‖Y j‖ := fun c ↦ by
    rw [Finset.sum_eq_single e₀ (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [atLink_ne hi, norm_zero, zero_mul, mul_zero]) fun h ↦ absurd (Finset.mem_univ e₀) h,
      atLink_same, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp only [← ringNorm_eq_frobNorm] at k2
  rw [one] at k1 k2
  rw [one] at k3
  have e2 : ‖a‖ * sumTwo (fun e ↦ (κ * (Q + ε) + B₃ * (2 * ρ) * ((2 ^ 20 + 1) * 256)) *
      distPow 20 (e.1 - e₀.1)) (fun e ↦ ‖Y e‖) =
      ‖a‖ * ∑ j : Link4D N, B₃ * (2 * ρ) * ((2 ^ 20 + 1) * 256) * pairPow 20 e₀.1 j.1 * ‖Y j‖ +
        ‖a‖ * ∑ j : Link4D N, κ * ε * pairPow 20 e₀.1 j.1 * ‖Y j‖ +
          κ * (‖a‖ * ∑ j : Link4D N, Q * pairPow 20 e₀.1 j.1 * ‖Y j‖) := by
    unfold sumTwo
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [distPow_sub_eq]
    ring
  rw [e2]
  have k4 : |κ * matForm (frobBil L.repDim) q (atLink e₀ a) Y| ≤
      κ * (‖a‖ * ∑ j : Link4D N, Q * pairPow 20 e₀.1 j.1 * ‖Y j‖) := by
    rw [abs_mul, abs_of_nonneg hκ]
    exact k3
  have t1 := abs_le.mp k1
  have t2 := abs_le.mp k2
  have t3 := abs_le.mp k4
  exact abs_le.mpr ⟨by linarith [t1.1, t2.1, t3.1], by linarith [t1.2, t2.2, t3.2]⟩

/-! ## Section 3. The second derivative at a field that a gauge change brings near the unit -/

/-- The number of the error of the second derivative at a field that a gauge change with values
    within `σ` of the unit brings within `ρ` of the unit. -/
def nearNum (κ ε Q σ B₃ ρ : ℝ) : ℝ :=
  κ * ε + κ * (4 * σ * Q) + B₃ * (2 * ρ) * ((2 ^ 20 + 1) * 256)

theorem nearNum_nonneg {κ ε Q σ B₃ ρ : ℝ} (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hQ : 0 ≤ Q) (hσ : 0 ≤ σ)
    (hB₃ : 0 ≤ B₃) (hρ : 0 ≤ ρ) : 0 ≤ nearNum κ ε Q σ B₃ ρ := by
  unfold nearNum
  positivity

/-- **THE SECOND DERIVATIVE OF A LEVEL AT A FIELD THAT A GAUGE CHANGE NEAR THE UNIT BRINGS NEAR THE
    UNIT FIELD** is `κ` times the form of the matrix `q` of the unit field, up to a kernel under the
    power weight with the number `nearNum`. -/
theorem nearMat_of_turn {F : (Link4D N → 𝓜) → ℝ} (hF : GaugeFun F (carrierSet L) 𝔤)
    {r₀ B₃ ρ : ℝ} (h3 : ∀ U : Link4D N → carrierRange L, (∀ e, ‖(U e).1.1 - 1‖ ≤ r₀) → ∀ e₀,
      BoundThree F 𝔤 (carrierMatField L U) e₀ fun e e' ↦ B₃ * treeW 20 e₀.1 e.1 e'.1)
    (hB₃ : 0 ≤ B₃) (hρ0 : 0 ≤ ρ) (hρ : ρ < expSurjDelta L) (hr : 2 * ρ ≤ r₀) {κ Q ε σ : ℝ}
    (hκ : 0 ≤ κ) (hQ : 0 ≤ Q) {q : Link4D N → Link4D N → ℝ}
    (hq : ∀ i j, |q i j| ≤ Q * pairPow 20 i.1 j.1)
    (hform : NearMat L F 1 κ q fun i j ↦ κ * ε * pairPow 20 i.1 j.1)
    {g : Site4D N → carrierRange L} (hg : ExpSites L g) (hσ : ∀ x, ‖(g x).1.1 - 1‖ ≤ σ)
    {W : Link4D N → carrierRange L} (hW : ∀ e, ‖(gaugeTransform4D g W e).1.1 - 1‖ ≤ ρ) :
    NearMat L F (carrierMatField L W) κ q fun i j ↦
      nearNum κ ε Q σ B₃ ρ * pairPow 20 i.1 j.1 := by
  intro x y hx hy
  have hx' := siteTurn_mem L (g := g) hx
  have hy' := siteTurn_mem L (g := g) hy
  have e1 : rightDers [x, y] F (carrierMatField L W) =
      rightDers [siteTurn L g x, siteTurn L g y] F (carrierMatField L (gaugeTransform4D g W)) :=
    rightDers_turn L hF hg [x, y] (fun X hX ↦ by
      rcases List.mem_cons.mp hX with h | hX
      · rw [h]
        exact hx
      · rw [List.mem_singleton.mp hX]
        exact hy) W
  have k1 := abs_second_sub_unit_le L hF h3 hB₃ hρ0 hρ hr hW hx' hy'
  have k2 := hform (siteTurn L g x) (siteTurn L g y) hx' hy'
  have k3 := abs_matForm_sub_le hQ hq (x := x) (y := y)
    (x' := siteTurn L g x) (y' := siteTurn L g y) (norm_siteTurn L g y)
    (norm_siteTurn_sub_le L hσ x) (norm_siteTurn_sub_le L hσ y)
  simp only [← ringNorm_eq_frobNorm] at k2 ⊢
  simp only [norm_siteTurn] at k1 k2
  have k4 : |κ * matForm (frobBil L.repDim) q (siteTurn L g x) (siteTurn L g y) -
      κ * matForm (frobBil L.repDim) q x y| ≤ κ * ∑ i : Link4D N, ∑ j : Link4D N,
        2 * (2 * σ) * Q * pairPow 20 i.1 j.1 * (‖x i‖ * ‖y j‖) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left k3 hκ
  have e2 : ∑ i : Link4D N, ∑ j : Link4D N,
      nearNum κ ε Q σ B₃ ρ * pairPow 20 i.1 j.1 * (‖x i‖ * ‖y j‖) =
      ∑ i : Link4D N, ∑ j : Link4D N,
          B₃ * (2 * ρ) * ((2 ^ 20 + 1) * 256) * pairPow 20 i.1 j.1 * (‖x i‖ * ‖y j‖) +
        ∑ i : Link4D N, ∑ j : Link4D N, κ * ε * pairPow 20 i.1 j.1 * (‖x i‖ * ‖y j‖) +
          κ * ∑ i : Link4D N, ∑ j : Link4D N,
            2 * (2 * σ) * Q * pairPow 20 i.1 j.1 * (‖x i‖ * ‖y j‖) := by
    unfold nearNum
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [e1, e2]
  have t1 := abs_le.mp k1
  have t2 := abs_le.mp k2
  have t3 := abs_le.mp k4
  exact abs_le.mpr ⟨by linarith [t1.1, t2.1, t3.1], by linarith [t1.2, t2.2, t3.2]⟩

end Group

/-! ## Section 4. The kernel of the error on the links of a chain -/

section Chain

variable {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)]

/-- The rows of a kernel under the power weight at the finest links of a chain. -/
theorem sum_lowMat_pair_row_le {c : ℝ} (hc : 0 ≤ c) (k m : ℕ) (i : ChainIdx N k m) :
    ∑ j, lowMat N k m (fun e e' ↦ c * pairPow 20 e.1 e'.1) i j ≤ c * 128 := by
  cases m with
  | zero => exact Empty.elim i
  | succ m =>
    have h0 : 0 ≤ c * 128 := by positivity
    refine (sum_chain_succ N k m _).le.trans ?_
    rcases i with i | e
    · have z1 : ∑ j : ChainIdx N k m, lowMat N k (m + 1)
          (fun e e' ↦ c * pairPow 20 e.1 e'.1) (Sum.inl i) (Sum.inl j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ rfl
      have z2 : ∑ e' : Link4D (N (k + m + 1)), lowMat N k (m + 1)
          (fun e e' ↦ c * pairPow 20 e.1 e'.1) (Sum.inl i) (Sum.inr e') = 0 :=
        Finset.sum_eq_zero fun j _ ↦ rfl
      exact (congrArg₂ (· + ·) z1 z2).le.trans (by
        rw [add_zero]
        exact h0)
    · have z1 : ∑ j : ChainIdx N k m, lowMat N k (m + 1)
          (fun e e' ↦ c * pairPow 20 e.1 e'.1) (Sum.inr e) (Sum.inl j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ rfl
      have z2 : ∑ e' : Link4D (N (k + m + 1)), lowMat N k (m + 1)
          (fun e e' ↦ c * pairPow 20 e.1 e'.1) (Sum.inr e) (Sum.inr e') ≤ c * 128 := by
        change ∑ e' : Link4D (N (k + m + 1)), c * pairPow 20 e.1 e'.1 ≤ c * 128
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hc
        simp only [pairPow_symm 20 e.1]
        exact sum_pairPow_le (by norm_num) e.1
      exact (add_le_add z1.le z2).trans (zero_add _).le

/-- The columns of the same kernel. -/
theorem sum_lowMat_pair_col_le {c : ℝ} (hc : 0 ≤ c) (k m : ℕ) (j : ChainIdx N k m) :
    ∑ i, lowMat N k m (fun e e' ↦ c * pairPow 20 e.1 e'.1) i j ≤ c * 128 := by
  have h : ∀ i, lowMat N k m (fun e e' ↦ c * pairPow 20 e.1 e'.1) i j =
      lowMat N k m (fun e e' ↦ c * pairPow 20 e.1 e'.1) j i := fun i ↦
    lowMat_symm N k m (fun e e' ↦ by rw [pairPow_symm]) i j
  rw [Finset.sum_congr rfl fun i _ ↦ h i]
  exact sum_lowMat_pair_row_le hc k m j

/-- The same kernel applied to the power weight of a place. -/
theorem sum_lowMat_pair_chainPow_le {c : ℝ} (hc : 0 ≤ c) (k m : ℕ) (p : Site4D (N (k + m)))
    (i : ChainIdx N k m) :
    ∑ l, lowMat N k m (fun e e' ↦ c * pairPow 20 e.1 e'.1) i l * chainPow N k m p l ≤
      c * (2 ^ 20 * 256) * chainPow N k m p i := by
  cases m with
  | zero => exact Empty.elim i
  | succ m =>
    have hp := (chainPow_pos N k (m + 1) p i).le
    have h0 : 0 ≤ c * (2 ^ 20 * 256) * chainPow N k (m + 1) p i := by positivity
    refine (sum_chain_succ N k m _).le.trans ?_
    rcases i with i | e
    · have z1 : ∑ j : ChainIdx N k m, lowMat N k (m + 1)
          (fun e e' ↦ c * pairPow 20 e.1 e'.1) (Sum.inl i) (Sum.inl j) *
            chainPow N k (m + 1) p (Sum.inl j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ zero_mul _
      have z2 : ∑ e' : Link4D (N (k + m + 1)), lowMat N k (m + 1)
          (fun e e' ↦ c * pairPow 20 e.1 e'.1) (Sum.inl i) (Sum.inr e') *
            chainPow N k (m + 1) p (Sum.inr e') = 0 :=
        Finset.sum_eq_zero fun j _ ↦ zero_mul _
      exact (congrArg₂ (· + ·) z1 z2).le.trans (by
        rw [add_zero]
        exact h0)
    · have z1 : ∑ j : ChainIdx N k m, lowMat N k (m + 1)
          (fun e e' ↦ c * pairPow 20 e.1 e'.1) (Sum.inr e) (Sum.inl j) *
            chainPow N k (m + 1) p (Sum.inl j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ zero_mul _
      have z2 : ∑ e' : Link4D (N (k + m + 1)), lowMat N k (m + 1)
          (fun e e' ↦ c * pairPow 20 e.1 e'.1) (Sum.inr e) (Sum.inr e') *
            chainPow N k (m + 1) p (Sum.inr e') ≤
              c * (2 ^ 20 * 256) * chainPow N k (m + 1) p (Sum.inr e) := by
        have h1 := sum_pair_conv_le (s := 20) (by norm_num) e.1 p
        have h2 : ∀ e' : Link4D (N (k + m + 1)), lowMat N k (m + 1)
            (fun e e' ↦ c * pairPow 20 e.1 e'.1) (Sum.inr e) (Sum.inr e') *
              chainPow N k (m + 1) p (Sum.inr e') =
                c * (pairPow 20 e'.1 e.1 * pairPow 20 e'.1 p) := fun e' ↦ by
          have h3 : chainPow N k (m + 1) p (Sum.inr e') = pairPow 20 e'.1 p := by
            change ((1 + (siteInfDist p e'.1 : ℝ)) ^ 20)⁻¹ =
              ((1 + (siteInfDist e'.1 p : ℝ)) ^ 20)⁻¹
            rw [siteInfDist_symm]
          rw [h3, pairPow_symm 20 e'.1 e.1]
          change c * pairPow 20 e.1 e'.1 * pairPow 20 e'.1 p = _
          ring
        have h4 : chainPow N k (m + 1) p (Sum.inr e) = pairPow 20 e.1 p := by
          change ((1 + (siteInfDist p e.1 : ℝ)) ^ 20)⁻¹ = ((1 + (siteInfDist e.1 p : ℝ)) ^ 20)⁻¹
          rw [siteInfDist_symm]
        rw [Finset.sum_congr rfl fun e' _ ↦ h2 e', ← Finset.mul_sum, h4]
        exact (mul_le_mul_of_nonneg_left h1 hc).trans (le_of_eq (by ring))
      exact (add_le_add z1.le z2).trans (zero_add _).le

end Chain

/-! ## Section 5. The kernel of the exact tower under the power weight -/

/-- The number of the kernel of the exact tower under the power weight. -/
def towerPow (amin amax : ℝ) : ℝ :=
  towerSize amin amax * powExpConst 20 (slopeCap amin amax / 2)

theorem towerPow_nonneg {amin amax : ℝ} (h0 : 0 < amin) (h01 : amin ≤ amax) :
    0 ≤ towerPow amin amax :=
  mul_nonneg (towerSize_pos amin amax).le (powExpConst_pos 20 (half_pos (slopeCap_pos h0 h01))).le

/-- **THE KERNEL OF THE EXACT TOWER UNDER THE POWER WEIGHT**, at every depth, with a number of the
    sharpnesses alone. -/
theorem abs_towerKernel_le_pairPow {aSeq : ℕ → ℝ} {amin amax : ℝ} (h0 : 0 < amin)
    (ha : ∀ k, amin ≤ aSeq k ∧ aSeq k ≤ amax) (J : ℕ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (e e' : Link4D Nc) :
    |towerKernel aSeq J Nc e e'| ≤ towerPow amin amax * pairPow 20 e.1 e'.1 := by
  have h01 : amin ≤ amax := (ha 0).1.trans (ha 0).2
  have h1 := exp_le_powExpConst_mul (half_pos (slopeCap_pos h0 h01))
    (Nat.cast_nonneg (α := ℝ) (siteInfDist e.1 e'.1))
  refine (abs_towerKernel_le h0 ha J Nc e e').trans
    ((mul_le_mul_of_nonneg_left h1 (towerSize_pos amin amax).le).trans (le_of_eq ?_))
  unfold towerPow pairPow
  ring

end

end Aperanton.SecondDerivativeOfALevelNearTheUnitAgainstTheKernelOfTheTowerUpToAGaugeChange4D
