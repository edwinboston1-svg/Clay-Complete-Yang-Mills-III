/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D
/-!
# The nearly critical point and the exact lifts of the joint potential of a chain of block steps

Namespace
`Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`chainPotential` (root 2762): the joint potential of `m` block steps in the links of all `m` finer
levels together; `abs_second_chainPotential_sub_le`, `abs_second_free_sub_le`, `errKer`,
`chainModel`, `NearMat` (root 2794): its second derivative near the unit field against the model;
`towerChain_model`, `towerChainMat_ge`, `sum_abs_towerChainMat_exp_le`, `sum_towerChain_green_le`
(root 2786): the model above the exact tower with its floor, its rows and the decay of its
solutions; `exists_nearMinimum`, `exists_exact_lift`, `sup_absorb_le`, `ModelForm` (root 2760): the
point near a minimum and the exact lifts from a model and a small kernel; `NearMinimum`, `freeDirs`
(root 2759).

## What it proves

1. `sup_absorb_weight_le`: THE ABSORPTION OF A SMALL KERNEL UNDER A WEIGHT: a profile
   `a ≤ g (l + eᵀ a)` with `l ≤ r σ` is at most `2 γ r σ`, where `g` multiplies the weight `σ` by at
   most `γ` and `eᵀ` by at most `ε`, `γ ε ≤ 1 / 2`.
2. `ChainBase`: A BASE POINT `U₀` OF A CHAIN ABOVE A COARSE FIELD, NEAR THE UNIT FIELD: the coarse
   field and every configuration within `δ` of `U₀` at the free links are within `ϑ` of the unit,
   and the second derivative of the finest potential at the finest fields of these configurations
   is `κ` times the form of a matrix `q` up to the form of a kernel `e`. `abs_second_of_chainBase`,
   `abs_second_free_of_chainBase`: at each of these configurations the second derivative of the
   joint potential stands against the model. `secondRate_le`: the rate of the error at the
   sharpnesses at most `A` is at most `C (A 1921 ϑ + √A (1 + log A)²)`.
3. `chainErr_zero_left`, `sum_last_zero_left`, `abs_second_mixed_of_chainBase`: the same along one
   direction of the free links and any second direction, as a sum over the free links, with what the
   coarse part of the second direction puts on them.
4. `exists_exactLift_of_chainBase`: EXACT LIFTS AT EVERY CONFIGURATION NEAR THE BASE POINT, AND
   THEIR DIFFERENCE TO ANY FIELD `Z` THAT IS NEARLY EXACT FOR THE MODEL. `lift_sub_le_weight`: this
   difference under any weight that the kernels of the solutions and of the error multiply by a
   number.
5. `chainPow`: the power `-20` of one plus the distance to a point of the finest lattice, a weight
   on the links of a chain; `sum_exp_mul_chainPow_le`, `sum_errKer_mul_chainPow_le`: an exponential
   kernel and the kernel of the error multiply it by `powExpConst` and by `sizeNum m Rmax + E'`;
   `srcOf_single_le`, `srcOf_single_le_chainPow`: what one coarse link puts on the free links falls
   exponentially from its corner, at every rate at most one third over the scale.
6. `greenNum`, `powGreen`, `chainGap`: the numbers of the solutions of the model and the size of an
   error, in the unit `κ`, that the model absorbs. `exists_chain_nearMinimum`: A POINT NEAR A
   MINIMUM OF THE JOINT POTENTIAL OF A CHAIN: within `2 greenNum t` of `U₀`, with `κ t` the slope at
   `U₀`, there is a configuration at which the slope is at most `√κ`, the second derivative stands
   between `(chainFloor - chainGap) κ` and `(chainRow + chainGap) κ`, and the potential is larger by
   `h'` at every configuration with a free link farther than `b` from it.
   `exists_chain_exactLift`: THE EXACT LIFT OF ONE COARSE LINK THROUGH THE CHAIN: for a field `Z` of
   the free links at most `B` times the weight for which the model has the slope at most `κ T` times
   the weight,

       |Y - Z| ≤ 2 powGreen / κ (κ T + srcNum Rmax |a| + (sizeNum Rmax + E') B) chainPow.

## The row

Root 2760 holds the point near a minimum and the exact lifts from a model with a kernel of its
solutions and a small kernel of the error, for any potential on finitely many links; root 2786 holds
the model of a chain; root 2794 the error against it, with its rows free of the box. This module
puts them together for the joint potential of a chain with the interacting weight of its finest
level, and reads the lifts under the power weight in which the class of a level is stated
(roots 2727, 2780, 2782).

## The constants at the values the hypotheses force

For SU(2), at `amin = 1 / 2`, `amax = 2` (`pt_const.cjs` beside the module's text in the
working folder; `C` at least `3.5 · 10 ^ 18`, `ϑ` at most `1.93 · 10 ^ (-6)`, root 2793). At
`m = 1`: `greenNum = 10 ^ 352`, `chainGap = 10 ^ (-352)`, `powGreen = 10 ^ 2052`,
`sizeNum = 10 ^ 42`; `hsmall` holds from `κ = 10 ^ 773` on with `ϑ` at most `10 ^ (-384)`,
`hsmall'` from `κ = 10 ^ 4245` on with `ϑ` at most `10 ^ (-2118)`. AGAINST THE QUANTITY THEY
ARE USED WITH: at the coarse field one the slope over `κ` is at most `1920 C (1 + log κ) / κ`,
and the way `2 greenNum t` from the unit to the point near a minimum is `10 ^ (-3866)` at that
`κ`. At `m = 3713`, the number of steps from which the third order contracts by four (root
2780): `hsmall'` from `κ = 10 ^ 580816` on with `ϑ` at most `10 ^ (-290400)`. `m` is chosen
first, then `ϑ`, then `κ`; the box and the depth of the tower below the chain are free.

## The controls

The coarse field one, the finest potential constant and one step: the potential is that of the
kernels alone, its lifts are those of root 2760 for one step. `a = 0`: the zero field is the
exact lift, and with `Z = 0`, `T = 0`, `B = 0` the bound reads zero. `m = 0`: no free link,
every statement about the links is empty.

## The field it works towards

The third and the second derivative of the weight of the next level at a coarse field near the unit
field (roots 2759, 2776, 2780, 2782), for the local bounds of a level at the next level
(`LevelBounds`, root 2727; the plan page of the wall, section 24.83): the chart modulus of the
weight of every level (the ingredient (iii-a) of root 845) through
`su2_chartModulusOfLevelWeights` (root 2727), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`weight_term_eq`; `sup_absorb_weight_le`; `heldField`; `heldField_of_mem`;
`heldField_of_notMem`; `unitOn_eq_heldField`; `frobNorm_held_sub_one_le`; `point_eq_chainPoint`;
`ChainBase`; `nearUnit_of_chainBase`; `abs_second_of_chainBase`; `abs_second_free_of_chainBase`;
`secondRate_nonneg_of_chainBase`; `secondRate_le`; `srcOf_zero`; `srcOf_nonneg`;
`chainErr_zero_left`; `sum_last_zero_left`; `abs_second_mixed_of_chainBase`;
`matForm_frob_comm`; `modelMat`; `exists_exactLift_of_chainBase`; `lift_sub_le_weight`;
`chainPow`; `chainPow_pos`; `chainPow_le_mul`; `chainPow_div_le`; `sum_exp_mul_chainPow_le`;
`sizeNum`; `sizeNum_pos`; `sum_errKer_mul_chainPow_le`; `topCorner`; `srcOf_single_le`;
`srcOf_single_le_chainPow`; `greenNum`; `powGreen`; `chainGap`; `quot_mul_eq`; `quot_mul_scale`;
`quot_mul_gap`; `greenNum_nonneg`; `powGreen_nonneg`; `chainGap_pos`; `greenNum_mul_gap_le`;
`chainGap_le_floor`; `tower_model_ge`; `tower_model_le`; `exists_chain_nearMinimum`; `srcNum`;
`exists_chain_exactLift`.

## The domain of the statements

Every compact connected simple group, every number of steps, the boxes `scaleBox4D j Nc` of a
ladder, sharpnesses `κ bSeq` with `amin ≤ bSeq ≤ amax` and `κ bSeq ≥ a₀`, a region of frozen links
that holds the links of the trees, a smooth finest potential near the exact tower at the
configurations within `δ` of the base point.
-/

set_option autoImplicit false

namespace Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D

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
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
  (rightDer rightDers contDiff_rightDer)
open Aperanton.DerivativesOfAFreeEnergyInMixedDirectionsAlongAnyLiftsOfTheJointPotential4D
  (unitOn)
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
  (atLink atLink_same atLink_ne atLink_mem)
open Aperanton.ChartModulusOfAStepFromTheSecondDerivativesOfItsFineWeightNearTheUnit4D
  (carrierMatField fieldRoot fieldRoot_nonneg fieldRoot_mul_self)
open Aperanton.BoundsInTheSquareNormsFromBoundsAtTheLinksOfARegionAndFieldsNearTheUnit4D
  (ringNorm_eq_frobNorm)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (reTraceCLM)
open Aperanton.TheWeightOfABlockStepIsTheExponentialOfMinusASmoothFreeEnergyOfMatrixFields4D
  (matrixHom unitaryHom_matrixHom)
open Aperanton.DerivativesOfTheFreeEnergyOfAStepAtANearlyCriticalPointOfItsPotential4D
  (freeDirs NearMinimum contDiff_slice rightDer_slice)
open Aperanton.TheJointPotentialOfAChainOfBlockStepsAndEveryLevelOfALadderAsOneFreeEnergy4D
  (ChainIdx chainFrozen chainPotential contDiff_chainPotential)
open Aperanton.PathHomotopyUniversalCover4D (expSurjDelta)
open Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D (slopeCap_pos)
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
  (powExpConst powExpConst_pos one_add_pow_le_exp)
open Aperanton.KernelOfACoarseLinkNearTheUnitFieldAtTheOrderOfItsSharpness4D
  (rightDers_slice_two)
open Aperanton.SecondDerivativeOfThePotentialOfAChainOfBlockStepsNearTheUnitAgainstItsModel4D

/-! ## Section 1. The absorption of a small kernel under a weight -/

section Weighted

theorem weight_term_eq {s : ℝ} (hs : s ≠ 0) (g a t : ℝ) : g * s / t * (a / s) = g * a / t := by
  have h : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
  linear_combination g * a * t⁻¹ * h

variable {J : Type*} [Fintype J]

/-- **THE ABSORPTION OF A SMALL KERNEL UNDER A WEIGHT.** With a positive weight `σ` that the kernel
    `g` multiplies by at most `γ` and the kernel `eᵀ` by at most `ε`, `γ ε ≤ 1 / 2`: a profile with
    `a ≤ g (l + eᵀ a)` and `l ≤ r σ` is at most `2 γ r σ`. -/
theorem sup_absorb_weight_le {g e : J → J → ℝ} (hg : ∀ i j, 0 ≤ g i j) (he : ∀ i j, 0 ≤ e i j)
    {σ : J → ℝ} (hσ : ∀ j, 0 < σ j) {a l : J → ℝ} (ha0 : ∀ j, 0 ≤ a j) {γ ε r : ℝ}
    (hr : 0 ≤ r) (hγε : γ * ε ≤ 1 / 2) (h1 : ∀ j, ∑ i, g j i * σ i ≤ γ * σ j)
    (h2 : ∀ i, ∑ k, e k i * σ k ≤ ε * σ i) (hl : ∀ j, l j ≤ r * σ j)
    (ha : ∀ j, a j ≤ rowVal g (fun i ↦ l i + colVal e a i) j) (j : J) :
    a j ≤ 2 * γ * r * σ j := by
  have key : ∀ j, rowVal (fun j i ↦ g j i * σ i / σ j)
      (fun i ↦ l i / σ i + colVal (fun k i ↦ e k i * σ k / σ i) (fun k ↦ a k / σ k) i) j =
      rowVal g (fun i ↦ l i + colVal e a i) j / σ j := fun j ↦ by
    unfold rowVal colVal
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change g j i * σ i / σ j * (l i / σ i + ∑ k, e k i * σ k / σ i * (a k / σ k)) =
      g j i * (l i + ∑ k, e k i * a k) / σ j
    have e1 : ∑ k, e k i * σ k / σ i * (a k / σ k) = (∑ k, e k i * a k) / σ i := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ weight_term_eq (hσ k).ne' _ _ _
    rw [e1, ← add_div]
    exact weight_term_eq (hσ i).ne' _ _ _
  have h := sup_absorb_le (g := fun j i ↦ g j i * σ i / σ j) (e := fun k i ↦ e k i * σ k / σ i)
    (a := fun j ↦ a j / σ j) (l := fun j ↦ l j / σ j)
    (fun i j ↦ div_nonneg (mul_nonneg (hg i j) (hσ j).le) (hσ i).le)
    (fun i j ↦ div_nonneg (mul_nonneg (he i j) (hσ i).le) (hσ j).le)
    (fun j ↦ div_nonneg (ha0 j) (hσ j).le) hr hγε
    (fun j ↦ by
      rw [← Finset.sum_div, div_le_iff₀ (hσ j)]
      exact h1 j)
    (fun i ↦ by
      rw [← Finset.sum_div, div_le_iff₀ (hσ i)]
      exact h2 i)
    (fun j ↦ (div_le_iff₀ (hσ j)).mpr (hl j))
    (fun j ↦ by
      rw [key j]
      exact div_le_div_of_nonneg_right (ha j) (hσ j).le) j
  exact (div_le_iff₀ (hσ j)).mp h

end Weighted

/-! ## Section 2. A base point of a chain near the unit field -/

section Held

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

section AnyLinks

variable {J : Type*} [DecidableEq J]

/-- A configuration with the links of `S` replaced by the unit. -/
def heldField (S : Finset J) (U : J → carrierRange L) : J → carrierRange L :=
  fun j ↦ if j ∈ S then 1 else U j

theorem heldField_of_mem {S : Finset J} (U : J → carrierRange L) {j : J} (hj : j ∈ S) :
    heldField L S U j = 1 := by
  unfold heldField
  simp only [hj, ↓reduceIte]

theorem heldField_of_notMem {S : Finset J} (U : J → carrierRange L) {j : J} (hj : j ∉ S) :
    heldField L S U j = U j := by
  unfold heldField
  simp only [hj, ↓reduceIte]

theorem unitOn_eq_heldField (S : Finset J) (U : J → carrierRange L) :
    unitOn S (matrixHom L) U = fun j ↦ (heldField L S U j).1.1 := by
  funext j
  unfold unitOn
  by_cases hj : j ∈ S
  · rw [heldField_of_mem L U hj]
    simp only [hj, ↓reduceIte]
    rfl
  · rw [heldField_of_notMem L U hj]
    simp only [hj, ↓reduceIte]
    rfl

/-- The links held at the unit stay within every radius of the unit. -/
theorem frobNorm_held_sub_one_le {S : Finset J} {U : J → carrierRange L} {ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    (h : ∀ j ∉ S, frobNorm ((U j).1.1 - 1) ≤ ϑ) (j : J) :
    frobNorm ((heldField L S U j).1.1 - 1) ≤ ϑ := by
  by_cases hj : j ∈ S
  · rw [heldField_of_mem L U hj]
    change frobNorm ((1 : 𝓜) - 1) ≤ ϑ
    rw [sub_self, frobNorm_zero]
    exact hϑ
  · rw [heldField_of_notMem L U hj]
    exact h j hj

end AnyLinks

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]

omit [∀ k μ, NeZero (N k μ)] in
theorem point_eq_chainPoint (k m : ℕ) (V : Link4D (N k) → carrierRange L)
    (S : Finset (ChainIdx N k m)) (U : ChainIdx N k m → carrierRange L) :
    ((carrierMatField L V, unitOn S (matrixHom L) U) :
        (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)) =
      chainPoint L N k m V (heldField L S U) :=
  Prod.ext rfl (unitOn_eq_heldField L S U)

/-- **A BASE POINT `U₀` OF A CHAIN ABOVE THE COARSE FIELD `V`, NEAR THE UNIT FIELD.** The kernels
    of the steps have the bounds of `KernelBounds` at the sharpnesses `κ b j`; the coarse field and
    every configuration within `δ` of `U₀` at the links off `S` are within `ϑ` of the unit; and the
    second derivative of the finest potential `F` at the finest fields of these configurations is
    `κ` times the form of the matrix `q`, up to the form of the kernel `e` at the norms. -/
structure ChainBase (C b₁ a₀ κ : ℝ) (b : ℕ → ℝ) (k m : ℕ) (S : Finset (ChainIdx N k m))
    (F : (Link4D (N (k + m)) → 𝓜) → ℝ) (q e : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ)
    (V : Link4D (N k) → carrierRange L) (U₀ : ChainIdx N k m → carrierRange L) (ϑ δ : ℝ) :
    Prop where
  kernel : KernelBounds L C b₁ a₀
  sharp : ∀ j, a₀ ≤ κ * b j
  radius_nonneg : 0 ≤ ϑ
  radius : 1920 * ϑ ≤ b₁
  smooth : ContDiff ℝ ∞ F
  coarse : ∀ ℓ, frobNorm ((V ℓ).1.1 - 1) ≤ ϑ
  base : ∀ j ∉ S, frobNorm ((U₀ j).1.1 - 1) + δ ≤ ϑ
  err_nonneg : ∀ i j, 0 ≤ e i j
  fine : ∀ U : ChainIdx N k m → carrierRange L,
    (∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ δ) →
      NearMat L F (carrierMatField L (lastGroup L N k m V (heldField L S U))) κ q e

variable {L N} {C b₁ a₀ κ : ℝ} {b : ℕ → ℝ} {k m : ℕ} {S : Finset (ChainIdx N k m)}
  {F : (Link4D (N (k + m)) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
  {q e : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ}
  {V : Link4D (N k) → carrierRange L} {U₀ : ChainIdx N k m → carrierRange L} {ϑ δ : ℝ}

/-- The configurations near the base point are near the unit, with the held links. -/
theorem nearUnit_of_chainBase (h : ChainBase L N C b₁ a₀ κ b k m S F q e V U₀ ϑ δ)
    {U : ChainIdx N k m → carrierRange L}
    (hU : ∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ δ) :
    NearUnit L N ϑ V (heldField L S U) :=
  ⟨h.coarse, frobNorm_held_sub_one_le L h.radius_nonneg fun j hj ↦ by
    have e1 : (U j).1.1 - (1 : 𝓜) = ((U j).1.1 - (U₀ j).1.1) + ((U₀ j).1.1 - 1) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [e1]
    refine (frobNorm_add_le _ _).trans ?_
    linarith [hU j hj, h.base j hj]⟩

/-- **THE SECOND DERIVATIVE AT A CONFIGURATION NEAR THE BASE POINT AGAINST THE MODEL**, coarse
    directions with it. -/
theorem abs_second_of_chainBase (h : ChainBase L N C b₁ a₀ κ b k m S F q e V U₀ ϑ δ)
    {U : ChainIdx N k m → carrierRange L}
    (hU : ∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ δ)
    {z w : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)} (hz : AlgDir L N z)
    (hw : AlgDir L N w) :
    |rightDers [z, w] (chainPotential N (fun j ↦ κ * b j) Rt (matrixHom L) k m F)
          (carrierMatField L V, unitOn S (matrixHom L) U) - chainModel L N κ b k m q z w| ≤
      chainErr N (secondRate C ϑ fun j ↦ κ * b j) k m z w +
        ∑ i, ∑ j, e i j * (frobNorm (lastCLM N k m z i) * frobNorm (lastCLM N k m w j)) := by
  rw [point_eq_chainPoint]
  exact abs_second_chainPotential_sub_le h.kernel h.sharp h.radius_nonneg h.radius h.smooth
    (nearUnit_of_chainBase h hU) (h.fine U hU) hz hw

/-- The same along two directions of the links of the chain. -/
theorem abs_second_free_of_chainBase (h : ChainBase L N C b₁ a₀ κ b k m S F q e V U₀ ϑ δ)
    {U : ChainIdx N k m → carrierRange L}
    (hU : ∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ δ)
    {x y : ChainIdx N k m → 𝓜} (hx : ∀ i, x i ∈ 𝔤) (hy : ∀ i, y i ∈ 𝔤) :
    |rightDers [((0 : Link4D (N k) → 𝓜), x), (0, y)]
          (chainPotential N (fun j ↦ κ * b j) Rt (matrixHom L) k m F)
          (carrierMatField L V, unitOn S (matrixHom L) U) -
        matForm (frobBil L.repDim) (fun i j ↦ κ *
          (chainMat N (fun _ ↦ stapCoeff) b k m i j + lowMat N k m q i j)) x y| ≤
      ∑ i, ∑ j, errKer N 𝓜 (secondRate C ϑ fun j ↦ κ * b j) k m e i j *
        (frobNorm (x i) * frobNorm (y j)) := by
  rw [point_eq_chainPoint]
  exact abs_second_free_sub_le h.kernel h.sharp h.radius_nonneg h.radius h.smooth
    (nearUnit_of_chainBase h hU) (h.fine U hU) hx hy

/-- The rates of the error are not negative. -/
theorem secondRate_nonneg_of_chainBase (h : ChainBase L N C b₁ a₀ κ b k m S F q e V U₀ ϑ δ)
    (j : ℕ) : 0 ≤ secondRate C ϑ (fun j ↦ κ * b j) j := by
  have h1 : 0 ≤ κ * b j := by linarith [h.sharp j, h.kernel.one_le]
  have h2 := h.kernel.nonneg
  have h3 := h.radius_nonneg
  unfold secondRate
  positivity

end Held

/-- **The rate of the error at the sharpnesses at most `A`.** -/
theorem secondRate_le {C ϑ A : ℝ} (hC : 0 ≤ C) (hϑ : 0 ≤ ϑ) {a : ℕ → ℝ} {j : ℕ} (h1 : 1 ≤ a j)
    (h2 : a j ≤ A) :
    secondRate C ϑ a j ≤ C * (A * (1921 * ϑ) + Real.sqrt A * (1 + Real.log A) ^ 2) := by
  have h3 : Real.log (a j) ≤ Real.log A := Real.log_le_log (by linarith) h2
  have h4 := Real.log_nonneg h1
  unfold secondRate
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC
  · exact mul_le_mul_of_nonneg_right h2 (by positivity)
  · exact mul_le_mul (Real.sqrt_le_sqrt h2) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      (by positivity) (Real.sqrt_nonneg _)

/-! ## Section 3. The mixed second derivative of a coarse direction and a direction of the links -/

section Mixed

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)] {M : Type} [NormedRing M]
  [NormedAlgebra ℝ M] [StarRing M]

omit [NormedAlgebra ℝ M] in
/-- The coarse profile zero puts nothing on the links of a chain. -/
theorem srcOf_zero (k : ℕ) : ∀ (n : ℕ) (i : ChainIdx N k n), srcOf N M k (fun _ ↦ 0) n i = 0 := by
  intro n
  induction n with
  | zero => exact fun i ↦ rfl
  | succ n ih =>
    rintro (i | i)
    · exact ih i
    · refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      cases n with
      | zero => exact zero_mul _
      | succ n => exact zero_mul _

omit [NormedAlgebra ℝ M] in
theorem srcOf_nonneg (k : ℕ) {p : Link4D (N k) → ℝ} (hp : ∀ ℓ, 0 ≤ p ℓ) :
    ∀ (n : ℕ) (i : ChainIdx N k n), 0 ≤ srcOf N M k p n i := by
  intro n
  induction n with
  | zero => exact fun i ↦ Empty.elim i
  | succ n ih =>
    rintro (i | i)
    · exact ih i
    · refine Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg ?_ (pathCount_nonneg ℓ i)
      cases n with
      | zero => exact hp ℓ
      | succ n => exact le_rfl

/-- The products of the sizes of two directions, the first with the coarse part zero, as a sum over
    the links of the chain: what the coarse part of the second puts on them, and the rows of the
    matrix of the sizes. -/
theorem chainErr_zero_left (R : ℕ → ℝ) (k m : ℕ) (x : ChainIdx N k m → M)
    (w : (Link4D (N k) → M) × (ChainIdx N k m → M)) :
    chainErr N R k m ((0 : Link4D (N k) → M), x) w =
      ∑ i, (srcOf N M k (fun ℓ ↦ R k * ‖w.1 ℓ‖) m i +
        ∑ j, sizeMat N M R k m i j * ‖w.2 j‖) * ‖x i‖ := by
  have h0 : ∀ ℓ : Link4D (N k), ‖(0 : Link4D (N k) → M) ℓ‖ = 0 := fun ℓ ↦ norm_zero
  have e1 : (fun ℓ : Link4D (N k) ↦ R k * ‖(0 : Link4D (N k) → M) ℓ‖) = fun _ ↦ 0 :=
    funext fun ℓ ↦ by rw [h0, mul_zero]
  have e2 : topPair N R k (fun ℓ ↦ ‖(0 : Link4D (N k) → M) ℓ‖) (fun ℓ ↦ ‖w.1 ℓ‖) m = 0 := by
    cases m with
    | zero => rfl
    | succ m =>
      refine (congrArg (_ * ·) (Finset.sum_eq_zero fun ℓ _ ↦ ?_)).trans (mul_zero _)
      change ‖(0 : Link4D (N k) → M) ℓ‖ * ‖w.1 ℓ‖ = 0
      rw [h0, zero_mul]
  have e3 : ∑ i, srcOf N M k (fun ℓ ↦ R k * ‖(0 : Link4D (N k) → M) ℓ‖) m i * ‖w.2 i‖ = 0 := by
    rw [e1]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [srcOf_zero, zero_mul]
  refine (chainErr_eq N R k m _ w).trans ?_
  change matForm (LinearMap.mul ℝ ℝ) (sizeMat N M R k m) (fun i ↦ ‖x i‖) (fun i ↦ ‖w.2 i‖) +
    ∑ i, srcOf N M k (fun ℓ ↦ R k * ‖(0 : Link4D (N k) → M) ℓ‖) m i * ‖w.2 i‖ +
    ∑ i, srcOf N M k (fun ℓ ↦ R k * ‖w.1 ℓ‖) m i * ‖x i‖ +
    topPair N R k (fun ℓ ↦ ‖(0 : Link4D (N k) → M) ℓ‖) (fun ℓ ↦ ‖w.1 ℓ‖) m = _
  rw [e2, e3, add_zero, add_zero]
  unfold matForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have e4 : ∑ j, sizeMat N M R k m i j * LinearMap.mul ℝ ℝ ‖x i‖ ‖w.2 j‖ =
      (∑ j, sizeMat N M R k m i j * ‖w.2 j‖) * ‖x i‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.mul_apply']
    ring
  refine (congrArg (· + _) e4).trans ?_
  ring

end Mixed

section MixedChain

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

variable {N : ℕ → Fin 4 → ℕ} [∀ k μ, NeZero (N k μ)]

/-- The error of the finest level at two directions, the first with the coarse part zero, through
    the matrix of the finest level. -/
theorem sum_last_zero_left {k m : ℕ} (e : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ)
    (x : ChainIdx N k m → 𝓜) (w : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)) :
    ∑ i, ∑ j, e i j * (frobNorm (lastCLM N k m ((0 : Link4D (N k) → 𝓜), x) i) *
        frobNorm (lastCLM N k m w j)) =
      ∑ i, ∑ j, lowMat N k m e i j * (frobNorm (x i) * frobNorm (w.2 j)) := by
  cases m with
  | zero =>
    refine (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_).trans
      (Finset.sum_eq_zero fun i _ ↦ Empty.elim i).symm
    change e i j * (frobNorm (0 : 𝓜) * _) = 0
    rw [frobNorm_zero, zero_mul, mul_zero]
  | succ m => exact sum_last_eq_lowMat e x w.2

variable {C b₁ a₀ κ : ℝ} {b : ℕ → ℝ} {k m : ℕ} {S : Finset (ChainIdx N k m)}
  {F : (Link4D (N (k + m)) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
  {q e : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ}
  {V : Link4D (N k) → carrierRange L} {U₀ : ChainIdx N k m → carrierRange L} {ϑ δ : ℝ}

/-- **THE SECOND DERIVATIVE OF A DIRECTION OF THE LINKS AND ANY DIRECTION AGAINST THE MODEL**, at a
    configuration near the base point, as a sum over the links of the chain. -/
theorem abs_second_mixed_of_chainBase (h : ChainBase L N C b₁ a₀ κ b k m S F q e V U₀ ϑ δ)
    {U : ChainIdx N k m → carrierRange L}
    (hU : ∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ δ)
    {x : ChainIdx N k m → 𝓜} (hx : ∀ i, x i ∈ 𝔤)
    {w : (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)} (hw : AlgDir L N w) :
    |rightDers [((0 : Link4D (N k) → 𝓜), x), w]
          (chainPotential N (fun j ↦ κ * b j) Rt (matrixHom L) k m F)
          (carrierMatField L V, unitOn S (matrixHom L) U) -
        chainModel L N κ b k m q ((0 : Link4D (N k) → 𝓜), x) w| ≤
      ∑ i, (srcOf N 𝓜 k (fun ℓ ↦ secondRate C ϑ (fun j ↦ κ * b j) k * ‖w.1 ℓ‖) m i +
        ∑ j, errKer N 𝓜 (secondRate C ϑ fun j ↦ κ * b j) k m e i j * frobNorm (w.2 j)) *
          frobNorm (x i) := by
  have hz : ∀ ℓ, (0 : Link4D (N k) → 𝓜) ℓ ∈ 𝔤 := fun _ ↦ Submodule.zero_mem _
  refine (abs_second_of_chainBase h hU ⟨hz, hx⟩ hw).trans (le_of_eq ?_)
  rw [chainErr_zero_left, sum_last_zero_left, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have k1 : ∑ j, lowMat N k m e i j * (frobNorm (x i) * frobNorm (w.2 j)) =
      (∑ j, lowMat N k m e i j * frobNorm (w.2 j)) * frobNorm (x i) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have k2 : ∑ j, errKer N 𝓜 (secondRate C ϑ fun j ↦ κ * b j) k m e i j * frobNorm (w.2 j) =
      ∑ j, sizeMat N 𝓜 (secondRate C ϑ fun j ↦ κ * b j) k m i j * ‖w.2 j‖ +
        ∑ j, lowMat N k m e i j * frobNorm (w.2 j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ringNorm_eq_frobNorm]
    exact add_mul _ _ _
  rw [k1, k2, ringNorm_eq_frobNorm (x i)]
  ring

/-! ## Section 4. The exact lifts near the base point against fields nearly exact for the model -/

/-- The form of a symmetric matrix is symmetric. -/
theorem matForm_frob_comm {J : Type*} [Fintype J] {d : ℕ} {K : J → J → ℝ}
    (hK : ∀ i j, K i j = K j i) (x y : J → Matrix (Fin d) (Fin d) ℂ) :
    matForm (frobBil d) K x y = matForm (frobBil d) K y x := by
  unfold matForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hK j i, frobBil_apply, frobBil_apply, frobInner_symm]

variable (L N) in
/-- **The matrix of the model of a chain**: `κ` times the kernels of the steps with the matrix `q`
    at the finest level. -/
def modelMat (κ : ℝ) (b : ℕ → ℝ) (k m : ℕ) (q : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ)
    (i j : ChainIdx N k m) : ℝ :=
  κ * (chainMat N (fun _ ↦ stapCoeff) b k m i j + lowMat N k m q i j)

/-- **EXACT LIFTS NEAR THE BASE POINT, AND THEIR DIFFERENCE TO ANY FIELD NEARLY EXACT FOR THE
    MODEL.** With a kernel `g` of the solutions of the model whose rows sum to at most `γ`, the rows
    of the kernel of the error to at most `ε`, `γ ε ≤ 1 / 2`: every coarse direction `X` has a
    direction `Y` of the links off `S` for which the force of the pair `(X, Y)` has the slope zero
    along all of them. For every field `Z` of these links for which the model has the slope at most
    `t`, the difference `Y - Z` is at most `g` applied to `t`, to what `X` puts on the links at the
    rate of the error, and to the kernel of the error applied to `|Y|`. -/
theorem exists_exactLift_of_chainBase (h : ChainBase L N C b₁ a₀ κ b k m S F q e V U₀ ϑ δ)
    (hq : ∀ i j, modelMat N κ b k m q i j = modelMat N κ b k m q j i)
    {g : ChainIdx N k m → ChainIdx N k m → ℝ}
    (hH : ModelForm L S (kernelModel L S (modelMat N κ b k m q)) g)
    {U : ChainIdx N k m → carrierRange L}
    (hU : ∀ j ∉ S, frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ δ) {γ ε : ℝ} (hγ : ∀ j, ∑ i, g j i ≤ γ)
    (hγε : γ * ε ≤ 1 / 2)
    (hε : ∀ i, ∑ j, errKer N 𝓜 (secondRate C ϑ fun j ↦ κ * b j) k m e i j ≤ ε)
    {X : Link4D (N k) → 𝓜} (hX : ∀ ℓ, X ℓ ∈ 𝔤) :
    ∃ Y : freeDirs L S,
      (∀ x : freeDirs L S, rightDers [((0 : Link4D (N k) → 𝓜), x.1), (X, Y.1)]
        (chainPotential N (fun j ↦ κ * b j) Rt (matrixHom L) k m F)
        (carrierMatField L V, unitOn S (matrixHom L) U) = 0) ∧
      ∀ (Z : freeDirs L S) (t : ChainIdx N k m → ℝ), (∀ j, 0 ≤ t j) →
        (∀ x : freeDirs L S, |chainModel L N κ b k m q ((0 : Link4D (N k) → 𝓜), x.1) (X, Z.1)| ≤
          ∑ j, t j * frobNorm (x.1 j)) →
        ∀ j, frobNorm (Y.1 j - Z.1 j) ≤ rowVal g (fun i ↦ t i +
          (srcOf N 𝓜 k (fun ℓ ↦ secondRate C ϑ (fun j ↦ κ * b j) k * ‖X ℓ‖) m i +
            ∑ l, errKer N 𝓜 (secondRate C ϑ fun j ↦ κ * b j) k m e i l * frobNorm (Y.1 l))) j := by
  have hP : ContDiff ℝ ∞ (chainPotential N (fun j ↦ κ * b j) Rt (matrixHom L) k m F) :=
    contDiff_chainPotential N _ Rt (unitaryHom_matrixHom L).cont k m h.smooth
  have hR := secondRate_nonneg_of_chainBase h
  have he : ∀ i j, 0 ≤ errKer N 𝓜 (secondRate C ϑ fun j ↦ κ * b j) k m e i j :=
    errKer_nonneg 𝓜 hR h.err_nonneg
  have hsym : ∀ x y : freeDirs L S,
      kernelModel L S (modelMat N κ b k m q) y x = matForm (frobBil L.repDim)
        (modelMat N κ b k m q) x.1 y.1 := fun x y ↦
    (kernelModel_apply L S _ y x).trans (matForm_frob_comm hq _ _)
  obtain ⟨Y, hY, -⟩ := exists_exact_lift L S hP hH
    ((carrierMatField L V, unitOn S (matrixHom L) U) :
      (Link4D (N k) → 𝓜) × (ChainIdx N k m → 𝓜)) hγ hγε
    (e := fun i j ↦ errKer N 𝓜 (secondRate C ϑ fun j ↦ κ * b j) k m e j i) (fun i j ↦ he j i) hε
    (fun Y x ↦ by
      have k1 := abs_second_free_of_chainBase h hU x.2.1 Y.2.1
      rw [hsym x Y]
      refine k1.trans (le_of_eq ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        congrArg (_ * ·) (mul_comm _ _)) X
  refine ⟨Y, hY, fun Z t ht0 ht ↦ ?_⟩
  have hsrc : ∀ i, 0 ≤ srcOf N 𝓜 k
      (fun ℓ ↦ secondRate C ϑ (fun j ↦ κ * b j) k * ‖X ℓ‖) m i :=
    srcOf_nonneg N k (fun ℓ ↦ mul_nonneg (hR k) (norm_nonneg _)) m
  refine hH.bound (Y - Z) _ (fun i ↦ add_nonneg (ht0 i) (add_nonneg (hsrc i)
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (he i l) (frobNorm_nonneg _)))) fun x ↦ ?_
  have k0 := abs_second_mixed_of_chainBase h hU x.2.1 (w := (X, Y.1)) ⟨hX, Y.2.1⟩
  rw [hY x, zero_sub, abs_neg] at k0
  have k1 : |chainModel L N κ b k m q ((0 : Link4D (N k) → 𝓜), x.1) (X, Y.1)| ≤
      ∑ i, (srcOf N 𝓜 k (fun ℓ ↦ secondRate C ϑ (fun j ↦ κ * b j) k * ‖X ℓ‖) m i +
        ∑ l, errKer N 𝓜 (secondRate C ϑ fun j ↦ κ * b j) k m e i l * frobNorm (Y.1 l)) *
          frobNorm (x.1 i) := k0
  have k2 : chainModel L N κ b k m q ((0 : Link4D (N k) → 𝓜), x.1) (0, (Y - Z).1) =
      chainModel L N κ b k m q ((0 : Link4D (N k) → 𝓜), x.1) (X, Y.1) -
        chainModel L N κ b k m q ((0 : Link4D (N k) → 𝓜), x.1) (X, Z.1) := by
    rw [← map_sub]
    exact congrArg _ (Prod.ext (sub_self X).symm rfl)
  have k3 : kernelModel L S (modelMat N κ b k m q) (Y - Z) x =
      chainModel L N κ b k m q ((0 : Link4D (N k) → 𝓜), x.1) (0, (Y - Z).1) :=
    (hsym x (Y - Z)).trans (chainModel_zero_left L N κ b k m q x.1 (Y - Z).1).symm
  rw [k3, k2]
  refine (abs_sub _ _).trans ((add_le_add k1 (ht x)).trans (le_of_eq ?_))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **THE DIFFERENCE UNDER A WEIGHT.** With a positive weight `σ` that `g` multiplies by at most
    `γ` and the kernel of the error by at most `ε`, `γ ε ≤ 1 / 2`: if the slope `t` of the model at
    `Z` and what `X` puts on the links are together at most `T σ`, and `Z` is at most `B σ`, the
    exact lift differs from `Z` by at most `2 γ (T + ε B) σ`. -/
theorem lift_sub_le_weight {J : Type*} [Fintype J] {d : ℕ} {g er : J → J → ℝ}
    (hg : ∀ i j, 0 ≤ g i j) (he : ∀ i j, 0 ≤ er i j) {σ : J → ℝ} (hσ : ∀ j, 0 < σ j)
    {Y Z : J → Matrix (Fin d) (Fin d) ℂ} {t s : J → ℝ} {γ ε T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hε : 0 ≤ ε) (hγε : γ * ε ≤ 1 / 2) (h1 : ∀ j, ∑ i, g j i * σ i ≤ γ * σ j)
    (h2 : ∀ i, ∑ l, er i l * σ l ≤ ε * σ i) (hts : ∀ j, t j + s j ≤ T * σ j)
    (hZ : ∀ j, frobNorm (Z j) ≤ B * σ j)
    (h : ∀ j, frobNorm (Y j - Z j) ≤
      rowVal g (fun i ↦ t i + (s i + ∑ l, er i l * frobNorm (Y l))) j) (j : J) :
    frobNorm (Y j - Z j) ≤ 2 * γ * (T + ε * B) * σ j := by
  refine sup_absorb_weight_le hg (e := fun k i ↦ er i k) (fun k i ↦ he i k) hσ
    (a := fun j ↦ frobNorm (Y j - Z j)) (l := fun i ↦ (T + ε * B) * σ i)
    (fun _ ↦ frobNorm_nonneg _) (by positivity) hγε h1 h2 (fun _ ↦ le_rfl) (fun j ↦ ?_) j
  refine (h j).trans (rowVal_mono hg (fun i ↦ ?_) j)
  have k1 : ∑ l, er i l * frobNorm (Y l) ≤
      ∑ l, er i l * (B * σ l) + ∑ l, er i l * frobNorm (Y l - Z l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (he i l)
    have e1 : Y l = Z l + (Y l - Z l) := (add_sub_cancel _ _).symm
    have k2 : frobNorm (Y l) ≤ frobNorm (Z l) + frobNorm (Y l - Z l) := by
      have k3 := frobNorm_add_le (Z l) (Y l - Z l)
      rwa [← e1] at k3
    linarith [hZ l]
  have k4 : ∑ l, er i l * (B * σ l) ≤ ε * B * σ i := by
    have k5 : ∑ l, er i l * (B * σ l) = B * ∑ l, er i l * σ l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [k5]
    linarith [mul_le_mul_of_nonneg_left (h2 i) hB]
  have k6 : colVal (fun k i ↦ er i k) (fun j ↦ frobNorm (Y j - Z j)) i =
      ∑ l, er i l * frobNorm (Y l - Z l) := rfl
  rw [k6]
  linarith [hts i]

end MixedChain

/-! ## Section 5. The powers of the distance to a point as weights on a chain -/

section PowerWeights

variable (N : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (N k μ)]

/-- **The power `- 20` of one plus the distance**, on the finest lattice of a chain, of a link of
    the chain to the point `p`. -/
def chainPow (k m : ℕ) (p : Site4D (N (k + m))) (i : ChainIdx N k m) : ℝ :=
  ((1 + (siteInfDist p (chainCorner N k m i) : ℝ)) ^ 20)⁻¹

omit [∀ k μ, NeZero (N k μ)] in
theorem chainPow_pos (k m : ℕ) (p : Site4D (N (k + m))) (i : ChainIdx N k m) :
    0 < chainPow N k m p i := by
  unfold chainPow
  positivity

/-- The weights at two links differ by at most the power of the distance of the two links. -/
theorem chainPow_le_mul (k m : ℕ) (p : Site4D (N (k + m))) (i j : ChainIdx N k m) :
    chainPow N k m p i ≤ (1 + chainDist N k m j i) ^ 20 * chainPow N k m p j := by
  unfold chainPow chainDist
  have h1 : (siteInfDist p (chainCorner N k m j) : ℝ) ≤
      siteInfDist p (chainCorner N k m i) +
        siteInfDist (chainCorner N k m j) (chainCorner N k m i) := by
    have h := siteInfDist_triangle p (chainCorner N k m i) (chainCorner N k m j)
    rw [siteInfDist_symm (chainCorner N k m i)] at h
    exact_mod_cast h
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = siteInfDist p (chainCorner N k m i) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = siteInfDist p (chainCorner N k m j) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = siteInfDist (chainCorner N k m j) (chainCorner N k m i) :=
    ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact Nat.cast_nonneg _
  have hc0 : 0 ≤ c := by rw [hc]; exact Nat.cast_nonneg _
  have hd0 : 0 ≤ d := by rw [hd]; exact Nat.cast_nonneg _
  rw [← ha, ← hc, ← hd] at h1
  rw [← ha, ← hc, ← hd]
  have h2 : 1 + c ≤ (1 + d) * (1 + a) := by nlinarith [mul_nonneg hd0 ha0]
  have h3 : (1 + c) ^ 20 ≤ (1 + d) ^ 20 * (1 + a) ^ 20 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) h2 20
  have hap : 0 < (1 + a) ^ 20 := by positivity
  have hcp : 0 < (1 + c) ^ 20 := by positivity
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hap hcp, one_mul]
  exact h3

/-- The ratio of the weights at two links against an exponential of their distance. -/
theorem chainPow_div_le (k m : ℕ) (p : Site4D (N (k + m))) {α : ℝ} (hα : 0 < α)
    (i j : ChainIdx N k m) :
    chainPow N k m p j / chainPow N k m p i ≤
      powExpConst 20 α * Real.exp (α * chainDist N k m i j) := by
  rw [div_le_iff₀ (chainPow_pos N k m p i)]
  refine (chainPow_le_mul N k m p j i).trans ?_
  exact mul_le_mul_of_nonneg_right (one_add_pow_le_exp 20 hα (chainDist_nonneg N k m i j))
    (chainPow_pos N k m p i).le

/-- **AN EXPONENTIAL KERNEL ON A CHAIN KEEPS THE POWER WEIGHT.** -/
theorem sum_exp_mul_chainPow_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k m : ℕ)
    (p : Site4D (N (k + m))) {A α : ℝ} (hA : 0 ≤ A) (hα : 0 < α) (hα1 : α ≤ 1)
    (j : ChainIdx N k m) :
    ∑ i, A * Real.exp (-(α * chainDist N k m j i)) * chainPow N k m p i ≤
      A * (powExpConst 20 (α / 2) * (m * (4 * (32 / α) ^ 4))) * chainPow N k m p j := by
  have hP := powExpConst_pos 20 (half_pos hα)
  have hj := chainPow_pos N k m p j
  have h1 : ∀ i, A * Real.exp (-(α * chainDist N k m j i)) * chainPow N k m p i ≤
      A * powExpConst 20 (α / 2) * chainPow N k m p j *
        Real.exp (-(α / 2 * (siteInfDist (chainCorner N k m j) (chainCorner N k m i) : ℝ))) :=
    fun i ↦ by
      have k1 := (div_le_iff₀ hj).mp (chainPow_div_le N k m p (half_pos hα) j i)
      have k2 := mul_le_mul_of_nonneg_left k1
        (mul_nonneg hA (Real.exp_pos (-(α * chainDist N k m j i))).le)
      refine k2.trans (le_of_eq ?_)
      have e1 : Real.exp (-(α / 2 *
            (siteInfDist (chainCorner N k m j) (chainCorner N k m i) : ℝ))) =
          Real.exp (-(α * chainDist N k m j i)) * Real.exp (α / 2 * chainDist N k m j i) := by
        rw [← Real.exp_add]
        congr 1
        unfold chainDist
        ring
      rw [e1]
      ring
  refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_
  rw [← Finset.mul_sum]
  have h2 := sum_chain_exp_le N hN k (half_pos hα) (by linarith) m (chainCorner N k m j)
  have e2 : 16 / (α / 2) = 32 / α := by
    rw [div_div_eq_mul_div]
    norm_num
  rw [e2] at h2
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  ring

variable {M : Type} [NormedRing M] [StarRing M]

/-- The number of the weighted rows of the matrix of the sizes of a chain of `m` steps. -/
def sizeNum (m : ℕ) : ℝ := powExpConst 20 (1 / 3 / 2 ^ m) * (88519680 * 3 ^ m)

theorem sizeNum_pos (m : ℕ) : 0 < sizeNum m := by
  have h := powExpConst_pos 20 (by positivity : (0 : ℝ) < 1 / 3 / 2 ^ m)
  unfold sizeNum
  positivity

/-- **THE KERNEL OF THE ERROR KEEPS THE POWER WEIGHT** up to its size, if the kernel of the finest
    level does. -/
theorem sum_errKer_mul_chainPow_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k m : ℕ)
    (p : Site4D (N (k + m))) {R : ℕ → ℝ} {Rmax E : ℝ} (hR0 : ∀ j, 0 ≤ R j)
    (hR : ∀ j, R j ≤ Rmax) {e : Link4D (N (k + m)) → Link4D (N (k + m)) → ℝ}
    (i : ChainIdx N k m)
    (hE : ∑ l, lowMat N k m e i l * chainPow N k m p l ≤ E * chainPow N k m p i) :
    ∑ l, errKer N M R k m e i l * chainPow N k m p l ≤
      (sizeNum m * Rmax + E) * chainPow N k m p i := by
  have hi := chainPow_pos N k m p i
  have hα : (0 : ℝ) < 1 / 3 / 2 ^ m := by positivity
  have hα1 : (1 / 3 / 2 ^ m : ℝ) * 2 ^ m ≤ 1 / 3 := by
    rw [div_mul_cancel₀ _ (by positivity)]
  have h1 := sum_weight_errKer_row_le M hN hR0 hR (powExpConst_pos 20 hα).le hα.le hα1 i
    (e := e) (E := E) (ρ := fun l ↦ chainPow N k m p l / chainPow N k m p i)
    (fun l ↦ chainPow_div_le N k m p hα i l) (by
      have e1 : ∑ l, chainPow N k m p l / chainPow N k m p i * lowMat N k m e i l =
          (∑ l, lowMat N k m e i l * chainPow N k m p l) / chainPow N k m p i := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [e1, div_le_iff₀ hi]
      exact hE)
  have e2 : ∑ l, chainPow N k m p l / chainPow N k m p i * errKer N M R k m e i l =
      (∑ l, errKer N M R k m e i l * chainPow N k m p l) / chainPow N k m p i := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [e2, div_le_iff₀ hi] at h1
  refine h1.trans (le_of_eq ?_)
  unfold sizeNum
  ring

/-- The corner of a coarse site on the finest lattice of a chain. -/
def topCorner (k : ℕ) : (m : ℕ) → Site4D (N k) → Site4D (N (k + m))
  | 0 => fun p ↦ p
  | m + 1 => fun p ↦ dblSite4D (Nf := N (k + m + 1)) (topCorner k m p)

/-- **WHAT ONE COARSE LINK PUTS ON THE LINKS OF A CHAIN, UNDER THE POWER WEIGHT OF ITS CORNER.** A
    coarse profile that is zero off the link `ℓ₀`, with the value `r` there, puts at most `1920 r`
    on a link of the chain, and nothing on the links farther than `4 · 2 ^ m` from its corner. -/
theorem srcOf_single_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k : ℕ) (ℓ₀ : Link4D (N k))
    {q : Link4D (N k) → ℝ} {r : ℝ} (hr : 0 ≤ r) (hq0 : ∀ ℓ, ℓ ≠ ℓ₀ → q ℓ = 0) (hq : q ℓ₀ ≤ r) :
    ∀ (m : ℕ) (i : ChainIdx N k m), srcOf N M k q m i ≤ 1920 * r ∧
      (srcOf N M k q m i ≠ 0 →
        siteInfDist (topCorner N k m ℓ₀.1) (chainCorner N k m i) ≤ 4 * 2 ^ m - 1) := by
  intro m
  induction m with
  | zero => exact fun i ↦ Empty.elim i
  | succ m ih =>
    rintro (i | e)
    · obtain ⟨h1, h2⟩ := ih i
      refine ⟨h1, fun h ↦ ?_⟩
      have h3 := h2 h
      have h4 := siteInfDist_dbl_dbl_le (Nf := N (k + m + 1)) (hN (k + m)) (topCorner N k m ℓ₀.1)
        (chainCorner N k m i)
      have h5 : 0 < 2 ^ m := by positivity
      change siteInfDist (dblSite4D (Nf := N (k + m + 1)) (topCorner N k m ℓ₀.1))
        (dblSite4D (Nf := N (k + m + 1)) (chainCorner N k m i)) ≤ 4 * 2 ^ (m + 1) - 1
      rw [pow_succ]
      omega
    · change (∑ ℓ : Link4D (N (k + m)), topVal N k q m ℓ * pathCount M ℓ e) ≤ 1920 * r ∧
        ((∑ ℓ : Link4D (N (k + m)), topVal N k q m ℓ * pathCount M ℓ e) ≠ 0 →
          siteInfDist (dblSite4D (Nf := N (k + m + 1)) (topCorner N k m ℓ₀.1)) e.1 ≤
            4 * 2 ^ (m + 1) - 1)
      cases m with
      | zero =>
        have e1 : ∑ ℓ : Link4D (N (k + 0)), topVal N k q 0 ℓ * pathCount M ℓ e =
            q ℓ₀ * pathCount M ℓ₀ e :=
          Finset.sum_eq_single (ℓ₀ : Link4D (N (k + 0)))
            (fun ℓ _ hℓ ↦ by
              change q ℓ * _ = 0
              rw [hq0 ℓ hℓ, zero_mul])
            fun hn ↦ absurd (Finset.mem_univ _) hn
        rw [e1]
        constructor
        · have h1 := pathCount_nonneg (M := M) ℓ₀ e
          have h2 := pathCount_le (M := M) ℓ₀ e
          calc q ℓ₀ * pathCount M ℓ₀ e ≤ r * pathCount M ℓ₀ e := mul_le_mul_of_nonneg_right hq h1
            _ ≤ r * 1920 := mul_le_mul_of_nonneg_left h2 hr
            _ = 1920 * r := mul_comm _ _
        · intro h
          have h3 := siteInfDist_dbl_le_of_pathCount_ne_zero (M := M) (hN (k + 0))
            (right_ne_zero_of_mul h)
          rw [siteInfDist_symm] at h3
          refine h3.trans ?_
          norm_num
      | succ m =>
        have e1 : ∑ ℓ : Link4D (N (k + (m + 1))), topVal N k q (m + 1) ℓ * pathCount M ℓ e = 0 :=
          Finset.sum_eq_zero fun ℓ _ ↦ zero_mul _
        rw [e1]
        exact ⟨by positivity, fun h ↦ absurd rfl h⟩

/-- The same as a multiple of the power weight. -/
theorem srcOf_single_le_chainPow (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (k m : ℕ)
    (ℓ₀ : Link4D (N k)) {q : Link4D (N k) → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hq0 : ∀ ℓ, ℓ ≠ ℓ₀ → q ℓ = 0) (hq : q ℓ₀ ≤ r) (i : ChainIdx N k m) :
    srcOf N M k q m i ≤
      1920 * (4 * 2 ^ m) ^ 20 * r * chainPow N k m (topCorner N k m ℓ₀.1) i := by
  obtain ⟨h1, h2⟩ := srcOf_single_le N (M := M) hN k ℓ₀ hr hq0 hq m i
  have hi := chainPow_pos N k m (topCorner N k m ℓ₀.1) i
  by_cases h : srcOf N M k q m i = 0
  · rw [h]
    positivity
  · have h3 := h2 h
    have h4 : 1 + (siteInfDist (topCorner N k m ℓ₀.1) (chainCorner N k m i) : ℝ) ≤ 4 * 2 ^ m := by
      have h5 : 0 < 2 ^ m := by positivity
      have h6 : 1 + siteInfDist (topCorner N k m ℓ₀.1) (chainCorner N k m i) ≤ 4 * 2 ^ m := by
        omega
      exact_mod_cast h6
    have h7 : 1 ≤ (4 * 2 ^ m : ℝ) ^ 20 * chainPow N k m (topCorner N k m ℓ₀.1) i := by
      unfold chainPow
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_left₀ (by positivity) h4 20
    calc srcOf N M k q m i ≤ 1920 * r * 1 := by rw [mul_one]; exact h1
      _ ≤ 1920 * r * ((4 * 2 ^ m : ℝ) ^ 20 * chainPow N k m (topCorner N k m ℓ₀.1) i) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = _ := by ring

end PowerWeights

/-! ## Section 6. The chain above the exact tower: a point near a minimum and its exact lifts -/

/-- The sums of the rows of the kernel of the solutions of the model, in the unit `1 / κ`. -/
def greenNum (amin amax : ℝ) (m : ℕ) : ℝ :=
  2 / chainFloor amin amax m * (m * (4 * (16 / chainRate amin amax m) ^ 4))

/-- The same under the power weight. -/
def powGreen (amin amax : ℝ) (m : ℕ) : ℝ :=
  2 / chainFloor amin amax m * (powExpConst 20 (chainRate amin amax m / 2) *
    (m * (4 * (32 / chainRate amin amax m) ^ 4)))

/-- **THE SIZE OF AN ERROR OF THE SECOND DERIVATIVE, IN THE UNIT `κ`, THAT THE MODEL ABSORBS.** -/
def chainGap (amin amax : ℝ) (m : ℕ) : ℝ :=
  min (1 / (2 * (greenNum amin amax m + 1))) (chainFloor amin amax m / 2)

theorem quot_mul_eq (κ F X : ℝ) : 2 / (κ * F) * X = 2 / F * X / κ := by ring

theorem quot_mul_scale {κ : ℝ} (hκ : κ ≠ 0) (g t : ℝ) : 2 * (g / κ) * (κ * t) = 2 * g * t := by
  have h : g / κ * κ = g := div_mul_cancel₀ g hκ
  linear_combination 2 * t * h

theorem quot_mul_gap {κ : ℝ} (hκ : κ ≠ 0) (g c : ℝ) : g / κ * (c * κ) = g * c := by
  have h : g / κ * κ = g := div_mul_cancel₀ g hκ
  linear_combination c * h

theorem greenNum_nonneg {amin amax : ℝ} (h0 : 0 < amin) (h1 : amin ≤ amax) (m : ℕ) :
    0 ≤ greenNum amin amax m := by
  have h2 := chainFloor_pos h0 h1 m
  have h3 := chainRate_pos h0 h1 m
  unfold greenNum
  positivity

theorem powGreen_nonneg {amin amax : ℝ} (h0 : 0 < amin) (h1 : amin ≤ amax) (m : ℕ) :
    0 ≤ powGreen amin amax m := by
  have h2 := chainFloor_pos h0 h1 m
  have h3 := chainRate_pos h0 h1 m
  have h4 := powExpConst_pos 20 (half_pos h3)
  unfold powGreen
  positivity

theorem chainGap_pos {amin amax : ℝ} (h0 : 0 < amin) (h1 : amin ≤ amax) (m : ℕ) :
    0 < chainGap amin amax m := by
  have h2 := chainFloor_pos h0 h1 m
  have h3 := greenNum_nonneg h0 h1 m
  exact lt_min (by positivity) (by positivity)

theorem greenNum_mul_gap_le {amin amax : ℝ} (h0 : 0 < amin) (h1 : amin ≤ amax) (m : ℕ) :
    greenNum amin amax m * chainGap amin amax m ≤ 1 / 2 := by
  have h3 := greenNum_nonneg h0 h1 m
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) h3).trans ?_
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem chainGap_le_floor (amin amax : ℝ) (m : ℕ) :
    chainGap amin amax m ≤ chainFloor amin amax m / 2 := min_le_right _ _

section Tower

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)

local notation "𝓜" => Matrix (Fin L.repDim) (Fin L.repDim) ℂ
local notation "𝔤" => lieTangent (carrierRange L) (isClosed_carrierRange L)
local notation "Rt" => reTraceCLM L.repDim

variable {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {bSeq : ℕ → ℝ}

/-- **The model of the chain above the exact tower from below.** -/
theorem tower_model_ge {amin amax : ℝ} (h0 : 0 < amin)
    (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    {S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))}
    (hS : ∀ j, treeLinkFinset (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) ⊆ S (j + 1))
    {r k m : ℕ} (hkm : k + m ≤ r) {κ : ℝ} (hκ : 0 ≤ κ)
    {x : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜}
    (hx : ∀ j ∈ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m, x j = 0) :
    κ * chainFloor amin amax m * fieldRoot x ^ 2 ≤
      matForm (frobBil L.repDim) (fun i j ↦ κ * towerChainMat Nc bSeq r k m i j) x x := by
  rw [sq (fieldRoot x), fieldRoot_mul_self]
  refine matForm_frob_ge (S := chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (fun v hv ↦ ?_) hx
  have h := mul_le_mul_of_nonneg_left (towerChainMat_ge h0 hb hS hkm hv) hκ
  refine (le_of_eq (mul_assoc _ _ _)).trans (h.trans (le_of_eq ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm

/-- **The model of the chain above the exact tower from above.** -/
theorem tower_model_le {amin amax : ℝ} (h0 : 0 < amin)
    (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax) (r k m : ℕ) {κ : ℝ} (hκ : 0 ≤ κ)
    (x : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → 𝓜) :
    matForm (frobBil L.repDim) (fun i j ↦ κ * towerChainMat Nc bSeq r k m i j) x x ≤
      κ * chainRow amin amax m * fieldRoot x ^ 2 := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hrow0 := (chainRow_pos h0 h01 m).le
  have hrow : ∀ i, ∑ j, |κ * towerChainMat Nc bSeq r k m i j| ≤ κ * chainRow amin amax m :=
    fun i ↦ by
      have h1 := sum_abs_towerChainMat_exp_le h0 hb r k m (le_refl (0 : ℝ))
        (by have := slopeCap_pos h0 h01; positivity) i
      simp only [zero_mul, Real.exp_zero, mul_one] at h1
      have e1 : ∑ j, |κ * towerChainMat Nc bSeq r k m i j| =
          κ * ∑ j, |towerChainMat Nc bSeq r k m i j| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg hκ]
      rw [e1]
      exact mul_le_mul_of_nonneg_left h1 hκ
  refine (le_abs_self _).trans ((abs_matForm_frob_le _ x x).trans ?_)
  refine kernel_quad_le L (fun i j ↦ abs_nonneg _) (mul_nonneg hκ hrow0) hrow (fun j ↦ ?_) x
  refine le_trans (Finset.sum_le_sum fun i _ ↦ le_of_eq ?_) (hrow j)
  rw [towerChainMat_symm (fun j ↦ h0.trans_le (hb j).1) r k m i j]

variable {amin amax : ℝ} {S : (j : ℕ) → Finset (Link4D (scaleBox4D j Nc))} {r k m : ℕ}
  {κ C b₁ a₀ ϑ δ : ℝ}
  {F : (Link4D (scaleBox4D (k + m) Nc) → Matrix (Fin L.repDim) (Fin L.repDim) ℂ) → ℝ}
  {e : Link4D (scaleBox4D (k + m) Nc) → Link4D (scaleBox4D (k + m) Nc) → ℝ}
  {V : Link4D (scaleBox4D k Nc) → carrierRange L}
  {U₀ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L}

/-- **A POINT NEAR A MINIMUM OF THE JOINT POTENTIAL OF A CHAIN.** The base point `U₀` in the sense
    of `ChainBase`, with the matrix of the exact tower at the finest level; the rates of the error
    at most `Rmax`, the rows and columns of the kernel of the finest level at most `E`, and
    `88519680 Rmax 3 ^ m + E ≤ chainGap κ`; the slope at `U₀` at most `κ t` at every link; and at
    every configuration with a free link farther than `b₀` from `U₀` the potential larger by `h₀`.
    Then within `2 greenNum t` of `U₀` there is a point near a minimum: the slope at most `√κ`, the
    second derivative between `(chainFloor - chainGap) κ` and `(chainRow + chainGap) κ`, and the
    potential larger by `h` at the configurations with a free link farther than `b` from it. -/
theorem exists_chain_nearMinimum (h0 : 0 < amin) (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    (hS : ∀ j, treeLinkFinset (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) ⊆ S (j + 1))
    (hkm : k + m ≤ r) (hκ : 0 < κ)
    (h : ChainBase L (fun j ↦ scaleBox4D j Nc) C b₁ a₀ κ (fun j ↦ bSeq (r - 1 - j)) k m
      (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) F
      (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) e V U₀ ϑ δ) {Rmax E : ℝ}
    (hR : ∀ j, secondRate C ϑ (fun j ↦ κ * bSeq (r - 1 - j)) j ≤ Rmax)
    (hE1 : ∀ i, ∑ j, lowMat (fun j ↦ scaleBox4D j Nc) k m e i j ≤ E)
    (hE2 : ∀ j, ∑ i, lowMat (fun j ↦ scaleBox4D j Nc) k m e i j ≤ E)
    (hsmall : 88519680 * Rmax * 3 ^ m + E ≤ chainGap amin amax m * κ) {t b₀ b h₀ h' : ℝ}
    (ht : 0 ≤ t)
    (hslope : ∀ y : freeDirs L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m),
      |rightDer y.1 (fun u ↦ chainPotential (fun j ↦ scaleBox4D j Nc)
          (fun j ↦ κ * bSeq (r - 1 - j)) Rt (matrixHom L) k m F (carrierMatField L V, u))
        (unitOn (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (matrixHom L) U₀)| ≤
        κ * t * ∑ j, frobNorm (y.1 j))
    (hb₀ : 0 ≤ b₀)
    (hδ : 2 * (b₀ + 2 * greenNum amin amax m * t) + 2 * greenNum amin amax m * t ≤ δ)
    (hbL : b₀ + 2 * greenNum amin amax m * t < expSurjDelta L) (hb0 : 0 ≤ b)
    (hbb : b ≤ b₀ + 2 * greenNum amin amax m * t)
    (hfar : ∀ U : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L,
      (∃ j ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
        b₀ < frobNorm ((U j).1.1 - (U₀ j).1.1)) →
      chainPotential (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) Rt (matrixHom L)
          k m F (carrierMatField L V,
            unitOn (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (matrixHom L) U₀) + h₀ ≤
        chainPotential (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) Rt (matrixHom L)
          k m F (carrierMatField L V,
            unitOn (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (matrixHom L) U))
    (h1 : h' ≤ h₀ - 2 / chainFloor amin amax m)
    (h2 : h' ≤ chainFloor amin amax m / 8 * κ * b ^ 2 - 2 / chainFloor amin amax m) :
    ∃ U₁ : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L,
      (∀ j, frobNorm ((U₁ j).1.1 - (U₀ j).1.1) ≤ 2 * greenNum amin amax m * t) ∧
      NearMinimum L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)
        (fun u ↦ chainPotential (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) Rt
          (matrixHom L) k m F (carrierMatField L V, u)) U₁ b (Real.sqrt κ)
        ((chainFloor amin amax m - chainGap amin amax m) * κ)
        ((chainRow amin amax m + chainGap amin amax m) * κ) h' := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hfl := chainFloor_pos h0 h01 m
  have hgap := chainGap_pos h0 h01 m
  have hgapf := chainGap_le_floor amin amax m
  have hgr := greenNum_nonneg h0 h01 m
  have hP : ContDiff ℝ ∞ (chainPotential (fun j ↦ scaleBox4D j Nc)
      (fun j ↦ κ * bSeq (r - 1 - j)) Rt (matrixHom L) k m F) :=
    contDiff_chainPotential _ _ Rt (unitaryHom_matrixHom L).cont k m h.smooth
  have hR0 := secondRate_nonneg_of_chainBase h
  have e1 : 2 * (greenNum amin amax m / κ) * (κ * t) = 2 * greenNum amin amax m * t :=
    quot_mul_scale hκ.ne' _ _
  have hγ : ∀ i, ∑ j, 2 / (κ * chainFloor amin amax m) *
      Real.exp (-(chainRate amin amax m * chainDist (fun j ↦ scaleBox4D j Nc) k m i j)) ≤
        greenNum amin amax m / κ := fun i ↦ by
    exact (sum_towerChain_green_le h0 h01 k m hκ i).trans (le_of_eq (quot_mul_eq _ _ _))
  have hone : ∀ i j, (1 : ℝ) ≤
      1 * Real.exp (0 * chainDist (fun j ↦ scaleBox4D j Nc) k m i j) := fun i j ↦ by
    rw [zero_mul, Real.exp_zero, mul_one]
  have hlam : κ ≤ 2 / chainFloor amin amax m *
      (κ * chainFloor amin amax m - chainGap amin amax m * κ) := by
    have k1 := mul_le_mul_of_nonneg_right hgapf hκ.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hfl]
    linarith
  have hlam0 : 0 < κ * chainFloor amin amax m - chainGap amin amax m * κ := by
    have k1 := mul_le_mul_of_nonneg_right hgapf hκ.le
    have k2 := mul_pos hκ hfl
    linarith
  have hq : Real.sqrt κ ^ 2 / (κ * chainFloor amin amax m - chainGap amin amax m * κ) ≤
      2 / chainFloor amin amax m := by
    rw [Real.sq_sqrt hκ.le, div_le_iff₀ hlam0]
    exact hlam
  obtain ⟨U₁, hU1, hU2⟩ := exists_nearMinimum L
    (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (contDiff_slice hP (carrierMatField L V))
    (towerChain_model L h0 hb hS hkm hκ) (c := κ * chainFloor amin amax m)
    (C := κ * chainRow amin amax m)
    (fun x ↦ (tower_model_ge L h0 hb hS hkm hκ.le x.2.2).trans
      (le_of_eq (kernelModel_apply L _ _ x x).symm))
    (fun x ↦ (le_of_eq (kernelModel_apply L _ _ x x)).trans
      (tower_model_le L h0 hb r k m hκ.le x.1))
    (U₀ := U₀) (γ := greenNum amin amax m / κ) (ε := chainGap amin amax m * κ) (r := κ * t)
    (δ := δ) (b₀ := b₀) (b := b) (h₀ := h₀) (η := Real.sqrt κ) (h := h')
    (div_nonneg hgr hκ.le) (mul_nonneg hκ.le ht) hγ
    ((quot_mul_gap hκ.ne' _ _).trans_le (greenNum_mul_gap_le h0 h01 m))
    (mul_nonneg hgap.le hκ.le) (by linarith) hslope (fun U hU ↦ by
      refine ⟨errKer (fun j ↦ scaleBox4D j Nc) 𝓜
        (secondRate C ϑ fun j ↦ κ * bSeq (r - 1 - j)) k m e, errKer_nonneg 𝓜 hR0 h.err_nonneg,
        fun j ↦ ?_, fun i ↦ ?_, fun z y ↦ ?_⟩
      · have k1 := sum_weight_errKer_col_le 𝓜 (N := fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl)
          hR0 hR zero_le_one (le_refl (0 : ℝ)) (by norm_num) j (e := e) (E := E)
          (ρ := fun _ ↦ 1) (fun i ↦ hone j i) (by simp only [one_mul]; exact hE2 j)
        simp only [one_mul] at k1
        exact k1.trans hsmall
      · have k1 := sum_weight_errKer_row_le 𝓜 (N := fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl)
          hR0 hR zero_le_one (le_refl (0 : ℝ)) (by norm_num) i (e := e) (E := E)
          (ρ := fun _ ↦ 1) (fun j ↦ hone i j) (by simp only [one_mul]; exact hE1 i)
        simp only [one_mul] at k1
        exact k1.trans hsmall
      · rw [rightDers_slice_two hP, kernelModel_apply]
        exact abs_second_free_of_chainBase h hU z.2.1 y.2.1)
    hb₀ (by rw [e1]; exact hδ) (by rw [e1]; exact hbL) hb0 (by rw [e1]; exact hbb) hfar
    (Real.sqrt_pos.mpr hκ) (by linarith) (by
      have k1 := mul_le_mul_of_nonneg_right hgapf hκ.le
      have k2 : chainFloor amin amax m / 8 * κ ≤
          (κ * chainFloor amin amax m - chainGap amin amax m * κ) / 4 := by linarith
      have k3 := mul_le_mul_of_nonneg_right k2 (sq_nonneg b)
      linarith)
  refine ⟨U₁, fun j ↦ (hU1 j).trans (le_of_eq e1), ?_⟩
  have e2 : κ * chainFloor amin amax m - chainGap amin amax m * κ =
      (chainFloor amin amax m - chainGap amin amax m) * κ := by ring
  have e3 : κ * chainRow amin amax m + chainGap amin amax m * κ =
      (chainRow amin amax m + chainGap amin amax m) * κ := by ring
  rw [e2, e3] at hU2
  exact hU2

/-- What a coarse link puts on the links of a chain of `m` steps, under the power weight. -/
def srcNum (m : ℕ) : ℝ := 1920 * (4 * 2 ^ m) ^ 20

/-- **THE EXACT LIFT OF ONE COARSE LINK THROUGH A CHAIN, AND ITS DIFFERENCE TO ANY FIELD NEARLY
    EXACT FOR THE MODEL, UNDER THE POWER WEIGHT OF ITS CORNER.** At every configuration within `δ`
    of the base point the direction `a` at the coarse link `ℓ₀` has an exact lift `Y` along the free
    links. For a field `Z` of the free links at most `B` times the power weight for which the model
    has the slope at most `κ T` times that weight: `Y - Z` is at most
    `2 powGreen / κ (κ T + srcNum Rmax |a| + (sizeNum Rmax + E') B)` times the weight, `E'` the
    number of the kernel of the finest level under the weight. -/
theorem exists_chain_exactLift (h0 : 0 < amin) (hb : ∀ j, amin ≤ bSeq j ∧ bSeq j ≤ amax)
    (hS : ∀ j, treeLinkFinset (Nc := scaleBox4D j Nc) (Nf := scaleBox4D (j + 1) Nc) ⊆ S (j + 1))
    (hkm : k + m ≤ r) (hκ : 0 < κ)
    (h : ChainBase L (fun j ↦ scaleBox4D j Nc) C b₁ a₀ κ (fun j ↦ bSeq (r - 1 - j)) k m
      (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) F
      (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc)) e V U₀ ϑ δ) {Rmax E E' : ℝ}
    (hR : ∀ j, secondRate C ϑ (fun j ↦ κ * bSeq (r - 1 - j)) j ≤ Rmax)
    (hE1 : ∀ i, ∑ j, lowMat (fun j ↦ scaleBox4D j Nc) k m e i j ≤ E)
    (hsmall : 88519680 * Rmax * 3 ^ m + E ≤ chainGap amin amax m * κ) (hE'0 : 0 ≤ E')
    (hE' : ∀ p i, ∑ l, lowMat (fun j ↦ scaleBox4D j Nc) k m e i l *
      chainPow (fun j ↦ scaleBox4D j Nc) k m p l ≤
        E' * chainPow (fun j ↦ scaleBox4D j Nc) k m p i)
    (hsmall' : powGreen amin amax m / κ * (sizeNum m * Rmax + E') ≤ 1 / 2)
    {U : ChainIdx (fun j ↦ scaleBox4D j Nc) k m → carrierRange L}
    (hU : ∀ j ∉ chainFrozen (fun j ↦ scaleBox4D j Nc) S k m,
      frobNorm ((U j).1.1 - (U₀ j).1.1) ≤ δ) (ℓ₀ : Link4D (scaleBox4D k Nc)) {a : 𝓜}
    (ha : a ∈ 𝔤) :
    ∃ Y : freeDirs L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m),
      (∀ x : freeDirs L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m),
        rightDers [((0 : Link4D (scaleBox4D k Nc) → 𝓜), x.1), (atLink ℓ₀ a, Y.1)]
          (chainPotential (fun j ↦ scaleBox4D j Nc) (fun j ↦ κ * bSeq (r - 1 - j)) Rt
            (matrixHom L) k m F)
          (carrierMatField L V,
            unitOn (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m) (matrixHom L) U) = 0) ∧
      ∀ (Z : freeDirs L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m)) {T B : ℝ}, 0 ≤ T →
        0 ≤ B →
        (∀ x : freeDirs L (chainFrozen (fun j ↦ scaleBox4D j Nc) S k m),
          |chainModel L (fun j ↦ scaleBox4D j Nc) κ (fun j ↦ bSeq (r - 1 - j)) k m
              (towerKernel bSeq (r - (k + m)) (scaleBox4D (k + m) Nc))
              ((0 : Link4D (scaleBox4D k Nc) → 𝓜), x.1) (atLink ℓ₀ a, Z.1)| ≤
            ∑ j, κ * T * chainPow (fun j ↦ scaleBox4D j Nc) k m
              (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j * frobNorm (x.1 j)) →
        (∀ j, frobNorm (Z.1 j) ≤ B * chainPow (fun j ↦ scaleBox4D j Nc) k m
          (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j) →
        ∀ j, frobNorm (Y.1 j - Z.1 j) ≤ 2 * (powGreen amin amax m / κ) *
          (κ * T + srcNum m * (Rmax * frobNorm a) + (sizeNum m * Rmax + E') * B) *
            chainPow (fun j ↦ scaleBox4D j Nc) k m
              (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1) j := by
  have h01 : amin ≤ amax := (hb 0).1.trans (hb 0).2
  have hfl := chainFloor_pos h0 h01 m
  have hR0 := secondRate_nonneg_of_chainBase h
  have hRm : 0 ≤ Rmax := (hR0 0).trans (hR 0)
  have hb0 : ∀ j, 0 < bSeq j := fun j ↦ h0.trans_le (hb j).1
  have hγ : ∀ i, ∑ j, 2 / (κ * chainFloor amin amax m) *
      Real.exp (-(chainRate amin amax m * chainDist (fun j ↦ scaleBox4D j Nc) k m i j)) ≤
        greenNum amin amax m / κ := fun i ↦ by
    exact (sum_towerChain_green_le h0 h01 k m hκ i).trans (le_of_eq (quot_mul_eq _ _ _))
  have hrow : ∀ i, ∑ j, errKer (fun j ↦ scaleBox4D j Nc) 𝓜
      (secondRate C ϑ fun j ↦ κ * bSeq (r - 1 - j)) k m e i j ≤ chainGap amin amax m * κ :=
    fun i ↦ by
      have k1 := sum_weight_errKer_row_le 𝓜 (N := fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl)
        hR0 hR zero_le_one (le_refl (0 : ℝ)) (by norm_num) i (e := e) (E := E)
        (ρ := fun _ ↦ 1) (fun j ↦ by rw [zero_mul, Real.exp_zero, mul_one])
        (by simp only [one_mul]; exact hE1 i)
      simp only [one_mul] at k1
      exact k1.trans hsmall
  obtain ⟨Y, hY1, hY2⟩ := exists_exactLift_of_chainBase h
    (fun i j ↦ congrArg (κ * ·) (towerChainMat_symm hb0 r k m i j))
    (towerChain_model L h0 hb hS hkm hκ) hU hγ
    ((quot_mul_gap hκ.ne' _ _).trans_le (greenNum_mul_gap_le h0 h01 m)) hrow (X := atLink ℓ₀ a)
    (fun ℓ ↦ atLink_mem ℓ₀ ha ℓ)
  refine ⟨Y, hY1, fun Z T B hT hB ht hZ j ↦ ?_⟩
  have hσ := chainPow_pos (fun j ↦ scaleBox4D j Nc) k m
    (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1)
  have ha0 := frobNorm_nonneg a
  have hsn : 0 ≤ srcNum m := by
    unfold srcNum
    positivity
  have hzn := (sizeNum_pos m).le
  refine lift_sub_le_weight (γ := powGreen amin amax m / κ) (ε := sizeNum m * Rmax + E')
    (T := κ * T + srcNum m * (Rmax * frobNorm a)) (B := B)
    (fun i j ↦ by positivity) (errKer_nonneg 𝓜 hR0 h.err_nonneg) hσ (by positivity) hB
    (by positivity) hsmall' (fun j ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) hZ
    (hY2 Z _ (fun j ↦ mul_nonneg (mul_nonneg hκ.le hT) (hσ j).le) ht) j
  · refine (sum_exp_mul_chainPow_le (fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl) k m
      (topCorner (fun j ↦ scaleBox4D j Nc) k m ℓ₀.1)
      (A := 2 / (κ * chainFloor amin amax m)) (by positivity) (chainRate_pos h0 h01 m)
      (chainRate_le_one h0 h01 m) j).trans (le_of_eq ?_)
    exact congrArg (· * _) (quot_mul_eq _ _ _)
  · exact sum_errKer_mul_chainPow_le (fun j ↦ scaleBox4D j Nc) (fun _ _ ↦ rfl) k m _ hR0 hR i
      (hE' _ i)
  · have k1 := srcOf_single_le_chainPow (fun j ↦ scaleBox4D j Nc) (M := 𝓜) (fun _ _ ↦ rfl) k m
      ℓ₀ (q := fun ℓ ↦ secondRate C ϑ (fun j ↦ κ * bSeq (r - 1 - j)) k * ‖atLink ℓ₀ a ℓ‖)
      (r := Rmax * frobNorm a) (by positivity)
      (fun ℓ hℓ ↦ by simp only [atLink_ne hℓ, norm_zero, mul_zero]) (by
        simp only [atLink_same, ringNorm_eq_frobNorm]
        exact mul_le_mul_of_nonneg_right (hR k) ha0) i
    refine (add_le_add le_rfl k1).trans (le_of_eq ?_)
    unfold srcNum
    ring

end Tower

end

end Aperanton.NearlyCriticalPointAndExactLiftsOfTheJointPotentialOfAChainOfBlockSteps4D
