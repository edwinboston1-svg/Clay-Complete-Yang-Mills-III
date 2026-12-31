/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D
/-!
# The third order of a level in the tree form of the distances, along lifts with gauge functions

Namespace
`Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`BoundTwo`, `BoundThree`, `GaugeFun`, `GroupField` (root 2688): the local bounds of the derivatives
of a gauge function at one link; `distPow`, `powNorm`, `powExpConst`, `farConst`,
`abs_rightDers_three_le_contract_near` (roots 2771, 2776, 2780): the power weight of a distance, the
third derivative along three lifts through the curls, the constants of the tails; `FieldSizes`
(root 2775): the curl, current and link norms of a real lift.

## What it proves

1. `pairPow s x y`: the power `-s` of one plus the distance of two sites. `treeW s x y z`: THE TREE
   FORM OF THREE PLACES, the sum over the three trees on them of the products of the two weights
   along the edges. `treeW_le_prod`: at the power `2 s` it is at most three times the product of two
   weights at the power `s`. `star_le_treeW`: the three weights from a fourth site have a product at
   most `4 ^ s` times the tree form times their sum. `sum_pair_conv_le`, `sum_star_conv_le`,
   `sum_tree_conv_le`: THE TREE FORM IS KEPT BY THE SUM WITH THREE POWER WEIGHTS, with the number
   `treeConv s` free of the box.
2. `sum_star_tails_le`, `sum_star_tails_far`, `sum_tree_tails_far`: three exponential tails at the
   scale `2 ^ m`, summed against the tree form of the fine places, are at most
   `farConst (1 + m) ^ 40 (1 / 2) ^ m` times the tree form `treeD` of the three coarse distances,
   when one of them is large against `m`.
3. `GaugedLift m A S G γ p v χ`: A REAL LIFT WITH A GAUGE FUNCTION at the scale `2 ^ m` around the
   place `p`: the curl, current and link norms of `v`, the tails of `v` and of `v + grad χ`, the
   square norm of `χ`. `powNorm_two_le_of_tail`: that norm from a tail.
4. `abs_rightDers_three_gauged_near`, `abs_rightDers_three_gauged_le`: THE THIRD DERIVATIVE OF A
   GAUGE FUNCTION ALONG THREE LIFTS `v + grad χ` AT A FIELD NEAR THE UNIT: the pure gauge parts
   change the lower orders alone, so the main term reads the curls of `v` and falls like
   `2 ^ (-m)`.
   `abs_rightDers_three_sub_le`: what a change of the three directions under the power weight
   changes.
5. `abs_rightDers_three_tree_le`: ONE GROUP OF `m` STEPS CARRIES THE LOCAL BOUND OF THE THIRD ORDER
   IN THE TREE FORM: with the bounds `B₂` and `B₃ treeW 20` of a level at a field within
   `treeRadius` of the unit, along three directions within `η` of the lifts,

       |∂³F| ≤ ((treeFactor m + treeErr η m) B₃ + treeLow m B₂) treeD (D₁₂, D₁₃, D₂₃),

   `D` the coarse distances. `exists_treeFactor_le`: `treeFactor A (s₀ (1 + 24 m)) γ m` is at most
   any `ε > 0` from some `m` on, for the tails of lifts that grow linearly with `m`.

## The row

Root 2780 holds this step with the weight of the largest distance of the three places in the place
of the tree form, along the lifts in the gauge of the chain of potentials. Summed over one of the
three places the weight of the largest distance loses four powers of the distance of the other two;
the tree form keeps its power (`sum_pairPow_le`, `sum_pair_conv_le`), and this is what the second
derivative along a path and the third derivative of the free energy of a chain read at every level
(roots 2759, 2794). `GaugedLift` holds a smooth lift plus the gradient of a gauge function: the
exact lifts of a chain in the gauge in which they vanish on the trees of the blocks.

## The constants at the values the hypotheses force

At `amin = 1 / 2`, `amax = 2` (`pv_const.cjs` beside the module's text in the working folder), with
`A = liftAmp = 8.9 · 10 ^ 14`, `γ = liftRate = 1.4 · 10 ^ (-12)`, `S = √chainConst (1 + 24 m)`:
`treeFactor` is at most `1 / 8` from `m = 3765` on (root 2780: `1 / 4` from `m = 3713` on). At that
`m`, for a cubic box (`Λ = 1`): `treeRadius = 10 ^ (-6851)`, `treeLow = 10 ^ 17910`, and
`treeErr` is at most `1 / 8` for `η` at most `10 ^ (-48161)`. AGAINST THE QUANTITY THEY ARE USED
WITH: the sum `treeFactor + treeErr` at most `1 / 4` multiplies the bound `B₃` of the level below,
in units of the sharpness, and `treeLow B₂` is the additive part of the next one. The numbers hold
neither the box nor the level nor the sharpness.

## The controls

`B₂ = 0` and `η = 0`: the bound is `treeFactor B₃`, the contraction alone. Three equal places:
`treeD = 3`, the form at one link. `χ = 0`: the lifts of root 2780. Three places on a line at the
distances `D, D, 2 D`: the tree form is of the order `D ^ (-40)`, the product of the two short
edges, where the weight of the largest distance is `(2 D) ^ (-20)`.

## The field it works towards

The member `three` of the class of a level (`LevelBounds`, root 2727; the plan page of the wall,
section 24.83) at every level, with constants free of the level: the chart modulus of the weight of
every level (the ingredient (iii-a) of root 845) through `su2_chartModulusOfLevelWeights` (root
2727), for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`pairPow`; `pairPow_pos`; `pairPow_le_one`; `pairPow_symm`; `distPow_sub_eq`; `pairPow_mul_le`;
`pairPow_two_mul`; `treeW`; `treeW_pos`; `treeW_swap`; `treeW_rotate`; `treeW_le_prod`;
`sum_pairPow_le`; `sum_pair_conv_le`; `star_le_treeW`; `treeConv`; `treeConv_pos`;
`sum_star_conv_le`; `sum_tree_conv_le`; `sum_star_tails_le`; `sum_star_tails_far`; `treeD`;
`sum_tree_tails_far`; `GaugedLift`; `liftDir`; `liftDir_eq`; `fieldSizes_smul_vec`;
`gaugedLift_sum_le`; `gaugedLift_gauge_le`; `gaugedLift_whole_le`; `powNorm_two_le_of_tail`;
`boundTwo_of_weight_le`; `boundThree_of_weight_le`; `abs_rightDers_three_le_treeSum`;
`abs_rightDers_three_le_pow`; `rightDers_sub_slot`; `abs_rightDers_three_sub_le`;
`treeLowNumber`; `treeRadius`; `treeFactor`; `treeLow`; `wholeNum`; `treeErr`; `treeRadius_pos`;
`treeD_pos`; `treeLowNumber_nonneg`; `wholeNum_nonneg`; `one_le_pow_mul_treeD`;
`near_number_le`; `exp_tail_le_pairPow`; `treeW_le_treeD`; `abs_rightDers_three_gauged_near`;
`abs_rightDers_three_gauged_le`; `abs_rightDers_three_tree_le`; `farConst_eq`;
`exists_treeFactor_le`.

## The domain of the statements

Every box with `2 ^ m n₀ ≤ N ≤ Λ 2 ^ m n₀`, `1 ≤ n₀`, `12 ≤ m`; a gauge function of matrix link
fields, the group fields and directions of root 2688; the directions of the lifts in a finite
dimensional inner product space carried into the matrices by an isometry.
-/

set_option autoImplicit false

namespace Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate MvPolynomial
open scoped RealInnerProductSpace ENNReal
open Aperanton.LatticeGaugeModel4D
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
open Aperanton.ThirdAndFourthDerivativeOfAGaugeInvariantFunctionAlongSmoothLinkFields4D
open Aperanton.ThirdDerivativeAlongLinkFieldsFromTheirCurlsCurrentsAndSquareNorms4D
open Aperanton.ThirdDerivativeAlongLinkFieldsAtAFieldNearTheUnitInTheLargestDistanceAlone4D
open Aperanton.ThirdDerivativeAlongTheLiftsOfThreeCoarseLinksInTheWeightsOfTheirDistances4D

noncomputable section

open scoped ContDiff
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
  (siteInfDist siteInfDist_self siteInfDist_symm siteInfDist_triangle)
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D (latticeGrad4D)
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
  (linkNormSq)
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
  (coarseCurlForm)
open Aperanton.SquaredNormOfTheMaxwellCurrentIsTheSumOfTheSquaredDifferencesOfItsCurls4D
  (maxwellCur)
open Aperanton.GaugeNullFormOnLinkFieldsHasNoMassTerm4D (centredNorm)
open Aperanton.MomentsOfTheHessianKernelFromItsDecayAndTheQuadraticClauseInClosedForm4D
  (centredNorm_nonneg)
open Aperanton.WilsonsWeightHasTheLocalBoundsOfALevelAtTheSharpnessOfItsCoupling4D
  (siteInfDist_eq_zero_sub)
open Aperanton.IdentityOfAGaugeInvariantFunctionAtEveryOrderOfItsDerivativesAlongRightMoves4D
open Aperanton.DerivativesOfAGaugeInvariantFunctionAtOneLinkReadTheIncrementsOfTheDirections4D
open Aperanton.ThirdAndFourthDerivativeOfAGaugeInvariantFunctionAlongSmoothLinkFields4D
open Aperanton.ThirdDerivativeAlongLinkFieldsFromTheirCurlsCurrentsAndSquareNorms4D (FieldSizes)

/-! ## Section 1. The powers of the distance of two sites and their tree form -/

section Weights

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The power `- s` of one plus the distance of two sites. -/
def pairPow (s : ℕ) (x y : Site4D N) : ℝ := ((1 + (siteInfDist x y : ℝ)) ^ s)⁻¹

omit [∀ μ, NeZero (N μ)] in
theorem pairPow_pos (s : ℕ) (x y : Site4D N) : 0 < pairPow s x y := by
  unfold pairPow
  positivity

omit [∀ μ, NeZero (N μ)] in
theorem pairPow_le_one (s : ℕ) (x y : Site4D N) : pairPow s x y ≤ 1 := by
  unfold pairPow
  refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
  have h : (0 : ℝ) ≤ siteInfDist x y := Nat.cast_nonneg _
  linarith

omit [∀ μ, NeZero (N μ)] in
theorem pairPow_symm (s : ℕ) (x y : Site4D N) : pairPow s x y = pairPow s y x := by
  unfold pairPow
  rw [siteInfDist_symm]

omit [∀ μ, NeZero (N μ)] in
theorem distPow_sub_eq (s : ℕ) (x y : Site4D N) : distPow s (y - x) = pairPow s x y := by
  unfold distPow pairPow
  rw [← siteInfDist_eq_zero_sub]

/-- The powers are submultiplicative along a path of two steps. -/
theorem pairPow_mul_le (s : ℕ) (x y z : Site4D N) :
    pairPow s x y * pairPow s y z ≤ pairPow s x z := by
  unfold pairPow
  have h1 : (siteInfDist x z : ℝ) ≤ siteInfDist x y + siteInfDist y z := by
    exact_mod_cast siteInfDist_triangle x y z
  have h2 : (0 : ℝ) ≤ siteInfDist x y := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ siteInfDist y z := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ siteInfDist x z := Nat.cast_nonneg _
  rw [← mul_inv, ← mul_pow]
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ s)
  nlinarith [mul_nonneg h2 h3]

omit [∀ μ, NeZero (N μ)] in
theorem pairPow_two_mul (s : ℕ) (x y : Site4D N) :
    pairPow (2 * s) x y = pairPow s x y * pairPow s x y := by
  unfold pairPow
  rw [← mul_inv, ← pow_add, two_mul]

/-- **THE TREE FORM OF THE WEIGHT OF THREE SITES**: the sum over the three trees that join them of
    the products of the two weights of the tree. -/
def treeW (s : ℕ) (x y z : Site4D N) : ℝ :=
  pairPow s x y * pairPow s x z + pairPow s x y * pairPow s y z + pairPow s x z * pairPow s y z

omit [∀ μ, NeZero (N μ)] in
theorem treeW_pos (s : ℕ) (x y z : Site4D N) : 0 < treeW s x y z := by
  have h1 := pairPow_pos s x y
  have h2 := pairPow_pos s x z
  have h3 := pairPow_pos s y z
  unfold treeW
  positivity

omit [∀ μ, NeZero (N μ)] in
theorem treeW_swap (s : ℕ) (x y z : Site4D N) : treeW s x y z = treeW s x z y := by
  unfold treeW
  rw [pairPow_symm s y z]
  ring

omit [∀ μ, NeZero (N μ)] in
theorem treeW_rotate (s : ℕ) (x y z : Site4D N) : treeW s x y z = treeW s y z x := by
  unfold treeW
  rw [pairPow_symm s y x, pairPow_symm s z x]
  ring

/-- **THE TREE FORM OF THE POWER `2 s` IS AT MOST THREE TIMES THE PRODUCT OF THE TWO WEIGHTS OF THE
    POWER `s` AT ANY OF THE THREE SITES.** -/
theorem treeW_le_prod (s : ℕ) (x y z : Site4D N) :
    treeW (2 * s) x y z ≤ 3 * (pairPow s x y * pairPow s x z) := by
  have a0 := (pairPow_pos s x y).le
  have b0 := (pairPow_pos s x z).le
  have c0 := (pairPow_pos s y z).le
  have a1 := pairPow_le_one s x y
  have b1 := pairPow_le_one s x z
  have k1 : pairPow s x y * pairPow s y z ≤ pairPow s x z := pairPow_mul_le s x y z
  have k2 : pairPow s x z * pairPow s y z ≤ pairPow s x y := by
    rw [pairPow_symm s y z]
    exact pairPow_mul_le s x z y
  unfold treeW
  rw [pairPow_two_mul, pairPow_two_mul, pairPow_two_mul]
  have t1 : pairPow s x y * pairPow s x y * (pairPow s x z * pairPow s x z) ≤
      pairPow s x y * pairPow s x z := by
    have h1 : pairPow s x y * pairPow s x z ≤ 1 :=
      (mul_le_mul a1 b1 b0 zero_le_one).trans (le_of_eq (one_mul 1))
    calc pairPow s x y * pairPow s x y * (pairPow s x z * pairPow s x z)
        = pairPow s x y * pairPow s x z * (pairPow s x y * pairPow s x z) := by ring
      _ ≤ pairPow s x y * pairPow s x z * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg a0 b0)
      _ = pairPow s x y * pairPow s x z := mul_one _
  have t2 : pairPow s x y * pairPow s x y * (pairPow s y z * pairPow s y z) ≤
      pairPow s x y * pairPow s x z := by
    have h1 : pairPow s y z * (pairPow s x y * pairPow s y z) ≤ 1 * pairPow s x z :=
      mul_le_mul (pairPow_le_one s y z) k1 (mul_nonneg a0 c0) zero_le_one
    calc pairPow s x y * pairPow s x y * (pairPow s y z * pairPow s y z)
        = pairPow s x y * (pairPow s y z * (pairPow s x y * pairPow s y z)) := by ring
      _ ≤ pairPow s x y * (1 * pairPow s x z) := mul_le_mul_of_nonneg_left h1 a0
      _ = pairPow s x y * pairPow s x z := by rw [one_mul]
  have t3 : pairPow s x z * pairPow s x z * (pairPow s y z * pairPow s y z) ≤
      pairPow s x y * pairPow s x z := by
    have h1 : pairPow s y z * (pairPow s x z * pairPow s y z) ≤ 1 * pairPow s x y :=
      mul_le_mul (pairPow_le_one s y z) k2 (mul_nonneg b0 c0) zero_le_one
    calc pairPow s x z * pairPow s x z * (pairPow s y z * pairPow s y z)
        = pairPow s x z * (pairPow s y z * (pairPow s x z * pairPow s y z)) := by ring
      _ ≤ pairPow s x z * (1 * pairPow s x y) := mul_le_mul_of_nonneg_left h1 b0
      _ = pairPow s x y * pairPow s x z := by rw [one_mul, mul_comm]
  linarith

/-- The sum of the weights over the links of the lattice. -/
theorem sum_pairPow_le {s : ℕ} (hs : 6 ≤ s) (x : Site4D N) :
    ∑ e : Link4D N, pairPow s e.1 x ≤ 128 := by
  have h1 : ∑ y : Site4D N, pairPow s y x ≤ 32 := by
    have h2 : ∑ y : Site4D N, pairPow s y x = ∑ z : Site4D N, distPow s z := by
      refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_
      exact (distPow_sub_eq s y x).symm
    rw [h2]
    exact sum_distPow_le hs
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  push_cast
  linarith

/-- **TWO WEIGHTS SUMMED OVER A LINK BETWEEN TWO SITES GIVE THE WEIGHT OF THE TWO SITES.** -/
theorem sum_pair_conv_le {s : ℕ} (hs : 6 ≤ s) (x y : Site4D N) :
    ∑ e : Link4D N, pairPow s e.1 x * pairPow s e.1 y ≤ 2 ^ s * 256 * pairPow s x y := by
  have key : ∀ e : Link4D N, pairPow s e.1 x * pairPow s e.1 y ≤
      2 ^ s * pairPow s x y * (pairPow s e.1 x + pairPow s e.1 y) := fun e ↦ by
    have hx0 : (0 : ℝ) ≤ siteInfDist e.1 x := Nat.cast_nonneg _
    have hy0 : (0 : ℝ) ≤ siteInfDist e.1 y := Nat.cast_nonneg _
    have hd0 : (0 : ℝ) ≤ siteInfDist x y := Nat.cast_nonneg _
    have htri : (siteInfDist x y : ℝ) ≤ siteInfDist e.1 x + siteInfDist e.1 y := by
      have h := siteInfDist_triangle x e.1 y
      rw [siteInfDist_symm x e.1] at h
      exact_mod_cast h
    have px := (pairPow_pos s e.1 x).le
    have py := (pairPow_pos s e.1 y).le
    have pd := (pairPow_pos s x y).le
    -- the farther of the two weights
    have far : ∀ a d : ℝ, 0 ≤ a → 0 ≤ d → d ≤ 2 * a →
        ((1 + a) ^ s)⁻¹ ≤ 2 ^ s * ((1 + d) ^ s)⁻¹ := fun a d ha hd h ↦ by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
        one_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) s
    rcases le_total (siteInfDist e.1 x : ℝ) (siteInfDist e.1 y) with h | h
    · have h1 : pairPow s e.1 y ≤ 2 ^ s * pairPow s x y := far _ _ hy0 hd0 (by linarith)
      calc pairPow s e.1 x * pairPow s e.1 y ≤ pairPow s e.1 x * (2 ^ s * pairPow s x y) :=
            mul_le_mul_of_nonneg_left h1 px
        _ ≤ 2 ^ s * pairPow s x y * (pairPow s e.1 x + pairPow s e.1 y) := by
            have := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ s) pd) py
            linarith
    · have h1 : pairPow s e.1 x ≤ 2 ^ s * pairPow s x y := far _ _ hx0 hd0 (by linarith)
      calc pairPow s e.1 x * pairPow s e.1 y ≤ 2 ^ s * pairPow s x y * pairPow s e.1 y :=
            mul_le_mul_of_nonneg_right h1 py
        _ ≤ 2 ^ s * pairPow s x y * (pairPow s e.1 x + pairPow s e.1 y) := by
            have := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ s) pd) px
            linarith
  refine (Finset.sum_le_sum fun e _ ↦ key e).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 := sum_pairPow_le hs x
  have h2 := sum_pairPow_le hs y
  have h3 : (0 : ℝ) ≤ 2 ^ s * pairPow s x y :=
    mul_nonneg (by positivity) (pairPow_pos s x y).le
  calc 2 ^ s * pairPow s x y * (∑ e : Link4D N, pairPow s e.1 x + ∑ e : Link4D N, pairPow s e.1 y)
      ≤ 2 ^ s * pairPow s x y * 256 := mul_le_mul_of_nonneg_left (by linarith) h3
    _ = 2 ^ s * 256 * pairPow s x y := by ring

/-- **THREE WEIGHTS AT ONE SITE AGAINST THE TREE FORM OF THE OTHER THREE.** -/
theorem star_le_treeW (s : ℕ) (u x y z : Site4D N) :
    pairPow s u x * (pairPow s u y * pairPow s u z) ≤
      (2 ^ s) ^ 2 * treeW s x y z * (pairPow s u x + pairPow s u y + pairPow s u z) := by
  have hx0 : (0 : ℝ) ≤ siteInfDist u x := Nat.cast_nonneg _
  have hy0 : (0 : ℝ) ≤ siteInfDist u y := Nat.cast_nonneg _
  have hz0 : (0 : ℝ) ≤ siteInfDist u z := Nat.cast_nonneg _
  have htri : ∀ a b : Site4D N, (siteInfDist a b : ℝ) ≤ siteInfDist u a + siteInfDist u b :=
    fun a b ↦ by
      have h := siteInfDist_triangle a u b
      rw [siteInfDist_symm a u] at h
      exact_mod_cast h
  have px := (pairPow_pos s u x).le
  have py := (pairPow_pos s u y).le
  have pz := (pairPow_pos s u z).le
  have pxy := (pairPow_pos s x y).le
  have pxz := (pairPow_pos s x z).le
  have pyz := (pairPow_pos s y z).le
  have h2s : (0 : ℝ) ≤ 2 ^ s := by positivity
  -- a site farther from `u` than another one
  have far : ∀ a b : Site4D N, (siteInfDist u a : ℝ) ≤ siteInfDist u b →
      pairPow s u b ≤ 2 ^ s * pairPow s a b := fun a b h ↦ by
    have hb0 : (0 : ℝ) ≤ siteInfDist u b := Nat.cast_nonneg _
    have hd0 : (0 : ℝ) ≤ siteInfDist a b := Nat.cast_nonneg _
    have h1 := htri a b
    unfold pairPow
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) s
  -- the two weights at the farther sites, for one nearest site
  have two : ∀ a b c : Site4D N, (siteInfDist u a : ℝ) ≤ siteInfDist u b →
      (siteInfDist u a : ℝ) ≤ siteInfDist u c →
      pairPow s u b * pairPow s u c ≤ (2 ^ s) ^ 2 * (pairPow s a b * pairPow s a c) :=
    fun a b c hb hc ↦ by
      refine (mul_le_mul (far a b hb) (far a c hc) (pairPow_pos s u c).le
        (mul_nonneg h2s (pairPow_pos s a b).le)).trans (le_of_eq ?_)
      ring
  have hsum : ∀ T : ℝ, 0 ≤ T → ∀ p, 0 ≤ p → p ≤ pairPow s u x + pairPow s u y + pairPow s u z →
      (2 ^ s) ^ 2 * T ≤ (2 ^ s) ^ 2 * treeW s x y z →
      p * ((2 ^ s) ^ 2 * T) ≤
        (2 ^ s) ^ 2 * treeW s x y z * (pairPow s u x + pairPow s u y + pairPow s u z) :=
    fun T hT p hp h1 h2 ↦ by
      rw [mul_comm ((2 ^ s) ^ 2 * treeW s x y z)]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hq : (0 : ℝ) ≤ (2 ^ s) ^ 2 := by positivity
  have ht := (treeW_pos s x y z).le
  rcases le_total (siteInfDist u x : ℝ) (siteInfDist u y) with h1 | h1
  · rcases le_total (siteInfDist u x : ℝ) (siteInfDist u z) with h2 | h2
    · refine (mul_le_mul_of_nonneg_left (two x y z h1 h2) px).trans
        (hsum _ (by positivity) _ px (by linarith) (mul_le_mul_of_nonneg_left ?_ hq))
      unfold treeW
      have := mul_nonneg pxy pyz
      have := mul_nonneg pxz pyz
      linarith
    · have e : pairPow s u x * (pairPow s u y * pairPow s u z) =
          pairPow s u z * (pairPow s u x * pairPow s u y) := by ring
      rw [e]
      refine (mul_le_mul_of_nonneg_left (two z x y h2 (h2.trans h1)) pz).trans
        (hsum _ (by have := pairPow_pos s z x; have := pairPow_pos s z y; positivity) _ pz
          (by linarith) (mul_le_mul_of_nonneg_left ?_ hq))
      unfold treeW
      rw [pairPow_symm s z x, pairPow_symm s z y]
      have := mul_nonneg pxy pyz
      have := mul_nonneg pxy pxz
      linarith
  · rcases le_total (siteInfDist u y : ℝ) (siteInfDist u z) with h2 | h2
    · have e : pairPow s u x * (pairPow s u y * pairPow s u z) =
          pairPow s u y * (pairPow s u x * pairPow s u z) := by ring
      rw [e]
      refine (mul_le_mul_of_nonneg_left (two y x z h1 h2) py).trans
        (hsum _ (by have := pairPow_pos s y x; positivity) _ py (by linarith)
          (mul_le_mul_of_nonneg_left ?_ hq))
      unfold treeW
      rw [pairPow_symm s y x]
      have := mul_nonneg pxz pyz
      have := mul_nonneg pxy pxz
      linarith
    · have e : pairPow s u x * (pairPow s u y * pairPow s u z) =
          pairPow s u z * (pairPow s u x * pairPow s u y) := by ring
      rw [e]
      refine (mul_le_mul_of_nonneg_left (two z x y (h2.trans h1) h2) pz).trans
        (hsum _ (by have := pairPow_pos s z x; have := pairPow_pos s z y; positivity) _ pz
          (by linarith) (mul_le_mul_of_nonneg_left ?_ hq))
      unfold treeW
      rw [pairPow_symm s z x, pairPow_symm s z y]
      have := mul_nonneg pxy pyz
      have := mul_nonneg pxy pxz
      linarith

/-- The number of the sum of the tree form against three weights. -/
def treeConv (s : ℕ) : ℝ := 3 * ((2 ^ s * 256) ^ 2 * ((2 ^ s) ^ 2 * 384))

theorem treeConv_pos (s : ℕ) : 0 < treeConv s := by
  unfold treeConv
  positivity

/-- **THE STAR OF ONE TREE**: the product of the two weights at the first link, summed against
    three weights. -/
theorem sum_star_conv_le {s : ℕ} (hs : 6 ≤ s) (x y z : Site4D N) :
    ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow s e₀.1 e.1 * pairPow s e₀.1 e'.1 *
          (pairPow s e₀.1 x * (pairPow s e.1 y * pairPow s e'.1 z)) ≤
      (2 ^ s * 256) ^ 2 * ((2 ^ s) ^ 2 * 384) * treeW s x y z := by
  have hC : (0 : ℝ) ≤ 2 ^ s * 256 := by positivity
  have inner : ∀ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
      pairPow s e₀.1 e.1 * pairPow s e₀.1 e'.1 *
        (pairPow s e₀.1 x * (pairPow s e.1 y * pairPow s e'.1 z)) ≤
      (2 ^ s * 256) ^ 2 * (pairPow s e₀.1 x * (pairPow s e₀.1 y * pairPow s e₀.1 z)) := fun e₀ ↦ by
    have e1 : ∑ e : Link4D N, ∑ e' : Link4D N, pairPow s e₀.1 e.1 * pairPow s e₀.1 e'.1 *
        (pairPow s e₀.1 x * (pairPow s e.1 y * pairPow s e'.1 z)) =
        pairPow s e₀.1 x * ((∑ e : Link4D N, pairPow s e.1 e₀.1 * pairPow s e.1 y) *
          ∑ e' : Link4D N, pairPow s e'.1 e₀.1 * pairPow s e'.1 z) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      rw [pairPow_symm s e₀.1 e.1, pairPow_symm s e₀.1 e'.1]
      ring
    rw [e1]
    have k1 := sum_pair_conv_le hs e₀.1 y
    have k2 := sum_pair_conv_le hs e₀.1 z
    have k3 : 0 ≤ ∑ e' : Link4D N, pairPow s e'.1 e₀.1 * pairPow s e'.1 z :=
      Finset.sum_nonneg fun e' _ ↦ mul_nonneg (pairPow_pos s _ _).le (pairPow_pos s _ _).le
    refine (mul_le_mul_of_nonneg_left (mul_le_mul k1 k2 k3
      (mul_nonneg hC (pairPow_pos s _ _).le)) (pairPow_pos s _ _).le).trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum fun e₀ _ ↦ inner e₀).trans ?_
  rw [← Finset.mul_sum]
  have h1 : ∑ e₀ : Link4D N, pairPow s e₀.1 x * (pairPow s e₀.1 y * pairPow s e₀.1 z) ≤
      (2 ^ s) ^ 2 * treeW s x y z * 384 := by
    refine (Finset.sum_le_sum fun e₀ _ ↦ star_le_treeW s e₀.1 x y z).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have k1 := sum_pairPow_le hs x
    have k2 := sum_pairPow_le hs y
    have k3 := sum_pairPow_le hs z
    exact mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg (by positivity) (treeW_pos s x y z).le)
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  ring

/-- **THE TREE FORM SUMMED AGAINST THREE WEIGHTS KEEPS THE TREE FORM.** -/
theorem sum_tree_conv_le {s : ℕ} (hs : 6 ≤ s) (x y z : Site4D N) :
    ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N, treeW s e₀.1 e.1 e'.1 *
        (pairPow s e₀.1 x * (pairPow s e.1 y * pairPow s e'.1 z)) ≤ treeConv s * treeW s x y z := by
  have h1 := sum_star_conv_le hs x y z
  have h2 := sum_star_conv_le hs y x z
  have h3 := sum_star_conv_le hs z x y
  have e2 : treeW s y x z = treeW s x y z := by rw [treeW_swap, ← treeW_rotate]
  have e3 : treeW s z x y = treeW s x y z := (treeW_rotate s x y z).trans (treeW_rotate s y z x)
    |>.symm
  rw [e2] at h2
  rw [e3] at h3
  -- the three trees
  have s2 : ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
      pairPow s e₀.1 e.1 * pairPow s e.1 e'.1 *
        (pairPow s e₀.1 x * (pairPow s e.1 y * pairPow s e'.1 z)) =
      ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow s e₀.1 e.1 * pairPow s e₀.1 e'.1 *
          (pairPow s e₀.1 y * (pairPow s e.1 x * pairPow s e'.1 z)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e₀ _ ↦
      Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [pairPow_symm s e₀.1 e.1]
    ring
  have s3 : ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
      pairPow s e₀.1 e'.1 * pairPow s e.1 e'.1 *
        (pairPow s e₀.1 x * (pairPow s e.1 y * pairPow s e'.1 z)) =
      ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow s e₀.1 e.1 * pairPow s e₀.1 e'.1 *
          (pairPow s e₀.1 z * (pairPow s e.1 x * pairPow s e'.1 y)) := by
    have c1 : ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow s e₀.1 e'.1 * pairPow s e.1 e'.1 *
          (pairPow s e₀.1 x * (pairPow s e.1 y * pairPow s e'.1 z)) =
        ∑ e₀ : Link4D N, ∑ e' : Link4D N, ∑ e : Link4D N,
          pairPow s e₀.1 e'.1 * pairPow s e.1 e'.1 *
            (pairPow s e₀.1 x * (pairPow s e.1 y * pairPow s e'.1 z)) :=
      Finset.sum_congr rfl fun e₀ _ ↦ Finset.sum_comm
    rw [c1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ ↦ Finset.sum_congr rfl fun e₀ _ ↦
      Finset.sum_congr rfl fun e _ ↦ ?_
    rw [pairPow_symm s e₀.1 e'.1, pairPow_symm s e.1 e'.1]
    ring
  have hsplit : ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N, treeW s e₀.1 e.1 e'.1 *
      (pairPow s e₀.1 x * (pairPow s e.1 y * pairPow s e'.1 z)) =
      ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow s e₀.1 e.1 * pairPow s e₀.1 e'.1 *
          (pairPow s e₀.1 x * (pairPow s e.1 y * pairPow s e'.1 z)) +
      ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow s e₀.1 e.1 * pairPow s e.1 e'.1 *
          (pairPow s e₀.1 x * (pairPow s e.1 y * pairPow s e'.1 z)) +
      ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow s e₀.1 e'.1 * pairPow s e.1 e'.1 *
          (pairPow s e₀.1 x * (pairPow s e.1 y * pairPow s e'.1 z)) := by
    simp only [treeW, add_mul, Finset.sum_add_distrib]
  rw [hsplit, s2, s3]
  unfold treeConv
  linarith

end Weights

/-! ## Section 2. The tree form summed against three exponential tails -/

section Tails

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **ONE TREE SUMMED AGAINST THREE EXPONENTIAL TAILS**, with the weights of the distances of the
    three places in units of `L`. FROM three fields `f_i` at most `T_i exp (- 4 γ |ℓ - p_i| / L)`;
    numbers `Q₁`, `Q₂` that bound the two pairs as in `tailPair_le` or `tailPair_le_far`. -/
theorem sum_star_tails_le {s : ℕ} {γ L : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hL : 1 ≤ L)
    {p₁ p₂ p₃ : Site4D N} {f₁ f₂ f₃ : Link4D N → ℝ} (f₁0 : ∀ e, 0 ≤ f₁ e) (f₂0 : ∀ e, 0 ≤ f₂ e)
    {T₁ T₂ T₃ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hT₃ : 0 ≤ T₃)
    (h₁ : ∀ e, f₁ e ≤ T₁ * Real.exp (-(4 * γ * ((siteInfDist e.1 p₁ : ℝ) / L))))
    (h₂ : ∀ e, f₂ e ≤ T₂ * Real.exp (-(4 * γ * ((siteInfDist e.1 p₂ : ℝ) / L))))
    (h₃ : ∀ e, f₃ e ≤ T₃ * Real.exp (-(4 * γ * ((siteInfDist e.1 p₃ : ℝ) / L))))
    {D₁ D₂ Q₁ Q₂ : ℝ} (hD₁0 : 0 ≤ D₁) (hD₂0 : 0 ≤ D₂)
    (hq₁ : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → D₁ ≤ a + b + c + 1 →
      (1 + D₁) ^ s * (Real.exp (-(γ * a)) * Real.exp (-(γ * b)) * ((1 + L * c) ^ s)⁻¹) ≤ Q₁)
    (hq₂ : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → D₂ ≤ a + b + c + 1 →
      (1 + D₂) ^ s * (Real.exp (-(γ * a)) * Real.exp (-(γ * b)) * ((1 + L * c) ^ s)⁻¹) ≤ Q₂)
    (hd₁ : D₁ ≤ (siteInfDist p₃ p₁ : ℝ) / L + 1) (hd₂ : D₂ ≤ (siteInfDist p₃ p₂ : ℝ) / L + 1) :
    (1 + D₁) ^ s * (1 + D₂) ^ s * ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow s e₀.1 e.1 * pairPow s e₀.1 e'.1 * (f₃ e₀ * (f₁ e * f₂ e')) ≤
      T₃ * (T₁ * T₂) * (Q₁ * Q₂) * (4 * (16 * L / γ) ^ 4) ^ 3 := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hdist : ∀ x y : Site4D N, 0 ≤ (siteInfDist x y : ℝ) / L := fun x y ↦
    div_nonneg (Nat.cast_nonneg _) hL0.le
  -- one weight in coarse units
  have hw : ∀ e e' : Link4D N, pairPow s e.1 e'.1 =
      ((1 + L * ((siteInfDist e.1 e'.1 : ℝ) / L)) ^ s)⁻¹ := fun e e' ↦ by
    unfold pairPow
    rw [mul_div_cancel₀ _ hL0.ne']
  -- the two triangles
  have htri : ∀ (e e' : Link4D N) (p : Site4D N), (siteInfDist p₃ p : ℝ) / L ≤
      (siteInfDist e.1 p₃ : ℝ) / L + (siteInfDist e'.1 p : ℝ) / L +
        (siteInfDist e.1 e'.1 : ℝ) / L := by
    intro e e' p
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hL0.le
    have t1 := siteInfDist_triangle p₃ e.1 p
    have t2 := siteInfDist_triangle e.1 e'.1 p
    rw [siteInfDist_symm p₃ e.1] at t1
    exact_mod_cast (by omega : siteInfDist p₃ p ≤
      siteInfDist e.1 p₃ + siteInfDist e'.1 p + siteInfDist e.1 e'.1)
  set X : Link4D N → ℝ := fun e ↦ Real.exp (-(γ * ((siteInfDist e.1 p₃ : ℝ) / L))) with hX
  set Y : Link4D N → ℝ := fun e ↦ Real.exp (-(γ * ((siteInfDist e.1 p₁ : ℝ) / L))) with hY
  set Z : Link4D N → ℝ := fun e ↦ Real.exp (-(γ * ((siteInfDist e.1 p₂ : ℝ) / L))) with hZ
  have hX0 : ∀ e, 0 ≤ X e := fun e ↦ (Real.exp_pos _).le
  have hY0 : ∀ e, 0 ≤ Y e := fun e ↦ (Real.exp_pos _).le
  have hZ0 : ∀ e, 0 ≤ Z e := fun e ↦ (Real.exp_pos _).le
  have hfour : ∀ x : ℝ, Real.exp (-(4 * γ * x)) =
      Real.exp (-(γ * x)) * Real.exp (-(γ * x)) * Real.exp (-(γ * x)) * Real.exp (-(γ * x)) := by
    intro x
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hle1 : ∀ x : ℝ, 0 ≤ x → Real.exp (-(γ * x)) ≤ 1 := fun x hx ↦
    Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hγ.le hx
      linarith)
  have hX1 : ∀ e, X e ≤ 1 := fun e ↦ hle1 _ (hdist _ _)
  have hY1 : ∀ e, Y e ≤ 1 := fun e ↦ hle1 _ (hdist _ _)
  have hZ1 : ∀ e, Z e ≤ 1 := fun e ↦ hle1 _ (hdist _ _)
  have k₃ : ∀ e, f₃ e ≤ T₃ * (X e * X e * X e) := fun e ↦ (h₃ e).trans
    (mul_le_mul_of_nonneg_left (by
      rw [hfour]
      exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hX0 e) (hX0 e)) (hX0 e)) (hX1 e)) hT₃)
  have k₁ : ∀ e, f₁ e ≤ T₁ * (Y e * Y e) := fun e ↦ (h₁ e).trans
    (mul_le_mul_of_nonneg_left (by
      rw [hfour, mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (hY0 e) (hY0 e))
        ((mul_le_mul (hY1 e) (hY1 e) (hY0 e) zero_le_one).trans (le_of_eq (one_mul 1)))) hT₁)
  have k₂ : ∀ e, f₂ e ≤ T₂ * (Z e * Z e) := fun e ↦ (h₂ e).trans
    (mul_le_mul_of_nonneg_left (by
      rw [hfour, mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (hZ0 e) (hZ0 e))
        ((mul_le_mul (hZ1 e) (hZ1 e) (hZ0 e) zero_le_one).trans (le_of_eq (one_mul 1)))) hT₂)
  -- the two pairs at the links of the three fields
  have g₁ : ∀ e₀ e : Link4D N, (1 + D₁) ^ s * (X e₀ * Y e * pairPow s e₀.1 e.1) ≤ Q₁ := by
    intro e₀ e
    rw [hw e₀ e]
    refine hq₁ _ _ _ (hdist _ _) (hdist _ _) (hdist _ _) (hd₁.trans ?_)
    have := htri e₀ e p₁
    linarith
  have g₂ : ∀ e₀ e : Link4D N, (1 + D₂) ^ s * (X e₀ * Z e * pairPow s e₀.1 e.1) ≤ Q₂ := by
    intro e₀ e
    rw [hw e₀ e]
    refine hq₂ _ _ _ (hdist _ _) (hdist _ _) (hdist _ _) (hd₂.trans ?_)
    have := htri e₀ e p₂
    linarith
  have hQ₁ : 0 ≤ Q₁ := le_trans (mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (hX0 (0, 0)) (hY0 (0, 0))) (pairPow_pos s _ _).le)) (g₁ (0, 0) (0, 0))
  have hQ₂ : 0 ≤ Q₂ := le_trans (mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (hX0 (0, 0)) (hZ0 (0, 0))) (pairPow_pos s _ _).le)) (g₂ (0, 0) (0, 0))
  have hP : 0 ≤ (1 + D₁) ^ s * (1 + D₂) ^ s := by positivity
  have hterm : ∀ e₀ e e' : Link4D N, (1 + D₁) ^ s * (1 + D₂) ^ s *
      (pairPow s e₀.1 e.1 * pairPow s e₀.1 e'.1 * (f₃ e₀ * (f₁ e * f₂ e'))) ≤
      T₃ * (T₁ * T₂) * (Q₁ * Q₂) * (X e₀ * (Y e * Z e')) := by
    intro e₀ e e'
    have a1 := (pairPow_pos s e₀.1 e.1).le
    have a2 := (pairPow_pos s e₀.1 e'.1).le
    have b1 : f₃ e₀ * (f₁ e * f₂ e') ≤
        T₃ * (X e₀ * X e₀ * X e₀) * (T₁ * (Y e * Y e) * (T₂ * (Z e' * Z e'))) :=
      mul_le_mul (k₃ e₀) (mul_le_mul (k₁ e) (k₂ e') (f₂0 _)
        (mul_nonneg hT₁ (mul_nonneg (hY0 e) (hY0 e))))
        (mul_nonneg (f₁0 _) (f₂0 _))
        (mul_nonneg hT₃ (mul_nonneg (mul_nonneg (hX0 e₀) (hX0 e₀)) (hX0 e₀)))
    have b2 := mul_le_mul (g₁ e₀ e) (g₂ e₀ e') (mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (hX0 e₀) (hZ0 e')) a2)) hQ₁
    have b3 : 0 ≤ (1 + D₁) ^ s * (1 + D₂) ^ s * (pairPow s e₀.1 e.1 * pairPow s e₀.1 e'.1) :=
      mul_nonneg hP (mul_nonneg a1 a2)
    have b4 : 0 ≤ T₃ * (T₁ * T₂) * (X e₀ * (Y e * Z e')) :=
      mul_nonneg (mul_nonneg hT₃ (mul_nonneg hT₁ hT₂))
        (mul_nonneg (hX0 e₀) (mul_nonneg (hY0 e) (hZ0 e')))
    calc (1 + D₁) ^ s * (1 + D₂) ^ s *
          (pairPow s e₀.1 e.1 * pairPow s e₀.1 e'.1 * (f₃ e₀ * (f₁ e * f₂ e')))
        = (1 + D₁) ^ s * (1 + D₂) ^ s * (pairPow s e₀.1 e.1 * pairPow s e₀.1 e'.1) *
            (f₃ e₀ * (f₁ e * f₂ e')) := by ring
      _ ≤ (1 + D₁) ^ s * (1 + D₂) ^ s * (pairPow s e₀.1 e.1 * pairPow s e₀.1 e'.1) *
            (T₃ * (X e₀ * X e₀ * X e₀) * (T₁ * (Y e * Y e) * (T₂ * (Z e' * Z e')))) :=
          mul_le_mul_of_nonneg_left b1 b3
      _ = T₃ * (T₁ * T₂) * (X e₀ * (Y e * Z e')) *
            ((1 + D₁) ^ s * (X e₀ * Y e * pairPow s e₀.1 e.1) *
              ((1 + D₂) ^ s * (X e₀ * Z e' * pairPow s e₀.1 e'.1))) := by ring
      _ ≤ T₃ * (T₁ * T₂) * (X e₀ * (Y e * Z e')) * (Q₁ * Q₂) :=
          mul_le_mul_of_nonneg_left b2 b4
      _ = T₃ * (T₁ * T₂) * (Q₁ * Q₂) * (X e₀ * (Y e * Z e')) := by ring
  have hS0 : (0 : ℝ) ≤ 4 * (16 * L / γ) ^ 4 := by positivity
  have hXs := sum_links_exp_le hγ hγ1 hL p₃
  have hYs := sum_links_exp_le hγ hγ1 hL p₁
  have hZs := sum_links_exp_le hγ hγ1 hL p₂
  have hY0s : 0 ≤ ∑ e, Y e := Finset.sum_nonneg fun e _ ↦ hY0 e
  have hZ0s : 0 ≤ ∑ e, Z e := Finset.sum_nonneg fun e _ ↦ hZ0 e
  have hCst : 0 ≤ T₃ * (T₁ * T₂) * (Q₁ * Q₂) :=
    mul_nonneg (mul_nonneg hT₃ (mul_nonneg hT₁ hT₂)) (mul_nonneg hQ₁ hQ₂)
  calc (1 + D₁) ^ s * (1 + D₂) ^ s * ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow s e₀.1 e.1 * pairPow s e₀.1 e'.1 * (f₃ e₀ * (f₁ e * f₂ e'))
      = ∑ e₀, ∑ e, ∑ e', (1 + D₁) ^ s * (1 + D₂) ^ s *
          (pairPow s e₀.1 e.1 * pairPow s e₀.1 e'.1 * (f₃ e₀ * (f₁ e * f₂ e'))) := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ e₀, ∑ e, ∑ e', T₃ * (T₁ * T₂) * (Q₁ * Q₂) * (X e₀ * (Y e * Z e')) :=
        Finset.sum_le_sum fun e₀ _ ↦ Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun e' _ ↦
          hterm e₀ e e'
    _ = T₃ * (T₁ * T₂) * (Q₁ * Q₂) * ((∑ e, X e) * ((∑ e, Y e) * ∑ e, Z e)) := by
        rw [← sum_three_mul_eq]
        simp only [Finset.mul_sum]
    _ ≤ T₃ * (T₁ * T₂) * (Q₁ * Q₂) * (4 * (16 * L / γ) ^ 4) ^ 3 := by
        refine mul_le_mul_of_nonneg_left ?_ hCst
        calc (∑ e, X e) * ((∑ e, Y e) * ∑ e, Z e)
            ≤ 4 * (16 * L / γ) ^ 4 * (4 * (16 * L / γ) ^ 4 * (4 * (16 * L / γ) ^ 4)) :=
              mul_le_mul hXs (mul_le_mul hYs hZs hZ0s hS0) (mul_nonneg hY0s hZ0s) hS0
          _ = (4 * (16 * L / γ) ^ 4) ^ 3 := by ring

/-- **ONE TREE, ONE OF ITS TWO EDGES LONG**: after `m` block steps the powers of the scale of the
    sums are paid by the tails and by the weight, as in root 2780. -/
theorem sum_star_tails_far {S γ : ℝ} (hS : 0 ≤ S) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64) {m : ℕ}
    (hm1 : 1 ≤ m) {p₁ p₂ p₃ : Site4D N} {f₁ f₂ f₃ : Link4D N → ℝ} (f₁0 : ∀ e, 0 ≤ f₁ e)
    (f₂0 : ∀ e, 0 ≤ f₂ e)
    (h₁ : ∀ e, f₁ e ≤ 2 ^ m * S * Real.exp (-(4 * γ * ((siteInfDist e.1 p₁ : ℝ) / 2 ^ m))))
    (h₂ : ∀ e, f₂ e ≤ 2 ^ m * S * Real.exp (-(4 * γ * ((siteInfDist e.1 p₂ : ℝ) / 2 ^ m))))
    (h₃ : ∀ e, f₃ e ≤ 2 ^ m * S * Real.exp (-(4 * γ * ((siteInfDist e.1 p₃ : ℝ) / 2 ^ m))))
    {D₁ D₂ : ℝ} (hn₁ : 0 ≤ D₁) (hn₂ : 0 ≤ D₂)
    (hd₁ : D₁ ≤ (siteInfDist p₃ p₁ : ℝ) / 2 ^ m + 1)
    (hd₂ : D₂ ≤ (siteInfDist p₃ p₂ : ℝ) / 2 ^ m + 1)
    (hfar : 128 / γ * m ≤ D₁ ∨ 128 / γ * m ≤ D₂) :
    (1 + D₁) ^ 20 * (1 + D₂) ^ 20 * ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow 20 e₀.1 e.1 * pairPow 20 e₀.1 e'.1 * (f₃ e₀ * (f₁ e * f₂ e')) ≤
      farConst S γ * (1 / 2) ^ m := by
  have hL1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have hL0 : (0 : ℝ) < 2 ^ m := by positivity
  have hq0 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hq1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hqL : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have hK := powExpConst_pos 20 hγ
  have hK' := powExpConst_pos 20 (by positivity : 0 < γ / 8)
  set Qc := 2 ^ 20 * powExpConst 20 γ ^ 2 with hQc
  set Qg := (3 / (2 : ℝ) ^ m) ^ 20 +
    powExpConst 20 (γ / 8) * Real.exp (-(γ / 8 * (128 / γ * m))) with hQg
  have hQc0 : 0 ≤ Qc := by positivity
  have hQg0 : 0 ≤ Qg := by positivity
  have hD0 : (4 : ℝ) ≤ 128 / γ * m := by
    have h1 : 128 ≤ 128 / γ := by
      rw [le_div_iff₀ hγ]
      linarith
    have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h3 := mul_le_mul h1 h2 zero_le_one (by positivity)
    linarith
  -- the gain
  have hgain : Qg ≤ (3 ^ 20 + powExpConst 20 (γ / 8)) * ((1 / 2) ^ m) ^ 16 := by
    have e1 : γ / 8 * (128 / γ * m) = 16 * m := by
      calc γ / 8 * (128 / γ * m) = 16 * m * (γ / γ) := by ring
        _ = 16 * m := by rw [div_self hγ.ne', mul_one]
    have e2 : 3 / (2 : ℝ) ^ m = 3 * (1 / 2) ^ m := by
      rw [div_eq_iff hL0.ne', mul_assoc, mul_comm ((1 / 2 : ℝ) ^ m), hqL, mul_one]
    have h1 : (3 / (2 : ℝ) ^ m) ^ 20 ≤ 3 ^ 20 * ((1 / 2) ^ m) ^ 16 := by
      rw [e2, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1 (by norm_num))
        (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (exp_neg_sixteen_mul_le m) hK'.le
    rw [hQg, e1, add_mul]
    exact add_le_add h1 h2
  have hcrude : ∀ D : ℝ, 0 ≤ D → ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → D ≤ a + b + c + 1 →
      (1 + D) ^ 20 * (Real.exp (-(γ * a)) * Real.exp (-(γ * b)) * ((1 + 2 ^ m * c) ^ 20)⁻¹) ≤
        Qc := fun D hD a b c h1 h2 h3 h4 ↦ tailPair_le hγ hL1 h1 h2 h3 hD h4
  have hfine : ∀ D : ℝ, 128 / γ * m ≤ D → ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      D ≤ a + b + c + 1 → (1 + D) ^ 20 *
        (Real.exp (-(γ * a)) * Real.exp (-(γ * b)) * ((1 + 2 ^ m * c) ^ 20)⁻¹) ≤ Qg :=
    fun D hD a b c h1 h2 h3 h4 ↦ tailPair_le_far hγ hL1 h1 h2 h3 hD0 hD h4
  have hT : 0 ≤ 2 ^ m * S := by positivity
  have hend : 2 ^ m * S * (2 ^ m * S * (2 ^ m * S)) * (Qg * Qc) *
      (4 * (16 * 2 ^ m / γ) ^ 4) ^ 3 ≤ farConst S γ * (1 / 2) ^ m := by
    have h1 : Qg * Qc ≤ (3 ^ 20 + powExpConst 20 (γ / 8)) * ((1 / 2) ^ m) ^ 16 * Qc :=
      mul_le_mul_of_nonneg_right hgain hQc0
    have h2 : 0 ≤ 2 ^ m * S * (2 ^ m * S * (2 ^ m * S)) :=
      mul_nonneg hT (mul_nonneg hT hT)
    calc 2 ^ m * S * (2 ^ m * S * (2 ^ m * S)) * (Qg * Qc) * (4 * (16 * 2 ^ m / γ) ^ 4) ^ 3
        ≤ 2 ^ m * S * (2 ^ m * S * (2 ^ m * S)) *
            ((3 ^ 20 + powExpConst 20 (γ / 8)) * ((1 / 2) ^ m) ^ 16 * Qc) *
            (4 * (16 * 2 ^ m / γ) ^ 4) ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) (by positivity)
      _ = (S ^ 3 * ((3 ^ 20 + powExpConst 20 (γ / 8)) * Qc) * (4 * (16 / γ) ^ 4) ^ 3) *
            ((2 ^ m * (1 / 2) ^ m) ^ 15 * (1 / 2) ^ m) := by ring
      _ = farConst S γ * (1 / 2) ^ m := by
          rw [hqL, one_pow, one_mul]
          rfl
  rcases hfar with hf | hf
  · exact (sum_star_tails_le hγ (by linarith) hL1 f₁0 f₂0 hT hT hT h₁ h₂ h₃ hn₁ hn₂
      (hfine _ hf) (hcrude _ hn₂) hd₁ hd₂).trans hend
  · refine (sum_star_tails_le hγ (by linarith) hL1 f₁0 f₂0 hT hT hT h₁ h₂ h₃ hn₁ hn₂
      (hcrude _ hn₁) (hfine _ hf) hd₁ hd₂).trans ?_
    rw [mul_comm Qc Qg]
    exact hend

/-- The tree form of three coarse distances. -/
def treeD (D₁₂ D₁₃ D₂₃ : ℝ) : ℝ :=
  ((1 + D₁₂) ^ 20)⁻¹ * ((1 + D₁₃) ^ 20)⁻¹ + ((1 + D₁₂) ^ 20)⁻¹ * ((1 + D₂₃) ^ 20)⁻¹ +
    ((1 + D₁₃) ^ 20)⁻¹ * ((1 + D₂₃) ^ 20)⁻¹

/-- **THE TREE FORM SUMMED AGAINST THREE EXPONENTIAL TAILS OF THREE PLACES THAT ARE NOT ALL NEAR ONE
    ANOTHER.** FROM coarse distances `D_ij` that obey the triangle inequality, at most the distances
    of the places in the unit `2 ^ m` plus one, one of them at least `256 / γ · m`. -/
theorem sum_tree_tails_far {S γ : ℝ} (hS : 0 ≤ S) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64) {m : ℕ}
    (hm1 : 1 ≤ m) {p₁ p₂ p₃ : Site4D N} {f₁ f₂ f₃ : Link4D N → ℝ} (f₁0 : ∀ e, 0 ≤ f₁ e)
    (f₂0 : ∀ e, 0 ≤ f₂ e) (f₃0 : ∀ e, 0 ≤ f₃ e)
    (h₁ : ∀ e, f₁ e ≤ 2 ^ m * S * Real.exp (-(4 * γ * ((siteInfDist e.1 p₁ : ℝ) / 2 ^ m))))
    (h₂ : ∀ e, f₂ e ≤ 2 ^ m * S * Real.exp (-(4 * γ * ((siteInfDist e.1 p₂ : ℝ) / 2 ^ m))))
    (h₃ : ∀ e, f₃ e ≤ 2 ^ m * S * Real.exp (-(4 * γ * ((siteInfDist e.1 p₃ : ℝ) / 2 ^ m))))
    {D₁₂ D₁₃ D₂₃ : ℝ} (n₁₂ : 0 ≤ D₁₂) (n₁₃ : 0 ≤ D₁₃) (n₂₃ : 0 ≤ D₂₃)
    (t₁₂ : D₁₂ ≤ D₁₃ + D₂₃) (t₁₃ : D₁₃ ≤ D₁₂ + D₂₃) (t₂₃ : D₂₃ ≤ D₁₂ + D₁₃)
    (d₁₂ : D₁₂ ≤ (siteInfDist p₁ p₂ : ℝ) / 2 ^ m + 1)
    (d₁₃ : D₁₃ ≤ (siteInfDist p₁ p₃ : ℝ) / 2 ^ m + 1)
    (d₂₃ : D₂₃ ≤ (siteInfDist p₂ p₃ : ℝ) / 2 ^ m + 1)
    (hfar : 256 / γ * m ≤ D₁₂ ∨ 256 / γ * m ≤ D₁₃ ∨ 256 / γ * m ≤ D₂₃) :
    ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N, treeW 20 e₀.1 e.1 e'.1 *
        (f₁ e₀ * (f₂ e * f₃ e')) ≤ farConst S γ * (1 / 2) ^ m * treeD D₁₂ D₁₃ D₂₃ := by
  have hhalf : 256 / γ * (m : ℝ) = 128 / γ * m + 128 / γ * m := by ring
  have hm0 : 0 ≤ 128 / γ * (m : ℝ) := by positivity
  rw [hhalf] at hfar
  -- at each site one of its two edges is long
  have f1 : 128 / γ * m ≤ D₁₂ ∨ 128 / γ * m ≤ D₁₃ := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    rcases hfar with h1 | h1 | h1 <;> linarith [h.1, h.2]
  have f2 : 128 / γ * m ≤ D₁₂ ∨ 128 / γ * m ≤ D₂₃ := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    rcases hfar with h1 | h1 | h1 <;> linarith [h.1, h.2]
  have f3 : 128 / γ * m ≤ D₁₃ ∨ 128 / γ * m ≤ D₂₃ := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    rcases hfar with h1 | h1 | h1 <;> linarith [h.1, h.2]
  have d₂₁ : D₁₂ ≤ (siteInfDist p₂ p₁ : ℝ) / 2 ^ m + 1 := by
    rw [siteInfDist_symm]
    exact d₁₂
  have d₃₁ : D₁₃ ≤ (siteInfDist p₃ p₁ : ℝ) / 2 ^ m + 1 := by
    rw [siteInfDist_symm]
    exact d₁₃
  have d₃₂ : D₂₃ ≤ (siteInfDist p₃ p₂ : ℝ) / 2 ^ m + 1 := by
    rw [siteInfDist_symm]
    exact d₂₃
  -- the three trees, each at its own site
  have k1 := sum_star_tails_far hS hγ hγ1 hm1 f₂0 f₃0 h₂ h₃ h₁ n₁₂ n₁₃ d₁₂ d₁₃ f1
  have k2 := sum_star_tails_far hS hγ hγ1 hm1 f₁0 f₃0 h₁ h₃ h₂ n₁₂ n₂₃ d₂₁ d₂₃ f2
  have k3 := sum_star_tails_far hS hγ hγ1 hm1 f₁0 f₂0 h₁ h₂ h₃ n₁₃ n₂₃ d₃₁ d₃₂ f3
  have solve : ∀ {D D' Z K : ℝ}, 0 ≤ D → 0 ≤ D' → (1 + D) ^ 20 * (1 + D') ^ 20 * Z ≤ K →
      Z ≤ K * (((1 + D) ^ 20)⁻¹ * ((1 + D') ^ 20)⁻¹) := fun {D D' Z K} hD hD' h ↦ by
    have hP : 0 < (1 + D) ^ 20 * (1 + D') ^ 20 := by positivity
    rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hP, mul_comm Z]
    exact h
  have s1 := solve n₁₂ n₁₃ k1
  have s2 := solve n₁₂ n₂₃ k2
  have s3 := solve n₁₃ n₂₃ k3
  have c2 : ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
      pairPow 20 e₀.1 e.1 * pairPow 20 e.1 e'.1 * (f₁ e₀ * (f₂ e * f₃ e')) =
      ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow 20 e₀.1 e.1 * pairPow 20 e₀.1 e'.1 * (f₂ e₀ * (f₁ e * f₃ e')) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e₀ _ ↦
      Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [pairPow_symm 20 e₀.1 e.1]
    ring
  have c3 : ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
      pairPow 20 e₀.1 e'.1 * pairPow 20 e.1 e'.1 * (f₁ e₀ * (f₂ e * f₃ e')) =
      ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow 20 e₀.1 e.1 * pairPow 20 e₀.1 e'.1 * (f₃ e₀ * (f₁ e * f₂ e')) := by
    have c1 : ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow 20 e₀.1 e'.1 * pairPow 20 e.1 e'.1 * (f₁ e₀ * (f₂ e * f₃ e')) =
        ∑ e₀ : Link4D N, ∑ e' : Link4D N, ∑ e : Link4D N,
          pairPow 20 e₀.1 e'.1 * pairPow 20 e.1 e'.1 * (f₁ e₀ * (f₂ e * f₃ e')) :=
      Finset.sum_congr rfl fun e₀ _ ↦ Finset.sum_comm
    rw [c1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ ↦ Finset.sum_congr rfl fun e₀ _ ↦
      Finset.sum_congr rfl fun e _ ↦ ?_
    rw [pairPow_symm 20 e₀.1 e'.1, pairPow_symm 20 e.1 e'.1]
    ring
  have hsplit : ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N, treeW 20 e₀.1 e.1 e'.1 *
      (f₁ e₀ * (f₂ e * f₃ e')) =
      ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow 20 e₀.1 e.1 * pairPow 20 e₀.1 e'.1 * (f₁ e₀ * (f₂ e * f₃ e')) +
      ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow 20 e₀.1 e.1 * pairPow 20 e.1 e'.1 * (f₁ e₀ * (f₂ e * f₃ e')) +
      ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
        pairPow 20 e₀.1 e'.1 * pairPow 20 e.1 e'.1 * (f₁ e₀ * (f₂ e * f₃ e')) := by
    simp only [treeW, add_mul, Finset.sum_add_distrib]
  rw [hsplit, c2, c3]
  unfold treeD
  linarith

end Tails

/-! ## Section 3. The field of one coarse link with its gauge function -/

section OneLink

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- **THE FIELD OF ONE COARSE LINK AT THE FINEST LEVEL AND ITS GAUGE FUNCTION**, after `m` block
    steps, with the place `p` of the coarse link: the square norms of the curls, of the Maxwell
    current and of the field `v` are at most `A`, `A 2 ^ (- m)`, `A 2 ^ m`; the square norm of the
    gauge function `χ` is at most `G`; and `v` and the sum of `v` and of the gradient of `χ` are at
    most `2 ^ m S` times an exponential of the distance to `p`, with the rate `4 γ` in the unit of
    the coarse box. -/
structure GaugedLift (m : ℕ) (A S G γ : ℝ) (p : Site4D N) (v : Link4D N → ℝ)
    (χ : Site4D N → ℝ) : Prop where
  size : FieldSizes v A (A * (1 / 2) ^ m) (A / (1 / 2) ^ m)
  tail : ∀ ℓ, |v ℓ| ≤ 2 ^ m * S * Real.exp (-(4 * γ * ((siteInfDist ℓ.1 p : ℝ) / 2 ^ m)))
  gauge : powNorm 2 χ ≤ G
  whole : ∀ ℓ, |v ℓ + latticeGrad4D χ ℓ| ≤
    2 ^ m * S * Real.exp (-(4 * γ * ((siteInfDist ℓ.1 p : ℝ) / 2 ^ m)))

/-- The direction of a lift with its gauge function along a vector. -/
def liftDir (v : Link4D N → ℝ) (χ : Site4D N → ℝ) (c : E) : Link4D N → E :=
  fun ℓ ↦ (v ℓ + latticeGrad4D χ ℓ) • c

omit [∀ μ, NeZero (N μ)] in
theorem liftDir_eq (v : Link4D N → ℝ) (χ : Site4D N → ℝ) (c : E) :
    liftDir v χ c = (fun ℓ ↦ v ℓ • c) + latticeGrad4D fun x ↦ χ x • c := by
  funext ℓ
  change (v ℓ + (χ (shiftSite4D ℓ.1 ℓ.2) - χ ℓ.1)) • c =
    v ℓ • c + (χ (shiftSite4D ℓ.1 ℓ.2) • c - χ ℓ.1 • c)
  rw [add_smul, sub_smul]

/-- The three sizes of a field along a vector of norm at most one. -/
theorem fieldSizes_smul_vec {v : Link4D N → ℝ} {a b s : ℝ} (h : FieldSizes v a b s) {c : E}
    (hc1 : ‖c‖ ≤ 1) : FieldSizes (fun ℓ ↦ v ℓ • c) a b s := by
  have hc2 : ‖c‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg c) hc1
  have key : ∀ {Z t : ℝ}, 0 ≤ Z → Z ≤ t ^ 2 → ‖c‖ ^ 2 * Z ≤ t ^ 2 := by
    intro Z t hZ ht
    calc ‖c‖ ^ 2 * Z ≤ 1 * Z := mul_le_mul_of_nonneg_right hc2 hZ
      _ ≤ t ^ 2 := by
        rw [one_mul]
        exact ht
  refine ⟨h.curl_nonneg, h.cur_nonneg, h.size_nonneg, ?_, ?_, ?_⟩
  · rw [coarseCurlForm_smul_vec]
    refine key ?_ h.curl
    unfold coarseCurlForm
    positivity
  · rw [maxwellCur_smul_vec, linkNormSq_smul_vec]
    refine key ?_ h.cur
    unfold linkNormSq
    positivity
  · rw [linkNormSq_smul_vec]
    refine key ?_ h.size
    unfold linkNormSq
    positivity

variable {m : ℕ} {A S G γ : ℝ} {p : Site4D N} {v : Link4D N → ℝ} {χ : Site4D N → ℝ}

theorem gaugedLift_sum_le (h : GaugedLift m A S G γ p v χ) (hS : 0 ≤ S) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1 / 64) {c : E} (hc1 : ‖c‖ ≤ 1) : ∑ ℓ, ‖v ℓ • c‖ ≤ liftSum S γ m := by
  have h1 : ∀ ℓ, ‖v ℓ • c‖ ≤
      2 ^ m * S * Real.exp (-(4 * γ * ((siteInfDist ℓ.1 p : ℝ) / 2 ^ m))) := fun ℓ ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    calc |v ℓ| * ‖c‖ ≤ |v ℓ| * 1 := mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)
      _ ≤ _ := by
          rw [mul_one]
          exact h.tail ℓ
  refine (Finset.sum_le_sum fun ℓ _ ↦ h1 ℓ).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_links_exp_le (by linarith) (by linarith)
    (one_le_pow₀ one_le_two) p) (by positivity)

theorem gaugedLift_gauge_le (h : GaugedLift m A S G γ p v χ) {c : E} (hc1 : ‖c‖ ≤ 1) :
    powNorm 2 (fun x ↦ ‖(fun y ↦ χ y • c) x‖) ≤ G := by
  refine (powNorm_mono 2 fun x ↦ ?_).trans h.gauge
  change |‖χ x • c‖| ≤ |χ x|
  rw [abs_norm, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hc1

theorem gaugedLift_whole_le {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]
    (h : GaugedLift m A S G γ p v χ) (j : E →ₗᵢ[ℝ] M) {c : E} (hc1 : ‖c‖ ≤ 1) (ℓ : Link4D N) :
    ‖j (liftDir v χ c ℓ)‖ ≤
      2 ^ m * S * Real.exp (-(4 * γ * ((siteInfDist ℓ.1 p : ℝ) / 2 ^ m))) := by
  rw [j.norm_map]
  unfold liftDir
  rw [norm_smul, Real.norm_eq_abs]
  calc |v ℓ + latticeGrad4D χ ℓ| * ‖c‖ ≤ |v ℓ + latticeGrad4D χ ℓ| * 1 :=
        mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)
    _ ≤ _ := by
        rw [mul_one]
        exact h.whole ℓ

omit [InnerProductSpace ℝ E] in
/-- **THE SQUARE NORM OF A SITE FUNCTION WITH AN EXPONENTIAL TAIL.** -/
theorem powNorm_two_le_of_tail (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64) {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ x, |χ x| ≤ g * Real.exp (-(4 * γ * ((siteInfDist x p : ℝ) / 2 ^ m)))) :
    powNorm 2 χ ≤ g * (4 * (16 * 2 ^ m / (4 * γ)) ^ 4) := by
  have h1 : powNorm 2 χ ≤ ∑ x, |χ x| := by
    rw [powNorm_two]
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun x _ ↦ abs_nonneg _, ?_⟩
    have h2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun x ↦ |χ x|)
      fun x _ ↦ abs_nonneg _
    simpa only [sq_abs] using h2
  have h2 : ∑ x : Site4D N, Real.exp (-(4 * γ * ((siteInfDist x p : ℝ) / 2 ^ m))) ≤
      ∑ e : Link4D N, Real.exp (-(4 * γ * ((siteInfDist e.1 p : ℝ) / 2 ^ m))) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    change _ ≤ ∑ _μ : Fin 4, Real.exp (-(4 * γ * ((siteInfDist x p : ℝ) / 2 ^ m)))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := Real.exp_pos (-(4 * γ * ((siteInfDist x p : ℝ) / 2 ^ m)))
    push_cast
    linarith
  have h3 := sum_links_exp_le (N := N) (by linarith : 0 < 4 * γ) (by linarith : 4 * γ ≤ 1)
    (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ m) p
  refine h1.trans ((Finset.sum_le_sum fun x _ ↦ h x).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h2.trans h3) hg

end OneLink

/-! ## Section 4. The third derivative along three such fields -/

section Local

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]

/-- A local bound of the second order with a larger weight. -/
theorem boundTwo_of_weight_le {F : (Link4D N → M) → ℝ} {T₀ : Submodule ℝ M} {U : Link4D N → M}
    {e₀ : Link4D N} {h h' : Link4D N → ℝ} (hb : BoundTwo F T₀ U e₀ h) (hh : ∀ e, h e ≤ h' e) :
    BoundTwo F T₀ U e₀ h' := fun a ha W hW ↦
  (hb a ha W hW).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_right (hh e) (norm_nonneg _)) (norm_nonneg _))

/-- A local bound of the third order with a larger weight. -/
theorem boundThree_of_weight_le {F : (Link4D N → M) → ℝ} {T₀ : Submodule ℝ M}
    {U : Link4D N → M} {e₀ : Link4D N} {τ τ' : Link4D N → Link4D N → ℝ}
    (hb : BoundThree F T₀ U e₀ τ) (hτ : ∀ e e', τ e e' ≤ τ' e e') :
    BoundThree F T₀ U e₀ τ' := fun a ha W W' hW hW' ↦
  (hb a ha W W' hW hW').trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦
    Finset.sum_le_sum fun e' _ ↦ mul_le_mul_of_nonneg_right (hτ e e')
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _))

/-- **THE THIRD DERIVATIVE ALONG THREE FIELDS AS A SUM OVER THREE LINKS WITH THE TREE FORM.** -/
theorem abs_rightDers_three_le_treeSum {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    {T₀ : Submodule ℝ M} {U : Link4D N → M} {s : ℕ} {B₃ : ℝ}
    (hb3 : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦ B₃ * treeW s e₀.1 e.1 e'.1)
    {W₁ W₂ W₃ : Link4D N → M} (hW₁ : ∀ e, W₁ e ∈ T₀) (hW₂ : ∀ e, W₂ e ∈ T₀)
    (hW₃ : ∀ e, W₃ e ∈ T₀) :
    |rightDers [W₁, W₂, W₃] F U| ≤ B₃ * ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
      treeW s e₀.1 e.1 e'.1 * (‖W₁ e₀‖ * (‖W₂ e‖ * ‖W₃ e'‖)) := by
  have e : rightDers [W₁, W₂, W₃] F U = ∑ e₀, rightDers [atLink e₀ (W₁ e₀), W₂, W₃] F U :=
    congrFun (rightDers_expand hF [] [W₂, W₃] W₁) U
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e₀ _ ↦ (hb3 e₀ (W₁ e₀) (hW₁ e₀) W₂ W₃ hW₂ hW₃).trans
    (le_of_eq ?_)
  unfold sumThree
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_
  ring

/-- **THREE FIELDS UNDER THE POWER WEIGHTS OF THREE PLACES** read the tree form of the places. -/
theorem abs_rightDers_three_le_pow {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    {T₀ : Submodule ℝ M} {U : Link4D N → M} {s : ℕ} (hs : 6 ≤ s) {B₃ : ℝ} (hB₃ : 0 ≤ B₃)
    (hb3 : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦ B₃ * treeW s e₀.1 e.1 e'.1)
    {X₁ X₂ X₃ : Link4D N → M} (hX₁ : ∀ e, X₁ e ∈ T₀) (hX₂ : ∀ e, X₂ e ∈ T₀)
    (hX₃ : ∀ e, X₃ e ∈ T₀) {p₁ p₂ p₃ : Site4D N} {a₁ a₂ a₃ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₃ : 0 ≤ a₃) (h₁ : ∀ ℓ, ‖X₁ ℓ‖ ≤ a₁ * pairPow s ℓ.1 p₁)
    (h₂ : ∀ ℓ, ‖X₂ ℓ‖ ≤ a₂ * pairPow s ℓ.1 p₂) (h₃ : ∀ ℓ, ‖X₃ ℓ‖ ≤ a₃ * pairPow s ℓ.1 p₃) :
    |rightDers [X₁, X₂, X₃] F U| ≤
      B₃ * (a₁ * (a₂ * a₃)) * (treeConv s * treeW s p₁ p₂ p₃) := by
  refine (abs_rightDers_three_le_treeSum hF hb3 hX₁ hX₂ hX₃).trans ?_
  have h : ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N,
      treeW s e₀.1 e.1 e'.1 * (‖X₁ e₀‖ * (‖X₂ e‖ * ‖X₃ e'‖)) ≤
      a₁ * (a₂ * a₃) * ∑ e₀ : Link4D N, ∑ e : Link4D N, ∑ e' : Link4D N, treeW s e₀.1 e.1 e'.1 *
        (pairPow s e₀.1 p₁ * (pairPow s e.1 p₂ * pairPow s e'.1 p₃)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun e₀ _ ↦ Finset.sum_le_sum fun e _ ↦
      Finset.sum_le_sum fun e' _ ↦ ?_
    have t := (treeW_pos s e₀.1 e.1 e'.1).le
    have q₁ := (pairPow_pos s e₀.1 p₁).le
    have q₂ := (pairPow_pos s e.1 p₂).le
    have k : ‖X₁ e₀‖ * (‖X₂ e‖ * ‖X₃ e'‖) ≤ a₁ * pairPow s e₀.1 p₁ *
        (a₂ * pairPow s e.1 p₂ * (a₃ * pairPow s e'.1 p₃)) :=
      mul_le_mul (h₁ e₀) (mul_le_mul (h₂ e) (h₃ e') (norm_nonneg _) (mul_nonneg ha₂ q₂))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg ha₁ q₁)
    refine (mul_le_mul_of_nonneg_left k t).trans (le_of_eq ?_)
    ring
  have h' := h.trans (mul_le_mul_of_nonneg_left (sum_tree_conv_le hs p₁ p₂ p₃)
    (mul_nonneg ha₁ (mul_nonneg ha₂ ha₃)))
  refine (mul_le_mul_of_nonneg_left h' hB₃).trans (le_of_eq ?_)
  ring

/-- A direction that is a difference, at any place of the list of the directions. -/
theorem rightDers_sub_slot {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] {F : B → ℝ}
    (hF : ContDiff ℝ ∞ F) (l l' : List B) (W W' : B) :
    rightDers (l ++ (W - W') :: l') F =
      fun U ↦ rightDers (l ++ W :: l') F U - rightDers (l ++ W' :: l') F U := by
  induction l with
  | nil =>
    funext U
    exact rightDer_sub_dir W W' (rightDers l' F) U
  | cons X l ih =>
    funext U
    change rightDer X (rightDers (l ++ (W - W') :: l') F) U =
      rightDer X (rightDers (l ++ W :: l') F) U - rightDer X (rightDers (l ++ W' :: l') F) U
    rw [ih]
    exact rightDer_sub_fun (contDiff_rightDers hF _) (contDiff_rightDers hF _) X U

/-- **THE THIRD DERIVATIVE ALONG THREE FIELDS THAT DIFFER FROM THREE OTHERS UNDER THE POWER
    WEIGHTS OF THREE PLACES.** -/
theorem abs_rightDers_three_sub_le {F : (Link4D N → M) → ℝ} (hF : ContDiff ℝ ∞ F)
    {T₀ : Submodule ℝ M} {U : Link4D N → M} {s : ℕ} (hs : 6 ≤ s) {B₃ : ℝ} (hB₃ : 0 ≤ B₃)
    (hb3 : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦ B₃ * treeW s e₀.1 e.1 e'.1)
    {W₁ W₂ W₃ L₁ L₂ L₃ : Link4D N → M} (hW₁ : ∀ e, W₁ e ∈ T₀) (hW₂ : ∀ e, W₂ e ∈ T₀)
    (hW₃ : ∀ e, W₃ e ∈ T₀) (hL₁ : ∀ e, L₁ e ∈ T₀) (hL₂ : ∀ e, L₂ e ∈ T₀) (hL₃ : ∀ e, L₃ e ∈ T₀)
    {p₁ p₂ p₃ : Site4D N} {K η : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η)
    (k₁ : ∀ ℓ, ‖L₁ ℓ‖ ≤ K * pairPow s ℓ.1 p₁) (k₂ : ∀ ℓ, ‖L₂ ℓ‖ ≤ K * pairPow s ℓ.1 p₂)
    (k₃ : ∀ ℓ, ‖L₃ ℓ‖ ≤ K * pairPow s ℓ.1 p₃)
    (d₁ : ∀ ℓ, ‖W₁ ℓ - L₁ ℓ‖ ≤ η * pairPow s ℓ.1 p₁)
    (d₂ : ∀ ℓ, ‖W₂ ℓ - L₂ ℓ‖ ≤ η * pairPow s ℓ.1 p₂)
    (d₃ : ∀ ℓ, ‖W₃ ℓ - L₃ ℓ‖ ≤ η * pairPow s ℓ.1 p₃) :
    |rightDers [W₁, W₂, W₃] F U - rightDers [L₁, L₂, L₃] F U| ≤
      3 * η * (K + η) ^ 2 * treeConv s * B₃ * treeW s p₁ p₂ p₃ := by
  have hKη : 0 ≤ K + η := add_nonneg hK hη
  have big : ∀ {W L : Link4D N → M} {p : Site4D N}, (∀ ℓ, ‖L ℓ‖ ≤ K * pairPow s ℓ.1 p) →
      (∀ ℓ, ‖W ℓ - L ℓ‖ ≤ η * pairPow s ℓ.1 p) →
      ∀ ℓ, ‖W ℓ‖ ≤ (K + η) * pairPow s ℓ.1 p := fun {W L p} hL hd ℓ ↦ by
    have h1 : W ℓ = L ℓ + (W ℓ - L ℓ) := by abel
    have h2 : ‖W ℓ‖ ≤ ‖L ℓ‖ + ‖W ℓ - L ℓ‖ := by
      rw [h1]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [add_sub_cancel]
    rw [add_mul]
    linarith [hL ℓ, hd ℓ]
  have w₂ := big k₂ d₂
  have w₃ := big k₃ d₃
  have e1 : rightDers [W₁ - L₁, W₂, W₃] F U =
      rightDers [W₁, W₂, W₃] F U - rightDers [L₁, W₂, W₃] F U :=
    congrFun (rightDers_sub_slot hF [] [W₂, W₃] W₁ L₁) U
  have e2 : rightDers [L₁, W₂ - L₂, W₃] F U =
      rightDers [L₁, W₂, W₃] F U - rightDers [L₁, L₂, W₃] F U :=
    congrFun (rightDers_sub_slot hF [L₁] [W₃] W₂ L₂) U
  have e3 : rightDers [L₁, L₂, W₃ - L₃] F U =
      rightDers [L₁, L₂, W₃] F U - rightDers [L₁, L₂, L₃] F U :=
    congrFun (rightDers_sub_slot hF [L₁, L₂] [] W₃ L₃) U
  have t1 := abs_rightDers_three_le_pow (U := U) hF hs hB₃ hb3 (X₁ := W₁ - L₁)
    (fun e ↦ T₀.sub_mem (hW₁ e) (hL₁ e)) hW₂ hW₃ hη hKη hKη d₁ w₂ w₃
  have t2 := abs_rightDers_three_le_pow (U := U) hF hs hB₃ hb3 (X₂ := W₂ - L₂) hL₁
    (fun e ↦ T₀.sub_mem (hW₂ e) (hL₂ e)) hW₃ hK hη hKη k₁ d₂ w₃
  have t3 := abs_rightDers_three_le_pow (U := U) hF hs hB₃ hb3 (X₃ := W₃ - L₃) hL₁ hL₂
    (fun e ↦ T₀.sub_mem (hW₃ e) (hL₃ e)) hK hK hη k₁ k₂ d₃
  set T := B₃ * (treeConv s * treeW s p₁ p₂ p₃) with hT
  have hT0 : 0 ≤ T := mul_nonneg hB₃ (mul_nonneg (treeConv_pos s).le (treeW_pos s _ _ _).le)
  have hKK : K ≤ K + η := le_add_of_nonneg_right hη
  have q1 : B₃ * (η * ((K + η) * (K + η))) * (treeConv s * treeW s p₁ p₂ p₃) =
      η * (K + η) ^ 2 * T := by
    rw [hT]
    ring
  have q2 : B₃ * (K * (η * (K + η))) * (treeConv s * treeW s p₁ p₂ p₃) ≤
      η * (K + η) ^ 2 * T := by
    have h1 : B₃ * (K * (η * (K + η))) * (treeConv s * treeW s p₁ p₂ p₃) =
        K * (η * (K + η) * T) := by
      rw [hT]
      ring
    have h2 : η * (K + η) ^ 2 * T = (K + η) * (η * (K + η) * T) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hKK (mul_nonneg (mul_nonneg hη hKη) hT0)
  have q3 : B₃ * (K * (K * η)) * (treeConv s * treeW s p₁ p₂ p₃) ≤ η * (K + η) ^ 2 * T := by
    have h1 : B₃ * (K * (K * η)) * (treeConv s * treeW s p₁ p₂ p₃) = K * K * (η * T) := by
      rw [hT]
      ring
    have h2 : η * (K + η) ^ 2 * T = (K + η) * (K + η) * (η * T) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hKK hKK hK hKη) (mul_nonneg hη hT0)
  have hsum : rightDers [W₁, W₂, W₃] F U - rightDers [L₁, L₂, L₃] F U =
      rightDers [W₁ - L₁, W₂, W₃] F U + rightDers [L₁, W₂ - L₂, W₃] F U +
        rightDers [L₁, L₂, W₃ - L₃] F U := by
    rw [e1, e2, e3]
    ring
  have hfin : 3 * η * (K + η) ^ 2 * treeConv s * B₃ * treeW s p₁ p₂ p₃ =
      3 * (η * (K + η) ^ 2 * T) := by
    rw [hT]
    ring
  rw [hsum, hfin]
  have a1 := abs_add_le (rightDers [W₁ - L₁, W₂, W₃] F U + rightDers [L₁, W₂ - L₂, W₃] F U)
    (rightDers [L₁, L₂, W₃ - L₃] F U)
  have a2 := abs_add_le (rightDers [W₁ - L₁, W₂, W₃] F U) (rightDers [L₁, W₂ - L₂, W₃] F U)
  rw [q1] at t1
  linarith [t2.trans q2, t3.trans q3]

end Local

/-! ## Section 5. The third order at the next level with the tree form of the coarse distances -/

section Main

/-- The number of the second order in the third one, near, for lifts with gauge functions. -/
def treeLowNumber (A G q Λ : ℝ) : ℝ :=
  21168 * (A ^ 2 * (A / q)) * 32768 +
    12 * 32 * (((16 * Λ + 26) * (A / q) + 12 * G) * (3 * (A / q) + 8 * G) ^ 2)

/-- **THE DISTANCE OF THE FIELD FROM THE UNIT** at which the third order is read after `m` steps
    along lifts with gauge functions. -/
def treeRadius (A S G γ Λ : ℝ) (m : ℕ) : ℝ :=
  min ((1 / 2) ^ m / 2048) (A * (1 / 2) ^ m /
    (256 * (4 * (2 * Λ + 3) * √(A / (1 / 2) ^ m * liftSum S γ m) + G + 1)))

/-- **THE FACTOR OF THE CONSTANT OF THE THIRD ORDER AFTER `m` BLOCK STEPS**, with the tree form of
    the weight: a number of the lifts times `(1 + m) ^ 40 / 2 ^ m`. -/
def treeFactor (A S γ : ℝ) (m : ℕ) : ℝ :=
  (9135 * 129 ^ 2 * A ^ 3 * (1 + 256 / γ) ^ 40 + farConst S γ) * (1 + m) ^ 40 * (1 / 2) ^ m

/-- The factor of the constant of the second order after `m` block steps. -/
def treeLow (A G γ Λ : ℝ) (m : ℕ) : ℝ :=
  (1 + 256 / γ * m) ^ 40 * treeLowNumber A G ((1 / 2) ^ m) Λ

/-- The size of a lift under the power weight of its place. -/
def wholeNum (S γ : ℝ) (m : ℕ) : ℝ := 2 ^ m * S * powExpConst 20 (4 * γ / 2 ^ m)

/-- The factor of the errors `η` of the three fields. -/
def treeErr (S γ η : ℝ) (m : ℕ) : ℝ :=
  3 * η * (wholeNum S γ m + η) ^ 2 * (treeConv 20 * 2 ^ 40)

theorem treeRadius_pos {A Λ G : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hG : 0 ≤ G) (S γ : ℝ) (m : ℕ) :
    0 < treeRadius A S G γ Λ m := by
  unfold treeRadius
  refine lt_min (by positivity) (div_pos (by positivity) ?_)
  have h2 : 0 ≤ 4 * (2 * Λ + 3) * √(A / (1 / 2) ^ m * liftSum S γ m) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  linarith

theorem treeD_pos {D₁₂ D₁₃ D₂₃ : ℝ} (n₁₂ : 0 ≤ D₁₂) (n₁₃ : 0 ≤ D₁₃) (n₂₃ : 0 ≤ D₂₃) :
    0 < treeD D₁₂ D₁₃ D₂₃ := by
  unfold treeD
  positivity

theorem treeLowNumber_nonneg {A G q Λ : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) (hq : 0 ≤ q)
    (hΛ : 0 ≤ Λ) : 0 ≤ treeLowNumber A G q Λ := by
  unfold treeLowNumber
  positivity

theorem wholeNum_nonneg {S γ : ℝ} (hS : 0 ≤ S) (hγ : 0 < γ) (m : ℕ) : 0 ≤ wholeNum S γ m := by
  have h := powExpConst_pos 20 (by positivity : 0 < 4 * γ / 2 ^ m)
  unfold wholeNum
  positivity

/-- Three coarse distances, two of them at most `D₀`: the tree form against the power of `D₀`. -/
theorem one_le_pow_mul_treeD {D₀ D₁₂ D₁₃ D₂₃ : ℝ} (n₁₂ : 0 ≤ D₁₂) (n₁₃ : 0 ≤ D₁₃)
    (n₂₃ : 0 ≤ D₂₃) (f₁ : D₁₂ ≤ D₀) (f₂ : D₁₃ ≤ D₀) :
    1 ≤ (1 + D₀) ^ 40 * treeD D₁₂ D₁₃ D₂₃ := by
  have h0 : 0 ≤ D₀ := n₁₂.trans f₁
  have b1 : ((1 + D₀) ^ 20)⁻¹ ≤ ((1 + D₁₂) ^ 20)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 20)
  have b2 : ((1 + D₀) ^ 20)⁻¹ ≤ ((1 + D₁₃) ^ 20)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 20)
  have b3 : ((1 + D₀) ^ 20)⁻¹ * ((1 + D₀) ^ 20)⁻¹ ≤ treeD D₁₂ D₁₃ D₂₃ := by
    unfold treeD
    have c1 := mul_le_mul b1 b2 (by positivity) (by positivity)
    have c2 : 0 ≤ ((1 + D₁₂) ^ 20)⁻¹ * ((1 + D₂₃) ^ 20)⁻¹ := by positivity
    have c3 : 0 ≤ ((1 + D₁₃) ^ 20)⁻¹ * ((1 + D₂₃) ^ 20)⁻¹ := by positivity
    linarith
  have b4 := mul_le_mul_of_nonneg_left b3 (by positivity : (0 : ℝ) ≤ (1 + D₀) ^ 40)
  have b5 : (1 + D₀) ^ 40 * (((1 + D₀) ^ 20)⁻¹ * ((1 + D₀) ^ 20)⁻¹) = 1 := by
    rw [← mul_inv, ← pow_add]
    exact mul_inv_cancel₀ (by positivity)
  linarith

/-- **THE NUMBERS OF THREE LIFTS AT SHORT COARSE DISTANCES** under the tree form. -/
theorem near_number_le {A S G γ Λ : ℝ} (hA : 0 < A) (hS : 0 ≤ S) (hG : 0 ≤ G) (hγ : 0 < γ)
    (hΛ : 0 ≤ Λ) (m : ℕ) {B₂ B₃ : ℝ} (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) {D₁₂ D₁₃ D₂₃ : ℝ}
    (n₁₂ : 0 ≤ D₁₂) (n₁₃ : 0 ≤ D₁₃) (n₂₃ : 0 ≤ D₂₃) (f₁ : D₁₂ ≤ 256 / γ * m)
    (f₂ : D₁₃ ≤ 256 / γ * m) :
    9135 * 129 ^ 2 * A ^ 3 * (1 / 2) ^ m * B₃ + treeLowNumber A G ((1 / 2) ^ m) Λ * B₂ ≤
      (treeFactor A S γ m * B₃ + treeLow A G γ Λ m * B₂) * treeD D₁₂ D₁₃ D₂₃ := by
  have hone := one_le_pow_mul_treeD n₁₂ n₁₃ n₂₃ f₁ f₂
  have t0 := (treeD_pos n₁₂ n₁₃ n₂₃).le
  have hq0 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hg0 : 0 ≤ 256 / γ := by positivity
  have hfarc := farConst_nonneg hS hγ
  have hlow := treeLowNumber_nonneg hA.le hG hq0.le hΛ
  have hc0 : 0 ≤ 9135 * 129 ^ 2 * A ^ 3 := by positivity
  have hbase : (1 + 256 / γ * (m : ℝ)) ^ 40 ≤ (1 + 256 / γ) ^ 40 * (1 + m) ^ 40 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 40
    have h2 : (1 + 256 / γ) * (1 + (m : ℝ)) = 1 + 256 / γ * m + (256 / γ + m) := by ring
    linarith
  have hX0 : 0 ≤ (1 + 256 / γ * (m : ℝ)) ^ 40 := by positivity
  have hm40 : (0 : ℝ) ≤ (1 + m) ^ 40 := by positivity
  unfold treeFactor treeLow
  obtain ⟨T, hT⟩ : ∃ T, T = treeD D₁₂ D₁₃ D₂₃ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 9135 * 129 ^ 2 * A ^ 3 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (1 / 2) ^ m := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (1 + 256 / γ * (m : ℝ)) ^ 40 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (1 + 256 / γ) ^ 40 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (1 + (m : ℝ)) ^ 40 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = treeLowNumber A G ((1 / 2) ^ m) Λ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = farConst S γ := ⟨_, rfl⟩
  rw [← hw, ← hc, ← hq, ← hX, ← hg, ← hy, ← hf, ← hT]
  rw [← hX, ← hT] at hone
  rw [← hT] at t0
  rw [← hq] at hq0
  rw [← hf] at hfarc
  rw [← hw] at hlow
  rw [← hc] at hc0
  rw [← hX, ← hg, ← hy] at hbase
  rw [← hX] at hX0
  rw [← hy] at hm40
  have hsum : 0 ≤ c * q * B₃ + w * B₂ :=
    add_nonneg (mul_nonneg (mul_nonneg hc0 hq0.le) hB₃) (mul_nonneg hlow hB₂)
  have k1 : c * q * B₃ + w * B₂ ≤ (c * q * B₃ + w * B₂) * (X * T) :=
    le_mul_of_one_le_right hsum hone
  have k2 : c * q * X ≤ (c * g + f) * y * q := by
    have i1 := mul_le_mul_of_nonneg_left hbase (mul_nonneg hc0 hq0.le)
    have i2 : 0 ≤ f * y * q := mul_nonneg (mul_nonneg hfarc hm40) hq0.le
    linarith
  have k3 := mul_le_mul_of_nonneg_right k2 hB₃
  have k4 : (c * q * B₃ + w * B₂) * (X * T) = (c * q * X * B₃ + X * w * B₂) * T := by ring
  rw [k4] at k1
  exact k1.trans (mul_le_mul_of_nonneg_right (by linarith) t0)

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

omit [∀ μ, NeZero (N μ)] in
/-- An exponential of the distance in the unit of the coarse box under the power weight. -/
theorem exp_tail_le_pairPow {γ : ℝ} (hγ : 0 < γ) (m : ℕ) (x p : Site4D N) :
    Real.exp (-(4 * γ * ((siteInfDist x p : ℝ) / 2 ^ m))) ≤
      powExpConst 20 (4 * γ / 2 ^ m) * pairPow 20 x p := by
  have hd : (0 : ℝ) ≤ siteInfDist x p := Nat.cast_nonneg _
  have h1 := one_add_pow_le_exp 20 (by positivity : 0 < 4 * γ / 2 ^ m) hd
  have e : 4 * γ * ((siteInfDist x p : ℝ) / 2 ^ m) = 4 * γ / 2 ^ m * siteInfDist x p := by ring
  have hP : (0 : ℝ) < (1 + (siteInfDist x p : ℝ)) ^ 20 := by positivity
  unfold pairPow
  rw [e, ← div_eq_mul_inv, le_div_iff₀ hP, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _),
    mul_comm (Real.exp _)]
  exact h1

omit [∀ μ, NeZero (N μ)] in
/-- The tree form of three fine places against the one of their coarse distances. -/
theorem treeW_le_treeD {m : ℕ} {p₁ p₂ p₃ : Site4D N} {D₁₂ D₁₃ D₂₃ : ℝ} (n₁₂ : 0 ≤ D₁₂)
    (n₁₃ : 0 ≤ D₁₃) (n₂₃ : 0 ≤ D₂₃) (d₁₂ : D₁₂ ≤ (siteInfDist p₁ p₂ : ℝ) / 2 ^ m + 1)
    (d₁₃ : D₁₃ ≤ (siteInfDist p₁ p₃ : ℝ) / 2 ^ m + 1)
    (d₂₃ : D₂₃ ≤ (siteInfDist p₂ p₃ : ℝ) / 2 ^ m + 1) :
    treeW 20 p₁ p₂ p₃ ≤ 2 ^ 40 * treeD D₁₂ D₁₃ D₂₃ := by
  have hL : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have key : ∀ (p q : Site4D N) (D : ℝ), 0 ≤ D → D ≤ (siteInfDist p q : ℝ) / 2 ^ m + 1 →
      pairPow 20 p q ≤ 2 ^ 20 * ((1 + D) ^ 20)⁻¹ := fun p q D hD h ↦ by
    have hd : (0 : ℝ) ≤ siteInfDist p q := Nat.cast_nonneg _
    have h1 : (siteInfDist p q : ℝ) / 2 ^ m ≤ siteInfDist p q := div_le_self hd hL
    unfold pairPow
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 20
  have a := key p₁ p₂ D₁₂ n₁₂ d₁₂
  have b := key p₁ p₃ D₁₃ n₁₃ d₁₃
  have c := key p₂ p₃ D₂₃ n₂₃ d₂₃
  have a0 := (pairPow_pos 20 p₁ p₂).le
  have b0 := (pairPow_pos 20 p₁ p₃).le
  have c0 := (pairPow_pos 20 p₂ p₃).le
  have k1 := mul_le_mul a b b0 (a0.trans a)
  have k2 := mul_le_mul a c c0 (a0.trans a)
  have k3 := mul_le_mul b c c0 (b0.trans b)
  have e : 2 ^ 40 * treeD D₁₂ D₁₃ D₂₃ =
      2 ^ 20 * ((1 + D₁₂) ^ 20)⁻¹ * (2 ^ 20 * ((1 + D₁₃) ^ 20)⁻¹) +
        2 ^ 20 * ((1 + D₁₂) ^ 20)⁻¹ * (2 ^ 20 * ((1 + D₂₃) ^ 20)⁻¹) +
        2 ^ 20 * ((1 + D₁₃) ^ 20)⁻¹ * (2 ^ 20 * ((1 + D₂₃) ^ 20)⁻¹) := by
    unfold treeD
    ring
  rw [e]
  unfold treeW
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]

/-- **THREE LIFTS WITH GAUGE FUNCTIONS AT ANY DISTANCE FROM ONE ANOTHER**, the bound without the
    weights, from the local bound of the third order with the tree form. -/
theorem abs_rightDers_three_gauged_near [FiniteDimensional ℝ E] {n₀ Λ : ℝ} (hn₀ : 1 ≤ n₀)
    {m : ℕ} (hm12 : 12 ≤ m) (hN : ∀ μ, 2 ^ m * n₀ ≤ (N μ : ℝ))
    (hΛ : ∀ μ, (N μ : ℝ) ≤ Λ * (2 ^ m * n₀)) {A S G γ : ℝ} (hA : 0 < A) (hS : 0 ≤ S)
    (hG : 0 ≤ G) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64) {p₁ p₂ p₃ : Site4D N}
    {v₁ v₂ v₃ : Link4D N → ℝ} {χ₁ χ₂ χ₃ : Site4D N → ℝ} (h₁ : GaugedLift m A S G γ p₁ v₁ χ₁)
    (h₂ : GaugedLift m A S G γ p₂ v₂ χ₂) (h₃ : GaugedLift m A S G γ p₃ v₃ χ₃)
    {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M} (hF : GaugeFun F S₀ T₀)
    {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U') (j : E →ₗᵢ[ℝ] M) (hj : ∀ a, j a ∈ T₀)
    (hr : ∀ e, ‖U e - 1‖ ≤ treeRadius A S G γ Λ m) {B₂ B₃ : ℝ} (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hb2 : ∀ e₀, BoundTwo F T₀ U e₀ fun e ↦ B₂ * distPow 20 (e.1 - e₀.1))
    (hb3 : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦ B₃ * treeW 20 e₀.1 e.1 e'.1) {c₁ c₂ c₃ : E}
    (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1) (hc₃ : ‖c₃‖ ≤ 1) :
    |rightDers [fun ℓ ↦ j (liftDir v₁ χ₁ c₁ ℓ), fun ℓ ↦ j (liftDir v₂ χ₂ c₂ ℓ),
        fun ℓ ↦ j (liftDir v₃ χ₃ c₃ ℓ)] F U| ≤
      9135 * 129 ^ 2 * A ^ 3 * (1 / 2) ^ m * B₃ + treeLowNumber A G ((1 / 2) ^ m) Λ * B₂ := by
  have hn00 : 0 < n₀ := zero_lt_one.trans_le hn₀
  have hL0 : (0 : ℝ) < 2 ^ m := by positivity
  have hside : 0 < 2 ^ m * n₀ := mul_pos hL0 hn00
  have hΛ0 : 0 ≤ Λ := aspect_nonneg hside hΛ
  set q : ℝ := (1 / 2) ^ m with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 / 4096 := by
    have h1 : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ 12 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm12
    calc q ≤ (1 / 2) ^ 12 := h1
      _ = 1 / 4096 := by norm_num
  have hqL : q * 2 ^ m = 1 := by
    rw [hq, ← mul_pow]
    norm_num
  have hqn : 1 ≤ q * (2 ^ m * n₀) := by
    rw [← mul_assoc, hqL, one_mul]
    exact hn₀
  set r := treeRadius A S G γ Λ m with hrd
  have hr0 : 0 < r := treeRadius_pos hA hΛ0 hG S γ m
  have hr1 : r ≤ q / 2048 := min_le_left _ _
  have hX0 : 0 ≤ 4 * (2 * Λ + 3) * √(A / q * liftSum S γ m) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hr2 : r ≤ A * q / (256 * (4 * (2 * Λ + 3) * √(A / q * liftSum S γ m) + G + 1)) :=
    min_le_right _ _
  have hdef : ∀ x : Site4D N, defectSum (distPow 10) (fun _ ↦ r) x ≤ q := by
    intro x
    have h2 : (2 : ℝ) ^ m ≤ 2 ^ m * n₀ := le_mul_of_one_le_right hL0.le hn₀
    have h3 : (2 : ℝ) ≤ 2 ^ m := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := pow_le_pow_right₀ one_le_two (by omega)
    refine (defectSum_distPow_le le_rfl hr0.le (h3.trans h2) hN x).trans ?_
    have h4 : 1536 / (2 ^ m * n₀) ^ 2 ≤ 1536 * q ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h5 := pow_le_pow_left₀ hL0.le h2 2
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 1536 * q ^ 2)
      have h7 : 1536 * q ^ 2 * (2 ^ m) ^ 2 = 1536 := by
        calc 1536 * q ^ 2 * (2 ^ m) ^ 2 = 1536 * (q * 2 ^ m) ^ 2 := by ring
          _ = 1536 := by rw [hqL]; norm_num
      linarith
    have h5 : 1536 * q ^ 2 ≤ q / 2 := by
      have h6 := mul_le_mul_of_nonneg_left hq1 hq0.le
      linarith [sq q]
    linarith
  have hrq : 8 * r * (4 * (2 * Λ + 3) * √(A / q * liftSum S γ m) + G) ≤ A * q / 32 := by
    set X := 4 * (2 * Λ + 3) * √(A / q * liftSum S γ m) with hX
    have h1 : 8 * r * (X + G) ≤ 8 * r * (X + G + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : r * (256 * (X + G + 1)) ≤ A * q := (le_div_iff₀ (by positivity)).mp hr2
    linarith
  have hb2' : ∀ e₀, BoundTwo F T₀ U e₀ fun e ↦ B₂ * distPow 10 (e.1 - e₀.1) := fun e₀ ↦
    boundTwo_of_weight_le (hb2 e₀) fun e ↦
      mul_le_mul_of_nonneg_left (distPow_anti (by norm_num) _) hB₂
  have hb3' : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦
      3 * B₃ * (distPow 10 (e.1 - e₀.1) * distPow 10 (e'.1 - e₀.1)) := fun e₀ ↦
    boundThree_of_weight_le (hb3 e₀) fun e e' ↦ by
      rw [distPow_sub_eq, distPow_sub_eq]
      have h1 : treeW 20 e₀.1 e.1 e'.1 ≤ 3 * (pairPow 10 e₀.1 e.1 * pairPow 10 e₀.1 e'.1) :=
        treeW_le_prod 10 e₀.1 e.1 e'.1
      refine (mul_le_mul_of_nonneg_left h1 hB₃).trans (le_of_eq ?_)
      ring
  have hmain := abs_rightDers_three_le_contract_near hF hU j hj hr hq0
    (hq1.trans (by norm_num)) hqn hN hΛ (fun z ↦ distPow_nonneg 10 z) hB₂
    (mul_nonneg (by norm_num) hB₃ : 0 ≤ 3 * B₃) hq0.le le_rfl hb2' hb3' hdef
    (fieldSizes_smul_vec h₂.size hc₂) (fieldSizes_smul_vec h₃.size hc₃)
    (fieldSizes_smul_vec h₁.size hc₁) (gaugedLift_sum_le h₂ hS hγ hγ1 hc₂)
    (gaugedLift_sum_le h₃ hS hγ hγ1 hc₃) (gaugedLift_sum_le h₁ hS hγ hγ1 hc₁)
    (gaugedLift_gauge_le h₂ hc₂) (gaugedLift_gauge_le h₃ hc₃) (gaugedLift_gauge_le h₁ hc₁) hrq
  rw [← liftDir_eq, ← liftDir_eq, ← liftDir_eq] at hmain
  refine hmain.trans ?_
  have hW := sum_distPow_mul_centredNorm_le (N := N) (by norm_num : 7 ≤ 10)
  have hW0 : 0 ≤ ∑ z : Site4D N, distPow 10 z * centredNorm z :=
    Finset.sum_nonneg fun z _ ↦ mul_nonneg (distPow_nonneg 10 z) (centredNorm_nonneg z)
  have hV := sum_distPow_le (N := N) (by norm_num : 6 ≤ 10)
  have hB := sum_belowWeight_distPow_le (N := N) (by norm_num : 8 ≤ 10) hr0.le
    (by linarith : r ≤ 1)
  have hAq : 0 ≤ A / q := by positivity
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ hB₂)
  · have h1 : ((∑ z : Site4D N, distPow 10 z * centredNorm z) + 1) ^ 2 ≤ 129 ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc 3045 * ((∑ z : Site4D N, distPow 10 z * centredNorm z) + 1) ^ 2 * A ^ 3 * q *
          (3 * B₃)
        = ((∑ z : Site4D N, distPow 10 z * centredNorm z) + 1) ^ 2 *
            (3045 * A ^ 3 * q * (3 * B₃)) := by ring
      _ ≤ 129 ^ 2 * (3045 * A ^ 3 * q * (3 * B₃)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 9135 * 129 ^ 2 * A ^ 3 * q * B₃ := by ring
  · unfold lowOrderConst treeLowNumber
    exact add_le_add (mul_le_mul_of_nonneg_left hB (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by norm_num)) (by positivity))

/-- **THREE LIFTS WITH GAUGE FUNCTIONS, THE BOUND WITH THE TREE FORM OF THE COARSE DISTANCES.** -/
theorem abs_rightDers_three_gauged_le [FiniteDimensional ℝ E] {n₀ Λ : ℝ} (hn₀ : 1 ≤ n₀)
    {m : ℕ} (hm12 : 12 ≤ m) (hN : ∀ μ, 2 ^ m * n₀ ≤ (N μ : ℝ))
    (hΛ : ∀ μ, (N μ : ℝ) ≤ Λ * (2 ^ m * n₀)) {A S G γ : ℝ} (hA : 0 < A) (hS : 0 ≤ S)
    (hG : 0 ≤ G) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64) {p₁ p₂ p₃ : Site4D N}
    {v₁ v₂ v₃ : Link4D N → ℝ} {χ₁ χ₂ χ₃ : Site4D N → ℝ} (h₁ : GaugedLift m A S G γ p₁ v₁ χ₁)
    (h₂ : GaugedLift m A S G γ p₂ v₂ χ₂) (h₃ : GaugedLift m A S G γ p₃ v₃ χ₃)
    {D₁₂ D₁₃ D₂₃ : ℝ} (n₁₂ : 0 ≤ D₁₂) (n₁₃ : 0 ≤ D₁₃) (n₂₃ : 0 ≤ D₂₃)
    (t₁₂ : D₁₂ ≤ D₁₃ + D₂₃) (t₁₃ : D₁₃ ≤ D₁₂ + D₂₃) (t₂₃ : D₂₃ ≤ D₁₂ + D₁₃)
    (d₁₂ : D₁₂ ≤ (siteInfDist p₁ p₂ : ℝ) / 2 ^ m + 1)
    (d₁₃ : D₁₃ ≤ (siteInfDist p₁ p₃ : ℝ) / 2 ^ m + 1)
    (d₂₃ : D₂₃ ≤ (siteInfDist p₂ p₃ : ℝ) / 2 ^ m + 1)
    {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M} (hF : GaugeFun F S₀ T₀)
    {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U') (j : E →ₗᵢ[ℝ] M) (hj : ∀ a, j a ∈ T₀)
    (hr : ∀ e, ‖U e - 1‖ ≤ treeRadius A S G γ Λ m) {B₂ B₃ : ℝ} (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hb2 : ∀ e₀, BoundTwo F T₀ U e₀ fun e ↦ B₂ * distPow 20 (e.1 - e₀.1))
    (hb3 : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦ B₃ * treeW 20 e₀.1 e.1 e'.1) {c₁ c₂ c₃ : E}
    (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1) (hc₃ : ‖c₃‖ ≤ 1) :
    |rightDers [fun ℓ ↦ j (liftDir v₁ χ₁ c₁ ℓ), fun ℓ ↦ j (liftDir v₂ χ₂ c₂ ℓ),
        fun ℓ ↦ j (liftDir v₃ χ₃ c₃ ℓ)] F U| ≤
      (treeFactor A S γ m * B₃ + treeLow A G γ Λ m * B₂) * treeD D₁₂ D₁₃ D₂₃ := by
  have hΛ0 : 0 ≤ Λ := aspect_nonneg (mul_pos (by positivity) (zero_lt_one.trans_le hn₀)) hΛ
  have hq0 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hfarc := farConst_nonneg hS hγ
  have hpm : (1 : ℝ) ≤ (1 + m) ^ 40 := one_le_pow₀ (by linarith)
  have t0 := (treeD_pos n₁₂ n₁₃ n₂₃).le
  have hlown := treeLowNumber_nonneg hA.le hG hq0.le hΛ0
  have hD₀0 : 0 ≤ 256 / γ * (m : ℝ) := by positivity
  have hlow0 : 0 ≤ treeLow A G γ Λ m * B₂ := by
    unfold treeLow
    positivity
  have hnum : 0 ≤ 9135 * 129 ^ 2 * A ^ 3 * (1 + 256 / γ) ^ 40 := by positivity
  by_cases hfar : 256 / γ * m ≤ D₁₂ ∨ 256 / γ * m ≤ D₁₃ ∨ 256 / γ * m ≤ D₂₃
  · -- one of the three coarse distances is long
    have k := sum_tree_tails_far hS hγ hγ1 (by omega : 1 ≤ m) (fun e ↦ norm_nonneg _)
      (fun e ↦ norm_nonneg _) (fun e ↦ norm_nonneg _) (gaugedLift_whole_le h₁ j hc₁)
      (gaugedLift_whole_le h₂ j hc₂) (gaugedLift_whole_le h₃ j hc₃) n₁₂ n₁₃ n₂₃ t₁₂ t₁₃ t₂₃
      d₁₂ d₁₃ d₂₃ hfar
    refine (abs_rightDers_three_le_treeSum hF.smooth hb3 (fun e ↦ hj _) (fun e ↦ hj _)
      fun e ↦ hj _).trans ((mul_le_mul_of_nonneg_left k hB₃).trans ?_)
    have a1 : farConst S γ * (1 / 2) ^ m ≤ treeFactor A S γ m := by
      unfold treeFactor
      refine mul_le_mul_of_nonneg_right ?_ hq0.le
      have h1 := le_mul_of_one_le_right (add_nonneg hnum hfarc) hpm
      linarith
    have a2 := mul_le_mul_of_nonneg_right a1 hB₃
    calc B₃ * (farConst S γ * (1 / 2) ^ m * treeD D₁₂ D₁₃ D₂₃)
        = farConst S γ * (1 / 2) ^ m * B₃ * treeD D₁₂ D₁₃ D₂₃ := by ring
      _ ≤ (treeFactor A S γ m * B₃ + treeLow A G γ Λ m * B₂) * treeD D₁₂ D₁₃ D₂₃ :=
          mul_le_mul_of_nonneg_right (by linarith) t0
  · -- the three coarse distances are short
    rw [not_or, not_or, not_le, not_le, not_le] at hfar
    obtain ⟨f1, f2, -⟩ := hfar
    have k := abs_rightDers_three_gauged_near hn₀ hm12 hN hΛ hA hS hG hγ hγ1 h₁ h₂ h₃ hF hU j hj
      hr hB₂ hB₃ hb2 hb3 hc₁ hc₂ hc₃
    exact k.trans (near_number_le hA hS hG hγ hΛ0 m hB₂ hB₃ n₁₂ n₁₃ n₂₃ f1.le f2.le)

/-- **THE THIRD ORDER AT THE NEXT LEVEL WITH THE TREE FORM OF THE COARSE DISTANCES, ALONG FIELDS
    THAT DIFFER FROM THE LIFTS UNDER THE POWER WEIGHT.** -/
theorem abs_rightDers_three_tree_le [FiniteDimensional ℝ E] {n₀ Λ : ℝ} (hn₀ : 1 ≤ n₀)
    {m : ℕ} (hm12 : 12 ≤ m) (hN : ∀ μ, 2 ^ m * n₀ ≤ (N μ : ℝ))
    (hΛ : ∀ μ, (N μ : ℝ) ≤ Λ * (2 ^ m * n₀)) {A S G γ : ℝ} (hA : 0 < A) (hS : 0 ≤ S)
    (hG : 0 ≤ G) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 64) {p₁ p₂ p₃ : Site4D N}
    {v₁ v₂ v₃ : Link4D N → ℝ} {χ₁ χ₂ χ₃ : Site4D N → ℝ} (h₁ : GaugedLift m A S G γ p₁ v₁ χ₁)
    (h₂ : GaugedLift m A S G γ p₂ v₂ χ₂) (h₃ : GaugedLift m A S G γ p₃ v₃ χ₃)
    {D₁₂ D₁₃ D₂₃ : ℝ} (n₁₂ : 0 ≤ D₁₂) (n₁₃ : 0 ≤ D₁₃) (n₂₃ : 0 ≤ D₂₃)
    (t₁₂ : D₁₂ ≤ D₁₃ + D₂₃) (t₁₃ : D₁₃ ≤ D₁₂ + D₂₃) (t₂₃ : D₂₃ ≤ D₁₂ + D₁₃)
    (d₁₂ : D₁₂ ≤ (siteInfDist p₁ p₂ : ℝ) / 2 ^ m + 1)
    (d₁₃ : D₁₃ ≤ (siteInfDist p₁ p₃ : ℝ) / 2 ^ m + 1)
    (d₂₃ : D₂₃ ≤ (siteInfDist p₂ p₃ : ℝ) / 2 ^ m + 1)
    {F : (Link4D N → M) → ℝ} {S₀ : Set M} {T₀ : Submodule ℝ M} (hF : GaugeFun F S₀ T₀)
    {U U' : Link4D N → M} (hU : GroupField S₀ T₀ U U') (j : E →ₗᵢ[ℝ] M) (hj : ∀ a, j a ∈ T₀)
    (hr : ∀ e, ‖U e - 1‖ ≤ treeRadius A S G γ Λ m) {B₂ B₃ : ℝ} (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hb2 : ∀ e₀, BoundTwo F T₀ U e₀ fun e ↦ B₂ * distPow 20 (e.1 - e₀.1))
    (hb3 : ∀ e₀, BoundThree F T₀ U e₀ fun e e' ↦ B₃ * treeW 20 e₀.1 e.1 e'.1) {c₁ c₂ c₃ : E}
    (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1) (hc₃ : ‖c₃‖ ≤ 1) {W₁ W₂ W₃ : Link4D N → M}
    (hW₁ : ∀ e, W₁ e ∈ T₀) (hW₂ : ∀ e, W₂ e ∈ T₀) (hW₃ : ∀ e, W₃ e ∈ T₀) {η : ℝ} (hη : 0 ≤ η)
    (s₁ : ∀ ℓ, ‖W₁ ℓ - j (liftDir v₁ χ₁ c₁ ℓ)‖ ≤ η * pairPow 20 ℓ.1 p₁)
    (s₂ : ∀ ℓ, ‖W₂ ℓ - j (liftDir v₂ χ₂ c₂ ℓ)‖ ≤ η * pairPow 20 ℓ.1 p₂)
    (s₃ : ∀ ℓ, ‖W₃ ℓ - j (liftDir v₃ χ₃ c₃ ℓ)‖ ≤ η * pairPow 20 ℓ.1 p₃) :
    |rightDers [W₁, W₂, W₃] F U| ≤
      ((treeFactor A S γ m + treeErr S γ η m) * B₃ + treeLow A G γ Λ m * B₂) *
        treeD D₁₂ D₁₃ D₂₃ := by
  have hK := wholeNum_nonneg hS hγ m
  have hT : 0 ≤ 2 ^ m * S := by positivity
  have whole : ∀ {p : Site4D N} {v : Link4D N → ℝ} {χ : Site4D N → ℝ} {c : E},
      GaugedLift m A S G γ p v χ → ‖c‖ ≤ 1 →
      ∀ ℓ, ‖j (liftDir v χ c ℓ)‖ ≤ wholeNum S γ m * pairPow 20 ℓ.1 p := fun {p v χ c} h hc ℓ ↦ by
    refine (gaugedLift_whole_le h j hc ℓ).trans
      ((mul_le_mul_of_nonneg_left (exp_tail_le_pairPow hγ m ℓ.1 p) hT).trans (le_of_eq ?_))
    unfold wholeNum
    ring
  have k1 := abs_rightDers_three_gauged_le hn₀ hm12 hN hΛ hA hS hG hγ hγ1 h₁ h₂ h₃ n₁₂ n₁₃ n₂₃
    t₁₂ t₁₃ t₂₃ d₁₂ d₁₃ d₂₃ hF hU j hj hr hB₂ hB₃ hb2 hb3 hc₁ hc₂ hc₃
  have k2 := abs_rightDers_three_sub_le (U := U) hF.smooth (by norm_num : 6 ≤ 20) hB₃ hb3 hW₁
    hW₂ hW₃ (fun e ↦ hj _) (fun e ↦ hj _) (fun e ↦ hj _) hK hη (whole h₁ hc₁) (whole h₂ hc₂)
    (whole h₃ hc₃) s₁ s₂ s₃
  have k3 := treeW_le_treeD n₁₂ n₁₃ n₂₃ d₁₂ d₁₃ d₂₃
  have hnn : 0 ≤ 3 * η * (wholeNum S γ m + η) ^ 2 * treeConv 20 * B₃ := by
    have := (treeConv_pos 20).le
    positivity
  have k4 : 3 * η * (wholeNum S γ m + η) ^ 2 * treeConv 20 * B₃ * treeW 20 p₁ p₂ p₃ ≤
      treeErr S γ η m * B₃ * treeD D₁₂ D₁₃ D₂₃ := by
    refine (mul_le_mul_of_nonneg_left k3 hnn).trans (le_of_eq ?_)
    unfold treeErr
    ring
  set P := rightDers [W₁, W₂, W₃] F U with hP
  set Q := rightDers [fun ℓ ↦ j (liftDir v₁ χ₁ c₁ ℓ), fun ℓ ↦ j (liftDir v₂ χ₂ c₂ ℓ),
    fun ℓ ↦ j (liftDir v₃ χ₃ c₃ ℓ)] F U with hQ
  have k5 : |P| ≤ |Q| + |P - Q| := by
    have h1 := abs_add_le Q (P - Q)
    rwa [add_sub_cancel] at h1
  have e : ((treeFactor A S γ m + treeErr S γ η m) * B₃ + treeLow A G γ Λ m * B₂) *
      treeD D₁₂ D₁₃ D₂₃ = (treeFactor A S γ m * B₃ + treeLow A G γ Λ m * B₂) *
        treeD D₁₂ D₁₃ D₂₃ + treeErr S γ η m * B₃ * treeD D₁₂ D₁₃ D₂₃ := by ring
  rw [e]
  linarith [k2.trans k4]

end Main

section Factor

theorem farConst_eq (S γ : ℝ) : farConst S γ = S ^ 3 * farConst 1 γ := by
  unfold farConst
  ring

/-- **THE FACTOR OF THE THIRD ORDER GOES TO ZERO WITH THE NUMBER OF THE BLOCK STEPS**, for lifts
    whose tail has a size of the first order in that number. -/
theorem exists_treeFactor_le {A s₀ γ ε : ℝ} (hA : 0 < A) (hs : 0 ≤ s₀) (hγ : 0 < γ)
    (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → treeFactor A (s₀ * (1 + 24 * m)) γ m ≤ ε := by
  set C := 9135 * 129 ^ 2 * A ^ 3 * (1 + 256 / γ) ^ 40 + (24 * s₀) ^ 3 * farConst 1 γ with hC
  have hf := farConst_nonneg (S := 1) zero_le_one hγ
  have hC0 : 0 ≤ C := by positivity
  have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 43 * (1 / 2) ^ (n + 1))
      Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ (n : ℝ) ^ 43 * (1 / 2) ^ n) 1).mpr
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one 43 (by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        norm_num))
  have h2 := h1.const_mul (2 * C)
  rw [mul_zero] at h2
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (h2.eventually (gt_mem_nhds hε))
  refine ⟨m₀, fun m hm ↦ le_trans ?_ (hm₀ m hm).le⟩
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hq0 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have e1 : (1 : ℝ) ≤ (1 + m) ^ 3 := one_le_pow₀ (by linarith)
  have e2 : (s₀ * (1 + 24 * m)) ^ 3 ≤ (24 * s₀) ^ 3 * (1 + m) ^ 3 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have h3 := mul_nonneg hs hm0
    linarith
  unfold treeFactor
  rw [farConst_eq]
  have hnum : 0 ≤ 9135 * 129 ^ 2 * A ^ 3 * (1 + 256 / γ) ^ 40 := by positivity
  have e3 : 9135 * 129 ^ 2 * A ^ 3 * (1 + 256 / γ) ^ 40 +
      (s₀ * (1 + 24 * m)) ^ 3 * farConst 1 γ ≤ C * (1 + m) ^ 3 := by
    have h3 := le_mul_of_one_le_right hnum e1
    have h4 := mul_le_mul_of_nonneg_right e2 hf
    rw [hC, add_mul]
    linarith
  have e4 : 0 ≤ (1 + (m : ℝ)) ^ 40 * (1 / 2) ^ m := by positivity
  calc (9135 * 129 ^ 2 * A ^ 3 * (1 + 256 / γ) ^ 40 +
        (s₀ * (1 + 24 * m)) ^ 3 * farConst 1 γ) * (1 + m) ^ 40 * (1 / 2) ^ m
      = (9135 * 129 ^ 2 * A ^ 3 * (1 + 256 / γ) ^ 40 +
          (s₀ * (1 + 24 * m)) ^ 3 * farConst 1 γ) * ((1 + m) ^ 40 * (1 / 2) ^ m) := by ring
    _ ≤ C * (1 + m) ^ 3 * ((1 + m) ^ 40 * (1 / 2) ^ m) :=
        mul_le_mul_of_nonneg_right e3 e4
    _ = 2 * C * (((m + 1 : ℕ) : ℝ) ^ 43 * (1 / 2) ^ (m + 1)) := by
        rw [pow_succ (1 / 2 : ℝ) m]
        push_cast
        ring

end Factor

end

end Aperanton.ThirdOrderOfALevelInTheTreeFormOfTheDistancesAlongLiftsWithGaugeFunctions4D
