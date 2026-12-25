/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D

/-!
# Sum rules of the two regularity predicates of exponentially coupled layers

Namespace `Aperanton.SumRulesOfTheTwoRegularityPredicatesOfExponentiallyCoupledLayers4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The two predicates of root 925 on functions of the flat box `[a, b]^(flatDim D M)` of the layers
`0, …, M`: `ExpLayerCrossLipOn D a b ℓ₀ γ M W` (the mixed second difference of `W` under a move
of the layer `i` and a move of the layer `j < i` is at most `ℓ₀ γ^(i - j - 1)` times the two
moves) and `ExpLayerForceLipOn D a b Λ₀ γ M h` (the change of `h` under a move of the layer `k`
is at most `Λ₀ γ^k` times the move).

## What it proves

For each of the two predicates, at one rate `γ`:

* the constant may be raised (`expLayerCross_mono`, `expLayerForce_mono`, for `0 ≤ γ`), and the
  rate may be raised (`expLayerCross_mono_rate`, `expLayerForce_mono_rate`, for a constant that
  is not negative and `0 ≤ γ ≤ γ'`);
* a sum has the sum of the constants (`expLayerCross_add`, `expLayerForce_add`), a difference
  too (`expLayerCross_sub`, `expLayerForce_sub`);
* the multiple by a real `c` has the constant `|c|` times the constant
  (`expLayerCross_const_mul`, `expLayerForce_const_mul`), the negative has the same constant
  (`expLayerCross_neg`, `expLayerForce_neg`);
* an added constant changes nothing (`expLayerCross_add_const`, `expLayerForce_add_const`), and
  a constant function has the constant zero (`expLayerCross_const`, `expLayerForce_const`).

## From which hypotheses

The two predicates of the summands, at one box and one rate. The rules of the sums, the
differences, the multiples, the negatives and the added constants ask nothing of `γ` and nothing
of the signs of the constants.

## The row in the library

`MidConvexOn.add` and `MidConvexOn.mono` (root 868) are the rules of the modulus of
midpoint convexity. For the two predicates of the layers the library held one rule, the convex
combination of two potentials with one constant, as a private lemma inside root 925.

## The controls

With `c = 0` the multiple is the constant function zero and the rule gives the constant zero;
`expLayerCross_sub` of a potential with itself gives the constant `2 ℓ₀` for the function zero:
the rules bound, they do not compute the least constant.

## The field it works towards

The three properties that the ratio of the chart means of an annulus at two exteriors asks of the
chart potential of a level (root 2536): the potential of a level is a sum (the part of the
kernel, the second-order part, a remainder), and the properties of a sum are read from those of
its summands by these rules and by `MidConvexOn.add`. For the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the end theorems in the form
of root 2374. The properties of the summands are hypotheses here.

## The names it supplies

`expLayerCross_mono`; `expLayerCross_mono_rate`; `expLayerCross_add`; `expLayerCross_sub`;
`expLayerCross_const_mul`; `expLayerCross_neg`; `expLayerCross_add_const`;
`expLayerCross_const`; `expLayerForce_mono`; `expLayerForce_mono_rate`; `expLayerForce_add`;
`expLayerForce_sub`; `expLayerForce_const_mul`; `expLayerForce_neg`;
`expLayerForce_add_const`; `expLayerForce_const`.

## The domain of the statements

Every sequence of dimensions `D`, every `a`, `b`, every number of layers `M`.
-/

set_option autoImplicit false

namespace Aperanton.SumRulesOfTheTwoRegularityPredicatesOfExponentiallyCoupledLayers4D

noncomputable section

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.LocalLipschitzL2PoincareOnBox4D
open Aperanton.ConditionalMeanLocalSlopeOnBox4D
open Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
open Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D

/-! ## Mixed differences and differences of real numbers -/

private lemma abs_mixed_add_le {a11 a01 a10 a00 b11 b01 b10 b00 A B : ℝ}
    (ha : |(a11 - a01) - (a10 - a00)| ≤ A) (hb : |(b11 - b01) - (b10 - b00)| ≤ B) :
    |((a11 + b11) - (a01 + b01)) - ((a10 + b10) - (a00 + b00))| ≤ A + B := by
  have heq : ((a11 + b11) - (a01 + b01)) - ((a10 + b10) - (a00 + b00)) =
      ((a11 - a01) - (a10 - a00)) + ((b11 - b01) - (b10 - b00)) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

private lemma abs_mixed_neg_le {a11 a01 a10 a00 A : ℝ}
    (ha : |(a11 - a01) - (a10 - a00)| ≤ A) :
    |(-a11 - -a01) - (-a10 - -a00)| ≤ A := by
  have heq : (-a11 - -a01) - (-a10 - -a00) = -((a11 - a01) - (a10 - a00)) := by ring
  rw [heq, abs_neg]
  exact ha

private lemma abs_mixed_sub_le {a11 a01 a10 a00 b11 b01 b10 b00 A B : ℝ}
    (ha : |(a11 - a01) - (a10 - a00)| ≤ A) (hb : |(b11 - b01) - (b10 - b00)| ≤ B) :
    |((a11 - b11) - (a01 - b01)) - ((a10 - b10) - (a00 - b00))| ≤ A + B := by
  have heq : ((a11 - b11) - (a01 - b01)) - ((a10 - b10) - (a00 - b00)) =
      ((a11 - a01) - (a10 - a00)) + -((b11 - b01) - (b10 - b00)) := by ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add ha hb

private lemma abs_mixed_const_mul_le {a11 a01 a10 a00 A : ℝ} (c : ℝ)
    (ha : |(a11 - a01) - (a10 - a00)| ≤ A) :
    |(c * a11 - c * a01) - (c * a10 - c * a00)| ≤ |c| * A := by
  have heq : (c * a11 - c * a01) - (c * a10 - c * a00) =
      c * ((a11 - a01) - (a10 - a00)) := by ring
  rw [heq, abs_mul]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg c)

private lemma abs_mixed_add_const_le {a11 a01 a10 a00 A : ℝ} (c : ℝ)
    (ha : |(a11 - a01) - (a10 - a00)| ≤ A) :
    |((a11 + c) - (a01 + c)) - ((a10 + c) - (a00 + c))| ≤ A := by
  have heq : ((a11 + c) - (a01 + c)) - ((a10 + c) - (a00 + c)) =
      (a11 - a01) - (a10 - a00) := by ring
  rw [heq]
  exact ha

private lemma abs_diff_add_le {a1 a0 b1 b0 A B : ℝ}
    (ha : |a1 - a0| ≤ A) (hb : |b1 - b0| ≤ B) :
    |(a1 + b1) - (a0 + b0)| ≤ A + B := by
  have heq : (a1 + b1) - (a0 + b0) = (a1 - a0) + (b1 - b0) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

private lemma abs_diff_sub_le {a1 a0 b1 b0 A B : ℝ}
    (ha : |a1 - a0| ≤ A) (hb : |b1 - b0| ≤ B) :
    |(a1 - b1) - (a0 - b0)| ≤ A + B := by
  have heq : (a1 - b1) - (a0 - b0) = (a1 - a0) + -(b1 - b0) := by ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add ha hb

private lemma abs_diff_neg_le {a1 a0 A : ℝ} (ha : |a1 - a0| ≤ A) :
    |-a1 - -a0| ≤ A := by
  have heq : -a1 - -a0 = -(a1 - a0) := by ring
  rw [heq, abs_neg]
  exact ha

private lemma abs_diff_const_mul_le {a1 a0 A : ℝ} (c : ℝ) (ha : |a1 - a0| ≤ A) :
    |c * a1 - c * a0| ≤ |c| * A := by
  have heq : c * a1 - c * a0 = c * (a1 - a0) := by ring
  rw [heq, abs_mul]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg c)

private lemma abs_diff_add_const_le {a1 a0 A : ℝ} (c : ℝ) (ha : |a1 - a0| ≤ A) :
    |(a1 + c) - (a0 + c)| ≤ A := by
  have heq : (a1 + c) - (a0 + c) = a1 - a0 := by ring
  rw [heq]
  exact ha

/-! ## The couplings of the layers -/

/-- The constant of the couplings of the layers may be raised. -/
theorem expLayerCross_mono {D : ℕ → ℕ} {a b ℓ₀ ℓ₀' γ : ℝ} {M : ℕ}
    {W : (Fin (flatDim D M) → ℝ) → ℝ} (h : ExpLayerCrossLipOn D a b ℓ₀ γ M W)
    (hℓ : ℓ₀ ≤ ℓ₀') (hγ0 : 0 ≤ γ) : ExpLayerCrossLipOn D a b ℓ₀' γ M W := by
  intro i j hji hiM z hz u u' hu hu' v v' hv hv'
  refine (h i j hji hiM z hz u u' hu hu' v v' hv hv').trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hℓ (pow_nonneg hγ0 (i - j - 1))) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

/-- The rate of the couplings of the layers may be raised. -/
theorem expLayerCross_mono_rate {D : ℕ → ℕ} {a b ℓ₀ γ γ' : ℝ} {M : ℕ}
    {W : (Fin (flatDim D M) → ℝ) → ℝ} (h : ExpLayerCrossLipOn D a b ℓ₀ γ M W)
    (hℓ : 0 ≤ ℓ₀) (hγ0 : 0 ≤ γ) (hγ : γ ≤ γ') : ExpLayerCrossLipOn D a b ℓ₀ γ' M W := by
  intro i j hji hiM z hz u u' hu hu' v v' hv hv'
  refine (h i j hji hiM z hz u u' hu hu' v v' hv hv').trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ0 hγ (i - j - 1)) hℓ) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

/-- The couplings of the layers of a sum: the constants add. -/
theorem expLayerCross_add {D : ℕ → ℕ} {a b ℓ₁ ℓ₂ γ : ℝ} {M : ℕ}
    {W₁ W₂ : (Fin (flatDim D M) → ℝ) → ℝ}
    (h₁ : ExpLayerCrossLipOn D a b ℓ₁ γ M W₁) (h₂ : ExpLayerCrossLipOn D a b ℓ₂ γ M W₂) :
    ExpLayerCrossLipOn D a b (ℓ₁ + ℓ₂) γ M (fun z ↦ W₁ z + W₂ z) := by
  intro i j hji hiM z hz u u' hu hu' v v' hv hv'
  refine (abs_mixed_add_le (h₁ i j hji hiM z hz u u' hu hu' v v' hv hv')
    (h₂ i j hji hiM z hz u u' hu hu' v v' hv hv')).trans (le_of_eq ?_)
  ring

/-- The couplings of the layers of a difference: the constants add. -/
theorem expLayerCross_sub {D : ℕ → ℕ} {a b ℓ₁ ℓ₂ γ : ℝ} {M : ℕ}
    {W₁ W₂ : (Fin (flatDim D M) → ℝ) → ℝ}
    (h₁ : ExpLayerCrossLipOn D a b ℓ₁ γ M W₁) (h₂ : ExpLayerCrossLipOn D a b ℓ₂ γ M W₂) :
    ExpLayerCrossLipOn D a b (ℓ₁ + ℓ₂) γ M (fun z ↦ W₁ z - W₂ z) := by
  intro i j hji hiM z hz u u' hu hu' v v' hv hv'
  refine (abs_mixed_sub_le (h₁ i j hji hiM z hz u u' hu hu' v v' hv hv')
    (h₂ i j hji hiM z hz u u' hu hu' v v' hv hv')).trans (le_of_eq ?_)
  ring

/-- The couplings of the layers of a multiple. -/
theorem expLayerCross_const_mul {D : ℕ → ℕ} {a b ℓ₀ γ : ℝ} {M : ℕ}
    {W : (Fin (flatDim D M) → ℝ) → ℝ} (h : ExpLayerCrossLipOn D a b ℓ₀ γ M W) (c : ℝ) :
    ExpLayerCrossLipOn D a b (|c| * ℓ₀) γ M (fun z ↦ c * W z) := by
  intro i j hji hiM z hz u u' hu hu' v v' hv hv'
  refine (abs_mixed_const_mul_le c (h i j hji hiM z hz u u' hu hu' v v' hv hv')).trans
    (le_of_eq ?_)
  ring

/-- The couplings of the layers of the negative. -/
theorem expLayerCross_neg {D : ℕ → ℕ} {a b ℓ₀ γ : ℝ} {M : ℕ}
    {W : (Fin (flatDim D M) → ℝ) → ℝ} (h : ExpLayerCrossLipOn D a b ℓ₀ γ M W) :
    ExpLayerCrossLipOn D a b ℓ₀ γ M (fun z ↦ -W z) := by
  intro i j hji hiM z hz u u' hu hu' v v' hv hv'
  exact abs_mixed_neg_le (h i j hji hiM z hz u u' hu hu' v v' hv hv')

/-- An added constant does not change the couplings of the layers. -/
theorem expLayerCross_add_const {D : ℕ → ℕ} {a b ℓ₀ γ : ℝ} {M : ℕ}
    {W : (Fin (flatDim D M) → ℝ) → ℝ} (h : ExpLayerCrossLipOn D a b ℓ₀ γ M W) (c : ℝ) :
    ExpLayerCrossLipOn D a b ℓ₀ γ M (fun z ↦ W z + c) := by
  intro i j hji hiM z hz u u' hu hu' v v' hv hv'
  exact abs_mixed_add_const_le c (h i j hji hiM z hz u u' hu hu' v v' hv hv')

/-- A constant function has the couplings zero. -/
theorem expLayerCross_const (D : ℕ → ℕ) (a b γ : ℝ) (M : ℕ) (c : ℝ) :
    ExpLayerCrossLipOn D a b 0 γ M (fun _ ↦ c) := by
  intro i j _ _ z _ u u' _ _ v v' _ _
  have h0 : |(c - c) - (c - c)| ≤
      0 * γ ^ (i - j - 1) * Real.sqrt (∑ q : Fin (D i), (u' q - u q) ^ 2) *
        Real.sqrt (∑ q : Fin (D j), (v' q - v q) ^ 2) := by
    simp
  exact h0

/-! ## The force of a layer -/

/-- The force constant may be raised. -/
theorem expLayerForce_mono {D : ℕ → ℕ} {a b Λ₀ Λ₀' γ : ℝ} {M : ℕ}
    {f : (Fin (flatDim D M) → ℝ) → ℝ} (h : ExpLayerForceLipOn D a b Λ₀ γ M f)
    (hΛ : Λ₀ ≤ Λ₀') (hγ0 : 0 ≤ γ) : ExpLayerForceLipOn D a b Λ₀' γ M f := by
  intro k hk z hz v v' hv hv'
  refine (h k hk z hz v v' hv hv').trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hΛ (pow_nonneg hγ0 k)) (Real.sqrt_nonneg _)

/-- The rate of the force may be raised. -/
theorem expLayerForce_mono_rate {D : ℕ → ℕ} {a b Λ₀ γ γ' : ℝ} {M : ℕ}
    {f : (Fin (flatDim D M) → ℝ) → ℝ} (h : ExpLayerForceLipOn D a b Λ₀ γ M f)
    (hΛ : 0 ≤ Λ₀) (hγ0 : 0 ≤ γ) (hγ : γ ≤ γ') : ExpLayerForceLipOn D a b Λ₀ γ' M f := by
  intro k hk z hz v v' hv hv'
  refine (h k hk z hz v v' hv hv').trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ0 hγ k) hΛ) (Real.sqrt_nonneg _)

/-- The force of a sum: the constants add. -/
theorem expLayerForce_add {D : ℕ → ℕ} {a b Λ₁ Λ₂ γ : ℝ} {M : ℕ}
    {f₁ f₂ : (Fin (flatDim D M) → ℝ) → ℝ}
    (h₁ : ExpLayerForceLipOn D a b Λ₁ γ M f₁) (h₂ : ExpLayerForceLipOn D a b Λ₂ γ M f₂) :
    ExpLayerForceLipOn D a b (Λ₁ + Λ₂) γ M (fun z ↦ f₁ z + f₂ z) := by
  intro k hk z hz v v' hv hv'
  refine (abs_diff_add_le (h₁ k hk z hz v v' hv hv') (h₂ k hk z hz v v' hv hv')).trans
    (le_of_eq ?_)
  ring

/-- The force of a difference: the constants add. -/
theorem expLayerForce_sub {D : ℕ → ℕ} {a b Λ₁ Λ₂ γ : ℝ} {M : ℕ}
    {f₁ f₂ : (Fin (flatDim D M) → ℝ) → ℝ}
    (h₁ : ExpLayerForceLipOn D a b Λ₁ γ M f₁) (h₂ : ExpLayerForceLipOn D a b Λ₂ γ M f₂) :
    ExpLayerForceLipOn D a b (Λ₁ + Λ₂) γ M (fun z ↦ f₁ z - f₂ z) := by
  intro k hk z hz v v' hv hv'
  refine (abs_diff_sub_le (h₁ k hk z hz v v' hv hv') (h₂ k hk z hz v v' hv hv')).trans
    (le_of_eq ?_)
  ring

/-- The force of a multiple. -/
theorem expLayerForce_const_mul {D : ℕ → ℕ} {a b Λ₀ γ : ℝ} {M : ℕ}
    {f : (Fin (flatDim D M) → ℝ) → ℝ} (h : ExpLayerForceLipOn D a b Λ₀ γ M f) (c : ℝ) :
    ExpLayerForceLipOn D a b (|c| * Λ₀) γ M (fun z ↦ c * f z) := by
  intro k hk z hz v v' hv hv'
  refine (abs_diff_const_mul_le c (h k hk z hz v v' hv hv')).trans (le_of_eq ?_)
  ring

/-- The force of the negative. -/
theorem expLayerForce_neg {D : ℕ → ℕ} {a b Λ₀ γ : ℝ} {M : ℕ}
    {f : (Fin (flatDim D M) → ℝ) → ℝ} (h : ExpLayerForceLipOn D a b Λ₀ γ M f) :
    ExpLayerForceLipOn D a b Λ₀ γ M (fun z ↦ -f z) := by
  intro k hk z hz v v' hv hv'
  exact abs_diff_neg_le (h k hk z hz v v' hv hv')

/-- An added constant does not change the force. -/
theorem expLayerForce_add_const {D : ℕ → ℕ} {a b Λ₀ γ : ℝ} {M : ℕ}
    {f : (Fin (flatDim D M) → ℝ) → ℝ} (h : ExpLayerForceLipOn D a b Λ₀ γ M f) (c : ℝ) :
    ExpLayerForceLipOn D a b Λ₀ γ M (fun z ↦ f z + c) := by
  intro k hk z hz v v' hv hv'
  exact abs_diff_add_const_le c (h k hk z hz v v' hv hv')

/-- A constant function has the force zero. -/
theorem expLayerForce_const (D : ℕ → ℕ) (a b γ : ℝ) (M : ℕ) (c : ℝ) :
    ExpLayerForceLipOn D a b 0 γ M (fun _ ↦ c) := by
  intro k _ z _ v v' _ _
  have h0 : |c - c| ≤ 0 * γ ^ k * Real.sqrt (∑ q : Fin (D k), (v' q - v q) ^ 2) := by
    simp
  exact h0

end

end Aperanton.SumRulesOfTheTwoRegularityPredicatesOfExponentiallyCoupledLayers4D
