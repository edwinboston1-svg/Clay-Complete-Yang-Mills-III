/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExponentiallyCoupledLayersNonnegativePickupRatioTwoExteriors4D
import Aperanton.SumRulesOfTheTwoRegularityPredicatesOfExponentiallyCoupledLayers4D

/-!
# The quotient of two pickups of the inner block of exponentially coupled layers

Namespace `Aperanton.QuotientOfTwoPickupsOfTheInnerBlockOfExponentiallyCoupledLayers4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The flat box `[a, b]^(flatDim D (m + 1 + r))` of the layers `0, …, m + 1 + r`, split by
`flatRangeSplitEquiv D m r` (root 925) into the inner block of the layers `m + 1, …, m + 1 + r`
and the outer block of the layers `0, …, m`; the mean `boxProbExpect`; the marginal potential
of the inner block `outerBlockMarginalNegLog`; the ratio of the means of a nonnegative function
of the inner block under the marginal potentials at two exteriors, with the exponent
`blockRatioOsc` (root 2520); the rule of the negative of a force (root 2546).

## What it defines

`flatInnerBlock D m r z`: the coordinates of the inner block of a flat vector `z`.

## What it proves

Write `Ω := blockRatioOsc D a b Λ₀ γ k m r`, with `m + 1 = k N` and `N` the macro step of root
925 at `ℓ₀ / κ` and `γ`.

1. `continuous_flatInnerBlock`, `flatInnerBlock_mem_box`, `flatInnerBlock_append`.
2. `boxProbExpect_innerBlock_eq_outerBlockMarginal`: THE MEAN OF A FUNCTION OF THE INNER BLOCK.
   For continuous `W` and `F`: the mean over the whole box under `W` of `F` at the inner block
   is the mean of `F` over the box of the inner block under the marginal potential.
3. `expCoupledFlatBox_twoExteriors_nonnegBlockPickup_ratio`: THE RATIO FOR A PICKUP OF THE
   INNER BLOCK. For two continuous potentials with the modulus `κ` and the couplings `(ℓ₀, γ)`
   whose difference has the force constants `(Λ₀, γ)`, and a continuous `F` of the inner block,
   not negative on the box: the mean under `W₁` of `F` at the inner block is at most
   `exp (2 Ω)` times its mean under `W₀`.
4. `div_le_of_two_ratios`: for real numbers, `A₁ ≤ E A₀` and `B₀ ≤ E B₁` with `E`, `B₁`, `B₀`
   positive and `A₀` not negative give `A₁ / B₁ ≤ E E (A₀ / B₀)`.
5. `expCoupledFlatBox_twoData_blockPickup_quotient`: THE QUOTIENT OF TWO PICKUPS AT TWO DATA,
   WITH PICKUPS THAT READ EVERY LAYER. Let `g₁ ≥ 0` and `g₂ > 0` be continuous functions of the
   inner block and `A₀, A₁, B₀, B₁` continuous functions of the whole flat vector with, on the
   box, `A₁ ≤ exp ε (g₁ at the inner block)`, `exp (-ε) (g₁ at the inner block) ≤ A₀`,
   `B₀ ≤ exp ε (g₂ at the inner block)`, `exp (-ε) (g₂ at the inner block) ≤ B₁` and `B₀ > 0`.
   Then the quotient of the means of `A₁` and `B₁` under `W₁` is at most `exp (4 Ω + 4 ε)`
   times the quotient of the means of `A₀` and `B₀` under `W₀`.

## From which hypotheses

The three properties of the two potentials (`MidConvexOn`, `ExpLayerCrossLipOn`,
`ExpLayerForceLipOn` of the difference), the continuity of the pickups, their signs and the four
one-sided comparisons with the functions of the inner block. Nothing is asked of the way the
pickups read the outer layers beyond those comparisons.

## The row in the library

Root 2520 holds the ratio under the MARGINAL potentials of the inner block and, on the whole
box, for a pickup of the last layer alone. The identity of statement 2 stood in root 925 for a
function of the last layer, as a private lemma. No statement of a Lean file of III bounds a
quotient of two box means by a quotient of two box means (searched on 2026-12-25 with
`hand_20261210b/tools/allsearch/sg.mjs` by the conclusion).

## The constants at the values the hypotheses force

`exp (4 Ω + 4 ε)`, `Ω = Λ₀ (1/2)^k sqrt (dimension of the inner block) (b - a) /
sqrt (1 - γ²)`. The number `ε` is the logarithm of the factor by which a pickup that reads the
outer layers departs from a function of the inner block: for a weight whose couplings decay like
`γ` to the distance it is of the order of the coupling across the inner block, `γ^r`.

## The controls

With `ε = 0`, `A₀ = A₁ = g₁` at the inner block and `B₀ = B₁ = 1`, statement 5 is statement 3
with the exponent doubled. With `Λ₀ = 0` and `ε = 0` the two quotients are equal (the statement
in the two directions).

## The field it works towards

The mean over a region that holds an annulus and its hole, of a function of the hole, is a
quotient of two integrals over the annulus whose pickups are the integrals over the hole. For
Wilson's weight a pickup reads the innermost shell alone; for the weight of a level below the
top the couplings reach every distance with a decay, and a pickup reads every shell: the inner
shells freely, the outer ones through a factor near one. Statement 5 is the ratio of the screens
in that form, for the class of a level; for the first clause of `CoverAnnulusOrdersLayer2AHyp`
(root 2371), the second premise of the end theorems in the form of root 2374. The three
properties of the chart potential of a level and the comparisons of the pickups are hypotheses.

## The names it supplies

`flatInnerBlock`; `continuous_flatInnerBlock`; `flatInnerBlock_mem_box`;
`flatInnerBlock_append`; `boxProbExpect_innerBlock_eq_outerBlockMarginal`;
`expCoupledFlatBox_twoExteriors_nonnegBlockPickup_ratio`; `div_le_of_two_ratios`;
`expCoupledFlatBox_twoData_blockPickup_quotient`.

## The domain of the statements

Every sequence of dimensions `D`, every box `a < b`, every `κ > 0`, `ℓ₀ ≥ 0`, `Λ₀ ≥ 0`,
`0 ≤ γ < 1`, every `k ≥ 1`, every `r` and every real `ε`.
-/

set_option autoImplicit false

namespace Aperanton.QuotientOfTwoPickupsOfTheInnerBlockOfExponentiallyCoupledLayers4D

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
open Aperanton.ExponentiallyCoupledLayersNonnegativePickupRatioTwoExteriors4D

open Aperanton.SumRulesOfTheTwoRegularityPredicatesOfExponentiallyCoupledLayers4D

/-! ## Section 1. The inner block of a flat vector -/

/-- The coordinates of the inner layers `m + 1, …, m + 1 + r` of a flat vector of the layers
    `0, …, m + 1 + r`. -/
def flatInnerBlock (D : ℕ → ℕ) (m r : ℕ) (z : Fin (flatDim D (m + 1 + r)) → ℝ) :
    Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ :=
  fun i ↦ z (flatRangeSplitEquiv D m r (Fin.castAdd (flatDim D m) i))

/-- The inner block is continuous in the flat vector. -/
theorem continuous_flatInnerBlock (D : ℕ → ℕ) (m r : ℕ) :
    Continuous (flatInnerBlock D m r) :=
  continuous_pi fun i ↦
    continuous_apply (flatRangeSplitEquiv D m r (Fin.castAdd (flatDim D m) i))

/-- The inner block of a vector of the box is in the box. -/
theorem flatInnerBlock_mem_box (D : ℕ → ℕ) (m r : ℕ) {a b : ℝ}
    {z : Fin (flatDim D (m + 1 + r)) → ℝ} (hz : ∀ idx, z idx ∈ Set.Icc a b) :
    ∀ i, flatInnerBlock D m r z i ∈ Set.Icc a b :=
  fun i ↦ hz (flatRangeSplitEquiv D m r (Fin.castAdd (flatDim D m) i))

/-- The inner block of an appended vector is its first part. -/
theorem flatInnerBlock_append (D : ℕ → ℕ) (m r : ℕ)
    (y : Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ) (w : Fin (flatDim D m) → ℝ) :
    flatInnerBlock D m r
      (fun idx ↦ Fin.append y w ((flatRangeSplitEquiv D m r).symm idx)) = y := by
  funext i
  change Fin.append y w ((flatRangeSplitEquiv D m r).symm
    (flatRangeSplitEquiv D m r (Fin.castAdd (flatDim D m) i))) = y i
  rw [Equiv.symm_apply_apply]
  exact Fin.append_left y w i

/-! ## Section 2. The mean of a function of the inner block -/

/-- **(2) `boxProbExpect_innerBlock_eq_outerBlockMarginal`.** THE MEAN OF A FUNCTION OF THE
    INNER BLOCK. For continuous `W` and `F`, the mean over the whole box under `W` of `F` at
    the inner block is the mean of `F` over the box of the inner block under the marginal
    potential of the inner block. -/
theorem boxProbExpect_innerBlock_eq_outerBlockMarginal {D : ℕ → ℕ} {a b : ℝ} (hlt : a < b)
    (m r : ℕ) {W : (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ}
    {F : (Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ) → ℝ}
    (hW : Continuous W) (hF : Continuous F) :
    boxProbExpect (flatDim D (m + 1 + r)) a b W (fun z ↦ F (flatInnerBlock D m r z)) =
      boxProbExpect (flatDim (fun q ↦ D (m + 1 + q)) r) a b
        (outerBlockMarginalNegLog D a b m r W) F := by
  have hF_z : Continuous fun z : Fin (flatDim D (m + 1 + r)) → ℝ ↦
      F (flatInnerBlock D m r z) := hF.comp (continuous_flatInnerBlock D m r)
  have hre := boxProbExpect_reindex hlt.le (flatRangeSplitEquiv D m r) hW hF_z
  have hWs_c : Continuous fun s : Fin (flatDim (fun q ↦ D (m + 1 + q)) r + flatDim D m) → ℝ ↦
      W (fun idx ↦ s ((flatRangeSplitEquiv D m r).symm idx)) :=
    hW.comp (continuous_pi fun idx ↦ continuous_apply ((flatRangeSplitEquiv D m r).symm idx))
  have hFs_c : Continuous fun s : Fin (flatDim (fun q ↦ D (m + 1 + q)) r + flatDim D m) → ℝ ↦
      F (flatInnerBlock D m r (fun idx ↦ s ((flatRangeSplitEquiv D m r).symm idx))) :=
    hF_z.comp (continuous_pi fun idx ↦
      continuous_apply ((flatRangeSplitEquiv D m r).symm idx))
  have htv := (boxProbExpect_param_total_variance hlt (flatDim (fun q ↦ D (m + 1 + q)) r)
    (flatDim D m) hWs_c hFs_c).1
  have hFy_eq : (fun y : Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ ↦
      boxProbExpect (flatDim D m) a b
        (fun w ↦ W (fun idx ↦ Fin.append y w ((flatRangeSplitEquiv D m r).symm idx)))
        (fun w ↦ F (flatInnerBlock D m r
          (fun idx ↦ Fin.append y w ((flatRangeSplitEquiv D m r).symm idx))))) = F := by
    funext y
    have hWw : Continuous fun w : Fin (flatDim D m) → ℝ ↦
        W (fun idx ↦ Fin.append y w ((flatRangeSplitEquiv D m r).symm idx)) :=
      hWs_c.comp ((continuous_append_pair _ _).comp
        ((continuous_const (y := y)).prodMk continuous_id))
    have hconst : (fun w : Fin (flatDim D m) → ℝ ↦ F (flatInnerBlock D m r
        (fun idx ↦ Fin.append y w ((flatRangeSplitEquiv D m r).symm idx)))) =
        fun _ ↦ F y := funext fun w ↦ congrArg F (flatInnerBlock_append D m r y w)
    exact (congrArg (boxProbExpect (flatDim D m) a b
      (fun w ↦ W (fun idx ↦ Fin.append y w ((flatRangeSplitEquiv D m r).symm idx))))
      hconst).trans (boxProbExpect_const hlt hWw (F y))
  have hmarg : boxProbExpect (flatDim (fun q ↦ D (m + 1 + q)) r) a b
      (outerBlockMarginalNegLog D a b m r W) F =
      boxProbExpect (flatDim (fun q ↦ D (m + 1 + q)) r + flatDim D m) a b
        (fun s ↦ W (fun idx ↦ s ((flatRangeSplitEquiv D m r).symm idx)))
        (fun s ↦ F (flatInnerBlock D m r
          (fun idx ↦ s ((flatRangeSplitEquiv D m r).symm idx)))) := by
    rw [← htv]
    exact congrArg (boxProbExpect (flatDim (fun q ↦ D (m + 1 + q)) r) a b
      (outerBlockMarginalNegLog D a b m r W)) hFy_eq.symm
  rw [hmarg]
  exact hre.symm

/-! ## Section 3. The ratio for a pickup of the inner block on the whole box -/

/-- **(3) `expCoupledFlatBox_twoExteriors_nonnegBlockPickup_ratio`.** THE RATIO OF THE MEANS OF
    A NONNEGATIVE PICKUP OF THE INNER BLOCK AT TWO EXTERIORS, ON THE WHOLE BOX. Under the
    hypotheses of the ratio of root 2520, for a continuous `F` of the inner block that is not
    negative on the box: the mean under `W₁` of `F` at the inner block is at most
    `exp (2 blockRatioOsc)` times its mean under `W₀`. -/
theorem expCoupledFlatBox_twoExteriors_nonnegBlockPickup_ratio
    {D : ℕ → ℕ} {a b κ ℓ₀ Λ₀ γ : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ₀) (hΛ : 0 ≤ Λ₀)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ} (hk1 : 1 ≤ k) (m r : ℕ)
    (hmk : m + 1 = k * expLayerMacroStep (ℓ₀ / κ) γ)
    {W₀ W₁ : (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ} (hW₀ : Continuous W₀) (hW₁ : Continuous W₁)
    (hW₀_sc : MidConvexOn (flatDim D (m + 1 + r)) a b W₀ κ)
    (hW₁_sc : MidConvexOn (flatDim D (m + 1 + r)) a b W₁ κ)
    (hX₀ : ExpLayerCrossLipOn D a b ℓ₀ γ (m + 1 + r) W₀)
    (hX₁ : ExpLayerCrossLipOn D a b ℓ₀ γ (m + 1 + r) W₁)
    (hF : ExpLayerForceLipOn D a b Λ₀ γ (m + 1 + r) (fun z ↦ W₁ z - W₀ z))
    {F : (Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ) → ℝ} (hFc : Continuous F)
    (hF0 : ∀ y : Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ,
      (∀ i, y i ∈ Set.Icc a b) → 0 ≤ F y) :
    boxProbExpect (flatDim D (m + 1 + r)) a b W₁ (fun z ↦ F (flatInnerBlock D m r z)) ≤
      Real.exp (2 * blockRatioOsc D a b Λ₀ γ k m r) *
        boxProbExpect (flatDim D (m + 1 + r)) a b W₀
          (fun z ↦ F (flatInnerBlock D m r z)) := by
  rw [boxProbExpect_innerBlock_eq_outerBlockMarginal hlt m r hW₁ hFc,
    boxProbExpect_innerBlock_eq_outerBlockMarginal hlt m r hW₀ hFc]
  exact outerBlockMarginal_nonneg_ratio_two_exteriors hlt hκ hℓ hΛ hγ0 hγ1 hk1 m r hmk hW₀ hW₁
    hW₀_sc hW₁_sc hX₀ hX₁ hF hFc hF0

/-! ## Section 4. A quotient from two ratios -/

/-- **(4) `div_le_of_two_ratios`.** For real numbers: `A₁ ≤ E A₀` and `B₀ ≤ E B₁` with `E`,
    `B₁`, `B₀` positive and `A₀` not negative give `A₁ / B₁ ≤ E E (A₀ / B₀)`. -/
theorem div_le_of_two_ratios {A₁ A₀ B₁ B₀ E : ℝ} (hE : 0 < E)
    (hA : A₁ ≤ E * A₀) (hB : B₀ ≤ E * B₁) (hB₁ : 0 < B₁) (hB₀ : 0 < B₀) (hA₀ : 0 ≤ A₀) :
    A₁ / B₁ ≤ E * E * (A₀ / B₀) := by
  rw [div_le_iff₀ hB₁]
  have h1 : A₀ * B₀ ≤ A₀ * (E * B₁) := mul_le_mul_of_nonneg_left hB hA₀
  have h2 : A₀ ≤ E * (A₀ / B₀) * B₁ := by
    calc A₀ = A₀ * B₀ / B₀ := (mul_div_cancel_right₀ A₀ hB₀.ne').symm
      _ ≤ A₀ * (E * B₁) / B₀ := div_le_div_of_nonneg_right h1 hB₀.le
      _ = E * (A₀ / B₀) * B₁ := by ring
  calc A₁ ≤ E * A₀ := hA
    _ ≤ E * (E * (A₀ / B₀) * B₁) := mul_le_mul_of_nonneg_left h2 hE.le
    _ = E * E * (A₀ / B₀) * B₁ := by ring

private lemma le_mul_of_three {x p q y c c' d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcc : c * c' = 1) (h1 : x ≤ c * p) (h2 : p ≤ d * q) (h3 : c' * q ≤ y) :
    x ≤ c * d * c * y := by
  have hq : q ≤ c * y := by
    have h := mul_le_mul_of_nonneg_left h3 hc
    have e : c * (c' * q) = q := by rw [← mul_assoc, hcc, one_mul]
    rw [e] at h
    exact h
  calc x ≤ c * p := h1
    _ ≤ c * (d * q) := mul_le_mul_of_nonneg_left h2 hc
    _ ≤ c * (d * (c * y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hd) hc
    _ = c * d * c * y := by ring

/-! ## Section 5. The quotient of two pickups at two data -/

/-- **(5) `expCoupledFlatBox_twoData_blockPickup_quotient`.** THE QUOTIENT OF TWO PICKUPS AT TWO
    DATA, WITH PICKUPS THAT READ EVERY LAYER. For continuous `g₁ ≥ 0`, `g₂ > 0` of the inner
    block and continuous `A₀, A₁, B₀, B₁` of the whole flat vector with, on the box,
    `A₁ ≤ exp ε (g₁ at the inner block)`, `exp (-ε) (g₁ at the inner block) ≤ A₀`,
    `B₀ ≤ exp ε (g₂ at the inner block)`, `exp (-ε) (g₂ at the inner block) ≤ B₁`, `0 < B₀`:
    the quotient of the means of `A₁` and `B₁` under `W₁` is at most
    `exp (4 blockRatioOsc + 4 ε)` times the quotient of the means of `A₀` and `B₀` under
    `W₀`. -/
theorem expCoupledFlatBox_twoData_blockPickup_quotient
    {D : ℕ → ℕ} {a b κ ℓ₀ Λ₀ γ ε : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ₀) (hΛ : 0 ≤ Λ₀)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ} (hk1 : 1 ≤ k) (m r : ℕ)
    (hmk : m + 1 = k * expLayerMacroStep (ℓ₀ / κ) γ)
    {W₀ W₁ : (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ} (hW₀ : Continuous W₀) (hW₁ : Continuous W₁)
    (hW₀_sc : MidConvexOn (flatDim D (m + 1 + r)) a b W₀ κ)
    (hW₁_sc : MidConvexOn (flatDim D (m + 1 + r)) a b W₁ κ)
    (hX₀ : ExpLayerCrossLipOn D a b ℓ₀ γ (m + 1 + r) W₀)
    (hX₁ : ExpLayerCrossLipOn D a b ℓ₀ γ (m + 1 + r) W₁)
    (hF : ExpLayerForceLipOn D a b Λ₀ γ (m + 1 + r) (fun z ↦ W₁ z - W₀ z))
    {g₁ g₂ : (Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ) → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hg₁0 : ∀ y : Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ,
      (∀ i, y i ∈ Set.Icc a b) → 0 ≤ g₁ y)
    (hg₂0 : ∀ y : Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ,
      (∀ i, y i ∈ Set.Icc a b) → 0 < g₂ y)
    {A₀ A₁ B₀ B₁ : (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ}
    (hA₀ : Continuous A₀) (hA₁ : Continuous A₁) (hB₀ : Continuous B₀) (hB₁ : Continuous B₁)
    (hA₁hi : ∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      A₁ z ≤ Real.exp ε * g₁ (flatInnerBlock D m r z))
    (hA₀lo : ∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      Real.exp (-ε) * g₁ (flatInnerBlock D m r z) ≤ A₀ z)
    (hB₀hi : ∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      B₀ z ≤ Real.exp ε * g₂ (flatInnerBlock D m r z))
    (hB₁lo : ∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc a b) →
      Real.exp (-ε) * g₂ (flatInnerBlock D m r z) ≤ B₁ z)
    (hB₀pos : ∀ z : Fin (flatDim D (m + 1 + r)) → ℝ, (∀ i, z i ∈ Set.Icc a b) → 0 < B₀ z) :
    boxProbExpect (flatDim D (m + 1 + r)) a b W₁ A₁ /
        boxProbExpect (flatDim D (m + 1 + r)) a b W₁ B₁ ≤
      Real.exp (4 * blockRatioOsc D a b Λ₀ γ k m r + 4 * ε) *
        (boxProbExpect (flatDim D (m + 1 + r)) a b W₀ A₀ /
          boxProbExpect (flatDim D (m + 1 + r)) a b W₀ B₀) := by
  have hc1 : Continuous fun z : Fin (flatDim D (m + 1 + r)) → ℝ ↦
      g₁ (flatInnerBlock D m r z) := hg₁.comp (continuous_flatInnerBlock D m r)
  have hc2 : Continuous fun z : Fin (flatDim D (m + 1 + r)) → ℝ ↦
      g₂ (flatInnerBlock D m r z) := hg₂.comp (continuous_flatInnerBlock D m r)
  have hee : Real.exp ε * Real.exp (-ε) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  -- the force of the difference in the other direction
  have hfun : (fun z : Fin (flatDim D (m + 1 + r)) → ℝ ↦ W₀ z - W₁ z) =
      fun z ↦ -(W₁ z - W₀ z) := by
    funext z
    ring
  have hF' : ExpLayerForceLipOn D a b Λ₀ γ (m + 1 + r) (fun z ↦ W₀ z - W₁ z) := by
    rw [hfun]
    exact expLayerForce_neg hF
  -- the two ratios for the functions of the inner block
  have hR1 := expCoupledFlatBox_twoExteriors_nonnegBlockPickup_ratio hlt hκ hℓ hΛ hγ0 hγ1 hk1
    m r hmk hW₀ hW₁ hW₀_sc hW₁_sc hX₀ hX₁ hF hg₁ hg₁0
  have hR2 := expCoupledFlatBox_twoExteriors_nonnegBlockPickup_ratio hlt hκ hℓ hΛ hγ0 hγ1 hk1
    m r hmk hW₁ hW₀ hW₁_sc hW₀_sc hX₁ hX₀ hF' hg₂ (fun y hy ↦ (hg₂0 y hy).le)
  -- the comparisons of the pickups under the means
  have hm1p : Continuous fun z : Fin (flatDim D (m + 1 + r)) → ℝ ↦
      Real.exp ε * g₁ (flatInnerBlock D m r z) := continuous_const.mul hc1
  have hm1n : Continuous fun z : Fin (flatDim D (m + 1 + r)) → ℝ ↦
      Real.exp (-ε) * g₁ (flatInnerBlock D m r z) := continuous_const.mul hc1
  have hm2p : Continuous fun z : Fin (flatDim D (m + 1 + r)) → ℝ ↦
      Real.exp ε * g₂ (flatInnerBlock D m r z) := continuous_const.mul hc2
  have hm2n : Continuous fun z : Fin (flatDim D (m + 1 + r)) → ℝ ↦
      Real.exp (-ε) * g₂ (flatInnerBlock D m r z) := continuous_const.mul hc2
  have hA1 : boxProbExpect (flatDim D (m + 1 + r)) a b W₁ A₁ ≤
      Real.exp ε * boxProbExpect (flatDim D (m + 1 + r)) a b W₁
        (fun z ↦ g₁ (flatInnerBlock D m r z)) := by
    have h := boxProbExpect_mono hlt hW₁ hA₁ hm1p hA₁hi
    rwa [boxProbExpect_const_mul hW₁ hc1 (Real.exp ε)] at h
  have hA0 : Real.exp (-ε) * boxProbExpect (flatDim D (m + 1 + r)) a b W₀
        (fun z ↦ g₁ (flatInnerBlock D m r z)) ≤
      boxProbExpect (flatDim D (m + 1 + r)) a b W₀ A₀ := by
    have h := boxProbExpect_mono hlt hW₀ hm1n hA₀ hA₀lo
    rwa [boxProbExpect_const_mul hW₀ hc1 (Real.exp (-ε))] at h
  have hB0 : boxProbExpect (flatDim D (m + 1 + r)) a b W₀ B₀ ≤
      Real.exp ε * boxProbExpect (flatDim D (m + 1 + r)) a b W₀
        (fun z ↦ g₂ (flatInnerBlock D m r z)) := by
    have h := boxProbExpect_mono hlt hW₀ hB₀ hm2p hB₀hi
    rwa [boxProbExpect_const_mul hW₀ hc2 (Real.exp ε)] at h
  have hB1 : Real.exp (-ε) * boxProbExpect (flatDim D (m + 1 + r)) a b W₁
        (fun z ↦ g₂ (flatInnerBlock D m r z)) ≤
      boxProbExpect (flatDim D (m + 1 + r)) a b W₁ B₁ := by
    have h := boxProbExpect_mono hlt hW₁ hm2n hB₁ hB₁lo
    rwa [boxProbExpect_const_mul hW₁ hc2 (Real.exp (-ε))] at h
  -- the two chains
  have hAch := le_mul_of_three (Real.exp_pos ε).le
    (Real.exp_pos (2 * blockRatioOsc D a b Λ₀ γ k m r)).le hee hA1 hR1 hA0
  have hBch := le_mul_of_three (Real.exp_pos ε).le
    (Real.exp_pos (2 * blockRatioOsc D a b Λ₀ γ k m r)).le hee hB0 hR2 hB1
  -- the signs
  have hB₁pos : 0 < boxProbExpect (flatDim D (m + 1 + r)) a b W₁ B₁ := by
    have hgpos := boxProbExpect_pos hlt hW₁ hc2
      (fun z hz ↦ hg₂0 _ (flatInnerBlock_mem_box D m r hz))
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos (-ε)) hgpos) hB1
  have hB₀pos' : 0 < boxProbExpect (flatDim D (m + 1 + r)) a b W₀ B₀ :=
    boxProbExpect_pos hlt hW₀ hB₀ hB₀pos
  have hA₀nn : 0 ≤ boxProbExpect (flatDim D (m + 1 + r)) a b W₀ A₀ := by
    have hgnn := boxProbExpect_nonneg hlt hW₀ hc1
      (fun z hz ↦ hg₁0 _ (flatInnerBlock_mem_box D m r hz))
    exact le_trans (mul_nonneg (Real.exp_pos (-ε)).le hgnn) hA0
  have hEpos : 0 < Real.exp ε * Real.exp (2 * blockRatioOsc D a b Λ₀ γ k m r) * Real.exp ε :=
    mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _)
  have hq := div_le_of_two_ratios hEpos hAch hBch hB₁pos hB₀pos' hA₀nn
  have hEE : Real.exp ε * Real.exp (2 * blockRatioOsc D a b Λ₀ γ k m r) * Real.exp ε *
        (Real.exp ε * Real.exp (2 * blockRatioOsc D a b Λ₀ γ k m r) * Real.exp ε) =
      Real.exp (4 * blockRatioOsc D a b Λ₀ γ k m r + 4 * ε) := by
    have e1 : Real.exp ε * Real.exp (2 * blockRatioOsc D a b Λ₀ γ k m r) * Real.exp ε =
        Real.exp (ε + 2 * blockRatioOsc D a b Λ₀ γ k m r + ε) := by
      rw [Real.exp_add, Real.exp_add]
    rw [e1, ← Real.exp_add]
    congr 1
    ring
  rw [hEE] at hq
  exact hq

end

end Aperanton.QuotientOfTwoPickupsOfTheInnerBlockOfExponentiallyCoupledLayers4D
