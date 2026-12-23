/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceAlongAnyMoveFromBelowWithTheVarianceAtEveryDepthOfTheLadder4D
import Aperanton.DerivativeInTheSharpnessOfTheNormaliserAndTheKernelOfACoarseLink4D
/-!
# The midpoint defect of the link kernel from the variance of the link measure at the mean action

Namespace
`Aperanton.MidpointDefectOfTheLinkKernelFromTheVarianceOfTheLinkMeasureAtTheMeanAction4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`stapledLinkAct`, `stapledLinkNorm`, `stapledLinkKer` (the action, the normaliser and the
kernel of a coarse link of the stapled block step), `probHaar`;
`continuous_stapledLinkAct_value` (root 2244); `exp_le_one_add_id_add_half_sq_exp_abs`
(root 729).

## What it proves

1. `two_add_sq_le_exp_add_exp_neg`: `2 + d² ≤ exp d + exp (-d)`.
2. `sq_add_var_le_integral_exp_mul_integral_exp_neg`: THE PRODUCT OF THE TWO TILTED INTEGRALS.
   For measurable `w`, `g` on a finite measure space with `0 ≤ w ≤ M`, `|g| ≤ K`:
   `(∫ w)² + (∫ w) (∫ w g²) - (∫ w g)² ≤ (∫ w exp g) (∫ w exp (-g))`. No bound of the size
   of `g` is asked.
3. `log_one_add_var_le_log_add_log`: with `Z = ∫ w > 0`,
   `log (1 + (∫ w g²) / Z - ((∫ w g) / Z)²) ≤ log (∫ w exp g) + log (∫ w exp (-g)) - 2 log Z`.
4. `log_integral_weight_mul_exp_le`: with `|h| ≤ δ`,
   `log (∫ w exp h) ≤ log Z + (∫ w h) / Z + (exp (2 δ) / 2) ((∫ w h²) / Z - ((∫ w h) / Z)²)`.
5. `meanActWeight`, `meanActMean`, `meanActVar`, `actHalfDiff`, `actSecondDiff`: for two
   fine fields `Up`, `Um` and a coarse link, the weight `exp` of the mean of their two
   actions, the mean and the variance of a function of the coarse value under it, half the
   difference `g` of the two actions, and the action `h` of a third fine field less their
   mean.
6. `linkKer_midpoint_defect_ge`: THE MIDPOINT DEFECT OF THE KERNEL OF A COARSE LINK FROM
   BELOW. For three fine fields `Up`, `Um`, `U0`, a coarse link, a coarse value `v₀` and
   `|h| ≤ δ`:
   `(1/2) log (1 + Var g) + (h v₀ - E h) - (exp (2 δ) / 2) Var h ≤
     (-log ker (Up; v₀) - log ker (Um; v₀)) / 2 + log ker (U0; v₀)`,
   mean and variance under the link measure of the mean of the two actions.

## The row

Root 852 holds the chart density of one step midpoint convex with a scalar modulus. In its
proof the action of a coarse link gives a sum over the eight offsets of the link with the
factor `a / 384` (its step `hact_pt`), and the logarithm of the normaliser is bounded
from above by `a` times the root of the dimension times a form with the constants `1810`,
`116100` and `300000` (its step `hnorm_pt`); root 996 names the form modulus of the
lattice's chart density as what its lower side of the stiffness lacks. Here the kernel of
a coarse link is read whole. Its logarithm is the action at the coarse value less the
logarithm of the normaliser. The three normalisers are tilted integrals of ONE weight, `exp`
of the mean of the two actions: `N(Up) = ∫ w exp g`, `N(Um) = ∫ w exp (-g)`,
`N(U0) = ∫ w exp h`. The product of the first two is at least `(∫ w)² (1 + Var g)` by the
double integral of `w(x) w(y) exp (g x - g y)`, made symmetric in the two variables, and
item 1; the third is bounded from above by the cumulant with its variance (the line of root
2300 for one link). No path is dropped, and no number of the lattice and no coupling enters.

## The field it works towards

The form modulus of the chart density of one step with the kernel part at the constant of
the kernel, which root 996 takes for the lower side of the stiffness of the first integrated
slice: the lower half of part (d1) of the rung theorem (the plan of the seven statements,
section 3) at the first rung, the step before the rungs below the top that the fields
`hrung`, `hpos`, `hneg` of root 2215 ask (the moment clause of
`CoverSpanningCutSetLayer2AHyp`, root 626; the premise `h2A` of the end theorem, root 1594).
What the kernel part of a form modulus takes after this: a bound from below of `Var g`, the
variance of half the difference of the two actions under the link measure (at an aligned
pair the Ward identity of root 1238), and bounds of `h`, the second difference of the action
over the three fields.

## The constant at the values its hypotheses force

`(1/2) log (1 + V)` reads `0.4975 V` at `V = 1 / 100`, `0.4766 V` at `V = 1 / 10` and
`0.3466` at `V = 1`: the factor of the variance is `1 / 2` to the first order, the value of
the kernel's own second derivative. `exp (2 δ) / 2` reads `0.5101` at `δ = 1 / 100` and
`1.3591` at `δ = 1 / 2`; `δ` bounds the second difference of the action of the link over the
three fields at every coarse value.

## The controls

With `Um = Up` the half difference is zero, `Var g = 0`, and 6 reads the bound from above of
the ratio of two normalisers by item 4. With `U0 = Up = Um` both sides of 6 are zero at
`δ = 0`.

## The names it supplies

`two_add_sq_le_exp_add_exp_neg`; `sq_add_var_le_integral_exp_mul_integral_exp_neg`;
`log_one_add_var_le_log_add_log`; `log_integral_weight_mul_exp_le`; `meanActWeight`;
`meanActMean`; `meanActVar`; `actHalfDiff`; `actSecondDiff`; `linkKer_midpoint_defect_ge`.

## The domain of the statements

1 to 4: every finite measure on every measurable space, every measurable weight between `0`
and a bound, every bounded measurable function. 5, 6: every compact topological group with
its Borel sets, every continuous plaquette function, every sharpness, every three fine
fields, every coarse link and coarse value.
-/

set_option autoImplicit false

namespace Aperanton.MidpointDefectOfTheLinkKernelFromTheVarianceOfTheLinkMeasureAtTheMeanAction4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.CovariantSoftBlockStep4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.CoMovingFirstDifferenceTorqueVarianceAndCramerRao4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
open Aperanton.LadderCompositeTransportedMoveAndRungSumOfFirstDifferences4D
open Aperanton.SharpVarianceConstantForTheSecondDifferenceAlongAnyMove4D
open Aperanton.SubGammaHerbstBernsteinAndSuperBandMGF4D
open Aperanton.SecondDifferenceAlongAnyMoveFromBelowWithTheVarianceAtEveryDepthOfTheLadder4D
open Aperanton.DerivativeInTheSharpnessOfTheNormaliserAndTheKernelOfACoarseLink4D

noncomputable section

/-! ## 1. Two tilted integrals of a weight on a finite measure space -/

section Abstract

variable {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X) [IsFiniteMeasure μ]

omit [MeasurableSpace X] in
/-- `2 + d² ≤ exp d + exp (-d)`. -/
theorem two_add_sq_le_exp_add_exp_neg (d : ℝ) : 2 + d ^ 2 ≤ Real.exp d + Real.exp (-d) := by
  have hc : Real.exp d + Real.exp (-d) = 2 * Real.cosh d := by
    rw [Real.cosh_eq]
    ring
  have h2 : Real.cosh d = 1 + 2 * Real.sinh (d / 2) ^ 2 := by
    have h := Real.cosh_two_mul (d / 2)
    have hsq := Real.cosh_sq (d / 2)
    have e : 2 * (d / 2) = d := by ring
    rw [e] at h
    rw [h, hsq]
    ring
  have hs : (d / 2) ^ 2 ≤ Real.sinh (d / 2) ^ 2 := by
    rcases le_total 0 (d / 2) with h0 | h0
    · have h1 := Real.self_le_sinh_iff.mpr h0
      exact pow_le_pow_left₀ h0 h1 2
    · have h1 := Real.sinh_le_self_iff.mpr h0
      have h3 : 0 ≤ (Real.sinh (d / 2) - d / 2) * (Real.sinh (d / 2) + d / 2) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      nlinarith [h3]
  rw [hc, h2]
  nlinarith [hs]

/-- A measurable function with a bound is integrable against a finite measure. -/
private lemma integrable_of_measurable_of_abs_le {f : X → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Measure.integrable_of_abs_le μ f hf.aestronglyMeasurable C hC

omit [MeasurableSpace X] in
/-- The product of a weight between `0` and `M` and a function bounded by `C`. -/
private lemma abs_weight_mul_le {w f : X → ℝ} {M C : ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hwM : ∀ x, w x ≤ M) (hC : ∀ x, |f x| ≤ C) (x : X) : |w x * f x| ≤ M * C := by
  rw [abs_mul, abs_of_nonneg (hw0 x)]
  exact mul_le_mul (hwM x) (hC x) (abs_nonneg _) ((hw0 x).trans (hwM x))

omit [IsFiniteMeasure μ] in
/-- The weighted integral of the square of a function less a constant. -/
private lemma integral_weight_mul_sub_sq {w g : X → ℝ} (i0 : Integrable w μ)
    (i1 : Integrable (fun x ↦ w x * g x) μ) (i2 : Integrable (fun x ↦ w x * g x ^ 2) μ)
    (c : ℝ) :
    ∫ x, w x * (g x - c) ^ 2 ∂μ =
      (∫ x, w x * g x ^ 2 ∂μ) - 2 * c * (∫ x, w x * g x ∂μ) + c ^ 2 * ∫ x, w x ∂μ := by
  have e : (fun x ↦ w x * (g x - c) ^ 2) =
      fun x ↦ w x * g x ^ 2 - 2 * c * (w x * g x) + c ^ 2 * w x := by
    funext x
    ring
  have k1 : Integrable (fun x ↦ 2 * c * (w x * g x)) μ := i1.const_mul (2 * c)
  have k2 : Integrable (fun x ↦ w x * g x ^ 2 - 2 * c * (w x * g x)) μ := i2.sub k1
  have k3 : Integrable (fun x ↦ c ^ 2 * w x) μ := i0.const_mul (c ^ 2)
  rw [e, integral_add k2 k3, integral_sub i2 k1, integral_const_mul, integral_const_mul]

/-- THE PRODUCT OF THE TWO TILTED INTEGRALS. For measurable `w`, `g` on a finite measure space
with `0 ≤ w ≤ M` and `|g| ≤ K`:
`(∫ w)² + (∫ w) (∫ w g²) - (∫ w g)² ≤ (∫ w exp g) (∫ w exp (-g))`. -/
theorem sq_add_var_le_integral_exp_mul_integral_exp_neg {w g : X → ℝ} (hw : Measurable w)
    (hg : Measurable g) {M K : ℝ} (hw0 : ∀ x, 0 ≤ w x) (hwM : ∀ x, w x ≤ M)
    (hgK : ∀ x, |g x| ≤ K) :
    (∫ x, w x ∂μ) ^ 2 + (∫ x, w x ∂μ) * (∫ x, w x * g x ^ 2 ∂μ) - (∫ x, w x * g x ∂μ) ^ 2 ≤
      (∫ x, w x * Real.exp (g x) ∂μ) * (∫ x, w x * Real.exp (-g x) ∂μ) := by
  have hexp : ∀ x, |Real.exp (g x)| ≤ Real.exp K := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hgK x))
  have hexpn : ∀ x, |Real.exp (-g x)| ≤ Real.exp K := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hgK x))
  have hsq : ∀ x, |g x ^ 2| ≤ K ^ 2 := fun x ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgK x) 2
  have i0 : Integrable w μ :=
    integrable_of_measurable_of_abs_le μ hw (C := M) fun x ↦ by
      rw [abs_of_nonneg (hw0 x)]
      exact hwM x
  have i1 : Integrable (fun x ↦ w x * g x) μ :=
    integrable_of_measurable_of_abs_le μ (hw.mul hg) (abs_weight_mul_le hw0 hwM hgK)
  have i2 : Integrable (fun x ↦ w x * g x ^ 2) μ :=
    integrable_of_measurable_of_abs_le μ (hw.mul (hg.pow_const 2))
      (abs_weight_mul_le hw0 hwM hsq)
  have i3 : Integrable (fun x ↦ w x * Real.exp (g x)) μ :=
    integrable_of_measurable_of_abs_le μ (hw.mul (Real.measurable_exp.comp hg))
      (abs_weight_mul_le hw0 hwM hexp)
  have i4 : Integrable (fun x ↦ w x * Real.exp (-g x)) μ :=
    integrable_of_measurable_of_abs_le μ (hw.mul (Real.measurable_exp.comp hg.neg))
      (abs_weight_mul_le hw0 hwM hexpn)
  have j1 : Integrable (fun z : X × X ↦ w z.1 * w z.2) (μ.prod μ) := i0.mul_prod i0
  have j2 : Integrable (fun z : X × X ↦ w z.1 * g z.1 ^ 2 * w z.2) (μ.prod μ) :=
    i2.mul_prod i0
  have j3 : Integrable (fun z : X × X ↦ w z.1 * g z.1 * (w z.2 * g z.2)) (μ.prod μ) :=
    i1.mul_prod i1
  have j4 : Integrable (fun z : X × X ↦ w z.1 * (w z.2 * g z.2 ^ 2)) (μ.prod μ) :=
    i0.mul_prod i2
  have j5 : Integrable
      (fun z : X × X ↦ w z.1 * Real.exp (g z.1) * (w z.2 * Real.exp (-g z.2))) (μ.prod μ) :=
    i3.mul_prod i4
  have j6 : Integrable
      (fun z : X × X ↦ w z.1 * Real.exp (-g z.1) * (w z.2 * Real.exp (g z.2))) (μ.prod μ) :=
    i4.mul_prod i3
  have e1 : ∫ z : X × X, w z.1 * w z.2 ∂(μ.prod μ) = (∫ x, w x ∂μ) * ∫ x, w x ∂μ :=
    integral_prod_mul w w
  have e2 : ∫ z : X × X, w z.1 * g z.1 ^ 2 * w z.2 ∂(μ.prod μ) =
      (∫ x, w x * g x ^ 2 ∂μ) * ∫ x, w x ∂μ :=
    integral_prod_mul (fun x ↦ w x * g x ^ 2) w
  have e3 : ∫ z : X × X, w z.1 * g z.1 * (w z.2 * g z.2) ∂(μ.prod μ) =
      (∫ x, w x * g x ∂μ) * ∫ x, w x * g x ∂μ :=
    integral_prod_mul (fun x ↦ w x * g x) (fun x ↦ w x * g x)
  have e4 : ∫ z : X × X, w z.1 * (w z.2 * g z.2 ^ 2) ∂(μ.prod μ) =
      (∫ x, w x ∂μ) * ∫ x, w x * g x ^ 2 ∂μ :=
    integral_prod_mul w (fun x ↦ w x * g x ^ 2)
  have e5 : ∫ z : X × X, w z.1 * Real.exp (g z.1) * (w z.2 * Real.exp (-g z.2)) ∂(μ.prod μ) =
      (∫ x, w x * Real.exp (g x) ∂μ) * ∫ x, w x * Real.exp (-g x) ∂μ :=
    integral_prod_mul (fun x ↦ w x * Real.exp (g x)) (fun x ↦ w x * Real.exp (-g x))
  have e6 : ∫ z : X × X, w z.1 * Real.exp (-g z.1) * (w z.2 * Real.exp (g z.2)) ∂(μ.prod μ) =
      (∫ x, w x * Real.exp (-g x) ∂μ) * ∫ x, w x * Real.exp (g x) ∂μ :=
    integral_prod_mul (fun x ↦ w x * Real.exp (-g x)) (fun x ↦ w x * Real.exp (g x))
  have k1 : Integrable (fun z : X × X ↦ 2 * (w z.1 * w z.2)) (μ.prod μ) := j1.const_mul 2
  have k3 : Integrable (fun z : X × X ↦ 2 * (w z.1 * g z.1 * (w z.2 * g z.2))) (μ.prod μ) :=
    j3.const_mul 2
  have k12 : Integrable
      (fun z : X × X ↦ 2 * (w z.1 * w z.2) + w z.1 * g z.1 ^ 2 * w z.2) (μ.prod μ) := k1.add j2
  have k123 : Integrable (fun z : X × X ↦ 2 * (w z.1 * w z.2) + w z.1 * g z.1 ^ 2 * w z.2
      - 2 * (w z.1 * g z.1 * (w z.2 * g z.2))) (μ.prod μ) := k12.sub k3
  have k1234 : Integrable (fun z : X × X ↦ 2 * (w z.1 * w z.2) + w z.1 * g z.1 ^ 2 * w z.2
      - 2 * (w z.1 * g z.1 * (w z.2 * g z.2)) + w z.1 * (w z.2 * g z.2 ^ 2)) (μ.prod μ) :=
    k123.add j4
  have k56 : Integrable (fun z : X × X ↦
      w z.1 * Real.exp (g z.1) * (w z.2 * Real.exp (-g z.2))
        + w z.1 * Real.exp (-g z.1) * (w z.2 * Real.exp (g z.2))) (μ.prod μ) := j5.add j6
  have hpt : ∀ z : X × X,
      2 * (w z.1 * w z.2) + w z.1 * g z.1 ^ 2 * w z.2
          - 2 * (w z.1 * g z.1 * (w z.2 * g z.2)) + w z.1 * (w z.2 * g z.2 ^ 2) ≤
        w z.1 * Real.exp (g z.1) * (w z.2 * Real.exp (-g z.2))
          + w z.1 * Real.exp (-g z.1) * (w z.2 * Real.exp (g z.2)) := fun z ↦ by
    have hd := two_add_sq_le_exp_add_exp_neg (g z.1 - g z.2)
    have hww : 0 ≤ w z.1 * w z.2 := mul_nonneg (hw0 z.1) (hw0 z.2)
    have ha : Real.exp (g z.1 - g z.2) = Real.exp (g z.1) * Real.exp (-g z.2) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have hb : Real.exp (-(g z.1 - g z.2)) = Real.exp (-g z.1) * Real.exp (g z.2) := by
      rw [neg_sub, sub_eq_add_neg, Real.exp_add, mul_comm]
    rw [ha, hb] at hd
    have hm := mul_le_mul_of_nonneg_left hd hww
    nlinarith [hm]
  have hmono := integral_mono k1234 k56 hpt
  rw [integral_add k123 j4, integral_sub k12 k3, integral_add k1 j2, integral_const_mul,
    integral_const_mul, e1, e2, e3, e4, integral_add j5 j6, e5, e6] at hmono
  nlinarith [hmono]

/-- THE SUM OF THE TWO LOGARITHMS FROM BELOW: with `Z = ∫ w > 0`,
`log (1 + (∫ w g²) / Z - ((∫ w g) / Z)²) ≤ log (∫ w exp g) + log (∫ w exp (-g)) - 2 log Z`. -/
theorem log_one_add_var_le_log_add_log {w g : X → ℝ} (hw : Measurable w) (hg : Measurable g)
    {M K : ℝ} (hw0 : ∀ x, 0 ≤ w x) (hwM : ∀ x, w x ≤ M) (hgK : ∀ x, |g x| ≤ K)
    (hZ : 0 < ∫ x, w x ∂μ) :
    Real.log (1 + ((∫ x, w x * g x ^ 2 ∂μ) / (∫ x, w x ∂μ)
        - ((∫ x, w x * g x ∂μ) / ∫ x, w x ∂μ) ^ 2)) ≤
      Real.log (∫ x, w x * Real.exp (g x) ∂μ) + Real.log (∫ x, w x * Real.exp (-g x) ∂μ)
        - 2 * Real.log (∫ x, w x ∂μ) := by
  have hsq : ∀ x, |g x ^ 2| ≤ K ^ 2 := fun x ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgK x) 2
  have hexp : ∀ x, |Real.exp (g x)| ≤ Real.exp K := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hgK x))
  have hexpn : ∀ x, |Real.exp (-g x)| ≤ Real.exp K := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hgK x))
  have i0 : Integrable w μ :=
    integrable_of_measurable_of_abs_le μ hw (C := M) fun x ↦ by
      rw [abs_of_nonneg (hw0 x)]
      exact hwM x
  have i1 : Integrable (fun x ↦ w x * g x) μ :=
    integrable_of_measurable_of_abs_le μ (hw.mul hg) (abs_weight_mul_le hw0 hwM hgK)
  have i2 : Integrable (fun x ↦ w x * g x ^ 2) μ :=
    integrable_of_measurable_of_abs_le μ (hw.mul (hg.pow_const 2))
      (abs_weight_mul_le hw0 hwM hsq)
  have i3 : Integrable (fun x ↦ w x * Real.exp (g x)) μ :=
    integrable_of_measurable_of_abs_le μ (hw.mul (Real.measurable_exp.comp hg))
      (abs_weight_mul_le hw0 hwM hexp)
  have i4 : Integrable (fun x ↦ w x * Real.exp (-g x)) μ :=
    integrable_of_measurable_of_abs_le μ (hw.mul (Real.measurable_exp.comp hg.neg))
      (abs_weight_mul_le hw0 hwM hexpn)
  set Z : ℝ := ∫ x, w x ∂μ with hZdef
  set B : ℝ := ∫ x, w x * g x ^ 2 ∂μ with hBdef
  set C : ℝ := ∫ x, w x * g x ∂μ with hCdef
  set Ep : ℝ := ∫ x, w x * Real.exp (g x) ∂μ with hEp
  set Em : ℝ := ∫ x, w x * Real.exp (-g x) ∂μ with hEm
  have hprod : Z ^ 2 + Z * B - C ^ 2 ≤ Ep * Em :=
    sq_add_var_le_integral_exp_mul_integral_exp_neg μ hw hg hw0 hwM hgK
  -- the variance is nonnegative
  have hvar : 0 ≤ B - 2 * (C / Z) * C + (C / Z) ^ 2 * Z := by
    have h := integral_weight_mul_sub_sq μ i0 i1 i2 (C / Z)
    rw [← h]
    exact integral_nonneg fun x ↦ mul_nonneg (hw0 x) (sq_nonneg _)
  have hCZ : C / Z * Z = C := div_mul_cancel₀ C hZ.ne'
  have hvar' : 0 ≤ B / Z - (C / Z) ^ 2 := by
    have e : B - 2 * (C / Z) * C + (C / Z) ^ 2 * Z = Z * (B / Z - (C / Z) ^ 2) := by
      have hBZ : B / Z * Z = B := div_mul_cancel₀ B hZ.ne'
      calc B - 2 * (C / Z) * C + (C / Z) ^ 2 * Z
          = B / Z * Z - 2 * (C / Z) * (C / Z * Z) + (C / Z) ^ 2 * Z := by rw [hBZ, hCZ]
        _ = Z * (B / Z - (C / Z) ^ 2) := by ring
    rw [e] at hvar
    exact nonneg_of_mul_nonneg_right hvar hZ
  have hEp_pos : 0 < Ep := by
    have hle : Real.exp (-K) * Z ≤ Ep := by
      rw [hZdef, hEp, ← integral_const_mul]
      refine integral_mono (i0.const_mul _) i3 fun x ↦ ?_
      have h1 : Real.exp (-K) ≤ Real.exp (g x) :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hgK x)).1])
      have h2 := mul_le_mul_of_nonneg_left h1 (hw0 x)
      linarith
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZ) hle
  have hEm_pos : 0 < Em := by
    have hle : Real.exp (-K) * Z ≤ Em := by
      rw [hZdef, hEm, ← integral_const_mul]
      refine integral_mono (i0.const_mul _) i4 fun x ↦ ?_
      have h1 : Real.exp (-K) ≤ Real.exp (-g x) :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hgK x)).2])
      have h2 := mul_le_mul_of_nonneg_left h1 (hw0 x)
      linarith
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZ) hle
  have hV1 : 0 < 1 + (B / Z - (C / Z) ^ 2) := by linarith
  have hfac : Z ^ 2 * (1 + (B / Z - (C / Z) ^ 2)) = Z ^ 2 + Z * B - C ^ 2 := by
    have hBZ : B / Z * Z = B := div_mul_cancel₀ B hZ.ne'
    calc Z ^ 2 * (1 + (B / Z - (C / Z) ^ 2))
        = Z ^ 2 + Z * (B / Z * Z) - (C / Z * Z) ^ 2 := by ring
      _ = Z ^ 2 + Z * B - C ^ 2 := by rw [hBZ, hCZ]
  have hle : Z ^ 2 * (1 + (B / Z - (C / Z) ^ 2)) ≤ Ep * Em := by
    rw [hfac]
    exact hprod
  have hlog := Real.log_le_log (mul_pos (pow_pos hZ 2) hV1) hle
  rw [Real.log_mul (pow_pos hZ 2).ne' hV1.ne', Real.log_mul hEp_pos.ne' hEm_pos.ne',
    Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- THE LOGARITHM OF A TILTED INTEGRAL FROM ABOVE: with `Z = ∫ w > 0` and `|h| ≤ δ`,
`log (∫ w exp h) ≤ log Z + (∫ w h) / Z + (exp (2 δ) / 2) ((∫ w h²) / Z - ((∫ w h) / Z)²)`. -/
theorem log_integral_weight_mul_exp_le {w h : X → ℝ} (hw : Measurable w) (hh : Measurable h)
    {M δ : ℝ} (hw0 : ∀ x, 0 ≤ w x) (hwM : ∀ x, w x ≤ M) (hhδ : ∀ x, |h x| ≤ δ)
    (hZ : 0 < ∫ x, w x ∂μ) :
    Real.log (∫ x, w x * Real.exp (h x) ∂μ) ≤
      Real.log (∫ x, w x ∂μ) + (∫ x, w x * h x ∂μ) / (∫ x, w x ∂μ)
        + Real.exp (2 * δ) / 2 * ((∫ x, w x * h x ^ 2 ∂μ) / (∫ x, w x ∂μ)
          - ((∫ x, w x * h x ∂μ) / ∫ x, w x ∂μ) ^ 2) := by
  have hsq : ∀ x, |h x ^ 2| ≤ δ ^ 2 := fun x ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hhδ x) 2
  have hexp : ∀ x, |Real.exp (h x)| ≤ Real.exp δ := fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hhδ x))
  have i0 : Integrable w μ :=
    integrable_of_measurable_of_abs_le μ hw (C := M) fun x ↦ by
      rw [abs_of_nonneg (hw0 x)]
      exact hwM x
  have i1 : Integrable (fun x ↦ w x * h x) μ :=
    integrable_of_measurable_of_abs_le μ (hw.mul hh) (abs_weight_mul_le hw0 hwM hhδ)
  have i2 : Integrable (fun x ↦ w x * h x ^ 2) μ :=
    integrable_of_measurable_of_abs_le μ (hw.mul (hh.pow_const 2))
      (abs_weight_mul_le hw0 hwM hsq)
  have i3 : Integrable (fun x ↦ w x * Real.exp (h x)) μ :=
    integrable_of_measurable_of_abs_le μ (hw.mul (Real.measurable_exp.comp hh))
      (abs_weight_mul_le hw0 hwM hexp)
  set Z : ℝ := ∫ x, w x ∂μ with hZdef
  set B : ℝ := ∫ x, w x * h x ^ 2 ∂μ with hBdef
  set C : ℝ := ∫ x, w x * h x ∂μ with hCdef
  set E : ℝ := ∫ x, w x * Real.exp (h x) ∂μ with hE
  set m : ℝ := C / Z with hm
  set c : ℝ := Real.exp (2 * δ) / 2 with hc
  have hc0 : 0 ≤ c := by
    rw [hc]
    positivity
  have hCZ : m * Z = C := div_mul_cancel₀ C hZ.ne'
  -- the mean is at most `δ` in absolute value
  have hmδ : |m| ≤ δ := by
    have hup : C ≤ δ * Z := by
      rw [hCdef, hZdef, ← integral_const_mul]
      refine integral_mono i1 (i0.const_mul _) fun x ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hhδ x)) (hw0 x)
      linarith
    have hlo : -(δ * Z) ≤ C := by
      have h2 : ∫ x, -δ * w x ∂μ ≤ ∫ x, w x * h x ∂μ := by
        refine integral_mono (i0.const_mul _) i1 fun x ↦ ?_
        have h1 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hhδ x)) (hw0 x)
        linarith
      rw [integral_const_mul] at h2
      linarith
    rw [abs_le]
    constructor
    · rw [hm, le_div_iff₀ hZ]
      linarith
    · rw [hm, div_le_iff₀ hZ]
      linarith
  have hX : ∀ x, |h x - m| ≤ 2 * δ := fun x ↦ by
    have h1 := abs_le.mp (hhδ x)
    have h2 := abs_le.mp hmδ
    rw [abs_le]
    constructor <;> linarith
  -- the pointwise bound and its integral
  have k1 : Integrable (fun x ↦ w x * (h x - m) ^ 2) μ := by
    have e : (fun x ↦ w x * (h x - m) ^ 2) =
        fun x ↦ w x * h x ^ 2 - 2 * m * (w x * h x) + m ^ 2 * w x := by
      funext x
      ring
    rw [e]
    exact (i2.sub (i1.const_mul (2 * m))).add (i0.const_mul (m ^ 2))
  have k2 : Integrable (fun x ↦ w x + (w x * h x - m * w x)) μ :=
    i0.add (i1.sub (i0.const_mul m) : Integrable (fun x ↦ w x * h x - m * w x) μ)
  have k3 : Integrable (fun x ↦ c * (w x * (h x - m) ^ 2)) μ := k1.const_mul c
  have k4 : Integrable (fun x ↦ w x + (w x * h x - m * w x) + c * (w x * (h x - m) ^ 2)) μ :=
    k2.add k3
  have k5 : Integrable (fun x ↦ Real.exp (-m) * (w x * Real.exp (h x))) μ :=
    i3.const_mul (Real.exp (-m))
  have hpt : ∀ x, Real.exp (-m) * (w x * Real.exp (h x)) ≤
      w x + (w x * h x - m * w x) + c * (w x * (h x - m) ^ 2) := fun x ↦ by
    have hb := exp_le_one_add_id_add_half_sq_exp_abs (h x - m)
    have habs : Real.exp |h x - m| ≤ Real.exp (2 * δ) := Real.exp_le_exp.mpr (hX x)
    have h1 : (h x - m) ^ 2 / 2 * Real.exp |h x - m| ≤ c * (h x - m) ^ 2 := by
      have h3 : (h x - m) ^ 2 / 2 * Real.exp |h x - m| ≤
          (h x - m) ^ 2 / 2 * Real.exp (2 * δ) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
      have h4 : (h x - m) ^ 2 / 2 * Real.exp (2 * δ) = c * (h x - m) ^ 2 := by
        rw [hc]
        ring
      linarith
    have hexp' : Real.exp (h x - m) = Real.exp (-m) * Real.exp (h x) := by
      rw [sub_eq_add_neg, Real.exp_add, mul_comm]
    have h5 : Real.exp (-m) * Real.exp (h x) ≤ 1 + (h x - m) + c * (h x - m) ^ 2 := by
      rw [← hexp']
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (hw0 x)
    nlinarith [h6]
  have hmono := integral_mono k5 k4 hpt
  have k6 : Integrable (fun x ↦ m * w x) μ := i0.const_mul m
  have k7 : Integrable (fun x ↦ w x * h x - m * w x) μ := i1.sub k6
  have hI1 : ∫ x, w x + (w x * h x - m * w x) ∂μ = Z := by
    rw [integral_add i0 k7, integral_sub i1 k6, integral_const_mul, ← hZdef, ← hCdef]
    linarith [hCZ]
  have hI2 : ∫ x, w x * (h x - m) ^ 2 ∂μ = Z * (B / Z - m ^ 2) := by
    rw [integral_weight_mul_sub_sq μ i0 i1 i2 m, ← hBdef, ← hCdef, ← hZdef]
    have hBZ : B / Z * Z = B := div_mul_cancel₀ B hZ.ne'
    calc B - 2 * m * C + m ^ 2 * Z = B / Z * Z - 2 * m * (m * Z) + m ^ 2 * Z := by
          rw [hBZ, hCZ]
      _ = Z * (B / Z - m ^ 2) := by ring
  rw [integral_add k2 k3, hI1, integral_const_mul, integral_const_mul, hI2] at hmono
  have hE_pos : 0 < E := by
    have hle : Real.exp (-δ) * Z ≤ E := by
      rw [hZdef, hE, ← integral_const_mul]
      refine integral_mono (i0.const_mul _) i3 fun x ↦ ?_
      have h1 : Real.exp (-δ) ≤ Real.exp (h x) :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hhδ x)).1])
      have h2 := mul_le_mul_of_nonneg_left h1 (hw0 x)
      linarith
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZ) hle
  set V : ℝ := B / Z - m ^ 2 with hV
  have hstep : Real.exp (-m) * E ≤ Z * Real.exp (c * V) := by
    have h1 := Real.add_one_le_exp (c * V)
    have h2 := mul_le_mul_of_nonneg_left h1 hZ.le
    nlinarith [hmono, h2]
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hE_pos) hstep
  rw [Real.log_mul (Real.exp_pos _).ne' hE_pos.ne', Real.log_exp,
    Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith

end Abstract

/-! ## 2. The kernel of a coarse link at three fine fields -/

section Link

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The weight of the link measure of the mean of the two actions of the fine fields `Up`,
`Um` at the coarse link `ℓ`. -/
def meanActWeight {Nf Nc : Fin 4 → ℕ} (s : G → ℝ) (a : ℝ) (Up Um : Link4D Nf → G)
    (ℓ : Link4D Nc) (v : G) : ℝ :=
  Real.exp ((stapledLinkAct s a Up ℓ v + stapledLinkAct s a Um ℓ v) / 2)

/-- The mean of a function of the coarse value under the link measure of the mean of the two
actions. -/
def meanActMean {Nf Nc : Fin 4 → ℕ} (s : G → ℝ) (a : ℝ) (Up Um : Link4D Nf → G)
    (ℓ : Link4D Nc) (f : G → ℝ) : ℝ :=
  (∫ v : G, meanActWeight G s a Up Um ℓ v * f v ∂(probHaar G)) /
    ∫ v : G, meanActWeight G s a Up Um ℓ v ∂(probHaar G)

/-- The variance of a function of the coarse value under the link measure of the mean of the
two actions. -/
def meanActVar {Nf Nc : Fin 4 → ℕ} (s : G → ℝ) (a : ℝ) (Up Um : Link4D Nf → G)
    (ℓ : Link4D Nc) (f : G → ℝ) : ℝ :=
  (∫ v : G, meanActWeight G s a Up Um ℓ v * f v ^ 2 ∂(probHaar G)) /
      (∫ v : G, meanActWeight G s a Up Um ℓ v ∂(probHaar G))
    - ((∫ v : G, meanActWeight G s a Up Um ℓ v * f v ∂(probHaar G)) /
      ∫ v : G, meanActWeight G s a Up Um ℓ v ∂(probHaar G)) ^ 2

/-- Half the difference of the two actions. -/
def actHalfDiff {Nf Nc : Fin 4 → ℕ} (s : G → ℝ) (a : ℝ) (Up Um : Link4D Nf → G)
    (ℓ : Link4D Nc) (v : G) : ℝ :=
  (stapledLinkAct s a Up ℓ v - stapledLinkAct s a Um ℓ v) / 2

/-- The action of a third fine field less the mean of the two actions. -/
def actSecondDiff {Nf Nc : Fin 4 → ℕ} (s : G → ℝ) (a : ℝ) (Up Um U0 : Link4D Nf → G)
    (ℓ : Link4D Nc) (v : G) : ℝ :=
  stapledLinkAct s a U0 ℓ v - (stapledLinkAct s a Up ℓ v + stapledLinkAct s a Um ℓ v) / 2

/-- THE MIDPOINT DEFECT OF THE KERNEL OF A COARSE LINK FROM BELOW. For three fine fields `Up`,
`Um`, `U0`, a coarse link `ℓ` and a coarse value `v₀`, with `g` half the difference of the
actions of `Up` and `Um`, `h` the action of `U0` less their mean, `|h| ≤ δ`, and mean and
variance under the link measure of the mean of the two actions:
`(1/2) log (1 + Var g) + (h v₀ - E h) - (exp (2 δ) / 2) Var h ≤
  (-log ker(Up; v₀) - log ker(Um; v₀)) / 2 + log ker(U0; v₀)`. -/
theorem linkKer_midpoint_defect_ge {Nf Nc : Fin 4 → ℕ} {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) (Up Um U0 : Link4D Nf → G) (ℓ : Link4D Nc) (v₀ : G) {δ : ℝ}
    (hδ : ∀ v, |actSecondDiff G s a Up Um U0 ℓ v| ≤ δ) :
    Real.log (1 + meanActVar G s a Up Um ℓ (actHalfDiff G s a Up Um ℓ)) / 2
        + (actSecondDiff G s a Up Um U0 ℓ v₀
          - meanActMean G s a Up Um ℓ (actSecondDiff G s a Up Um U0 ℓ))
        - Real.exp (2 * δ) / 2 * meanActVar G s a Up Um ℓ (actSecondDiff G s a Up Um U0 ℓ) ≤
      (-Real.log (stapledLinkKer G s a Up ℓ v₀) + -Real.log (stapledLinkKer G s a Um ℓ v₀)) / 2
        - -Real.log (stapledLinkKer G s a U0 ℓ v₀) := by
  have hcp : Continuous fun v : G ↦ stapledLinkAct s a Up ℓ v :=
    continuous_stapledLinkAct_value hs a Up ℓ
  have hcm : Continuous fun v : G ↦ stapledLinkAct s a Um ℓ v :=
    continuous_stapledLinkAct_value hs a Um ℓ
  have hc0 : Continuous fun v : G ↦ stapledLinkAct s a U0 ℓ v :=
    continuous_stapledLinkAct_value hs a U0 ℓ
  have hwc : Continuous (meanActWeight G s a Up Um ℓ) :=
    Real.continuous_exp.comp ((hcp.add hcm).div_const 2)
  have hgc : Continuous (actHalfDiff G s a Up Um ℓ) := (hcp.sub hcm).div_const 2
  have hhc : Continuous (actSecondDiff G s a Up Um U0 ℓ) :=
    hc0.sub ((hcp.add hcm).div_const 2)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hwc.continuousOn
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hgc.continuousOn
  have hw0 : ∀ v, 0 ≤ meanActWeight G s a Up Um ℓ v := fun v ↦ (Real.exp_pos _).le
  have hwM : ∀ v, meanActWeight G s a Up Um ℓ v ≤ M := fun v ↦
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM v (Set.mem_univ v))
  have hgK : ∀ v, |actHalfDiff G s a Up Um ℓ v| ≤ K := fun v ↦ by
    simpa [Real.norm_eq_abs] using hK v (Set.mem_univ v)
  have hZ : 0 < ∫ v : G, meanActWeight G s a Up Um ℓ v ∂(probHaar G) :=
    integral_exp_pos (hwc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hA3 := log_one_add_var_le_log_add_log (probHaar G) hwc.measurable hgc.measurable hw0 hwM
    hgK hZ
  have hA4 := log_integral_weight_mul_exp_le (probHaar G) hwc.measurable hhc.measurable hw0 hwM
    hδ hZ
  -- the three normalisers as tilted integrals of the weight
  have hNp : stapledLinkNorm G s a Up ℓ = ∫ v : G, meanActWeight G s a Up Um ℓ v *
      Real.exp (actHalfDiff G s a Up Um ℓ v) ∂(probHaar G) := by
    unfold stapledLinkNorm
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    change Real.exp (stapledLinkAct s a Up ℓ v) =
      meanActWeight G s a Up Um ℓ v * Real.exp (actHalfDiff G s a Up Um ℓ v)
    unfold meanActWeight actHalfDiff
    rw [← Real.exp_add]
    congr 1
    ring
  have hNm : stapledLinkNorm G s a Um ℓ = ∫ v : G, meanActWeight G s a Up Um ℓ v *
      Real.exp (-actHalfDiff G s a Up Um ℓ v) ∂(probHaar G) := by
    unfold stapledLinkNorm
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    change Real.exp (stapledLinkAct s a Um ℓ v) =
      meanActWeight G s a Up Um ℓ v * Real.exp (-actHalfDiff G s a Up Um ℓ v)
    unfold meanActWeight actHalfDiff
    rw [← Real.exp_add]
    congr 1
    ring
  have hN0 : stapledLinkNorm G s a U0 ℓ = ∫ v : G, meanActWeight G s a Up Um ℓ v *
      Real.exp (actSecondDiff G s a Up Um U0 ℓ v) ∂(probHaar G) := by
    unfold stapledLinkNorm
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    change Real.exp (stapledLinkAct s a U0 ℓ v) =
      meanActWeight G s a Up Um ℓ v * Real.exp (actSecondDiff G s a Up Um U0 ℓ v)
    unfold meanActWeight actSecondDiff
    rw [← Real.exp_add]
    congr 1
    ring
  have hker : ∀ U : Link4D Nf → G, Real.log (stapledLinkKer G s a U ℓ v₀) =
      stapledLinkAct s a U ℓ v₀ - Real.log (stapledLinkNorm G s a U ℓ) := fun U ↦ by
    unfold stapledLinkKer
    rw [Real.log_div (Real.exp_pos _).ne' (stapledLinkNorm_pos G hs a U ℓ).ne', Real.log_exp]
  have hh0 : actSecondDiff G s a Up Um U0 ℓ v₀ =
      stapledLinkAct s a U0 ℓ v₀ -
        (stapledLinkAct s a Up ℓ v₀ + stapledLinkAct s a Um ℓ v₀) / 2 := rfl
  rw [← hNp, ← hNm] at hA3
  rw [← hN0] at hA4
  rw [hker Up, hker Um, hker U0, hh0]
  unfold meanActVar meanActMean
  linarith [hA3, hA4]

end Link

end

end Aperanton.MidpointDefectOfTheLinkKernelFromTheVarianceOfTheLinkMeasureAtTheMeanAction4D
