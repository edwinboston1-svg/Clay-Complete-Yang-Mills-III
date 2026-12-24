/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferenceAlongAnyMoveFromBelowWithTheVarianceAtEveryDepthOfTheLadder4D
/-!
# The product of two means from a pointwise bound of the product and the range of one factor

Namespace
`Aperanton.ProductOfTwoMeansFromAPointwiseBoundOfTheProductAndTheRangeOfOneFactor4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

A probability measure on any measurable space; the Bochner integral; `Real.log`, `Real.exp`,
`Real.cosh`.

## What it proves

1. `integral_mul_integral_le_of_mul_le_of_range`: THE PRODUCT OF TWO MEANS. For `a` with
   values in `[α, ρ² α]` (`α > 0`, `ρ ≥ 1`), `b ≥ 0`, and `χ ≥ 0` of mean at most `p` with
   `a b ≤ q² + (qb² - q²) χ` at every point (`0 < q ≤ qb`):

       (∫ a) (∫ b) ≤ (q (1 + ρ²) / (2 ρ) + p ρ (qb² - q²) / (2 q))².

2. `neg_log_add_neg_log_ge_of_mul_le_of_range`: THE SUM OF TWO FIRST DIFFERENCES OF A FREE
   ENERGY. With `q = exp (-s)`, `ρ = exp (w / 2)`, `qb = exp K`, `-s ≤ K`, and `∫ b > 0`:

       2 s - w² / 4 - p exp (w / 2) (exp (2 (K + s)) - 1) ≤ -log ∫ a - log ∫ b.

## The row

For a free energy `F = -log ∫ W` and two moved weights, the two first differences are
`-log E[exp (-D₊)]` and `-log E[exp (-D₋)]` under the Gibbs mean. With `a`, `b` the means of
`exp (-D₊)`, `exp (-D₋)` given the outside of a region (the tower rule: `E[exp (-D₊)] = E[a]`),
statement 2 gives the second difference of the free energy from below FROM: a bound
`a b ≤ exp (-2 s)` of the product of the two regional means at the good outsides (the
midpoint inequality of the integral over the region), a bound `exp (2 K)` at all outsides,
the ratio `exp w` of the largest to the smallest value of ONE of the two regional means over
the outsides, and the weight `p` of the bad outsides. The first differences enter through
`w` to the SECOND order (`w² / 4`): the first order of `a` and `b` over the outsides cancels
in the product of the means, by the inequality `x + q² / x ≤ q / ρ + q ρ` on `[q / ρ, q ρ]`
(Kantorovich's inequality for the pair). A bound of the two means one by one
(`(∫ a)(∫ b) ≤ ρ² q²`) would hold `w` to the first order.

## The constants at the values the hypotheses force

At `w = 0`, `p = 0` the bound is `2 s`: the regional midpoint bound passes to the free
energy whole. With `w = 4 δ θ^J` (a shield of `J` clean groups for first differences at
most `δ`) the loss is `4 δ² θ^(2J)`; with `K + s` of the second order in the move the last
term is `p exp (w / 2)` times a quantity of the second order.

## The controls

`a` constant equal to `q`, `b = q`, `χ = 0`, `ρ = 1`: both sides of statement 1 read `q²`.
For `a` with the two values `α` and `ρ² α` of weights one half and `b = q² / a`:
`(∫ a)(∫ b) = q² (1 + ρ²)² / (4 ρ²)`, the right side of statement 1 at `p = 0`: the constant
is attained.

## The field it works towards

The passage of a midpoint bound of the integral over a region of the fine field at a fixed
outside to the second difference of the integrated slice under the lattice's own measure
(item (D) of the reading at root 1000 in the plan of the seven statements, Tasks B1, B2):
the lower half of part (d1) of the rung theorem at the first rung, on the way to the fields
`hrung`, `hpos`, `hneg` of root 2215 at the rungs below the top (the moment clause of
`CoverSpanningCutSetLayer2AHyp`, root 626; the premise `h2A` of the end theorem, root 1594).

## The names it supplies

`integral_mul_integral_le_of_mul_le_of_range`;
`neg_log_add_neg_log_ge_of_mul_le_of_range`.

## The domain of the statements

Every probability measure on every measurable space; integrable `a`, `b`, `χ`.
-/

set_option autoImplicit false

namespace Aperanton.ProductOfTwoMeansFromAPointwiseBoundOfTheProductAndTheRangeOfOneFactor4D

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

noncomputable section

/-! ## Section 1. The product of two means -/

/-- **THE PRODUCT OF TWO MEANS FROM A POINTWISE BOUND OF THE PRODUCT AND THE RANGE OF ONE
    FACTOR.** Under a probability measure: a function `a` with values in `[α, ρ² α]`,
    `α > 0`, `ρ ≥ 1`, a function `b ≥ 0`, and a function `χ ≥ 0` of mean at most `p` with
    `a b ≤ q² + (qb² - q²) χ` at every point, `0 < q ≤ qb`. Then

        (∫ a) (∫ b) ≤ (q (1 + ρ²) / (2 ρ) + p ρ (qb² - q²) / (2 q))². -/
theorem integral_mul_integral_le_of_mul_le_of_range {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {a b χ : Ω → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hχ : Integrable χ μ)
    {α ρ q qb p : ℝ} (hα : 0 < α) (hρ : 1 ≤ ρ) (hq : 0 < q) (hqb : q ≤ qb)
    (hlo : ∀ ω, α ≤ a ω) (hhi : ∀ ω, a ω ≤ ρ ^ 2 * α) (hb0 : ∀ ω, 0 ≤ b ω)
    (hχ0 : ∀ ω, 0 ≤ χ ω) (hχp : ∫ ω, χ ω ∂μ ≤ p)
    (hprod : ∀ ω, a ω * b ω ≤ q ^ 2 + (qb ^ 2 - q ^ 2) * χ ω) :
    (∫ ω, a ω ∂μ) * (∫ ω, b ω ∂μ) ≤
      (q * (1 + ρ ^ 2) / (2 * ρ) + p * ρ * (qb ^ 2 - q ^ 2) / (2 * q)) ^ 2 := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le one_pos hρ
  have hρne : ρ ≠ 0 := hρ0.ne'
  have hαne : α ≠ 0 := hα.ne'
  have hqne : q ≠ 0 := hq.ne'
  have ht0 : 0 < q / (ρ * α) := div_pos hq (mul_pos hρ0 hα)
  have hE : 0 ≤ qb ^ 2 - q ^ 2 := by nlinarith only [hq, hqb]
  have hD : 0 ≤ ρ * (qb ^ 2 - q ^ 2) / q := div_nonneg (mul_nonneg hρ0.le hE) hq.le
  -- the pointwise bound
  have hpt : ∀ ω, q / (ρ * α) * a ω + b ω / (q / (ρ * α)) ≤
      q * (1 + ρ ^ 2) / ρ + ρ * (qb ^ 2 - q ^ 2) / q * χ ω := by
    intro ω
    have ha0 : 0 < a ω := lt_of_lt_of_le hα (hlo ω)
    have hane : a ω ≠ 0 := ha0.ne'
    have hu0 : 0 < q / (ρ * α) * a ω := mul_pos ht0 ha0
    have hulo : q / ρ ≤ q / (ρ * α) * a ω := by
      have h1 : q / (ρ * α) * α ≤ q / (ρ * α) * a ω :=
        mul_le_mul_of_nonneg_left (hlo ω) ht0.le
      have h2 : q / (ρ * α) * α = q / ρ := by
        field_simp
      rw [h2] at h1
      exact h1
    have huhi : q / (ρ * α) * a ω ≤ q * ρ := by
      have h1 : q / (ρ * α) * a ω ≤ q / (ρ * α) * (ρ ^ 2 * α) :=
        mul_le_mul_of_nonneg_left (hhi ω) ht0.le
      have h2 : q / (ρ * α) * (ρ ^ 2 * α) = q * ρ := by
        field_simp
      rw [h2] at h1
      exact h1
    have hbt : b ω / (q / (ρ * α)) ≤
        (q ^ 2 + (qb ^ 2 - q ^ 2) * χ ω) / (q / (ρ * α) * a ω) := by
      rw [div_le_div_iff₀ ht0 hu0]
      have h := mul_le_mul_of_nonneg_right (hprod ω) ht0.le
      calc b ω * (q / (ρ * α) * a ω) = a ω * b ω * (q / (ρ * α)) := by ring
        _ ≤ (q ^ 2 + (qb ^ 2 - q ^ 2) * χ ω) * (q / (ρ * α)) := h
    have h1 : q / (ρ * α) * a ω + q ^ 2 / (q / (ρ * α) * a ω) ≤ q / ρ + q * ρ := by
      have e : q / ρ + q * ρ - (q / (ρ * α) * a ω + q ^ 2 / (q / (ρ * α) * a ω)) =
          (q / (ρ * α) * a ω - q / ρ) * (q * ρ - q / (ρ * α) * a ω) /
            (q / (ρ * α) * a ω) := by
        field_simp
        ring
      have h0 : 0 ≤ (q / (ρ * α) * a ω - q / ρ) * (q * ρ - q / (ρ * α) * a ω) /
          (q / (ρ * α) * a ω) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hulo) (sub_nonneg.mpr huhi)) hu0.le
      linarith only [e, h0]
    have hEχ : 0 ≤ (qb ^ 2 - q ^ 2) * χ ω := mul_nonneg hE (hχ0 ω)
    have h2 : (qb ^ 2 - q ^ 2) * χ ω / (q / (ρ * α) * a ω) ≤
        ρ * (qb ^ 2 - q ^ 2) / q * χ ω := by
      have hinv : 1 / (q / (ρ * α) * a ω) ≤ ρ / q := by
        rw [div_le_div_iff₀ hu0 hq, one_mul]
        have h3 := (div_le_iff₀ hρ0).mp hulo
        linarith only [h3]
      calc (qb ^ 2 - q ^ 2) * χ ω / (q / (ρ * α) * a ω)
          = (qb ^ 2 - q ^ 2) * χ ω * (1 / (q / (ρ * α) * a ω)) := by ring
        _ ≤ (qb ^ 2 - q ^ 2) * χ ω * (ρ / q) := mul_le_mul_of_nonneg_left hinv hEχ
        _ = ρ * (qb ^ 2 - q ^ 2) / q * χ ω := by ring
    have h4 : (q ^ 2 + (qb ^ 2 - q ^ 2) * χ ω) / (q / (ρ * α) * a ω) =
        q ^ 2 / (q / (ρ * α) * a ω) + (qb ^ 2 - q ^ 2) * χ ω / (q / (ρ * α) * a ω) :=
      add_div _ _ _
    have h5 : q / ρ + q * ρ = q * (1 + ρ ^ 2) / ρ := by
      field_simp
    linarith only [hbt, h1, h2, h4, h5]
  -- the mean of the pointwise bound
  have hI1 : ∫ ω, (q / (ρ * α) * a ω + b ω / (q / (ρ * α))) ∂μ =
      q / (ρ * α) * (∫ ω, a ω ∂μ) + (∫ ω, b ω ∂μ) / (q / (ρ * α)) := by
    rw [integral_add (ha.const_mul _) (hb.div_const _), integral_const_mul, integral_div]
  have hc : ∫ _ω : Ω, q * (1 + ρ ^ 2) / ρ ∂μ = q * (1 + ρ ^ 2) / ρ := by
    simp
  have hI2 : ∫ ω, (q * (1 + ρ ^ 2) / ρ + ρ * (qb ^ 2 - q ^ 2) / q * χ ω) ∂μ =
      q * (1 + ρ ^ 2) / ρ + ρ * (qb ^ 2 - q ^ 2) / q * (∫ ω, χ ω ∂μ) := by
    rw [integral_add (integrable_const _) (hχ.const_mul _), hc, integral_const_mul]
  have hmono : ∫ ω, (q / (ρ * α) * a ω + b ω / (q / (ρ * α))) ∂μ ≤
      ∫ ω, (q * (1 + ρ ^ 2) / ρ + ρ * (qb ^ 2 - q ^ 2) / q * χ ω) ∂μ :=
    integral_mono ((ha.const_mul _).add (hb.div_const _))
      ((integrable_const _).add (hχ.const_mul _)) hpt
  rw [hI1, hI2] at hmono
  have hDp : ρ * (qb ^ 2 - q ^ 2) / q * (∫ ω, χ ω ∂μ) ≤ ρ * (qb ^ 2 - q ^ 2) / q * p :=
    mul_le_mul_of_nonneg_left hχp hD
  have hIa : 0 ≤ ∫ ω, a ω ∂μ := integral_nonneg fun ω ↦ hα.le.trans (hlo ω)
  have hIb : 0 ≤ ∫ ω, b ω ∂μ := integral_nonneg hb0
  have hx0 : 0 ≤ q / (ρ * α) * (∫ ω, a ω ∂μ) := mul_nonneg ht0.le hIa
  have hy0 : 0 ≤ (∫ ω, b ω ∂μ) / (q / (ρ * α)) := div_nonneg hIb ht0.le
  have hxy : (∫ ω, a ω ∂μ) * (∫ ω, b ω ∂μ) =
      q / (ρ * α) * (∫ ω, a ω ∂μ) * ((∫ ω, b ω ∂μ) / (q / (ρ * α))) := by
    field_simp
  have hamgm : q / (ρ * α) * (∫ ω, a ω ∂μ) * ((∫ ω, b ω ∂μ) / (q / (ρ * α))) ≤
      ((q / (ρ * α) * (∫ ω, a ω ∂μ) + (∫ ω, b ω ∂μ) / (q / (ρ * α))) / 2) ^ 2 := by
    nlinarith only [sq_nonneg (q / (ρ * α) * (∫ ω, a ω ∂μ) -
      (∫ ω, b ω ∂μ) / (q / (ρ * α)))]
  have hle : (q / (ρ * α) * (∫ ω, a ω ∂μ) + (∫ ω, b ω ∂μ) / (q / (ρ * α))) / 2 ≤
      q * (1 + ρ ^ 2) / (2 * ρ) + p * ρ * (qb ^ 2 - q ^ 2) / (2 * q) := by
    have e : q * (1 + ρ ^ 2) / (2 * ρ) + p * ρ * (qb ^ 2 - q ^ 2) / (2 * q) =
        (q * (1 + ρ ^ 2) / ρ + ρ * (qb ^ 2 - q ^ 2) / q * p) / 2 := by
      field_simp
    rw [e]
    linarith only [hmono, hDp]
  have hsq := pow_le_pow_left₀ (by linarith only [hx0, hy0] :
    (0 : ℝ) ≤ (q / (ρ * α) * (∫ ω, a ω ∂μ) + (∫ ω, b ω ∂μ) / (q / (ρ * α))) / 2) hle 2
  rw [hxy]
  exact hamgm.trans hsq

/-! ## Section 2. The two first differences of a free energy -/

/-- **THE SUM OF TWO FIRST DIFFERENCES OF A FREE ENERGY FROM A POINTWISE BOUND OF THE PRODUCT
    OF TWO CONDITIONAL MEANS.** Under a probability measure: `a` with values in
    `[α, exp w α]`, `b ≥ 0` of positive mean, and `χ ≥ 0` of mean at most `p` with
    `a b ≤ exp (-2 s) + (exp (2 K) - exp (-2 s)) χ` at every point, `-s ≤ K`. Then

        2 s - w² / 4 - p exp (w / 2) (exp (2 (K + s)) - 1) ≤ -log ∫ a - log ∫ b. -/
theorem neg_log_add_neg_log_ge_of_mul_le_of_range {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {a b χ : Ω → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hχ : Integrable χ μ)
    {α s w K p : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hsK : -s ≤ K) (hp : 0 ≤ p)
    (hlo : ∀ ω, α ≤ a ω) (hhi : ∀ ω, a ω ≤ Real.exp w * α) (hb0 : ∀ ω, 0 ≤ b ω)
    (hbpos : 0 < ∫ ω, b ω ∂μ)
    (hχ0 : ∀ ω, 0 ≤ χ ω) (hχp : ∫ ω, χ ω ∂μ ≤ p)
    (hprod : ∀ ω, a ω * b ω ≤
      Real.exp (-(2 * s)) + (Real.exp (2 * K) - Real.exp (-(2 * s))) * χ ω) :
    2 * s - w ^ 2 / 4 - p * Real.exp (w / 2) * (Real.exp (2 * (K + s)) - 1) ≤
      -Real.log (∫ ω, a ω ∂μ) + -Real.log (∫ ω, b ω ∂μ) := by
  have hA0 : 0 < Real.exp (w / 2) := Real.exp_pos _
  have hB0 : 0 < Real.exp (-s) := Real.exp_pos _
  have hA1 : 1 ≤ Real.exp (w / 2) := Real.one_le_exp (by linarith only [hw])
  have hA2 : Real.exp (w / 2) ^ 2 = Real.exp w := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hB2 : Real.exp (-s) ^ 2 = Real.exp (-(2 * s)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hC2 : Real.exp K ^ 2 = Real.exp (2 * K) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hBC : Real.exp (-s) ≤ Real.exp K := Real.exp_le_exp.mpr hsK
  have h1 := integral_mul_integral_le_of_mul_le_of_range μ ha hb hχ hα hA1 hB0 hBC hlo
    (fun ω ↦ by rw [hA2]; exact hhi ω) hb0 hχ0 hχp
    (fun ω ↦ by rw [hB2, hC2]; exact hprod ω)
  have hexp : Real.exp (2 * (K + s)) = Real.exp K ^ 2 / Real.exp (-s) ^ 2 := by
    rw [eq_div_iff (pow_pos hB0 2).ne', hB2, hC2, ← Real.exp_add]
    congr 1
    ring
  have hratio : 1 ≤ Real.exp (2 * (K + s)) := Real.one_le_exp (by linarith only [hsK])
  have hy0 : 0 ≤ p * Real.exp (w / 2) * (Real.exp (2 * (K + s)) - 1) / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hp hA0.le) (sub_nonneg.mpr hratio)) (by norm_num)
  have hM : Real.exp (-s) * (1 + Real.exp (w / 2) ^ 2) / (2 * Real.exp (w / 2)) +
        p * Real.exp (w / 2) * (Real.exp K ^ 2 - Real.exp (-s) ^ 2) / (2 * Real.exp (-s)) =
      Real.exp (-s) * (Real.cosh (w / 2) +
        p * Real.exp (w / 2) * (Real.exp (2 * (K + s)) - 1) / 2) := by
    rw [hexp, Real.cosh_eq, Real.exp_neg (w / 2)]
    field_simp
    ring
  rw [hM] at h1
  have hIa : 0 < ∫ ω, a ω ∂μ := by
    have h := integral_mono (integrable_const α) ha hlo
    have hc : ∫ _ω : Ω, α ∂μ = α := by
      simp
    rw [hc] at h
    exact lt_of_lt_of_le hα h
  have hcy0 : 0 < Real.cosh (w / 2) +
      p * Real.exp (w / 2) * (Real.exp (2 * (K + s)) - 1) / 2 := by
    have h := Real.one_le_cosh (w / 2)
    linarith only [h, hy0]
  have hlog : Real.log ((∫ ω, a ω ∂μ) * (∫ ω, b ω ∂μ)) ≤
      Real.log ((Real.exp (-s) * (Real.cosh (w / 2) +
        p * Real.exp (w / 2) * (Real.exp (2 * (K + s)) - 1) / 2)) ^ 2) :=
    Real.log_le_log (mul_pos hIa hbpos) h1
  rw [Real.log_mul hIa.ne' hbpos.ne', Real.log_pow, Real.log_mul hB0.ne' hcy0.ne',
    Real.log_exp] at hlog
  push_cast at hlog
  have hcy : Real.log (Real.cosh (w / 2) +
      p * Real.exp (w / 2) * (Real.exp (2 * (K + s)) - 1) / 2) ≤
      (w / 2) ^ 2 / 2 + p * Real.exp (w / 2) * (Real.exp (2 * (K + s)) - 1) / 2 := by
    have hc := Real.cosh_le_exp_half_sq (w / 2)
    have he1 : 1 ≤ Real.exp ((w / 2) ^ 2 / 2) := Real.one_le_exp (by positivity)
    have he2 := Real.add_one_le_exp (p * Real.exp (w / 2) * (Real.exp (2 * (K + s)) - 1) / 2)
    have h3 := mul_le_mul_of_nonneg_left he2 (le_trans zero_le_one he1)
    have h4 := mul_le_mul_of_nonneg_right he1 hy0
    have h2 : Real.cosh (w / 2) + p * Real.exp (w / 2) * (Real.exp (2 * (K + s)) - 1) / 2 ≤
        Real.exp ((w / 2) ^ 2 / 2 +
          p * Real.exp (w / 2) * (Real.exp (2 * (K + s)) - 1) / 2) := by
      rw [Real.exp_add]
      linarith only [hc, h3, h4]
    calc Real.log (Real.cosh (w / 2) +
          p * Real.exp (w / 2) * (Real.exp (2 * (K + s)) - 1) / 2)
        ≤ Real.log (Real.exp ((w / 2) ^ 2 / 2 +
          p * Real.exp (w / 2) * (Real.exp (2 * (K + s)) - 1) / 2)) :=
          Real.log_le_log hcy0 h2
      _ = (w / 2) ^ 2 / 2 + p * Real.exp (w / 2) * (Real.exp (2 * (K + s)) - 1) / 2 :=
          Real.log_exp _
  linarith only [hlog, hcy]

end

end Aperanton.ProductOfTwoMeansFromAPointwiseBoundOfTheProductAndTheRangeOfOneFactor4D
