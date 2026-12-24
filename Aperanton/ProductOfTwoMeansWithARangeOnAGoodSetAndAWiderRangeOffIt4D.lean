/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ProductOfTwoMeansFromAPointwiseBoundOfTheProductAndTheRangeOfOneFactor4D
/-!
# The product of two means with a range on a good set and a wider range off it

Namespace `Aperanton.ProductOfTwoMeansWithARangeOnAGoodSetAndAWiderRangeOffIt4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

The integral of a real function under a probability measure on any measurable space.

## What it proves

1. `add_le_of_between`: for `0 < t₁ ≤ t ≤ t₂` with `t₁ t₂ ≤ Q` and `t z ≤ Q`:
   `t + z ≤ t₁ + Q / t₁`.
2. `integral_mul_integral_le_of_two_ranges`: functions `a`, `b ≥ 0` and a function `χ` of
   mean at most `p` such that at every point either `χ = 0`, `a ∈ [α, exp w α]`,
   `a b ≤ exp (-2 s)`, or `χ ≥ 1`, `a ∈ [exp (-k) α, exp (w + k) α]`, `a b ≤ exp (2 K)`. Then
   `(∫ a) (∫ b) ≤ ((c_G + p (c_B - c_G)) / 2)²` with
   `c_G = exp (-s - w/2) + exp (-s + w/2)`,
   `c_B = exp (-s - w/2 - k) + exp (2 K + s + w/2 + k)`.
3. `neg_log_add_neg_log_ge_of_two_ranges`: with `p ≥ 0` and `∫ b > 0`:
   `2 s - w² / 4 - 2 p (exp (K + s) cosh (K + s + w/2 + k) - 1) ≤ -log ∫ a - log ∫ b`.

## The row

Root 2360 holds the same statement with ONE range of `a` at every point. For the passage
from the chart box of a region to the integrated slice the points are of two kinds: the
outsides at which the box holds the weight of the region (the range of `a` over them is the
range of one regional conditional mean over the outsides, small by the shield), and the
rest, of small weight `p`, where `a` is a ratio of kernels at a field of any kind and its
logarithm is of the first order in the coarse displacement. With one range for all points
the term `w² / 4` would hold the square of that first-order range with the weight one.
Here it enters with the weight `p`.

## The constants at the values the hypotheses force

For small arguments `exp (K + s) cosh (K + s + w/2 + k) - 1` is
`(K + s) + (K + s + w/2 + k)² / 2` to the leading order: with `s`, `K` of the second order
and `w`, `k` of the first order in a displacement, every term of the bound is of the second
order, and the points off the good set cost `2 p ((K + s) + (w/2 + k)² / 2)` to that order.
At `w = k = 0`, `K = -s`: the bound is `2 s`.

## The controls

`χ = 0` everywhere and `p = 0`: the statement of root 2360 at `p = 0`. With `χ = 1`
everywhere and `p = 1` the bound is `2 s - w²/4 - 2 (exp (K + s) cosh (K + s + w/2 + k) - 1)`,
which is at most `-2 K - (w/2 + k)²`: what the wider range and the weaker product bound give
alone.

## The field it works towards

The stiffness from below of the first integrated slice (the lower half of part (d1) of the
rung theorem, the plan of the seven statements, section 3): the passage from the midpoint
law of the box integral of a region to the integrated slice of the lattice. On the way to
the fields `hrung`, `hpos`, `hneg` of root 2215 at the rungs below the top (the moment clause
of `CoverSpanningCutSetLayer2AHyp`, root 626; the premise `h2A` of the end theorem, root
1594).

## The names it supplies

`add_le_of_between`; `integral_mul_integral_le_of_two_ranges`;
`neg_log_add_neg_log_ge_of_two_ranges`.

## The domain of the statements

Every probability measure on every measurable space.
-/

set_option autoImplicit false

namespace Aperanton.ProductOfTwoMeansWithARangeOnAGoodSetAndAWiderRangeOffIt4D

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
open Aperanton.ProductOfTwoMeansFromAPointwiseBoundOfTheProductAndTheRangeOfOneFactor4D

noncomputable section

/-! ## Section 1. A sum of a number and a bounded cofactor -/

/-- For `0 < t₁ ≤ t ≤ t₂` with `t₁ t₂ ≤ Q` and `t z ≤ Q`: `t + z ≤ t₁ + Q / t₁`. -/
theorem add_le_of_between {t t₁ t₂ Q z : ℝ} (ht₁ : 0 < t₁) (h1 : t₁ ≤ t) (h2 : t ≤ t₂)
    (hQ : t₁ * t₂ ≤ Q) (hz : t * z ≤ Q) : t + z ≤ t₁ + Q / t₁ := by
  have ht : 0 < t := lt_of_lt_of_le ht₁ h1
  have hz' : z ≤ Q / t := by
    rw [le_div_iff₀ ht]
    linarith only [hz]
  have htt : t₁ * t ≤ Q := le_trans (mul_le_mul_of_nonneg_left h2 ht₁.le) hQ
  have key : Q / t + (t - t₁) ≤ Q / t₁ := by
    rw [div_add' _ _ _ ht.ne', div_le_div_iff₀ ht ht₁]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr htt)]
  linarith only [hz', key]

/-! ## Section 2. The product of two means -/

/-- **THE PRODUCT OF TWO MEANS WITH A RANGE ON A GOOD SET AND A WIDER RANGE OFF IT.** Under a
    probability measure: functions `a`, `b ≥ 0` and a function `χ` of mean at most `p` such
    that at every point either `χ = 0`, `a ∈ [α, exp w α]` and `a b ≤ exp (-2 s)`, or
    `χ ≥ 1`, `a ∈ [exp (-k) α, exp (w + k) α]` and `a b ≤ exp (2 K)`; `α > 0`, `w, k ≥ 0`,
    `-s ≤ K`. Then

        (∫ a) (∫ b) ≤ ((c_G + p (c_B - c_G)) / 2)²,

    `c_G = exp (-s - w/2) + exp (-s + w/2)`,
    `c_B = exp (-s - w/2 - k) + exp (2 K + s + w/2 + k)`. -/
theorem integral_mul_integral_le_of_two_ranges {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {a b χ : Ω → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hχ : Integrable χ μ)
    {α w k s K p : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hk : 0 ≤ k) (hsK : -s ≤ K)
    (hχp : ∫ ω, χ ω ∂μ ≤ p) (hb0 : ∀ ω, 0 ≤ b ω)
    (hcase : ∀ ω,
      (χ ω = 0 ∧ α ≤ a ω ∧ a ω ≤ Real.exp w * α ∧ a ω * b ω ≤ Real.exp (-(2 * s))) ∨
      (1 ≤ χ ω ∧ Real.exp (-k) * α ≤ a ω ∧ a ω ≤ Real.exp (w + k) * α ∧
        a ω * b ω ≤ Real.exp (2 * K))) :
    (∫ ω, a ω ∂μ) * (∫ ω, b ω ∂μ) ≤
      ((Real.exp (-s - w / 2) + Real.exp (-s + w / 2) +
        p * (Real.exp (-s - w / 2 - k) + Real.exp (2 * K + s + w / 2 + k) -
          (Real.exp (-s - w / 2) + Real.exp (-s + w / 2)))) / 2) ^ 2 := by
  have hαne : α ≠ 0 := hα.ne'
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = Real.exp (-s - w / 2) / α := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by
    rw [hlam]
    exact div_pos (Real.exp_pos _) hα
  have hlamne : lam ≠ 0 := hlam0.ne'
  have hlamα : lam * α = Real.exp (-s - w / 2) := by
    rw [hlam]
    field_simp
  -- the two constants
  have hcBG : Real.exp (-s - w / 2) + Real.exp (-s + w / 2) ≤
      Real.exp (-s - w / 2 - k) + Real.exp (2 * K + s + w / 2 + k) := by
    have hcosh : Real.cosh (w / 2) ≤ Real.cosh (w / 2 + k) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith only [hw]),
        abs_of_nonneg (by linarith only [hw, hk])]
      linarith only [hk]
    rw [Real.cosh_eq, Real.cosh_eq] at hcosh
    have e1 : Real.exp (-s - w / 2) = Real.exp (-s) * Real.exp (-(w / 2)) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have e2 : Real.exp (-s + w / 2) = Real.exp (-s) * Real.exp (w / 2) := by
      rw [← Real.exp_add]
    have e3 : Real.exp (-s - w / 2 - k) = Real.exp (-s) * Real.exp (-(w / 2 + k)) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have e4 : Real.exp (-s + w / 2 + k) = Real.exp (-s) * Real.exp (w / 2 + k) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have h5 := mul_le_mul_of_nonneg_left hcosh (Real.exp_pos (-s)).le
    have h6 : Real.exp (-s + w / 2 + k) ≤ Real.exp (2 * K + s + w / 2 + k) :=
      Real.exp_le_exp.mpr (by linarith only [hsK])
    linarith only [h5, h6, e1, e2, e3, e4]
  obtain ⟨cG, hcG⟩ : ∃ c : ℝ, c = Real.exp (-s - w / 2) + Real.exp (-s + w / 2) := ⟨_, rfl⟩
  obtain ⟨cB, hcB⟩ : ∃ c : ℝ,
      c = Real.exp (-s - w / 2 - k) + Real.exp (2 * K + s + w / 2 + k) := ⟨_, rfl⟩
  rw [← hcG, ← hcB] at hcBG ⊢
  -- the pointwise bound
  have hpt : ∀ ω, lam * a ω + b ω / lam ≤ cG + (cB - cG) * χ ω := by
    intro ω
    rcases hcase ω with ⟨hχ0, hlo, hhi, hpr⟩ | ⟨hχ1, hlo, hhi, hpr⟩
    · have g1 : Real.exp (-s - w / 2) ≤ lam * a ω := by
        rw [← hlamα]
        exact mul_le_mul_of_nonneg_left hlo hlam0.le
      have g2 : lam * a ω ≤ Real.exp (-s + w / 2) := by
        have e0 : lam * (Real.exp w * α) = Real.exp (-s + w / 2) := by
          rw [mul_comm (Real.exp w) α, ← mul_assoc, hlamα, ← Real.exp_add]
          exact congrArg Real.exp (by ring)
        rw [← e0]
        exact mul_le_mul_of_nonneg_left hhi hlam0.le
      have g3 : Real.exp (-s - w / 2) * Real.exp (-s + w / 2) ≤ Real.exp (-(2 * s)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hw])
      have g4 : lam * a ω * (b ω / lam) ≤ Real.exp (-(2 * s)) := by
        have e0 : lam * a ω * (b ω / lam) = a ω * b ω := by
          field_simp
        rw [e0]
        exact hpr
      have h := add_le_of_between (Real.exp_pos _) g1 g2 g3 g4
      have e : Real.exp (-(2 * s)) / Real.exp (-s - w / 2) = Real.exp (-s + w / 2) := by
        rw [← Real.exp_sub]
        exact congrArg Real.exp (by ring)
      rw [e, ← hcG] at h
      rw [hχ0, mul_zero, add_zero]
      exact h
    · have b1 : Real.exp (-s - w / 2 - k) ≤ lam * a ω := by
        have e0 : lam * (Real.exp (-k) * α) = Real.exp (-s - w / 2 - k) := by
          rw [mul_comm (Real.exp (-k)) α, ← mul_assoc, hlamα, ← Real.exp_add]
          exact congrArg Real.exp (by ring)
        rw [← e0]
        exact mul_le_mul_of_nonneg_left hlo hlam0.le
      have b2 : lam * a ω ≤ Real.exp (-s + w / 2 + k) := by
        have e0 : lam * (Real.exp (w + k) * α) = Real.exp (-s + w / 2 + k) := by
          rw [mul_comm (Real.exp (w + k)) α, ← mul_assoc, hlamα, ← Real.exp_add]
          exact congrArg Real.exp (by ring)
        rw [← e0]
        exact mul_le_mul_of_nonneg_left hhi hlam0.le
      have b3 : Real.exp (-s - w / 2 - k) * Real.exp (-s + w / 2 + k) ≤ Real.exp (2 * K) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hsK])
      have b4 : lam * a ω * (b ω / lam) ≤ Real.exp (2 * K) := by
        have e0 : lam * a ω * (b ω / lam) = a ω * b ω := by
          field_simp
        rw [e0]
        exact hpr
      have h := add_le_of_between (Real.exp_pos _) b1 b2 b3 b4
      have e : Real.exp (2 * K) / Real.exp (-s - w / 2 - k) =
          Real.exp (2 * K + s + w / 2 + k) := by
        rw [← Real.exp_sub]
        exact congrArg Real.exp (by ring)
      rw [e, ← hcB] at h
      have h7 := mul_le_mul_of_nonneg_left hχ1 (sub_nonneg.mpr hcBG)
      linarith only [h, h7]
  -- the mean of the pointwise bound
  have hI1 : ∫ ω, (lam * a ω + b ω / lam) ∂μ =
      lam * (∫ ω, a ω ∂μ) + (∫ ω, b ω ∂μ) / lam := by
    rw [integral_add (ha.const_mul _) (hb.div_const _), integral_const_mul, integral_div]
  have hc : ∫ _ω : Ω, cG ∂μ = cG := by
    simp
  have hI2 : ∫ ω, (cG + (cB - cG) * χ ω) ∂μ = cG + (cB - cG) * (∫ ω, χ ω ∂μ) := by
    rw [integral_add (integrable_const _) (hχ.const_mul _), hc, integral_const_mul]
  have hmono : ∫ ω, (lam * a ω + b ω / lam) ∂μ ≤ ∫ ω, (cG + (cB - cG) * χ ω) ∂μ :=
    integral_mono ((ha.const_mul _).add (hb.div_const _))
      ((integrable_const _).add (hχ.const_mul _)) hpt
  rw [hI1, hI2] at hmono
  have hDp : (cB - cG) * (∫ ω, χ ω ∂μ) ≤ (cB - cG) * p :=
    mul_le_mul_of_nonneg_left hχp (sub_nonneg.mpr hcBG)
  have hIa : 0 ≤ ∫ ω, a ω ∂μ := integral_nonneg fun ω ↦ by
    rcases hcase ω with ⟨-, hlo, -, -⟩ | ⟨-, hlo, -, -⟩
    · exact hα.le.trans hlo
    · exact (mul_pos (Real.exp_pos _) hα).le.trans hlo
  have hIb : 0 ≤ ∫ ω, b ω ∂μ := integral_nonneg hb0
  have hx0 : 0 ≤ lam * (∫ ω, a ω ∂μ) := mul_nonneg hlam0.le hIa
  have hy0 : 0 ≤ (∫ ω, b ω ∂μ) / lam := div_nonneg hIb hlam0.le
  have hxy : (∫ ω, a ω ∂μ) * (∫ ω, b ω ∂μ) =
      lam * (∫ ω, a ω ∂μ) * ((∫ ω, b ω ∂μ) / lam) := by
    field_simp
  have hamgm : lam * (∫ ω, a ω ∂μ) * ((∫ ω, b ω ∂μ) / lam) ≤
      ((lam * (∫ ω, a ω ∂μ) + (∫ ω, b ω ∂μ) / lam) / 2) ^ 2 := by
    nlinarith only [sq_nonneg (lam * (∫ ω, a ω ∂μ) - (∫ ω, b ω ∂μ) / lam)]
  have hle : (lam * (∫ ω, a ω ∂μ) + (∫ ω, b ω ∂μ) / lam) / 2 ≤
      (cG + p * (cB - cG)) / 2 := by
    linarith only [hmono, hDp]
  have hsq := pow_le_pow_left₀ (by linarith only [hx0, hy0] :
    (0 : ℝ) ≤ (lam * (∫ ω, a ω ∂μ) + (∫ ω, b ω ∂μ) / lam) / 2) hle 2
  rw [hxy]
  exact hamgm.trans hsq

/-! ## Section 3. The two first differences of a free energy -/

/-- **THE SUM OF TWO FIRST DIFFERENCES OF A FREE ENERGY WITH A RANGE ON A GOOD SET AND A WIDER
    RANGE OFF IT.** Under the hypotheses of `integral_mul_integral_le_of_two_ranges`, `p ≥ 0`
    and `∫ b > 0`:

        2 s - w² / 4 - 2 p (exp (K + s) cosh (K + s + w/2 + k) - 1) ≤ -log ∫ a - log ∫ b. -/
theorem neg_log_add_neg_log_ge_of_two_ranges {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {a b χ : Ω → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hχ : Integrable χ μ)
    {α w k s K p : ℝ} (hα : 0 < α) (hw : 0 ≤ w) (hk : 0 ≤ k) (hsK : -s ≤ K) (hp : 0 ≤ p)
    (hχp : ∫ ω, χ ω ∂μ ≤ p) (hb0 : ∀ ω, 0 ≤ b ω) (hbpos : 0 < ∫ ω, b ω ∂μ)
    (hcase : ∀ ω,
      (χ ω = 0 ∧ α ≤ a ω ∧ a ω ≤ Real.exp w * α ∧ a ω * b ω ≤ Real.exp (-(2 * s))) ∨
      (1 ≤ χ ω ∧ Real.exp (-k) * α ≤ a ω ∧ a ω ≤ Real.exp (w + k) * α ∧
        a ω * b ω ≤ Real.exp (2 * K))) :
    2 * s - w ^ 2 / 4 -
        2 * p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) - 1) ≤
      -Real.log (∫ ω, a ω ∂μ) + -Real.log (∫ ω, b ω ∂μ) := by
  have h1 := integral_mul_integral_le_of_two_ranges μ ha hb hχ hα hw hk hsK hχp hb0 hcase
  have hKs : 0 ≤ K + s := by linarith only [hsK]
  -- the two numbers
  have hC1 : 1 ≤ Real.cosh (w / 2) := Real.one_le_cosh _
  have hCE : Real.cosh (w / 2) ≤ Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) := by
    have hcosh : Real.cosh (w / 2) ≤ Real.cosh (K + s + w / 2 + k) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith only [hw]),
        abs_of_nonneg (by linarith only [hw, hk, hKs])]
      linarith only [hk, hKs]
    have he : 1 ≤ Real.exp (K + s) := Real.one_le_exp hKs
    have h0 : 0 ≤ Real.cosh (K + s + w / 2 + k) :=
      le_trans zero_le_one (Real.one_le_cosh _)
    have h2 := mul_le_mul_of_nonneg_right he h0
    linarith only [hcosh, h2]
  have hE1 : 1 ≤ Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) := hC1.trans hCE
  have hM : (Real.exp (-s - w / 2) + Real.exp (-s + w / 2) +
        p * (Real.exp (-s - w / 2 - k) + Real.exp (2 * K + s + w / 2 + k) -
          (Real.exp (-s - w / 2) + Real.exp (-s + w / 2)))) / 2 =
      Real.exp (-s) * (Real.cosh (w / 2) +
        p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) - Real.cosh (w / 2))) := by
    have ea : Real.exp (-s - w / 2) = Real.exp (-s) * Real.exp (-(w / 2)) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have eb : Real.exp (-s + w / 2) = Real.exp (-s) * Real.exp (w / 2) := by
      rw [← Real.exp_add]
    have ec : Real.exp (-s - w / 2 - k) =
        Real.exp (-s) * (Real.exp (K + s) * Real.exp (-(K + s + w / 2 + k))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have ed : Real.exp (2 * K + s + w / 2 + k) =
        Real.exp (-s) * (Real.exp (K + s) * Real.exp (K + s + w / 2 + k)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    rw [ea, eb, ec, ed, Real.cosh_eq, Real.cosh_eq]
    ring
  rw [hM] at h1
  have hB0 : 0 < Real.exp (-s) := Real.exp_pos _
  have hy0 : 0 ≤ p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) - Real.cosh (w / 2)) :=
    mul_nonneg hp (sub_nonneg.mpr hCE)
  have hD0 : 0 < Real.cosh (w / 2) +
      p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) - Real.cosh (w / 2)) := by
    linarith only [hC1, hy0]
  have hIa : 0 < ∫ ω, a ω ∂μ := by
    have hlow : ∀ ω, Real.exp (-k) * α ≤ a ω := fun ω ↦ by
      rcases hcase ω with ⟨-, hlo, -, -⟩ | ⟨-, hlo, -, -⟩
      · have he : Real.exp (-k) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hk])
        have h2 := mul_le_mul_of_nonneg_right he hα.le
        linarith only [h2, hlo]
      · exact hlo
    have h := integral_mono (integrable_const (Real.exp (-k) * α)) ha hlow
    have hc : ∫ _ω : Ω, Real.exp (-k) * α ∂μ = Real.exp (-k) * α := by
      simp
    rw [hc] at h
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hα) h
  have hlog : Real.log ((∫ ω, a ω ∂μ) * (∫ ω, b ω ∂μ)) ≤
      Real.log ((Real.exp (-s) * (Real.cosh (w / 2) +
        p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) - Real.cosh (w / 2)))) ^ 2) :=
    Real.log_le_log (mul_pos hIa hbpos) h1
  rw [Real.log_mul hIa.ne' hbpos.ne', Real.log_pow, Real.log_mul hB0.ne' hD0.ne',
    Real.log_exp] at hlog
  push_cast at hlog
  have hD : Real.log (Real.cosh (w / 2) +
      p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) - Real.cosh (w / 2))) ≤
      (w / 2) ^ 2 / 2 + p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) - 1) := by
    have hc := Real.cosh_le_exp_half_sq (w / 2)
    have hpE : 0 ≤ p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) - 1) :=
      mul_nonneg hp (sub_nonneg.mpr hE1)
    have he2 := Real.add_one_le_exp
      (p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) - 1))
    have h3 : Real.cosh (w / 2) *
        (p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) - 1) + 1) ≤
        Real.exp ((w / 2) ^ 2 / 2) *
          Real.exp (p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) - 1)) :=
      mul_le_mul hc he2 (by linarith only [hpE]) (Real.exp_pos _).le
    have h4 : 0 ≤ p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k)) *
        (Real.cosh (w / 2) - 1) :=
      mul_nonneg (mul_nonneg hp (le_trans zero_le_one hE1)) (sub_nonneg.mpr hC1)
    have h2 : Real.cosh (w / 2) +
        p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) - Real.cosh (w / 2)) ≤
        Real.exp ((w / 2) ^ 2 / 2 +
          p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) - 1)) := by
      rw [Real.exp_add ((w / 2) ^ 2 / 2)
        (p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) - 1))]
      linarith only [h3, h4]
    calc Real.log (Real.cosh (w / 2) +
          p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) - Real.cosh (w / 2)))
        ≤ Real.log (Real.exp ((w / 2) ^ 2 / 2 +
          p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) - 1))) :=
          Real.log_le_log hD0 h2
      _ = (w / 2) ^ 2 / 2 +
          p * (Real.exp (K + s) * Real.cosh (K + s + w / 2 + k) - 1) := Real.log_exp _
  linarith only [hlog, hD]

end

end Aperanton.ProductOfTwoMeansWithARangeOnAGoodSetAndAWiderRangeOffIt4D
