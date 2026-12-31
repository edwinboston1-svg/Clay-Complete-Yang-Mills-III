/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CurlsAndNormsOfThePotentialsOfAChainAtEveryLevelInWeightedNorms4D
/-!
# The energy identity of a chain closes in weighted norms at a slope free of the depth

Namespace `Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`SlopedWeights`, `wCurlSq_level_le`, `wNormSq_gaugedPot_level_le` (root 2771): weights of the
levels with a slope `γ` in the unit of the coarsest box, and the levels of a chain in such weights;
`IsPull`, `ClosedNull`, `linkPair`, `curlPair` (root 2499): the pull of a current through the
stapled average, the currents that annihilate the closed fields, the pairings; `wNormSq`,
`wNormEnd`, `levelWeight`, `weighted_pull_level_le` (root 2628): the exact law of the pull in
weighted norms; `chain_energy_le_at_second_weight`, `abs_wPair_sub_le`, `abs_curlFaceTerm_le`
(root 2655), `sum_abs_faceTerm_le` (root 2653): the energy identity of a chain with a weight and
its terms of the faces; `gaugedPot` (root 2668): the potentials in the gauge of the lifts.

## What it proves

1. `sloped_level_both`, `sloped_level_le`: the weight of a level and the weight of the coarsest
   level read at the block of the site are within the factor `1 + 2 γ`, both ways, at every level.
2. `LevelChain`: a chain of currents and potentials through `J` levels with the curl form at the
   finest one; `level_current_le`: `4 ^ i |h i|² ≤ 24 |h 0|²` in the weights of the levels.
3. `levels_le_of_ends`: the weighted curl form and the weighted norm of the potential of every level
   from three quantities of the chain: the coarsest potential, the coarsest current and the finest
   curl form.
4. `chain_energy_le_of_sloped`: THE ENERGY IDENTITY CLOSES: at a slope up to
   `slopeCap amin amax = (10 ^ 10 (1 + 1 / amin) (1 + amax))⁻¹`, for sharpnesses in `[amin, amax]`
   and every depth `J ≥ 1`, the finest curl form is at most `(8 amax + 1) |u 0|²` and the coarsest
   current at most `amax (8 amax + 1) |u 0|²`, in the weighted norms.
5. `chain_weighted_bounds`: A CHAIN OF BLOCK STEPS IN WEIGHTED NORMS, AT EVERY DEPTH: at every
   level `i ≤ J` the weighted curl form of the potential, `4 ^ (-i)` times the weighted squared norm
   of the potential in the gauge of the lifts, and `4 ^ i` times the weighted squared norm of the
   current are at most `chainConst amin amax` times the weighted squared norm of the coarsest
   potential.

## The row

Root 2655 has the energy of a chain with a weight at most the pairing at the coarsest level plus
three terms of the faces, root 2653 the terms of the faces from the norms of the potentials, root
2771 the norms of the potentials from the ends of the chain. Here the three are joined: the square
of the slope beats the constants of root 2771, and what stays is the coarsest potential.

## The constants at the values the hypotheses force

At `amin = 1 / 2`, `amax = 2`: the slope is `1 / (9 · 10 ^ 10)` in the unit of the coarsest box
and `chainConst = 1200000000000000 · 5 · 9 = 5.4 · 10 ^ 16`. IT IS COMPARED WITH the number of
levels between the box where a decay is asked and the box where the chain starts: the weight of
a site at the distance `d` at the level `i` is `exp (γ d / 2 ^ i)`, so the decay is read at
distances of the order `10 ^ 11` in the unit of the coarsest box, a number free of the depth and of
the coupling.

## The controls

Slope zero, weights one: the plain energy of a chain, and the three plain bounds. The zero field:
both sides are zero. Depth one: the chain of one step with the curl form below it.

## The field it works towards

The decay of the kernel of the form of `J` block steps at a rate free of the depth and the lifts of
`m` block steps in the three sizes of root 2766, for the member of the order three and the form of
the class of a level at the next level (the plan page of the wall, sections 24.82 and 24.83), for
the chart modulus of the weight of every level (the ingredient (iii-a) of root 845) through
`su2_chartModulusOfLevelWeights` (root 2727), for the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`sloped_level_both`; `exp_le_double_step`; `sloped_level_le`; `abs_sub_le_of_both`;
`sloped_step_abs`; `wPair_le_young`; `LevelChain`; `level_current_le`; `levelConst`;
`levelConst_pos`; `levels_le_of_ends`; `slopeCap`; `slopeCap_pos`; `slopeCap_le`;
`slope_sq_mul_le`; `close_algebra`; `chain_energy_le_of_sloped`; `chainConst`; `chainConst_pos`;
`chain_weighted_bounds`.

## The domain of the statements

Every four-dimensional coarsest box with sides at least one, every depth `J ≥ 1`, every real chain
`LevelChain` with sharpnesses in `[amin, amax]`, `amin > 0`, every family of weights with a slope
between `0` and `slopeCap amin amax`.
-/

set_option autoImplicit false

namespace Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D

open Filter Set Topology MeasureTheory Finset
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.LadderStepKeepsTheSplitFormOfTheEffectiveWeightAndAddsTheCompliances4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheSplitValueAtAnyLift4D
open Aperanton.SecondDifferenceOfTheRegionalFreeEnergyFromBelowByTheFormOfTheBlockStep4D
open Aperanton.SplitFormThroughTheStapledAverageFromBelowByTheCoarseParallelForm4D
open Aperanton.SixteenOffsetAverageContractsTheLinkNormModuloACoarseGradient4D
open Aperanton.TwoHypothesesOfTheLadderStepForTheSixteenOffsetReadingsAtEveryLevel4D
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D

noncomputable section

open Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D (fineBlock4D)
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D (stepEquiv)
open Aperanton.CurlBoundOfTheIteratedStapledAverageFromItsContractionModuloGradients4D
  (stapAvg)
open Aperanton.PotentialOfACurrentUnderTheFormOfJBlockStepsWithTheSumOfTheCompliances4D
  (linkPair curlPair IsPull ClosedNull)
open Aperanton.ExactLawOfThePullInWeightedNorms4D
  (wNormSq wNormSq_nonneg wNormEnd levelWeight weighted_pull_level_le)
open Aperanton.LocalEnergyIdentityOfAChainOfPotentials4D
  (wPair faceTerm wCurlSq curlFaceTerm)
open Aperanton.FaceTermsOfTheLocalEnergyIdentityOfAChain4D (sum_abs_faceTerm_le)
open Aperanton.FinestLevelOfTheLocalEnergyIdentityAtASecondWeight4D
  (abs_wPair_sub_le wCurlSq_nonneg abs_curlFaceTerm_le chain_energy_le_at_second_weight)
open Aperanton.PotentialsOfAChainInTheGaugeOfTheLifts4D
open Aperanton.CurlsAndNormsOfThePotentialsOfAChainAtEveryLevelInWeightedNorms4D

open scoped BigOperators

/-- The block of a site of the level `i + 1`, a site of the level `i`. -/
local notation "blk[" M ", " j "]" =>
  fineBlock4D (Nc := scaleBox4D j M) (Nf := scaleBox4D (j + 1) M) (fun _ ↦ rfl)

/-! ## Section 1. The weights of the levels against the coarsest weight read at the blocks -/

/-- A weight of the level `i` and the weight of the coarsest level read at the block of the site
    are within the factor `exp (γ (1 - 2 ^ (- i)))`, both ways. -/
theorem sloped_level_both {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {γ : ℝ}
    {ω : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ} (hω : SlopedWeights Nc γ ω) :
    ∀ (i : ℕ) (x : Site4D (scaleBox4D i Nc)),
      ω i x ≤ Real.exp (γ * (1 - (1 / 2) ^ i)) * levelWeight Nc (ω 0) i x ∧
        levelWeight Nc (ω 0) i x ≤ Real.exp (γ * (1 - (1 / 2) ^ i)) * ω i x
  | 0, x => by
      have e : Real.exp (γ * (1 - (1 / 2 : ℝ) ^ 0)) = 1 := by simp
      rw [e, one_mul, one_mul]
      exact ⟨le_rfl, le_rfl⟩
  | i + 1, y => by
      obtain ⟨h1, h2⟩ := sloped_level_both hω i (blk[Nc, i] y)
      have e : Real.exp (γ * (1 / 2) ^ (i + 1)) * Real.exp (γ * (1 - (1 / 2) ^ i)) =
          Real.exp (γ * (1 - (1 / 2) ^ (i + 1))) := by
        rw [← Real.exp_add]
        congr 1
        rw [pow_succ]
        ring
      constructor
      · calc ω (i + 1) y ≤ Real.exp (γ * (1 / 2) ^ (i + 1)) * ω i (blk[Nc, i] y) := hω.fine i y
          _ ≤ Real.exp (γ * (1 / 2) ^ (i + 1)) * (Real.exp (γ * (1 - (1 / 2) ^ i)) *
              levelWeight Nc (ω 0) i (blk[Nc, i] y)) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = Real.exp (γ * (1 - (1 / 2) ^ (i + 1))) *
              levelWeight Nc (ω 0) i (blk[Nc, i] y) := by rw [← mul_assoc, e]
      · calc levelWeight Nc (ω 0) i (blk[Nc, i] y)
            ≤ Real.exp (γ * (1 - (1 / 2) ^ i)) * ω i (blk[Nc, i] y) := h2
          _ ≤ Real.exp (γ * (1 - (1 / 2) ^ i)) * (Real.exp (γ * (1 / 2) ^ (i + 1)) *
              ω (i + 1) y) := mul_le_mul_of_nonneg_left (hω.coarse i y) (Real.exp_pos _).le
          _ = Real.exp (γ * (1 - (1 / 2) ^ (i + 1))) * ω (i + 1) y := by
              rw [← mul_assoc, mul_comm (Real.exp (γ * (1 - (1 / 2) ^ i))), e]

theorem exp_le_double_step {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 8) :
    Real.exp x ≤ 1 + 2 * x :=
  exp_le_of_mul_one_sub (by linarith) (by nlinarith)

/-- The two weights are within the factor `1 + 2 γ`, both ways, at every level. -/
theorem sloped_level_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1 / 8) {ω : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ}
    (hω : SlopedWeights Nc γ ω) (i : ℕ) (x : Site4D (scaleBox4D i Nc)) :
    0 ≤ levelWeight Nc (ω 0) i x ∧
      ω i x ≤ (1 + 2 * γ) * levelWeight Nc (ω 0) i x ∧
        levelWeight Nc (ω 0) i x ≤ (1 + 2 * γ) * ω i x := by
  obtain ⟨h1, h2⟩ := sloped_level_both hω i x
  have hE : Real.exp (γ * (1 - (1 / 2) ^ i)) ≤ 1 + 2 * γ := by
    refine (Real.exp_le_exp.mpr ?_).trans (exp_le_double_step hγ hγ1)
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ i := by positivity
    nlinarith
  have hp := hω.pos i x
  have h0 : 0 ≤ levelWeight Nc (ω 0) i x := by
    by_contra hneg
    have h3 := mul_neg_of_pos_of_neg (Real.exp_pos (γ * (1 - (1 / 2) ^ i))) (not_le.mp hneg)
    linarith
  exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_right hE h0),
    h2.trans (mul_le_mul_of_nonneg_right hE hp.le)⟩

/-- Two numbers within the factor `g` of one another differ by at most `(g - 1)` times each. -/
theorem abs_sub_le_of_both {a b g : ℝ} (ha : 0 ≤ a) (hg : 1 ≤ g) (h1 : b ≤ g * a)
    (h2 : a ≤ g * b) : |b - a| ≤ (g - 1) * a := by
  rw [abs_le]
  constructor
  · have h3 : g * ((2 - g) * a) ≤ g * b := by nlinarith [mul_nonneg ha (sq_nonneg (g - 1))]
    have h4 := le_of_mul_le_mul_left h3 (by linarith)
    linarith
  · linarith

/-- The step of a weight across a link of the level `i` is at most `2 γ / 2 ^ i` times the weight
    at each of the two ends. -/
theorem sloped_step_abs {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1 / 8) {ω : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ}
    (hω : SlopedWeights Nc γ ω) (i : ℕ) (x : Site4D (scaleBox4D i Nc)) (μ : Fin 4) :
    |ω i (stepEquiv μ x) - ω i x| ≤ 2 * γ * (1 / 2) ^ i * ω i x ∧
      |ω i (stepEquiv μ x) - ω i x| ≤ 2 * γ * (1 / 2) ^ i * ω i (stepEquiv μ x) := by
  have h1 : ω i (stepEquiv μ x) ≤ Real.exp (γ * (1 / 2) ^ i) * ω i x := hω.fwd i x μ
  have h2 : ω i x ≤ Real.exp (γ * (1 / 2) ^ i) * ω i (stepEquiv μ x) := hω.back i x μ
  have hp := (hω.pos i x).le
  have hp' := (hω.pos i (stepEquiv μ x)).le
  have h0 : 0 ≤ γ * (1 / 2 : ℝ) ^ i := by positivity
  have h8 : γ * (1 / 2 : ℝ) ^ i ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left (half_pow_le_one i) hγ).trans (by linarith)
  have hE := exp_le_double_step h0 h8
  have hE1 : 1 ≤ 1 + 2 * (γ * (1 / 2 : ℝ) ^ i) := by linarith
  have k1 := abs_sub_le_of_both hp hE1 (h1.trans (mul_le_mul_of_nonneg_right hE hp))
    (h2.trans (mul_le_mul_of_nonneg_right hE hp'))
  have k2 := abs_sub_le_of_both hp' hE1 (h2.trans (mul_le_mul_of_nonneg_right hE hp'))
    (h1.trans (mul_le_mul_of_nonneg_right hE hp))
  rw [abs_sub_comm] at k2
  exact ⟨k1.trans (le_of_eq (by ring)), k2.trans (le_of_eq (by ring))⟩

/-- The weighted pairing of two fields by the weighted square norms. -/
theorem wPair_le_young {M : Fin 4 → ℕ} [∀ μ, NeZero (M μ)] (ω : Site4D M → ℝ)
    (hω : ∀ x, 0 ≤ ω x) (h Y : Link4D M → ℝ) {η : ℝ} (hη : 0 < η) :
    wPair ω h Y ≤ η * wNormSq ω h + (4 * η)⁻¹ * wNormSq ω Y := by
  have h1 := abs_wPair_sub_le (fun _ : Site4D M ↦ (0 : ℝ)) ω (κ := 1) hω
    (fun x ↦ by rw [zero_sub, abs_neg, abs_of_nonneg (hω x), one_mul]) h Y hη
  have h2 : wPair (fun _ : Site4D M ↦ (0 : ℝ)) h Y = 0 := by
    unfold wPair
    exact Finset.sum_eq_zero fun _ _ ↦ zero_mul _
  rw [h2, zero_sub, abs_neg, one_pow, one_mul] at h1
  exact (le_abs_self _).trans h1

/-! ## Section 2. A chain of currents and potentials, and its currents in weighted norms -/

/-- **A CHAIN OF CURRENTS AND POTENTIALS THROUGH `J` LEVELS**, the level `0` the coarsest one:
    the current of the coarsest level annihilates the closed fields, the current of a level is
    the pull of the one before, the potential of a level is the stapled average of the next one
    plus the compliance `(aSeq i)⁻¹` times the current, and at the finest level the current is
    the one of the curl form at the potential. -/
structure LevelChain (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (J : ℕ) (aSeq : ℕ → ℝ)
    (h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ) : Prop where
  null : ClosedNull (h 0)
  pull : ∀ i, i < J → IsPull (h i) (h (i + 1))
  rel : ∀ i, i < J → u i = stapAvg (Nc := scaleBox4D i Nc) (u (i + 1)) + (aSeq i)⁻¹ • h i
  top : ∀ Y : Link4D (scaleBox4D J Nc) → ℝ, linkPair (h J) Y = curlPair (u J) Y

/-- THE CURRENTS OF A CHAIN IN THE WEIGHTS OF THE LEVELS: `4 ^ i |h i|² ≤ 24 |h 0|²`. -/
theorem level_current_le {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {J : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1 / 8) {ω : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ}
    (hω : SlopedWeights Nc γ ω) {h : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ}
    (h0 : ClosedNull (h 0)) (hpull : ∀ i, i < J → IsPull (h i) (h (i + 1))) :
    ∀ i, i ≤ J → (4 : ℝ) ^ i * wNormSq (ω i) (h i) ≤ 24 * wNormSq (ω 0) (h 0) := by
  intro i hi
  have hp0 : ∀ x, 0 ≤ ω 0 x := fun x ↦ (hω.pos 0 x).le
  have h1 : (4 : ℝ) ^ i * wNormSq (levelWeight Nc (ω 0) i) (h i) ≤
      9 * wNormSq (ω 0) (h 0) + 17 / 2 * wNormEnd (ω 0) (h 0) :=
    weighted_pull_level_le Nc J h (levelWeight Nc (ω 0)) h0 hpull (fun i _ x ↦ rfl) hp0 i hi
  have h2 : wNormEnd (ω 0) (h 0) ≤ 8 / 7 * wNormSq (ω 0) (h 0) := by
    unfold wNormEnd wNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    calc ∑ μ : Fin 4, ω 0 (stepEquiv μ x) * h 0 (x, μ) ^ 2
        ≤ ∑ μ : Fin 4, 8 / 7 * ω 0 x * h 0 (x, μ) ^ 2 := by
          refine Finset.sum_le_sum fun μ _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have h4 : ω 0 (stepEquiv μ x) ≤ Real.exp (γ * (1 / 2) ^ 0) * ω 0 x := hω.fwd 0 x μ
          exact h4.trans (mul_le_mul_of_nonneg_right (exp_slope_le hγ hγ1 0).2 (hp0 x))
      _ = 8 / 7 * (ω 0 x * ∑ μ : Fin 4, h 0 (x, μ) ^ 2) := by
          rw [← Finset.mul_sum, mul_assoc]
  have h5 : wNormSq (ω i) (h i) ≤ 5 / 4 * wNormSq (levelWeight Nc (ω 0) i) (h i) := by
    refine wNormSq_le_of_weight_le (ω i) (levelWeight Nc (ω 0) i) (fun x ↦ ?_) (h i)
    obtain ⟨k0, k1, -⟩ := sloped_level_le hγ hγ1 hω i x
    exact k1.trans (mul_le_mul_of_nonneg_right (by linarith) k0)
  have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 4 ^ i by positivity)
  have hW := wNormSq_nonneg (ω 0) hp0 (h 0)
  linarith

/-! ## Section 3. The levels of a chain from its two ends -/

/-- The constant of the levels against the coarsest potential, the coarsest current and the
    finest curl form, at sharpnesses at least `amin`. -/
def levelConst (amin : ℝ) : ℝ := 150000000000000 * (1 + amin⁻¹ ^ 2)

theorem levelConst_pos (amin : ℝ) : 0 < levelConst amin := by
  unfold levelConst
  positivity

/-- **THE CURL FORM AND THE NORM OF THE POTENTIAL OF EVERY LEVEL** from three quantities of the
    chain: the weighted norms of the coarsest potential and of the coarsest current, and the
    weighted curl form of the finest potential. -/
theorem levels_le_of_ends (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {J : ℕ} {aSeq : ℕ → ℝ}
    {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ} (hc : LevelChain Nc J aSeq h u) {γ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 8) {ω : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ}
    (hω : SlopedWeights Nc γ ω) {amin : ℝ} (ha0 : 0 < amin)
    (ha : ∀ i, i < J → amin ≤ aSeq i) :
    ∀ i, i ≤ J →
      wCurlSq (ω i) (u i) ≤ levelConst amin * (wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J) +
          wNormSq (ω 0) (h 0)) ∧
        wNormSq (ω i) (gaugedPot Nc u i) ≤ 4 ^ i * (levelConst amin * (wNormSq (ω 0) (u 0) +
          wCurlSq (ω J) (u J) + wNormSq (ω 0) (h 0))) := by
  have hN0 : 0 ≤ wNormSq (ω 0) (u 0) := wNormSq_nonneg _ (fun x ↦ (hω.pos 0 x).le) _
  have hB0 : 0 ≤ wCurlSq (ω J) (u J) := wCurlSq_nonneg _ (fun x ↦ (hω.pos J x).le) _
  have hW0 : 0 ≤ wNormSq (ω 0) (h 0) := wNormSq_nonneg _ (fun x ↦ (hω.pos 0 x).le) _
  have hx : 0 ≤ amin⁻¹ ^ 2 := by positivity
  have hW : ∀ i, i < J → (aSeq i)⁻¹ ^ 2 * wNormSq (ω i) (h i) ≤
      amin⁻¹ ^ 2 * (24 * wNormSq (ω 0) (h 0)) := by
    intro i hi
    have h1 := level_current_le hγ hγ1 hω hc.null hc.pull i hi.le
    have h2 : 0 ≤ wNormSq (ω i) (h i) := wNormSq_nonneg _ (fun x ↦ (hω.pos i x).le) _
    have h3 : wNormSq (ω i) (h i) ≤ 24 * wNormSq (ω 0) (h 0) := by
      refine le_trans ?_ h1
      have h4 : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
      nlinarith
    have h5 : (aSeq i)⁻¹ ^ 2 ≤ amin⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (ha0.le.trans (ha i hi)))
        (inv_anti₀ ha0 (ha i hi)) 2
    exact mul_le_mul h5 h3 h2 hx
  have hWnn : 0 ≤ amin⁻¹ ^ 2 * (24 * wNormSq (ω 0) (h 0)) := by positivity
  have hD := wCurlSq_level_le Nc hγ hγ1 hω hc.rel hWnn hW
  have hn := wNormSq_gaugedPot_level_le Nc hγ hγ1 hω hc.rel hWnn hW hD
  intro i hi
  have k1 := hD i hi
  have k2 := hn i hi
  generalize wNormSq (ω 0) (u 0) = N at *
  generalize wCurlSq (ω J) (u J) = B at *
  generalize wNormSq (ω 0) (h 0) = W at *
  have hxN : 0 ≤ amin⁻¹ ^ 2 * N := mul_nonneg hx hN0
  have hxB : 0 ≤ amin⁻¹ ^ 2 * B := mul_nonneg hx hB0
  have hxW : 0 ≤ amin⁻¹ ^ 2 * W := mul_nonneg hx hW0
  constructor
  · refine k1.trans ?_
    unfold levelConst
    linarith
  · refine k2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold levelConst
    linarith

/-! ## Section 4. The energy identity closes at a slope free of the depth -/

/-- THE LARGEST SLOPE at sharpnesses in `[amin, amax]`. -/
def slopeCap (amin amax : ℝ) : ℝ := (10000000000 * (1 + amin⁻¹) * (1 + amax))⁻¹

theorem slopeCap_pos {amin amax : ℝ} (ha0 : 0 < amin) (ha : amin ≤ amax) :
    0 < slopeCap amin amax := by
  have h1 : 0 < amax := ha0.trans_le ha
  unfold slopeCap
  positivity

theorem slopeCap_le {amin amax : ℝ} (ha0 : 0 < amin) (ha : amin ≤ amax) :
    slopeCap amin amax ≤ 1 / 8 := by
  have h1 : 0 < amax := ha0.trans_le ha
  have h2 : 0 < amin⁻¹ := inv_pos.mpr ha0
  unfold slopeCap
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  have h3 : 1 ≤ (1 + amin⁻¹) * (1 + amax) := by nlinarith
  calc (8 : ℝ) ≤ 10000000000 * 1 := by norm_num
    _ ≤ 10000000000 * ((1 + amin⁻¹) * (1 + amax)) := by linarith
    _ = 10000000000 * (1 + amin⁻¹) * (1 + amax) := by ring

/-- At a slope up to `slopeCap` the square of the slope beats the constant of the levels. -/
theorem slope_sq_mul_le {amin amax γ : ℝ} (ha0 : 0 < amin) (ha : amin ≤ amax) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ slopeCap amin amax) :
    γ ^ 2 * (50000 * (1 + amax) ^ 2 * levelConst amin) ≤ 1 / 4 := by
  have h1 : 0 < amax := ha0.trans_le ha
  have h2 : 0 < amin⁻¹ := inv_pos.mpr ha0
  have hD : 0 < 10000000000 * (1 + amin⁻¹) * (1 + amax) := by positivity
  have h3 : γ * (10000000000 * (1 + amin⁻¹) * (1 + amax)) ≤ 1 := by
    have h4 := mul_le_mul_of_nonneg_right hγ1 hD.le
    unfold slopeCap at h4
    rwa [inv_mul_cancel₀ hD.ne'] at h4
  have h5 : (γ * (10000000000 * (1 + amin⁻¹) * (1 + amax))) ^ 2 ≤ 1 :=
    pow_le_one₀ (mul_nonneg hγ hD.le) h3
  have h6 : 1 + amin⁻¹ ^ 2 ≤ (1 + amin⁻¹) ^ 2 := by nlinarith
  have h7 : 0 ≤ γ ^ 2 * (1 + amax) ^ 2 := by positivity
  have h8 := mul_le_mul_of_nonneg_left h6 h7
  unfold levelConst
  nlinarith

/-- The algebra of the close: `S` the sum of the energies of the currents, `B` the finest curl
    form, `N` the norm of the coarsest potential, `W` the one of the coarsest current. -/
theorem close_algebra {S B N W n g A K : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hA : 0 < A) (hK : 0 ≤ K) (hn0 : 0 ≤ n) (hg : 0 ≤ g) (hW : W ≤ A * S)
    (h1 : S + B ≤ (8 * A)⁻¹ * W + 2 * A * N + ((8 * A)⁻¹ * W + 49152 * A * g * n) +
      (1 / 8 * B + 192 * g * n) + ((8 * A)⁻¹ * W + 192 * A * g * n))
    (hn : n ≤ K * (N + B + W)) (hgK : g * (50000 * (1 + A) ^ 2 * K) ≤ 1 / 4) :
    S + B ≤ (8 * A + 1) * N := by
  have a1 : (8 * A)⁻¹ * W ≤ 1 / 8 * S := by
    have h2 := mul_le_mul_of_nonneg_left hW (show 0 ≤ (8 * A)⁻¹ by positivity)
    have e : (8 * A)⁻¹ * (A * S) = 1 / 8 * S := by field_simp
    linarith
  have a2 : N + B + W ≤ (1 + A) * (N + B + S) := by
    nlinarith [mul_nonneg hA.le hN, mul_nonneg hA.le hB]
  have a3 : n ≤ K * ((1 + A) * (N + B + S)) := hn.trans (mul_le_mul_of_nonneg_left a2 hK)
  have a4 : 49152 * A * g * n + 192 * g * n + 192 * A * g * n ≤ g * (50000 * (1 + A)) * n := by
    nlinarith [mul_nonneg hg hn0, mul_nonneg (mul_nonneg hA.le hg) hn0]
  have a5 : g * (50000 * (1 + A)) * n ≤
      g * (50000 * (1 + A)) * (K * ((1 + A) * (N + B + S))) :=
    mul_le_mul_of_nonneg_left a3 (by positivity)
  have a6 : g * (50000 * (1 + A)) * (K * ((1 + A) * (N + B + S))) =
      g * (50000 * (1 + A) ^ 2 * K) * (N + B + S) := by ring
  have a7 := mul_le_mul_of_nonneg_right hgK (show 0 ≤ N + B + S by linarith)
  nlinarith [mul_nonneg hA.le hN]

/-- **THE WEIGHTED ENERGY OF A CHAIN IS AT MOST THE WEIGHTED NORM OF ITS COARSEST POTENTIAL,
    AT EVERY DEPTH.** For sharpnesses in `[amin, amax]` and weights with a slope up to
    `slopeCap amin amax`, a number free of the depth `J ≥ 1`. -/
theorem chain_energy_le_of_sloped (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {J : ℕ} (hJ : 1 ≤ J)
    {aSeq : ℕ → ℝ} {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ}
    (hc : LevelChain Nc J aSeq h u) {amin amax : ℝ} (ha0 : 0 < amin)
    (ha : ∀ i, i < J → amin ≤ aSeq i ∧ aSeq i ≤ amax) {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ slopeCap amin amax) {ω : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ}
    (hω : SlopedWeights Nc γ ω) :
    wNormSq (ω 0) (h 0) ≤ amax * ((8 * amax + 1) * wNormSq (ω 0) (u 0)) ∧
      wCurlSq (ω J) (u J) ≤ (8 * amax + 1) * wNormSq (ω 0) (u 0) := by
  have ha01 : amin ≤ amax := (ha 0 hJ).1.trans (ha 0 hJ).2
  have hA : 0 < amax := ha0.trans_le ha01
  have hγ8 : γ ≤ 1 / 8 := hγ1.trans (slopeCap_le ha0 ha01)
  have hp : ∀ i, ∀ x, 0 ≤ ω i x := fun i x ↦ (hω.pos i x).le
  have hN0 := wNormSq_nonneg (ω 0) (hp 0) (u 0)
  have hB0 := wCurlSq_nonneg (ω J) (hp J) (u J)
  have hW0 := wNormSq_nonneg (ω 0) (hp 0) (h 0)
  have hends := levels_le_of_ends Nc hc hγ hγ8 hω ha0 (fun i hi ↦ (ha i hi).1)
  have hKp := levelConst_pos amin
  set n := levelConst amin * (wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J) +
    wNormSq (ω 0) (h 0)) with hndef
  have hn0 : 0 ≤ n := by positivity
  have hai : ∀ i, i < J → 0 < aSeq i := fun i hi ↦ ha0.trans_le (ha i hi).1
  have hwp : ∀ i, ∀ x, 0 ≤ levelWeight Nc (ω 0) i x := fun i x ↦
    (sloped_level_le hγ hγ8 hω i x).1
  have hE := chain_energy_le_at_second_weight Nc J aSeq h (gaugedPot Nc u)
    (levelWeight Nc (ω 0)) hc.pull (fun i hi ↦ gaugedPot_chain Nc u i (hc.rel i hi))
    (fun i _ x ↦ rfl) (fun Y ↦ by rw [curlPair_gaugedPot]; exact hc.top Y) (ω J)
  rw [wCurlSq_gaugedPot, gaugedPot_zero] at hE
  set S := ∑ i ∈ Finset.range J, (aSeq i)⁻¹ * wNormSq (levelWeight Nc (ω 0) i) (h i) with hSdef
  have hterm : ∀ i ∈ Finset.range J,
      0 ≤ (aSeq i)⁻¹ * wNormSq (levelWeight Nc (ω 0) i) (h i) := fun i hi ↦
    mul_nonneg (inv_nonneg.mpr (hai i (Finset.mem_range.mp hi)).le) (wNormSq_nonneg _ (hwp i) _)
  have hS0 : 0 ≤ S := Finset.sum_nonneg hterm
  have hWS : wNormSq (ω 0) (h 0) ≤ amax * S := by
    have h1 : (aSeq 0)⁻¹ * wNormSq (ω 0) (h 0) ≤ S :=
      Finset.single_le_sum hterm (Finset.mem_range.mpr hJ)
    have h2 := mul_le_mul_of_nonneg_left h1 (hai 0 hJ).le
    rw [← mul_assoc, mul_inv_cancel₀ (hai 0 hJ).ne', one_mul] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (ha 0 hJ).2 hS0)
  -- the pairing at the coarsest level
  have hη : 0 < (8 * amax)⁻¹ := by positivity
  have hP := wPair_le_young (ω 0) (hp 0) (h 0) (u 0) hη
  have eP : (4 * (8 * amax)⁻¹)⁻¹ = 2 * amax := by field_simp; norm_num
  rw [eP] at hP
  have hP' : wPair (levelWeight Nc (ω 0) 0) (h 0) (u 0) ≤
      (8 * amax)⁻¹ * wNormSq (ω 0) (h 0) + 2 * amax * wNormSq (ω 0) (u 0) := hP
  -- the terms of the faces
  have hstep0 : ∀ (x : Site4D (scaleBox4D 0 Nc)) (μ : Fin 4),
      |levelWeight Nc (ω 0) 0 (stepEquiv μ x) - levelWeight Nc (ω 0) 0 x| ≤
          2 * γ * levelWeight Nc (ω 0) 0 x ∧
        |levelWeight Nc (ω 0) 0 (stepEquiv μ x) - levelWeight Nc (ω 0) 0 x| ≤
          2 * γ * levelWeight Nc (ω 0) 0 (stepEquiv μ x) := by
    intro x μ
    have h1 := sloped_step_abs hγ hγ8 hω 0 x μ
    rw [pow_zero, mul_one] at h1
    exact h1
  have hF := sum_abs_faceTerm_le Nc J h (gaugedPot Nc u) (levelWeight Nc (ω 0)) hc.null hc.pull
    (fun i _ x ↦ rfl) (κ := 2 * γ) (by positivity) (hwp 0) (fun x μ ↦ (hstep0 x μ).1)
    (fun x μ ↦ (hstep0 x μ).2) (2 * n) (by positivity)
    (fun i hi ↦ by
      have h1 := wNormSq_le_of_weight_le (levelWeight Nc (ω 0) (i + 1)) (ω (i + 1)) (c := 2)
        (fun x ↦ ((sloped_level_le hγ hγ8 hω (i + 1) x).2.2).trans
          (mul_le_mul_of_nonneg_right (by linarith) (hp (i + 1) x))) (gaugedPot Nc u (i + 1))
      have h2 := (hends (i + 1) hi).2
      linarith) hη
  have eF : 768 * (2 * γ) ^ 2 * (8 * amax)⁻¹⁻¹ * (2 * n) = 49152 * amax * γ ^ 2 * n := by
    rw [inv_inv]
    ring
  rw [eF] at hF
  have hF' : ∑ i ∈ Finset.range J,
      |faceTerm (levelWeight Nc (ω 0) i) (h i) (gaugedPot Nc u (i + 1))| ≤
      (8 * amax)⁻¹ * wNormSq (ω 0) (h 0) + 49152 * amax * γ ^ 2 * n := hF
  -- the term of the faces of the finest curl form
  have h4J : ((1 / 2 : ℝ) ^ J) ^ 2 * 4 ^ J = 1 := by
    rw [← pow_mul, mul_comm J 2, pow_mul, ← mul_pow]
    norm_num
  have hnJ := (hends J le_rfl).2
  have hC := abs_curlFaceTerm_le (ω J) (κ := 2 * γ * (1 / 2) ^ J) (by positivity) (hp J)
    (fun x μ ↦ (sloped_step_abs hγ hγ8 hω J x μ).1)
    (fun x μ ↦ (sloped_step_abs hγ hγ8 hω J x μ).2) (gaugedPot Nc u J) (t := 1 / 8)
    (by norm_num)
  rw [wCurlSq_gaugedPot] at hC
  have hC' : |curlFaceTerm (ω J) (gaugedPot Nc u J)| ≤
      1 / 8 * wCurlSq (ω J) (u J) + 192 * γ ^ 2 * n := by
    refine hC.trans (add_le_add le_rfl ?_)
    have h1 := mul_le_mul_of_nonneg_left hnJ
      (show 0 ≤ 6 * (2 * γ * (1 / 2) ^ J) ^ 2 * (1 / 8 : ℝ)⁻¹ by positivity)
    refine h1.trans (le_of_eq ?_)
    calc 6 * (2 * γ * (1 / 2) ^ J) ^ 2 * (1 / 8 : ℝ)⁻¹ * (4 ^ J * n)
        = 192 * γ ^ 2 * n * (((1 / 2 : ℝ) ^ J) ^ 2 * 4 ^ J) := by ring
      _ = 192 * γ ^ 2 * n := by rw [h4J, mul_one]
  -- the two weights at the finest level
  have hdiff : ∀ x, |levelWeight Nc (ω 0) J x - ω J x| ≤ 2 * γ * ω J x := by
    intro x
    obtain ⟨-, k1, k2⟩ := sloped_level_le hγ hγ8 hω J x
    refine (abs_sub_le_of_both (hp J x) (by linarith) k2 k1).trans (le_of_eq (by ring))
  have h4p : (0 : ℝ) < 4 ^ J := by positivity
  have hD := abs_wPair_sub_le (levelWeight Nc (ω 0) J) (ω J) (hp J) hdiff (h J)
    (gaugedPot Nc u J) (s := 4 ^ J * (192 * amax)⁻¹) (by positivity)
  have hD' : |wPair (levelWeight Nc (ω 0) J) (h J) (gaugedPot Nc u J) -
      wPair (ω J) (h J) (gaugedPot Nc u J)| ≤
      (8 * amax)⁻¹ * wNormSq (ω 0) (h 0) + 192 * amax * γ ^ 2 * n := by
    refine hD.trans (add_le_add ?_ ?_)
    · have h1 := level_current_le hγ hγ8 hω hc.null hc.pull J le_rfl
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (192 * amax)⁻¹ by positivity)
      have e : (192 * amax)⁻¹ * (24 * wNormSq (ω 0) (h 0)) =
          (8 * amax)⁻¹ * wNormSq (ω 0) (h 0) := by
        field_simp
        ring
      rw [e] at h2
      refine le_trans (le_of_eq ?_) h2
      ring
    · have h1 := mul_le_mul_of_nonneg_left hnJ
        (show 0 ≤ (2 * γ) ^ 2 * (4 * (4 ^ J * (192 * amax)⁻¹))⁻¹ by positivity)
      refine h1.trans (le_of_eq ?_)
      field_simp
      ring
  have hgK := slope_sq_mul_le ha0 ha01 hγ hγ1
  have hclose := close_algebra hS0 hB0 hN0 hA hKp.le hn0 (sq_nonneg γ) hWS
    (by linarith) (le_of_eq hndef) hgK
  constructor
  · refine hWS.trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    linarith
  · linarith

/-- THE CONSTANT OF A CHAIN at sharpnesses in `[amin, amax]`. -/
def chainConst (amin amax : ℝ) : ℝ :=
  1200000000000000 * (1 + amin⁻¹ ^ 2) * (1 + amax) ^ 2

theorem chainConst_pos {amin amax : ℝ} (ha0 : 0 < amin) (ha : amin ≤ amax) :
    0 < chainConst amin amax := by
  have h1 : 0 < amax := ha0.trans_le ha
  unfold chainConst
  positivity

/-- **A CHAIN OF BLOCK STEPS IN WEIGHTED NORMS, AT EVERY DEPTH.** For sharpnesses in
    `[amin, amax]`, every depth `J ≥ 1` and every family of weights with a slope up to
    `slopeCap amin amax`: at every level `i ≤ J` the weighted curl form of the potential, `4 ^ (-i)`
    times the weighted squared norm of the potential in the gauge of the lifts and `4 ^ i` times
    the weighted squared norm of the current are at most `chainConst amin amax` times the
    weighted squared norm of the coarsest potential. -/
theorem chain_weighted_bounds (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] {J : ℕ} (hJ : 1 ≤ J)
    {aSeq : ℕ → ℝ} {h u : ∀ i : ℕ, Link4D (scaleBox4D i Nc) → ℝ}
    (hc : LevelChain Nc J aSeq h u) {amin amax : ℝ} (ha0 : 0 < amin)
    (ha : ∀ i, i < J → amin ≤ aSeq i ∧ aSeq i ≤ amax) {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ slopeCap amin amax) {ω : ∀ i : ℕ, Site4D (scaleBox4D i Nc) → ℝ}
    (hω : SlopedWeights Nc γ ω) :
    ∀ i, i ≤ J →
      wCurlSq (ω i) (u i) ≤ chainConst amin amax * wNormSq (ω 0) (u 0) ∧
      wNormSq (ω i) (gaugedPot Nc u i) ≤
        4 ^ i * (chainConst amin amax * wNormSq (ω 0) (u 0)) ∧
      4 ^ i * wNormSq (ω i) (h i) ≤ chainConst amin amax * wNormSq (ω 0) (u 0) := by
  have ha01 : amin ≤ amax := (ha 0 hJ).1.trans (ha 0 hJ).2
  have hA : 0 < amax := ha0.trans_le ha01
  have hγ8 : γ ≤ 1 / 8 := hγ1.trans (slopeCap_le ha0 ha01)
  have hN0 := wNormSq_nonneg (ω 0) (fun x ↦ (hω.pos 0 x).le) (u 0)
  have hx : 0 ≤ amin⁻¹ ^ 2 := by positivity
  obtain ⟨hW, hB⟩ := chain_energy_le_of_sloped Nc hJ hc ha0 ha hγ hγ1 hω
  have hends := levels_le_of_ends Nc hc hγ hγ8 hω ha0 (fun i hi ↦ (ha i hi).1)
  have hsum : wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J) + wNormSq (ω 0) (h 0) ≤
      8 * (1 + amax) ^ 2 * wNormSq (ω 0) (u 0) := by nlinarith [mul_nonneg hA.le hN0]
  have hC : levelConst amin * (wNormSq (ω 0) (u 0) + wCurlSq (ω J) (u J) +
      wNormSq (ω 0) (h 0)) ≤ chainConst amin amax * wNormSq (ω 0) (u 0) := by
    refine (mul_le_mul_of_nonneg_left hsum (levelConst_pos amin).le).trans (le_of_eq ?_)
    unfold levelConst chainConst
    ring
  intro i hi
  obtain ⟨k1, k2⟩ := hends i hi
  refine ⟨k1.trans hC, k2.trans (mul_le_mul_of_nonneg_left hC (by positivity)), ?_⟩
  refine (level_current_le hγ hγ8 hω hc.null hc.pull i hi).trans (le_trans ?_ hC)
  have hB0 := wCurlSq_nonneg (ω J) (fun x ↦ (hω.pos J x).le) (u J)
  have hW0 := wNormSq_nonneg (ω 0) (fun x ↦ (hω.pos 0 x).le) (h 0)
  have hL : 24 ≤ levelConst amin := by
    unfold levelConst
    linarith
  have h1 := mul_le_mul_of_nonneg_right hL hW0
  have h2 := mul_nonneg (levelConst_pos amin).le (add_nonneg hN0 hB0)
  linarith

end

end Aperanton.EnergyIdentityOfAChainClosesInWeightedNormsAtASlopeFreeOfTheDepth4D
