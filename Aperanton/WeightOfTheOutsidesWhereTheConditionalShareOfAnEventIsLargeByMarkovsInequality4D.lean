/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
/-!
# The weight of the fields where the conditional share of an event is large, by Markov's
inequality

Namespace
`Aperanton.WeightOfTheOutsidesWhereTheConditionalShareOfAnEventIsLargeByMarkovsInequality4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`stepSetCondExpectW` of root 2591 (the mean over a set of fine links at a continuous positive
fine weight, given the coarse field and the fine links off the set); its rules of root 2604
(`stepSetCondExpectW_mono`, `stepSetCondExpectW_add`, `stepSetCondExpectW_const_mul`,
`stepSetCondExpectW_nonneg`, `abs_stepSetCondExpectW_le`, `measurable_stepSetCondExpectW`), its
tower `stepSetCondExpectW_tower` and `stepSetCondExpectW_true_eq` (over all the links the mean
is `weightCondFluctExpect` of root 845, the mean of one block step at the fine weight).

## What it proves

1. `one_sub_mul_ite_eq_zero_iff`: the cutoff `1 - g 1{q ≤ p0}` is zero exactly where `g = 1`
   and `q ≤ p0`.
2. `one_sub_mul_ite_eq_zero_or_one`: for `g` with the values `0` and `1` the cutoff has the
   values `0` and `1`.
3. `one_sub_mul_ite_le`: MARKOV'S INEQUALITY AT ONE POINT. For `g ≤ 1`, `0 ≤ q`, `0 < p0`:
   `1 - g 1{q ≤ p0} ≤ (1 - g) + q / p0`.
4. `weightCondFluctExpect_cutoff_of_small_share_le`: THE WEIGHT OF THE CUTOFF. For a continuous
   positive fine weight `W`, a set `S` of fine links, measurable `g` and `h` with values in
   `[0, 1]`, and `q U` the mean of `h` over the links of `S` given the coarse field `V` and the
   links of `U` off `S`: if the mean under one step at `V` of `1 - g` is at most `P₁` and the
   mean of `h` is at most `P₂`, then for every `p0 > 0` the mean under one step of
   `1 - g 1{q ≤ p0}` is at most `P₁ + P₂ / p0`.

## The row

Root 2618 holds the midpoint inequality of the chart potential of the second step at the
whole weight of the first block level, with a measurable `χ` of the values `0` and `1` whose
mean under one step is `p`, and at the fine fields with `χ = 0` the regional statement of root
2429, which reads the share off the chart of the region at the outside of the field
(`regOffChartRatio` of root 911) through a bound `p0`. That share is a mean over the links of
the region given the outside: the `q` of statement 4 with `h` the indicator of the fields off
the chart. Statement 4 bounds the weight of the fields whose share exceeds `p0` by the weight
of the fields off the chart over `p0`: the tower turns the mean of the conditional share into
the mean of `h`. With `g` the indicator of a set of good fields the cutoff of statement 4 is
the `χ` of root 2618.

## The constants at the values the hypotheses force

`P₁ + P₂ / p0`: with `P₁ = P₂ = P` it is `(1 + 1 / p0) P`. In the use of root 2618 the bound
`p0` of the share is of the order `a2 / (a1² n)` (root 2429 asks
`p0 (36 a1 ‖1‖ + 128 a1² ‖1‖² n) ≤ e1` and `256 e1 ≤ a2 σ2 / 17`), and `P` is the weight of
the fields with a bad cell on the collar, at most `card (cells) · exp (-(c_gain β / 4))`:
the factor `1 / p0` is a power of `β` times the number of the links against an exponential
in `β`.

## The controls

`h = 0`: `q = 0 ≤ p0` at every field, the cutoff is `1 - g`, and the statement reads
`mean (1 - g) ≤ P₁`. `g = 1` and `h = 1`: `q = 1`; for `p0 ≥ 1` the cutoff is zero and the
bound `P₂ / p0 ≥ 0` holds; for `p0 < 1` the cutoff is one, and the bound reads `1 ≤ 1 / p0`.
`S` empty: `q = h`, and the statement is Markov's inequality for `h` under the law of one
step.

## The field it works towards

The chart modulus of the weight of every level (the ingredient (iii-a) of root 845; parts
(d1), (d2) of the rung theorem): the hypothesis `hχp` of
`stepChartPot_firstBlockWeight_midpoint_of_relative` (root 2618), the mean of the cut of the
fields whose outside fails the hypotheses of root 2429. The statement is typed at any
continuous positive fine weight, the weight of a level included. For the first clause of
`CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374).

## The names it supplies

`one_sub_mul_ite_eq_zero_iff`; `one_sub_mul_ite_eq_zero_or_one`; `one_sub_mul_ite_le`;
`weightCondFluctExpect_cutoff_of_small_share_le`.

## The domain of the statements

Statements 1 to 3: real numbers. Statement 4: every compact second countable Hausdorff group
with its Haar probability, every continuous plaquette function, every sharpness, every
continuous positive fine weight, every set of fine links, every coarse field.
-/

set_option autoImplicit false

namespace Aperanton.WeightOfTheOutsidesWhereTheConditionalShareOfAnEventIsLargeByMarkovsInequality4D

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

noncomputable section

open Aperanton.RegionalChartPotentialAndTheMeanOverASetOfLinksOfAStepAtAnyFineWeight4D
  (stepSetCondExpectW)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D

/-! ## Section 1. The cutoff of the fields with a small conditional share -/

/-- The cutoff `1 - g 1{q ≤ p0}` vanishes exactly where `g = 1` and `q ≤ p0`. -/
theorem one_sub_mul_ite_eq_zero_iff (g q p0 : ℝ) :
    1 - g * (if q ≤ p0 then (1 : ℝ) else 0) = 0 ↔ g = 1 ∧ q ≤ p0 := by
  by_cases hq : q ≤ p0
  · rw [ite_eq_left hq, mul_one]
    constructor
    · intro h
      exact ⟨by linarith only [h], hq⟩
    · intro h
      rw [h.1, sub_self]
  · rw [ite_eq_right hq, mul_zero, sub_zero]
    constructor
    · intro h
      exact absurd h one_ne_zero
    · intro h
      exact absurd h.2 hq

/-- The cutoff `1 - g 1{q ≤ p0}` has the values `0` and `1`, for a number `g` with the values
    `0` and `1`. -/
theorem one_sub_mul_ite_eq_zero_or_one {g : ℝ} (q p0 : ℝ) (hg : g = 0 ∨ g = 1) :
    1 - g * (if q ≤ p0 then (1 : ℝ) else 0) = 0 ∨
      1 - g * (if q ≤ p0 then (1 : ℝ) else 0) = 1 := by
  by_cases hq : q ≤ p0
  · rw [ite_eq_left hq, mul_one]
    rcases hg with h | h
    · right
      rw [h, sub_zero]
    · left
      rw [h, sub_self]
  · rw [ite_eq_right hq, mul_zero, sub_zero]
    right
    rfl

/-- **MARKOV'S INEQUALITY AT ONE POINT.** For `g ≤ 1`, `0 ≤ q` and `0 < p0`:
    `1 - g 1{q ≤ p0} ≤ (1 - g) + q / p0`. -/
theorem one_sub_mul_ite_le {g q p0 : ℝ} (hg1 : g ≤ 1) (hq0 : 0 ≤ q) (hp0 : 0 < p0) :
    1 - g * (if q ≤ p0 then (1 : ℝ) else 0) ≤ (1 - g) + 1 / p0 * q := by
  have hq' : 0 ≤ 1 / p0 * q := mul_nonneg (one_div_nonneg.mpr hp0.le) hq0
  by_cases hq : q ≤ p0
  · rw [ite_eq_left hq, mul_one]
    linarith only [hq']
  · rw [ite_eq_right hq, mul_zero, sub_zero]
    have h1 : 1 < 1 / p0 * q := by
      rw [one_div, inv_mul_eq_div, lt_div_iff₀ hp0, one_mul]
      exact not_le.mp hq
    linarith only [h1, hg1]

/-! ## Section 2. The mean of the cutoff under one step -/

/-- **THE WEIGHT OF THE FIELDS WHERE THE CONDITIONAL SHARE OF AN EVENT IS LARGE, BY MARKOV'S
    INEQUALITY.** A continuous positive fine weight `W`, a set `S` of fine links, a measurable
    `g` with values in `[0, 1]`, a measurable `h` with values in `[0, 1]`, and `q U` the mean
    of `h` over the links of `S` given the coarse field and the fine links of `U` off `S`. If
    the mean under one step at `V` of `1 - g` is at most `P₁` and the mean of `h` is at most
    `P₂`, then for `p0 > 0` the mean under one step of the cutoff `1 - g 1{q ≤ p0}` is at most
    `P₁ + P₂ / p0`. -/
theorem weightCondFluctExpect_cutoff_of_small_share_le (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {W : (Link4D Nf → G) → ℝ} (hW : Continuous W) (hWpos : ∀ U, 0 < W U)
    (S : Link4D Nf → Prop) [DecidablePred S]
    {g h : (Link4D Nf → G) → ℝ} (hg_m : Measurable g) (hh_m : Measurable h)
    (hg01 : ∀ U, 0 ≤ g U ∧ g U ≤ 1) (hh01 : ∀ U, 0 ≤ h U ∧ h U ≤ 1)
    {p0 P₁ P₂ : ℝ} (hp0 : 0 < p0) (V : Link4D Nc → G)
    (hP₁ : weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W (fun U ↦ 1 - g U) V ≤ P₁)
    (hP₂ : weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W h V ≤ P₂) :
    weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W
        (fun U ↦ 1 - g U *
          (if stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S h V U ≤ p0
            then (1 : ℝ) else 0)) V ≤
      P₁ + P₂ / p0 := by
  obtain ⟨U₀⟩ : Nonempty (Link4D Nf → G) := ⟨fun _ ↦ 1⟩
  have hT : ∀ F : (Link4D Nf → G) → ℝ,
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W (fun _ : Link4D Nf ↦ True) F V U₀ =
        weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W F V := fun F ↦
    stepSetCondExpectW_true_eq G hs a W F V U₀
  -- the conditional share
  have hq_m : Measurable (fun U : Link4D Nf → G ↦
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S h V U) :=
    measurable_stepSetCondExpectW G hs a hW S hh_m V
  have hhb : ∀ U : Link4D Nf → G, |h U| ≤ 1 := fun U ↦ by
    rw [abs_of_nonneg (hh01 U).1]
    exact (hh01 U).2
  have hq0 : ∀ U : Link4D Nf → G,
      0 ≤ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S h V U := fun U ↦
    stepSetCondExpectW_nonneg G hs a hW hWpos S hh_m hhb (fun U' ↦ (hh01 U').1) V U
  have hq1 : ∀ U : Link4D Nf → G,
      stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S h V U ≤ 1 := fun U ↦
    (le_abs_self _).trans (abs_stepSetCondExpectW_le G hs a hW hWpos S hh_m hhb V U)
  -- the cutoff
  have hite_m : Measurable (fun U : Link4D Nf → G ↦
      if stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S h V U ≤ p0
        then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le hq_m measurable_const) measurable_const measurable_const
  have hite01 : ∀ U : Link4D Nf → G,
      0 ≤ (if stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S h V U ≤ p0
          then (1 : ℝ) else 0) ∧
        (if stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S h V U ≤ p0
          then (1 : ℝ) else 0) ≤ 1 := fun U ↦ by
    by_cases hq : stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S h V U ≤ p0
    · rw [ite_eq_left hq]
      exact ⟨zero_le_one, le_refl _⟩
    · rw [ite_eq_right hq]
      exact ⟨le_refl _, zero_le_one⟩
  have hχ_m : Measurable (fun U : Link4D Nf → G ↦ 1 - g U *
      (if stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S h V U ≤ p0
        then (1 : ℝ) else 0)) :=
    measurable_const.sub (hg_m.mul hite_m)
  have hχ_b : ∀ U : Link4D Nf → G, |1 - g U *
      (if stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S h V U ≤ p0
        then (1 : ℝ) else 0)| ≤ 1 := fun U ↦ by
    have hx0 := mul_nonneg (hg01 U).1 (hite01 U).1
    have hx1 := mul_le_mul (hg01 U).2 (hite01 U).2 (hite01 U).1 zero_le_one
    rw [one_mul] at hx1
    rw [abs_of_nonneg (by linarith only [hx1])]
    linarith only [hx0]
  -- the two terms of Markov's inequality
  have hA_m : Measurable (fun U : Link4D Nf → G ↦ 1 - g U) := measurable_const.sub hg_m
  have hA_b : ∀ U : Link4D Nf → G, |1 - g U| ≤ 1 := fun U ↦ by
    rw [abs_of_nonneg (by linarith only [(hg01 U).2])]
    linarith only [(hg01 U).1]
  have hB_m : Measurable (fun U : Link4D Nf → G ↦
      1 / p0 * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S h V U) :=
    hq_m.const_mul (1 / p0)
  have hB_b : ∀ U : Link4D Nf → G,
      |1 / p0 * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S h V U| ≤ 1 / p0 :=
    fun U ↦ by
      rw [abs_of_nonneg (mul_nonneg (one_div_nonneg.mpr hp0.le) (hq0 U))]
      exact mul_le_of_le_one_right (one_div_nonneg.mpr hp0.le) (hq1 U)
  have hAB_m : Measurable (fun U : Link4D Nf → G ↦ (1 - g U) +
      1 / p0 * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S h V U) := hA_m.add hB_m
  have hAB_b : ∀ U : Link4D Nf → G, |(1 - g U) +
      1 / p0 * stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S h V U| ≤ 1 + 1 / p0 :=
    fun U ↦ (abs_add_le _ _).trans (add_le_add (hA_b U) (hB_b U))
  -- Markov's inequality under the mean of one step
  have h1 := stepSetCondExpectW_mono G hs a hW hWpos (fun _ : Link4D Nf ↦ True) hχ_m hAB_m
    hχ_b hAB_b (fun U ↦ one_sub_mul_ite_le (hg01 U).2 (hq0 U) hp0) V U₀
  have h3 := stepSetCondExpectW_add G hs a hW hWpos (fun _ : Link4D Nf ↦ True) hA_m hB_m
    hA_b hB_b V U₀
  have h4 := stepSetCondExpectW_const_mul G s a W (fun _ : Link4D Nf ↦ True) (1 / p0)
    (fun U : Link4D Nf → G ↦ stepSetCondExpectW G (Nf := Nf) (Nc := Nc) s a W S h V U) V U₀
  -- the mean of the conditional share is the mean of h: the tower
  have h5 := stepSetCondExpectW_tower G hs a hW hWpos S (fun _ : Link4D Nf ↦ True)
    (fun _ _ ↦ trivial) hh_m hhb V U₀
  rw [h3, h4, h5] at h1
  rw [hT, hT, hT] at h1
  have h6 : 1 / p0 * weightCondFluctExpect G (Nf := Nf) (Nc := Nc) s a W h V ≤ P₂ / p0 := by
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hP₂ hp0.le
  linarith only [h1, hP₁, h6]

end

end Aperanton.WeightOfTheOutsidesWhereTheConditionalShareOfAnEventIsLargeByMarkovsInequality4D
