/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.CovarianceOfALevelInSecondMomentsFromTheRelativeMixingOfItsStep4D
import Aperanton.SmoothingAndConservationOfIntegrableWilsonSources4D

/-!
# The weight of a set of fields of a level from the one-step costs along a chain of sets

Namespace `Aperanton.WeightOfASetOfFieldsOfALevelFromTheOneStepCostsAlongAChainOfSets4D`.

## What it proves

`levelMean`, `levelStep` are the letters of root 2589: the mean of a level of a ladder of `r`
block steps and the mean of one block step at the weight of the level above. `1_A` is the
indicator of a set `A` of fields of a level.

1. THE ONE-STEP MEAN OF AN INDICATOR. `levelStep_indicator_mem_Icc`: for a measurable set `A'`
   of fields of the level `j + 1` and every field `X` of the level `j`:
   `0 ≤ levelStep j 1_A' X ≤ 1`.
2. ONE STEP OF A CHAIN. `levelMean_indicator_succ_le`: for `j < r`, measurable sets `A` of
   fields of the level `j` and `A'` of fields of the level `j + 1`, and `ε ≥ 0`: if at every
   field `X` of the level `j` OFF `A` the one-step mean of `1_A'` is at most `ε`, then
   `levelMean (j + 1) 1_A' ≤ levelMean j 1_A + ε`.
3. THE CHAIN. `levelMean_indicator_le_of_chain`: for `j + d ≤ r`, measurable sets `A i` of
   fields of the level `i`, `j ≤ i ≤ j + d`, and numbers `ε i ≥ 0`: if for every `i` with
   `j ≤ i < j + d`, at every field of the level `i` off `A i` the one-step mean of
   `1_(A (i + 1))` is at most `ε i`, then
   `levelMean (j + d) 1_(A (j + d)) ≤ levelMean j 1_(A j) + Σ_(i < d) ε (j + i)`.
   THE COSTS OF THE STEPS ADD: no factor multiplies the cost of a level on the way down the
   levels.
4. `levelMean_indicator_le_one`: the weight of a measurable set under the mean of a level is
   at most `1`.

## From which hypotheses

A continuous class function; measurable sets; in statements 2 and 3 the cost of one step at
the fields off the set of the level, a statement on ONE block step at the weight of the level
above.

## The row in the library

Root 1690 carries the exponential moments of the plaquette charges from a fine weight to its
step weight (`Controlled.step`): the exponent of the level below is the exponent of the level
above divided by `132825600`. Root 2627 holds, at Wilson's weight, the cost of one step at a
coarse field with small pair deficits on a collar: the one-step mean of the indicator of the
fields with a bad cell in a set of cells is at most the number of the cells times
`exp (-(c_gain β / 4))` (`weightCondFluctExpect_cellsBadInd_le`), which is the hypothesis form
of statement 2. Roots 2629, 2638, 2649 take the weight `levelMean j 1_E` of the set `E` of
fields of the level `j` off which the step has its relative mixing. Here that weight is the
weight of a set of a coarser level plus the SUM of the one-step costs between the two levels.
Searched on 2026-12-25 with `hand_20261210b/tools/allsearch/sg.mjs` by the conclusion: no
statement of a Lean file bounds a mean `levelMean`, `iterCoarseExpect` or `coarseExpect` of an
indicator.

## The constants at the values the hypotheses force

With `ε i = n i · q` (a set of `n i` cells at the level `i + 1`, the cost `q` of one cell) the
sum is `q · Σ_i n i`. For sets of cells that hold the collar of the parents of the cells of the
level above, `n i ≤ n (i + 1) / 16 + c` with `c` the size of the collar of one cell, and the
sum over any number of levels is at most `(16 / 15) n + d c`: a geometric part from the set at
the bottom and a part linear in the number of the levels.

## The controls

At `d = 0` statement 3 reads `levelMean j 1_(A j) ≤ levelMean j 1_(A j)`. With every `A i`
empty both weights are `0` and the statement reads `0 ≤ Σ ε`. With `A j` empty and `A (j + 1)`
the whole space the hypothesis of statement 2 forces `ε ≥ 1` (the one-step mean of `1` is
`1`), and the conclusion reads `1 ≤ ε`: without the hypothesis the conclusion fails at
`ε < 1`.

## The field it works towards

The first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of
`complete_of_cold_schedule_and_annulus_orders` (root 2374): in the bounds of the covariance of
a level (roots 2629, 2638) and of the distances of the blocks (root 2649) the set `E` of fields
of the level `j` enters through its weight `levelMean j 1_E`. Statement 3 gives that weight at
every level of a ladder from the cost of one step at each level above it in the ladder and the
weight of one set at the coarsest level.

## The names it supplies

`levelStep_indicator_mem_Icc`; `levelMean_indicator_le_one`; `levelMean_indicator_succ_le`;
`levelMean_indicator_le_of_chain`.

## Domain of the theorems

Every compact second countable Hausdorff group with a continuous class function, every
sharpness sequence and coupling, every ladder of block steps and every level.

Entered on the fast path of 2026-12-22; its probe and its forged claim follow in a records
commit.
-/

set_option autoImplicit false

namespace Aperanton.WeightOfASetOfFieldsOfALevelFromTheOneStepCostsAlongAChainOfSets4D

noncomputable section

open Filter Set Topology MeasureTheory Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.TiltRungIsItsColdEndsBySoftLastBlocking4D
open Aperanton.CouplingTiedStapledObsStepAndDegenerateBeds4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.SingleBlockFibreCurvedMidpointAndUnconditionalTentDipoleMGF4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.PairingAsCovariancesOfOneBlockStepAtTheWeightOfEachLevel4D
open Aperanton.CovarianceOfALevelOfAPairingIsBilinearAndPositiveAndItsSumOverTheLevels4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D (patchLinks)
open Aperanton.TowerOfTheMeanOverASetOfLinksAtAnyFineWeightAndThePassageToTheWholeStepWeight4D
open Aperanton.RelativeMixingOfAMeanOverASetOfLinksAtAnyFineWeightAndTheCovarianceItGives4D
open Aperanton.OneRungTwoExteriorsClosedFormAtFlatRing4D (ReadsTreeGaugeOn)
open Aperanton.CovarianceOfALevelInSecondMomentsFromTheRelativeMixingOfItsStep4D

open Aperanton.CovarianceOfALevelFromTheRelativeMixingOfItsStepOffAnExceptionalSet4D
  (abs_weightCondFluctExpect_le_of_abs_le weightCondFluctExpect_nonneg_of_nonneg)
open Aperanton.SmoothingAndConservationOfIntegrableWilsonSources4D
  (smooth_step step_mass_of_integrable)

/-! ## Section 1. Rules of numbers -/

/-- `(a + ε Z) / Z ≤ a / Z + ε` for `Z ≥ 0`, `ε ≥ 0`. -/
private lemma add_mul_div_le {a ε Z : ℝ} (hZ : 0 ≤ Z) (hε : 0 ≤ ε) :
    (a + ε * Z) / Z ≤ a / Z + ε := by
  rcases hZ.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, div_zero, zero_add]
    exact hε
  · exact le_of_eq (by rw [add_div, mul_div_assoc, div_self hpos.ne', mul_one])

/-- The indicator of a set with the value `1` is bounded by `1` in absolute value. -/
private lemma abs_indicator_one_le {Ω : Type*} (A : Set Ω) (x : Ω) :
    |A.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
  by_cases h : x ∈ A
  · simp only [Set.indicator_of_mem h, abs_one, le_refl]
  · simp only [Set.indicator_of_notMem h, abs_zero, zero_le_one]

/-! ## Section 2. The one-step mean of an indicator -/

/-- **(1) `levelStep_indicator_mem_Icc`.** The one-step mean of the indicator of a measurable
    set of fields of the upper level lies between `0` and `1`. -/
theorem levelStep_indicator_mem_Icc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r j : ℕ) {A' : Set (Link4D (scaleBox4D (j + 1) Nc) → G)}
    (hA' : MeasurableSet A') (X : Link4D (scaleBox4D j Nc) → G) :
    0 ≤ levelStep s aSeq β₀ Nc r j (A'.indicator fun _ ↦ (1 : ℝ)) X ∧
      levelStep s aSeq β₀ Nc r j (A'.indicator fun _ ↦ (1 : ℝ)) X ≤ 1 := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  constructor
  · exact weightCondFluctExpect_nonneg_of_nonneg G hs (aSeq j) hW1c hW1pos
      (fun U ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U) X
  · exact (abs_le.mp (abs_weightCondFluctExpect_le_of_abs_le G hs (aSeq j) hW1c hW1pos
      (measurable_const.indicator hA') (abs_indicator_one_le A') X)).2

/-- **(4) `levelMean_indicator_le_one`.** The weight of a measurable set under the mean of a
    level is at most `1`. -/
theorem levelMean_indicator_le_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r k : ℕ) {A : Set (Link4D (scaleBox4D k Nc) → G)}
    (hA : MeasurableSet A) :
    levelMean s aSeq β₀ Nc r k (A.indicator fun _ ↦ (1 : ℝ)) ≤ 1 := by
  obtain ⟨hWc, hWpos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r k
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hWc.continuousOn
  have hWi := integrable_continuous_linkHaar4D G hWc
  have hWIi : Integrable (fun X ↦ towerLevelWeight G s aSeq β₀ Nc r k X *
      A.indicator (fun _ ↦ (1 : ℝ)) X) (linkHaar4D G (scaleBox4D k Nc)) :=
    integrable_of_measurable_of_abs_le _ (hWc.measurable.mul (measurable_const.indicator hA))
      (C := C) (fun X ↦ by
        have h1 : |towerLevelWeight G s aSeq β₀ Nc r k X| ≤ C := by
          simpa only [Real.norm_eq_abs] using hC X (Set.mem_univ X)
        calc |towerLevelWeight G s aSeq β₀ Nc r k X * A.indicator (fun _ ↦ (1 : ℝ)) X|
            = |towerLevelWeight G s aSeq β₀ Nc r k X| *
                |A.indicator (fun _ ↦ (1 : ℝ)) X| := abs_mul _ _
          _ ≤ C * 1 := mul_le_mul h1 (abs_indicator_one_le A X) (abs_nonneg _)
              ((abs_nonneg _).trans h1)
          _ = C := mul_one C)
  have hle : ∀ X, towerLevelWeight G s aSeq β₀ Nc r k X * A.indicator (fun _ ↦ (1 : ℝ)) X ≤
      towerLevelWeight G s aSeq β₀ Nc r k X := fun X ↦ by
    have h1 := (abs_le.mp (abs_indicator_one_le A X)).2
    have h2 := mul_le_mul_of_nonneg_left h1 (hWpos X).le
    rw [mul_one] at h2
    exact h2
  have hint := integral_mono hWIi hWi hle
  have hZ0 : 0 ≤ ∫ X, towerLevelWeight G s aSeq β₀ Nc r k X
      ∂(linkHaar4D G (scaleBox4D k Nc)) := integral_nonneg fun X ↦ (hWpos X).le
  have key : (∫ X, towerLevelWeight G s aSeq β₀ Nc r k X * A.indicator (fun _ ↦ (1 : ℝ)) X
        ∂(linkHaar4D G (scaleBox4D k Nc))) /
      (∫ X, towerLevelWeight G s aSeq β₀ Nc r k X ∂(linkHaar4D G (scaleBox4D k Nc))) ≤ 1 :=
    div_le_one_of_le₀ hint hZ0
  exact key

/-! ## Section 3. One step of a chain -/

/-- **(2) `levelMean_indicator_succ_le`.** ONE STEP OF A CHAIN: if at every field of the level
    `j` off `A` the one-step mean of the indicator of `A'` is at most `ε`, then the weight of
    `A'` at the level `j + 1` is at most the weight of `A` at the level `j` plus `ε`. -/
theorem levelMean_indicator_succ_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] {r j : ℕ} (hj : j < r)
    {A : Set (Link4D (scaleBox4D j Nc) → G)} (hA : MeasurableSet A)
    {A' : Set (Link4D (scaleBox4D (j + 1) Nc) → G)} (hA' : MeasurableSet A')
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcost : ∀ X : Link4D (scaleBox4D j Nc) → G, X ∉ A →
      levelStep s aSeq β₀ Nc r j (A'.indicator fun _ ↦ (1 : ℝ)) X ≤ ε) :
    levelMean s aSeq β₀ Nc r (j + 1) (A'.indicator fun _ ↦ (1 : ℝ)) ≤
      levelMean s aSeq β₀ Nc r j (A.indicator fun _ ↦ (1 : ℝ)) + ε := by
  obtain ⟨hW1c, hW1pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r (j + 1)
  obtain ⟨hW0c, hW0pos, _⟩ := towerLevelWeight_props G hs hs_conj aSeq β₀ Nc r j
  have hstep := towerLevelWeight_step G s aSeq β₀ Nc hj
  obtain ⟨C1, hC1⟩ := isCompact_univ.exists_bound_of_continuousOn hW1c.continuousOn
  obtain ⟨C0, hC0⟩ := isCompact_univ.exists_bound_of_continuousOn hW0c.continuousOn
  -- the weight of the upper level times the indicator is integrable
  have hWI : Integrable (fun U ↦ towerLevelWeight G s aSeq β₀ Nc r (j + 1) U *
      A'.indicator (fun _ ↦ (1 : ℝ)) U) (linkHaar4D G (scaleBox4D (j + 1) Nc)) :=
    integrable_of_measurable_of_abs_le _
      (hW1c.measurable.mul (measurable_const.indicator hA')) (C := C1) (fun U ↦ by
        have h1 : |towerLevelWeight G s aSeq β₀ Nc r (j + 1) U| ≤ C1 := by
          simpa only [Real.norm_eq_abs] using hC1 U (Set.mem_univ U)
        calc |towerLevelWeight G s aSeq β₀ Nc r (j + 1) U *
              A'.indicator (fun _ ↦ (1 : ℝ)) U|
            = |towerLevelWeight G s aSeq β₀ Nc r (j + 1) U| *
                |A'.indicator (fun _ ↦ (1 : ℝ)) U| := abs_mul _ _
          _ ≤ C1 * 1 := mul_le_mul h1 (abs_indicator_one_le A' U) (abs_nonneg _)
              ((abs_nonneg _).trans h1)
          _ = C1 := mul_one C1)
  -- the step weight of the product is the weight of the level times the one-step mean
  have hpt : ∀ X : Link4D (scaleBox4D j Nc) → G,
      stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s (aSeq j)
          (fun U ↦ towerLevelWeight G s aSeq β₀ Nc r (j + 1) U *
            A'.indicator (fun _ ↦ (1 : ℝ)) U) X =
        towerLevelWeight G s aSeq β₀ Nc r j X *
          levelStep s aSeq β₀ Nc r j (A'.indicator fun _ ↦ (1 : ℝ)) X := by
    intro X
    have hpos := stepStapledWeight_pos G (Nf := scaleBox4D (j + 1) Nc)
      (Nc := scaleBox4D j Nc) hs (aSeq j) hW1c hW1pos X
    have hWk : towerLevelWeight G s aSeq β₀ Nc r j X =
        stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s (aSeq j)
          (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) X := by
      rw [hstep]
    have hLS : levelStep s aSeq β₀ Nc r j (A'.indicator fun _ ↦ (1 : ℝ)) X =
        stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s (aSeq j)
            (fun U ↦ towerLevelWeight G s aSeq β₀ Nc r (j + 1) U *
              A'.indicator (fun _ ↦ (1 : ℝ)) U) X /
          stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s (aSeq j)
            (towerLevelWeight G s aSeq β₀ Nc r (j + 1)) X := rfl
    rw [hLS, hWk, mul_div_cancel₀ _ hpos.ne']
  -- the bound of the integrand at the lower level
  have hle : ∀ X : Link4D (scaleBox4D j Nc) → G,
      stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s (aSeq j)
          (fun U ↦ towerLevelWeight G s aSeq β₀ Nc r (j + 1) U *
            A'.indicator (fun _ ↦ (1 : ℝ)) U) X ≤
        towerLevelWeight G s aSeq β₀ Nc r j X * A.indicator (fun _ ↦ (1 : ℝ)) X +
          ε * towerLevelWeight G s aSeq β₀ Nc r j X := by
    intro X
    rw [hpt X]
    obtain ⟨_, h1⟩ := levelStep_indicator_mem_Icc hs hs_conj aSeq β₀ Nc r j hA' X
    have hw := (hW0pos X).le
    by_cases hX : X ∈ A
    · simp only [Set.indicator_of_mem hX, mul_one]
      have h2 := mul_le_mul_of_nonneg_left h1 hw
      have h3 : 0 ≤ ε * towerLevelWeight G s aSeq β₀ Nc r j X := mul_nonneg hε hw
      linarith
    · simp only [Set.indicator_of_notMem hX, mul_zero, zero_add]
      have h2 := mul_le_mul_of_nonneg_left (hcost X hX) hw
      linarith
  -- the integrals
  have hLc : Continuous (stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc)
      (Nc := scaleBox4D j Nc) s (aSeq j)
      (fun U ↦ towerLevelWeight G s aSeq β₀ Nc r (j + 1) U *
        A'.indicator (fun _ ↦ (1 : ℝ)) U)) :=
    smooth_step (M := scaleBox4D j Nc) hs (aSeq j) hWI
  have hLi := integrable_continuous_linkHaar4D G hLc
  have hRi1 : Integrable (fun X ↦ towerLevelWeight G s aSeq β₀ Nc r j X *
      A.indicator (fun _ ↦ (1 : ℝ)) X) (linkHaar4D G (scaleBox4D j Nc)) :=
    integrable_of_measurable_of_abs_le _
      (hW0c.measurable.mul (measurable_const.indicator hA)) (C := C0) (fun X ↦ by
        have h1 : |towerLevelWeight G s aSeq β₀ Nc r j X| ≤ C0 := by
          simpa only [Real.norm_eq_abs] using hC0 X (Set.mem_univ X)
        calc |towerLevelWeight G s aSeq β₀ Nc r j X * A.indicator (fun _ ↦ (1 : ℝ)) X|
            = |towerLevelWeight G s aSeq β₀ Nc r j X| *
                |A.indicator (fun _ ↦ (1 : ℝ)) X| := abs_mul _ _
          _ ≤ C0 * 1 := mul_le_mul h1 (abs_indicator_one_le A X) (abs_nonneg _)
              ((abs_nonneg _).trans h1)
          _ = C0 := mul_one C0)
  have hRi2 : Integrable (fun X ↦ ε * towerLevelWeight G s aSeq β₀ Nc r j X)
      (linkHaar4D G (scaleBox4D j Nc)) :=
    (integrable_continuous_linkHaar4D G hW0c).const_mul ε
  have hint : (∫ U, towerLevelWeight G s aSeq β₀ Nc r (j + 1) U *
        A'.indicator (fun _ ↦ (1 : ℝ)) U ∂(linkHaar4D G (scaleBox4D (j + 1) Nc))) ≤
      (∫ X, towerLevelWeight G s aSeq β₀ Nc r j X * A.indicator (fun _ ↦ (1 : ℝ)) X
        ∂(linkHaar4D G (scaleBox4D j Nc))) +
      ε * ∫ X, towerLevelWeight G s aSeq β₀ Nc r j X ∂(linkHaar4D G (scaleBox4D j Nc)) := by
    calc (∫ U, towerLevelWeight G s aSeq β₀ Nc r (j + 1) U *
          A'.indicator (fun _ ↦ (1 : ℝ)) U ∂(linkHaar4D G (scaleBox4D (j + 1) Nc)))
        = ∫ X, stepStapledWeight G (Nf := scaleBox4D (j + 1) Nc) (Nc := scaleBox4D j Nc) s
            (aSeq j) (fun U ↦ towerLevelWeight G s aSeq β₀ Nc r (j + 1) U *
              A'.indicator (fun _ ↦ (1 : ℝ)) U) X ∂(linkHaar4D G (scaleBox4D j Nc)) :=
          (step_mass_of_integrable (M := scaleBox4D j Nc) hs (aSeq j) hWI).symm
      _ ≤ ∫ X, (towerLevelWeight G s aSeq β₀ Nc r j X * A.indicator (fun _ ↦ (1 : ℝ)) X +
            ε * towerLevelWeight G s aSeq β₀ Nc r j X) ∂(linkHaar4D G (scaleBox4D j Nc)) :=
          integral_mono hLi (hRi1.add hRi2) hle
      _ = (∫ X, towerLevelWeight G s aSeq β₀ Nc r j X * A.indicator (fun _ ↦ (1 : ℝ)) X
            ∂(linkHaar4D G (scaleBox4D j Nc))) +
          ε * ∫ X, towerLevelWeight G s aSeq β₀ Nc r j X
            ∂(linkHaar4D G (scaleBox4D j Nc)) := by
          rw [integral_add hRi1 hRi2, integral_const_mul]
  have hden : (∫ U : Link4D (scaleBox4D (j + 1) Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r (j + 1) U
        ∂(linkHaar4D G (scaleBox4D (j + 1) Nc))) =
      ∫ X : Link4D (scaleBox4D j Nc) → G,
        towerLevelWeight G s aSeq β₀ Nc r j X ∂(linkHaar4D G (scaleBox4D j Nc)) := by
    rw [hstep]
    exact (integral_stepStapledWeight G hs (aSeq j) hW1c).symm
  have hZ0 : 0 ≤ ∫ X, towerLevelWeight G s aSeq β₀ Nc r j X
      ∂(linkHaar4D G (scaleBox4D j Nc)) := integral_nonneg fun X ↦ (hW0pos X).le
  have key : (∫ U, towerLevelWeight G s aSeq β₀ Nc r (j + 1) U *
        A'.indicator (fun _ ↦ (1 : ℝ)) U ∂(linkHaar4D G (scaleBox4D (j + 1) Nc))) /
      (∫ U : Link4D (scaleBox4D (j + 1) Nc) → G, towerLevelWeight G s aSeq β₀ Nc r (j + 1) U
        ∂(linkHaar4D G (scaleBox4D (j + 1) Nc))) ≤
      (∫ X, towerLevelWeight G s aSeq β₀ Nc r j X * A.indicator (fun _ ↦ (1 : ℝ)) X
        ∂(linkHaar4D G (scaleBox4D j Nc))) /
      (∫ X : Link4D (scaleBox4D j Nc) → G, towerLevelWeight G s aSeq β₀ Nc r j X
        ∂(linkHaar4D G (scaleBox4D j Nc))) + ε := by
    rw [hden]
    exact (div_le_div_of_nonneg_right hint hZ0).trans (add_mul_div_le hZ0 hε)
  exact key

/-! ## Section 4. The chain -/

/-- **(3) `levelMean_indicator_le_of_chain`.** THE COSTS OF THE STEPS ADD: for `j + d ≤ r`,
    measurable sets `A i` of fields of the level `i` and numbers `ε i ≥ 0`: if for every `i`
    with `j ≤ i < j + d`, at every field of the level `i` off `A i` the one-step mean of the
    indicator of `A (i + 1)` is at most `ε i`, then the weight of `A (j + d)` at the level
    `j + d` is at most the weight of `A j` at the level `j` plus `Σ_(i < d) ε (j + i)`. -/
theorem levelMean_indicator_le_of_chain
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {A : (i : ℕ) → Set (Link4D (scaleBox4D i Nc) → G)} {ε : ℕ → ℝ} (j : ℕ) :
    ∀ d : ℕ, j + d ≤ r → (∀ i, j ≤ i → i ≤ j + d → MeasurableSet (A i)) →
      (∀ i, j ≤ i → i < j + d → 0 ≤ ε i) →
      (∀ i, j ≤ i → i < j + d → ∀ X : Link4D (scaleBox4D i Nc) → G, X ∉ A i →
        levelStep s aSeq β₀ Nc r i ((A (i + 1)).indicator fun _ ↦ (1 : ℝ)) X ≤ ε i) →
      levelMean s aSeq β₀ Nc r (j + d) ((A (j + d)).indicator fun _ ↦ (1 : ℝ)) ≤
        levelMean s aSeq β₀ Nc r j ((A j).indicator fun _ ↦ (1 : ℝ)) +
          ∑ i ∈ Finset.range d, ε (j + i) := by
  intro d
  induction d with
  | zero =>
    intro _ _ _ _
    have h : ∑ i ∈ Finset.range 0, ε (j + i) = 0 := by
      rw [Finset.range_zero, Finset.sum_empty]
    rw [h]
    exact (add_zero _).ge
  | succ d ih =>
    intro hjd hA hε hcost
    have h1 := ih (by omega) (fun i hi hi' ↦ hA i hi (by omega))
      (fun i hi hi' ↦ hε i hi (by omega)) (fun i hi hi' ↦ hcost i hi (by omega))
    have h2 : levelMean s aSeq β₀ Nc r (j + d + 1)
          ((A (j + d + 1)).indicator fun _ ↦ (1 : ℝ)) ≤
        levelMean s aSeq β₀ Nc r (j + d) ((A (j + d)).indicator fun _ ↦ (1 : ℝ)) +
          ε (j + d) :=
      levelMean_indicator_succ_le hs hs_conj aSeq β₀ Nc (by omega)
        (hA (j + d) (by omega) (by omega)) (hA (j + d + 1) (by omega) (by omega))
        (hε (j + d) (by omega) (by omega)) (hcost (j + d) (by omega) (by omega))
    have h3 : ∑ i ∈ Finset.range (d + 1), ε (j + i) =
        ∑ i ∈ Finset.range d, ε (j + i) + ε (j + d) :=
      Finset.sum_range_succ (fun i ↦ ε (j + i)) d
    have h4 : levelMean s aSeq β₀ Nc r (j + (d + 1))
          ((A (j + (d + 1))).indicator fun _ ↦ (1 : ℝ)) ≤
        levelMean s aSeq β₀ Nc r (j + d) ((A (j + d)).indicator fun _ ↦ (1 : ℝ)) +
          ε (j + d) := h2
    rw [h3]
    linarith

end

end Aperanton.WeightOfASetOfFieldsOfALevelFromTheOneStepCostsAlongAChainOfSets4D
