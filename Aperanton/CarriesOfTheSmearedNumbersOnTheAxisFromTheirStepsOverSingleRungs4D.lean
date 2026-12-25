/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
import Aperanton.CarryOfTheTwoPointFunctionFromOneRungStepsWithViolationsOfScaling4D

/-!
# The carries of the smeared numbers on the axis from their steps over single rungs

Namespace `Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D`.

## What it binds

The carries of the six smeared numbers of three symbols from a level to a rung
(`PairingCarried`, `StressPairingCarriedUpTo`, `StressThirdCarriedUpTo`, root 2558); the symbols
of the cells of the axis, the carries of their smeared numbers and the bundle with them
(`axisSym`, `StressExcessSmearedAxisCarry`,
`CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp`, root 2559); a sequence whose steps
are small against its size (`gronwall_steps`, `carry_of_steps`, `tendsto_exp_sub_one`, root
2435); the bundle of the second premise with two free members and the steps of the two-point
function (`CoverAnnulusOrdersWithLayer2AHyp`, `coverAnnulusOrdersWith_mono`,
`TwoPointStepsBeyondReach`, roots 2489 and 2460).

## What it holds

1. A SEQUENCE WHOSE STEPS ARE SMALL UP TO FACTORS (`gronwall_steps_up_to_factors`). If from an
   index `j` on the number `u (m + 1)` is within `e m` times the size of `c m * u m` of
   `c m * u m`, with `c m > 0` and `e m ≥ 0`, then at every later index `M` the number `u M` is
   within `exp (∑ e) - 1` times the size of `(∏ c) * u j` of `(∏ c) * u j`, the sum and the
   product over the indices from `j` to `M - 1`. With the factors one it is the second half of
   `gronwall_steps` of root 2435.
2. THE CARRIES FROM THE STEPS (`pairingCarried_mono`, `stressPairingCarriedUpTo_mono`,
   `stressThirdCarriedUpTo_mono`, `pairingCarried_of_steps`,
   `stressPairingCarriedUpTo_of_steps`, `stressThirdCarriedUpTo_of_steps`,
   `smeared_carries_of_steps`). If at every rung `m ≥ j` the six smeared numbers of three
   symbols are carried from the rung `m` to the rung `m + 1` within `e m`, the two numbers with
   the stress field up to a positive factor `λ m`, with `e m ≥ 0` and the partial sums of `e`
   from `j` at most `σ`, then at every rung `m ≥ j` they are carried from the level `j` to the
   rung `m` within every `θ ≥ exp σ - 1`, the two numbers with the stress field up to the
   product of the factors `λ` over the rungs from `j` to `m - 1`.
3. THE STEPS ON THE AXIS (`StressExcessSmearedAxisSteps`,
   `stressExcessSmearedAxisCarry_of_steps`). The steps: window sizes `t j`, unbounded, with
   `(t j)¹⁵⁰⁰ ≤ β j` from a level on, errors `e j m`, factors `λ j m > 0` and bounds `σ j → 0`,
   such that at infinitely many levels `j`: `e j m ≥ 0` at `m ≥ j`, the partial sums of `e j`
   from `j` are at most `σ j`, and at every rung `m ≥ j` the six smeared numbers of the symbols
   of the cells of the axis at the times `t j - 1` and `2 t j - 1` of the level `j` are carried
   from the rung `m` to the rung `m + 1` within `e j m`, the two numbers with the stress field
   up to the factor `λ j m`. For every group with a faithful carrier and every coupling
   sequence they give `StressExcessSmearedAxisCarry`.
4. THE BUNDLE (`CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp`,
   `smearedAxisCarryBundle_of_smearedAxisStepsBundle`). The bundle of root 2489 with the steps
   of the two-point function and the steps of statement 3 gives the bundle of root 2559, so its
   end theorems hold with the steps in the place of the carries.

## The constants at the values their hypotheses force

The tolerance of the carry is `exp σ - 1`, at most one half from the level on at which
`σ j ≤ log (3 / 2)`; with `σ j → 0` it is at most one half from a level on. The factors of the
steps are free and their product is the factor of the carry. The steps are statements on two
consecutive rungs: at a pair of rungs `m`, `m + 1`, six inequalities between twelve numbers of
two fixed symbols whose supports are cells of the level `j`, `2 ^ (m - j)` cells of the rung
`m` wide.

## The controls

With every factor one, statement 1 is the statement of root 2435 and the carries of the two
numbers with the stress field are the carries with the factor one. Errors `e j m` with
partial sums that do not stay bounded give no carry: the sequence `u m = 2 ^ m` has the steps
`e m = 1` and leaves every window. The forged claim offers the carry of a pairing within the
bound `σ` of the partial sums in the place of `exp σ - 1`.

## The field it works towards

The four-point conjunct of the second premise for SU(2): the fourth member of the bundle of
the end theorem follows from statements on single steps between consecutive rungs for two
fixed symbols, in the shape of the steps of the two-point function. The steps are the
hypotheses.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D

noncomputable section

section Carries

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.ClaySpecFlatLimit4D (sum_cellCoeffR symInt)
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
  (StressExcessAtLargeRungs)
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
  (rungPairing)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStressPairing rungStressThird)
open Aperanton.ExcessOverThePairsForWeightedSumsOverCells4D
  (weighted_excess wsum2_le wsum2_ge wsum3_ge wsum3_const_mul)
open Aperanton.ExcessAtTheLargeRungsWithTheStressFieldFromTheLawsOfTheCellsOfTheRungs4D
open Aperanton.LawsOfTheCellsOfTheLargeRungsFromOneLevelAndTheCarriesOfItsCellNumbers4D
open Aperanton.LawsOfTheCellsOfTheLargeRungsFromOneLevelWithTheStressCarriesUpToAFactor4D
open Aperanton.ExcessAtTheLargeRungsFromTheSmearedNumbersOfOneLevelAndTheirCarries4D
  (PairingCarried StressPairingCarriedUpTo StressThirdCarriedUpTo)
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
  (axisSym StressExcessSmearedAxisCarry)
open Aperanton.CarryOfTheTwoPointFunctionFromOneRungStepsWithViolationsOfScaling4D
  (carry_of_steps tendsto_exp_sub_one)

/-! ## Section 1. A sequence whose steps are small up to factors -/

/-- **A SEQUENCE WHOSE STEPS ARE SMALL AGAINST ITS SIZE UP TO FACTORS.** If from an index `j` on
    `u (m + 1)` is within `e m` times the size of `c m * u m` of `c m * u m`, with `c m > 0`
    and `e m ≥ 0`, then at every later index `M` the number `u M` is within `exp (∑ e) - 1`
    times the size of `(∏ c) * u j` of `(∏ c) * u j`, the sum and the product over the indices
    from `j` to `M - 1`. -/
theorem gronwall_steps_up_to_factors {u c e : ℕ → ℝ} {j : ℕ} (hc : ∀ k, 0 < c k)
    (he : ∀ m, j ≤ m → 0 ≤ e m)
    (hstep : ∀ m, j ≤ m → |u (m + 1) - c m * u m| ≤ e m * |c m * u m|) (M : ℕ) (hM : j ≤ M) :
    |u M - (∏ k ∈ Finset.Ico j M, c k) * u j| ≤
      (Real.exp (∑ m ∈ Finset.Ico j M, e m) - 1) * |(∏ k ∈ Finset.Ico j M, c k) * u j| := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.prod_Ico_succ_top hm, Finset.sum_Ico_succ_top hm, Real.exp_add]
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∏ k ∈ Finset.Ico j m, c k := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (∑ i ∈ Finset.Ico j m, e i) := ⟨_, rfl⟩
    rw [← hC, ← hE] at ih ⊢
    have hE1 : 1 ≤ E := by
      rw [hE]
      exact Real.one_le_exp (Finset.sum_nonneg fun i hi ↦ he i (Finset.mem_Ico.mp hi).1)
    have hcm := hc m
    have hem := he m hm
    have hexp : 1 + e m ≤ Real.exp (e m) := by linarith [Real.add_one_le_exp (e m)]
    have h1 := hstep m hm
    rw [abs_mul, abs_of_pos hcm] at h1
    have e2 : |C * c m * u j| = c m * |C * u j| := by
      rw [show C * c m * u j = c m * (C * u j) by ring, abs_mul, abs_of_pos hcm]
    have e3 : |c m * u m - C * c m * u j| = c m * |u m - C * u j| := by
      rw [show c m * u m - C * c m * u j = c m * (u m - C * u j) by ring, abs_mul,
        abs_of_pos hcm]
    have h2 := abs_sub_le (u (m + 1)) (c m * u m) (C * c m * u j)
    have h3 := abs_sub_le (u m) (C * u j) 0
    rw [sub_zero, sub_zero] at h3
    rw [e3] at h2
    rw [e2]
    have hA : 0 ≤ |C * u j| := abs_nonneg _
    have t3 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hem hcm.le)
    have t4 := mul_le_mul_of_nonneg_left ih
      (mul_nonneg hcm.le (by linarith : (0 : ℝ) ≤ 1 + e m))
    have t5 := mul_le_mul_of_nonneg_left hexp
      (mul_nonneg (mul_nonneg hcm.le hA) (by linarith : (0 : ℝ) ≤ E))
    linarith [h1, h2, t3, t4, t5]

/-! ## Section 2. The carries of the smeared numbers from their steps -/

/-- A carry of a pairing within `θ` is a carry within every larger tolerance. -/
theorem pairingCarried_mono {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) {θ θ' : ℝ} {j m : ℕ}
    {x y : Sym} (hθ : θ ≤ θ') (h : PairingCarried F ℓ_conf M₁ K β_sc θ j m x y) :
    PairingCarried F ℓ_conf M₁ K β_sc θ' j m x y := by
  unfold PairingCarried at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_right hθ (abs_nonneg _))

/-- A carry of the pairing of the stress field up to a factor within `θ` is a carry within
    every larger tolerance. -/
theorem stressPairingCarriedUpTo_mono {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) {θ θ' lamS : ℝ} {j m : ℕ}
    {x : Sym} (hθ : θ ≤ θ')
    (h : StressPairingCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m x) :
    StressPairingCarriedUpTo F ℓ_conf M₁ K β_sc θ' lamS j m x := by
  unfold StressPairingCarriedUpTo at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_right hθ (abs_nonneg _))

/-- A carry of the third cumulant with the stress field up to a factor within `θ` is a carry
    within every larger tolerance. -/
theorem stressThirdCarriedUpTo_mono {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) {θ θ' lamS : ℝ} {j m : ℕ}
    {x₀ x₁ x₂ : Sym} (hθ : θ ≤ θ')
    (h : StressThirdCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m x₀ x₁ x₂) :
    StressThirdCarriedUpTo F ℓ_conf M₁ K β_sc θ' lamS j m x₀ x₁ x₂ := by
  unfold StressThirdCarriedUpTo at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_right hθ (abs_nonneg _))

/-- **THE CARRY OF A PAIRING FROM ITS STEPS.** If at every rung `m ≥ j` the pairing of two
    symbols is carried from the rung `m` to the rung `m + 1` within `e m`, with `e m ≥ 0` and
    the partial sums of `e` from `j` at most `σ`, then at every rung `m ≥ j` it is carried from
    the level `j` to the rung `m` within `exp σ - 1`. -/
theorem pairingCarried_of_steps {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) {j : ℕ} (x y : Sym)
    {e : ℕ → ℝ} {σ : ℝ} (he : ∀ m, j ≤ m → 0 ≤ e m)
    (hσ : ∀ M, ∑ m ∈ Finset.Ico j M, e m ≤ σ)
    (hstep : ∀ m, j ≤ m → PairingCarried F ℓ_conf M₁ K β_sc (e m) m (m + 1) x y)
    (m : ℕ) (hm : j ≤ m) :
    PairingCarried F ℓ_conf M₁ K β_sc (Real.exp σ - 1) j m x y := by
  unfold PairingCarried
  exact carry_of_steps (X := Unit) (S := fun k _ ↦ rungPairing F ℓ_conf M₁ K β_sc x y k)
    (W := fun _ ↦ True) he hσ (fun i hi _ _ ↦ hstep i hi) m hm () trivial

/-- **THE CARRY OF THE PAIRING OF THE STRESS FIELD FROM ITS STEPS.** With steps up to positive
    factors `λ m`, the carry from the level `j` to the rung `m` is up to the product of the
    factors over the rungs from `j` to `m - 1`. -/
theorem stressPairingCarriedUpTo_of_steps {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) {j : ℕ} (x : Sym)
    {e lam : ℕ → ℝ} {σ : ℝ} (he : ∀ m, j ≤ m → 0 ≤ e m)
    (hσ : ∀ M, ∑ m ∈ Finset.Ico j M, e m ≤ σ) (hlam : ∀ k, 0 < lam k)
    (hstep : ∀ m, j ≤ m →
      StressPairingCarriedUpTo F ℓ_conf M₁ K β_sc (e m) (lam m) m (m + 1) x)
    (m : ℕ) (hm : j ≤ m) :
    StressPairingCarriedUpTo F ℓ_conf M₁ K β_sc (Real.exp σ - 1)
      (∏ k ∈ Finset.Ico j m, lam k) j m x := by
  unfold StressPairingCarriedUpTo
  have h : |rungStressPairing F ℓ_conf M₁ K β_sc x m -
        (∏ k ∈ Finset.Ico j m, lam k ^ 2) * rungStressPairing F ℓ_conf M₁ K β_sc x j| ≤
      (Real.exp (∑ i ∈ Finset.Ico j m, e i) - 1) *
        |(∏ k ∈ Finset.Ico j m, lam k ^ 2) * rungStressPairing F ℓ_conf M₁ K β_sc x j| :=
    gronwall_steps_up_to_factors (u := fun k ↦ rungStressPairing F ℓ_conf M₁ K β_sc x k)
      (c := fun k ↦ lam k ^ 2) (e := e) (j := j) (fun k ↦ pow_pos (hlam k) 2) he
      (fun i hi ↦ hstep i hi) m hm
  rw [Finset.prod_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (Real.exp_le_exp.mpr (hσ m)) 1) (abs_nonneg _))

/-- **THE CARRY OF THE THIRD CUMULANT WITH THE STRESS FIELD FROM ITS STEPS.** With steps up to
    positive factors `λ m`, the carry from the level `j` to the rung `m` is up to the product
    of the factors over the rungs from `j` to `m - 1`. -/
theorem stressThirdCarriedUpTo_of_steps {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) {j : ℕ} (x₀ x₁ x₂ : Sym)
    {e lam : ℕ → ℝ} {σ : ℝ} (he : ∀ m, j ≤ m → 0 ≤ e m)
    (hσ : ∀ M, ∑ m ∈ Finset.Ico j M, e m ≤ σ) (hlam : ∀ k, 0 < lam k)
    (hstep : ∀ m, j ≤ m →
      StressThirdCarriedUpTo F ℓ_conf M₁ K β_sc (e m) (lam m) m (m + 1) x₀ x₁ x₂)
    (m : ℕ) (hm : j ≤ m) :
    StressThirdCarriedUpTo F ℓ_conf M₁ K β_sc (Real.exp σ - 1)
      (∏ k ∈ Finset.Ico j m, lam k) j m x₀ x₁ x₂ := by
  unfold StressThirdCarriedUpTo
  have h : |rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ m -
        (∏ k ∈ Finset.Ico j m, lam k) * rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ j| ≤
      (Real.exp (∑ i ∈ Finset.Ico j m, e i) - 1) *
        |(∏ k ∈ Finset.Ico j m, lam k) * rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ j| :=
    gronwall_steps_up_to_factors
      (u := fun k ↦ rungStressThird F ℓ_conf M₁ K β_sc x₀ x₁ x₂ k) (c := lam) (e := e)
      (j := j) hlam he (fun i hi ↦ hstep i hi) m hm
  exact h.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (Real.exp_le_exp.mpr (hσ m)) 1) (abs_nonneg _))

/-- **THE SIX CARRIES FROM THE SIX STEPS.** If at every rung `m ≥ j` the six smeared numbers of
    three symbols are carried from the rung `m` to the rung `m + 1` within `e m`, the two
    numbers with the stress field up to a positive factor `λ m`, with `e m ≥ 0` and the
    partial sums of `e` from `j` at most `σ`, then at every rung `m ≥ j` they are carried from
    the level `j` to the rung `m` within every `θ ≥ exp σ - 1`, the two numbers with the stress
    field up to one positive factor. -/
theorem smeared_carries_of_steps {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) {j : ℕ} (x₀ x₁ x₂ : Sym)
    {e lam : ℕ → ℝ} {σ θ : ℝ} (he : ∀ m, j ≤ m → 0 ≤ e m)
    (hσ : ∀ M, ∑ m ∈ Finset.Ico j M, e m ≤ σ) (hθ : Real.exp σ - 1 ≤ θ)
    (hlam : ∀ k, 0 < lam k)
    (hstep : ∀ m, j ≤ m →
      PairingCarried F ℓ_conf M₁ K β_sc (e m) m (m + 1) x₀ x₀ ∧
      PairingCarried F ℓ_conf M₁ K β_sc (e m) m (m + 1) x₁ x₁ ∧
      PairingCarried F ℓ_conf M₁ K β_sc (e m) m (m + 1) x₀ x₁ ∧
      PairingCarried F ℓ_conf M₁ K β_sc (e m) m (m + 1) x₁ x₀ ∧
      StressPairingCarriedUpTo F ℓ_conf M₁ K β_sc (e m) (lam m) m (m + 1) x₂ ∧
      StressThirdCarriedUpTo F ℓ_conf M₁ K β_sc (e m) (lam m) m (m + 1) x₀ x₁ x₂)
    (m : ℕ) (hm : j ≤ m) :
    ∃ lamS : ℝ, 0 < lamS ∧
      PairingCarried F ℓ_conf M₁ K β_sc θ j m x₀ x₀ ∧
      PairingCarried F ℓ_conf M₁ K β_sc θ j m x₁ x₁ ∧
      PairingCarried F ℓ_conf M₁ K β_sc θ j m x₀ x₁ ∧
      PairingCarried F ℓ_conf M₁ K β_sc θ j m x₁ x₀ ∧
      StressPairingCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m x₂ ∧
      StressThirdCarriedUpTo F ℓ_conf M₁ K β_sc θ lamS j m x₀ x₁ x₂ :=
  ⟨∏ k ∈ Finset.Ico j m, lam k, Finset.prod_pos fun k _ ↦ hlam k,
    pairingCarried_mono F ℓ_conf M₁ K β_sc hθ (pairingCarried_of_steps F ℓ_conf M₁ K β_sc
      x₀ x₀ he hσ (fun i hi ↦ (hstep i hi).1) m hm),
    pairingCarried_mono F ℓ_conf M₁ K β_sc hθ (pairingCarried_of_steps F ℓ_conf M₁ K β_sc
      x₁ x₁ he hσ (fun i hi ↦ (hstep i hi).2.1) m hm),
    pairingCarried_mono F ℓ_conf M₁ K β_sc hθ (pairingCarried_of_steps F ℓ_conf M₁ K β_sc
      x₀ x₁ he hσ (fun i hi ↦ (hstep i hi).2.2.1) m hm),
    pairingCarried_mono F ℓ_conf M₁ K β_sc hθ (pairingCarried_of_steps F ℓ_conf M₁ K β_sc
      x₁ x₀ he hσ (fun i hi ↦ (hstep i hi).2.2.2.1) m hm),
    stressPairingCarriedUpTo_mono F ℓ_conf M₁ K β_sc hθ
      (stressPairingCarriedUpTo_of_steps F ℓ_conf M₁ K β_sc x₂ he hσ hlam
        (fun i hi ↦ (hstep i hi).2.2.2.2.1) m hm),
    stressThirdCarriedUpTo_mono F ℓ_conf M₁ K β_sc hθ
      (stressThirdCarriedUpTo_of_steps F ℓ_conf M₁ K β_sc x₀ x₁ x₂ he hσ hlam
        (fun i hi ↦ (hstep i hi).2.2.2.2.2) m hm)⟩

/-! ## Section 3. The steps on the axis -/

/-- **THE STEPS OF THE SMEARED NUMBERS OF THE STRESS EXCESS ON THE AXIS.** There are window
    sizes `t j`, unbounded, with `(t j)¹⁵⁰⁰ ≤ β j` from a level on, errors `e j m`, factors
    `λ j m` and bounds `σ j → 0`, such that at infinitely many levels `j`: `e j m ≥ 0` at
    `m ≥ j`, the partial sums of `e j` from `j` are at most `σ j`, the factors are positive,
    and at every rung `m ≥ j`, for the symbols of the cells of the axis at the times `t j - 1`
    and `2 t j - 1` of the level `j`, the pairing of the smeared cube fields (at its four
    arrangements) is carried from the rung `m` to the rung `m + 1` within `e j m`, and the
    pairing of the smeared stress field and the third cumulant with it are carried within
    `e j m` up to the factor `λ j m`. -/
def StressExcessSmearedAxisSteps {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  ∃ (t : ℕ → ℕ) (e lam : ℕ → ℕ → ℝ) (σ : ℕ → ℝ), Tendsto t atTop atTop ∧
    (∀ᶠ j in atTop, (t j : ℝ) ^ 1500 ≤ β_sc j) ∧ Tendsto σ atTop (𝓝 0) ∧
    ∃ᶠ j in atTop, (∀ m, j ≤ m → 0 ≤ e j m) ∧
      (∀ M, ∑ m ∈ Finset.Ico j M, e j m ≤ σ j) ∧ (∀ k, 0 < lam j k) ∧
      ∀ m, j ≤ m →
        PairingCarried F ℓ_conf M₁ K β_sc (e j m) m (m + 1)
          (axisSym hℓ M₁ j ((t j : ℤ) - 1)) (axisSym hℓ M₁ j ((t j : ℤ) - 1)) ∧
        PairingCarried F ℓ_conf M₁ K β_sc (e j m) m (m + 1)
          (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1)) (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1)) ∧
        PairingCarried F ℓ_conf M₁ K β_sc (e j m) m (m + 1)
          (axisSym hℓ M₁ j ((t j : ℤ) - 1)) (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1)) ∧
        PairingCarried F ℓ_conf M₁ K β_sc (e j m) m (m + 1)
          (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1)) (axisSym hℓ M₁ j ((t j : ℤ) - 1)) ∧
        StressPairingCarriedUpTo F ℓ_conf M₁ K β_sc (e j m) (lam j m) m (m + 1)
          (axisSym hℓ M₁ j ((t j : ℤ) - 1)) ∧
        StressThirdCarriedUpTo F ℓ_conf M₁ K β_sc (e j m) (lam j m) m (m + 1)
          (axisSym hℓ M₁ j ((t j : ℤ) - 1)) (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1))
          (axisSym hℓ M₁ j ((t j : ℤ) - 1))

/-- **THE STEPS ON THE AXIS GIVE THE CARRIES ON THE AXIS.** For every group with a faithful
    carrier and every coupling sequence, the steps of the smeared numbers of the stress excess
    on the axis give the carries of root 2559. -/
theorem stressExcessSmearedAxisCarry_of_steps {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (h : StressExcessSmearedAxisSteps F hℓ M₁ K β_sc) :
    StressExcessSmearedAxisCarry F hℓ M₁ K β_sc := by
  obtain ⟨t, e, lam, σ, httop, hβt, hσ0, hfreq⟩ := h
  have hsmall : ∀ᶠ j in atTop, Real.exp (σ j) - 1 ≤ 1 / 2 := by
    filter_upwards [(tendsto_order.1 (tendsto_exp_sub_one hσ0)).2 (1 / 2) (by norm_num)]
      with j hj using hj.le
  unfold StressExcessSmearedAxisCarry
  refine ⟨t, httop, hβt, (hfreq.and_eventually hsmall).mono fun j hj ↦ ?_⟩
  obtain ⟨⟨he, hsum, hlam, hstep⟩, hθ⟩ := hj
  filter_upwards [eventually_ge_atTop j] with m hm
  exact smeared_carries_of_steps F ℓ_conf M₁ K β_sc
    (axisSym hℓ M₁ j ((t j : ℤ) - 1)) (axisSym hℓ M₁ j (2 * (t j : ℤ) - 1))
    (axisSym hℓ M₁ j ((t j : ℤ) - 1)) he hsum hθ hlam hstep m hm

end Carries

section Bundle

open Filter Topology Function MeasureTheory ProbabilityTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.RegionConditionalExpectation4D Aperanton.FineFibreGaussianShift4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.SelfCalibratingTiltedBoxChessboardForConditionalExponentialMoments4D
open Aperanton.ExcessConditionalVarianceBoundsTheCentredConditionalMeanOfABox4D
open Aperanton.MomentClauseOfTheAnnulusMeanFromTheExcessConditionalVarianceOfOneBox4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (TwoPointCarry)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (CoverTwoAndFourPointCarryLayer2AHyp FourPointCarry
    su2_coverSpanningCutSetLayer2AHyp_of_two_carries_twoLoop)
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
  (FreeBaseTowerClassLayer3BAtScheduleLimitHyp)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.CompleteTheoryFromTheSpanningCutSetStatementWithItsGreatestGap4D
  (complete_of_cold_schedule_and_spanning_cut_set)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq su2_carrier_cR simpleLieDim_su2)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (CoverTwoPointCarryLayer2AHyp su2_coverSpanningCutSetLayer2AHyp_of_carry_twoLoop)
open Aperanton.SplitOfTheExcessVarianceOfABoxAtAReferenceOutsideFieldWithItsCasimirTerm4D
  (momentClause_of_split)
open Aperanton.FourPointClauseFromTheThirdCumulantExcessOfAReflectedPairAtTheLargeRungs4D
  (rungPairing)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (rungStressPairing rungStressThird exists_fourPointClause_of_stress_limits)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (StressThreePointLimits CoverSplitVarianceCarryAndStressLimitsLayer2AHyp)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (TwoPointStepsBeyondReach)
open Aperanton.EndTheoremsOfSU2WithTheStepsOfItsTwoPointFunctionBeyondTheReachOfItsLaw4D
  (CoverSplitVarianceStepsAndStressLimitsLayer2AHyp
    su2_complete_of_cold_schedule_split_steps_and_stress_limits)
open Aperanton.LimitsOfTheReflectedPairingsOfTheSmearedCubeFieldsOfSU2FromItsTwoPointSteps4D
  (StressTwoLimitsAtSmallSupports
    su2_stressThreePointLimits_of_steps_and_small_supports_twoLoop)
open Aperanton.AnnulusMomentBoundsInThePlaceOfTheExponentialMomentClauseOfTheSecondPremise4D
  (CoverAnnulusOrdersLayer2AHyp)
open Aperanton.CompleteTheoryFromAnnulusMomentBoundsInThePlaceOfTheExponentialMomentClause4D
  (complete_of_cold_schedule_and_annulus_orders)
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (su2_two_point_clause_of_carry one_loop_relation_twoLoop)
open Aperanton.FourPointClauseOfSU2FromTheCarryOfItsFourPointFunctionBeyondTheLatticeScale4D
  (su2_hUrs_of_carry)
open Aperanton.SecondPremiseOfSU2FromTheSplitVarianceTheTwoPointCarryAndTheStressLimits4D
  (fourPointConjunct_of_stressThreePointLimits)
open Aperanton.CarryOfTheTwoPointFunctionOfSU2FromItsStepsBeyondTheReachOfItsLaw4D
  (su2_twoPointCarry_of_steps_beyond_reach_twoLoop)
open Aperanton.StressFieldAsTheThirdFunctionOfAReflectedPairAndTheStressCubeOfSU2OnTheAxis4D
  (exists_fourPointClause_of_stress_excess)
open scoped Real

open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
open Aperanton.ExcessAtTheLargeRungsOfSU2FromTheCarriesOfTheSmearedNumbersOnTheAxis4D
  (CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp)

/-! ## Section 4. The bundle with the steps -/

/-- The bundle with the moment bounds of the annulus mean, the midpoint clause, the steps of the
two-point function and the steps of the smeared numbers of the stress excess on the axis,
`StressExcessSmearedAxisSteps`. -/
def CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ) : Prop :=
  CoverAnnulusOrdersWithLayer2AHyp F_sc ℓ_conf M₁ K β_sc
    (TwoPointStepsBeyondReach F_sc ℓ_conf M₁ K β_sc)
    (StressExcessSmearedAxisSteps F_sc hℓ M₁ K β_sc)

/-- THE BUNDLE WITH THE CARRIES OF THE SMEARED NUMBERS FROM THE BUNDLE WITH THEIR STEPS, for
every group with a faithful carrier and every coupling sequence. -/
theorem smearedAxisCarryBundle_of_smearedAxisStepsBundle
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (h : CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp F_sc hℓ M₁ K β_sc) :
    CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp F_sc hℓ M₁ K β_sc := by
  unfold CoverAnnulusOrdersStepsAndStressSmearedAxisStepsLayer2AHyp at h
  unfold CoverAnnulusOrdersStepsAndStressSmearedAxisCarryLayer2AHyp
  exact coverAnnulusOrdersWith_mono h id
    (stressExcessSmearedAxisCarry_of_steps F_sc hℓ M₁ K β_sc)

end Bundle

end

end Aperanton.CarriesOfTheSmearedNumbersOnTheAxisFromTheirStepsOverSingleRungs4D
