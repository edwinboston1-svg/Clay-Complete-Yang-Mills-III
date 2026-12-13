/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AnnulusMeanSecondMomentBound4D

/-!
# The second moment of the annulus mean is a weighted average of the conditional variances
  (`Aperanton.AnnulusMeanSecondMomentAverage4D`)

Staked before the first compile in
`DOCS/III-UNB-HOFFB-GRANULAR-WINDOW-STEP-AND-FLUX-EQUIVALENCE-4D-PREREGISTRATION.md`, section 17
(commit `81c6a06699`), rows `A1` and `A2`.

Write `v r = E (ballCondExpect r (ψ z) - fieldMean ψ) ^ 2`, the second moment, under Wilson's
measure, of the conditional expectation of `ψ z` over the ball of radius `r`, centred.

## What this file proves

- `annulusAverageWeights_sum_eq_one`: for `1 ≤ R` the weights `(2 * i + 1) / R ^ 2`, `i < R`,
  sum to one.
- `A1` (`ymExpect4D_sq_annulusCondCentred_eq_average`): for `1 ≤ R`,
  `E (annulusCondCentred R ψ z) ^ 2 = ∑ i : Fin R, ((2 * i + 1) / R ^ 2) * v (R + i)`.
- `A2` (`ymExpect4D_sq_annulusCondCentred_ge`): for `1 ≤ R`,
  `v (R + (R - 1)) ≤ E (annulusCondCentred R ψ z) ^ 2`.

With `Y3` of `Aperanton.AnnulusMeanSecondMomentBound4D` this reads
`v (2 * R - 1) ≤ E (annulusCondCentred R ψ z) ^ 2 ≤ v R`.

## What this file does not prove

No decay of `v` in the radius is proved here: `A1` and `A2` are an identity and a comparison.
The moment hypothesis `hmgf` asks an exponential moment of `R ^ 4 * |annulusCondCentred R ψ 0|`;
nothing of that kind is proved here. `ColdPairSpanningCutSetMGFHyp` and
`CubeChartMGFIdentityHyp` are not proved.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.AnnulusMeanSecondMomentAverage4D

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallIncrementOrthogonality4D
open Aperanton.AnnulusMeanIncrementDecomposition4D
open Aperanton.AnnulusMeanSecondMomentBound4D

noncomputable section

/-! ## Section 0. Two finite sums of real numbers -/

/-- The first `n` odd numbers sum to `n ^ 2`. -/
private lemma sum_odd (n : ℕ) : ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Summation by parts with the weights `(i + 1) ^ 2`. -/
private lemma sum_sq_mul_diff (e : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 2 * (e i - e (i + 1)) =
      ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) * e i - (n : ℝ) ^ 2 * e n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **`annulusAverageWeights_sum_eq_one`.** The weights of `A1` sum to one. -/
theorem annulusAverageWeights_sum_eq_one {R : ℕ} (hR : 1 ≤ R) :
    ∑ i : Fin R, (2 * ((i : ℕ) : ℝ) + 1) / (R : ℝ) ^ 2 = 1 := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hR2 : (R : ℝ) ^ 2 ≠ 0 := (pow_pos hRpos 2).ne'
  have hL : ∑ i : Fin R, (2 * ((i : ℕ) : ℝ) + 1) / (R : ℝ) ^ 2 =
      ∑ i ∈ Finset.range R, (2 * (i : ℝ) + 1) / (R : ℝ) ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (2 * (i : ℝ) + 1) / (R : ℝ) ^ 2) R
  rw [hL, ← Finset.sum_div, sum_odd R, div_self hR2]

/-- An outer term plus the weighted increments of a sequence is the weighted average of the
    sequence with the weights `(2 * i + 1) / R ^ 2`. -/
private lemma outer_add_weighted_eq_average (e q : ℕ → ℝ) (R : ℕ) (hR : 1 ≤ R)
    (hstep : ∀ i, e i = e (i + 1) + q i) :
    e R + ∑ i : Fin R, ((((i : ℕ) : ℝ) + 1) / (R : ℝ)) ^ 2 * q i =
      ∑ i : Fin R, (2 * ((i : ℕ) : ℝ) + 1) / (R : ℝ) ^ 2 * e i := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hR2 : (R : ℝ) ^ 2 ≠ 0 := (pow_pos hRpos 2).ne'
  have hqi : ∀ i, q i = e i - e (i + 1) := fun i ↦ by linarith [hstep i]
  have hL : ∑ i : Fin R, ((((i : ℕ) : ℝ) + 1) / (R : ℝ)) ^ 2 * q i =
      ∑ i ∈ Finset.range R, (((i : ℝ) + 1) / (R : ℝ)) ^ 2 * q i :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (((i : ℝ) + 1) / (R : ℝ)) ^ 2 * q i) R
  have hRr : ∑ i : Fin R, (2 * ((i : ℕ) : ℝ) + 1) / (R : ℝ) ^ 2 * e i =
      ∑ i ∈ Finset.range R, (2 * (i : ℝ) + 1) / (R : ℝ) ^ 2 * e i :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (2 * (i : ℝ) + 1) / (R : ℝ) ^ 2 * e i) R
  have h1 : ∑ i ∈ Finset.range R, (((i : ℝ) + 1) / (R : ℝ)) ^ 2 * q i =
      1 / (R : ℝ) ^ 2 * ∑ i ∈ Finset.range R, ((i : ℝ) + 1) ^ 2 * (e i - e (i + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hqi i, div_pow]
    ring
  have h2 : ∑ i ∈ Finset.range R, (2 * (i : ℝ) + 1) / (R : ℝ) ^ 2 * e i =
      1 / (R : ℝ) ^ 2 * ∑ i ∈ Finset.range R, (2 * (i : ℝ) + 1) * e i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hcancel : 1 / (R : ℝ) ^ 2 * ((R : ℝ) ^ 2 * e R) = e R := by
    rw [one_div, ← mul_assoc, inv_mul_cancel₀ hR2, one_mul]
  rw [hL, hRr, h1, h2, sum_sq_mul_diff e R, mul_sub, hcancel]
  ring

/-- A weighted average, with the weights `(2 * i + 1) / R ^ 2`, of a nonincreasing sequence is at
    least its last term. -/
private lemma average_ge_last (e : ℕ → ℝ) (R : ℕ) (hR : 1 ≤ R)
    (hanti : ∀ i, e (i + 1) ≤ e i) :
    e (R - 1) ≤ ∑ i : Fin R, (2 * ((i : ℕ) : ℝ) + 1) / (R : ℝ) ^ 2 * e i := by
  have hmono : Antitone e := antitone_nat_of_succ_le hanti
  calc e (R - 1)
      = (∑ i : Fin R, (2 * ((i : ℕ) : ℝ) + 1) / (R : ℝ) ^ 2) * e (R - 1) := by
        rw [annulusAverageWeights_sum_eq_one hR, one_mul]
    _ = ∑ i : Fin R, (2 * ((i : ℕ) : ℝ) + 1) / (R : ℝ) ^ 2 * e (R - 1) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ i : Fin R, (2 * ((i : ℕ) : ℝ) + 1) / (R : ℝ) ^ 2 * e i := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hmono (Nat.le_sub_one_of_lt i.isLt)

/-! ## Section 1 (`A1`, `A2`). The annulus mean -/

/-- **`A1` (`ymExpect4D_sq_annulusCondCentred_eq_average`).** Under Wilson's measure the second
    moment of the annulus mean is the weighted average, with the weights `(2 * i + 1) / R ^ 2`,
    of the second moments of the centred conditional expectations over the balls of radius
    `R + i`. -/
theorem ymExpect4D_sq_annulusCondCentred_eq_average
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) :
    ymExpect4D G s β (cube4 M) (fun U ↦ annulusCondCentred G s β M R ψ z U ^ 2) =
      ∑ i : Fin R, (2 * ((i : ℕ) : ℝ) + 1) / (R : ℝ) ^ 2 *
        ymExpect4D G s β (cube4 M)
          (fun U ↦ (ballCondExpect G s β M (R + i) z (ψ z) U -
            fieldMean s β (cube4 M) ψ) ^ 2) := by
  rw [ymExpect4D_sq_annulusCondCentred G hs β hR z hψ]
  exact outer_add_weighted_eq_average
    (fun k ↦ ymExpect4D G s β (cube4 M)
      (fun U ↦ (ballCondExpect G s β M (R + k) z (ψ z) U - fieldMean s β (cube4 M) ψ) ^ 2))
    (fun k ↦ ymExpect4D G s β (cube4 M)
      (fun U ↦ (ballCondExpect G s β M (R + k) z (ψ z) U -
        ballCondExpect G s β M (R + (k + 1)) z (ψ z) U) ^ 2))
    R hR
    (fun k ↦ ymExpect4D_sq_ballCondExpect_sub_const G hs β (r := R + k) (R := R + (k + 1))
      (by omega) z hψ (fieldMean s β (cube4 M) ψ))

/-- **`A2` (`ymExpect4D_sq_annulusCondCentred_ge`).** The second moment of the annulus mean is at
    least the second moment of the centred conditional expectation over the ball of radius
    `R + (R - 1)`. -/
theorem ymExpect4D_sq_annulusCondCentred_ge
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR : 1 ≤ R)
    {ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ} (z : Site4D (cube4 M))
    (hψ : Continuous (ψ z)) :
    ymExpect4D G s β (cube4 M)
        (fun U ↦ (ballCondExpect G s β M (R + (R - 1)) z (ψ z) U -
          fieldMean s β (cube4 M) ψ) ^ 2) ≤
      ymExpect4D G s β (cube4 M) (fun U ↦ annulusCondCentred G s β M R ψ z U ^ 2) := by
  rw [ymExpect4D_sq_annulusCondCentred_eq_average G hs β hR z hψ]
  exact average_ge_last
    (fun k ↦ ymExpect4D G s β (cube4 M)
      (fun U ↦ (ballCondExpect G s β M (R + k) z (ψ z) U - fieldMean s β (cube4 M) ψ) ^ 2))
    R hR
    (fun k ↦ ymExpect4D_sq_ballCondExpect_sub_const_anti G hs β (r := R + k)
      (R := R + (k + 1)) (by omega) z hψ (fieldMean s β (cube4 M) ψ))

end

end Aperanton.AnnulusMeanSecondMomentAverage4D
