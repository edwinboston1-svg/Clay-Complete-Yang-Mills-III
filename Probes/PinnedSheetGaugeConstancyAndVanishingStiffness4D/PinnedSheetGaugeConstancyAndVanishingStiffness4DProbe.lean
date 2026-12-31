import Aperanton.PinnedSheetGaugeConstancyAndVanishingStiffness4D

/-! Known answers of `PinnedSheetGaugeConstancyAndVanishingStiffness4D` (the desk note
`unify/pbvs/KITCHEN_AND_REAL_DOUBLING_2026-12-06.md`, section 9). -/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D
open Aperanton.SU2PinnedCharacterPositivityAndCasimirStiffness4D
open Aperanton.PinnedSheetGaugeConstancyAndVanishingStiffness4D

/-- K1: under the hypotheses of root 823's inequality, its left side is `0` and its right side
    is `2 * 0`. -/
example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (h2n : 2 ≤ n)
    (hN1 : 2 ≤ N 1) (β β_pin : ℝ) {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) :
    (1 - pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N su2NegOne /
        pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1 = 0) ∧
    2 * su2PinnedStiffness4D β β_pin N hunit = 0 := by
  have h3 : 3 ≤ N 0 := by omega
  exact ⟨su2_pinned_centre_twist_deficit_eq_zero h3 hN1 β β_pin,
    by rw [su2PinnedStiffness4D_eq_zero h3 hN1 β β_pin hunit, mul_zero]⟩

/-- K2: the mean current at a quarter turn is zero. -/
example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN0 : 3 ≤ N 0) (hN1 : 2 ≤ N 1) (β β_pin : ℝ)
    {n₁ n₂ n₃ : ℝ} (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1) :
    su2PinnedMeanCurrent4D β β_pin N hunit (Real.pi / 2) = 0 :=
  su2PinnedMeanCurrent4D_eq_zero hN0 hN1 β β_pin hunit (Real.pi / 2)

/-- K3: the two-sheet partition function at any two pinned elements is its value at two other
    ones. -/
example {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN0 : 3 ≤ N 0) (hN1 : 2 ≤ N 1) (β β_pin : ℝ)
    (g₁ g₂ k₁ k₂ : SU2Group) :
    twoPinPartition4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N g₁ g₂ =
      twoPinPartition4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N k₁ k₂ := by
  rw [twoPinPartition4D_eq_one_one SU2Group hN0 hN1 (continuous_charPlaq SU2Group su2FundRep)
      (charPlaq_conj SU2Group su2FundRep) β β_pin g₁ g₂,
    twoPinPartition4D_eq_one_one SU2Group hN0 hN1 (continuous_charPlaq SU2Group su2FundRep)
      (charPlaq_conj SU2Group su2FundRep) β β_pin k₁ k₂]

/-- K4: the side condition is needed in `ZMod 2`: there `1 = -1`, and the two sheets are one. -/
example : (1 : ZMod 2) = -1 := by decide

/-- K5: `1 ≠ -1` in `ZMod 4`. -/
example : (1 : ZMod 4) ≠ -1 := zmod_one_ne_neg_one (by norm_num)
