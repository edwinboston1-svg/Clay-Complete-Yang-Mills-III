/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HardCoreGasOfBlockActivitiesAndTheConnectedExpansionOfTheGaussianBlocks4D

/-!
# The comparison of a system with its double, from the connected coefficients

Namespace `Aperanton.ComparisonOfASystemWithItsDoubleFromTheConnectedCoefficients4D`.

`ζh` and `ζf` are functions of the sets of blocks of two finite types, `π` maps the blocks of
the second type to those of the first, and `G` is a family of sets of the second type whose
connected coefficients are those of their images: `conn ζf Y = conn ζh (Y.image π)` for `Y` in
`G`. If every set of the first type with a nonzero connected coefficient and fewer than `n₀`
blocks is the image of exactly two sets of `G`, and every set of the second type outside `G`
with a nonzero connected coefficient has at least `n₀` blocks, then
`log (ζf univ) - 2 log (ζh univ)` is a sum of connected coefficients of sets of at least `n₀`
blocks, and it is bounded by the sums of these through one block.

## The statements
* `sum_le_sum_through_blocks`, `sum_abs_card_ge_le`: a sum over nonempty sets is at most the
  sum over the blocks of the sums over the sets through the block; so the sum of `|Φ|` over the
  sets of at least `n₀ ≥ 1` blocks is at most the number of blocks times a bound of the sums
  through one block.
* `log_sub_two_mul_log_eq`: with the coefficients carried on `G`,
  `log (ζf univ) - 2 log (ζh univ)` is the sum of `conn ζf` over the sets outside `G` plus the
  sum over the sets `X` of the first type of `(n X - 2) conn ζh X`, `n X` the number of sets of
  `G` with image `X`.
* `abs_log_sub_two_mul_log_le`: the bound
  `|log (ζf univ) - 2 log (ζh univ)| ≤ |Vf| εf + 2 |Vh| εh`.
-/

set_option autoImplicit false

namespace Aperanton.ComparisonOfASystemWithItsDoubleFromTheConnectedCoefficients4D

open scoped BigOperators
open Aperanton.MoebiusCoefficientsOfFunctionsOfSetsAndTheirDomination4D
open Aperanton.ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D

noncomputable section

/-! ## Section 1. Sums over sets and sums through one block -/

section Pinned

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A sum of nonnegative terms over a family of nonempty sets is at most the sum, over the
    blocks, of the sums over the sets of the family through the block. -/
theorem sum_le_sum_through_blocks (F : Finset (Finset V)) (f : Finset V → ℝ)
    (hf : ∀ Y, 0 ≤ f Y) (hne : ∀ Y ∈ F, Y.Nonempty) :
    ∑ Y ∈ F, f Y ≤ ∑ b : V, ∑ Y ∈ F.filter (fun Y ↦ b ∈ Y), f Y := by
  have e : ∑ b : V, ∑ Y ∈ F.filter (fun Y ↦ b ∈ Y), f Y =
      ∑ Y ∈ F, ∑ b : V, if b ∈ Y then f Y else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_filter _ _
  rw [e]
  refine Finset.sum_le_sum fun Y hY ↦ ?_
  obtain ⟨b₀, hb₀⟩ := hne Y hY
  have h1 : (if b₀ ∈ Y then f Y else 0) ≤ ∑ b : V, if b ∈ Y then f Y else 0 :=
    Finset.single_le_sum (f := fun b : V ↦ if b ∈ Y then f Y else 0)
      (fun b _ ↦ by
        change 0 ≤ if b ∈ Y then f Y else 0
        split_ifs
        · exact hf Y
        · exact le_refl 0) (Finset.mem_univ b₀)
  rw [ite_eq_left hb₀] at h1
  exact h1

/-- **The sets of at least `n₀` blocks, from the sums through one block.** If `n₀ ≥ 1` and the
    sum of `|Φ|` over the sets of at least `n₀` blocks through a block is at most `ε` for every
    block, the sum of `|Φ|` over all the sets of at least `n₀` blocks is at most the number of
    the blocks times `ε`. -/
theorem sum_abs_card_ge_le (Φ : Finset V → ℝ) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {ε : ℝ}
    (h : ∀ b : V, ∑ Y ∈ (Finset.univ : Finset (Finset V)).filter
      (fun Y ↦ b ∈ Y ∧ n₀ ≤ Y.card), |Φ Y| ≤ ε) :
    ∑ Y ∈ (Finset.univ : Finset (Finset V)).filter (fun Y ↦ n₀ ≤ Y.card), |Φ Y| ≤
      (Fintype.card V : ℝ) * ε := by
  have hne : ∀ Y ∈ (Finset.univ : Finset (Finset V)).filter (fun Y ↦ n₀ ≤ Y.card),
      Y.Nonempty := fun Y hY ↦
    Finset.card_pos.mp (lt_of_lt_of_le (by omega) (Finset.mem_filter.mp hY).2)
  have h1 := sum_le_sum_through_blocks _ (fun Y ↦ |Φ Y|) (fun Y ↦ abs_nonneg _) hne
  have h2 : ∀ b : V, ∑ Y ∈ ((Finset.univ : Finset (Finset V)).filter
        (fun Y ↦ n₀ ≤ Y.card)).filter (fun Y ↦ b ∈ Y), |Φ Y| ≤ ε := by
    intro b
    have e : ((Finset.univ : Finset (Finset V)).filter (fun Y ↦ n₀ ≤ Y.card)).filter
        (fun Y ↦ b ∈ Y) = (Finset.univ : Finset (Finset V)).filter
          (fun Y ↦ b ∈ Y ∧ n₀ ≤ Y.card) := by
      ext Y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [e]
    exact h b
  calc ∑ Y ∈ (Finset.univ : Finset (Finset V)).filter (fun Y ↦ n₀ ≤ Y.card), |Φ Y|
      ≤ ∑ b : V, ∑ Y ∈ ((Finset.univ : Finset (Finset V)).filter
          (fun Y ↦ n₀ ≤ Y.card)).filter (fun Y ↦ b ∈ Y), |Φ Y| := h1
    _ ≤ ∑ _b : V, ε := Finset.sum_le_sum fun b _ ↦ h2 b
    _ = (Fintype.card V : ℝ) * ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Pinned

/-! ## Section 2. A system and its double -/

section Double

variable {Vh Vf : Type*} [Fintype Vh] [DecidableEq Vh] [Fintype Vf] [DecidableEq Vf]

/-- **The difference of the logarithms as a sum of connected coefficients.** If the connected
    coefficient of every set `Y` of `G` is that of its image, then
    `log (ζf univ) - 2 log (ζh univ)` is the sum of the connected coefficients of `ζf` over the
    sets outside `G`, plus the sum over the sets `X` of `(n X - 2) conn ζh X`, with `n X` the
    number of the sets of `G` with image `X`. -/
theorem log_sub_two_mul_log_eq (ζh : Finset Vh → ℝ) (ζf : Finset Vf → ℝ) (π : Vf → Vh)
    (G : Finset (Finset Vf)) (hcarry : ∀ Y ∈ G, conn ζf Y = conn ζh (Y.image π)) :
    Real.log (ζf Finset.univ) - 2 * Real.log (ζh Finset.univ) =
      ∑ Y ∈ Finset.univ \ G, conn ζf Y +
        ∑ X : Finset Vh,
          (((G.filter (fun Y ↦ Y.image π = X)).card : ℝ) - 2) * conn ζh X := by
  have h1 : Real.log (ζf Finset.univ) = ∑ Y : Finset Vf, conn ζf Y := by
    rw [← sum_conn_powerset ζf Finset.univ, Finset.powerset_univ]
  have h2 : Real.log (ζh Finset.univ) = ∑ X : Finset Vh, conn ζh X := by
    rw [← sum_conn_powerset ζh Finset.univ, Finset.powerset_univ]
  have h3 : ∑ Y : Finset Vf, conn ζf Y = ∑ Y ∈ Finset.univ \ G, conn ζf Y + ∑ Y ∈ G, conn ζf Y :=
    (Finset.sum_sdiff (Finset.subset_univ G)).symm
  have hfib := Finset.sum_fiberwise_of_maps_to (s := G)
    (t := (Finset.univ : Finset (Finset Vh))) (g := fun Y : Finset Vf ↦ Y.image π)
    (fun Y _ ↦ Finset.mem_univ _) (fun Y ↦ conn ζh (Y.image π))
  have h4 : ∑ Y ∈ G, conn ζf Y =
      ∑ X : Finset Vh, ((G.filter (fun Y ↦ Y.image π = X)).card : ℝ) * conn ζh X := by
    rw [Finset.sum_congr rfl hcarry, ← hfib]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    have e : ∑ Y ∈ G.filter (fun Y ↦ Y.image π = X), conn ζh (Y.image π) =
        ∑ _Y ∈ G.filter (fun Y ↦ Y.image π = X), conn ζh X :=
      Finset.sum_congr rfl fun Y hY ↦ by rw [(Finset.mem_filter.mp hY).2]
    rw [e, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2, h3, h4, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun X _ ↦ by ring

/-- **THE COMPARISON OF A SYSTEM WITH ITS DOUBLE.** Let the connected coefficient of every set
    of `G` be that of its image under `π`; let every set `X` of the first type have
    `conn ζh X = 0`, or exactly two sets of `G` with image `X`, or at least `n₀` blocks and at
    most two sets of `G` with image `X`; let every set outside `G` have `conn ζf = 0` or at
    least `n₀` blocks, `n₀ ≥ 1`; and let the sums of `|conn ζh|` and of `|conn ζf|` over the
    sets of at least `n₀` blocks through one block be at most `εh` and `εf`. Then
    `|log (ζf univ) - 2 log (ζh univ)| ≤ |Vf| εf + 2 |Vh| εh`. -/
theorem abs_log_sub_two_mul_log_le (ζh : Finset Vh → ℝ) (ζf : Finset Vf → ℝ) (π : Vf → Vh)
    (G : Finset (Finset Vf)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {εh εf : ℝ}
    (hcarry : ∀ Y ∈ G, conn ζf Y = conn ζh (Y.image π))
    (hcount : ∀ X : Finset Vh, conn ζh X = 0 ∨
      (G.filter (fun Y ↦ Y.image π = X)).card = 2 ∨
      (n₀ ≤ X.card ∧ (G.filter (fun Y ↦ Y.image π = X)).card ≤ 2))
    (hrest : ∀ Y : Finset Vf, Y ∉ G → conn ζf Y = 0 ∨ n₀ ≤ Y.card)
    (hh : ∀ b : Vh, ∑ X ∈ (Finset.univ : Finset (Finset Vh)).filter
      (fun X ↦ b ∈ X ∧ n₀ ≤ X.card), |conn ζh X| ≤ εh)
    (hf : ∀ b : Vf, ∑ Y ∈ (Finset.univ : Finset (Finset Vf)).filter
      (fun Y ↦ b ∈ Y ∧ n₀ ≤ Y.card), |conn ζf Y| ≤ εf) :
    |Real.log (ζf Finset.univ) - 2 * Real.log (ζh Finset.univ)| ≤
      (Fintype.card Vf : ℝ) * εf + 2 * ((Fintype.card Vh : ℝ) * εh) := by
  rw [log_sub_two_mul_log_eq ζh ζf π G hcarry]
  have hF := sum_abs_card_ge_le (conn ζf) hn₀ hf
  have hH := sum_abs_card_ge_le (conn ζh) hn₀ hh
  -- the sets outside `G`
  have hA : |∑ Y ∈ Finset.univ \ G, conn ζf Y| ≤ (Fintype.card Vf : ℝ) * εf := by
    have h1 : ∀ Y ∈ Finset.univ \ G, |conn ζf Y| ≤ if n₀ ≤ Y.card then |conn ζf Y| else 0 := by
      intro Y hY
      have hYG : Y ∉ G := (Finset.mem_sdiff.mp hY).2
      rcases hrest Y hYG with h0 | hn
      · rw [h0, abs_zero]
        split_ifs <;> exact le_refl 0
      · rw [ite_eq_left hn]
    calc |∑ Y ∈ Finset.univ \ G, conn ζf Y|
        ≤ ∑ Y ∈ Finset.univ \ G, |conn ζf Y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ Y ∈ Finset.univ \ G, if n₀ ≤ Y.card then |conn ζf Y| else 0 :=
          Finset.sum_le_sum h1
      _ ≤ ∑ Y : Finset Vf, if n₀ ≤ Y.card then |conn ζf Y| else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun Y _ _ ↦ by
            split_ifs
            · exact abs_nonneg _
            · exact le_refl 0
      _ = ∑ Y ∈ (Finset.univ : Finset (Finset Vf)).filter (fun Y ↦ n₀ ≤ Y.card),
            |conn ζf Y| := (Finset.sum_filter _ _).symm
      _ ≤ (Fintype.card Vf : ℝ) * εf := hF
  -- the sets of the first type
  have hB : |∑ X : Finset Vh,
      (((G.filter (fun Y ↦ Y.image π = X)).card : ℝ) - 2) * conn ζh X| ≤
        2 * ((Fintype.card Vh : ℝ) * εh) := by
    have h1 : ∀ X : Finset Vh,
        |(((G.filter (fun Y ↦ Y.image π = X)).card : ℝ) - 2) * conn ζh X| ≤
          if n₀ ≤ X.card then 2 * |conn ζh X| else 0 := by
      intro X
      have hnn : (0 : ℝ) ≤ if n₀ ≤ X.card then 2 * |conn ζh X| else 0 := by
        split_ifs
        · exact mul_nonneg zero_le_two (abs_nonneg _)
        · exact le_refl 0
      rcases hcount X with h0 | h2 | ⟨hn, hle⟩
      · have e0 : (((G.filter (fun Y ↦ Y.image π = X)).card : ℝ) - 2) * conn ζh X = 0 := by
          rw [h0, mul_zero]
        rw [e0, abs_zero]
        exact hnn
      · have e2 : ((G.filter (fun Y ↦ Y.image π = X)).card : ℝ) - 2 = 0 := by
          rw [h2]
          norm_num
        rw [e2, zero_mul, abs_zero]
        exact hnn
      · rw [ite_eq_left hn, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hc : ((G.filter (fun Y ↦ Y.image π = X)).card : ℝ) ≤ 2 := by exact_mod_cast hle
        have hc0 : (0 : ℝ) ≤ ((G.filter (fun Y ↦ Y.image π = X)).card : ℝ) := Nat.cast_nonneg _
        rw [abs_le]
        constructor <;> linarith
    calc |∑ X : Finset Vh, (((G.filter (fun Y ↦ Y.image π = X)).card : ℝ) - 2) * conn ζh X|
        ≤ ∑ X : Finset Vh,
            |(((G.filter (fun Y ↦ Y.image π = X)).card : ℝ) - 2) * conn ζh X| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ X : Finset Vh, if n₀ ≤ X.card then 2 * |conn ζh X| else 0 :=
          Finset.sum_le_sum fun X _ ↦ h1 X
      _ = ∑ X ∈ (Finset.univ : Finset (Finset Vh)).filter (fun X ↦ n₀ ≤ X.card),
            2 * |conn ζh X| := (Finset.sum_filter _ _).symm
      _ = 2 * ∑ X ∈ (Finset.univ : Finset (Finset Vh)).filter (fun X ↦ n₀ ≤ X.card),
            |conn ζh X| := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ((Fintype.card Vh : ℝ) * εh) := mul_le_mul_of_nonneg_left hH zero_le_two
  exact (abs_add_le _ _).trans (add_le_add hA hB)

end Double

end

end Aperanton.ComparisonOfASystemWithItsDoubleFromTheConnectedCoefficients4D
