/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SharpNonTreeCombesThomas4D
import Aperanton.BlockedWeightSchurExtraction4D

/-!
# The resistances of the fine plaquettes in the stapled block step and the trace of its Schur form

The quadratic form of the stapled block step at the trivial background, on the `49 |Nc|` non-tree
links, is the sum of the squares of the `96 |Nc|` fine plaquette rows plus `a` times the sum of the
squares of the `4 |Nc|` rows of the stapled average (`nonTreeHessMat Nc a`). The resistance of a
row is the value of the inverse form at the row. A weight on the square of a plaquette row moves
the logarithm of the determinant, to the first order in the weight, by the resistance of the row;
the cosine of the plaquette angle in the second variation of Wilson's action is such a weight.

* `plaqRow`, `stapledRow`, `plaqResistance`, `stapledResistance`: the rows and their resistances.
* `nonTreeHessMat_entry`, `nonTreeHessMat_form_rows`: the entries and the form of the block
  Hessian by its rows.
* `plaqResistance_nonneg_and_le_one`: for `a > 0` the resistance of a fine plaquette lies in
  `[0, 1]`.
* `stapledResistance_nonneg_and_le_one`: `a` times the resistance of a row of the stapled
  average lies in `[0, 1]`.
* `sum_plaqResistance_add_stapled`: the sum of the resistances of the plaquettes plus `a` times
  the sum of the resistances of the stapled rows is `49 |Nc|`, the number of the unknowns.
* `schurCoarseMat_trace_eq`: the trace of the Schur form of the coarse field is
  `4 a |Nc| - a² ∑ ℓ, stapledResistance ℓ`.
* `sum_plaqResistance_eq`: the sum of the resistances of the fine plaquettes is
  `45 |Nc| + Tr (schurCoarseMat Nc a) / a`.
* `sum_plaqResistance_bounds`: it lies between `45 |Nc|` and `49 |Nc|`.
-/

set_option autoImplicit false

namespace Aperanton.PlaquetteResistances

open Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.SharpNonTreeCombesThomas4D

noncomputable section

private lemma quad_sum_sq_prs {I K : Type*} [Fintype I] [Fintype K] (φ : I → ℝ)
    (c : K → I → ℝ) :
    (∑ i : I, ∑ j : I, φ i * ((∑ k : K, c k i * c k j) * φ j)) =
      ∑ k : K, (dotProduct (c k) φ) ^ 2 := by
  have h1 : ∀ k : K, (dotProduct (c k) φ) ^ 2 =
      ∑ i : I, ∑ j : I, φ i * ((c k i * c k j) * φ j) := by
    intro k
    rw [sq]
    simp only [dotProduct]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  calc (∑ i : I, ∑ j : I, φ i * ((∑ k : K, c k i * c k j) * φ j))
      = ∑ i : I, ∑ j : I, ∑ k : K, φ i * ((c k i * c k j) * φ j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i : I, ∑ k : K, ∑ j : I, φ i * ((c k i * c k j) * φ j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ k : K, ∑ i : I, ∑ j : I, φ i * ((c k i * c k j) * φ j) := Finset.sum_comm
    _ = ∑ k : K, (dotProduct (c k) φ) ^ 2 := Finset.sum_congr rfl fun k _ ↦ (h1 k).symm

private lemma form_of_entries_prs {I K L : Type*} [Fintype I] [Fintype K] [Fintype L]
    (H : Matrix I I ℝ) (c : K → I → ℝ) (s : L → I → ℝ) (a : ℝ)
    (hH : ∀ i j, H i j = (∑ k, c k i * c k j) + a * ∑ ℓ, s ℓ i * s ℓ j) (φ : I → ℝ) :
    dotProduct φ (H.mulVec φ) =
      (∑ k, (dotProduct (c k) φ) ^ 2) + a * ∑ ℓ, (dotProduct (s ℓ) φ) ^ 2 := by
  have hE : dotProduct φ (H.mulVec φ) = ∑ i, ∑ j, φ i * (H i j * φ j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hE, ← quad_sum_sq_prs φ c, ← quad_sum_sq_prs φ s, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hH i j]
  ring

private lemma trace_mul_gram_prs {I K : Type*} [Fintype I] [Fintype K]
    (P : Matrix I I ℝ) (c : K → I → ℝ) :
    (P * Matrix.of fun i j ↦ ∑ k, c k i * c k j).trace =
      ∑ k, dotProduct (c k) (P.mulVec (c k)) := by
  have hL : (P * Matrix.of fun i j ↦ ∑ k, c k i * c k j).trace =
      ∑ i, ∑ j, ∑ k, P i j * (c k j * c k i) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
      Finset.mul_sum]
  have hR : ∀ k, dotProduct (c k) (P.mulVec (c k)) = ∑ i, ∑ j, P i j * (c k j * c k i) := by
    intro k
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hL]
  simp only [hR]
  calc ∑ i, ∑ j, ∑ k, P i j * (c k j * c k i)
      = ∑ i, ∑ k, ∑ j, P i j * (c k j * c k i) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, P i j * (c k j * c k i) := Finset.sum_comm

private lemma mul_mul_transpose_diag_prs {I L : Type*} [Fintype I]
    (M : Matrix L I ℝ) (P : Matrix I I ℝ) (ℓ : L) :
    (M * P * Mᵀ) ℓ ℓ = dotProduct (M ℓ) (P.mulVec (M ℓ)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma resistance_bounds_prs {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (hdet : IsUnit H.det) (b : I → ℝ) {w : ℝ}
    (hpos : ∀ φ : I → ℝ, 0 ≤ dotProduct φ (H.mulVec φ))
    (hdom : ∀ φ : I → ℝ, w * (dotProduct b φ) ^ 2 ≤ dotProduct φ (H.mulVec φ)) :
    0 ≤ dotProduct b (H⁻¹.mulVec b) ∧ w * dotProduct b (H⁻¹.mulVec b) ≤ 1 := by
  have hz : H.mulVec (H⁻¹.mulVec b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h0 := hpos (H⁻¹.mulVec b)
  have h1 := hdom (H⁻¹.mulVec b)
  rw [hz, dotProduct_comm (H⁻¹.mulVec b) b] at h0 h1
  refine ⟨h0, ?_⟩
  by_contra hgt
  rw [not_le] at hgt
  have hτpos : 0 < dotProduct b (H⁻¹.mulVec b) := by
    rcases h0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hgt
      exact absurd hgt (by norm_num)
  have h2 := mul_lt_mul_of_pos_right hgt hτpos
  nlinarith

/-- The index of a fine plaquette of a block: the coarse cell, the corner of the cell, the plane. -/
abbrev CellPlaq (Nc : Fin 4 → ℕ) : Type :=
  Site4D Nc × (Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }

/-- The row of a fine plaquette on the non-tree links. -/
def plaqRow (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (k : CellPlaq Nc) :
    Site4D Nc × CellNonTreeIdx → ℝ :=
  fun i ↦ cellPlaqCoeff Nc k.1 k.2.1 k.2.2 i

/-- The row of the stapled average of a coarse link on the non-tree links. -/
def stapledRow (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (ℓ : Link4D Nc) :
    Site4D Nc × CellNonTreeIdx → ℝ :=
  fun i ↦ cellStapledCoeff Nc ℓ.1 ℓ.2 i

/-- The resistance of a fine plaquette: the inverse form of the block Hessian at its row. -/
def plaqResistance (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (a : ℝ) (k : CellPlaq Nc) : ℝ :=
  dotProduct (plaqRow Nc k) ((nonTreeHessMat Nc a)⁻¹.mulVec (plaqRow Nc k))

/-- The resistance of a row of the stapled average. -/
def stapledResistance (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (a : ℝ) (ℓ : Link4D Nc) : ℝ :=
  dotProduct (stapledRow Nc ℓ) ((nonTreeHessMat Nc a)⁻¹.mulVec (stapledRow Nc ℓ))

/-- The entries of the block Hessian by its rows. -/
theorem nonTreeHessMat_entry {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a : ℝ)
    (i j : Site4D Nc × CellNonTreeIdx) :
    nonTreeHessMat Nc a i j =
      (∑ k : CellPlaq Nc, plaqRow Nc k i * plaqRow Nc k j) +
        a * ∑ ℓ : Link4D Nc, stapledRow Nc ℓ i * stapledRow Nc ℓ j := by
  simp only [nonTreeHessMat, Matrix.of_apply, nonTreeCellTerm, Finset.sum_add_distrib,
    Fintype.sum_prod_type, Finset.mul_sum, plaqRow, stapledRow]

/-- The form of the block Hessian: the squares of the plaquette rows plus `a` times the squares
    of the rows of the stapled average. -/
theorem nonTreeHessMat_form_rows {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a : ℝ)
    (φ : Site4D Nc × CellNonTreeIdx → ℝ) :
    dotProduct φ ((nonTreeHessMat Nc a).mulVec φ) =
      (∑ k : CellPlaq Nc, (dotProduct (plaqRow Nc k) φ) ^ 2) +
        a * ∑ ℓ : Link4D Nc, (dotProduct (stapledRow Nc ℓ) φ) ^ 2 :=
  form_of_entries_prs (nonTreeHessMat Nc a) (plaqRow Nc) (stapledRow Nc) a
    (fun i j ↦ nonTreeHessMat_entry a i j) φ

/-- **The resistance of a fine plaquette lies in `[0, 1]`.** -/
theorem plaqResistance_nonneg_and_le_one {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ}
    (ha : 0 < a) (k : CellPlaq Nc) :
    0 ≤ plaqResistance Nc a k ∧ plaqResistance Nc a k ≤ 1 := by
  have hdet := ((nonTreeHessMat_inv_sharp_decay (Nc := Nc)).2 ha).1
  have hpos : ∀ φ : Site4D Nc × CellNonTreeIdx → ℝ,
      0 ≤ dotProduct φ ((nonTreeHessMat Nc a).mulVec φ) := fun φ ↦ by
    rw [nonTreeHessMat_form_rows a φ]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hdom : ∀ φ : Site4D Nc × CellNonTreeIdx → ℝ,
      (1 : ℝ) * (dotProduct (plaqRow Nc k) φ) ^ 2 ≤
        dotProduct φ ((nonTreeHessMat Nc a).mulVec φ) := fun φ ↦ by
    rw [nonTreeHessMat_form_rows a φ, one_mul]
    have h1 : (dotProduct (plaqRow Nc k) φ) ^ 2 ≤
        ∑ k' : CellPlaq Nc, (dotProduct (plaqRow Nc k') φ) ^ 2 :=
      Finset.single_le_sum (f := fun k' : CellPlaq Nc ↦ (dotProduct (plaqRow Nc k') φ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have h2 : 0 ≤ a * ∑ ℓ : Link4D Nc, (dotProduct (stapledRow Nc ℓ) φ) ^ 2 :=
      mul_nonneg ha.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have h := resistance_bounds_prs (nonTreeHessMat Nc a) hdet (plaqRow Nc k) hpos hdom
  rw [one_mul] at h
  unfold plaqResistance
  exact h

/-- **`a` times the resistance of a row of the stapled average lies in `[0, 1]`.** -/
theorem stapledResistance_nonneg_and_le_one {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ}
    (ha : 0 < a) (ℓ : Link4D Nc) :
    0 ≤ stapledResistance Nc a ℓ ∧ a * stapledResistance Nc a ℓ ≤ 1 := by
  have hdet := ((nonTreeHessMat_inv_sharp_decay (Nc := Nc)).2 ha).1
  have hpos : ∀ φ : Site4D Nc × CellNonTreeIdx → ℝ,
      0 ≤ dotProduct φ ((nonTreeHessMat Nc a).mulVec φ) := fun φ ↦ by
    rw [nonTreeHessMat_form_rows a φ]
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hdom : ∀ φ : Site4D Nc × CellNonTreeIdx → ℝ,
      a * (dotProduct (stapledRow Nc ℓ) φ) ^ 2 ≤
        dotProduct φ ((nonTreeHessMat Nc a).mulVec φ) := fun φ ↦ by
    rw [nonTreeHessMat_form_rows a φ]
    have h1 : (dotProduct (stapledRow Nc ℓ) φ) ^ 2 ≤
        ∑ ℓ' : Link4D Nc, (dotProduct (stapledRow Nc ℓ') φ) ^ 2 :=
      Finset.single_le_sum (f := fun ℓ' : Link4D Nc ↦ (dotProduct (stapledRow Nc ℓ') φ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
    have h2 : 0 ≤ ∑ k : CellPlaq Nc, (dotProduct (plaqRow Nc k) φ) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h1 ha.le
    linarith
  unfold stapledResistance
  exact resistance_bounds_prs (nonTreeHessMat Nc a) hdet (stapledRow Nc ℓ) hpos hdom

/-- **The resistances add up to the number of the unknowns.** For `a > 0` the sum of the
    resistances of the fine plaquettes plus `a` times the sum of the resistances of the rows of
    the stapled average is `49 |Nc|`. -/
theorem sum_plaqResistance_add_stapled {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ}
    (ha : 0 < a) :
    (∑ k : CellPlaq Nc, plaqResistance Nc a k) +
        a * ∑ ℓ : Link4D Nc, stapledResistance Nc a ℓ =
      49 * (Fintype.card (Site4D Nc) : ℝ) := by
  have hdet := ((nonTreeHessMat_inv_sharp_decay (Nc := Nc)).2 ha).1
  have hsplit : nonTreeHessMat Nc a =
      (Matrix.of fun i j ↦ ∑ k : CellPlaq Nc, plaqRow Nc k i * plaqRow Nc k j) +
        a • (Matrix.of fun i j ↦ ∑ ℓ : Link4D Nc, stapledRow Nc ℓ i * stapledRow Nc ℓ j) := by
    ext i j
    rw [nonTreeHessMat_entry a i j]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have h1 := trace_mul_gram_prs (nonTreeHessMat Nc a)⁻¹ (plaqRow Nc)
  have h2 := trace_mul_gram_prs (nonTreeHessMat Nc a)⁻¹ (stapledRow Nc)
  have h3 : ((nonTreeHessMat Nc a)⁻¹ * nonTreeHessMat Nc a).trace =
      49 * (Fintype.card (Site4D Nc) : ℝ) := by
    rw [Matrix.nonsing_inv_mul _ hdet, Matrix.trace_one, Fintype.card_prod,
      card_cellNonTreeIdx.1]
    push_cast
    ring
  have h4 : ((nonTreeHessMat Nc a)⁻¹ * nonTreeHessMat Nc a).trace =
      ((nonTreeHessMat Nc a)⁻¹ *
          Matrix.of fun i j ↦ ∑ k : CellPlaq Nc, plaqRow Nc k i * plaqRow Nc k j).trace +
        a * ((nonTreeHessMat Nc a)⁻¹ *
          Matrix.of fun i j ↦ ∑ ℓ : Link4D Nc, stapledRow Nc ℓ i * stapledRow Nc ℓ j).trace := by
    have hmul : (nonTreeHessMat Nc a)⁻¹ * nonTreeHessMat Nc a =
        (nonTreeHessMat Nc a)⁻¹ *
          ((Matrix.of fun i j ↦ ∑ k : CellPlaq Nc, plaqRow Nc k i * plaqRow Nc k j) +
            a • (Matrix.of fun i j ↦
              ∑ ℓ : Link4D Nc, stapledRow Nc ℓ i * stapledRow Nc ℓ j)) :=
      congrArg (fun X ↦ (nonTreeHessMat Nc a)⁻¹ * X) hsplit
    rw [hmul, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  unfold plaqResistance stapledResistance
  rw [← h1, ← h2, ← h4, h3]

/-- **The trace of the Schur form.** For `a > 0`,
    `Tr (schurCoarseMat Nc a) = 4 a |Nc| - a² ∑ ℓ, stapledResistance Nc a ℓ`. -/
theorem schurCoarseMat_trace_eq {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (a : ℝ) :
    (schurCoarseMat Nc a).trace =
      4 * a * (Fintype.card (Site4D Nc) : ℝ) -
        a ^ 2 * ∑ ℓ : Link4D Nc, stapledResistance Nc a ℓ := by
  have hdiag : ∀ ℓ : Link4D Nc,
      (stapledAvgMat Nc * (nonTreeHessMat Nc a)⁻¹ * (stapledAvgMat Nc)ᵀ) ℓ ℓ =
        stapledResistance Nc a ℓ := fun ℓ ↦
    mul_mul_transpose_diag_prs (stapledAvgMat Nc) (nonTreeHessMat Nc a)⁻¹ ℓ
  unfold schurCoarseMat
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  have htr : (stapledAvgMat Nc * (nonTreeHessMat Nc a)⁻¹ * (stapledAvgMat Nc)ᵀ).trace =
      ∑ ℓ : Link4D Nc, stapledResistance Nc a ℓ := by
    unfold Matrix.trace
    exact Finset.sum_congr rfl fun ℓ _ ↦ hdiag ℓ
  rw [htr]
  push_cast
  ring

/-- **The sum of the resistances of the fine plaquettes.** For `a > 0` it is
    `45 |Nc| + Tr (schurCoarseMat Nc a) / a`. -/
theorem sum_plaqResistance_eq {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ} (ha : 0 < a) :
    (∑ k : CellPlaq Nc, plaqResistance Nc a k) =
      45 * (Fintype.card (Site4D Nc) : ℝ) + (schurCoarseMat Nc a).trace / a := by
  have h1 := sum_plaqResistance_add_stapled (Nc := Nc) ha
  have hdiv : (4 * a * (Fintype.card (Site4D Nc) : ℝ) -
      a ^ 2 * ∑ ℓ : Link4D Nc, stapledResistance Nc a ℓ) / a =
      4 * (Fintype.card (Site4D Nc) : ℝ) - a * ∑ ℓ : Link4D Nc, stapledResistance Nc a ℓ := by
    rw [div_eq_iff ha.ne']
    ring
  rw [schurCoarseMat_trace_eq a, hdiv]
  linarith [h1]

/-- **The sum of the resistances of the fine plaquettes lies between `45 |Nc|` and
    `49 |Nc|`.** -/
theorem sum_plaqResistance_bounds {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] {a : ℝ}
    (ha : 0 < a) :
    45 * (Fintype.card (Site4D Nc) : ℝ) ≤ ∑ k : CellPlaq Nc, plaqResistance Nc a k ∧
      (∑ k : CellPlaq Nc, plaqResistance Nc a k) ≤ 49 * (Fintype.card (Site4D Nc) : ℝ) := by
  have h1 := sum_plaqResistance_add_stapled (Nc := Nc) ha
  have hlo : 0 ≤ a * ∑ ℓ : Link4D Nc, stapledResistance Nc a ℓ :=
    mul_nonneg ha.le (Finset.sum_nonneg fun ℓ _ ↦
      (stapledResistance_nonneg_and_le_one ha ℓ).1)
  have hhi : a * ∑ ℓ : Link4D Nc, stapledResistance Nc a ℓ ≤
      4 * (Fintype.card (Site4D Nc) : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ ℓ : Link4D Nc, a * stapledResistance Nc a ℓ
        ≤ ∑ _ℓ : Link4D Nc, (1 : ℝ) :=
          Finset.sum_le_sum fun ℓ _ ↦ (stapledResistance_nonneg_and_le_one ha ℓ).2
      _ = 4 * (Fintype.card (Site4D Nc) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
          simp only [nsmul_eq_mul, mul_one]
          push_cast
          ring
  constructor <;> linarith

end

end Aperanton.PlaquetteResistances
