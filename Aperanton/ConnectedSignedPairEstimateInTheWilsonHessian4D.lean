/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedPairsOfTheWilsonTransferSpectrum4D

/-!
# Connected pairs in the Wilson transfer Hessian

Separate the diagonal before applying the signed pair estimate. The square
of the half-circle mean pays for the diagonal sum of squares at twice the
length. On the full circle the variance has the other sign. The remaining
diagonal contribution uses only the diagonal part of the triangular rows
and the full-circle second moment multiplied by the missing trace mass.
The row and moment bounds themselves are inputs.
-/

namespace Aperanton.WilsonConnected

set_option autoImplicit false
noncomputable section

open Finset Matrix
open Aperanton.WilsonPairs Aperanton.SliceTransferDeriv4D
open Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D
  (sum_sq_le_sq_sum)

variable {I : Type*} [Fintype I]

/-- Normalized single insertion on the circle. -/
def m (x : I → ℝ) (B : Matrix I I ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (∑ i, x i ^ (n - 1) * B i i) / z

/-- Normalized two-insertion sum including the diagonal. -/
def pairMean (x : I → ℝ) (B : Matrix I I ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (∑ i, ∑ j, pair n (x i) (x j) * B i j ^ 2) / z

private def moment (x : I → ℝ) (B : Matrix I I ℝ) (n : ℕ) : ℝ :=
  ∑ i, x i ^ (n - 2) * B i i ^ 2

private def rows (x : I → ℝ) (B : Matrix I I ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ∑ i, (z - x i ^ n) * x i ^ (n - 2) * (∑ j, if x j ≤ x i then B i j ^ 2 else 0)

private theorem mean_lower (n : ℕ) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (B : Matrix I I ℝ) (h0 : ∀ i, 0 ≤ B i i) (z : ℝ) :
    moment x B (2 * n) / z ^ 2 ≤ m x B n z ^ 2 := by
  rw [m, div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have e (i : I) : x i ^ (2 * n - 2) * B i i ^ 2 = (x i ^ (n - 1) * B i i) ^ 2 := by
    rw [mul_pow, ← pow_mul, show (n - 1) * 2 = 2 * n - 2 by omega]
  simp_rw [moment, e]
  exact sum_sq_le_sq_sum _ _ (fun i _ ↦ mul_nonneg (pow_nonneg (hx i) _) (h0 i))

private theorem mean_upper {n : ℕ} (hn : 2 ≤ n) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (B : Matrix I I ℝ) {z : ℝ} (hz : 0 < z) (hZ : z = ∑ i, x i ^ n) :
    m x B n z ^ 2 ≤ moment x B n / z := by
  have h := diagonal_variance hn x (fun i ↦ B i i)
  rw [← hZ] at h
  have h' : (∑ i, x i ^ (n - 1) * B i i) ^ 2 ≤ z * moment x B n := by
    apply sub_nonneg.mp
    unfold moment
    rw [h]
    exact div_nonneg (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦
      mul_nonneg (pow_nonneg (mul_nonneg (hx i) (hx j)) _) (sq_nonneg _)) (by norm_num)
  rw [m, div_pow]
  exact (div_le_div_of_nonneg_right h' (sq_nonneg z)).trans_eq (by field_simp)

private theorem off_bound {n : ℕ} (hn : 2 ≤ n) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w) (hxz : ∀ i, x i ^ n ≤ z) (hwz : w ≤ z ^ 2)
    (B : Matrix I I ℝ) (hB : Bᵀ = B) :
    pairMean x B n z - pairMean x B (2 * n) w ≤
      2 * ((n : ℝ) - 1) * rows x B n z / z ^ 2 := by
  have hs := signed_sum_relative_tri hn hx hz hw.le hxz hwz B hB
  have he (i j : I) :
      (w * pair n (x i) (x j) - z * pair (2 * n) (x i) (x j)) * B i j ^ 2 =
        w * (pair n (x i) (x j) * B i j ^ 2) - z * (pair (2 * n) (x i) (x j) * B i j ^ 2) :=
    by ring
  simp only [he, sum_sub_distrib, ← mul_sum] at hs
  rw [pairMean, pairMean, div_sub_div _ _ hz.ne' hw.ne']
  rw [mul_comm _ w]
  refine (div_le_div_of_nonneg_right hs (mul_pos hz hw).le).trans_eq ?_
  unfold rows
  field_simp

variable [DecidableEq I]

private def off (B : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else B i j

omit [Fintype I] in
private theorem off_symm (B : Matrix I I ℝ) (hB : Bᵀ = B) : (off B)ᵀ = off B := by
  ext i j
  have e : B j i = B i j := congrArg (fun D : Matrix I I ℝ ↦ D i j) hB
  simp only [transpose_apply, off, of_apply, e, eq_comm (a := j) (b := i)]

private theorem split_pair {n : ℕ} (hn : 2 ≤ n) (x : I → ℝ) (B : Matrix I I ℝ) (z : ℝ) :
    pairMean x B n z = pairMean x (off B) n z + ((n : ℝ) - 1) * (moment x B n / z) := by
  rw [pairMean, pairMean, moment, ← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  have e (j : I) : pair n (x i) (x j) * B i j ^ 2 =
      pair n (x i) (x j) * off B i j ^ 2 +
      (if i = j then ((n : ℝ) - 1) * (x i ^ (n - 2) * B i i ^ 2) else 0) := by
    by_cases h : i = j
    · subst j
      simp [off, pair_self hn, mul_assoc]
    · simp [off, h]
  simp_rw [e, sum_add_distrib]
  simp

private theorem split_rows {n : ℕ} (hn : 2 ≤ n) (x : I → ℝ) (B : Matrix I I ℝ) (z : ℝ) :
    rows x B n z = rows x (off B) n z + (z * moment x B n - moment x B (2 * n)) := by
  unfold rows moment
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have e (j : I) : (if x j ≤ x i then B i j ^ 2 else 0) =
      (if x j ≤ x i then off B i j ^ 2 else 0) + (if i = j then B i i ^ 2 else 0) := by
    by_cases h : i = j
    · subst j
      simp [off]
    · simp [off, h]
  simp_rw [e, sum_add_distrib]
  rw [sum_ite_eq, ite_eq_left (mem_univ _), show 2 * n - 2 = n + (n - 2) by omega, pow_add]
  ring

omit [DecidableEq I] in
private theorem diagonal_cost {n : ℕ} (hn : 2 ≤ n) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    {z : ℝ} (hxz : ∀ i, x i ^ n ≤ z) (B : Matrix I I ℝ) :
    0 ≤ z * moment x B n - moment x B (2 * n) := by
  unfold moment
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_nonneg fun i _ ↦ ?_
  rw [show 2 * n - 2 = n + (n - 2) by omega, pow_add, mul_assoc (x i ^ n), ← sub_mul]
  exact mul_nonneg (sub_nonneg.mpr (hxz i)) (mul_nonneg (pow_nonneg (hx i) _) (sq_nonneg _))

omit [DecidableEq I] in
/-- The two squared means are subtracted before taking the bound. The off-diagonal
pairs use only the off-diagonal part of the triangular sum. -/
theorem connected_pair_le {n : ℕ} (hn : 2 ≤ n) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    {z w J R : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n))
    (B : Matrix I I ℝ) (hB : Bᵀ = B) (h0 : ∀ i, 0 ≤ B i i)
    (hJ : (∑ i, (z - x i ^ n) * x i ^ (n - 2) *
      (∑ j, if x j ≤ x i then B i j ^ 2 else 0)) ≤ J)
    (hR : (∑ i, x i ^ (2 * n - 2) * B i i ^ 2) / w ≤ R) :
    (pairMean x B n z - (n : ℝ) * m x B n z ^ 2) -
      (pairMean x B (2 * n) w - 2 * (n : ℝ) * m x B (2 * n) w ^ 2) ≤
      2 * ((n : ℝ) - 1) * J / z ^ 2 + (1 - w / z ^ 2) * R := by
  classical
  have hxz (i : I) : x i ^ n ≤ z :=
    (single_le_sum (fun j _ ↦ pow_nonneg (hx j) n) (mem_univ i)).trans_eq hZ.symm
  have hwz : w ≤ z ^ 2 := by
    rw [hZ, hW]
    simp_rw [Nat.mul_comm 2 n, pow_mul]
    exact sum_sq_le_sq_sum _ _ (fun i _ ↦ pow_nonneg (hx i) _)
  have hn' : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have ho := off_bound hn hx hz hw hxz hwz (off B) (off_symm B hB)
  have hl := mul_le_mul_of_nonneg_left (mean_lower n hx B h0 z) (Nat.cast_nonneg (α := ℝ) n)
  have hu := mul_le_mul_of_nonneg_left (mean_upper (show 2 ≤ 2 * n by omega) hx B hw hW)
    (show 0 ≤ 2 * (n : ℝ) by positivity)
  have hd : moment x B (2 * n) / w - moment x B (2 * n) / z ^ 2 ≤
      (1 - w / z ^ 2) * R := by
    have h : 0 ≤ 1 - w / z ^ 2 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hwz)
    change moment x B (2 * n) / w ≤ R at hR
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hR h)
    field_simp
  change rows x B n z ≤ J at hJ
  rw [split_rows hn] at hJ
  have hj := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hJ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn')) (sq_nonneg z)
  have hδ := div_nonneg (mul_nonneg hn' (diagonal_cost hn hx hxz B)) (sq_nonneg z)
  have he : z * moment x B n / z ^ 2 = moment x B n / z := by field_simp
  rw [split_pair hn, split_pair (show 2 ≤ 2 * n by omega), ← he]
  push_cast
  linear_combination ho + hl + hu + hd + hj + hδ

/-- The normalized connected trace difference in the original basis. Only the
bounds on the rows, diagonal and second moment are in the spectral basis. -/
theorem connected_trace_le {n : ℕ} (hn : 2 ≤ n) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    {z w J R : ℝ} (hz : 0 < z) (hw : 0 < w)
    (hZ : z = ∑ i, x i ^ n) (hW : w = ∑ i, x i ^ (2 * n))
    (U B : Matrix I I ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hB : Bᵀ = B)
    (h0 : ∀ i, 0 ≤ (Uᵀ * B * U) i i)
    (hJ : (∑ i, (z - x i ^ n) * x i ^ (n - 2) *
      (∑ j, if x j ≤ x i then (Uᵀ * B * U) i j ^ 2 else 0)) ≤ J)
    (hR : (∑ i, x i ^ (2 * n - 2) * (Uᵀ * B * U) i i ^ 2) / w ≤ R) :
    ((B * powDeriv (U * diagonal x * Uᵀ) B (n - 1)).trace / z -
      (n : ℝ) * ((B * (U * diagonal x * Uᵀ) ^ (n - 1)).trace / z) ^ 2) -
    ((B * powDeriv (U * diagonal x * Uᵀ) B (2 * n - 1)).trace / w -
      2 * (n : ℝ) * ((B * (U * diagonal x * Uᵀ) ^ (2 * n - 1)).trace / w) ^ 2) ≤
      2 * ((n : ℝ) - 1) * J / z ^ 2 + (1 - w / z ^ 2) * R := by
  rw [trace_powDeriv_pairs U B x hU hU' hB, trace_powDeriv_pairs U B x hU hU' hB,
    trace_mul_conj_diag_pow U B x hU hU', trace_mul_conj_diag_pow U B x hU hU']
  exact connected_pair_le hn hx hz hw hZ hW _ (rotated_symm U B hB) h0 hJ hR

end
end Aperanton.WilsonConnected
