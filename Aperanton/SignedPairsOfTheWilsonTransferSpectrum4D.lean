/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SameBoxPowerBoundForTheRisingWilsonSlope4D

/-!
# Signed pairs in the Wilson transfer spectrum

The two first-derivative insertions in a differentiated power of the transfer
matrix give a geometric sum for each pair of eigenvalues. Splitting the sum
for the full circle around its middle term leaves an exact negative term.
The positive part is controlled by rows strictly below the ratio of the two
traces. No inverse eigenvalue or spectral gap is needed, including for the
diagonal variance identity. These estimates leave the size of the insertion
on those rows to be controlled for the Wilson family.
-/

namespace Aperanton.WilsonPairs

set_option autoImplicit false
noncomputable section

open Finset Matrix
open Aperanton.SliceTransferDeriv4D

/-- Weight of a pair of modes in the derivative of the power of order `n - 1`. -/
def pair (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ range (n - 1), x ^ k * y ^ (n - 2 - k)

theorem pair_nonneg (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ pair n x y :=
  sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)

theorem pair_comm (n : ℕ) (x y : ℝ) : pair n x y = pair n y x := by
  simpa only [pair, Nat.sub_sub] using geom_sum₂_comm x y (n - 1)

theorem pair_self {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    pair n x x = ((n : ℝ) - 1) * x ^ (n - 2) := by
  simpa only [pair, Nat.sub_sub, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    using geom_sum₂_self x (n - 1)

/-- The middle separation on the full circle occurs once. -/
theorem pair_double {n : ℕ} (hn : 2 ≤ n) (x y : ℝ) :
    pair (2 * n) x y = (x ^ n + y ^ n) * pair n x y + (x * y) ^ (n - 1) := by
  let f := fun k : ℕ ↦ x ^ k * y ^ (2 * n - 2 - k)
  have h₁ : ∑ k ∈ range (n - 1), f k = y ^ n * pair n x y := by
    rw [pair, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' := mem_range.mp hk
    dsimp [f]
    rw [show 2 * n - 2 - k = n + (n - 2 - k) by omega, pow_add]
    ring
  have h₂ : ∑ k ∈ range (n - 1), f (n + k) = x ^ n * pair n x y := by
    rw [pair, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    dsimp [f]
    rw [show 2 * n - 2 - (n + k) = n - 2 - k by omega, pow_add, mul_assoc]
  have hm : f (n - 1) = (x * y) ^ (n - 1) := by
    dsimp [f]
    rw [show 2 * n - 2 - (n - 1) = n - 1 by omega, mul_pow]
  have hs : ∑ k ∈ range n, f k = y ^ n * pair n x y + (x * y) ^ (n - 1) := by
    rw [← h₁, ← hm, ← sum_range_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  change ∑ k ∈ range (2 * n - 1), f k = _
  rw [show 2 * n - 1 = n + (n - 1) by omega, sum_range_add, hs, h₂]
  ring

/-- Pair opposite separations before estimating them. -/
theorem two_mul_pair_le {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * pair n x y ≤ ((n : ℝ) - 1) * (x ^ (n - 2) + y ^ (n - 2)) := by
  rw [two_mul, mul_add, ← pair_self hn, ← pair_self hn]
  calc
    _ = pair n x y + pair n y x := by rw [pair_comm n y x]
    _ ≤ _ := by
      unfold pair
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun k _ ↦ ?_
      have h : 0 ≤ (x ^ k - y ^ k) * (x ^ (n - 2 - k) - y ^ (n - 2 - k)) := by
        rcases le_total x y with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx h _))
            (sub_nonpos.mpr (pow_le_pow_left₀ hx h _))
        · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy h _))
            (sub_nonneg.mpr (pow_le_pow_left₀ hy h _))
      linarith only [h]

/-- A principal mode can make no positive contribution, whatever its partner. -/
theorem signed_pair_nonpos {n : ℕ} (hn : 2 ≤ n) {x y z w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : w ≤ z * x ^ n) :
    w * pair n x y - z * pair (2 * n) x y ≤ 0 := by
  rw [pair_double hn]
  linarith only [mul_le_mul_of_nonneg_right h (pair_nonneg n hx hy),
    mul_nonneg hz (mul_nonneg (pow_nonneg hy n) (pair_nonneg n hx hy)),
    mul_nonneg hz (pow_nonneg (mul_nonneg hx hy) (n - 1))]

/-- Retain the negative middle term and weight each row by its positive excess.
Only modes strictly below the trace ratio can occur on the right. -/
theorem signed_pair_le_excess {n : ℕ} (hn : 2 ≤ n) {x y z w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    w * pair n x y - z * pair (2 * n) x y ≤
      ((n : ℝ) - 1) / 2 * (max (w - z * x ^ n) 0 * x ^ (n - 2) +
        max (w - z * y ^ n) 0 * y ^ (n - 2)) - z * (x * y) ^ (n - 1) := by
  let a := w - z * (x ^ n + y ^ n)
  have h₁ : max a 0 ≤ max (w - z * x ^ n) 0 := by
    exact max_le_max (by unfold a; linarith only [mul_nonneg hz (pow_nonneg hy n)]) le_rfl
  have h₂ : max a 0 ≤ max (w - z * y ^ n) 0 := by
    exact max_le_max (by unfold a; linarith only [mul_nonneg hz (pow_nonneg hx n)]) le_rfl
  have hn' : 0 ≤ ((n : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [pair_double hn]
  calc
    _ = a * pair n x y - z * (x * y) ^ (n - 1) := by unfold a; ring
    _ ≤ max a 0 * pair n x y - z * (x * y) ^ (n - 1) :=
      sub_le_sub (mul_le_mul_of_nonneg_right (le_max_left ..) (pair_nonneg n hx hy)) le_rfl
    _ ≤ ((n : ℝ) - 1) / 2 * (max a 0 * x ^ (n - 2) + max a 0 * y ^ (n - 2)) -
        z * (x * y) ^ (n - 1) := by
      linarith only [mul_le_mul_of_nonneg_left (two_mul_pair_le hn hx hy) (le_max_right a 0)]
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hx _))
        (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hy _))) hn') le_rfl

theorem signed_pair_le {n : ℕ} (hn : 2 ≤ n) {x y z w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxz : x ^ n ≤ z) (hyz : y ^ n ≤ z) (hwz : w ≤ z ^ 2) :
    w * pair n x y - z * pair (2 * n) x y ≤
      z * ((n : ℝ) - 1) / 2 * ((z - x ^ n) * x ^ (n - 2) + (z - y ^ n) * y ^ (n - 2)) := by
  have h (u : ℝ) (hu : u ≤ z) : max (w - z * u) 0 ≤ z * (z - u) :=
    max_le (by linarith only [hwz]) (mul_nonneg hz (sub_nonneg.mpr hu))
  have hn' : 0 ≤ ((n : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine (signed_pair_le_excess hn hx hy hz).trans ?_
  refine (sub_le_self _ (mul_nonneg hz (pow_nonneg (mul_nonneg hx hy) _))).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (h _ hxz) (pow_nonneg hx (n - 2)))
    (mul_le_mul_of_nonneg_right (h _ hyz) (pow_nonneg hy (n - 2)))) hn').trans_eq (by ring)

section Spectrum

variable {I : Type*} [Fintype I]

/-- The diagonal variance numerator, also valid for zero and repeated levels. -/
theorem diagonal_variance {n : ℕ} (hn : 2 ≤ n) (x d : I → ℝ) :
    (∑ i, x i ^ n) * (∑ i, x i ^ (n - 2) * d i ^ 2) -
      (∑ i, x i ^ (n - 1) * d i) ^ 2 =
    (∑ i, ∑ j, (x i * x j) ^ (n - 2) * (x j * d i - x i * d j) ^ 2) / 2 := by
  have e (i j : I) :
      (x i * x j) ^ (n - 2) * (x j * d i - x i * d j) ^ 2 =
        (x i ^ (n - 2) * d i ^ 2) * x j ^ n + x i ^ n * (x j ^ (n - 2) * d j ^ 2) -
          2 * ((x i ^ (n - 1) * d i) * (x j ^ (n - 1) * d j)) := by
    have e₁ (u : ℝ) : u ^ (n - 1) = u ^ (n - 2) * u := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    have e₂ (u : ℝ) : u ^ n = u ^ (n - 2) * u ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    rw [mul_pow, e₁, e₁, e₂, e₂]
    ring
  simp_rw [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

/-- A larger partner suffices to bound the pair, discarding the smaller weight. -/
theorem signed_pair_le_of_le {n : ℕ} (hn : 2 ≤ n) {x y z w : ℝ}
    (hy : 0 ≤ y) (hyx : y ≤ x) (hz : 0 ≤ z) :
    w * pair n x y - z * pair (2 * n) x y ≤
      ((n : ℝ) - 1) * (max (w - z * x ^ n) 0 * x ^ (n - 2)) := by
  have hx := hy.trans hyx
  have hp : pair n x y ≤ pair n x x :=
    sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hy hyx _) (pow_nonneg hx _)
  rw [pair_self hn] at hp
  rw [pair_double hn]
  calc
    _ ≤ (w - z * x ^ n) * pair n x y := by
      linarith only [mul_nonneg hz (mul_nonneg (pow_nonneg hy n) (pair_nonneg n hx hy)),
        mul_nonneg hz (pow_nonneg (mul_nonneg hx hy) (n - 1))]
    _ ≤ _ := (mul_le_mul (le_max_left _ 0) hp (pair_nonneg n hx hy) (le_max_right _ _)).trans_eq
      (by ring)

private theorem sum_le_twice (f g : I → I → ℝ) (h : ∀ i j, f i j ≤ g i j + g j i) :
    (∑ i, ∑ j, f i j) ≤ 2 * ∑ i, ∑ j, g i j := by
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ h i j).trans_eq ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j ↦ g j i), two_mul]

/-- Charge a pair to the larger eigenvalue. On a repeated level either endpoint
suffices. All rows at or above the trace ratio have zero weight. -/
theorem signed_sum_le_tri {n : ℕ} (hn : 2 ≤ n)
    {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {z w : ℝ} (hz : 0 ≤ z)
    (B : Matrix I I ℝ) (hB : Bᵀ = B) :
    (∑ i, ∑ j, (w * pair n (x i) (x j) - z * pair (2 * n) (x i) (x j)) * B i j ^ 2) ≤
      2 * ((n : ℝ) - 1) * ∑ i, max (w - z * x i ^ n) 0 * x i ^ (n - 2) *
        (∑ j, if x j ≤ x i then B i j ^ 2 else 0) := by
  let r (i j : I) := ((n : ℝ) - 1) * (max (w - z * x i ^ n) 0 * x i ^ (n - 2)) *
    (if x j ≤ x i then B i j ^ 2 else 0)
  have hr (i j : I) : 0 ≤ r i j := by
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hn')
      (mul_nonneg (le_max_right ..) (pow_nonneg (hx i) _))) (by split <;> positivity)
  have hb (i j : I) (h : x j ≤ x i) :
      (w * pair n (x i) (x j) - z * pair (2 * n) (x i) (x j)) * B i j ^ 2 ≤ r i j := by
    dsimp [r]
    rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_right (signed_pair_le_of_le hn (hx j) h hz) (sq_nonneg _)
  refine (sum_le_twice _ r ?_).trans_eq ?_
  · intro i j
    rcases le_total (x j) (x i) with h | h
    · exact (hb i j h).trans (le_add_of_nonneg_right (hr j i))
    · have he : B i j = B j i := congrArg (fun M : Matrix I I ℝ ↦ M j i) hB
      rw [pair_comm n, pair_comm (2 * n), he]
      exact (hb j i h).trans (le_add_of_nonneg_left (hr i j))
  · rw [mul_assoc, mul_sum _ _ ((n : ℝ) - 1)]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [r]
    rw [← mul_sum, mul_assoc]

private theorem signed_sum_of_excess_le {n : ℕ} (hn : 2 ≤ n)
    {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {z w r : ℝ} (hz : 0 ≤ z)
    (hxz : ∀ i, x i ^ n ≤ z) (hr : 0 ≤ r) (hrz : r ≤ z) (hwr : w ≤ r * z)
    (B : Matrix I I ℝ) (hB : Bᵀ = B) :
    (∑ i, ∑ j, (w * pair n (x i) (x j) - z * pair (2 * n) (x i) (x j)) * B i j ^ 2) ≤
      2 * ((n : ℝ) - 1) * r * ∑ i, (z - x i ^ n) * x i ^ (n - 2) *
        (∑ j, if x j ≤ x i then B i j ^ 2 else 0) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  refine (signed_sum_le_tri hn hx hz B hB).trans ?_
  rw [mul_assoc (2 * _) r, mul_sum _ _ r]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hn'))
  have he : max (w - z * x i ^ n) 0 ≤ r * (z - x i ^ n) := by
    refine max_le ?_ (mul_nonneg hr (sub_nonneg.mpr (hxz i)))
    rw [mul_sub]
    exact sub_le_sub hwr (mul_le_mul_of_nonneg_right hrz (pow_nonneg (hx i) _))
  rw [← mul_assoc r, ← mul_assoc r]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (pow_nonneg (hx i) _))
    (sum_nonneg fun _ _ ↦ by split <;> positivity)

/-- Use the unnormalized missing mass on each row. -/
theorem signed_sum_le_defect_tri {n : ℕ} (hn : 2 ≤ n)
    {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {z w : ℝ} (hz : 0 ≤ z)
    (hxz : ∀ i, x i ^ n ≤ z) (hwz : w ≤ z ^ 2) (B : Matrix I I ℝ) (hB : Bᵀ = B) :
    (∑ i, ∑ j, (w * pair n (x i) (x j) - z * pair (2 * n) (x i) (x j)) * B i j ^ 2) ≤
      2 * ((n : ℝ) - 1) * z * ∑ i, (z - x i ^ n) * x i ^ (n - 2) *
        (∑ j, if x j ≤ x i then B i j ^ 2 else 0) :=
  signed_sum_of_excess_le hn hx hz hxz hz le_rfl (by simpa only [sq] using hwz) B hB

/-- The trace ratio in place of the half trace. After division by `z * w`,
the coefficient of the weighted rows is independent of the full trace. -/
theorem signed_sum_relative_tri {n : ℕ} (hn : 2 ≤ n)
    {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {z w : ℝ} (hz : 0 < z) (hw : 0 ≤ w)
    (hxz : ∀ i, x i ^ n ≤ z) (hwz : w ≤ z ^ 2) (B : Matrix I I ℝ) (hB : Bᵀ = B) :
    (∑ i, ∑ j, (w * pair n (x i) (x j) - z * pair (2 * n) (x i) (x j)) * B i j ^ 2) ≤
      2 * ((n : ℝ) - 1) * (w / z) * ∑ i, (z - x i ^ n) * x i ^ (n - 2) *
        (∑ j, if x j ≤ x i then B i j ^ 2 else 0) :=
  signed_sum_of_excess_le hn hx hz.le hxz (div_nonneg hw hz.le)
    ((div_le_iff₀ hz).mpr (by simpa only [sq] using hwz)) (div_mul_cancel₀ w hz.ne').symm.le B hB

end Spectrum

section Transfer

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem rotated_symm (U B : Matrix I I ℝ) (hB : Bᵀ = B) :
    (Uᵀ * B * U)ᵀ = Uᵀ * B * U := by
  rw [transpose_mul, transpose_mul, hB, transpose_transpose, Matrix.mul_assoc]

/-- Two insertions of a symmetric direction into a power of a transfer matrix,
in any orthogonal eigenbasis at that coupling. -/
theorem trace_powDeriv_pairs (U B : Matrix I I ℝ) (x : I → ℝ)
    (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (hB : Bᵀ = B) (n : ℕ) :
    (B * powDeriv (U * diagonal x * Uᵀ) B (n - 1)).trace =
      ∑ i, ∑ j, pair n (x i) (x j) * (Uᵀ * B * U) i j ^ 2 := by
  let M := Uᵀ * B * U
  have hM (i j : I) : M j i = M i j :=
    congrArg (fun X : Matrix I I ℝ ↦ X i j) (rotated_symm U B hB)
  have he (k l : ℕ) :
      (B * ((U * diagonal x * Uᵀ) ^ k * B * (U * diagonal x * Uᵀ) ^ l)).trace =
        ∑ i, ∑ j, x i ^ k * x j ^ l * M i j ^ 2 := by
    rw [conj_diag_pow U x hU hU', conj_diag_pow U x hU hU']
    let D := fun m : ℕ ↦ diagonal (fun i ↦ x i ^ m)
    calc
      _ = (B * U * D k * Uᵀ * B * U * D l * Uᵀ).trace := by
        simp only [D, Matrix.mul_assoc]
      _ = (M * D k * M * D l).trace := by
        rw [trace_mul_comm]
        simp only [M, Matrix.mul_assoc]
      _ = _ := by
        rw [Finset.sum_comm]
        unfold Matrix.trace
        refine sum_congr rfl fun j _ ↦ ?_
        rw [diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, sum_mul]
        refine sum_congr rfl fun i _ ↦ ?_
        dsimp [D]
        rw [Matrix.mul_diagonal, hM j i]
        ring
  rw [powDeriv, mul_sum, Matrix.trace_sum]
  simp_rw [he, show n - 1 - 1 = n - 2 by omega]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [pair, sum_mul]

end Transfer

end
end Aperanton.WilsonPairs
