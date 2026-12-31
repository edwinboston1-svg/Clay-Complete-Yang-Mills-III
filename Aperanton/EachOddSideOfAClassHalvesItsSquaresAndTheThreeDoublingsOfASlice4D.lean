/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.EveryLevelOfAnOddClassStandsTwiceAndTheBarSevenFiftieths4D

/-!
# Each odd side of a class halves its squares, and the three doublings of a slice
(`Aperanton.EachOddSideOfAClassHalvesItsSquaresAndTheThreeDoublingsOfASlice4D`)

A slice whose sides are doubled has its levels in classes: the class of a level is the pattern of
the signs that it has under the half turns of the sides. This module holds the part of the doubling
law that knows nothing of fields: matrices, patterns of signs and numbers. Its hypothesis on the
levels is that on a class with `p` odd sides the squares have at most `(1/2) ^ p` times the square
of the sum. `MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D` proves it for the levels of every
slice, with the quarter turns and the mirrors.

## What it proves

1. `trace_mul_mirror_eq_zero`: `Y` commutes with `J`, whose square is `-1` on the range of `Y`; `R`
   makes of `J` its inverse. Then `tr (Y * R) = 0`.
2. `trace_mul_self_le_mirrors`: for a positive semidefinite `Y` that commutes with `p` such pairs
   `(J, R)`, each `R` a mirror, each pair commuting with the others,
   `tr (Y * Y) ≤ (1/2) ^ p * (tr Y) ^ 2`.
3. `sum_oddWeight_sq`, `sum_sq_le_classForm`: the squares of the levels from their signed sums,
   class after class, each class with one half for every odd side. The form has a positive kernel,
   the product over the sides of `1 + sg / 2`, so it grows with the absolute values of the signed
   sums.
4. `top_of_doubled`, `one_doubling`: one doubling of a side, for any numbers that satisfy
   `Doubling`: the top has the signs `+`, and the bounds of the smaller slice give those of the
   larger.
5. `three_doublings`, `law_of_levels_mirrors`: the three doublings of the slice and the doubling of
   the time. What the first slice keeps is `A`, what the slice with every side doubled keeps in
   twice the time is `A'`: `A ≤ 31/200` gives `A' ≤ 32/5 * A ^ 2`, and `A ≤ 1/10` gives
   `A' ≤ 35/1000`.

THE PROOF. (1) `tr (Y R) = tr (J⁻¹ Y R J) = tr (Y R J²) = -tr (Y R)`. (2) The half `(1 + R) / 2` is
a projection that commutes with `Y`, so `Y (1 + R) / 2` has half the trace and half the trace of the
square; this is repeated for every pair, and at the end the trace of a square is at most the square
of the trace. (4) The sum over a class is a mean of the signed sums, and all signed sums but that of
the straight box are near the square of the top of the smaller slice; so a top in an odd class would
be too small.

THE CONSTANTS AT THE VALUES THEIR HYPOTHESES FORCE. At `A = 31/200` the levels of the first slice
have a sum at most `1.0845` times the top; the three doublings give the squares under the top at
most `0.0134`, `0.0281`, `0.0788` times its square, and the next comparison is at most `0.1518`. At
`A = 1/10` the start is `1.05275`, the last square `0.017603`, and twice the logarithm of `1.017603`
is `0.0349`.

THE CONTROLS. Two equal states have the comparison `log 2 = 0.693`, and every doubling keeps it, so
no bar passes `0.693`. When every level of an odd class stands twice and no more, the same three
doublings give `0.204` at `31/200`, above the bar.
-/

set_option autoImplicit false

open Filter Topology Finset

namespace Aperanton.OddSidesOfAClass4D

open Aperanton Aperanton.FifteenDoubles4D Aperanton.BarSevenFiftieths4D

noncomputable section

/-! ## A mirror that turns a quarter turn round keeps half of every odd level -/

section Mirrors

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A MIRROR HAS NO TRACE ON AN ODD LEVEL.** `J` commutes with `Y` and `J * J` is `-1` on the
range of `Y`; the mirror `R` makes of `J` its inverse `J'`. Then the trace of `Y * R` is zero. -/
theorem trace_mul_mirror_eq_zero {Y J J' R : Matrix ι ι ℝ} (hJY : J * Y = Y * J)
    (hJ2 : J * J * Y = -Y) (hJJ : J * J' = 1) (hRJ : R * J = J' * R) : (Y * R).trace = 0 := by
  have h1 : (J * J * Y * R).trace = (Y * R).trace := by
    calc (J * J * Y * R).trace = (J * (J * Y * R)).trace := by simp only [Matrix.mul_assoc]
      _ = (J * Y * R * J).trace := Matrix.trace_mul_comm _ _
      _ = (Y * J * (R * J)).trace := by rw [hJY]; simp only [Matrix.mul_assoc]
      _ = (Y * (J * J') * R).trace := by rw [hRJ]; simp only [Matrix.mul_assoc]
      _ = (Y * R).trace := by rw [hJJ, Matrix.mul_one]
  rw [hJ2, Matrix.neg_mul, Matrix.trace_neg] at h1
  linarith

/-- the part of the states that the mirror `R` keeps -/
def mirrorHalf (R : Matrix ι ι ℝ) : Matrix ι ι ℝ := (1 / 2 : ℝ) • (1 + R)

omit [Fintype ι] in
lemma mirrorHalf_transpose {R : Matrix ι ι ℝ} (hR : Rᵀ = R) : (mirrorHalf R)ᵀ = mirrorHalf R := by
  rw [mirrorHalf, transpose_smul, transpose_add, transpose_one, hR]

lemma mirrorHalf_mul_self {R : Matrix ι ι ℝ} (hR : R * R = 1) :
    mirrorHalf R * mirrorHalf R = mirrorHalf R := by
  have h : (1 + R) * (1 + R) = (2 : ℝ) • (1 + R) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hR, two_smul]
    abel
  rw [mirrorHalf, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul,
    show (1 / 2 * (1 / 2) * 2 : ℝ) = 1 / 2 by norm_num]

lemma mirrorHalf_comm {R A : Matrix ι ι ℝ} (h : R * A = A * R) :
    mirrorHalf R * A = A * mirrorHalf R := by
  rw [mirrorHalf, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, h]

lemma trace_mul_mirrorHalf {Y R : Matrix ι ι ℝ} (h : (Y * R).trace = 0) :
    (Y * mirrorHalf R).trace = 1 / 2 * Y.trace := by
  rw [mirrorHalf, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.mul_one,
    Matrix.trace_add, h, add_zero, smul_eq_mul]

omit [DecidableEq ι] in
/-- The trace of the square of a positive semidefinite matrix is at most the square of its trace. -/
lemma trace_mul_self_le_sq {Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) :
    (Y * Y).trace ≤ Y.trace ^ 2 := by
  classical
  have h1 : Y.trace = ∑ k, hY.isHermitian.eigenvalues k := by
    have h := Aperanton.trace_pow_eq_sum_eigenvalues_pow Y hY.isHermitian 1
    simpa only [pow_one] using h
  have h2 : (Y * Y).trace = ∑ k, hY.isHermitian.eigenvalues k ^ 2 := by
    have h := Aperanton.trace_pow_eq_sum_eigenvalues_pow Y hY.isHermitian 2
    rwa [pow_two] at h
  rw [h1, h2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ hY.eigenvalues_nonneg k

/-- **EACH ODD SIDE HALVES IT ONCE MORE.** For every `i` in `O` there is a quarter turn `J i` that
commutes with `Y`, whose square is `-1` on the range of `Y`, and a mirror `R i` that commutes with
`Y`, makes of `J i` its inverse and leaves the other quarter turns and mirrors alone. Then the trace
of `Y * Y` is at most `(1/2) ^ p` times the square of the trace of `Y`, `p` the number of the `i`:
every level stands `2 ^ p` times. -/
theorem trace_mul_self_le_mirrors {α : Type*} (J J' R : α → Matrix ι ι ℝ)
    (O : Finset α) (hJJ : ∀ i ∈ O, J i * J' i = 1) (hRJ : ∀ i ∈ O, R i * J i = J' i * R i)
    (hRT : ∀ i ∈ O, (R i)ᵀ = R i) (hRR : ∀ i ∈ O, R i * R i = 1)
    (hJR : ∀ i ∈ O, ∀ j ∈ O, i ≠ j → R i * J j = J j * R i)
    (hRc : ∀ i ∈ O, ∀ j ∈ O, R i * R j = R j * R i) (Y : Matrix ι ι ℝ) (hY : Y.PosSemidef)
    (hJY : ∀ i ∈ O, J i * Y = Y * J i) (hJ2 : ∀ i ∈ O, J i * J i * Y = -Y)
    (hRY : ∀ i ∈ O, R i * Y = Y * R i) :
    (Y * Y).trace ≤ (1 / 2) ^ O.card * Y.trace ^ 2 := by
  classical
  induction O using Finset.induction_on generalizing Y with
  | empty =>
    rw [Finset.card_empty, pow_zero, one_mul]
    exact trace_mul_self_le_sq hY
  | insert i O hi ih =>
    have iO : i ∈ insert i O := Finset.mem_insert_self i O
    have oO : ∀ {j}, j ∈ O → j ∈ insert i O := fun hj ↦ Finset.mem_insert_of_mem hj
    have ne : ∀ {j}, j ∈ O → i ≠ j := fun hj h ↦ hi (h ▸ hj)
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = mirrorHalf (R i) := ⟨_, rfl⟩
    have hQQ : Q * Q = Q := by rw [hQ]; exact mirrorHalf_mul_self (hRR i iO)
    have hQT : Qᵀ = Q := by rw [hQ]; exact mirrorHalf_transpose (hRT i iO)
    have hQc : ∀ {A : Matrix ι ι ℝ}, R i * A = A * R i → Q * A = A * Q := fun h ↦ by
      rw [hQ]; exact mirrorHalf_comm h
    have hQY : Q * Y = Y * Q := hQc (hRY i iO)
    have hZ : (Y * Q).PosSemidef := by
      have h := hY.mul_mul_conjTranspose_same Q
      rwa [conjTranspose_eq_transpose_of_trivial, hQT, hQY, Matrix.mul_assoc, hQQ] at h
    have t1 : (Y * R i).trace = 0 :=
      trace_mul_mirror_eq_zero (hJY i iO) (hJ2 i iO) (hJJ i iO) (hRJ i iO)
    have t2 : (Y * Y * R i).trace = 0 := by
      refine trace_mul_mirror_eq_zero (J := J i) (J' := J' i) ?_ ?_ (hJJ i iO) (hRJ i iO)
      · rw [← Matrix.mul_assoc, hJY i iO, Matrix.mul_assoc, hJY i iO, ← Matrix.mul_assoc]
      · rw [← Matrix.mul_assoc, hJ2 i iO, Matrix.neg_mul]
    have z1 : (Y * Q).trace = 1 / 2 * Y.trace := by rw [hQ]; exact trace_mul_mirrorHalf t1
    have z2 : (Y * Q * (Y * Q)).trace = 1 / 2 * (Y * Y).trace := by
      have h : Y * Q * (Y * Q) = Y * Y * Q := by
        calc Y * Q * (Y * Q) = Y * (Q * Y) * Q := by simp only [Matrix.mul_assoc]
          _ = Y * Y * (Q * Q) := by rw [hQY]; simp only [Matrix.mul_assoc]
          _ = Y * Y * Q := by rw [hQQ]
      rw [h, hQ]; exact trace_mul_mirrorHalf t2
    have h := ih (fun j hj ↦ hJJ j (oO hj)) (fun j hj ↦ hRJ j (oO hj)) (fun j hj ↦ hRT j (oO hj))
      (fun j hj ↦ hRR j (oO hj)) (fun j hj k hk ↦ hJR j (oO hj) k (oO hk))
      (fun j hj k hk ↦ hRc j (oO hj) k (oO hk)) (Y * Q) hZ
      (fun j hj ↦ by
        rw [← Matrix.mul_assoc, hJY j (oO hj), Matrix.mul_assoc,
          ← hQc (hJR i iO j (oO hj) (ne hj)), ← Matrix.mul_assoc])
      (fun j hj ↦ by rw [← Matrix.mul_assoc, hJ2 j (oO hj), Matrix.neg_mul])
      (fun j hj ↦ by
        rw [← Matrix.mul_assoc, hRY j (oO hj), Matrix.mul_assoc, ← hQc (hRc i iO j (oO hj)),
          ← Matrix.mul_assoc])
    rw [z1, z2] at h
    rw [Finset.card_insert_of_notMem hi, pow_succ]
    generalize (1 / 2 : ℝ) ^ O.card = p at h ⊢
    linarith [(by ring : p * (1 / 2 * Y.trace) ^ 2 = 1 / 2 * (p * (1 / 2) * Y.trace ^ 2))]

end Mirrors

/-! ## The classes, each with one half for every odd side -/

section Classes

variable {n : ℕ}

/-- one half for each odd side of a pattern of signs -/
def oddWeight (f : Fin n → ZMod 2) : ℝ := ∏ i, if f i = 0 then 1 else 1 / 2

lemma oddWeight_zero : oddWeight (0 : Fin n → ZMod 2) = 1 := by simp [oddWeight]

lemma oddWeight_pos (f : Fin n → ZMod 2) : 0 < oddWeight f :=
  Finset.prod_pos fun i _ ↦ by split_ifs <;> norm_num

lemma oddWeight_eq_pow (f : Fin n → ZMod 2) :
    oddWeight f = (1 / 2) ^ (Finset.univ.filter fun i ↦ ¬ f i = 0).card := by
  unfold oddWeight
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]

/-- The signs of a half turn over all patterns, each with its weight: a product over the sides. -/
lemma sum_oddWeight_ch (d : Fin n → ZMod 2) :
    ∑ f : Fin n → ZMod 2, oddWeight f * ch f d = ∏ i, (1 + 1 / 2 * sg (d i)) := by
  have h1 : ∀ f : Fin n → ZMod 2, oddWeight f * ch f d
      = ∏ i, (if f i = 0 then 1 else 1 / 2) * sg (f i * d i) := fun f ↦ by
    unfold oddWeight ch
    rw [Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum
    (f := fun i (a : ZMod 2) ↦ (if a = 0 then (1 : ℝ) else 1 / 2) * sg (a * d i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu, Finset.sum_pair (by decide), ite_eq_left rfl,
    ite_eq_right (by decide : ¬ (1 : ZMod 2) = 0), zero_mul, one_mul, sg_zero, one_mul]

lemma sum_oddWeight : ∑ f : Fin n → ZMod 2, oddWeight f = (3 / 2) ^ n := by
  have h := sum_oddWeight_ch (0 : Fin n → ZMod 2)
  simp_rw [ch_zero_right, mul_one, Pi.zero_apply, sg_zero] at h
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The weighted squares of the signed sums, as a form whose kernel is positive. -/
lemma sum_oddWeight_sq (D : (Fin n → ZMod 2) → ℝ) :
    ∑ f : Fin n → ZMod 2, oddWeight f * (∑ h, ch f h * D h) ^ 2
      = ∑ h, ∑ k, D h * D k * ∏ i, (1 + 1 / 2 * sg ((h + k) i)) := by
  calc ∑ f : Fin n → ZMod 2, oddWeight f * (∑ h, ch f h * D h) ^ 2
      = ∑ f : Fin n → ZMod 2, ∑ h, ∑ k, D h * D k * (oddWeight f * ch f (h + k)) := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ch_add_right]; ring
    _ = ∑ h, ∑ k, ∑ f : Fin n → ZMod 2, D h * D k * (oddWeight f * ch f (h + k)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum, sum_oddWeight_ch]

lemma sum_oddWeight_sq_le {D E : (Fin n → ZMod 2) → ℝ} (h : ∀ k, |D k| ≤ E k) :
    ∑ f : Fin n → ZMod 2, oddWeight f * (∑ k, ch f k * D k) ^ 2
      ≤ ∑ f : Fin n → ZMod 2, oddWeight f * (∑ k, ch f k * E k) ^ 2 := by
  rw [sum_oddWeight_sq, sum_oddWeight_sq]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ ↦ ?_)
  · calc D k * D l ≤ |D k * D l| := le_abs_self _
      _ = |D k| * |D l| := abs_mul _ _
      _ ≤ E k * E l := mul_le_mul (h k) (h l) (abs_nonneg _) ((abs_nonneg _).trans (h k))
  · rcases sg_eq ((k + l) i) with h1 | h1 <;> rw [h1] <;> norm_num

/-- the value of the form when the straight box has the total `u` and every turned one `v` -/
def classForm (n : ℕ) (u v : ℝ) : ℝ := (u + (2 ^ n - 1) * v) ^ 2 + ((3 / 2) ^ n - 1) * (u - v) ^ 2

lemma sum_oddWeight_const (u v : ℝ) :
    ∑ f : Fin n → ZMod 2, oddWeight f * (∑ h : Fin n → ZMod 2, ch f h * if h = 0 then u else v) ^ 2
      = classForm n u v := by
  have h1 : ∀ f : Fin n → ZMod 2, ∑ h : Fin n → ZMod 2, ch f h * (if h = 0 then u else v)
      = u - v + if f = 0 then 2 ^ n * v else 0 := by
    intro f
    have h2 : ∀ h : Fin n → ZMod 2, ch f h * (if h = 0 then u else v)
        = ch f h * v + if h = 0 then u - v else 0 := by
      intro h
      by_cases hh : h = 0
      · rw [ite_eq_left hh, ite_eq_left hh, hh, ch_zero_right]; ring
      · rw [ite_eq_right hh, ite_eq_right hh, add_zero]
    simp_rw [h2]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_ch,
      Finset.sum_ite_eq' Finset.univ (0 : Fin n → ZMod 2), ite_eq_left (Finset.mem_univ _)]
    by_cases hf : f = 0
    · rw [ite_eq_left hf, ite_eq_left hf]; ring
    · rw [ite_eq_right hf, ite_eq_right hf]; ring
  have h3 : ∀ f : Fin n → ZMod 2, oddWeight f * (u - v + if f = 0 then 2 ^ n * v else 0) ^ 2
      = oddWeight f * (u - v) ^ 2
        + if f = 0 then (u - v + 2 ^ n * v) ^ 2 - (u - v) ^ 2 else 0 := by
    intro f
    by_cases hf : f = 0
    · rw [ite_eq_left hf, ite_eq_left hf, hf, oddWeight_zero]; ring
    · rw [ite_eq_right hf, ite_eq_right hf, add_zero, add_zero]
  simp_rw [h1, h3]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_oddWeight,
    Finset.sum_ite_eq' Finset.univ (0 : Fin n → ZMod 2), ite_eq_left (Finset.mem_univ _)]
  unfold classForm; ring

lemma classForm_nonneg (u v : ℝ) : 0 ≤ classForm n u v := by
  have h1 : (1 : ℝ) ≤ (3 / 2) ^ n := one_le_pow₀ (by norm_num)
  unfold classForm
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))

lemma classForm_smul (l u v : ℝ) : classForm n (l * u) (l * v) = l ^ 2 * classForm n u v := by
  unfold classForm; ring

lemma classForm_mono {u v u' v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huu : u ≤ u') (hvv : v ≤ v') :
    classForm n u v ≤ classForm n u' v' := by
  have e : ∀ s t : ℝ, classForm n s t = (3 / 2) ^ n * s ^ 2 + 2 * (2 ^ n - (3 / 2) ^ n) * (s * t)
      + ((2 ^ n - 1) ^ 2 + ((3 / 2) ^ n - 1)) * t ^ 2 := by
    intro s t; unfold classForm; ring
  have h1 : (1 : ℝ) ≤ (3 / 2) ^ n := one_le_pow₀ (by norm_num)
  have h2 : ((3 : ℝ) / 2) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have c2 : (0 : ℝ) ≤ 2 * (2 ^ n - (3 / 2) ^ n) := by linarith
  have c3 : (0 : ℝ) ≤ (2 ^ n - 1) ^ 2 + ((3 / 2) ^ n - 1) :=
    add_nonneg (sq_nonneg _) (by linarith)
  rw [e, e]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huu 2) (by linarith))
    (mul_le_mul_of_nonneg_left (mul_le_mul huu hvv hv (hu.trans huu)) c2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvv 2) c3)

/-- The sum over one class from the signed sums over all half turns. -/
lemma signed_class {J : Type*} [Fintype J] (w : J → ℝ) (e : J → Fin n → ZMod 2)
    (f : Fin n → ZMod 2) :
    ∑ h : Fin n → ZMod 2, ch f h * ∑ j, ch (e j) h * w j = 2 ^ n * ∑ j with e j = f, w j := by
  have h1 : ∀ h : Fin n → ZMod 2, ch f h * ∑ j, ch (e j) h * w j
      = ∑ j, ch (f + e j) h * w j := by
    intro h
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_add_left]; ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, sum_ch]
  by_cases h : e j = f
  · rw [ite_eq_left ((add_eq_zero_iff_same f (e j)).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h2 ↦ h ((add_eq_zero_iff_same f (e j)).mp h2)), ite_eq_right h, zero_mul]

/-- **THE SQUARES FROM THE TOTALS, CLASS AFTER CLASS.** On the class `f` the squares have at most
`(1/2) ^ p` times the square of the sum, `p` the number of the odd sides of `f`. The sum has at most
the absolute value `u`, every other signed sum at most `v`. -/
theorem sum_sq_le_classForm {J : Type*} [Fintype J] (w : J → ℝ) (e : J → Fin n → ZMod 2)
    (hw : ∀ f : Fin n → ZMod 2,
      ∑ j with e j = f, w j ^ 2 ≤ oddWeight f * (∑ j with e j = f, w j) ^ 2)
    {u v : ℝ} (h0 : |∑ j, w j| ≤ u)
    (h1 : ∀ h : Fin n → ZMod 2, h ≠ 0 → |∑ j, ch (e j) h * w j| ≤ v) :
    (2 ^ n) ^ 2 * ∑ j, w j ^ 2 ≤ classForm n u v := by
  calc (2 ^ n) ^ 2 * ∑ j, w j ^ 2
      = (2 ^ n) ^ 2 * ∑ f, ∑ j with e j = f, w j ^ 2 := by
        rw [Finset.sum_fiberwise Finset.univ e (fun j ↦ w j ^ 2)]
    _ ≤ (2 ^ n) ^ 2 * ∑ f, oddWeight f * (∑ j with e j = f, w j) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦ hw f) (sq_nonneg _)
    _ = ∑ f, oddWeight f * (∑ h, ch f h * ∑ j, ch (e j) h * w j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [signed_class w e f]; ring
    _ ≤ ∑ f : Fin n → ZMod 2,
          oddWeight f * (∑ h : Fin n → ZMod 2, ch f h * if h = 0 then u else v) ^ 2 := by
        refine sum_oddWeight_sq_le fun h ↦ ?_
        by_cases hh : h = 0
        · rw [ite_eq_left hh, hh]
          simp_rw [ch_zero_right, one_mul]
          exact h0
        · rw [ite_eq_right hh]
          exact h1 h hh
    _ = classForm n u v := sum_oddWeight_const u v

/-- The property of the classes passes to unions of classes. -/
lemma squares_of_classes {J' : Type*} [Fintype J'] {m : ℕ} (x : (Fin n → ZMod 2) × J' → ℝ)
    (hx : ∀ j, 0 ≤ x j) (φ : (Fin n → ZMod 2) → Fin m → ZMod 2) (f : Fin m → ZMod 2) {ω : ℝ}
    (hω : 0 ≤ ω) (h : ∀ e, φ e = f → ∑ i, x (e, i) ^ 2 ≤ ω * (∑ i, x (e, i)) ^ 2) :
    ∑ j with φ j.1 = f, x j ^ 2 ≤ ω * (∑ j with φ j.1 = f, x j) ^ 2 := by
  have key : ∀ g : (Fin n → ZMod 2) × J' → ℝ,
      ∑ j with φ j.1 = f, g j = ∑ e with φ e = f, ∑ i, g (e, i) := by
    intro g
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : φ e = f
    · rw [ite_eq_left he]
      exact Finset.sum_congr rfl fun i _ ↦ ite_eq_left he
    · rw [ite_eq_right he]
      exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right he
  rw [key, key]
  calc ∑ e with φ e = f, ∑ i, x (e, i) ^ 2
      ≤ ∑ e with φ e = f, ω * (∑ i, x (e, i)) ^ 2 :=
        Finset.sum_le_sum fun e he ↦ h e (Finset.mem_filter.mp he).2
    _ = ω * ∑ e with φ e = f, (∑ i, x (e, i)) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ω * (∑ e with φ e = f, ∑ i, x (e, i)) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hω
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun e _ ↦ Finset.sum_nonneg fun i _ ↦ hx _

end Classes

/-! ## The numbers of one doubling -/

section Numbers

variable {n : ℕ}

/-- **THE NUMBERS OF ONE DOUBLING.** `n` sides are doubled after it; `M` is the largest sum of the
levels under the top of the first slice, in units of the top. If that sum is `a ≤ M`, the slice
before the doubling has at most `r * a` for the sum of its levels under the top and `c * a ^ 2` for
the sum of their squares, and the slice after it at most `rr * a` and `cc * a ^ 2`. -/
structure Doubling (n : ℕ) (M r c rr cc : ℝ) : Prop where
  r_nonneg : 0 ≤ r
  c_nonneg : 0 ≤ c
  cc_nonneg : 0 ≤ cc
  small : c * M ^ 2 ≤ 1 / 20
  top : ((1 + r * M) ^ 2 - 1 + (2 ^ n - 1) * (c * M ^ 2)) * (1 + r * M) ^ 2 < 2 ^ n
  low : ((3 / 2) ^ n - 1) * ((1 + r * M) ^ 2 - 1 + (2 ^ n - 1) * (c * M ^ 2)) ^ 2 < (2 ^ n) ^ 2
  half : (1 + (c * M ^ 2) ^ 2) * (2 ^ n * ((1 + r * M) ^ 2 + (2 ^ n - 1) * (1 + c * M ^ 2))) ^ 2
    ≤ 3 / 2 * ((2 ^ n) ^ 2
      - ((3 / 2) ^ n - 1) * ((1 + r * M) ^ 2 - 1 + (2 ^ n - 1) * (c * M ^ 2)) ^ 2) ^ 2
  branch : classForm n ((2 * r + r ^ 2 * M) * M + (1 + r * M) ^ 2 / 2 * (1 / 2))
    ((c + c ^ 2 * M ^ 2 / 2) * M * M + (1 + c * M ^ 2) / 2 * (1 / 2)) < (2 ^ n) ^ 2 * (1 / 2)
  squares : classForm n (2 * r + r ^ 2 * M + (1 + r * M) ^ 2 / 2 * (cc * M))
    ((c + c ^ 2 * M ^ 2 / 2) * M + (1 + c * M ^ 2) / 2 * (cc * M)) ≤ (2 ^ n) ^ 2 * cc
  sum : 2 * r + r ^ 2 * M + (1 + r * M) ^ 2 / 2 * (cc * M) ≤ rr

/-- One doubling of a side of the slice, in numbers. -/
lemma num_step_mirrors {a r c rr cc R q M : ℝ} (D : Doubling n M r c rr cc) (ha0 : 0 ≤ a)
    (haM : a ≤ M) (hR0 : 0 ≤ R) (hq0 : 0 ≤ q) (hq2 : q ≤ 1 / 2)
    (h1 : (1 + R) ^ 2 ≤ (1 + q) * (1 + r * a) ^ 4)
    (h2 : (2 ^ n) ^ 2 * q
      ≤ classForm n R (c * a ^ 2 + (c * a ^ 2) ^ 2 / 2 + q / 2 * (1 + c * a ^ 2))) :
    q ≤ cc * a ^ 2 ∧ R ≤ rr * a := by
  have hr := D.r_nonneg
  have hc := D.c_nonneg
  have hcc := D.cc_nonneg
  have hM : 0 ≤ M := ha0.trans haM
  obtain ⟨e4, e5⟩ := linear_parts hr hc ha0 haM hq0 (reach hq0 h1)
  obtain ⟨m, hm⟩ : ∃ m, m = c * a ^ 2 + (c * a ^ 2) ^ 2 / 2 + q / 2 * (1 + c * a ^ 2) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have g3 := D.branch
  have g1 := D.squares
  have g4 := D.sum
  obtain ⟨A0, dA0⟩ : ∃ A0, A0 = 2 * r + r ^ 2 * M := ⟨_, rfl⟩
  obtain ⟨B0, dB0⟩ : ∃ B0, B0 = (1 + r * M) ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨A1, dA1⟩ : ∃ A1, A1 = (c + c ^ 2 * M ^ 2 / 2) * M := ⟨_, rfl⟩
  obtain ⟨B1, dB1⟩ : ∃ B1, B1 = (1 + c * M ^ 2) / 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A0 := by rw [dA0]; positivity
  have hB0 : 0 ≤ B0 := by rw [dB0]; positivity
  have hA1 : 0 ≤ A1 := by rw [dA1]; positivity
  have hB1 : 0 ≤ B1 := by rw [dB1]; positivity
  rw [← dA0, ← dB0] at e4 g4
  rw [← hm, ← dA1, ← dB1] at e5
  rw [← dA0, ← dB0, ← dA1, ← dB1] at g1 g3
  rw [← hm] at h2
  clear dA0 dB0 dA1 dB1 h1 hm
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (2 ^ n) ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  rw [← hK] at h2 g1 g3
  -- the form is of the second degree
  have pol : ∀ y : ℝ, classForm n (A0 * a + B0 * y) (A1 * a + B1 * y)
      = classForm n B0 B1 * y ^ 2 + (classForm n (A0 + B0) (A1 + B1) - classForm n A0 A1
        - classForm n B0 B1) * a * y + classForm n A0 A1 * a ^ 2 := by
    intro y; unfold classForm; ring
  obtain ⟨α, hα⟩ : ∃ α, α = classForm n B0 B1 / K := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (classForm n (A0 + B0) (A1 + B1) - classForm n A0 A1
    - classForm n B0 B1) * a / K := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = classForm n A0 A1 * a ^ 2 / K := ⟨_, rfl⟩
  have F : ∀ y : ℝ, α * y ^ 2 + β * y + γ
      = classForm n (A0 * a + B0 * y) (A1 * a + B1 * y) / K := by
    intro y; rw [pol, hα, hβ, hγ]; ring
  have hα0 : 0 ≤ α := by rw [hα]; exact div_nonneg (classForm_nonneg _ _) hK0.le
  have r1 : q ≤ cc * a ^ 2 := by
    refine small_branch (α := α) (β := β) (γ := γ) hα0 hq2 ?_ ?_ ?_
    · rw [F, le_div_iff₀ hK0]
      have h3 := classForm_mono (n := n) hR0 hm0 e4 e5
      linarith
    · rw [F, div_lt_iff₀ hK0]
      have h3 : classForm n (A0 * a + B0 * (1 / 2)) (A1 * a + B1 * (1 / 2))
          ≤ classForm n (A0 * M + B0 * (1 / 2)) (A1 * M + B1 * (1 / 2)) :=
        classForm_mono (by positivity) (by positivity)
          (by linarith [mul_le_mul_of_nonneg_left haM hA0])
          (by linarith [mul_le_mul_of_nonneg_left haM hA1])
      linarith
    · rw [F, div_le_iff₀ hK0]
      have h3 : classForm n (A0 * a + B0 * (cc * a ^ 2)) (A1 * a + B1 * (cc * a ^ 2))
          = a ^ 2 * classForm n (A0 + B0 * (cc * a)) (A1 + B1 * (cc * a)) := by
        rw [← classForm_smul]
        congr 1 <;> ring
      have h5 : cc * a ≤ cc * M := mul_le_mul_of_nonneg_left haM hcc
      have h4 : classForm n (A0 + B0 * (cc * a)) (A1 + B1 * (cc * a)) ≤ K * cc :=
        (classForm_mono (by positivity) (by positivity)
          (by linarith [mul_le_mul_of_nonneg_left h5 hB0])
          (by linarith [mul_le_mul_of_nonneg_left h5 hB1])).trans g1
      rw [h3]
      linarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg a),
        (by ring : a ^ 2 * (K * cc) = cc * a ^ 2 * K)]
  refine ⟨r1, e4.trans ?_⟩
  have t6 : B0 * q ≤ B0 * (cc * M) * a := by
    calc B0 * q ≤ B0 * (cc * a ^ 2) := mul_le_mul_of_nonneg_left r1 hB0
      _ = B0 * (cc * a) * a := by ring
      _ ≤ B0 * (cc * M) * a := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haM hcc) hB0) ha0
  have t7 : (A0 + B0 * (cc * M)) * a ≤ rr * a := mul_le_mul_of_nonneg_right g4 ha0
  linarith [(by ring : (A0 + B0 * (cc * M)) * a = A0 * a + B0 * (cc * M) * a)]

/-- What a comparison says about the levels of the first slice: `a` is the sum of the levels under
the top, `q` that of their squares. -/
lemma start_mirrors {a q A : ℝ} (ha0 : 0 ≤ a) (hq0 : 0 ≤ q) (hqa : q ≤ a) (hqa2 : q ≤ a ^ 2)
    (hA : A = 2 * Real.log (1 + a) - Real.log (1 + q)) :
    2 * a - 2 * a ^ 2 ≤ A ∧ (A ≤ 31 / 200 → a ≤ 845 / 10000) ∧
      (A ≤ 1 / 10 → a ≤ 5275 / 100000) := by
  have h1 : 2 * a / (a + 2) ≤ Real.log (1 + a) := Real.le_log_one_add_of_nonneg ha0
  have h2 : Real.log (1 + q) ≤ Real.log (1 + a) := Real.log_le_log (by linarith) (by linarith)
  have h3 : Real.log (1 + q) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + q by linarith); linarith
  have h6 : 4 * a / (a + 2) - a ^ 2 ≤ A := by
    have : 4 * a / (a + 2) = 2 * (2 * a / (a + 2)) := by ring
    rw [this, hA]; linarith
  refine ⟨?_, fun hA1 ↦ ?_, fun hA1 ↦ ?_⟩
  · have h9 : 2 * a - a ^ 2 ≤ 4 * a / (a + 2) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [pow_nonneg ha0 3]
    linarith
  · have h4 : a ≤ 169 / 1000 := by
      have h5 : 2 * a / (a + 2) ≤ 31 / 200 := by linarith
      rw [div_le_iff₀ (by linarith)] at h5; linarith
    have h8 : 4 * a / (a + 2) ≤ 31 / 200 + a ^ 2 := by linarith
    rw [div_le_iff₀ (by linarith)] at h8
    by_contra hcon; push Not at hcon
    have s : 0 ≤ a - 845 / 10000 := by linarith
    have w : 0 ≤ 169 / 1000 - a := by linarith
    nlinarith [mul_nonneg s w, mul_nonneg (mul_nonneg s w) ha0]
  · have h4 : a ≤ 106 / 1000 := by
      have h5 : 2 * a / (a + 2) ≤ 1 / 10 := by linarith
      rw [div_le_iff₀ (by linarith)] at h5; linarith
    have h8 : 4 * a / (a + 2) ≤ 1 / 10 + a ^ 2 := by linarith
    rw [div_le_iff₀ (by linarith)] at h8
    by_contra hcon; push Not at hcon
    have s : 0 ≤ a - 5275 / 100000 := by linarith
    have w : 0 ≤ 106 / 1000 - a := by linarith
    nlinarith [mul_nonneg s w, mul_nonneg (mul_nonneg s w) ha0]

/-- The doubling of the time under the bar `31/200`, in numbers. -/
lemma last_mirrors {a A : ℝ} (ha0 : 0 ≤ a) (haM : a ≤ 845 / 10000) (hA : 2 * a - 2 * a ^ 2 ≤ A) :
    2 * Real.log (1 + 1104 / 100 * a ^ 2) ≤ 32 / 5 * A ^ 2 := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1104 / 100 * a ^ 2 := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have h5 : 0 < 1 + u := by linarith
  have h2 : 2 * Real.log (1 + u) ≤ (1 + u) - (1 + u)⁻¹ := by
    have h3 := Real.self_le_sinh_iff.mpr (Real.log_nonneg (show (1 : ℝ) ≤ 1 + u by linarith))
    rw [Real.sinh_log h5] at h3
    linarith
  have hs : 0 ≤ 845 / 10000 - a := by linarith
  have h7 : 0 ≤ 128 / 5 * (1 - a) ^ 2 * (1 + 1104 / 100 * a ^ 2) - 2208 / 100
      - (1104 / 100) ^ 2 * a ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg a) hs, sq_nonneg (a ^ 2), sq_nonneg (845 / 10000 - a)]
  have h4 : (1 + u) - (1 + u)⁻¹ ≤ 32 / 5 * (2 * a - 2 * a ^ 2) ^ 2 := by
    have h6 : (1 + u) - (1 + u)⁻¹ = u * (2 + u) / (1 + u) := by
      rw [eq_div_iff h5.ne', sub_mul, inv_mul_cancel₀ h5.ne']; ring
    rw [h6, div_le_iff₀ h5, hu]
    have h8 : 32 / 5 * (2 * a - 2 * a ^ 2) ^ 2 * (1 + 1104 / 100 * a ^ 2)
        - 1104 / 100 * a ^ 2 * (2 + 1104 / 100 * a ^ 2)
        = a ^ 2 * (128 / 5 * (1 - a) ^ 2 * (1 + 1104 / 100 * a ^ 2) - 2208 / 100
          - (1104 / 100) ^ 2 * a ^ 2) := by ring
    linarith [mul_nonneg (sq_nonneg a) h7]
  have h9 : 0 ≤ 2 * a - 2 * a ^ 2 := by nlinarith
  have h10 : (2 * a - 2 * a ^ 2) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ h9 hA 2
  linarith

/-- The doubling of the time for a box at a tenth, in numbers. -/
lemma last_mirrors_low {a : ℝ} (ha0 : 0 ≤ a) (haM : a ≤ 5275 / 100000) :
    2 * Real.log (1 + 6326 / 1000 * a ^ 2) ≤ 35 / 1000 := by
  have h0 : 6326 / 1000 * a ^ 2 ≤ 17603 / 1000000 := by
    calc 6326 / 1000 * a ^ 2 ≤ 6326 / 1000 * (5275 / 100000) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  have h1 : Real.log (1 + 6326 / 1000 * a ^ 2) ≤ Real.log (1 + 17603 / 1000000) :=
    Real.log_le_log (by positivity) (by linarith)
  have h5 : (0 : ℝ) < 1 + 17603 / 1000000 := by norm_num
  have h2 : 2 * Real.log (1 + 17603 / 1000000) ≤
      (1 + 17603 / 1000000 : ℝ) - (1 + 17603 / 1000000 : ℝ)⁻¹ := by
    have h3 := Real.self_le_sinh_iff.mpr
      (Real.log_nonneg (show (1 : ℝ) ≤ 1 + 17603 / 1000000 by norm_num))
    rw [Real.sinh_log h5] at h3
    linarith
  have h4 : (1 + 17603 / 1000000 : ℝ) - (1 + 17603 / 1000000 : ℝ)⁻¹ ≤ 35 / 1000 := by norm_num
  linarith

lemma wide_one : Doubling 1 (845 / 10000) 1 1 (2178 / 1000) (1880 / 1000) := by
  constructor <;> norm_num [classForm]

lemma wide_two :
    Doubling 2 (845 / 10000) (2178 / 1000) (1880 / 1000) (4991 / 1000) (3932 / 1000) := by
  constructor <;> norm_num [classForm]

lemma wide_three :
    Doubling 3 (845 / 10000) (4991 / 1000) (3932 / 1000) (13040 / 1000) (1104 / 100) := by
  constructor <;> norm_num [classForm]

lemma low_one : Doubling 1 (5275 / 100000) 1 1 (2103 / 1000) (1714 / 1000) := by
  constructor <;> norm_num [classForm]

lemma low_two :
    Doubling 2 (5275 / 100000) (2103 / 1000) (1714 / 1000) (4541 / 1000) (3091 / 1000) := by
  constructor <;> norm_num [classForm]

lemma low_three :
    Doubling 3 (5275 / 100000) (4541 / 1000) (3091 / 1000) (10430 / 1000) (6326 / 1000) := by
  constructor <;> norm_num [classForm]

end Numbers

/-! ## One doubling of a side -/

section Step

/-- With the signs that a half turn brings, the sum of the squares of the levels stays near the
square of the top. -/
lemma signed_near {J' : Type*} [Fintype J'] {y s : J' → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    {i0 : J'} {κ : ℝ} (hκ : ∑ i, y i ^ 2 ≤ y i0 ^ 2 * (1 + κ)) (hκ1 : κ < 1) (hpos : 0 < y i0)
    (h0 : 0 < ∑ i, s i * y i ^ 2) :
    |∑ i, s i * y i ^ 2 - y i0 ^ 2| ≤ y i0 ^ 2 * κ := by
  classical
  have h5 : 0 < y i0 ^ 2 := by positivity
  have uy : ∑ i ∈ univ.erase i0, y i ^ 2 ≤ y i0 ^ 2 * κ := by
    have := under_top (fun i ↦ y i ^ 2) i0
    linarith [(by ring : y i0 ^ 2 * (1 + κ) = y i0 ^ 2 + y i0 ^ 2 * κ)]
  have h1 := under_top (fun i ↦ s i * y i ^ 2) i0
  have h2 : |∑ i ∈ univ.erase i0, s i * y i ^ 2| ≤ y i0 ^ 2 * κ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) uy)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hs i with h3 | h3 <;> rw [h3] <;> simp
  rcases hs i0 with h3 | h3
  · have h4 : ∑ i, s i * y i ^ 2 - y i0 ^ 2 = ∑ i ∈ univ.erase i0, s i * y i ^ 2 := by
      rw [h1, h3]; ring
    rw [h4]
    exact h2
  · exfalso
    have h4 := (abs_le.mp h2).2
    rw [h1, h3] at h0
    linarith [mul_lt_mul_of_pos_left hκ1 h5]

/-- The fourth powers of the levels against the fourth power of the top. -/
lemma fourth_near {J' : Type*} [Fintype J'] {y : J' → ℝ} {i0 : J'} {κ : ℝ}
    (hκ : ∑ i, y i ^ 2 ≤ y i0 ^ 2 * (1 + κ)) :
    (y i0 ^ 2) ^ 2 ≤ ∑ i, y i ^ 4 ∧ ∑ i, y i ^ 4 ≤ (y i0 ^ 2) ^ 2 * (1 + κ ^ 2) := by
  classical
  have uy : ∑ i ∈ univ.erase i0, y i ^ 2 ≤ y i0 ^ 2 * κ := by
    have := under_top (fun i ↦ y i ^ 2) i0
    linarith [(by ring : y i0 ^ 2 * (1 + κ) = y i0 ^ 2 + y i0 ^ 2 * κ)]
  have uy0 : 0 ≤ ∑ i ∈ univ.erase i0, y i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  constructor
  · refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i ↦ y i ^ 4)
      (fun i _ ↦ by positivity) (mem_univ i0))
    ring
  · have h1 := under_top (fun i ↦ y i ^ 4) i0
    have h2 : ∑ i ∈ univ.erase i0, y i ^ 4 ≤ (∑ i ∈ univ.erase i0, y i ^ 2) ^ 2 := by
      refine le_trans (le_of_eq ?_) (Finset.sum_sq_le_sq_sum_of_nonneg (s := univ.erase i0)
        (f := fun i ↦ y i ^ 2) (fun i _ ↦ sq_nonneg _))
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h4 : (∑ i ∈ univ.erase i0, y i ^ 2) ^ 2 ≤ (y i0 ^ 2 * κ) ^ 2 :=
      pow_le_pow_left₀ uy0 uy 2
    rw [h1]
    linarith [(by ring : (y i0 ^ 2) ^ 2 * (1 + κ ^ 2) = y i0 ^ 4 + (y i0 ^ 2 * κ) ^ 2)]

/-- **THE TOP HAS THE SIGNS `+`, AND ITS SQUARE IS AT LEAST TWO THIRDS OF THE SUM OF THE SQUARES.**
`y`: the levels of the smaller slice, `x`: those of the slice with one side more doubled, each with
its signs under the half turns. The sum over a class is a mean of the totals, and all totals but
that of the straight box are near the square of the top of the smaller slice. -/
theorem top_of_doubled {J J' : Type*} [Fintype J] [Fintype J'] {n : ℕ} (x : J → ℝ) (y : J' → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ i, 0 ≤ y i) (e : J → Fin n → ZMod 2)
    (hsq : ∑ j, x j ^ 2 = ∑ i, y i ^ 4) (hlin : ∑ j, x j ≤ (∑ i, y i) ^ 2)
    (hskew : ∀ h : Fin n → ZMod 2, h ≠ 0 → ∃ s : J' → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * y i ^ 2 ∧ ∑ j, ch (e j) h * x j = ∑ i, s i * y i ^ 2)
    (hcls : ∀ f : Fin n → ZMod 2,
      ∑ j with e j = f, x j ^ 2 ≤ oddWeight f * (∑ j with e j = f, x j) ^ 2)
    {i0 : J'} (hpos : 0 < y i0) {M r c rr cc : ℝ} (D : Doubling n M r c rr cc) (hM : 0 ≤ M)
    (hρ : ∑ i, y i ≤ y i0 * (1 + r * M)) (hκ : ∑ i, y i ^ 2 ≤ y i0 ^ 2 * (1 + c * M ^ 2)) :
    ∃ j0, 0 < x j0 ∧ e j0 = 0 ∧ ∑ j, x j ^ 2 ≤ 3 / 2 * x j0 ^ 2 := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, L = y i0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = c * M ^ 2 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (1 + r * M) ^ 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ n := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (3 / 2) ^ n := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = τ - 1 + (K - 1) * κ := ⟨_, rfl⟩
  have g1 := D.small
  have g2 := D.top
  have g3 := D.low
  have g4 := D.half
  rw [← hκd] at g1 hκ
  rw [← hκd, ← hτ, ← hK, ← hs] at g2
  rw [← hκd, ← hτ, ← hK, ← hw, ← hs] at g3 g4
  have hκ0 : 0 ≤ κ := by rw [hκd]; exact mul_nonneg D.c_nonneg (sq_nonneg M)
  have hτ1 : 1 ≤ τ := by
    rw [hτ]; exact one_le_pow₀ (by linarith [mul_nonneg D.r_nonneg hM])
  have hK1 : 1 ≤ K := by rw [hK]; exact one_le_pow₀ (by norm_num)
  have hs0 : 0 ≤ s := by rw [hs]; linarith [mul_nonneg (sub_nonneg.mpr hK1) hκ0]
  have hL0 : 0 < L := by rw [hL]; positivity
  -- the squares, the sum and the signed sums of the larger slice
  obtain ⟨k1, k2⟩ := fourth_near hκ
  rw [← hsq, ← hL] at k1 k2
  have k3 : ∑ j, x j ≤ L * τ := by
    have h1 : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ ↦ hy i
    refine hlin.trans ((pow_le_pow_left₀ h1 hρ 2).trans (le_of_eq ?_))
    rw [hL, hτ]; ring
  have near : ∀ h : Fin n → ZMod 2, h ≠ 0 → |∑ j, ch (e j) h * x j - L| ≤ L * κ := by
    intro h hh
    obtain ⟨t, ht, ht0, htE⟩ := hskew h hh
    rw [htE, hL]
    exact signed_near ht hκ (by linarith) hpos ht0
  -- the top of the larger slice
  have hsum2 : 0 < ∑ j, x j ^ 2 := lt_of_lt_of_le (pow_pos hL0 2) k1
  have hne : (univ : Finset J).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum2
    exact lt_irrefl _ hsum2
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image univ x hne
  have hj : ∀ j, x j ≤ x j0 := fun j ↦ hj0 j (mem_univ j)
  have m1 : ∑ j, x j ^ 2 ≤ x j0 * ∑ j, x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (hj j) (hx j)
  have hl0 : 0 < x j0 := by
    rcases (hx j0).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at m1
      exact absurd m1 (not_le.mpr hsum2)
  -- the sums over the classes
  obtain ⟨S, hS⟩ : ∃ S : (Fin n → ZMod 2) → ℝ, ∀ f, S f = ∑ j with e j = f, x j :=
    ⟨_, fun _ ↦ rfl⟩
  have hS0 : ∀ f, 0 ≤ S f := fun f ↦ by rw [hS]; exact Finset.sum_nonneg fun j _ ↦ hx j
  have hcard : ((univ.erase (0 : Fin n → ZMod 2)).card : ℝ) = K - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, Nat.cast_sub (Nat.one_le_two_pow), hK]
    push_cast; ring
  have u1 : ∀ f, f ≠ 0 → K * S f ≤ L * s := by
    intro f hf
    have h1 : K * S f = ∑ h : Fin n → ZMod 2, ch f h * (∑ j, ch (e j) h * x j - L) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, signed_class, ← Finset.sum_mul, sum_ch, ite_eq_right hf,
        zero_mul, sub_zero, hK, hS]
    have h2 : ∑ h : Fin n → ZMod 2, ch f h * (∑ j, ch (e j) h * x j - L)
        = ∑ j, x j - L
          + ∑ h ∈ univ.erase (0 : Fin n → ZMod 2), ch f h * (∑ j, ch (e j) h * x j - L) := by
      rw [under_top (fun h : Fin n → ZMod 2 ↦ ch f h * (∑ j, ch (e j) h * x j - L)) 0]
      simp_rw [ch_zero_right, one_mul]
    have h3 : ∑ h ∈ univ.erase (0 : Fin n → ZMod 2), ch f h * (∑ j, ch (e j) h * x j - L)
        ≤ ∑ _h ∈ univ.erase (0 : Fin n → ZMod 2), L * κ := by
      refine Finset.sum_le_sum fun h hh ↦ (le_abs_self _).trans ?_
      rw [abs_mul, abs_ch, one_mul]
      exact near h (Finset.ne_of_mem_erase hh)
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at h3
    rw [h1, h2, hs]
    linarith [(by ring : L * (τ - 1 + (K - 1) * κ) = L * τ - L + (K - 1) * (L * κ))]
  have u0 : K * S 0 ≤ L * (τ + (K - 1) * (1 + κ)) := by
    have h1 : K * S 0 = ∑ h : Fin n → ZMod 2, ∑ j, ch (e j) h * x j := by
      have h2 := signed_class x e 0
      have h3 : ∀ h : Fin n → ZMod 2, ch 0 h = 1 := fun h ↦ by rw [ch_symm, ch_zero_right]
      simp_rw [h3, one_mul] at h2
      rw [h2, hK, hS]
    have h2 : ∑ h : Fin n → ZMod 2, ∑ j, ch (e j) h * x j
        = ∑ j, x j + ∑ h ∈ univ.erase (0 : Fin n → ZMod 2), ∑ j, ch (e j) h * x j := by
      rw [under_top (fun h : Fin n → ZMod 2 ↦ ∑ j, ch (e j) h * x j) 0]
      simp_rw [ch_zero_right, one_mul]
    have h3 : ∑ h ∈ univ.erase (0 : Fin n → ZMod 2), ∑ j, ch (e j) h * x j
        ≤ ∑ _h ∈ univ.erase (0 : Fin n → ZMod 2), L * (1 + κ) := by
      refine Finset.sum_le_sum fun h hh ↦ ?_
      have h4 := (abs_le.mp (near h (Finset.ne_of_mem_erase hh))).2
      linarith
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at h3
    rw [h1, h2]
    linarith [(by ring : L * (τ + (K - 1) * (1 + κ)) = L * τ + (K - 1) * (L * (1 + κ)))]
  -- a top in an odd class would be too small
  have hvac : e j0 = 0 := by
    by_contra hf
    have h1 : x j0 ≤ S (e j0) := by
      rw [hS]
      exact Finset.single_le_sum (f := x) (fun j _ ↦ hx j)
        (Finset.mem_filter.mpr ⟨mem_univ j0, rfl⟩)
    have h2 : L ≤ x j0 * τ := by
      have h3 : L * L ≤ L * (x j0 * τ) := by
        calc L * L = L ^ 2 := by ring
          _ ≤ x j0 * ∑ j, x j := k1.trans m1
          _ ≤ x j0 * (L * τ) := mul_le_mul_of_nonneg_left k3 hl0.le
          _ = _ := by ring
      exact le_of_mul_le_mul_left h3 hL0
    have h4 : x j0 * K ≤ x j0 * (s * τ) := by
      calc x j0 * K = K * x j0 := mul_comm _ _
        _ ≤ K * S (e j0) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ L * s := u1 _ hf
        _ ≤ x j0 * τ * s := mul_le_mul_of_nonneg_right h2 hs0
        _ = _ := by ring
    exact absurd (le_of_mul_le_mul_left h4 hl0) (not_le.mpr g2)
  refine ⟨j0, hl0, hvac, ?_⟩
  -- the squares, class after class
  have v1 : K ^ 2 * ∑ j, x j ^ 2
      ≤ x j0 * L * (K * (τ + (K - 1) * (1 + κ))) + (w - 1) * (L * s) ^ 2 := by
    have h1 : ∀ f : Fin n → ZMod 2, K ^ 2 * ∑ j with e j = f, x j ^ 2
        ≤ oddWeight f * (L * s) ^ 2
          + if f = 0 then x j0 * L * (K * (τ + (K - 1) * (1 + κ))) - (L * s) ^ 2 else 0 := by
      intro f
      by_cases hf : f = 0
      · rw [ite_eq_left hf, hf, oddWeight_zero]
        have h2 : ∑ j with e j = 0, x j ^ 2 ≤ x j0 * S 0 := by
          rw [hS, Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ ↦ by
            rw [pow_two]; exact mul_le_mul_of_nonneg_right (hj j) (hx j)
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg K)
        have h4 : x j0 * K * (K * S 0) ≤ x j0 * K * (L * (τ + (K - 1) * (1 + κ))) :=
          mul_le_mul_of_nonneg_left u0 (mul_nonneg hl0.le (by linarith))
        linarith [(by ring : K ^ 2 * (x j0 * S 0) = x j0 * K * (K * S 0)),
          (by ring : x j0 * K * (L * (τ + (K - 1) * (1 + κ)))
            = x j0 * L * (K * (τ + (K - 1) * (1 + κ))))]
      · rw [ite_eq_right hf, add_zero]
        calc K ^ 2 * ∑ j with e j = f, x j ^ 2 ≤ K ^ 2 * (oddWeight f * S f ^ 2) := by
              rw [hS]; exact mul_le_mul_of_nonneg_left (hcls f) (sq_nonneg K)
          _ = oddWeight f * (K * S f) ^ 2 := by ring
          _ ≤ oddWeight f * (L * s) ^ 2 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (mul_nonneg (by linarith) (hS0 f)) (u1 f hf) 2)
              (oddWeight_pos f).le
    rw [← Finset.sum_fiberwise Finset.univ e (fun j ↦ x j ^ 2), Finset.mul_sum]
    refine (Finset.sum_le_sum fun f _ ↦ h1 f).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_oddWeight,
      Finset.sum_ite_eq' Finset.univ (0 : Fin n → ZMod 2), ite_eq_left (Finset.mem_univ _), hw]
    ring
  have v2 : L * (K ^ 2 - (w - 1) * s ^ 2) ≤ x j0 * (K * (τ + (K - 1) * (1 + κ))) := by
    have h1 : L * (L * (K ^ 2 - (w - 1) * s ^ 2))
        ≤ L * (x j0 * (K * (τ + (K - 1) * (1 + κ)))) := by
      have h2 := mul_le_mul_of_nonneg_left k1 (sq_nonneg K)
      linarith [(by ring : L * (L * (K ^ 2 - (w - 1) * s ^ 2))
          = K ^ 2 * L ^ 2 - (w - 1) * (L * s) ^ 2),
        (by ring : L * (x j0 * (K * (τ + (K - 1) * (1 + κ))))
          = x j0 * L * (K * (τ + (K - 1) * (1 + κ))))]
    exact le_of_mul_le_mul_left h1 hL0
  have g0 : 0 < K ^ 2 - (w - 1) * s ^ 2 := by linarith
  clear v1
  generalize K ^ 2 - (w - 1) * s ^ 2 = Z at v2 g0 g4
  generalize K * (τ + (K - 1) * (1 + κ)) = C at v2 g4
  have v3 : Z ^ 2 * ∑ j, x j ^ 2 ≤ Z ^ 2 * (3 / 2 * x j0 ^ 2) := by
    calc Z ^ 2 * ∑ j, x j ^ 2 ≤ Z ^ 2 * (L ^ 2 * (1 + κ ^ 2)) :=
          mul_le_mul_of_nonneg_left k2 (sq_nonneg Z)
      _ = (L * Z) ^ 2 * (1 + κ ^ 2) := by ring
      _ ≤ (x j0 * C) ^ 2 * (1 + κ ^ 2) := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg hL0.le g0.le) v2 2) (by positivity)
      _ = x j0 ^ 2 * ((1 + κ ^ 2) * C ^ 2) := by ring
      _ ≤ x j0 ^ 2 * (3 / 2 * Z ^ 2) := mul_le_mul_of_nonneg_left g4 (sq_nonneg _)
      _ = _ := by ring
  exact le_of_mul_le_mul_left v3 (pow_pos g0 2)

/-- **ONE DOUBLING OF ONE SIDE, WITH THE MIRRORS.** `y`: the levels of the smaller slice, `x`: those
of the slice with one side more doubled, each with its signs under the half turns; on every class
the squares have at most `(1/2) ^ p` times the square of the sum, `p` the number of its odd sides.
The bounds `r * a`, `c * a ^ 2` of the smaller slice become `rr * a`, `cc * a ^ 2`. -/
theorem one_doubling {J J' : Type*} [Fintype J] [Fintype J'] {n : ℕ} (x : J → ℝ) (y : J' → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ i, 0 ≤ y i) (e : J → Fin n → ZMod 2)
    (hsq : ∑ j, x j ^ 2 = ∑ i, y i ^ 4) (hlin : ∑ j, x j ≤ (∑ i, y i) ^ 2)
    (hskew : ∀ h : Fin n → ZMod 2, h ≠ 0 → ∃ s : J' → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * y i ^ 2 ∧ ∑ j, ch (e j) h * x j = ∑ i, s i * y i ^ 2)
    (hcls : ∀ f : Fin n → ZMod 2,
      ∑ j with e j = f, x j ^ 2 ≤ oddWeight f * (∑ j with e j = f, x j) ^ 2)
    {i0 : J'} (hpos : 0 < y i0) {a M r c rr cc : ℝ} (D : Doubling n M r c rr cc) (ha0 : 0 ≤ a)
    (haM : a ≤ M) (hρ : ∑ i, y i ≤ y i0 * (1 + r * a))
    (hκ : ∑ i, y i ^ 2 ≤ y i0 ^ 2 * (1 + c * a ^ 2)) :
    ∃ j0, 0 < x j0 ∧ ∑ j, x j ≤ x j0 * (1 + rr * a) ∧
      ∑ j, x j ^ 2 ≤ x j0 ^ 2 * (1 + cc * a ^ 2) := by
  classical
  have hr := D.r_nonneg
  have hc := D.c_nonneg
  have hM : 0 ≤ M := ha0.trans haM
  have haM2 : a ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ ha0 haM 2
  obtain ⟨j0, hl0, hvac0, h32⟩ := top_of_doubled x y hx hy e hsq hlin hskew hcls hpos D hM
    (hρ.trans (mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_left haM hr]) hpos.le))
    (hκ.trans (mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_left haM2 hc]) (sq_nonneg _)))
  refine ⟨j0, hl0, ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, l = x j0 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = y i0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = c * a ^ 2 := ⟨_, rfl⟩
  rw [← hl] at hl0 h32 ⊢
  rw [← hκd] at hκ
  have hL0 : 0 < L := by rw [hL]; positivity
  have hl2 : 0 < l ^ 2 := pow_pos hl0 2
  have hκ0 : 0 ≤ κ := by rw [hκd]; positivity
  have hκ1 : κ ≤ 1 / 20 := by
    rw [hκd]; exact (mul_le_mul_of_nonneg_left haM2 hc).trans D.small
  obtain ⟨k1, k2⟩ := fourth_near hκ
  rw [← hsq, ← hL] at k1 k2
  -- the sums in units of the top
  obtain ⟨R, hR⟩ : ∃ R, R = (∑ j, x j) / l - 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (∑ j, x j ^ 2) / l ^ 2 - 1 := ⟨_, rfl⟩
  have sR : ∑ j, x j = l * (1 + R) := by rw [hR]; field_simp; ring
  have sq2 : ∑ j, x j ^ 2 = l ^ 2 * (1 + q) := by rw [hq]; field_simp; ring
  have tR : ∑ j ∈ univ.erase j0, x j = l * R := by
    have := under_top x j0
    rw [sR, ← hl] at this
    linarith
  have tq : ∑ j ∈ univ.erase j0, x j ^ 2 = l ^ 2 * q := by
    have := under_top (fun j ↦ x j ^ 2) j0
    rw [sq2, ← hl] at this
    linarith
  have hR0 : 0 ≤ R := by
    have h1 : 0 ≤ l * R := by rw [← tR]; exact Finset.sum_nonneg fun j _ ↦ hx j
    exact nonneg_of_mul_nonneg_right h1 hl0
  have hq0 : 0 ≤ q := by
    have h1 : 0 ≤ l ^ 2 * q := by rw [← tq]; exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    exact nonneg_of_mul_nonneg_right h1 hl2
  have hq2 : q ≤ 1 / 2 := by
    have h1 : l ^ 2 * (1 + q) ≤ l ^ 2 * (3 / 2) := by rw [← sq2]; linarith
    linarith [le_of_mul_le_mul_left h1 hl2]
  -- the two tops against each other
  have k1' : L ^ 2 ≤ l ^ 2 * (1 + q) := by rw [← sq2]; exact k1
  have k2' : l ^ 2 ≤ L ^ 2 * (1 + κ ^ 2) := by
    refine le_trans ?_ k2
    rw [hl]
    exact Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun j _ ↦ sq_nonneg _) (mem_univ j0)
  have k3 : l * (1 + R) ≤ L * (1 + r * a) ^ 2 := by
    rw [← sR]
    have h1 : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ ↦ hy i
    refine hlin.trans ((pow_le_pow_left₀ h1 hρ 2).trans (le_of_eq ?_))
    rw [hL]; ring
  have k4 : (1 + R) ^ 2 ≤ (1 + q) * (1 + r * a) ^ 4 := by
    have h1 : l ^ 2 * (1 + R) ^ 2 ≤ l ^ 2 * ((1 + q) * (1 + r * a) ^ 4) := by
      calc l ^ 2 * (1 + R) ^ 2 = (l * (1 + R)) ^ 2 := by ring
        _ ≤ (L * (1 + r * a) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) k3 2
        _ = L ^ 2 * (1 + r * a) ^ 4 := by ring
        _ ≤ l ^ 2 * (1 + q) * (1 + r * a) ^ 4 :=
            mul_le_mul_of_nonneg_right k1' (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h1 hl2
  have k6 : L ≤ l * (1 + q / 2) := by
    have h1 : L ^ 2 ≤ (l * (1 + q / 2)) ^ 2 := by
      calc L ^ 2 ≤ l ^ 2 * (1 + q) := k1'
        _ ≤ l ^ 2 * (1 + q / 2) ^ 2 := mul_le_mul_of_nonneg_left (by
            linarith [sq_nonneg q, (by ring : (1 + q / 2) ^ 2 = 1 + q + q ^ 2 / 4)]) hl2.le
        _ = _ := by ring
    exact le_of_sq_le_sq h1 (by positivity)
  have k7 : l * (1 - κ ^ 2 / 2) ≤ L := by
    have h0 : (1 - κ ^ 2 / 2) ^ 2 * (1 + κ ^ 2) ≤ 1 := by
      have h2 : (1 - κ ^ 2 / 2) ^ 2 * (1 + κ ^ 2) = 1 - κ ^ 4 * (3 / 4 - κ ^ 2 / 4) := by ring
      rw [h2]
      have h3 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ0 (by linarith)
      have h4 : 0 ≤ κ ^ 4 * (3 / 4 - κ ^ 2 / 4) := mul_nonneg (by positivity) (by linarith)
      linarith
    have h1 : (l * (1 - κ ^ 2 / 2)) ^ 2 ≤ L ^ 2 := by
      calc (l * (1 - κ ^ 2 / 2)) ^ 2 = l ^ 2 * (1 - κ ^ 2 / 2) ^ 2 := by ring
        _ ≤ L ^ 2 * (1 + κ ^ 2) * (1 - κ ^ 2 / 2) ^ 2 :=
            mul_le_mul_of_nonneg_right k2' (sq_nonneg _)
        _ = L ^ 2 * ((1 - κ ^ 2 / 2) ^ 2 * (1 + κ ^ 2)) := by ring
        _ ≤ L ^ 2 * 1 := mul_le_mul_of_nonneg_left h0 (sq_nonneg L)
        _ = L ^ 2 := by ring
    exact le_of_sq_le_sq h1 hL0.le
  -- a box with a half turn weighs almost what the vacuum weighs
  obtain ⟨m, hm⟩ : ∃ m, m = κ + κ ^ 2 / 2 + q / 2 * (1 + κ) := ⟨_, rfl⟩
  have a3 : ∀ h : Fin n → ZMod 2, h ≠ 0 → |∑ j, ch (e j) h * x j - l| ≤ l * m := by
    intro h hh
    obtain ⟨t, ht, ht0, htE⟩ := hskew h hh
    have h0 := signed_near ht hκ (by linarith) hpos ht0
    rw [← hL, ← htE] at h0
    obtain ⟨h1, h2⟩ := abs_le.mp h0
    rw [abs_le]
    constructor
    · have h6 : l * (1 - κ ^ 2 / 2) * (1 - κ) ≤ L * (1 - κ) :=
        mul_le_mul_of_nonneg_right k7 (by linarith)
      have h8 : l * (κ + κ ^ 2 / 2 - κ ^ 3 / 2) ≤ l * m := by
        refine mul_le_mul_of_nonneg_left ?_ hl0.le
        have h9 : 0 ≤ q / 2 * (1 + κ) := by positivity
        have h10 : 0 ≤ κ ^ 3 := by positivity
        rw [hm]; linarith
      linarith [(by ring : l * (1 - κ ^ 2 / 2) * (1 - κ) - l
        = -(l * (κ + κ ^ 2 / 2 - κ ^ 3 / 2)))]
    · have h6 : L * (1 + κ) ≤ l * (1 + q / 2) * (1 + κ) :=
        mul_le_mul_of_nonneg_right k6 (by linarith)
      have h8 : l * (κ + q / 2 * (1 + κ)) ≤ l * m := by
        refine mul_le_mul_of_nonneg_left ?_ hl0.le
        rw [hm]; linarith [sq_nonneg κ]
      linarith [(by ring : l * (1 + q / 2) * (1 + κ) - l = l * (κ + q / 2 * (1 + κ)))]
  -- what lies under the top, class after class
  obtain ⟨w, hw⟩ : ∃ w : J → ℝ, ∀ j, w j = if j = j0 then 0 else x j := ⟨_, fun _ ↦ rfl⟩
  have hw0 : ∀ j, 0 ≤ w j := fun j ↦ by rw [hw]; split_ifs; exacts [le_rfl, hx j]
  have hwne : ∀ j, j ≠ j0 → w j = x j := fun j hj ↦ by rw [hw, ite_eq_right hj]
  have hwtop : w j0 = 0 := by rw [hw, ite_eq_left rfl]
  have b0 : ∀ f : Fin n → ZMod 2,
      ∑ j with e j = f, w j ^ 2 ≤ oddWeight f * (∑ j with e j = f, w j) ^ 2 := by
    intro f
    by_cases hf : f = 0
    · rw [hf, oddWeight_zero, one_mul]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hw0 j
    · have h1 : ∀ j ∈ Finset.univ.filter (fun j ↦ e j = f), w j = x j := by
        intro j hj
        refine hwne j fun h ↦ hf ?_
        rw [h] at hj
        exact (Finset.mem_filter.mp hj).2.symm.trans hvac0
      have h2 : ∑ j with e j = f, w j ^ 2 = ∑ j with e j = f, x j ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by rw [h1 j hj]
      rw [h2, Finset.sum_congr rfl h1]
      exact hcls f
  have b1 : ∑ j, w j ^ 2 = l ^ 2 * q := by
    have h1 := under_top (fun j ↦ w j ^ 2) j0
    have h2 : ∑ j ∈ univ.erase j0, w j ^ 2 = ∑ j ∈ univ.erase j0, x j ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hwne j (Finset.ne_of_mem_erase hj)]
    rw [h1, h2, tq, hwtop]; ring
  have b2 : ∀ h : Fin n → ZMod 2, ∑ j, ch (e j) h * w j = ∑ j, ch (e j) h * x j - l := by
    intro h
    have h1 := under_top (fun j ↦ ch (e j) h * w j) j0
    have h2 := under_top (fun j ↦ ch (e j) h * x j) j0
    have h3 : ∑ j ∈ univ.erase j0, ch (e j) h * w j = ∑ j ∈ univ.erase j0, ch (e j) h * x j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hwne j (Finset.ne_of_mem_erase hj)]
    rw [h1, h2, h3, hwtop, hvac0, ch_symm, ch_zero_right, hl]; ring
  have b4 : |∑ j, w j| ≤ l * R := by
    have h1 := b2 0
    simp_rw [ch_zero_right, one_mul] at h1
    have h2 : ∑ j, w j = l * R := by rw [h1, sR]; ring
    rw [h2, abs_of_nonneg (mul_nonneg hl0.le hR0)]
  have b3 := sum_sq_le_classForm w e b0 b4 fun h hh ↦ by rw [b2 h]; exact a3 h hh
  rw [b1, classForm_smul] at b3
  have b5 : (2 ^ n) ^ 2 * q ≤ classForm n R m := by
    have h1 : l ^ 2 * ((2 ^ n) ^ 2 * q) ≤ l ^ 2 * classForm n R m := by
      linarith [(by ring : l ^ 2 * ((2 ^ n) ^ 2 * q) = (2 ^ n) ^ 2 * (l ^ 2 * q))]
    exact le_of_mul_le_mul_left h1 hl2
  rw [hm, hκd] at b5
  obtain ⟨c1, c2⟩ := num_step_mirrors D ha0 haM hR0 hq0 hq2 k4 b5
  constructor
  · rw [sR]; exact mul_le_mul_of_nonneg_left (by linarith) hl0.le
  · rw [sq2]; exact mul_le_mul_of_nonneg_left (by linarith) hl2.le

end Step

/-! ## Three doublings of the slice, and the doubling of the time -/

section Law

/-- The levels of the first slice in units of the top. -/
lemma first_slice {J0 : Type*} [Fintype J0] (x0 : J0 → ℝ) (p0 : ∀ j, 0 ≤ x0 j)
    (hpos : 0 < ∑ j, x0 j) :
    ∃ i0, 0 < x0 i0 ∧ ∃ a q : ℝ, 0 ≤ a ∧ 0 ≤ q ∧ q ≤ a ∧ q ≤ a ^ 2 ∧
      ∑ j, x0 j = x0 i0 * (1 + a) ∧ ∑ j, x0 j ^ 2 = x0 i0 ^ 2 * (1 + q) ∧
      2 * Real.log (∑ j, x0 j) - Real.log (∑ j, x0 j ^ 2)
        = 2 * Real.log (1 + a) - Real.log (1 + q) := by
  classical
  have hne : (univ : Finset J0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image univ x0 hne
  have hl0 : 0 < x0 i0 := by
    by_contra hneg; push Not at hneg
    have : ∑ j, x0 j ≤ 0 := Finset.sum_nonpos fun j hj ↦ (hi0 j hj).trans hneg
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = (∑ j, x0 j) / x0 i0 - 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (∑ j, x0 j ^ 2) / x0 i0 ^ 2 - 1 := ⟨_, rfl⟩
  have sa : ∑ j, x0 j = x0 i0 * (1 + a) := by rw [ha]; field_simp; ring
  have s2 : ∑ j, x0 j ^ 2 = x0 i0 ^ 2 * (1 + q) := by rw [hq]; field_simp; ring
  have ta : ∑ j ∈ univ.erase i0, x0 j = x0 i0 * a := by
    have := under_top x0 i0
    rw [sa] at this
    linarith
  have tq : ∑ j ∈ univ.erase i0, x0 j ^ 2 = x0 i0 ^ 2 * q := by
    have := under_top (fun j ↦ x0 j ^ 2) i0
    rw [s2] at this
    linarith
  have ha0 : 0 ≤ a := by
    have h1 : 0 ≤ x0 i0 * a := by rw [← ta]; exact Finset.sum_nonneg fun j _ ↦ p0 j
    exact nonneg_of_mul_nonneg_right h1 hl0
  have hq0 : 0 ≤ q := by
    have h1 : 0 ≤ x0 i0 ^ 2 * q := by rw [← tq]; exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  have hqa : q ≤ a := by
    have h1 : x0 i0 ^ 2 * q ≤ x0 i0 * (x0 i0 * a) := by
      rw [← tq, ← ta, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right (hi0 j (mem_univ j)) (p0 j)
    have h2 : x0 i0 ^ 2 * q ≤ x0 i0 ^ 2 * a := by
      linarith [(by ring : x0 i0 * (x0 i0 * a) = x0 i0 ^ 2 * a)]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hqa2 : q ≤ a ^ 2 := by
    have h1 : x0 i0 ^ 2 * q ≤ x0 i0 ^ 2 * a ^ 2 := by
      rw [← tq]
      refine (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ p0 j).trans (le_of_eq ?_)
      rw [ta]; ring
    exact le_of_mul_le_mul_left h1 (by positivity)
  refine ⟨i0, hl0, a, q, ha0, hq0, hqa, hqa2, sa, s2, ?_⟩
  rw [sa, s2, Real.log_mul hl0.ne' (show (0 : ℝ) < 1 + a by linarith).ne',
    Real.log_mul (pow_pos hl0 2).ne' (show (0 : ℝ) < 1 + q by linarith).ne', Real.log_pow]
  push_cast; ring

/-- **THREE DOUBLINGS OF THE SLICE AND THE DOUBLING OF THE TIME**, from any start and with any
numbers of the three steps. `x0`: the levels of the slice whose sides are all short, `x1`, `x2`,
`x3`: those of the slices with one, two and three sides doubled. -/
theorem three_doublings {J0 J1 J2 J3 : Type*} [Fintype J0] [Fintype J1] [Fintype J2] [Fintype J3]
    (x0 : J0 → ℝ) (x1 : J1 → ℝ) (x2 : J2 → ℝ) (x3 : J3 → ℝ)
    (p0 : ∀ j, 0 ≤ x0 j) (p1 : ∀ j, 0 ≤ x1 j) (p2 : ∀ j, 0 ≤ x2 j) (p3 : ∀ j, 0 ≤ x3 j)
    (e1 : J1 → Fin 1 → ZMod 2) (e2 : J2 → Fin 2 → ZMod 2) (e3 : J3 → Fin 3 → ZMod 2)
    (sq1 : ∑ j, x1 j ^ 2 = ∑ i, x0 i ^ 4) (sq2 : ∑ j, x2 j ^ 2 = ∑ i, x1 i ^ 4)
    (sq3 : ∑ j, x3 j ^ 2 = ∑ i, x2 i ^ 4)
    (l1 : ∑ j, x1 j ≤ (∑ i, x0 i) ^ 2) (l2 : ∑ j, x2 j ≤ (∑ i, x1 i) ^ 2)
    (l3 : ∑ j, x3 j ≤ (∑ i, x2 i) ^ 2)
    (s1 : ∀ h : Fin 1 → ZMod 2, h ≠ 0 → ∃ s : J0 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x0 i ^ 2 ∧ ∑ j, ch (e1 j) h * x1 j = ∑ i, s i * x0 i ^ 2)
    (s2 : ∀ h : Fin 2 → ZMod 2, h ≠ 0 → ∃ s : J1 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x1 i ^ 2 ∧ ∑ j, ch (e2 j) h * x2 j = ∑ i, s i * x1 i ^ 2)
    (s3 : ∀ h : Fin 3 → ZMod 2, h ≠ 0 → ∃ s : J2 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x2 i ^ 2 ∧ ∑ j, ch (e3 j) h * x3 j = ∑ i, s i * x2 i ^ 2)
    (w1 : ∀ f : Fin 1 → ZMod 2,
      ∑ j with e1 j = f, x1 j ^ 2 ≤ oddWeight f * (∑ j with e1 j = f, x1 j) ^ 2)
    (w2 : ∀ f : Fin 2 → ZMod 2,
      ∑ j with e2 j = f, x2 j ^ 2 ≤ oddWeight f * (∑ j with e2 j = f, x2 j) ^ 2)
    (w3 : ∀ f : Fin 3 → ZMod 2,
      ∑ j with e3 j = f, x3 j ^ 2 ≤ oddWeight f * (∑ j with e3 j = f, x3 j) ^ 2)
    {i0 : J0} (hi0 : 0 < x0 i0) {a M r1 c1 r2 c2 r3 c3 : ℝ} (ha0 : 0 ≤ a) (haM : a ≤ M)
    (D1 : Doubling 1 M 1 1 r1 c1) (D2 : Doubling 2 M r1 c1 r2 c2) (D3 : Doubling 3 M r2 c2 r3 c3)
    (h0 : ∑ j, x0 j ≤ x0 i0 * (1 + 1 * a)) (h0' : ∑ j, x0 j ^ 2 ≤ x0 i0 ^ 2 * (1 + 1 * a ^ 2)) :
    2 * Real.log (∑ j, x3 j ^ 2) - Real.log (∑ j, x3 j ^ 4) ≤ 2 * Real.log (1 + c3 * a ^ 2) := by
  obtain ⟨j1, hj1, u1, v1⟩ :=
    one_doubling x1 x0 p1 p0 e1 sq1 l1 s1 w1 hi0 D1 ha0 haM h0 h0'
  obtain ⟨j2, hj2, u2, v2⟩ :=
    one_doubling x2 x1 p2 p1 e2 sq2 l2 s2 w2 hj1 D2 ha0 haM u1 v1
  obtain ⟨j3, hj3, -, v3⟩ :=
    one_doubling x3 x2 p3 p2 e3 sq3 l3 s3 w3 hj2 D3 ha0 haM u2 v2
  have hj32 : 0 < x3 j3 ^ 2 := pow_pos hj3 2
  have t1 : (x3 j3 ^ 2) ^ 2 ≤ ∑ j, x3 j ^ 4 := by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j ↦ x3 j ^ 4)
      (fun j _ ↦ by positivity) (mem_univ j3))
    ring
  have t0 : 0 < ∑ j, x3 j ^ 2 := lt_of_lt_of_le hj32
    (Finset.single_le_sum (f := fun j ↦ x3 j ^ 2) (fun j _ ↦ sq_nonneg _) (mem_univ j3))
  have hc : 0 ≤ c3 * a ^ 2 := mul_nonneg D3.cc_nonneg (sq_nonneg a)
  have h1 := Real.log_le_log (pow_pos hj32 2) t1
  have h2 := Real.log_le_log t0 v3
  rw [Real.log_pow] at h1
  rw [Real.log_mul hj32.ne' (show (0 : ℝ) < 1 + c3 * a ^ 2 by linarith).ne'] at h2
  push_cast at h1
  linarith

/-- **THE LAW OF THE LEVELS WITH THE MIRRORS.** What the first slice keeps is `A`, what the slice
with every side doubled keeps in twice the time is `A'`: `A ≤ 31/200` gives `A' ≤ 32/5 · A ^ 2`, and
`A ≤ 1/10` gives `A' ≤ 35/1000`. -/
theorem law_of_levels_mirrors {J0 J1 J2 J3 : Type*} [Fintype J0] [Fintype J1] [Fintype J2]
    [Fintype J3] (x0 : J0 → ℝ) (x1 : J1 → ℝ) (x2 : J2 → ℝ) (x3 : J3 → ℝ)
    (p0 : ∀ j, 0 ≤ x0 j) (p1 : ∀ j, 0 ≤ x1 j) (p2 : ∀ j, 0 ≤ x2 j) (p3 : ∀ j, 0 ≤ x3 j)
    (e1 : J1 → Fin 1 → ZMod 2) (e2 : J2 → Fin 2 → ZMod 2) (e3 : J3 → Fin 3 → ZMod 2)
    (hpos : 0 < ∑ j, x0 j)
    (sq1 : ∑ j, x1 j ^ 2 = ∑ i, x0 i ^ 4) (sq2 : ∑ j, x2 j ^ 2 = ∑ i, x1 i ^ 4)
    (sq3 : ∑ j, x3 j ^ 2 = ∑ i, x2 i ^ 4)
    (l1 : ∑ j, x1 j ≤ (∑ i, x0 i) ^ 2) (l2 : ∑ j, x2 j ≤ (∑ i, x1 i) ^ 2)
    (l3 : ∑ j, x3 j ≤ (∑ i, x2 i) ^ 2)
    (s1 : ∀ h : Fin 1 → ZMod 2, h ≠ 0 → ∃ s : J0 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x0 i ^ 2 ∧ ∑ j, ch (e1 j) h * x1 j = ∑ i, s i * x0 i ^ 2)
    (s2 : ∀ h : Fin 2 → ZMod 2, h ≠ 0 → ∃ s : J1 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x1 i ^ 2 ∧ ∑ j, ch (e2 j) h * x2 j = ∑ i, s i * x1 i ^ 2)
    (s3 : ∀ h : Fin 3 → ZMod 2, h ≠ 0 → ∃ s : J2 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x2 i ^ 2 ∧ ∑ j, ch (e3 j) h * x3 j = ∑ i, s i * x2 i ^ 2)
    (w1 : ∀ f : Fin 1 → ZMod 2,
      ∑ j with e1 j = f, x1 j ^ 2 ≤ oddWeight f * (∑ j with e1 j = f, x1 j) ^ 2)
    (w2 : ∀ f : Fin 2 → ZMod 2,
      ∑ j with e2 j = f, x2 j ^ 2 ≤ oddWeight f * (∑ j with e2 j = f, x2 j) ^ 2)
    (w3 : ∀ f : Fin 3 → ZMod 2,
      ∑ j with e3 j = f, x3 j ^ 2 ≤ oddWeight f * (∑ j with e3 j = f, x3 j) ^ 2) :
    (2 * Real.log (∑ j, x0 j) - Real.log (∑ j, x0 j ^ 2) ≤ 31 / 200 →
      2 * Real.log (∑ j, x3 j ^ 2) - Real.log (∑ j, x3 j ^ 4)
        ≤ 32 / 5 * (2 * Real.log (∑ j, x0 j) - Real.log (∑ j, x0 j ^ 2)) ^ 2) ∧
    (2 * Real.log (∑ j, x0 j) - Real.log (∑ j, x0 j ^ 2) ≤ 1 / 10 →
      2 * Real.log (∑ j, x3 j ^ 2) - Real.log (∑ j, x3 j ^ 4) ≤ 35 / 1000) := by
  obtain ⟨i0, hi0, a, q, ha0, hq0, hqa, hqa2, sa, s0, hA⟩ := first_slice x0 p0 hpos
  obtain ⟨t1, t2, t3⟩ := start_mirrors ha0 hq0 hqa hqa2 hA
  have h0 : ∑ j, x0 j ≤ x0 i0 * (1 + 1 * a) := by rw [sa, one_mul]
  have h0' : ∑ j, x0 j ^ 2 ≤ x0 i0 ^ 2 * (1 + 1 * a ^ 2) := by
    rw [s0, one_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (three_doublings x0 x1 x2 x3 p0 p1 p2 p3 e1 e2 e3 sq1 sq2 sq3 l1 l2 l3 s1 s2 s3 w1 w2 w3
      hi0 ha0 (t2 h) wide_one wide_two wide_three h0 h0').trans (last_mirrors ha0 (t2 h) t1)
  · exact (three_doublings x0 x1 x2 x3 p0 p1 p2 p3 e1 e2 e3 sq1 sq2 sq3 l1 l2 l3 s1 s2 s3 w1 w2 w3
      hi0 ha0 (t3 h) low_one low_two low_three h0 h0').trans (last_mirrors_low ha0 (t3 h))

end Law

end

end Aperanton.OddSidesOfAClass4D
