/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondDifferencesOfTheMatrixExponentialAndOfPlaquetteWords4D
/-!
# The linear part of the outer difference of a product of triples of unitary matrices

Namespace
`Aperanton.LinearPartOfTheOuterDifferenceOfAProductOfTriplesOfUnitaryMatrices4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. PROBE AND FORGED CLAIM OWED: the probe (`#print axioms`) and the
forged claim of this module were not run.

## What it binds

`UTriple` with its rules `utriple_mul`, `utriple_const_mul`, `utriple_conjTranspose`,
`utriple_exp`, and the series tools of the second difference of the exponential
(`frobNorm_even_odd_pow_le`), all of the module on the second differences of the matrix
exponential and of plaquette words; the Frobenius norm `frobNorm`.

## What it proves

1. `utriple_outer_sub_le`: the outer difference `P - M` of a triple is at most twice its
   first bound. `utriple_mul_outer_sub`: THE OUTER DIFFERENCE OF A PRODUCT TO THE FIRST ORDER:
   for two triples with the bounds `(e, f)` and `(e', f')`,
   `frobNorm (P P' - M M' - ((P - M) Z' + Z (P' - M'))) ≤ e f' + f e'`.
2. `frobNorm_exp_outer_sub_le`: with no condition on the two matrices, the norm of
   `exp (A + V) - exp (A - V) - (V + V)` is at most `exp (a + v) - exp (a - v) - 2 v` at the
   norms; `exp_outer_sub_le_small`, `frobNorm_exp_outer_sub_le_small`: for both norms at most
   `1/2` it is at most `4 (a + v) v`.
3. `ULin P Z M e f D g`: a triple with a matrix `D` within `g` of its outer difference. The
   rules: `ulin_of_triple`, `ulin_const`, `ulin_mono`, `ulin_mul` (the linear part of a
   product is `D Z' + Z D'`, with `g + g' + e f' + f e'`), `ulin_const_mul`,
   `ulin_mul_const`, `ulin_conjTranspose`, `ulin_exp` (the triple `exp (A + V)`, `exp A`,
   `exp (A - V)` has the linear part `V + V` with `4 (a + v) v`).
4. `frobNorm_lin_mul_sub_le`: with the middle matrices within `ε`, `ε'` of the unit,
   `D Z' + Z D'` is within `frobNorm D ε' + ε frobNorm D'` of `D + D'`.
5. `ULinS P Z M e f S g ζ`: a triple with a matrix `S` within `g` of its outer difference and
   the middle matrix within `ζ` of the unit. The rules: `ulinS_one`, `ulinS_mono`,
   `ulinS_sum_le`, `ulinS_mul` (the plain linear part of a product is `S + S'`, with the
   bound `g + g' + e f' + f e' + (2 e + g) ζ' + ζ (2 e' + g')` and the middle within
   `ζ + ζ'`), `ulinS_conjTranspose`, `ulinS_exp_letter` (the letter `W exp (A ± V)` with `W`
   within `ρ` of the unit: the plain linear part `V + V`, the bound
   `4 (a + v) v + ρ (2 v)`, the middle within `ρ + 2 a`), `ulinS_exp_letter_right` (the same
   for `exp (A ± V) W`, the form of the inverse of a chart link).
6. `ULinWord κ ζ₀`, `ulinWord_total_nonneg`, `ulinS_of_word`: A WORD OF LETTERS NEAR THE UNIT.
   For `κ ≤ 1`, `0 ≤ ζ₀`, a word of `k` letters, each with the bounds `(2 h, 3 h²)`, a plain
   linear part within `κ h` of its outer difference and the middle within `ζ₀` of the unit,
   with the sum `T` of the `h`, `6 k ζ₀ ≤ 1/2` and `20 T² ≤ 1/2`: the outer difference of
   the word is within `(κ + 6 k ζ₀) T + 20 T³` of the sum of the plain linear parts of its
   letters, with the bounds `(2 T, 4 T²)` and the middle product within `k ζ₀` of the unit.

## The row

The triples of the second-differences module carry bounds of the first and of the second
difference of a word along a displacement and no value. Here the outer difference of a word
is given to the first order: it is the sum over the letters of the outer difference of the
letter between the middle values of the other letters, and the remainder is of the third
order in the displacement (a first bound times a second bound). For letters `W exp (M ± H)`
the outer difference of a letter is `2 W H` up to `4 (|M| + |H|) |H|`.

## The constants at the values the hypotheses force

At `a = v = 1/2` the bound `4 (a + v) v` of statement 2 is `2`, and
`exp 1 - exp 0 - 1 = 0.718`: the bound holds with room. At `a = 0` it reads `4 v²` against
`exp v - exp (-v) - 2 v`, which is at most `v³ / 2` there: the quadratic bound is taken for
its simple form, and its factor `a + v` vanishes with the two matrices.

## The controls

A constant triple has the linear part zero (`ulin_const`). At `V = 0` statement 2 reads
`0 ≤ 0`. In `utriple_mul_outer_sub` the two second bounds cannot be dropped: for the scalar
triples `(e^{iθ}, 1, e^{-iθ})` twice, the outer difference of the product is
`2 i sin 2θ` and the first-order part is `4 i sin θ`; their distance `4 sin θ (1 - cos θ)` is
of the third order.

## The field it works towards

The value, to the first order in the displacement, of the half difference of the 192-path
reading of a coarse link at three fine fields and three coarse values (the form
`Hc - linStapledAvg Hf` of the kernel term of root 2320), and the displacement of a chart
triple moved by a gauge change inside a region (the set 1222mu): both for the lower side of
part (d1) of the rung theorem, on the way to the fields `hrung`, `hpos`, `hneg` of root 2215
at the rungs below the top.

## The names it supplies

`utriple_outer_sub_le`; `frobNorm_add_self`; `utriple_mul_outer_sub`;
`frobNorm_exp_outer_sub_le`; `exp_outer_sub_le_small`; `frobNorm_exp_outer_sub_le_small`;
`ULin`; `ulin_of_triple`; `ulin_const`; `ulin_mono`; `ulin_mul`; `ulin_const_mul`;
`ulin_mul_const`; `ulin_conjTranspose`; `ulin_exp`; `frobNorm_lin_mul_sub_le`; `ULinS`;
`ulinS_one`; `ulinS_mono`; `ulinS_sum_le`; `ulinS_mul`; `ulinS_conjTranspose`;
`ulinS_exp_letter`; `ulinS_exp_letter_right`; `ULinWord`; `ulinWord_total_nonneg`; `ulinS_of_word`.

## The proofs

(1) Twice the remainder is `(P - M) (P' + M' - 2 Z') + (P + M - 2 Z) (P' - M')`. (2) The
series of the exponential term by term: the odd parts of the powers of `A + V` and `A - V`
are at most those of the numbers (`frobNorm_even_odd_pow_le`), and the term of the first
order is `V + V`; then `exp a ≤ 1 + 2 a`, `exp v ≤ 1 + v + 2 v²`, `exp (-v) ≥ 1 - v` on
`[0, 1/2]`. (3) Statement 1 and the invariance of the norm under unitary factors. (4) An
identity of two products. (5) Rule 3 for the product, statement 4 for the passage from
`S Z' + Z S'` to `S + S'`, and `frobNorm S ≤ 2 e + g`. (6) Induction on the word: with
`G = (κ + 6 k ζ₀) T + 20 T³ ≤ 2 T`, the bound of rule 5 for a letter of the size `h` before a
word is at most the bound of the statement at `k + 1` and `h + T`.
-/

set_option autoImplicit false

namespace Aperanton.LinearPartOfTheOuterDifferenceOfAProductOfTriplesOfUnitaryMatrices4D

open scoped Nat Matrix
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D
open Aperanton.SecondDifferencesOfTheMatrixExponentialAndOfPlaquetteWords4D
open Aperanton.SecondDifferencesOfTheMatrixExponentialAndOfPlaquetteWords4D

noncomputable section


/-! ## Section 1. The outer difference of a triple and of a product of two triples -/

variable {d : ℕ} {P Z M P' Z' M' W D D' : Matrix (Fin d) (Fin d) ℂ} {e f e' f' g g' : ℝ}

/-- The difference of the two outer members of a triple is at most twice the first bound. -/
theorem utriple_outer_sub_le (h : UTriple P Z M e f) : frobNorm (P - M) ≤ 2 * e := by
  have e1 : P - M = (P - Z) - (M - Z) := by abel
  rw [e1]
  have h1 := frobNorm_sub_le (P - Z) (M - Z)
  have h2 := h.firstP
  have h3 := h.firstM
  linarith

/-- The norm of the sum of a matrix with itself is twice its norm. -/
theorem frobNorm_add_self (X : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (X + X) = 2 * frobNorm X := by
  have e1 : X + X = (2 : ℝ) • X := (two_smul ℝ X).symm
  rw [e1, frobNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- **THE OUTER DIFFERENCE OF A PRODUCT OF TWO TRIPLES TO THE FIRST ORDER.** For two triples
    with the bounds `(e, f)` and `(e', f')`: the outer difference `P P' - M M'` of the product
    is within `e f' + f e'` of `(P - M) Z' + Z (P' - M')`. -/
theorem utriple_mul_outer_sub (h : UTriple P Z M e f) (h' : UTriple P' Z' M' e' f') :
    frobNorm (P * P' - M * M' - ((P - M) * Z' + Z * (P' - M'))) ≤ e * f' + f * e' := by
  have key : (P * P' - M * M' - ((P - M) * Z' + Z * (P' - M'))) +
      (P * P' - M * M' - ((P - M) * Z' + Z * (P' - M'))) =
      (P - M) * (P' + M' - (Z' + Z')) + (P + M - (Z + Z)) * (P' - M') := by
    noncomm_ring
  have h1 := frobNorm_add_self (P * P' - M * M' - ((P - M) * Z' + Z * (P' - M')))
  rw [key] at h1
  have h2 := frobNorm_add_le ((P - M) * (P' + M' - (Z' + Z')))
    ((P + M - (Z + Z)) * (P' - M'))
  have he0 := utriple_first_nonneg h
  have h3 : frobNorm ((P - M) * (P' + M' - (Z' + Z'))) ≤ 2 * e * f' :=
    (frobNorm_mul_le _ _).trans (mul_le_mul (utriple_outer_sub_le h) h'.second
      (frobNorm_nonneg _) (by linarith))
  have h4 : frobNorm ((P + M - (Z + Z)) * (P' - M')) ≤ f * (2 * e') :=
    (frobNorm_mul_le _ _).trans (mul_le_mul h.second (utriple_outer_sub_le h')
      (frobNorm_nonneg _) (utriple_second_nonneg h))
  linarith

/-! ## Section 2. The outer difference of the exponentials -/

/-- **THE OUTER DIFFERENCE OF THE EXPONENTIALS.** With no condition on the two matrices: the
    norm of `exp (A + V) - exp (A - V) - (V + V)` is at most
    `exp (a + v) - exp (a - v) - 2 v` at the norms `a` of `A` and `v` of `V`. -/
theorem frobNorm_exp_outer_sub_le (A V : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (NormedSpace.exp (A + V) - NormedSpace.exp (A - V) - (V + V)) ≤
      Real.exp (frobNorm A + frobNorm V) - Real.exp (frobNorm A - frobNorm V) -
        2 * frobNorm V := by
  have hsum : HasSum (fun n : ℕ ↦ ((n !⁻¹ : ℚ) • (A + V) ^ n - (n !⁻¹ : ℚ) • (A - V) ^ n) -
      (if n = 1 then V + V else 0))
      (NormedSpace.exp (A + V) - NormedSpace.exp (A - V) - (V + V)) :=
    ((matrix_exp_hasSum (A + V)).sub (matrix_exp_hasSum (A - V))).sub
      (hasSum_ite_eq 1 (V + V))
  have hb : HasSum (fun n : ℕ ↦ (n ! : ℝ)⁻¹ * ((frobNorm A + frobNorm V) ^ n -
      (frobNorm A - frobNorm V) ^ n) - (if n = 1 then 2 * frobNorm V else 0))
      (Real.exp (frobNorm A + frobNorm V) - Real.exp (frobNorm A - frobNorm V) -
        2 * frobNorm V) := by
    have h := ((real_exp_hasSum (frobNorm A + frobNorm V)).sub
      (real_exp_hasSum (frobNorm A - frobNorm V))).sub (hasSum_ite_eq 1 (2 * frobNorm V))
    convert h using 1
    funext n
    ring
  have hterm : ∀ n : ℕ, frobNorm (((n !⁻¹ : ℚ) • (A + V) ^ n - (n !⁻¹ : ℚ) • (A - V) ^ n) -
      (if n = 1 then V + V else 0)) ≤
      (n ! : ℝ)⁻¹ * ((frobNorm A + frobNorm V) ^ n - (frobNorm A - frobNorm V) ^ n) -
        (if n = 1 then 2 * frobNorm V else 0) := by
    intro n
    by_cases hn : n = 1
    · subst hn
      rw [ite_eq_left rfl, ite_eq_left rfl, rat_inv_factorial_smul_eq_real,
        rat_inv_factorial_smul_eq_real]
      simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, one_mul, pow_one]
      have e1 : A + V - (A - V) - (V + V) = 0 := by abel
      rw [e1, frobNorm_zero]
      linarith
    · rw [ite_eq_right hn, ite_eq_right hn, sub_zero, sub_zero, rat_inv_factorial_smul_eq_real,
        rat_inv_factorial_smul_eq_real, ← smul_sub, frobNorm_smul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_left (frobNorm_even_odd_pow_le le_rfl le_rfl n).2
        (inv_nonneg.mpr (Nat.cast_nonneg _))
  have htsum := (hasSum_matrix_and_frobNorm_le hb.summable hterm).2
  rw [hsum.tsum_eq, hb.tsum_eq] at htsum
  exact htsum

/-- The outer difference of the real exponential at `a + v` and `a - v` less `2 v`, for
    `0 ≤ a ≤ 1/2` and `0 ≤ v ≤ 1/2`: at most `4 (a + v) v`. -/
theorem exp_outer_sub_le_small {a v : ℝ} (ha0 : 0 ≤ a) (hv0 : 0 ≤ v) (ha : a ≤ 1 / 2)
    (hv : v ≤ 1 / 2) :
    Real.exp (a + v) - Real.exp (a - v) - 2 * v ≤ 4 * (a + v) * v := by
  have hea : Real.exp a ≤ 1 + 2 * a := by
    have h1 := Real.exp_bound_div_one_sub_of_interval ha0 (by linarith : a < 1)
    have h2 : 1 / (1 - a) ≤ 1 + 2 * a := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg ha0 (by linarith : (0 : ℝ) ≤ 1 / 2 - a)]
    linarith
  have hev : Real.exp v ≤ 1 + v + 2 * v ^ 2 := by
    have h1 := Real.exp_bound_div_one_sub_of_interval hv0 (by linarith : v < 1)
    have h2 : 1 / (1 - v) ≤ 1 + v + 2 * v ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg v) (by linarith : (0 : ℝ) ≤ 1 / 2 - v)]
    linarith
  have hemv : 1 - v ≤ Real.exp (-v) := by
    have h1 := Real.add_one_le_exp (-v)
    linarith
  have hea0 : 0 ≤ Real.exp a := (Real.exp_pos a).le
  have e1 : Real.exp (a + v) - Real.exp (a - v) =
      Real.exp a * (Real.exp v - Real.exp (-v)) := by
    rw [Real.exp_add, sub_eq_add_neg a v, Real.exp_add]
    ring
  have h3 : Real.exp v - Real.exp (-v) ≤ 2 * v + 2 * v ^ 2 := by linarith
  have h4 : 0 ≤ 2 * v + 2 * v ^ 2 := by positivity
  have h5 : Real.exp a * (Real.exp v - Real.exp (-v)) ≤ (1 + 2 * a) * (2 * v + 2 * v ^ 2) :=
    (mul_le_mul_of_nonneg_left h3 hea0).trans (mul_le_mul_of_nonneg_right hea h4)
  have h6 : (1 + 2 * a) * (2 * v + 2 * v ^ 2) - 2 * v ≤ 4 * (a + v) * v := by
    nlinarith [mul_nonneg (sq_nonneg v) (by linarith : (0 : ℝ) ≤ 1 / 2 - a)]
  linarith

/-- **THE OUTER DIFFERENCE OF THE EXPONENTIALS, FOR SMALL NORMS.** For `frobNorm A ≤ 1/2` and
    `frobNorm V ≤ 1/2`: the norm of `exp (A + V) - exp (A - V) - (V + V)` is at most
    `4 (frobNorm A + frobNorm V) frobNorm V`. -/
theorem frobNorm_exp_outer_sub_le_small (A V : Matrix (Fin d) (Fin d) ℂ)
    (hA : frobNorm A ≤ 1 / 2) (hV : frobNorm V ≤ 1 / 2) :
    frobNorm (NormedSpace.exp (A + V) - NormedSpace.exp (A - V) - (V + V)) ≤
      4 * (frobNorm A + frobNorm V) * frobNorm V :=
  (frobNorm_exp_outer_sub_le A V).trans
    (exp_outer_sub_le_small (frobNorm_nonneg A) (frobNorm_nonneg V) hA hV)

/-! ## Section 3. Triples with a linear part of the outer difference -/

/-- A triple of unitary matrices with the bounds `(e, f)` and a matrix `D` within `g` of its
    outer difference `P - M`. -/
structure ULin {d : ℕ} (P Z M : Matrix (Fin d) (Fin d) ℂ) (e f : ℝ)
    (D : Matrix (Fin d) (Fin d) ℂ) (g : ℝ) : Prop where
  triple : UTriple P Z M e f
  lin : frobNorm (P - M - D) ≤ g

/-- A triple with its own outer difference as the linear part. -/
theorem ulin_of_triple (h : UTriple P Z M e f) : ULin P Z M e f (P - M) 0 :=
  ⟨h, by rw [sub_self, frobNorm_zero]⟩

/-- A constant unitary matrix: the linear part is zero. -/
theorem ulin_const (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) : ULin W W W 0 0 0 0 :=
  ⟨utriple_const hW, by rw [sub_self, sub_zero, frobNorm_zero]⟩

/-- The three bounds may be enlarged. -/
theorem ulin_mono (h : ULin P Z M e f D g) (he : e ≤ e') (hf : f ≤ f') (hg : g ≤ g') :
    ULin P Z M e' f' D g' :=
  ⟨utriple_mono h.triple he hf, h.lin.trans hg⟩

/-- **THE PRODUCT OF TWO TRIPLES WITH LINEAR PARTS.** The linear part of the product is
    `D Z' + Z D'`, within `g + g' + e f' + f e'` of the outer difference of the product. -/
theorem ulin_mul (h : ULin P Z M e f D g) (h' : ULin P' Z' M' e' f' D' g') :
    ULin (P * P') (Z * Z') (M * M') (e + e') (f + f' + 2 * e * e') (D * Z' + Z * D')
      (g + g' + e * f' + f * e') := by
  have hr : ∀ (X U : Matrix (Fin d) (Fin d) ℂ), U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      frobNorm (X * U) = frobNorm X := fun X U hU ↦ frobNorm_unitary_mul_right X ⟨U, hU⟩
  have hl : ∀ (U X : Matrix (Fin d) (Fin d) ℂ), U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      frobNorm (U * X) = frobNorm X := fun U X hU ↦ frobNorm_unitary_mul_left ⟨U, hU⟩ X
  refine ⟨utriple_mul h.triple h'.triple, ?_⟩
  have e1 : P * P' - M * M' - (D * Z' + Z * D') =
      (P * P' - M * M' - ((P - M) * Z' + Z * (P' - M'))) + (P - M - D) * Z' +
        Z * (P' - M' - D') := by
    noncomm_ring
  rw [e1]
  have t1 := utriple_mul_outer_sub h.triple h'.triple
  have t2 : frobNorm ((P - M - D) * Z') ≤ g := by
    rw [hr _ _ h'.triple.memZ]
    exact h.lin
  have t3 : frobNorm (Z * (P' - M' - D')) ≤ g' := by
    rw [hl _ _ h.triple.memZ]
    exact h'.lin
  have s1 := frobNorm_add_le ((P * P' - M * M' - ((P - M) * Z' + Z * (P' - M'))) +
    (P - M - D) * Z') (Z * (P' - M' - D'))
  have s2 := frobNorm_add_le (P * P' - M * M' - ((P - M) * Z' + Z * (P' - M')))
    ((P - M - D) * Z')
  linarith

/-- A constant unitary factor on the left: the linear part is multiplied on the left. -/
theorem ulin_const_mul (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (h : ULin P Z M e f D g) :
    ULin (W * P) (W * Z) (W * M) e f (W * D) g := by
  refine ⟨utriple_const_mul hW h.triple, ?_⟩
  have e1 : W * P - W * M - W * D = W * (P - M - D) := by
    rw [Matrix.mul_sub, Matrix.mul_sub]
  have key : frobNorm (W * (P - M - D)) = frobNorm (P - M - D) :=
    frobNorm_unitary_mul_left ⟨W, hW⟩ (P - M - D)
  rw [e1, key]
  exact h.lin

/-- A constant unitary factor on the right: the linear part is multiplied on the right. -/
theorem ulin_mul_const (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (h : ULin P Z M e f D g) :
    ULin (P * W) (Z * W) (M * W) e f (D * W) g := by
  refine ⟨utriple_mono (utriple_mul h.triple (utriple_const hW)) (by simp) (by simp), ?_⟩
  have e1 : P * W - M * W - D * W = (P - M - D) * W := by
    rw [Matrix.sub_mul, Matrix.sub_mul]
  have key : frobNorm ((P - M - D) * W) = frobNorm (P - M - D) :=
    frobNorm_unitary_mul_right (P - M - D) ⟨W, hW⟩
  rw [e1, key]
  exact h.lin

/-- The triple of the conjugate transposes: the linear part is the conjugate transpose. -/
theorem ulin_conjTranspose (h : ULin P Z M e f D g) : ULin Pᴴ Zᴴ Mᴴ e f Dᴴ g := by
  refine ⟨utriple_conjTranspose h.triple, ?_⟩
  rw [← Matrix.conjTranspose_sub, ← Matrix.conjTranspose_sub, frobNorm_conjTranspose]
  exact h.lin

/-- **THE TRIPLE OF EXPONENTIALS WITH ITS LINEAR PART.** For `2 frobNorm A + frobNorm V ≤ 1/2`
    and the three exponentials unitary: the outer difference `exp (A + V) - exp (A - V)` is
    within `4 (frobNorm A + frobNorm V) frobNorm V` of `V + V`. -/
theorem ulin_exp {A V : Matrix (Fin d) (Fin d) ℂ}
    (hP : NormedSpace.exp (A + V) ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hZ : NormedSpace.exp A ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hM : NormedSpace.exp (A - V) ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hAV : 2 * frobNorm A + frobNorm V ≤ 1 / 2) :
    ULin (NormedSpace.exp (A + V)) (NormedSpace.exp A) (NormedSpace.exp (A - V))
      (2 * frobNorm V) (3 * frobNorm V ^ 2) (V + V)
      (4 * (frobNorm A + frobNorm V) * frobNorm V) := by
  have ha0 := frobNorm_nonneg A
  have hv0 := frobNorm_nonneg V
  exact ⟨utriple_exp hP hZ hM hAV,
    frobNorm_exp_outer_sub_le_small A V (by linarith) (by linarith)⟩

/-- **THE LINEAR PART OF A PRODUCT WITH THE MIDDLE MATRICES NEAR THE UNIT.** For `Z` within
    `ε` and `Z'` within `ε'` of the unit: `D Z' + Z D'` is within
    `frobNorm D ε' + ε frobNorm D'` of `D + D'`. -/
theorem frobNorm_lin_mul_sub_le {ε ε' : ℝ} (hZ : frobNorm (Z - 1) ≤ ε)
    (hZ' : frobNorm (Z' - 1) ≤ ε') :
    frobNorm (D * Z' + Z * D' - (D + D')) ≤ frobNorm D * ε' + ε * frobNorm D' := by
  have e1 : D * Z' + Z * D' - (D + D') = D * (Z' - 1) + (Z - 1) * D' := by
    noncomm_ring
  rw [e1]
  have h1 := frobNorm_add_le (D * (Z' - 1)) ((Z - 1) * D')
  have h2 : frobNorm (D * (Z' - 1)) ≤ frobNorm D * ε' :=
    (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hZ' (frobNorm_nonneg D))
  have h3 : frobNorm ((Z - 1) * D') ≤ ε * frobNorm D' :=
    (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hZ (frobNorm_nonneg D'))
  linarith

/-! ## Section 4. Triples near the unit, with the plain sum of the letters as linear part -/

/-- A triple with the bounds `(e, f)`, a matrix `S` within `g` of its outer difference, and
    the middle matrix within `ζ` of the unit. -/
structure ULinS {d : ℕ} (P Z M : Matrix (Fin d) (Fin d) ℂ) (e f : ℝ)
    (S : Matrix (Fin d) (Fin d) ℂ) (g ζ : ℝ) : Prop where
  lin : ULin P Z M e f S g
  mid : frobNorm (Z - 1) ≤ ζ

variable {S S' : Matrix (Fin d) (Fin d) ℂ} {ζ ζ' : ℝ}

/-- The unit letter. -/
theorem ulinS_one : ULinS (1 : Matrix (Fin d) (Fin d) ℂ) 1 1 0 0 0 0 0 :=
  ⟨ulin_const (one_mem _), by rw [sub_self, frobNorm_zero]⟩

/-- The four bounds may be enlarged. -/
theorem ulinS_mono (h : ULinS P Z M e f S g ζ) (he : e ≤ e') (hf : f ≤ f') (hg : g ≤ g')
    (hζ : ζ ≤ ζ') : ULinS P Z M e' f' S g' ζ' :=
  ⟨ulin_mono h.lin he hf hg, h.mid.trans hζ⟩

/-- The plain linear part of a triple is at most `2 e + g`. -/
theorem ulinS_sum_le (h : ULinS P Z M e f S g ζ) : frobNorm S ≤ 2 * e + g := by
  have e1 : S = (P - M) - (P - M - S) := by abel
  have h1 := frobNorm_sub_le (P - M) (P - M - S)
  have h2 := utriple_outer_sub_le h.lin.triple
  have h3 := h.lin.lin
  rw [← e1] at h1
  linarith

/-- **THE PRODUCT OF TWO TRIPLES NEAR THE UNIT.** The plain linear part of the product is
    `S + S'`, within `g + g' + e f' + f e' + (2 e + g) ζ' + ζ (2 e' + g')` of its outer
    difference, and the middle matrix is within `ζ + ζ'` of the unit. -/
theorem ulinS_mul (h : ULinS P Z M e f S g ζ) (h' : ULinS P' Z' M' e' f' S' g' ζ') :
    ULinS (P * P') (Z * Z') (M * M') (e + e') (f + f' + 2 * e * e') (S + S')
      (g + g' + e * f' + f * e' + (2 * e + g) * ζ' + ζ * (2 * e' + g')) (ζ + ζ') := by
  have hm := ulin_mul h.lin h'.lin
  have hS := ulinS_sum_le h
  have hS' := ulinS_sum_le h'
  have hζ0 : 0 ≤ ζ := (frobNorm_nonneg _).trans h.mid
  have hζ'0 : 0 ≤ ζ' := (frobNorm_nonneg _).trans h'.mid
  refine ⟨⟨hm.triple, ?_⟩, ?_⟩
  · have e1 : P * P' - M * M' - (S + S') =
        (P * P' - M * M' - (S * Z' + Z * S')) + (S * Z' + Z * S' - (S + S')) := by abel
    rw [e1]
    have t1 := frobNorm_add_le (P * P' - M * M' - (S * Z' + Z * S'))
      (S * Z' + Z * S' - (S + S'))
    have t2 := hm.lin
    have t3 := frobNorm_lin_mul_sub_le (D := S) (D' := S') h.mid h'.mid
    have t4 : frobNorm S * ζ' ≤ (2 * e + g) * ζ' := mul_le_mul_of_nonneg_right hS hζ'0
    have t5 : ζ * frobNorm S' ≤ ζ * (2 * e' + g') := mul_le_mul_of_nonneg_left hS' hζ0
    linarith
  · have e1 : Z * Z' - 1 = (Z - 1) * Z' + (Z' - 1) := by noncomm_ring
    rw [e1]
    have t1 := frobNorm_add_le ((Z - 1) * Z') (Z' - 1)
    have t2 : frobNorm ((Z - 1) * Z') = frobNorm (Z - 1) :=
      frobNorm_unitary_mul_right (Z - 1) ⟨Z', h'.lin.triple.memZ⟩
    have t3 := h.mid
    have t4 := h'.mid
    linarith

/-- The triple of the conjugate transposes near the unit. -/
theorem ulinS_conjTranspose (h : ULinS P Z M e f S g ζ) : ULinS Pᴴ Zᴴ Mᴴ e f Sᴴ g ζ := by
  refine ⟨ulin_conjTranspose h.lin, ?_⟩
  have e1 : Zᴴ - 1 = (Z - 1)ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  rw [e1, frobNorm_conjTranspose]
  exact h.mid

/-- **THE LETTER `W exp (A ± V)` NEAR THE UNIT.** For a unitary `W` within `ρ` of the unit,
    `2 frobNorm A + frobNorm V ≤ 1/2` and the three exponentials unitary: the plain linear
    part is `V + V`, within `4 (a + v) v + ρ (2 v)` of the outer difference, and the middle
    matrix `W exp A` is within `ρ + 2 a` of the unit. -/
theorem ulinS_exp_letter {A V : Matrix (Fin d) (Fin d) ℂ} {ρ : ℝ}
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (hWρ : frobNorm (W - 1) ≤ ρ)
    (hP : NormedSpace.exp (A + V) ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hZ : NormedSpace.exp A ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hM : NormedSpace.exp (A - V) ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hAV : 2 * frobNorm A + frobNorm V ≤ 1 / 2) :
    ULinS (W * NormedSpace.exp (A + V)) (W * NormedSpace.exp A) (W * NormedSpace.exp (A - V))
      (2 * frobNorm V) (3 * frobNorm V ^ 2) (V + V)
      (4 * (frobNorm A + frobNorm V) * frobNorm V + ρ * (2 * frobNorm V))
      (ρ + 2 * frobNorm A) := by
  have hv0 := frobNorm_nonneg V
  have hl := ulin_const_mul hW (ulin_exp hP hZ hM hAV)
  refine ⟨⟨hl.triple, ?_⟩, ?_⟩
  · have e1 : W * NormedSpace.exp (A + V) - W * NormedSpace.exp (A - V) - (V + V) =
        (W * NormedSpace.exp (A + V) - W * NormedSpace.exp (A - V) - W * (V + V)) +
          (W - 1) * (V + V) := by
      noncomm_ring
    rw [e1]
    have t1 := frobNorm_add_le
      (W * NormedSpace.exp (A + V) - W * NormedSpace.exp (A - V) - W * (V + V))
      ((W - 1) * (V + V))
    have t2 := hl.lin
    have t3 : frobNorm ((W - 1) * (V + V)) ≤ ρ * (2 * frobNorm V) := by
      refine (frobNorm_mul_le _ _).trans ?_
      rw [frobNorm_add_self]
      exact mul_le_mul_of_nonneg_right hWρ (by linarith)
    linarith
  · have e1 : W * NormedSpace.exp A - 1 = W * (NormedSpace.exp A - 1) + (W - 1) := by
      noncomm_ring
    rw [e1]
    have t1 := frobNorm_add_le (W * (NormedSpace.exp A - 1)) (W - 1)
    have t2 : frobNorm (W * (NormedSpace.exp A - 1)) = frobNorm (NormedSpace.exp A - 1) :=
      frobNorm_unitary_mul_left ⟨W, hW⟩ (NormedSpace.exp A - 1)
    have t3 := frobNorm_exp_sub_one_le (A := A) (by linarith)
    linarith

/-- **THE LETTER `exp (A ± V) W` NEAR THE UNIT.** The letter with the constant unitary factor
    on the right (the form of the inverse of a chart link): the same bounds as for the factor
    on the left. -/
theorem ulinS_exp_letter_right {A V : Matrix (Fin d) (Fin d) ℂ} {ρ : ℝ}
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (hWρ : frobNorm (W - 1) ≤ ρ)
    (hP : NormedSpace.exp (A + V) ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hZ : NormedSpace.exp A ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hM : NormedSpace.exp (A - V) ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hAV : 2 * frobNorm A + frobNorm V ≤ 1 / 2) :
    ULinS (NormedSpace.exp (A + V) * W) (NormedSpace.exp A * W) (NormedSpace.exp (A - V) * W)
      (2 * frobNorm V) (3 * frobNorm V ^ 2) (V + V)
      (4 * (frobNorm A + frobNorm V) * frobNorm V + ρ * (2 * frobNorm V))
      (ρ + 2 * frobNorm A) := by
  have hv0 := frobNorm_nonneg V
  have hl := ulin_mul_const hW (ulin_exp hP hZ hM hAV)
  refine ⟨⟨hl.triple, ?_⟩, ?_⟩
  · have e1 : NormedSpace.exp (A + V) * W - NormedSpace.exp (A - V) * W - (V + V) =
        (NormedSpace.exp (A + V) * W - NormedSpace.exp (A - V) * W - (V + V) * W) +
          (V + V) * (W - 1) := by
      noncomm_ring
    rw [e1]
    have t1 := frobNorm_add_le
      (NormedSpace.exp (A + V) * W - NormedSpace.exp (A - V) * W - (V + V) * W)
      ((V + V) * (W - 1))
    have t2 := hl.lin
    have t3 : frobNorm ((V + V) * (W - 1)) ≤ ρ * (2 * frobNorm V) := by
      refine (frobNorm_mul_le _ _).trans ?_
      rw [frobNorm_add_self]
      have t4 : 2 * frobNorm V * frobNorm (W - 1) ≤ 2 * frobNorm V * ρ :=
        mul_le_mul_of_nonneg_left hWρ (by linarith)
      linarith
    linarith
  · have e1 : NormedSpace.exp A * W - 1 = (NormedSpace.exp A - 1) * W + (W - 1) := by
      noncomm_ring
    rw [e1]
    have t1 := frobNorm_add_le ((NormedSpace.exp A - 1) * W) (W - 1)
    have t2 : frobNorm ((NormedSpace.exp A - 1) * W) = frobNorm (NormedSpace.exp A - 1) :=
      frobNorm_unitary_mul_right (NormedSpace.exp A - 1) ⟨W, hW⟩
    have t3 := frobNorm_exp_sub_one_le (A := A) (by linarith)
    linarith

/-! ## Section 5. A word of letters near the unit -/

/-- A word of letters near the unit: every letter is a triple with the bounds
    `(2 h, 3 h²)`, a plain linear part within `κ h` of its outer difference and the middle
    matrix within `ζ₀` of the unit, with its own `h ≥ 0`. The indices are the three products,
    the sum of the plain linear parts, the sum `T` of the `h` and the number of letters. -/
inductive ULinWord {d : ℕ} (κ ζ₀ : ℝ) :
    Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ →
      Matrix (Fin d) (Fin d) ℂ → ℝ → ℕ → Prop
  | nil : ULinWord κ ζ₀ 1 1 1 0 0 0
  | cons {P Z M S P' Z' M' S' : Matrix (Fin d) (Fin d) ℂ} {h T : ℝ} {k : ℕ} (hh : 0 ≤ h)
      (letter : ULinS P Z M (2 * h) (3 * h ^ 2) S (κ * h) ζ₀)
      (tail : ULinWord κ ζ₀ P' Z' M' S' T k) :
      ULinWord κ ζ₀ (P * P') (Z * Z') (M * M') (S + S') (h + T) (k + 1)

/-- The sum of the sizes of the letters of a word is not negative. -/
theorem ulinWord_total_nonneg {κ ζ₀ T : ℝ} {k : ℕ} (w : ULinWord κ ζ₀ P Z M S T k) :
    0 ≤ T := by
  induction w with
  | nil => exact le_rfl
  | cons hh _ _ ih => exact add_nonneg hh ih

/-- **A WORD OF LETTERS NEAR THE UNIT.** For `κ ≤ 1`, `0 ≤ ζ₀`, a word of `k` letters
    with the sum `T` of their sizes, `6 k ζ₀ ≤ 1/2` and `20 T² ≤ 1/2`: the three products
    are a triple with the bounds `(2 T, 4 T²)`, the sum of the plain linear parts is within
    `(κ + 6 k ζ₀) T + 20 T³` of the outer difference of the word, and the middle product is
    within `k ζ₀` of the unit. -/
theorem ulinS_of_word {κ ζ₀ T : ℝ} {k : ℕ} (hκ1 : κ ≤ 1) (hζ0 : 0 ≤ ζ₀)
    (w : ULinWord κ ζ₀ P Z M S T k) :
    6 * (k : ℝ) * ζ₀ ≤ 1 / 2 → 20 * T ^ 2 ≤ 1 / 2 →
      ULinS P Z M (2 * T) (4 * T ^ 2) S ((κ + 6 * (k : ℝ) * ζ₀) * T + 20 * T ^ 3)
        ((k : ℝ) * ζ₀) := by
  induction w with
  | nil =>
    intro _ _
    exact ulinS_mono ulinS_one (by simp) (by simp) (by simp) (by simp)
  | @cons _ _ _ _ _ _ _ _ h T₂ k₂ hh letter tail ih =>
    intro hk hT
    have hT0 : 0 ≤ T₂ := ulinWord_total_nonneg tail
    have hc0 : (0 : ℝ) ≤ (k₂ : ℝ) := Nat.cast_nonneg k₂
    have hcz : 0 ≤ (k₂ : ℝ) * ζ₀ := mul_nonneg hc0 hζ0
    push_cast at hk
    have hk' : 6 * (k₂ : ℝ) * ζ₀ ≤ 1 / 2 := by nlinarith [hcz, hζ0]
    have hT' : 20 * T₂ ^ 2 ≤ 1 / 2 := by nlinarith [mul_nonneg hh hT0, sq_nonneg h]
    have hm := ulinS_mul letter (ih hk' hT')
    have hgB : (κ + 6 * (k₂ : ℝ) * ζ₀) * T₂ + 20 * T₂ ^ 3 ≤ 2 * T₂ := by
      have h1 : κ + 6 * (k₂ : ℝ) * ζ₀ + 20 * T₂ ^ 2 ≤ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hT0
      nlinarith [h2]
    have p1 : 0 ≤ (k₂ : ℝ) * ζ₀ * h := mul_nonneg hcz hh
    have p2 : κ * ((k₂ : ℝ) * ζ₀ * h) ≤ (k₂ : ℝ) * ζ₀ * h := mul_le_of_le_one_left p1 hκ1
    have p3 : 0 ≤ ζ₀ * h := mul_nonneg hζ0 hh
    have p4 : 0 ≤ h * T₂ ^ 2 := mul_nonneg hh (sq_nonneg T₂)
    have p5 : 0 ≤ h ^ 2 * T₂ := mul_nonneg (sq_nonneg h) hT0
    have p6 : 0 ≤ h ^ 3 := pow_nonneg hh 3
    have p7 : ζ₀ * ((κ + 6 * (k₂ : ℝ) * ζ₀) * T₂ + 20 * T₂ ^ 3) ≤ ζ₀ * (2 * T₂) :=
      mul_le_mul_of_nonneg_left hgB hζ0
    refine ulinS_mono hm ?_ ?_ ?_ ?_
    · linarith
    · nlinarith [sq_nonneg h]
    · push_cast
      nlinarith [p1, p2, p3, p4, p5, p6, p7]
    · push_cast
      linarith

end

end Aperanton.LinearPartOfTheOuterDifferenceOfAProductOfTriplesOfUnitaryMatrices4D
