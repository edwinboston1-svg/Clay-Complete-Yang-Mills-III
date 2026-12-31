/-
  Aperanton/LanglandsFunctorialBricks.lean

  FUNCTORIALITY AT THE LEVEL OF SATAKE PARAMETERS, AND TWO RECIPROCITY INSTANCES.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 5.3, staked at a7ebebb313 before this file existed.  Seat iii-6f, 2026-11-16.

  A Satake parameter is a conjugacy class of matrices; its local factor is `charpolyRev A = det (1 - X A)`.

  WHAT THIS FILE PROVES.
    F1  `sym2`: the symmetric square of a two by two matrix, `sym2_one`, `sym2_mul` (a homomorphism `GL₂ → GL₃`).
    F2  `trace_sym2`, `det_sym2`: `tr (sym2 A) = heckeSeq (tr A) (det A) 2` and `det (sym2 A) = (det A)³`.
    F3  `charpolyRev_sym2`: the local factor of the symmetric square,
        `1 - (t² - d) X + d (t² - d) X² - d³ X³` with `t = tr A`, `d = det A`.
    F4  `charpolyRev_fromBlocks`: the local factor of a sum of two parameters is the product of their factors.
    F5  `charpolyRev_units_conj`: the local factor is a function of the conjugacy class.
    R1  `cm_inert_charsum`: for a prime `p ≡ 3 (mod 4)`, `∑ x, χ (x³ - x) = 0`, `χ` the quadratic character of `𝔽_p`.
    R2  `cm_inert_card`: for such `p` the curve `y² = x³ - x` has exactly `p` affine points over `𝔽_p`.
    R3  `not_sum_two_squares_of_three_mod_four`: for such `p` no two integers have `a² + b² = p`.
        R2 and R3 are the two sides of the reciprocity law of this curve at an inert prime: `a_p = 0`, and the sum over
        the elements of norm `p` of `ℤ[i]` on the automorphic side is empty (`cm_inert_trace_zero_and_not_norm`).
    R4  `cyclotomic_decomposition_trivial_iff`: for `p ∤ n` and a prime `P` of `ℚ(ζ_n)` above `p`, the decomposition
        group of `P` is trivial iff `p ≡ 1 (mod n)`.  A COROLLARY of Mathlib's
        `IsCyclotomicExtension.Rat.galEquivZMod_stabilizer`; nothing of the reciprocity law is proved here.

  WHAT IT DOES NOT.  No automorphic representation and no Galois representation is defined here.  F1 to F5 are the
  identities a functorial transfer must satisfy at an unramified place; the transfer itself (Gelbart–Jacquet for the
  symmetric square) is not proved.  The split primes of R1 to R3 (`a_p = 2a` with `p = a² + b²`) are open in the kernel.

  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.HeckeSatakeRankOne

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.LanglandsBricks

open Matrix Polynomial
open Aperanton.HeckeSatake

/-! ## F: the symmetric square, the sum and the class function -/

section Parameters

variable {R : Type*} [CommRing R]

/-- **F1.** The symmetric square of `A = (a b; c d)` on the basis `e₁², e₁e₂, e₂²`. -/
def sym2 (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  !![A 0 0 ^ 2, A 0 0 * A 0 1, A 0 1 ^ 2;
     2 * A 0 0 * A 1 0, A 0 0 * A 1 1 + A 0 1 * A 1 0, 2 * A 0 1 * A 1 1;
     A 1 0 ^ 2, A 1 0 * A 1 1, A 1 1 ^ 2]

theorem sym2_one : sym2 (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym2]

/-- **F1.** The symmetric square is multiplicative: it is a homomorphism of the dual groups. -/
theorem sym2_mul (A B : Matrix (Fin 2) (Fin 2) R) : sym2 (A * B) = sym2 A * sym2 B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym2, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

/-- **F2.** The trace of the symmetric square is the Hecke sequence at the index two. -/
theorem trace_sym2 (A : Matrix (Fin 2) (Fin 2) R) :
    (sym2 A).trace = heckeSeq A.trace A.det 2 := by
  have h : heckeSeq A.trace A.det 2 = A.trace * A.trace - A.det * 1 := rfl
  rw [h, Matrix.trace_fin_three, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp [sym2]
  ring

/-- **F2.** The determinant of the symmetric square is the cube of the determinant. -/
theorem det_sym2 (A : Matrix (Fin 2) (Fin 2) R) : (sym2 A).det = A.det ^ 3 := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp [sym2]
  ring

/-- **F3.** The local factor of the symmetric square. -/
theorem charpolyRev_sym2 (A : Matrix (Fin 2) (Fin 2) R) :
    (sym2 A).charpolyRev
      = 1 - C (A.trace ^ 2 - A.det) * X + C (A.det * (A.trace ^ 2 - A.det)) * X ^ 2
        - C (A.det ^ 3) * X ^ 3 := by
  have h2 : (C (2 : R) : R[X]) = 2 := map_ofNat C 2
  simp [Matrix.charpolyRev, Matrix.det_fin_three, Matrix.trace_fin_two, Matrix.det_fin_two, sym2, h2]
  ring

/-- **F4.** The local factor of a sum of two parameters is the product of their local factors. -/
theorem charpolyRev_fromBlocks {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) :
    (Matrix.fromBlocks A 0 0 B).charpolyRev = A.charpolyRev * B.charpolyRev := by
  have h : (1 : Matrix (m ⊕ n) (m ⊕ n) R[X]) - (X : R[X]) • (Matrix.fromBlocks A 0 0 B).map C
      = Matrix.fromBlocks (1 - (X : R[X]) • A.map C) 0 0 (1 - (X : R[X]) • B.map C) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  unfold Matrix.charpolyRev
  rw [h, Matrix.det_fromBlocks_zero₂₁]

/-- **F5.** The local factor depends on the conjugacy class only. -/
theorem charpolyRev_units_conj {n : Type*} [Fintype n] [DecidableEq n]
    (P : (Matrix n n R)ˣ) (A : Matrix n n R) :
    (P.val * A * P⁻¹.val).charpolyRev = A.charpolyRev := by
  rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, Matrix.coe_units_inv,
    Matrix.charpoly_units_conj]

end Parameters

/-! ## R1 to R3: the curve `y² = x³ - x` at an inert prime -/

section CM

/-- **R1.** At a prime `p ≡ 3 (mod 4)` the character sum of `x³ - x` vanishes: `x ↦ -x` changes its sign. -/
theorem cm_inert_charsum (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x) = 0 := by
  have hp2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hp2, ZMod.card, ZMod.χ₄_nat_three_mod_four hp]
  have hre : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 - x)
      = ∑ x : ZMod p, quadraticChar (ZMod p) ((-x) ^ 3 - (-x)) :=
    (Equiv.sum_comp (Equiv.neg (ZMod p)) fun x => quadraticChar (ZMod p) (x ^ 3 - x)).symm
  have hterm : ∀ x : ZMod p,
      quadraticChar (ZMod p) ((-x) ^ 3 - (-x)) = -quadraticChar (ZMod p) (x ^ 3 - x) := by
    intro x
    have e : (-x) ^ 3 - (-x) = (-1) * (x ^ 3 - x) := by ring
    rw [e, map_mul, hneg, neg_one_mul]
  rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_neg_distrib] at hre
  omega

/-- **R2.** At a prime `p ≡ 3 (mod 4)` the curve `y² = x³ - x` has exactly `p` affine points over `𝔽_p`. -/
theorem cm_inert_card (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    (Finset.univ.filter fun P : ZMod p × ZMod p => P.2 ^ 2 = P.1 ^ 3 - P.1).card = p := by
  have hp2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hfib : ∀ x : ZMod p,
      ((Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 - x).card : ℤ)
        = quadraticChar (ZMod p) (x ^ 3 - x) + 1 := by
    intro x
    rw [← quadraticChar_card_sqrts hp2 (x ^ 3 - x), Set.toFinset_ofPred]
  have hsplit : (Finset.univ.filter fun P : ZMod p × ZMod p => P.2 ^ 2 = P.1 ^ 3 - P.1).card
      = ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 - x).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type]
  have hZ : ((Finset.univ.filter fun P : ZMod p × ZMod p => P.2 ^ 2 = P.1 ^ 3 - P.1).card : ℤ)
      = (p : ℤ) := by
    rw [hsplit, Nat.cast_sum, Finset.sum_congr rfl fun x _ => hfib x, Finset.sum_add_distrib,
      cm_inert_charsum p hp, zero_add]
    simp
  exact_mod_cast hZ

/-- **R3.** A number `≡ 3 (mod 4)` is not a sum of two squares. -/
theorem not_sum_two_squares_of_three_mod_four {n : ℕ} (hn : n % 4 = 3) (a b : ℤ) :
    a ^ 2 + b ^ 2 ≠ (n : ℤ) := by
  intro h
  have hn4 : ((n : ℤ) : ZMod 4) = 3 := by
    have h' : ((n : ℕ) : ZMod 4) = ((n % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod n 4).symm
    rw [Int.cast_natCast, h', hn]
    rfl
  have h4 := congrArg (fun z : ℤ => (z : ZMod 4)) h
  simp only [Int.cast_add, Int.cast_pow] at h4
  rw [hn4] at h4
  revert h4
  generalize (a : ZMod 4) = x
  generalize (b : ZMod 4) = y
  revert x y
  decide

/-- **The two sides at an inert prime, each zero.** With the point at infinity the curve `y² = x³ - x` has `p + 1` points,
so its trace of Frobenius is `0`; and `p` is not a norm from `ℤ[i]`, so the sum over the elements of norm `p` that
gives the `p`-th coefficient on the automorphic side is empty.  No automorphic object is defined in this file: that
these are the two sides of a reciprocity law is the classical reading, not a statement of the kernel. -/
theorem cm_inert_trace_zero_and_not_norm (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ((p : ℤ) + 1
        - (((Finset.univ.filter fun P : ZMod p × ZMod p => P.2 ^ 2 = P.1 ^ 3 - P.1).card : ℤ) + 1) = 0)
      ∧ ∀ a b : ℤ, a ^ 2 + b ^ 2 ≠ (p : ℤ) := by
  refine ⟨?_, not_sum_two_squares_of_three_mod_four hp⟩
  rw [cm_inert_card p hp]
  ring

end CM

/-! ## R4: the splitting law of the cyclotomic fields, from Mathlib -/

section Cyclotomic

open NumberField MulAction Ideal
open scoped Pointwise

variable (n : ℕ) [NeZero n] (K : Type*) [Field K] [NumberField K]
  [hK : IsCyclotomicExtension {n} ℚ K]
  (p : ℕ) [hp : Fact (Nat.Prime p)] (P : Ideal (𝓞 K)) [P.IsMaximal]
  [P.LiesOver (Ideal.span {(p : ℤ)})]

include hK in
/-- **R4 (W = 0).** For `p ∤ n`, the decomposition group of a prime of `ℚ(ζ_n)` above `p` is trivial iff
`p ≡ 1 (mod n)`.  This is Mathlib's `IsCyclotomicExtension.Rat.galEquivZMod_stabilizer` read at the trivial subgroup. -/
theorem cyclotomic_decomposition_trivial_iff (hn : p.Coprime n) :
    stabilizer (K ≃ₐ[ℚ] K) P = ⊥ ↔ (p : ZMod n) = 1 := by
  rw [← map_eq_bot_iff (IsCyclotomicExtension.Rat.galEquivZMod n K).mapSubgroup,
    IsCyclotomicExtension.Rat.galEquivZMod_stabilizer n K p P hn, Subgroup.zpowers_eq_bot, Units.ext_iff,
    ZMod.coe_unitOfCoprime, Units.val_one]

end Cyclotomic

end Aperanton.LanglandsBricks

#print axioms Aperanton.LanglandsBricks.sym2_one
#print axioms Aperanton.LanglandsBricks.sym2_mul
#print axioms Aperanton.LanglandsBricks.trace_sym2
#print axioms Aperanton.LanglandsBricks.det_sym2
#print axioms Aperanton.LanglandsBricks.charpolyRev_sym2
#print axioms Aperanton.LanglandsBricks.charpolyRev_fromBlocks
#print axioms Aperanton.LanglandsBricks.charpolyRev_units_conj
#print axioms Aperanton.LanglandsBricks.cm_inert_charsum
#print axioms Aperanton.LanglandsBricks.cm_inert_card
#print axioms Aperanton.LanglandsBricks.not_sum_two_squares_of_three_mod_four
#print axioms Aperanton.LanglandsBricks.cm_inert_trace_zero_and_not_norm
#print axioms Aperanton.LanglandsBricks.cyclotomic_decomposition_trivial_iff
