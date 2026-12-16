/-
  Aperanton/SymmetricPowerTrace.lean

  THE TRACE OF THE SYMMETRIC POWER OF A TWO BY TWO MATRIX, IN EVERY COMMUTATIVE RING AND AT EVERY `m`, AND THE
  TRACE OF THE POPA–ZAGIER ELEMENT `pzTtilde p` ON THE POLYNOMIALS OF DEGREE AT MOST `m`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 73, module A, items ST1 to ST3, staked at dc3c981876 before this file existed.  Seat bb5b99c7,
  2026-11-18.  They are the nodes (N1a), (N1b) of the route of 63.3.

  WHAT THIS FILE PROVES.
    ST1  `symMat_trace`: `Matrix.trace (symMat m a b c d) = heckeSeq (a + d) (a * d - b * c) m`, in every
         commutative ring.
    ST2  `matOfZ_trace`: `Matrix.trace (matOfZ m M) = heckeSeq (M.tr : ℚ) (M.det : ℚ) m`.
    ST3  `pzTtilde_trace`: for `m` even and `p` prime,
         `Matrix.trace (matRp m (pzTtilde p)) = p^(m+1) - 1 - Σ_{t² < 4p} heckeSeq t p m * hurwitzH (4p - t²)`.
    With them: the entries of the symmetric power of a triangular matrix (`iterate_mulLinStep_zero_left`,
    `iterate_mulLinStep_apply_zero`, `iterate_mulLinStep_one_one`, `symMat_triangular_diag`,
    `symMat_unipotent_apply`), `heckeSeq_map`, and at an even `m` the relations `matOfZ_S_sq`, `matOfZ_U_cube`
    and the six actions `matRp_lS`, …, `matRp_rU2`.

  THE ROAD.  ST1 over `ℂ`: a triangular matrix has the diagonal `a^(m-j) d^j` and `heckeSeq_satake` reads the sum;
  a matrix with `c ≠ 0` is conjugate to a triangular one through a root of its characteristic polynomial, and
  `symMat_mul` carries the conjugation.  Then `ℤ` by the injection into `ℂ`, then `ℤ[X₀, X₁, X₂, X₃]` (a
  polynomial that vanishes at every integer point is zero), then every commutative ring by evaluation.
  ST3 is the proof of `pz_trace_V10_prime` (desk agy-r2, `PopaZagierAlgebra`) with `m` for `10` and ST1 for
  `sym10_trace_eq_heckeSeq`, which is by expansion at the size eleven.

  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.SymmetricPowerAction

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

namespace Aperanton.SymmetricPowerTrace

open Finset Matrix
open Aperanton.HeckeSatake
open Aperanton.PopaZagierCones
open Aperanton.PopaZagierAlgebra (mulLinStep)
open Aperanton.DeltaLaw (hurwitzH)
open Aperanton.SymmetricPowerAction

/-! ### A. The iterates of a step, and the triangular matrices -/

section Ring

variable {R : Type*} [CommRing R]

/-- The step by `dY` alone is a shift. -/
theorem iterate_mulLinStep_zero_left (d : R) (f : ℕ → R) :
    ∀ j i : ℕ, ((mulLinStep 0 d)^[j] f) i = if j ≤ i then d ^ j * f (i - j) else 0
  | 0, i => by simp
  | j + 1, i => by
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => simp [mulLinStep]
    | succ i =>
      simp only [mulLinStep]
      rw [zero_mul, zero_add, iterate_mulLinStep_zero_left d f j i]
      by_cases h : j ≤ i
      · rw [ifPos h, ifPos (Nat.succ_le_succ h), Nat.add_sub_add_right, pow_succ]
        ring
      · rw [ifNeg h, ifNeg (fun h' ↦ h (Nat.le_of_succ_le_succ h')), mul_zero]

/-- The value at the index zero of the iterates of a step. -/
theorem iterate_mulLinStep_apply_zero (a b : R) (f : ℕ → R) :
    ∀ n : ℕ, ((mulLinStep a b)^[n] f) 0 = a ^ n * f 0
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    simp only [mulLinStep]
    rw [iterate_mulLinStep_apply_zero a b f n, pow_succ]
    ring

/-- The iterates of the step by `X + Y` are the rows of Pascal's triangle. -/
theorem iterate_mulLinStep_one_one :
    ∀ n i : ℕ, ((mulLinStep (1 : R) 1)^[n] (fun i ↦ if i = 0 then 1 else 0)) i = (n.choose i : R)
  | 0, i => by
    cases i with
    | zero => simp
    | succ i => simp
  | n + 1, i => by
    rw [Function.iterate_succ_apply']
    cases i with
    | zero =>
      simp only [mulLinStep]
      rw [iterate_mulLinStep_one_one n 0]
      simp
    | succ i =>
      simp only [mulLinStep]
      rw [iterate_mulLinStep_one_one n (i + 1), iterate_mulLinStep_one_one n i,
        Nat.choose_succ_succ]
      push_cast
      ring

/-- The diagonal of the symmetric power of an upper triangular matrix. -/
theorem symMat_triangular_diag (m : ℕ) (a b d : R) (j : Fin (m + 1)) :
    symMat m a b 0 d j j = a ^ (m - j.val) * d ^ j.val := by
  change symCol m a b 0 d j.val j.val = _
  unfold symCol
  rw [iterate_mulLinStep_zero_left, ifPos le_rfl, Nat.sub_self, iterate_mulLinStep_apply_zero,
    ifPos rfl, mul_one, mul_comm]

/-- The symmetric power of `(1, 1; 0, 1)`, the substitution `X ↦ X + Y`: lower triangular, binomial. -/
theorem symMat_unipotent_apply (m : ℕ) (i j : Fin (m + 1)) :
    symMat m (1 : R) 1 0 1 i j =
      if j.val ≤ i.val then ((m - j.val).choose (i.val - j.val) : R) else 0 := by
  change symCol m (1 : R) 1 0 1 j.val i.val = _
  unfold symCol
  rw [iterate_mulLinStep_zero_left, iterate_mulLinStep_one_one, one_pow, one_mul]

/-- **The triangular case of ST1.** -/
theorem symMat_trace_triangular (m : ℕ) (a b d : R) :
    Matrix.trace (symMat m a b 0 d) = heckeSeq (a + d) (a * d) m := by
  have h := heckeSeq_satake d a m
  rw [add_comm a d, mul_comm a d, h]
  unfold Matrix.trace
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ d ^ i * a ^ (m - i)) (m + 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, symMat_triangular_diag, mul_comm]

/-- The Hecke sequence commutes with a homomorphism of rings. -/
theorem heckeSeq_map {S : Type*} [CommRing S] (φ : R →+* S) (t N : R) :
    ∀ n : ℕ, φ (heckeSeq t N n) = heckeSeq (φ t) (φ N) n
  | 0 => by rw [heckeSeq_zero, heckeSeq_zero, map_one]
  | 1 => by rw [heckeSeq_one, heckeSeq_one]
  | n + 2 => by
    rw [heckeSeq_succ_succ, heckeSeq_succ_succ, map_sub, map_mul, map_mul,
      heckeSeq_map φ t N (n + 1), heckeSeq_map φ t N n]

/-- The trace commutes with a homomorphism of rings. -/
theorem trace_map_ringHom {S : Type*} [CommRing S] {n : Type*} [Fintype n] (φ : R →+* S)
    (A : Matrix n n R) : (A.map φ).trace = φ A.trace := by
  unfold Matrix.trace
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ rfl

/-- ST1 is carried along a homomorphism of rings. -/
theorem symMat_trace_of_map {S : Type*} [CommRing S] (φ : R →+* S) (m : ℕ) (a b c d : R)
    (h : Matrix.trace (symMat m a b c d) = heckeSeq (a + d) (a * d - b * c) m) :
    Matrix.trace (symMat m (φ a) (φ b) (φ c) (φ d)) =
      heckeSeq (φ a + φ d) (φ a * φ d - φ b * φ c) m := by
  have h' := congrArg φ h
  rw [← trace_map_ringHom, symMat_map, heckeSeq_map, map_add, map_sub, map_mul, map_mul] at h'
  exact h'

end Ring

/-! ### B. ST1 over the complex numbers -/

/-- Two matrices with `Q A = B Q` and `Q' Q = 1` have the same trace. -/
theorem trace_eq_of_conj {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [CommRing K]
    {A B Q Q' : Matrix n n K} (h : Q * A = B * Q) (hQ : Q' * Q = 1) : A.trace = B.trace := by
  have hQ' : Q * Q' = 1 := mul_eq_one_comm.mp hQ
  calc A.trace = (Q' * Q * A).trace := by rw [hQ, Matrix.one_mul]
    _ = (Q' * (B * Q)).trace := by rw [Matrix.mul_assoc, h]
    _ = (B * Q * Q').trace := Matrix.trace_mul_comm _ _
    _ = B.trace := by rw [Matrix.mul_assoc, hQ', Matrix.mul_one]

/-- ST1 at a matrix with `c ≠ 0` whose characteristic polynomial has the root `α`. -/
theorem symMat_trace_of_root {K : Type*} [Field K] [Infinite K] (m : ℕ) (a b c d α : K)
    (hc : c ≠ 0) (hα : α * α = (a + d) * α - (a * d - b * c)) :
    Matrix.trace (symMat m a b c d) = heckeSeq (a + d) (a * d - b * c) m := by
  have h1 : symMat m (α - d) 1 c 0 * symMat m a b c d =
      symMat m α 1 0 (a + d - α) * symMat m (α - d) 1 c 0 := by
    rw [← symMat_mul, ← symMat_mul]
    have e1 : a * (α - d) + b * c = (α - d) * α + 1 * 0 := by linear_combination (-1 : K) * hα
    have e2 : a * 1 + b * 0 = (α - d) * 1 + 1 * (a + d - α) := by ring
    have e3 : c * (α - d) + d * c = c * α + 0 * 0 := by ring
    have e4 : c * 1 + d * 0 = c * 1 + 0 * (a + d - α) := by ring
    rw [e1, e2, e3, e4]
  have h2 : symMat m 0 c⁻¹ 1 (-(α - d) * c⁻¹) * symMat m (α - d) 1 c 0 = 1 := by
    rw [← symMat_mul]
    have e1 : (α - d) * 0 + 1 * 1 = (1 : K) := by ring
    have e2 : (α - d) * c⁻¹ + 1 * (-(α - d) * c⁻¹) = 0 := by ring
    have e3 : c * 0 + 0 * 1 = (0 : K) := by ring
    have e4 : c * c⁻¹ + 0 * (-(α - d) * c⁻¹) = 1 := by rw [mul_inv_cancel₀ hc]; ring
    rw [e1, e2, e3, e4, symMat_one]
  rw [trace_eq_of_conj h1 h2, symMat_trace_triangular]
  have e5 : α + (a + d - α) = a + d := by ring
  have e6 : α * (a + d - α) = a * d - b * c := by linear_combination (-1 : K) * hα
  rw [e5, e6]

/-- **ST1 over `ℂ`.** -/
theorem symMat_trace_complex (m : ℕ) (a b c d : ℂ) :
    Matrix.trace (symMat m a b c d) = heckeSeq (a + d) (a * d - b * c) m := by
  by_cases hc : c = 0
  · subst hc
    rw [symMat_trace_triangular, mul_zero, sub_zero]
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((a + d) ^ 2 - 4 * (a * d - b * c))
      (n := 2) (by norm_num)
    refine symMat_trace_of_root m a b c d ((a + d + s) / 2) hc ?_
    linear_combination (1 / 4 : ℂ) * hs

/-- **ST1 over `ℤ`.** -/
theorem symMat_trace_int (m : ℕ) (a b c d : ℤ) :
    Matrix.trace (symMat m a b c d) = heckeSeq (a + d) (a * d - b * c) m := by
  apply Int.cast_injective (α := ℂ)
  change Int.castRingHom ℂ (Matrix.trace (symMat m a b c d)) =
    Int.castRingHom ℂ (heckeSeq (a + d) (a * d - b * c) m)
  rw [← trace_map_ringHom, symMat_map, heckeSeq_map, map_add, map_sub, map_mul, map_mul]
  exact symMat_trace_complex m _ _ _ _

/-- **ST1.** The trace of the symmetric power of a two by two matrix is the Hecke sequence of its trace and
its determinant, in every commutative ring. -/
theorem symMat_trace {R : Type*} [CommRing R] (m : ℕ) (a b c d : R) :
    Matrix.trace (symMat m a b c d) = heckeSeq (a + d) (a * d - b * c) m := by
  have huniv : Matrix.trace (symMat m (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ)
        (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)) =
      heckeSeq ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) + MvPolynomial.X 3)
        (MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2) m := by
    refine MvPolynomial.funext fun x ↦ ?_
    have hL : MvPolynomial.eval x (Matrix.trace (symMat m (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ)
        (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3))) =
        Matrix.trace (symMat m (x 0) (x 1) (x 2) (x 3)) := by
      rw [← trace_map_ringHom, symMat_map, MvPolynomial.eval_X, MvPolynomial.eval_X,
        MvPolynomial.eval_X, MvPolynomial.eval_X]
    have hR : MvPolynomial.eval x (heckeSeq ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) +
        MvPolynomial.X 3) (MvPolynomial.X 0 * MvPolynomial.X 3 -
          MvPolynomial.X 1 * MvPolynomial.X 2) m) =
        heckeSeq (x 0 + x 3) (x 0 * x 3 - x 1 * x 2) m := by
      rw [heckeSeq_map, map_add, map_sub, map_mul, map_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_X]
    rw [hL, hR]
    exact symMat_trace_int m _ _ _ _
  have h := symMat_trace_of_map
    (MvPolynomial.eval₂Hom (Int.castRingHom R) (![a, b, c, d] : Fin 4 → R)) m _ _ _ _ huniv
  have e0 : MvPolynomial.eval₂Hom (Int.castRingHom R) (![a, b, c, d] : Fin 4 → R)
      (MvPolynomial.X 0) = a := by simp
  have e1 : MvPolynomial.eval₂Hom (Int.castRingHom R) (![a, b, c, d] : Fin 4 → R)
      (MvPolynomial.X 1) = b := by simp
  have e2 : MvPolynomial.eval₂Hom (Int.castRingHom R) (![a, b, c, d] : Fin 4 → R)
      (MvPolynomial.X 2) = c := by simp
  have e3 : MvPolynomial.eval₂Hom (Int.castRingHom R) (![a, b, c, d] : Fin 4 → R)
      (MvPolynomial.X 3) = d := by simp
  rw [e0, e1, e2, e3] at h
  exact h

/-! ### C. ST2, and the generators at an even `m` -/

/-- **ST2.** The trace of an integer matrix on the polynomials of degree at most `m`. -/
theorem matOfZ_trace (m : ℕ) (M : Mat2Z) :
    Matrix.trace (matOfZ m M) = heckeSeq (M.tr : ℚ) (M.det : ℚ) m := by
  unfold matOfZ Mat2Z.tr Mat2Z.det
  rw [symMat_trace, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_mul]

theorem matOfZ_S_sq (m : ℕ) (hm : Even m) : matOfZ m matS * matOfZ m matS = 1 := by
  rw [← matOfZ_mul]
  have h : matS.mul matS = matI.neg := by decide
  rw [h, matOfZ_neg m hm, matOfZ_matI]

theorem matOfZ_U_sq (m : ℕ) : matOfZ m matU2 = matOfZ m matU * matOfZ m matU := by
  rw [← matOfZ_mul]
  have h : matU.mul matU = matU2 := by decide
  rw [h]

theorem matOfZ_U_cube (m : ℕ) (hm : Even m) :
    matOfZ m matU * matOfZ m matU * matOfZ m matU = 1 := by
  rw [← matOfZ_mul, ← matOfZ_mul]
  have h : matU.mul (matU.mul matU) = matI.neg := by decide
  rw [h, matOfZ_neg m hm, matOfZ_matI]

theorem matRp_lS (m : ℕ) (hm : Even m) (ξ : Rp) : matRp m (lS ξ) = matRp m ξ * matOfZ m matS :=
  matRp_lAct_mul m hm equivLeftS matS (fun _ ↦ rfl) ξ

theorem matRp_rS (m : ℕ) (hm : Even m) (ξ : Rp) : matRp m (rS ξ) = matOfZ m matS * matRp m ξ :=
  matRp_rAct_mul m hm equivRightS matS (fun _ ↦ rfl) ξ

theorem matRp_lU (m : ℕ) (hm : Even m) (ξ : Rp) : matRp m (lU ξ) = matRp m ξ * matOfZ m matU :=
  matRp_lAct_mul m hm equivLeftU matU (fun _ ↦ rfl) ξ

theorem matRp_lU2 (m : ℕ) (hm : Even m) (ξ : Rp) :
    matRp m (lU2 ξ) = matRp m ξ * matOfZ m matU2 :=
  matRp_lAct_mul m hm equivLeftU2 matU2 (fun _ ↦ rfl) ξ

theorem matRp_rU (m : ℕ) (hm : Even m) (ξ : Rp) : matRp m (rU ξ) = matOfZ m matU * matRp m ξ :=
  matRp_rAct_mul m hm equivRightU matU (fun _ ↦ rfl) ξ

theorem matRp_rU2 (m : ℕ) (hm : Even m) (ξ : Rp) :
    matRp m (rU2 ξ) = matOfZ m matU2 * matRp m ξ :=
  matRp_rAct_mul m hm equivRightU2 matU2 (fun _ ↦ rfl) ξ

/-! ### D. ST3: the trace of `pzTtilde p` -/

/-- **ST3.** At an even `m` and a prime `p`, the trace of `pzTtilde p` on the polynomials of degree at most `m`
is `p^(m+1) - 1 - Σ_{t² < 4p} heckeSeq t p m * hurwitzH (4p - t²)`. -/
theorem pzTtilde_trace (m : ℕ) (hm : Even m) {p : ℕ} (hp : p.Prime) :
    Matrix.trace (matRp m (pzTtilde p)) =
      (p : ℚ) ^ (m + 1) - 1 -
        ∑ t ∈ (Finset.Icc (-(2 * (p : ℤ))) (2 * (p : ℤ))).filter (fun t : ℤ ↦ t ^ 2 < 4 * (p : ℤ)),
          heckeSeq (t : ℚ) (p : ℚ) m * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2)) := by
  have h12 := congrArg (fun ξ ↦ Matrix.trace (matRp m ξ)) (pz_lemma5_eq12_eq13 hp.pos)
  simp only [matRp_add, matRp_sub, matRp_neg, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_neg] at h12
  have hS2 := matOfZ_S_sq m hm
  have hU2_eq := matOfZ_U_sq m
  have hU3 := matOfZ_U_cube m hm
  have hcommX : Matrix.trace (matRp m (lS (rS (pzX p)))) = Matrix.trace (matRp m (pzX p)) := by
    rw [matRp_lS m hm, matRp_rS m hm, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS2,
      Matrix.one_mul]
  have hcommY : Matrix.trace (matRp m (lU2 (rU (pzY p)))) = Matrix.trace (matRp m (pzY p)) := by
    rw [matRp_lU2 m hm, matRp_rU m hm, hU2_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU3,
      Matrix.one_mul]
  have hcommZ : Matrix.trace (matRp m (lU2 (rU (pzZ p)))) = Matrix.trace (matRp m (pzZ p)) := by
    rw [matRp_lU2 m hm, matRp_rU m hm, hU2_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU3,
      Matrix.one_mul]
  rw [hcommX, sub_self, hcommY, sub_self, hcommZ, sub_self, add_zero, add_zero, add_zero] at h12
  have ecast : (((p : ℤ) : ℤ) : ℚ) = (p : ℚ) := Int.cast_natCast p
  -- the trace of `pzH p`
  obtain ⟨hH_tr, hH_sum⟩ := pzH_trace_and_sum_prime hp
  have htrH : Matrix.trace (matRp m (pzH p)) = (p : ℚ) ^ (m + 1) - 1 := by
    unfold matRp Finsupp.sum
    rw [Matrix.trace_sum]
    have hcongr : ∀ M ∈ (pzH p).support, Matrix.trace (pzH p M • matOfZ m M.1) =
        pzH p M * heckeSeq ((p : ℚ) + 1) (p : ℚ) m := by
      intro M hM
      have hnz : pzH p M ≠ 0 := Finsupp.mem_support_iff.mp hM
      rw [pzH_apply hp.pos] at hnz
      have hdet : M.1.det = (p : ℤ) := by
        by_contra hnd
        rw [ifNeg hnd] at hnz
        exact hnz rfl
      have htrM := hH_tr M hM
      rw [Matrix.trace_smul, smul_eq_mul, matOfZ_trace, htrM, hdet, Int.cast_add, Int.cast_one,
        ecast]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
    change totalSum (pzH p) * heckeSeq ((p : ℚ) + 1) (p : ℚ) m = _
    rw [hH_sum]
    have hw := heckeSeq_weyl (p : ℚ) (1 : ℚ) m
    rw [mul_one, one_pow] at hw
    exact hw
  -- the trace of `pzE p`
  obtain ⟨hE_bd, hE_slice⟩ := pzE_trace_sum hp.pos
  have htrE : Matrix.trace (matRp m (pzE p)) =
      ∑ t ∈ (Finset.Icc (-(2 * (p : ℤ))) (2 * (p : ℤ))).filter (fun t : ℤ ↦ t ^ 2 < 4 * (p : ℤ)),
        heckeSeq (t : ℚ) (p : ℚ) m * hurwitzH (Int.toNat (4 * (p : ℤ) - t ^ 2)) := by
    unfold matRp Finsupp.sum
    rw [Matrix.trace_sum]
    have hdetE : ∀ M ∈ (pzE p).support, M.1.det = (p : ℤ) := by
      intro M hM
      have hnz : pzE p M ≠ 0 := Finsupp.mem_support_iff.mp hM
      rw [pzE_apply hp.pos] at hnz
      by_contra hnd
      rw [ifNeg hnd] at hnz
      exact hnz rfl
    have hmaps : ∀ M ∈ (pzE p).support, M.1.tr ∈
        (Finset.Icc (-(2 * (p : ℤ))) (2 * (p : ℤ))).filter (fun t : ℤ ↦ t ^ 2 < 4 * (p : ℤ)) := by
      intro M hM
      have hlt := hE_bd M hM
      have habs : |M.1.tr| ≤ 2 * (p : ℤ) := by
        rw [abs_le]
        constructor <;> nlinarith
      rw [abs_le] at habs
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr habs, hlt⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hslice := hE_slice t (Finset.mem_filter.mp ht).2
    rw [← hslice]
    unfold sliceSum Finsupp.sum
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    dsimp only
    by_cases htrM : M.1.tr = t
    · rw [ifPos htrM, ifPos htrM, Matrix.trace_smul, smul_eq_mul, matOfZ_trace, htrM,
        hdetE M hM, ecast, mul_comm]
    · rw [ifNeg htrM, ifNeg htrM, mul_zero]
  rw [← h12, htrH, htrE]
  ring

end Aperanton.SymmetricPowerTrace
