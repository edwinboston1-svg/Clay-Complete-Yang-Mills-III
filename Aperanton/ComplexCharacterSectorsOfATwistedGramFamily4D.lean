/-
  Aperanton.ComplexCharacterSectorsOfATwistedGramFamily4D
  The two sector facts with complex characters, from one relation of the twisted Gram matrices:
  the sector of a character is the real part of the trace of a power of one positive
  semidefinite complex matrix, so it is not negative and its value at the doubled time is at most
  its square.
-/
import Aperanton.CentreFluxSectorTrace4D

set_option linter.style.header false

/-!
# Complex-character sectors of a twisted Gram family

Let `G` be the Gram matrix of the slice modes and `Gt a` the Gram matrix twisted by the element `a`
of a finite commutative group `A` (for a sign twist, `Gt a = diagonal (sliceSign a) * G`). The
truncated partition function twisted by `a` on the time side `n + 1` is `tr (G ^ n * Gt a)`.
Assume the one relation `Gt a * Gt b = Gt (a + b) * G`.

For a character `ψ : AddChar A ℂ` put
`sectorMatrix ψ = |A|⁻¹ ∑ a, conj (ψ a) • Gt a` (a complex matrix) and
`sectorTrace n ψ = |A|⁻¹ ∑ a, Re (ψ a) · tr (G ^ n * Gt a)` (the sector at the time side `n + 1`).

* `sectorMatrix_mul_self`: `sectorMatrix ψ * sectorMatrix ψ = sectorMatrix ψ * G`.
* `sectorMatrix_mul_pow`: `sectorMatrix ψ * G ^ n = sectorMatrix ψ ^ (n + 1)`.
* `sectorTrace_eq`: `sectorTrace n ψ = Re tr (sectorMatrix ψ ^ (n + 1))`.
* `sectorTrace_nonneg`: if `sectorMatrix ψ` is positive semidefinite, `0 ≤ sectorTrace n ψ`.
* `sectorTrace_double_le_sq`: then `sectorTrace (2 n + 1) ψ ≤ (sectorTrace n ψ) ^ 2`: the sector at
  the time side `2 (n + 1)` is at most the square of the sector at the time side `n + 1`.

No hypothesis asks the character to be real. The two facts that root 1112 asks for a centre of odd
order follow for every family of twists whose truncated partition functions have this trace form
with a positive semidefinite sector matrix.
-/

namespace Aperanton.ComplexCharacterSectorsOfATwistedGramFamily4D

open Matrix Finset
open scoped ComplexOrder ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- the trace of a power of a complex Hermitian matrix is the power sum of its eigenvalues -/
theorem trace_pow_eq_sum_eigenvalues_pow (T : Matrix I I ℂ) (hT : T.IsHermitian) (L : ℕ) :
    (T ^ L).trace = ∑ i, ((hT.eigenvalues i : ℝ) : ℂ) ^ L := by
  have h : T = (Unitary.conjStarAlgAut ℂ (Matrix I I ℂ)) hT.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ hT.eigenvalues)) := hT.spectral_theorem
  calc (T ^ L).trace
      = (((Unitary.conjStarAlgAut ℂ (Matrix I I ℂ)) hT.eigenvectorUnitary
          (diagonal (RCLike.ofReal ∘ hT.eigenvalues))) ^ L).trace := by rw [← h]
    _ = ((Unitary.conjStarAlgAut ℂ (Matrix I I ℂ)) hT.eigenvectorUnitary
          ((diagonal (RCLike.ofReal ∘ hT.eigenvalues)) ^ L)).trace := by rw [map_pow]
    _ = ((diagonal (RCLike.ofReal ∘ hT.eigenvalues)) ^ L).trace := trace_map _ _
    _ = (diagonal ((RCLike.ofReal ∘ hT.eigenvalues) ^ L)).trace := by rw [diagonal_pow]
    _ = ∑ i, ((hT.eigenvalues i : ℝ) : ℂ) ^ L := by simp [trace_diagonal, Function.comp]

omit [DecidableEq I] in
/-- the real part of the trace of a positive semidefinite complex matrix is not negative -/
theorem re_trace_nonneg {B : Matrix I I ℂ} (hB : B.PosSemidef) : 0 ≤ B.trace.re := by
  classical
  have h := trace_pow_eq_sum_eigenvalues_pow B hB.isHermitian 1
  simp only [pow_one] at h
  rw [h, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => by
    rw [Complex.ofReal_re]
    exact hB.eigenvalues_nonneg i

omit [DecidableEq I] in
/-- the trace of the square of a positive semidefinite complex matrix is at most the square of
its trace -/
theorem re_trace_mul_self_le {B : Matrix I I ℂ} (hB : B.PosSemidef) :
    (B * B).trace.re ≤ B.trace.re ^ 2 := by
  classical
  have h2 := trace_pow_eq_sum_eigenvalues_pow B hB.isHermitian 2
  have h1 := trace_pow_eq_sum_eigenvalues_pow B hB.isHermitian 1
  rw [pow_two] at h2
  simp only [pow_one] at h1
  rw [h2, h1, Complex.re_sum, Complex.re_sum]
  have e : ∀ i, (((hB.isHermitian.eigenvalues i : ℝ) : ℂ) ^ 2).re =
      (hB.isHermitian.eigenvalues i) ^ 2 := fun i => by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [e, Complex.ofReal_re]
  exact SwapDefectSpine.sum_sq_le_sq_sum Finset.univ hB.isHermitian.eigenvalues
    (fun i _ => hB.eigenvalues_nonneg i)

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- the complex matrix of the sector of the character `ψ` -/
noncomputable def sectorMatrix (Gt : A → Matrix I I ℝ) (ψ : AddChar A ℂ) : Matrix I I ℂ :=
  (Fintype.card A : ℂ)⁻¹ • ∑ a, conj (ψ a) • Complex.ofRealHom.mapMatrix (Gt a)

/-- the sector of the character `ψ` at the time side `n + 1` -/
noncomputable def sectorTrace (G : Matrix I I ℝ) (Gt : A → Matrix I I ℝ) (n : ℕ)
    (ψ : AddChar A ℂ) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ a, (ψ a).re * (G ^ n * Gt a).trace

/-- **The square of the sector matrix.** -/
theorem sectorMatrix_mul_self {G : Matrix I I ℝ} {Gt : A → Matrix I I ℝ}
    (hM : ∀ a b, Gt a * Gt b = Gt (a + b) * G) (ψ : AddChar A ℂ) :
    sectorMatrix Gt ψ * sectorMatrix Gt ψ =
      sectorMatrix Gt ψ * Complex.ofRealHom.mapMatrix G := by
  have hN : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have key : ∀ a : A, ∑ b, (conj (ψ a) * conj (ψ b)) •
      (Complex.ofRealHom.mapMatrix (Gt a) * Complex.ofRealHom.mapMatrix (Gt b)) =
      (∑ b, conj (ψ b) • Complex.ofRealHom.mapMatrix (Gt b)) *
        Complex.ofRealHom.mapMatrix G := by
    intro a
    rw [Finset.sum_mul, ← Equiv.sum_comp (Equiv.addLeft a)
      (fun b => conj (ψ b) • Complex.ofRealHom.mapMatrix (Gt b) *
        Complex.ofRealHom.mapMatrix G)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.coe_addLeft]
    rw [AddChar.map_add_eq_mul, map_mul, ← map_mul (Complex.ofRealHom.mapMatrix) (Gt a) (Gt b),
      hM a b, map_mul (Complex.ofRealHom.mapMatrix), Matrix.smul_mul]
  unfold sectorMatrix
  rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul_sum, Matrix.smul_mul]
  simp_rw [smul_mul_smul_comm, key]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  congr 1
  field_simp

/-- **The sector matrix against a power of the Gram matrix.** -/
theorem sectorMatrix_mul_pow {G : Matrix I I ℝ} {Gt : A → Matrix I I ℝ}
    (hM : ∀ a b, Gt a * Gt b = Gt (a + b) * G) (ψ : AddChar A ℂ) (n : ℕ) :
    sectorMatrix Gt ψ * Complex.ofRealHom.mapMatrix G ^ n = sectorMatrix Gt ψ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, pow_succ (sectorMatrix Gt ψ) n, mul_assoc,
      ← sectorMatrix_mul_self hM ψ, ← mul_assoc, ← pow_succ, ← pow_succ]

/-- **The sector is the real part of the trace of a power of the sector matrix.** -/
theorem sectorTrace_eq {G : Matrix I I ℝ} {Gt : A → Matrix I I ℝ}
    (hM : ∀ a b, Gt a * Gt b = Gt (a + b) * G) (ψ : AddChar A ℂ) (n : ℕ) :
    sectorTrace G Gt n ψ = ((sectorMatrix Gt ψ) ^ (n + 1)).trace.re := by
  have ht : ∀ a, (Complex.ofRealHom.mapMatrix G ^ n *
      Complex.ofRealHom.mapMatrix (Gt a)).trace = (((G ^ n * Gt a).trace : ℝ) : ℂ) := by
    intro a
    rw [← map_pow, ← map_mul, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace]
    rfl
  have hcard : (Fintype.card A : ℂ)⁻¹ = (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  have htr : (Complex.ofRealHom.mapMatrix G ^ n * sectorMatrix Gt ψ).trace =
      (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ a, conj (ψ a) * (((G ^ n * Gt a).trace : ℝ) : ℂ) := by
    unfold sectorMatrix
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul, hcard]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, ht a, smul_eq_mul]
  rw [← sectorMatrix_mul_pow hM ψ n, Matrix.trace_mul_comm, htr]
  unfold sectorTrace
  rw [Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- **A sector is not negative.** -/
theorem sectorTrace_nonneg {G : Matrix I I ℝ} {Gt : A → Matrix I I ℝ}
    (hM : ∀ a b, Gt a * Gt b = Gt (a + b) * G) (ψ : AddChar A ℂ)
    (hP : (sectorMatrix Gt ψ).PosSemidef) (n : ℕ) : 0 ≤ sectorTrace G Gt n ψ := by
  rw [sectorTrace_eq hM ψ n]
  exact re_trace_nonneg (hP.pow (n + 1))

/-- **The doubling.** The sector at the time side `2 (n + 1)` is at most the square of the sector
at the time side `n + 1`. -/
theorem sectorTrace_double_le_sq {G : Matrix I I ℝ} {Gt : A → Matrix I I ℝ}
    (hM : ∀ a b, Gt a * Gt b = Gt (a + b) * G) (ψ : AddChar A ℂ)
    (hP : (sectorMatrix Gt ψ).PosSemidef) (n : ℕ) :
    sectorTrace G Gt (2 * n + 1) ψ ≤ (sectorTrace G Gt n ψ) ^ 2 := by
  rw [sectorTrace_eq hM ψ (2 * n + 1), sectorTrace_eq hM ψ n]
  have e : 2 * n + 1 + 1 = (n + 1) + (n + 1) := by ring
  rw [e, pow_add]
  exact re_trace_mul_self_le (hP.pow (n + 1))

end Aperanton.ComplexCharacterSectorsOfATwistedGramFamily4D
