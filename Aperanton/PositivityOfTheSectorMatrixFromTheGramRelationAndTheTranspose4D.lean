/-
  Aperanton.PositivityOfTheSectorMatrixFromTheGramRelationAndTheTranspose4D
  The sector matrix of a complex character is positive semidefinite as soon as the twisted Gram
  family obeys the product relation and the transpose law, and the Gram matrix is positive.
-/
import Aperanton.ComplexCharacterSectorsOfATwistedGramFamily4D

set_option linter.style.header false

/-!
# Positivity of the sector matrix from the Gram relation and the transpose

`ComplexCharacterSectorsOfATwistedGramFamily4D` derives the two sector facts from the relation
`Gt a * Gt b = Gt (a + b) * G` and the positivity of the sector matrix
`M_ψ = |A|⁻¹ ∑ a, conj (ψ a) • Gt a`. Here that positivity is derived.

* `posSemidef_of_mul_self_eq_mul`: a Hermitian matrix `M` with `M * M = M * P`, where the real part
  of the form of `P` is not negative, is positive semidefinite: an eigenvalue `l` of `M` with
  the eigenvector `v` has `l ^ 2 = l * re ⟨v, P v⟩`.
* `re_dotProduct_mapMatrix_ofReal_nonneg`: the form of a real positive semidefinite matrix on a
  complex vector has a real part that is not negative.
* `sectorMatrix_isHermitian`: the transpose law `(Gt a)ᵀ = Gt (-a)` makes the sector matrix
  Hermitian.
* `sectorMatrix_posSemidef`, `sectorTrace_nonneg_of_transpose`,
  `sectorTrace_double_le_sq_of_transpose`: the sector matrix is positive semidefinite and the two
  sector facts hold, from the relation, the transpose law and the positivity of `G`.
-/

namespace Aperanton.PositivityOfTheSectorMatrixFromTheGramRelationAndTheTranspose4D

open Matrix Finset
open scoped ComplexOrder ComplexConjugate
open Aperanton.ComplexCharacterSectorsOfATwistedGramFamily4D

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- **A Hermitian matrix whose square is its product with a matrix of positive form is positive
semidefinite.** -/
theorem posSemidef_of_mul_self_eq_mul {M P : Matrix I I ℂ} (hH : M.IsHermitian)
    (hP : ∀ v : I → ℂ, 0 ≤ (star v ⬝ᵥ (P *ᵥ v)).re) (h : M * M = M * P) : M.PosSemidef := by
  classical
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro i
  change 0 ≤ hH.eigenvalues i
  set v : I → ℂ := ⇑(hH.eigenvectorBasis i) with hv
  set l : ℝ := hH.eigenvalues i with hl
  have hev : M *ᵥ v = l • v := hH.mulVec_eigenvectorBasis i
  have hvv : star v ⬝ᵥ v = 1 := by
    have h1 : inner ℂ (hH.eigenvectorBasis i) (hH.eigenvectorBasis i) = (1 : ℂ) := by simp
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    rw [dotProduct_comm]
    exact h1
  have hq : 0 ≤ (star v ⬝ᵥ (P *ᵥ v)).re := hP v
  have hL : star v ⬝ᵥ ((M * M) *ᵥ v) = ((l ^ 2 : ℝ) : ℂ) := by
    rw [← mulVec_mulVec, hev, mulVec_smul, hev, smul_smul, dotProduct_smul, hvv,
      Complex.real_smul, mul_one]
    push_cast
    ring
  have hvm : star v ᵥ* M = l • star v := by
    have h2 := congrArg star hev
    rw [star_mulVec, hH.eq, star_smul, star_trivial l] at h2
    exact h2
  have hR : star v ⬝ᵥ ((M * P) *ᵥ v) = (l : ℂ) * (star v ⬝ᵥ (P *ᵥ v)) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, hvm, smul_dotProduct, Complex.real_smul]
  have hkey : l ^ 2 = l * (star v ⬝ᵥ (P *ᵥ v)).re := by
    have h3 : ((l ^ 2 : ℝ) : ℂ) = (l : ℂ) * (star v ⬝ᵥ (P *ᵥ v)) := by
      rw [← hL, h, hR]
    have h4 := congrArg Complex.re h3
    rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h4
    exact h4
  by_contra hneg
  rw [not_le] at hneg
  have h1 : l * (star v ⬝ᵥ (P *ᵥ v)).re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le hq
  have h2 : 0 < l * l := mul_pos_of_neg_of_neg hneg hneg
  nlinarith

/-- The form of a real positive semidefinite matrix on a complex vector has a real part that is
not negative. -/
theorem re_dotProduct_mapMatrix_ofReal_nonneg {G : Matrix I I ℝ} (hG : G.PosSemidef)
    (x : I → ℂ) : 0 ≤ (star x ⬝ᵥ (Complex.ofRealHom.mapMatrix G *ᵥ x)).re := by
  have ha := hG.dotProduct_mulVec_nonneg (fun i => (x i).re)
  have hb := hG.dotProduct_mulVec_nonneg (fun i => (x i).im)
  have e : (star x ⬝ᵥ (Complex.ofRealHom.mapMatrix G *ᵥ x)).re =
      star (fun i => (x i).re) ⬝ᵥ (G *ᵥ fun i => (x i).re) +
        star (fun i => (x i).im) ⬝ᵥ (G *ᵥ fun i => (x i).im) := by
    simp only [dotProduct, mulVec, Pi.star_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Complex.re_sum, star_trivial]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.mul_re, Complex.re_sum, Complex.im_sum]
    have hre : ∀ j, ((Complex.ofRealHom (G i j)) * x j).re = G i j * (x j).re := fun j => by
      rw [Complex.ofRealHom_eq_coe, Complex.re_ofReal_mul]
    have him : ∀ j, ((Complex.ofRealHom (G i j)) * x j).im = G i j * (x j).im := fun j => by
      rw [Complex.ofRealHom_eq_coe, Complex.im_ofReal_mul]
    simp only [hre, him, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [e]
  exact add_nonneg ha hb

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- **The transpose law makes the sector matrix Hermitian.** -/
theorem sectorMatrix_isHermitian {Gt : A → Matrix I I ℝ} (hT : ∀ a, (Gt a)ᵀ = Gt (-a))
    (ψ : AddChar A ℂ) : (sectorMatrix Gt ψ).IsHermitian := by
  have hmap : ∀ N : Matrix I I ℝ,
      (Complex.ofRealHom.mapMatrix N)ᴴ = Complex.ofRealHom.mapMatrix Nᵀ := by
    intro N
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hc : star ((Fintype.card A : ℂ)⁻¹) = (Fintype.card A : ℂ)⁻¹ := by simp
  have hterm : ∀ a : A, (conj (ψ a) • Complex.ofRealHom.mapMatrix (Gt a))ᴴ =
      conj (ψ (-a)) • Complex.ofRealHom.mapMatrix (Gt (-a)) := by
    intro a
    rw [conjTranspose_smul, hmap, hT, AddChar.map_neg_eq_conj]
    simp
  unfold Matrix.IsHermitian sectorMatrix
  rw [conjTranspose_smul, conjTranspose_sum, hc]
  congr 1
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.neg A)
    (fun a => conj (ψ a) • Complex.ofRealHom.mapMatrix (Gt a))

/-- **The sector matrix is positive semidefinite**, from the product relation, the transpose
law and the positivity of the Gram matrix. -/
theorem sectorMatrix_posSemidef {G : Matrix I I ℝ} {Gt : A → Matrix I I ℝ}
    (hM : ∀ a b, Gt a * Gt b = Gt (a + b) * G) (hT : ∀ a, (Gt a)ᵀ = Gt (-a))
    (hG : G.PosSemidef) (ψ : AddChar A ℂ) : (sectorMatrix Gt ψ).PosSemidef :=
  posSemidef_of_mul_self_eq_mul (sectorMatrix_isHermitian hT ψ)
    (re_dotProduct_mapMatrix_ofReal_nonneg hG) (sectorMatrix_mul_self hM ψ)

/-- **A sector is not negative**, with no hypothesis beyond the relation, the transpose law and
the positivity of the Gram matrix. -/
theorem sectorTrace_nonneg_of_transpose {G : Matrix I I ℝ} {Gt : A → Matrix I I ℝ}
    (hM : ∀ a b, Gt a * Gt b = Gt (a + b) * G) (hT : ∀ a, (Gt a)ᵀ = Gt (-a))
    (hG : G.PosSemidef) (ψ : AddChar A ℂ) (n : ℕ) : 0 ≤ sectorTrace G Gt n ψ :=
  sectorTrace_nonneg hM ψ (sectorMatrix_posSemidef hM hT hG ψ) n

/-- **The doubling**, with no hypothesis beyond the relation, the transpose law and the
positivity of the Gram matrix. -/
theorem sectorTrace_double_le_sq_of_transpose {G : Matrix I I ℝ} {Gt : A → Matrix I I ℝ}
    (hM : ∀ a b, Gt a * Gt b = Gt (a + b) * G) (hT : ∀ a, (Gt a)ᵀ = Gt (-a))
    (hG : G.PosSemidef) (ψ : AddChar A ℂ) (n : ℕ) :
    sectorTrace G Gt (2 * n + 1) ψ ≤ (sectorTrace G Gt n ψ) ^ 2 :=
  sectorTrace_double_le_sq hM ψ (sectorMatrix_posSemidef hM hT hG ψ) n

end Aperanton.PositivityOfTheSectorMatrixFromTheGramRelationAndTheTranspose4D
