/-
  Aperanton/AffineNodeUniversalDet.lean

  UNIVERSAL EXTENDED-DYNKIN EDGE-MATRIX AND BION GRAM DETERMINANT LAW (`det = (h∨)² * det G_dual`)
  WITH ARBITRARY TOPOLOGICAL PERMUTATION ORDERING `σ : Equiv.Perm (Fin n)`.

  WHAT THIS FILE PROVES.
    1. `edgeMatrix_eq_diff_mul_incidence`: unconditional `ℤ`-matrix factorization
         `edgeMatrix a parent = diffMatrix a * treeIncidence parent`
       for every rank `n`, comark vector `a : Fin n → ℤ`, and map `parent : Fin n → Option (Fin n)`.
    2. `treeIncidence_det_of_perm`: for ANY topological permutation `σ : Equiv.Perm (Fin n)` ordering
       parents strictly before children (`k ≤ j → parent (σ k) ≠ some (σ j)`),
       `(treeIncidence parent).det = (-1)^n` via `Matrix.det_reindex_self` (fixing `e8parent` where
       `parent 0 = some 2`).
    3. `universal_edgeMatrix_det` & `universal_bion_gram_det`:
         `((edgeMatrix a parent)ᵀ * G_dual * edgeMatrix a parent).det = (1 + ∑ a)² * G_dual.det`
       recovering `F₄ = 324`, `E₈ = 900`, and branched `D₄ = 144`.
    4. `cycle_edgeMatrix_det_zero`: sighted negative control showing a 2-cycle `0 ↔ 1` yields `det = 0`
       even when `1 + ∑ a = 3 ≠ 0`.

  WHAT IT DOES NOT PROVE (LAW 51).  Purely algebraic Cartan/Dynkin lattice identity (`W = 0`); does not
  bound correlations of the 4D Wilson lattice measure.
-/
import Aperanton.AffineNodeDeterminant

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

namespace Aperanton.AffineNodeUniversalDet

open Aperanton.AffineNode

/-- General `n × n` edge matrix of an extended diagram: column `k` is
    `nodeVecZ a (parent k) - nodeVecZ a (some k)`. -/
def edgeMatrix {n : ℕ} (a : Fin n → ℤ) (parent : Fin n → Option (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k ↦ nodeVecZ a (parent k) i - nodeVecZ a (some k) i

/-- Node-to-affine-root difference matrix `D = 1 + a · 1ᵀ`, whose `j`-th column is `e_j + a`. -/
def diffMatrix {n : ℕ} (a : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  1 + Matrix.replicateCol Unit a * Matrix.replicateRow Unit (fun _ ↦ (1 : ℤ))

/-- Directed incidence matrix `U_parent` with `(j, k)`-entry `[parent k = some j] - [j = k]`. -/
def treeIncidence {n : ℕ} (parent : Fin n → Option (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j k ↦ (if parent k = some j then (1 : ℤ) else 0) - (if j = k then 1 else 0)

/-- **Unconditional Column Factorization (`T = D * U_parent`):** Holds for EVERY `a` and `parent`,
    even before assuming `parent` is acyclic. -/
theorem edgeMatrix_eq_diff_mul_incidence {n : ℕ} (a : Fin n → ℤ)
    (parent : Fin n → Option (Fin n)) :
    edgeMatrix a parent = diffMatrix a * treeIncidence parent := by
  ext i k
  simp only [edgeMatrix, diffMatrix, treeIncidence, Matrix.of_apply, Matrix.mul_apply,
    Matrix.add_apply, Matrix.one_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
    Finset.univ_unique, Finset.sum_singleton, mul_one]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hdiag :
      (∑ x : Fin n, ((if i = x then (1 : ℤ) else 0) + a i) * if x = k then 1 else 0) =
        (if i = k then 1 else 0) + a i := by
    simp
  rw [hdiag]
  cases hp : parent k with
  | none =>
    simp [nodeVecZ]
    ring
  | some p =>
    have hp_sum :
        (∑ x : Fin n, ((if i = x then (1 : ℤ) else 0) + a i) * if some p = some x then 1 else 0) =
          (if i = p then 1 else 0) + a i := by
      simp
    rw [hp_sum]
    simp [nodeVecZ]

/-- Determinant of `diffMatrix a = 1 + a · 1ᵀ` for arbitrary rank `n`. -/
theorem diffMatrix_det {n : ℕ} (a : Fin n → ℤ) :
    (diffMatrix a).det = 1 + ∑ i : Fin n, a i := by
  unfold diffMatrix
  simpa [dotProduct] using
    Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit) a (fun _ : Fin n ↦ (1 : ℤ))

/-- **Universal Permutation-Ordered Tree Incidence Determinant:** If there is ANY permutation
    `σ : Equiv.Perm (Fin n)` ordering parents strictly before children (`k ≤ j → parent (σ k) ≠ some (σ j)`),
    then `(treeIncidence parent).det = (-1)^n`. -/
theorem treeIncidence_det_of_perm {n : ℕ} (parent : Fin n → Option (Fin n))
    (σ : Equiv.Perm (Fin n))
    (htop : ∀ j k : Fin n, k ≤ j → parent (σ k) ≠ some (σ j)) :
    (treeIncidence parent).det = (-1 : ℤ) ^ n := by
  let U' : Matrix (Fin n) (Fin n) ℤ := Matrix.reindex σ.symm σ.symm (treeIncidence parent)
  have hdet_eq : U'.det = (treeIncidence parent).det :=
    Matrix.det_reindex_self σ.symm (treeIncidence parent)
  rw [← hdet_eq]
  have htri : U'.IsUpperTriangular := by
    intro j k hkj
    have hnp : parent (σ k) ≠ some (σ j) := htop j k hkj.le
    have hne : σ j ≠ σ k := σ.injective.ne hkj.ne'
    simp [U', treeIncidence, hnp, hne]
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ∀ j : Fin n, U' j j = -1 := by
    intro j
    have hnp : parent (σ j) ≠ some (σ j) := htop j j le_rfl
    simp [U', treeIncidence, hnp]
  simp [hdiag]

/-- **Universal Extended-Dynkin Edge Matrix Determinant:** For ANY rooted spanning tree `(parent, σ)`,
    `(edgeMatrix a parent).det = (-1)^n * (1 + ∑ i, a i)`. -/
theorem universal_edgeMatrix_det {n : ℕ} (a : Fin n → ℤ)
    (parent : Fin n → Option (Fin n)) (σ : Equiv.Perm (Fin n))
    (htop : ∀ j k : Fin n, k ≤ j → parent (σ k) ≠ some (σ j)) :
    (edgeMatrix a parent).det = (-1 : ℤ) ^ n * (1 + ∑ i : Fin n, a i) := by
  rw [edgeMatrix_eq_diff_mul_incidence, Matrix.det_mul, diffMatrix_det,
    treeIncidence_det_of_perm parent σ htop, mul_comm]

/-- **Universal Extended-Dynkin Edge-Gram (Bion) Determinant Law:**
    `((edgeMatrix a parent)ᵀ * G_dual * edgeMatrix a parent).det = (1 + ∑ a)^2 * G_dual.det`
    for EVERY rank `n`, comark vector `a`, dual Gram `G_dual`, and rooted tree `(parent, σ)`. -/
theorem universal_bion_gram_det {n : ℕ} (a : Fin n → ℤ)
    (G_dual : Matrix (Fin n) (Fin n) ℤ)
    (parent : Fin n → Option (Fin n)) (σ : Equiv.Perm (Fin n))
    (htop : ∀ j k : Fin n, k ≤ j → parent (σ k) ≠ some (σ j)) :
    ((edgeMatrix a parent).transpose * G_dual * edgeMatrix a parent).det =
      (1 + ∑ i : Fin n, a i) ^ 2 * G_dual.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    universal_edgeMatrix_det a parent σ htop]
  have hsign : ((-1 : ℤ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm]
    simp [pow_mul]
  calc
    ((-1 : ℤ) ^ n * (1 + ∑ i : Fin n, a i) * G_dual.det *
        ((-1 : ℤ) ^ n * (1 + ∑ i : Fin n, a i)))
      = ((-1 : ℤ) ^ n) ^ 2 * ((1 + ∑ i : Fin n, a i) ^ 2 * G_dual.det) := by ring
    _ = (1 + ∑ i : Fin n, a i) ^ 2 * G_dual.det := by rw [hsign, one_mul]

/-- Recovery of `F₄` (`324`) from `universal_bion_gram_det`. -/
theorem f4_recovered_from_universal :
    f4T = edgeMatrix f4a f4parent ∧
    (f4T.transpose * f4Gram * f4T).det = 324 := by
  have hT : f4T = edgeMatrix f4a f4parent := by
    ext i k
    exact f4T_cols k i
  refine ⟨hT, ?_⟩
  rw [hT, universal_bion_gram_det f4a f4Gram f4parent (Equiv.refl (Fin 4)) (by decide), f4Gram_det]
  decide

/-- Recovery of `E₈` (`900`, `σ = Fin.revPerm`) from `universal_bion_gram_det`. -/
theorem e8_recovered_from_universal :
    e8T = edgeMatrix e8a e8parent ∧
    (e8T.transpose * CartanMatrix.E 8 * e8T).det = 900 := by
  have hT : e8T = edgeMatrix e8a e8parent := by
    ext i k
    exact e8T_cols k i
  refine ⟨hT, ?_⟩
  rw [hT, universal_bion_gram_det e8a (CartanMatrix.E 8) e8parent Fin.revPerm (by decide),
    CartanMatrix.E₈_det]
  decide

/-- Non-chain branched `D₄` (`a = (1, 2, 1, 1)`, `h^∨ = 6`, `det C(D₄) = 4`, bion det `6² * 4 = 144`). -/
def d4a : Fin 4 → ℤ := ![1, 2, 1, 1]
def d4parent : Fin 4 → Option (Fin 4) := ![none, some 0, some 1, some 1]
def d4Cartan : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 2, -1,  0,  0;
     -1,  2, -1, -1;
      0, -1,  2,  0;
      0, -1,  0,  2]

theorem d4_branched_bion_det :
    ((edgeMatrix d4a d4parent).transpose * d4Cartan * edgeMatrix d4a d4parent).det = 144 := by
  rw [universal_bion_gram_det d4a d4Cartan d4parent (Equiv.refl (Fin 4)) (by decide)]
  decide

/-- Sighted negative control: a 2-cycle `0 ↔ 1` disconnected from `none` has `det = 0` even when
    `1 + ∑ a = 3 ≠ 0`, proving the rooted-tree acyclicity hypothesis is load-bearing. -/
theorem cycle_edgeMatrix_det_zero :
    (edgeMatrix (![1, 1] : Fin 2 → ℤ) (![some 1, some 0] : Fin 2 → Option (Fin 2))).det = 0 := by
  decide

end Aperanton.AffineNodeUniversalDet
