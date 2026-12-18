/-
  Aperanton/AffineNodeDeterminant.lean -- THE DETERMINANT OF THE EDGE MATRIX OF THE EXTENDED DIAGRAM IS
  THE DUAL COXETER NUMBER, AT `F₄` AND AT `E₈`, AND THE DETERMINANTS `324` AND `900` OF THE EDGE GRAM.

  The page: DOCS/III-THE-AFFINE-NODE-THE-EDGE-FORM-OF-THE-EXTENDED-DIAGRAM-AND-THE-DUAL-COXETER-NUMBER.md,
  section 7 (staked before this module); prediction F7.

  `nodeVecZ a`: the coordinates of the nodes in the basis of the simple coroots: the affine node
     `none` is `-a`, the simple node `j` is the unit vector.
  `F₄`: `f4T` (columns: the differences along the four edges, nodes ordered along the tree),
     `f4T_cols`, `f4_parent_adj`, `f4T_det` (`9`), `f4Gram_det` (`4`), `f4_bion_det` (`324`).
  `E₈`: `e8T`, `e8T_cols`, `e8_parent_adj`; `e8D = 1 + a·1ᵀ` (the differences `v_k − v_none`),
     `e8U` (the tree, lower triangular), `e8T_eq` (`T = D·U`), `e8D_det` (`30`, the matrix
     determinant lemma), `e8U_det` (`1`), `e8T_det` (`30`), `e8_bion_det` (`900`).

  Anchors this module does not own: Mathlib's `CartanMatrix.F₄_det` and `CartanMatrix.E₈_det`.

  What is NOT in this module.  The determinant law for a general type.  Any statement about the
  Wilson lattice measure.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.AffineNodeEdgeForm

set_option linter.style.header false
set_option maxSynthPendingDepth 3
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.AffineNode

/-- The nodes in the basis of the simple coroots: the affine node is `-a`, the simple node `j` the
unit vector at `j`. -/
def nodeVecZ {n : ℕ} (a : Fin n → ℤ) : Option (Fin n) → Fin n → ℤ
  | none => fun i ↦ -a i
  | some j => fun i ↦ if i = j then 1 else 0

/-! ## `F₄` -/

/-- The neighbour of each simple node on the way to the affine node. -/
def f4parent : Fin 4 → Option (Fin 4) := ![none, some 0, some 1, some 2]

/-- The edge matrix of `F₄`: column `k` is the node `f4parent k` minus the node `k`. -/
def f4T : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-3,  1,  0,  0;
     -3, -1,  1,  0;
     -2,  0, -1,  1;
     -1,  0,  0, -1]

theorem f4T_cols :
    ∀ k i : Fin 4, f4T i k = nodeVecZ f4a (f4parent k) i - nodeVecZ f4a (some k) i := by decide

theorem f4_parent_adj : ∀ k : Fin 4, affAdj CartanMatrix.F₄ f4w (f4parent k) (some k) := by decide

/-- **THE EDGE MATRIX OF `F₄` HAS DETERMINANT `9`, THE DUAL COXETER NUMBER.** -/
theorem f4T_det : f4T.det = 9 := by decide

/-- The Gram matrix of the simple coroots of `F₄`, the long roots of squared length `2`. -/
def f4Gram : Matrix (Fin 4) (Fin 4) ℤ := Matrix.diagonal f4eps * CartanMatrix.F₄

theorem f4Gram_det : f4Gram.det = 4 := by
  unfold f4Gram
  rw [Matrix.det_mul, Matrix.det_diagonal, CartanMatrix.F₄_det]
  decide

/-- **THE DETERMINANT OF THE EDGE GRAM OF `F₄` IS `324 = 9²·4`.** -/
theorem f4_bion_det : (f4T.transpose * f4Gram * f4T).det = 324 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, f4T_det, f4Gram_det]
  norm_num

/-! ## `E₈` -/

/-- The neighbour of each simple node on the way to the affine node (which joins node `7`). -/
def e8parent : Fin 8 → Option (Fin 8) :=
  ![some 2, some 3, some 3, some 4, some 5, some 6, some 7, none]

/-- The edge matrix of `E₈`: column `k` is the node `e8parent k` minus the node `k`. -/
def e8T : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1,  0,  0,  0,  0,  0,  0, -2;
      0, -1,  0,  0,  0,  0,  0, -3;
      1,  0, -1,  0,  0,  0,  0, -4;
      0,  1,  1, -1,  0,  0,  0, -6;
      0,  0,  0,  1, -1,  0,  0, -5;
      0,  0,  0,  0,  1, -1,  0, -4;
      0,  0,  0,  0,  0,  1, -1, -3;
      0,  0,  0,  0,  0,  0,  1, -3]

set_option maxRecDepth 8000 in
theorem e8T_cols :
    ∀ k i : Fin 8, e8T i k = nodeVecZ e8a (e8parent k) i - nodeVecZ e8a (some k) i := by decide

set_option maxRecDepth 8000 in
theorem e8_parent_adj :
    ∀ k : Fin 8, affAdj (CartanMatrix.E 8) e8w (e8parent k) (some k) := by decide

/-- The differences `v_k − v_none` in the basis of the simple coroots, as columns: `e_k + a`. -/
def e8D : Matrix (Fin 8) (Fin 8) ℤ :=
  1 + Matrix.replicateCol Unit e8a * Matrix.replicateRow Unit (fun _ ↦ (1 : ℤ))

/-- The tree: column `k` is the difference of `e8parent k` and `k` in the coordinates of the
differences `v_j − v_none`. -/
def e8U : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1,  0,  0,  0,  0,  0,  0,  0;
      0, -1,  0,  0,  0,  0,  0,  0;
      1,  0, -1,  0,  0,  0,  0,  0;
      0,  1,  1, -1,  0,  0,  0,  0;
      0,  0,  0,  1, -1,  0,  0,  0;
      0,  0,  0,  0,  1, -1,  0,  0;
      0,  0,  0,  0,  0,  1, -1,  0;
      0,  0,  0,  0,  0,  0,  1, -1]

set_option maxRecDepth 8000 in
/-- **THE FACTORISATION `T = D·U`.** -/
theorem e8T_eq : e8T = e8D * e8U := by decide

set_option maxRecDepth 8000 in
/-- The matrix determinant lemma: `det (1 + a·1ᵀ) = 1 + ∑ a = 30`. -/
theorem e8D_det : e8D.det = 30 := by
  unfold e8D
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
  decide

set_option maxRecDepth 8000 in
theorem e8U_det : e8U.det = 1 := by
  have key : ∀ i j : Fin 8, (if i.val < j.val then e8U i j else 0) = 0 := by decide
  have h : e8U.IsLowerTriangular := fun i j hij ↦ by
    have hlt : i.val < j.val := hij
    have h1 := key i j
    simp only [hlt, ↓reduceIte] at h1
    exact h1
  rw [Matrix.det_of_isLowerTriangular e8U h]
  decide

/-- **THE EDGE MATRIX OF `E₈` HAS DETERMINANT `30`, THE DUAL COXETER NUMBER.** -/
theorem e8T_det : e8T.det = 30 := by
  rw [e8T_eq, Matrix.det_mul, e8D_det, e8U_det]
  norm_num

/-- **THE DETERMINANT OF THE EDGE GRAM OF `E₈` IS `900 = 30²`.** -/
theorem e8_bion_det : (e8T.transpose * CartanMatrix.E 8 * e8T).det = 900 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, e8T_det, CartanMatrix.E₈_det]
  norm_num

end Aperanton.AffineNode

#print axioms Aperanton.AffineNode.f4T_cols
#print axioms Aperanton.AffineNode.f4_parent_adj
#print axioms Aperanton.AffineNode.f4T_det
#print axioms Aperanton.AffineNode.f4_bion_det
#print axioms Aperanton.AffineNode.e8T_cols
#print axioms Aperanton.AffineNode.e8_parent_adj
#print axioms Aperanton.AffineNode.e8T_eq
#print axioms Aperanton.AffineNode.e8D_det
#print axioms Aperanton.AffineNode.e8U_det
#print axioms Aperanton.AffineNode.e8T_det
#print axioms Aperanton.AffineNode.e8_bion_det
