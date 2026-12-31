/-
  Aperanton/SliceTransferLevels4D.lean -- THE BRIDGE BETWEEN THE MATRIX DEFECT AND THE LEVEL DEFECT.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  30.3 (staked on 2026-11-17 at 09:52 EST, commit 5a67c60ffb), nodes BR1 and BR2.

  `Aperanton.SliceTransferDeriv4D` (the page's 29.4) differentiates the defect
  `2 log tr (M b ^ L) - log tr (M b ^ (2 L))` of a family of MATRICES.
  `Aperanton.GibbsDefectControl.levelDefect` (the page's sections 14 and 15) is the defect of a
  family of LEVELS `g i`.  No theorem of the library joined the two forms.

  BR1.  `matrix_defect_eq_levelDefect`: for the diagonal family `levelMatrix g b` on `Option ι`
        (the entry `1` at `none`, `exp (- g i b)` at `some i`), the matrix defect at the time `L`
        is `levelDefect g L b`, at every `b`.
  BR2.  `hasDerivAt_levelDefect_matrix`: where every `g i` has a derivative at `β`, the derivative
        of `b ↦ levelDefect g L b` at `β` is the right side of `hasDerivAt_defect` for that
        family.  The matrix theorem and the level theorem differentiate one function.

  WHAT THIS IS NOT.  The kernel's Gram slice is not shown to be a diagonal family, and its levels
  are not shown to have derivatives.  No slope is bounded.  `(UNB)` is not proved.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SliceTransferDeriv4D
import Aperanton.GibbsLogSlopeLevels

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Matrix

namespace Aperanton.SliceTransferLevels4D

open Aperanton.SliceTransferDeriv4D Aperanton.GibbsDefectControl

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal family of the levels: the entry `1` at the vacuum `none`, and `exp (- g i b)`
at the level `some i`. -/
def levelMatrix (g : ι → ℝ → ℝ) (b : ℝ) : Matrix (Option ι) (Option ι) ℝ :=
  Matrix.diagonal (fun o : Option ι ↦ o.elim 1 (fun i ↦ Real.exp (-g i b)))

/-- The entrywise derivative of the diagonal family, where the level `i` has the derivative
`g' i`. -/
def levelMatrixDeriv (g : ι → ℝ → ℝ) (g' : ι → ℝ) (β : ℝ) : Matrix (Option ι) (Option ι) ℝ :=
  Matrix.diagonal (fun o : Option ι ↦ o.elim 0 (fun i ↦ Real.exp (-g i β) * -(g' i)))

lemma trace_levelMatrix_pow (g : ι → ℝ → ℝ) (b : ℝ) (n : ℕ) :
    ((levelMatrix g b) ^ n).trace = 1 + ∑ i, Real.exp (-g i b) ^ n := by
  unfold levelMatrix
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal, Fintype.sum_option]
  simp

/-- **BR1, ONE FUNCTION**: the matrix defect of the diagonal family of the levels is the level
defect. -/
theorem matrix_defect_eq_levelDefect (g : ι → ℝ → ℝ) (L : ℕ) (b : ℝ) :
    2 * Real.log (((levelMatrix g b) ^ L).trace) -
        Real.log (((levelMatrix g b) ^ (2 * L)).trace) =
      levelDefect g (L : ℝ) b := by
  rw [trace_levelMatrix_pow, trace_levelMatrix_pow]
  unfold levelDefect
  have h1 : ∀ i, Real.exp (-g i b) ^ L = Real.exp (-(L : ℝ) * g i b) := fun i ↦ by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h2 : ∀ i, Real.exp (-g i b) ^ (2 * L) = Real.exp (-(L : ℝ) * g i b) ^ 2 := fun i ↦ by
    rw [← h1 i, ← pow_mul, Nat.mul_comm L 2]
  simp_rw [h1, h2]

/-- **BR2**: the matrix theorem and the level theorem differentiate one function. -/
theorem hasDerivAt_levelDefect_matrix (g : ι → ℝ → ℝ) (g' : ι → ℝ) {β : ℝ}
    (hg : ∀ i, HasDerivAt (g i) (g' i) β) (L : ℕ) :
    HasDerivAt (fun b ↦ levelDefect g (L : ℝ) b)
      (2 * (L : ℝ) *
        ((levelMatrixDeriv g g' β * (levelMatrix g β) ^ (L - 1)).trace /
            ((levelMatrix g β) ^ L).trace -
          (levelMatrixDeriv g g' β * (levelMatrix g β) ^ (2 * L - 1)).trace /
            ((levelMatrix g β) ^ (2 * L)).trace)) β := by
  have hM : ∀ o o' : Option ι,
      HasDerivAt (fun b ↦ levelMatrix g b o o') (levelMatrixDeriv g g' β o o') β := by
    intro o o'
    unfold levelMatrix levelMatrixDeriv
    by_cases h : o = o'
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      rcases o with _ | i
      · exact hasDerivAt_const β (1 : ℝ)
      · exact (hg i).neg.exp
    · simp only [Matrix.diagonal_apply_ne _ h]
      exact hasDerivAt_const β (0 : ℝ)
  have h1 : ((levelMatrix g β) ^ L).trace ≠ 0 := by
    rw [trace_levelMatrix_pow]
    positivity
  have h2 : ((levelMatrix g β) ^ (2 * L)).trace ≠ 0 := by
    rw [trace_levelMatrix_pow]
    positivity
  have h := hasDerivAt_defect hM L h1 h2
  have hfun : (fun b ↦ 2 * Real.log (((levelMatrix g b) ^ L).trace) -
      Real.log (((levelMatrix g b) ^ (2 * L)).trace)) = fun b ↦ levelDefect g (L : ℝ) b :=
    funext fun b ↦ matrix_defect_eq_levelDefect g L b
  rw [hfun] at h
  exact h

end

end Aperanton.SliceTransferLevels4D

#print axioms Aperanton.SliceTransferLevels4D.matrix_defect_eq_levelDefect
#print axioms Aperanton.SliceTransferLevels4D.hasDerivAt_levelDefect_matrix
