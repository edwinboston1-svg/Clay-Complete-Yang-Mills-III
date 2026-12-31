/-
  Aperanton/Z2KernelPSD.lean -- THE Z₂ LINK KERNEL IS POSITIVE SEMIDEFINITE, AND THE STRONG CLAUSE
  OF THE Z₂ CHAIN WITHOUT THAT HYPOTHESIS.

  The register: STDLIB/build/aperanton/census_2026-11-18/READING-OUTSIDE.md, row 3.38
  (`b63a7d8d34`, 2026-11-18, before any line of this file): `transfer_gap_sharp` (Z2Slab) and
  `z2_chain_strong` (Z2Chain) take `(kZ2 y).PosSemidef` as a hypothesis, and no file proved it.

  `kZ2 y` is the two-by-two matrix on the group of two elements with `1` on the diagonal and `y`
  off it.  Its form at a vector with the two coordinates `p`, `q` is

      p (p + y q) + q (y p + q)  =  (1 - y)(p² + q²) + y (p + q)²,

  which is not negative for `0 ≤ y ≤ 1` (`kZ2_posSemidef`).  With it:

   `transfer_gap_sharp_closed`: every eigenvalue of the transfer matrix of the Z₂ Wilson slab
        other than the Perron root is at most `(3m + 2)(1 - y)/(1 + y)` times the Perron root,
        for a square system of link degree at most `m` -- `transfer_gap_sharp` with no
        hypothesis on the kernel;
   `z2_chain_strong_closed`: the same at the four-dimensional link degree `m = 4` for every
        `y > 13/15` -- `z2_chain_strong` with no hypothesis on the kernel.

  Classical (a two-by-two form): `W = 0`.  What is claimed is that the strong clause of the
  four-dimensional Z₂ chain takes no hypothesis on the kernel: what it still takes is the coupling
  range `13/15 < y ≤ 1`, the link degree of the square system, and the eigenvalue being another
  one than the Perron root.
  NOT proved here: anything at a coupling outside `y > (3m + 1)/(3m + 3)`; anything about a group
  other than the group of two elements; anything about a limit of the lattice spacing.  No open
  statement of the Yang-Mills record (its section 5.1) is made shorter by this file.  The
  four-dimensional continuum gap is not proved.  No proof holes, no added postulates, no
  kernel-bypass evaluators.
-/
import Aperanton.Z2Chain

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

open Finset Matrix

namespace Aperanton

/-- the diagonal of the Z₂ link kernel -/
theorem kZ2_same (y : ℝ) (a : Z2) : kZ2 y a a = 1 := by
  change (if a = a then (1 : ℝ) else y) = 1
  exact ite_eq_left rfl

/-- the off-diagonal of the Z₂ link kernel -/
theorem kZ2_ne (y : ℝ) {a b : Z2} (h : a ≠ b) : kZ2 y a b = y := by
  change (if a = b then (1 : ℝ) else y) = y
  exact ite_eq_right h

/-- the Z₂ link kernel is symmetric -/
theorem kZ2_isHermitian (y : ℝ) : (kZ2 y).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  rw [star_trivial]
  by_cases h : a = b
  · rw [h]
  · rw [kZ2_ne y h, kZ2_ne y (Ne.symm h)]

/-- the form of the kernel at two coordinates:
`p (p + y q) + q (y p + q) = (1 - y)(p² + q²) + y (p + q)²` is not negative for `0 ≤ y ≤ 1` -/
theorem kZ2_form_nonneg (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (p q : ℝ) :
    0 ≤ p * (1 * p + y * q) + q * (y * p + 1 * q) := by
  have h1y : 0 ≤ 1 - y := by linarith
  have e : p * (1 * p + y * q) + q * (y * p + 1 * q)
      = (1 - y) * (p ^ 2 + q ^ 2) + y * (p + q) ^ 2 := by ring
  rw [e]
  exact add_nonneg (mul_nonneg h1y (by positivity)) (mul_nonneg hy0 (by positivity))

/-- THE Z₂ LINK KERNEL IS POSITIVE SEMIDEFINITE for `0 ≤ y ≤ 1` -/
theorem kZ2_posSemidef (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : (kZ2 y).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (kZ2_isHermitian y) ?_
  intro x
  have h01 : (Multiplicative.ofAdd (0 : ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2) := by decide
  change 0 ≤ ∑ a : Z2, x a * ∑ b : Z2, kZ2 y a b * x b
  rw [sum_Z2, sum_Z2, sum_Z2, kZ2_same, kZ2_same, kZ2_ne y h01, kZ2_ne y h01.symm]
  exact kZ2_form_nonneg y hy0 hy1 _ _

section Closed

-- The two statements below do not name an instance of decidable equality on the vertices or on
-- the index of the squares (Lean's linter says so of their types), so none is asked: the two
-- theorems they apply take such instances, and `classical` hands them over inside the proofs.
variable {V Lk : Type*} [Fintype Lk] [DecidableEq Lk] {Λ : Lat V Lk}
  {ι : Type*} [Fintype ι]

/-- THE MASS GAP OF THE Z₂ WILSON SLAB WITH THE SHARP COEFFICIENT, with no hypothesis on the
kernel: `transfer_gap_sharp` at `hk := kZ2_posSemidef` -/
theorem transfer_gap_sharp_closed (sq : ι → Square Λ) (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (m : ℕ) (hm : ∀ ℓ, linkDegree sq ℓ ≤ m)
    (hα : (3 * m + 2) * ((1 - y) / (1 + y)) < 1) (j : Lk → Z2)
    (hj : (transfer_posSemidef (plaqWeight sq (wZ2 y)) _
        (tensorKernel_posSemidef (kZ2 y) (kZ2_posSemidef y hy0.le hy1))).1.eigenvalues j ≠
      lamMax (transfer (plaqWeight sq (wZ2 y)) (tensorKernel (kZ2 y)))
        (transfer_posSemidef (plaqWeight sq (wZ2 y)) _
          (tensorKernel_posSemidef (kZ2 y) (kZ2_posSemidef y hy0.le hy1))).1) :
    (transfer_posSemidef (plaqWeight sq (wZ2 y)) _
        (tensorKernel_posSemidef (kZ2 y) (kZ2_posSemidef y hy0.le hy1))).1.eigenvalues j ≤
      ((3 * m + 2) * ((1 - y) / (1 + y))) *
        lamMax (transfer (plaqWeight sq (wZ2 y)) (tensorKernel (kZ2 y)))
          (transfer_posSemidef (plaqWeight sq (wZ2 y)) _
            (tensorKernel_posSemidef (kZ2 y) (kZ2_posSemidef y hy0.le hy1))).1 := by
  classical
  exact transfer_gap_sharp sq y hy0 hy1 (kZ2_posSemidef y hy0.le hy1) m hm hα j hj

/-- THE STRONG CLAUSE OF THE CHAIN ON 4D Z₂ with no hypothesis on the kernel: at the
four-dimensional link degree, for every `y > 13/15`, every eigenvalue of the slab transfer matrix
other than the Perron root is at most `14 (1 - y)/(1 + y)` times the Perron root --
`z2_chain_strong` at `hk := kZ2_posSemidef` -/
theorem z2_chain_strong_closed (sq : ι → Square Λ) (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hm : ∀ ℓ, linkDegree sq ℓ ≤ 4) (hy : (13 : ℝ) / 15 < y) (j : Lk → Z2)
    (hj : (transfer_posSemidef (plaqWeight sq (wZ2 y)) _
        (tensorKernel_posSemidef (kZ2 y) (kZ2_posSemidef y hy0.le hy1))).1.eigenvalues j ≠
      lamMax (transfer (plaqWeight sq (wZ2 y)) (tensorKernel (kZ2 y)))
        (transfer_posSemidef (plaqWeight sq (wZ2 y)) _
          (tensorKernel_posSemidef (kZ2 y) (kZ2_posSemidef y hy0.le hy1))).1) :
    (transfer_posSemidef (plaqWeight sq (wZ2 y)) _
        (tensorKernel_posSemidef (kZ2 y) (kZ2_posSemidef y hy0.le hy1))).1.eigenvalues j ≤
      ((3 * (4 : ℕ) + 2) * ((1 - y) / (1 + y))) *
        lamMax (transfer (plaqWeight sq (wZ2 y)) (tensorKernel (kZ2 y)))
          (transfer_posSemidef (plaqWeight sq (wZ2 y)) _
            (tensorKernel_posSemidef (kZ2 y) (kZ2_posSemidef y hy0.le hy1))).1 := by
  classical
  exact z2_chain_strong sq y hy0 hy1 (kZ2_posSemidef y hy0.le hy1) hm hy j hj

end Closed

end Aperanton
