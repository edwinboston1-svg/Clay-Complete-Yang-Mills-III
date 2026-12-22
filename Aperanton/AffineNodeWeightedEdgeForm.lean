/-
  Aperanton/AffineNodeWeightedEdgeForm.lean

  THE WEIGHTED EDGE FORM OF AN EXTENDED DIAGRAM IS POSITIVE WHEN EVERY EDGE WEIGHT IS.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 8, staked at 1b6e1e371f before this file existed.  Seat iii-6f, 2026-11-16.

  The operator's pasted proposal of 2026-11-16 asks, in the first item of its step 5, for `weightedEdgeForm_pos`, and
  its section 4.2 uses the statement.  `Aperanton/AffineNodeEdgeForm.lean` (the main desk) proves the positivity of the
  edge form with the weight one on every edge.  This file imports it and edits nothing of it.

  WHAT THIS FILE PROVES.
    W1  `weightedEdgeForm`, `weightedEdgeForm_nonneg`: the form `∑ [adj p q] w p q (v p - v q)²` over the ordered pairs
        of nodes is nonnegative when the weights of the edges are.
    W2  `weightedEdgeForm_pos`: on a connected adjacency with `1 + ∑ a i ≠ 0` and every edge weight positive, it is
        positive on every nonzero vector.
    W3  `weightedEdgeForm_ge`: if every edge weight is at least `m` then the form is at least `m` times the edge form
        of weight one.

  WHAT IT DOES NOT.  This is a statement about a quadratic form on `ℝ^r`.  The proposal passes from it to the weight of
  an instanton of a compactified theory; that passage is not a theorem of this tree.  Nothing here bounds a correlation
  of the Wilson measure.  The determinant law of a general type is not proved here.
-/
import Aperanton.AffineNodeEdgeForm

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

namespace Aperanton.AffineNode

section Weighted

variable {ι : Type*} [Fintype ι]

/-- **W1.** The weighted edge form: the sum over the ordered pairs of adjacent nodes of the weight times the squared
difference of the values. -/
def weightedEdgeForm (adj : Option ι → Option ι → Prop) [DecidableRel adj]
    (w : Option ι → Option ι → ℝ) (a x : ι → ℝ) : ℝ :=
  ∑ p : Option ι, ∑ q : Option ι,
    if adj p q then w p q * (nodeVal a x p - nodeVal a x q) ^ 2 else 0

lemma weightedEdgeTerm_nonneg (adj : Option ι → Option ι → Prop) [DecidableRel adj]
    (w : Option ι → Option ι → ℝ) (hw : ∀ p q, adj p q → 0 ≤ w p q) (a x : ι → ℝ)
    (p q : Option ι) :
    0 ≤ (if adj p q then w p q * (nodeVal a x p - nodeVal a x q) ^ 2 else 0) := by
  by_cases h : adj p q
  · simp only [h, ↓reduceIte]
    exact mul_nonneg (hw p q h) (sq_nonneg _)
  · simp only [h, ↓reduceIte]
    exact le_rfl

/-- **W1.** The weighted edge form is nonnegative when the weights of the edges are. -/
theorem weightedEdgeForm_nonneg (adj : Option ι → Option ι → Prop) [DecidableRel adj]
    (w : Option ι → Option ι → ℝ) (hw : ∀ p q, adj p q → 0 ≤ w p q) (a x : ι → ℝ) :
    0 ≤ weightedEdgeForm adj w a x :=
  Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ weightedEdgeTerm_nonneg adj w hw a x p q

/-- **W2.** The weighted edge form is positive on every nonzero vector, on a connected adjacency with
`1 + ∑ a i ≠ 0` and every edge weight positive. -/
theorem weightedEdgeForm_pos (adj : Option ι → Option ι → Prop) [DecidableRel adj]
    (hconn : EdgeConnected adj) (w : Option ι → Option ι → ℝ)
    (hw : ∀ p q, adj p q → 0 < w p q) (a : ι → ℝ) (hh : 1 + ∑ i, a i ≠ 0) (x : ι → ℝ)
    (hx : x ≠ 0) : 0 < weightedEdgeForm adj w a x := by
  have hw0 : ∀ p q, adj p q → 0 ≤ w p q := fun p q h ↦ (hw p q h).le
  rcases (weightedEdgeForm_nonneg adj w hw0 a x).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    apply hx
    refine coord_kernel adj hconn a hh x fun p q hpq ↦ ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ weightedEdgeTerm_nonneg adj w hw0 a x p q)).mp
      heq.symm p (Finset.mem_univ p)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun q _ ↦ weightedEdgeTerm_nonneg adj w hw0 a x p q)).mp h1 q (Finset.mem_univ q)
    simp only [hpq, ↓reduceIte] at h2
    have h3 : (nodeVal a x p - nodeVal a x q) ^ 2 = 0 :=
      (mul_eq_zero.mp h2).resolve_left (hw p q hpq).ne'
    exact sub_eq_zero.mp ((pow_eq_zero_iff (two_ne_zero)).mp h3)

/-- **W3.** If every edge weight is at least `m`, the weighted edge form is at least `m` times the edge form. -/
theorem weightedEdgeForm_ge (adj : Option ι → Option ι → Prop) [DecidableRel adj]
    (w : Option ι → Option ι → ℝ) (m : ℝ) (hw : ∀ p q, adj p q → m ≤ w p q) (a x : ι → ℝ) :
    m * edgeForm adj a x ≤ weightedEdgeForm adj w a x := by
  unfold edgeForm weightedEdgeForm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  by_cases h : adj p q
  · simp only [h, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (hw p q h) (sq_nonneg _)
  · simp only [h, ↓reduceIte, mul_zero, le_refl]

end Weighted

end Aperanton.AffineNode

#print axioms Aperanton.AffineNode.weightedEdgeForm_nonneg
#print axioms Aperanton.AffineNode.weightedEdgeForm_pos
#print axioms Aperanton.AffineNode.weightedEdgeForm_ge
