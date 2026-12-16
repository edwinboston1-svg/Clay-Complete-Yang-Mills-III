/-
  Aperanton/AffineNodeEdgeForm.lean -- THE AFFINE NODE: THE EDGE FORM OF THE EXTENDED DYNKIN DIAGRAM
  IS DEFINITE BECAUSE THE DUAL COXETER NUMBER IS NOT ZERO, AND THE FINITE DIAGRAM IS BLIND TO THE
  WEYL VECTOR.

  The page: DOCS/III-THE-AFFINE-NODE-THE-EDGE-FORM-OF-THE-EXTENDED-DIAGRAM-AND-THE-DUAL-COXETER-NUMBER.md
  (staked before this module, commit a059ef60d5); predictions F1, F2, F3, F4.

  Part 1 (F1).  The algebraic core.  Vectors `v p`, a relation `∑ c p • v p = 0` with `∑ c p ≠ 0`,
    an adjacency along which a function constant on the edges is constant, a linear functional `φ`
    constant along the edges: `φ (v p) = 0` for every `p`; if the vectors span, `φ = 0`.
    `const_of_preconnected`: a preconnected simple graph has that property.
  Part 2 (F1).  Coordinates.  `nodeVal a x` is `x i` at the simple node `i` and `-∑ a i * x i` at the
    affine node; `edgeForm adj a x` is the sum over ordered pairs of adjacent nodes of the squared
    difference (each edge twice: the form of the page is half of it).  `edgeForm_pos`: positive on
    every nonzero `x` when `1 + ∑ a i ≠ 0`.
  Part 3 (F2).  The control.  On the simple nodes alone the functional `1, …, 1` (the Weyl vector)
    has edge form `0` on every adjacency, and is not zero.
  Part 4 (F3).  `G₂`, `F₄`, `E₈` on Mathlib's Cartan matrices: the comarks, the node the affine node
    joins, the norm of the highest coroot, the dual Coxeter number of the tree's table, the
    connectedness, the positivity.
  Part 5 (F4).  `G₂` exact: the edge matrix, the Gram matrix `[[6, 6], [6, 14]]`, determinant,
    trace, characteristic polynomial, the two roots.

  The comarks are typed.  They are checked here against the Cartan matrix (dominance and the
  node joined), against the norm of the highest coroot and against the tree's table of dual
  Coxeter numbers.  No root system is constructed in this module.

  What is NOT in this module.  Any statement about the Wilson lattice measure.  The determinant law
  for a general type (the page's F5 is an instrument).  The four-dimensional continuum gap is not
  proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.AllCompactSimpleLieGroups

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Polynomial

namespace Aperanton.AffineNode

open Aperanton.AllCompactSimpleLieGroups

/-! ## Part 1. The algebraic core -/

/-- **A FUNCTIONAL CONSTANT ALONG THE EDGES VANISHES ON EVERY VECTOR**, when the vectors obey a
relation whose coefficients do not sum to zero. -/
theorem edge_const_eq_zero {k V κ : Type*} [CommRing k] [NoZeroDivisors k] [AddCommGroup V]
    [Module k V] [Fintype κ] (adj : κ → κ → Prop)
    (hconn : ∀ g : κ → k, (∀ p q, adj p q → g p = g q) → ∀ p q, g p = g q)
    (v : κ → V) (c : κ → k) (hrel : ∑ p, c p • v p = 0) (hc : ∑ p, c p ≠ 0)
    (φ : V →ₗ[k] k) (hφ : ∀ p q, adj p q → φ (v p) = φ (v q)) (p : κ) : φ (v p) = 0 := by
  have hall : ∀ p q, φ (v p) = φ (v q) := hconn (fun q ↦ φ (v q)) hφ
  have h0 : φ (∑ q, c q • v q) = 0 := by rw [hrel, map_zero]
  rw [map_sum] at h0
  have h1 : ∑ q, φ (c q • v q) = (∑ q, c q) * φ (v p) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, smul_eq_mul, hall q p]
  rw [h1] at h0
  exact (mul_eq_zero.mp h0).resolve_left hc

/-- **IF THE VECTORS SPAN, THE FUNCTIONAL IS ZERO.** -/
theorem functional_eq_zero {k V κ : Type*} [CommRing k] [NoZeroDivisors k] [AddCommGroup V]
    [Module k V] [Fintype κ] (adj : κ → κ → Prop)
    (hconn : ∀ g : κ → k, (∀ p q, adj p q → g p = g q) → ∀ p q, g p = g q)
    (v : κ → V) (c : κ → k) (hrel : ∑ p, c p • v p = 0) (hc : ∑ p, c p ≠ 0)
    (hspan : Submodule.span k (Set.range v) = ⊤)
    (φ : V →ₗ[k] k) (hφ : ∀ p q, adj p q → φ (v p) = φ (v q)) : φ = 0 := by
  refine LinearMap.ext_on_range hspan fun p ↦ ?_
  rw [edge_const_eq_zero adj hconn v c hrel hc φ hφ p, LinearMap.zero_apply]

/-- A preconnected simple graph: a function constant along its edges is constant. -/
theorem const_of_preconnected {κ β : Type*} {Γ : SimpleGraph κ} (hΓ : Γ.Preconnected) (g : κ → β)
    (hg : ∀ p q, Γ.Adj p q → g p = g q) (p q : κ) : g p = g q := by
  obtain ⟨w⟩ := hΓ p q
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hg _ _ h).trans ih

/-! ## Part 2. Coordinates -/

section Coord

variable {ι : Type*} [Fintype ι]

/-- An adjacency along which a real function constant on the edges is constant. -/
def EdgeConnected {κ : Type*} (adj : κ → κ → Prop) : Prop :=
  ∀ g : κ → ℝ, (∀ p q, adj p q → g p = g q) → ∀ p q, g p = g q

/-- The values of a functional on the nodes: `x i` at the simple coroot `i`, and at the affine
coroot `-∑ a i * x i`, the comarks being `a`. -/
def nodeVal (a x : ι → ℝ) : Option ι → ℝ
  | none => -∑ i, a i * x i
  | some i => x i

/-- The edge form: the sum over the ordered pairs of adjacent nodes of the squared difference of
the values.  Each edge is counted twice. -/
def edgeForm (adj : Option ι → Option ι → Prop) [DecidableRel adj] (a x : ι → ℝ) : ℝ :=
  ∑ p : Option ι, ∑ q : Option ι, if adj p q then (nodeVal a x p - nodeVal a x q) ^ 2 else 0

/-- **THE KERNEL IN COORDINATES**: values constant along the edges of a connected adjacency are
all zero when `1 + ∑ a i ≠ 0`. -/
theorem coord_kernel (adj : Option ι → Option ι → Prop) (hconn : EdgeConnected adj) (a : ι → ℝ)
    (hh : 1 + ∑ i, a i ≠ 0) (x : ι → ℝ)
    (hx : ∀ p q, adj p q → nodeVal a x p = nodeVal a x q) : x = 0 := by
  have hall := hconn (nodeVal a x) hx
  have hc : ∀ i, x i = nodeVal a x none := fun i ↦ hall (some i) none
  have h0 : nodeVal a x none = -∑ i, a i * nodeVal a x none := by
    have e : ∑ i, a i * x i = ∑ i, a i * nodeVal a x none :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hc i]
    show -∑ i, a i * x i = -∑ i, a i * nodeVal a x none
    rw [e]
  rw [← Finset.sum_mul] at h0
  have h1 : (1 + ∑ i, a i) * nodeVal a x none = 0 := by linarith
  have ht : nodeVal a x none = 0 := (mul_eq_zero.mp h1).resolve_left hh
  funext i
  rw [Pi.zero_apply, hc i]
  exact ht

lemma edgeTerm_nonneg (adj : Option ι → Option ι → Prop) [DecidableRel adj] (a x : ι → ℝ)
    (p q : Option ι) : 0 ≤ (if adj p q then (nodeVal a x p - nodeVal a x q) ^ 2 else 0) := by
  by_cases h : adj p q
  · simp only [h, ↓reduceIte]
    exact sq_nonneg _
  · simp only [h, ↓reduceIte]
    exact le_rfl

theorem edgeForm_nonneg (adj : Option ι → Option ι → Prop) [DecidableRel adj] (a x : ι → ℝ) :
    0 ≤ edgeForm adj a x :=
  Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ edgeTerm_nonneg adj a x p q

/-- **THE EDGE FORM IS POSITIVE ON EVERY NONZERO VECTOR**, on a connected adjacency with
`1 + ∑ a i ≠ 0`. -/
theorem edgeForm_pos (adj : Option ι → Option ι → Prop) [DecidableRel adj]
    (hconn : EdgeConnected adj) (a : ι → ℝ) (hh : 1 + ∑ i, a i ≠ 0) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < edgeForm adj a x := by
  rcases (edgeForm_nonneg adj a x).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    apply hx
    refine coord_kernel adj hconn a hh x fun p q hpq ↦ ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ edgeTerm_nonneg adj a x p q)).mp heq.symm p
      (Finset.mem_univ p)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun q _ ↦ edgeTerm_nonneg adj a x p q)).mp h1 q (Finset.mem_univ q)
    simp only [hpq, ↓reduceIte] at h2
    exact sub_eq_zero.mp ((pow_eq_zero_iff (two_ne_zero)).mp h2)

/-! ## Part 3. The control: the finite diagram is blind to the Weyl vector -/

/-- The edge form of the simple nodes alone. -/
def finEdgeForm (adj : ι → ι → Prop) [DecidableRel adj] (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, if adj i j then (x i - x j) ^ 2 else 0

/-- **THE WEYL VECTOR IS A ZERO MODE OF EVERY FINITE DIAGRAM.** -/
theorem finEdgeForm_weyl (adj : ι → ι → Prop) [DecidableRel adj] :
    finEdgeForm adj (fun _ ↦ (1 : ℝ)) = 0 := by
  unfold finEdgeForm
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  simp

theorem weyl_ne_zero {κ : Type*} [Nonempty κ] : (fun _ : κ ↦ (1 : ℝ)) ≠ 0 := by
  intro h
  have := congrFun h (Classical.arbitrary κ)
  simp at this

end Coord

/-! ## Part 4. The exceptional types `G₂`, `F₄`, `E₈` -/

/-- The adjacency of the extended diagram: the Cartan matrix `K` among the simple nodes, the affine
node `none` joined to `j` exactly when `w j ≠ 0`. -/
def affAdj {n : ℕ} (K : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℤ) :
    Option (Fin n) → Option (Fin n) → Prop
  | some i, some j => i ≠ j ∧ K i j ≠ 0
  | none, some j => w j ≠ 0
  | some i, none => w i ≠ 0
  | none, none => False

instance {n : ℕ} (K : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℤ) : DecidableRel (affAdj K w) :=
  fun p q ↦
    match p, q with
    | some i, some j => inferInstanceAs (Decidable (i ≠ j ∧ K i j ≠ 0))
    | none, some j => inferInstanceAs (Decidable (w j ≠ 0))
    | some i, none => inferInstanceAs (Decidable (w i ≠ 0))
    | none, none => inferInstanceAs (Decidable False)

/-! ### `G₂` (Mathlib's labelling: node `0` long, node `1` short) -/

/-- The comarks of `G₂`. -/
def g2a : Fin 2 → ℤ := ![2, 1]
/-- The pairing of the simple roots with the highest coroot: the affine node joins node `0`. -/
def g2w : Fin 2 → ℤ := ![1, 0]
/-- Half the squared lengths of the simple coroots, the long roots of squared length `2`. -/
def g2eps : Fin 2 → ℤ := ![1, 3]

theorem g2_attach : (CartanMatrix.G₂).mulVec g2a = g2w := by decide

theorem g2_highest_coroot_norm : ∑ i, g2a i * g2eps i * g2w i = 2 := by decide

theorem g2_dualCoxeter :
    1 + ∑ i, g2a i = (CompactSimpleRootType.typeG2.dualCoxeter : ℤ) := by decide

theorem g2_connected : EdgeConnected (affAdj CartanMatrix.G₂ g2w) := by
  intro g hg
  have h0 : g (some 0) = g none := hg (some 0) none (by decide)
  have h1 : g (some 1) = g none := (hg (some 1) (some 0) (by decide)).trans h0
  have hall : ∀ p, g p = g none := by
    intro p
    rcases p with _ | i
    · rfl
    · fin_cases i
      · exact h0
      · exact h1
  intro p q
  rw [hall p, hall q]

/-- **THE EDGE FORM OF THE EXTENDED DIAGRAM OF `G₂` IS POSITIVE DEFINITE.** -/
theorem g2_edgeForm_pos (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    0 < edgeForm (affAdj CartanMatrix.G₂ g2w) (fun i ↦ (g2a i : ℝ)) x :=
  edgeForm_pos _ g2_connected _ (by norm_num [g2a, Fin.sum_univ_two]) x hx

/-! ### `F₄` (nodes `0`, `1` long, nodes `2`, `3` short) -/

def f4a : Fin 4 → ℤ := ![2, 3, 2, 1]
def f4w : Fin 4 → ℤ := ![1, 0, 0, 0]
def f4eps : Fin 4 → ℤ := ![1, 1, 2, 2]

theorem f4_attach : (CartanMatrix.F₄).mulVec f4a = f4w := by decide

theorem f4_highest_coroot_norm : ∑ i, f4a i * f4eps i * f4w i = 2 := by decide

theorem f4_dualCoxeter :
    1 + ∑ i, f4a i = (CompactSimpleRootType.typeF4.dualCoxeter : ℤ) := by decide

theorem f4_connected : EdgeConnected (affAdj CartanMatrix.F₄ f4w) := by
  intro g hg
  have h0 : g (some 0) = g none := hg (some 0) none (by decide)
  have h1 : g (some 1) = g none := (hg (some 1) (some 0) (by decide)).trans h0
  have h2 : g (some 2) = g none := (hg (some 2) (some 1) (by decide)).trans h1
  have h3 : g (some 3) = g none := (hg (some 3) (some 2) (by decide)).trans h2
  have hall : ∀ p, g p = g none := by
    intro p
    rcases p with _ | i
    · rfl
    · fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  intro p q
  rw [hall p, hall q]

/-- **THE EDGE FORM OF THE EXTENDED DIAGRAM OF `F₄` IS POSITIVE DEFINITE.** -/
theorem f4_edgeForm_pos (x : Fin 4 → ℝ) (hx : x ≠ 0) :
    0 < edgeForm (affAdj CartanMatrix.F₄ f4w) (fun i ↦ (f4a i : ℝ)) x :=
  edgeForm_pos _ f4_connected _ (by norm_num [f4a, Fin.sum_univ_four]) x hx

/-! ### `E₈` (Mathlib's `CartanMatrix.E 8`: edges `0–2`, `1–3`, `2–3`, `3–4`, `4–5`, `5–6`, `6–7`) -/

def e8a : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2]
def e8w : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 1]

set_option maxRecDepth 8000 in
theorem e8_attach : (CartanMatrix.E 8).mulVec e8a = e8w := by decide

set_option maxRecDepth 8000 in
theorem e8_highest_coroot_norm : ∑ i, e8a i * e8w i = 2 := by decide

set_option maxRecDepth 8000 in
theorem e8_dualCoxeter :
    1 + ∑ i, e8a i = (CompactSimpleRootType.typeE8.dualCoxeter : ℤ) := by decide

theorem e8_connected : EdgeConnected (affAdj (CartanMatrix.E 8) e8w) := by
  intro g hg
  have h7 : g (some 7) = g none := hg (some 7) none (by decide)
  have h6 : g (some 6) = g none := (hg (some 6) (some 7) (by decide)).trans h7
  have h5 : g (some 5) = g none := (hg (some 5) (some 6) (by decide)).trans h6
  have h4 : g (some 4) = g none := (hg (some 4) (some 5) (by decide)).trans h5
  have h3 : g (some 3) = g none := (hg (some 3) (some 4) (by decide)).trans h4
  have h2 : g (some 2) = g none := (hg (some 2) (some 3) (by decide)).trans h3
  have h1 : g (some 1) = g none := (hg (some 1) (some 3) (by decide)).trans h3
  have h0 : g (some 0) = g none := (hg (some 0) (some 2) (by decide)).trans h2
  have hall : ∀ p, g p = g none := by
    intro p
    rcases p with _ | i
    · rfl
    · fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
  intro p q
  rw [hall p, hall q]

/-- **THE EDGE FORM OF THE EXTENDED DIAGRAM OF `E₈` IS POSITIVE DEFINITE.** -/
theorem e8_edgeForm_pos (x : Fin 8 → ℝ) (hx : x ≠ 0) :
    0 < edgeForm (affAdj (CartanMatrix.E 8) e8w) (fun i ↦ (e8a i : ℝ)) x :=
  edgeForm_pos _ e8_connected _ (by norm_num [e8a, Fin.sum_univ_eight]) x hx

/-! ## Part 5. `G₂` exact -/

/-- The Gram matrix of the simple coroots of `G₂`, the long roots of squared length `2`. -/
def g2Gram : Matrix (Fin 2) (Fin 2) ℤ := !![2, -3; -3, 6]

theorem g2Gram_eq : g2Gram = Matrix.diagonal g2eps * CartanMatrix.G₂ := by decide

/-- The two edge vectors in the basis of the simple coroots, as columns: the affine coroot minus
the long one, `(-3, -1)`, and the short coroot minus the long one, `(-1, 1)`. -/
def g2T : Matrix (Fin 2) (Fin 2) ℤ := !![-3, -1; -1, 1]

/-- The determinant of the edge matrix is, up to sign, the dual Coxeter number. -/
theorem g2T_det : g2T.det = -4 := by
  unfold g2T
  rw [Matrix.det_fin_two_of]
  norm_num

/-- **THE GRAM MATRIX OF THE TWO EDGE VECTORS OF `G₂`.** -/
theorem g2_bionGram : g2T.transpose * g2Gram * g2T = !![6, 6; 6, 14] := by decide

theorem g2_bion_det : (!![6, 6; 6, 14] : Matrix (Fin 2) (Fin 2) ℤ).det = 48 := by
  rw [Matrix.det_fin_two_of]
  norm_num

theorem g2_bion_trace : (!![6, 6; 6, 14] : Matrix (Fin 2) (Fin 2) ℤ).trace = 20 := by
  rw [Matrix.trace_fin_two_of]
  norm_num

theorem g2Gram_det : g2Gram.det = 3 := by
  unfold g2Gram
  rw [Matrix.det_fin_two_of]
  norm_num

/-- The determinant law at `G₂`: `48 = (h^∨)² · det G^∨` with one spanning tree. -/
theorem g2_det_law :
    (!![6, 6; 6, 14] : Matrix (Fin 2) (Fin 2) ℤ).det = g2T.det ^ 2 * g2Gram.det := by
  rw [g2_bion_det, g2T_det, g2Gram_det]
  norm_num

/-- **THE CHARACTERISTIC POLYNOMIAL: `x² − 20x + 48`.** -/
theorem g2_bion_charpoly :
    (!![6, 6; 6, 14] : Matrix (Fin 2) (Fin 2) ℤ).charpoly = X ^ 2 - C 20 * X + C 48 := by
  rw [Matrix.charpoly_fin_two, g2_bion_trace, g2_bion_det]

/-- **THE ROOTS OF `x² − 20x + 48` ARE EXACTLY `10 − 2√13` AND `10 + 2√13`.** -/
theorem g2_roots (l : ℝ) :
    l ^ 2 - 20 * l + 48 = 0 ↔ l = 10 - 2 * Real.sqrt 13 ∨ l = 10 + 2 * Real.sqrt 13 := by
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hfac : l ^ 2 - 20 * l + 48 =
      (l - (10 - 2 * Real.sqrt 13)) * (l - (10 + 2 * Real.sqrt 13)) := by
    linear_combination (4 : ℝ) * hs
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **THE SMALLER ROOT IS POSITIVE.** -/
theorem g2_small_root_pos : 0 < 10 - 2 * Real.sqrt 13 := by
  have h5 : Real.sqrt 13 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

end Aperanton.AffineNode

#print axioms Aperanton.AffineNode.edge_const_eq_zero
#print axioms Aperanton.AffineNode.functional_eq_zero
#print axioms Aperanton.AffineNode.const_of_preconnected
#print axioms Aperanton.AffineNode.edgeForm_pos
#print axioms Aperanton.AffineNode.finEdgeForm_weyl
#print axioms Aperanton.AffineNode.g2_edgeForm_pos
#print axioms Aperanton.AffineNode.f4_edgeForm_pos
#print axioms Aperanton.AffineNode.e8_edgeForm_pos
#print axioms Aperanton.AffineNode.e8_attach
#print axioms Aperanton.AffineNode.g2_bionGram
#print axioms Aperanton.AffineNode.g2_bion_charpoly
#print axioms Aperanton.AffineNode.g2_roots
#print axioms Aperanton.AffineNode.g2_small_root_pos
