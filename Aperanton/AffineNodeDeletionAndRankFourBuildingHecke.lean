/-
  Aperanton/AffineNodeDeletionAndRankFourBuildingHecke.lean -- THE LATTICE OF A DELETED NODE OF THE
  EXTENDED DIAGRAM HAS INDEX THE MARK OF THE NODE AND A CYCLIC QUOTIENT; THE DELETED NODES OF
  `G₂`, `F₄`, `E₈` ON MATHLIB'S CARTAN MATRICES; THE DEGREES OF THE COLOURED OPERATORS OF THE
  BUILDING OF RANK FOUR AGAINST THEIR BOUND AT PARAMETERS OF MODULUS ONE; THE FOURIER MATRIX OF
  THE SYMMETRIC GROUP ON THREE LETTERS; THE CENTRE OF `SL₅` OVER A FINITE FIELD.

  Part 1.  The lattice of a deleted node.  `InDeletedNodeLattice a k x`: the integer vector `x` is
    an integer combination of `a` and of the unit vectors other than the `k`-th.
    `inDeletedNodeLattice_iff`: this holds exactly when `a k` divides `x k`.
    `sub_inDeletedNodeLattice_iff`: two vectors differ by a member exactly when their `k`-th
    coordinates are congruent modulo `a k` (the quotient is cyclic, of order `|a k|`).
    `inDeletedNodeLattice_single_self_iff`: the `k`-th unit vector is a member exactly when `a k`
    is a unit.  `nodeMatrix v k` is the unit matrix with `v` in the place of the `k`-th column;
    `nodeMatrix_det`: its determinant is `v k`.  `det_deletedNode`: for a square integer matrix
    `C` and vectors `m`, `c`,
      `det ((nodeMatrix (-m) k)ᵀ * C * nodeMatrix (-c) k) = m k * c k * det C`.
  Part 2.  `G₂`, `F₄`, `E₈` on Mathlib's Cartan matrices, with the comarks `g2a`, `f4a`, `e8a` of
    `AffineNodeEdgeForm` and the marks `g2m = (2, 3)`, `f4m = (2, 3, 4, 2)`, `e8a`.
    `g2_marks`, `f4_marks`, `e8_marks`: the row vector of the marks times the Cartan matrix is the
    unit vector of the node the extended node joins.  The matrix
    `(nodeMatrix (-m) k)ᵀ * C * nodeMatrix (-c) k` is the Cartan matrix of the diagram left when
    the node `k` of the extended diagram is deleted:
      `g2_delete_long` (node `0`, mark `2`): two nodes that are not joined;
      `g2_delete_short` (node `1`, mark `3`): `CartanMatrix.A 2`;
      `f4_delete_three` (node `3`, mark `2`): `CartanMatrix.B 4` along the chain `3, 0, 1, 2`;
      `f4_delete_one` (node `1`, mark `3`): two copies of `CartanMatrix.A 2`, not joined;
      `e8Deleted_eq`, `e8Deleted_blocks`, `e8Deleted_cross` (node `3`, mark `6`):
        `CartanMatrix.A 2` on the nodes `0, 2`, `CartanMatrix.A 1` on the node `1`,
        `CartanMatrix.A 5` along the chain `4, 5, 6, 7, 3`, and no entry between two of the three.
    `g2_deleted_det`, `f4_deleted_three_det`, `f4_deleted_one_det`, `e8Deleted_det`: the
    determinants `4`, `3`, `2`, `9`, `36`.  `e8_deleted_lattice`, `f4_deleted_lattice_three`,
    `f4_deleted_lattice_one`, `g2_deleted_lattice_long`, `g2_deleted_lattice_short`: membership in
    the lattice is divisibility of one coordinate by `6`, `2`, `3`, `2`, `3`.
    `f4_two_nodes_lattice`, `g2_two_nodes_lattice`: a vector lies in both lattices of `F₄` (of
    `G₂`) exactly when `6` divides `3 x₃ + 2 x₁` (`3 x₀ + 2 x₁`): the quotient by the intersection
    is cyclic of order `6`.
  Part 3.  The building of rank four.  `card_lines_five`: over a finite field `K` the projective
    space of `K⁵` has `1 + q + q² + q³ + q⁴` points, `q = Nat.card K`;
    `card_lines_five_zmod_two`: `31` points over the field of two elements.  `lines5 q` and
    `planes5 q = (1 + q + q² + q³ + q⁴)(1 + q²)` are the two degrees as real functions.
    `heckeOne q z = q² ∑ z i` and `heckeTwo q z = q³ ∑_{i<j} z i z j` are the values of the first
    two coloured operators at five parameters `z`.  `norm_heckeOne_le`, `norm_heckeTwo_le`: at
    parameters of modulus one and `q ≥ 0` their norms are at most `5 q²` and `10 q³`.
    `heckeOne_trivialParam`, `heckeTwo_trivialParam`: at the parameters `q², q, 1, q⁻¹, q⁻²` their
    values are `lines5 q` and `planes5 q`.  `lines5_sub`, `planes5_sub`:
      `lines5 q - 5 q² = (q - 1)² (q² + 3 q + 1)`,
      `planes5 q - 10 q³ = (q - 1)² (q⁴ + 3 q³ + 7 q² + 3 q + 1)`.
    `tempered_lt_lines5`, `tempered_lt_planes5`: for `q > 0`, `q ≠ 1` the degrees are above the
    bounds.  `lines5_one`, `planes5_one`: at `q = 1` they are equal to them (`5` and `10`).
    `tree_degree_sub`: for `q ≥ 0`, `q + 1 - 2 √q = (√q - 1)²` (rank one).
    The third and the fourth operators (page `DOCS/III-HEXAPYLON-THE-SIX-GATES-PREREGISTRATION.md`,
    G4-a, G4-b): `heckeThree q z = q³ e₃(z)`, `heckeFour q z = q² e₄(z)`; `norm_heckeThree_le`,
    `norm_heckeFour_le` (`10 q³`, `5 q²`); `heckeFour_eq_conj`, `heckeThree_eq_conj`: at
    parameters of modulus one and of product one the fourth value is the conjugate of the first and
    the third of the second; `heckeThree_trivialParam`, `heckeFour_trivialParam` (`planes5 q`,
    `lines5 q`).  The Levi of type `(3, 2)`: `leviParam s = (s², 1, s⁻², s, s⁻¹)` at `q = s²`,
    `leviParam_prod`, `hecke_leviParam` (the four values are `s² lines5 s`, `s³ planes5 s`,
    `s³ planes5 s`, `s² lines5 s`), `lines5_levi_sub`, `planes5_levi_sub`, `levi_between` (for
    `s > 0`, `s ≠ 1` the four values are above the four bounds and below the four degrees).
  Part 4.  `fourierS3` is six times the Fourier matrix of the symmetric group on three letters
    (eight labels).  `fourierS3_symm`: it is symmetric.  `fourierS3_sq`: its square is `36` times
    the unit matrix.  `fourierS3_first_row_sq`: the squares of its first row add to `36`.
    `card_perm_three`: the group has six elements.  `s3_commuting_pairs`: it has `18 = 6 · 3`
    ordered pairs of commuting elements.  `s3_commuting_triples`: it has `48 = 6 · 8` ordered
    triples of elements that commute two by two (the pairs of commuting elements fall into eight
    classes under conjugation, the eight labels).
  Part 5.  `sl5_center_trivial`: over a finite field `K` with `5` prime to `Nat.card K - 1`, every
    element of the centre of `SL₅(K)` is `1`.  `coprime_five_at_places`: `5` is prime to `q - 1`
    at `q = 2, 3, 4, 5, 7, 9, 13`, and not at `q = 11, 16, 31`.
    `sl5_center_trivial_zmod`: the centre of `SL₅(ℤ/p)` is trivial for a prime `p` with `5` prime
    to `p - 1`.  `sl5_center_nontrivial_eleven`: the centre of `SL₅(ℤ/11)` has an element other
    than `1` (the scalar `3`).

  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Mathlib
import Aperanton.AffineNodeEdgeForm

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.AffineNodeDeletion

open Aperanton.AffineNode

/-! ## Part 1. The lattice of a deleted node -/

section General

variable {n : ℕ}

/-- `x` is an integer combination of `a` and of the unit vectors other than the `k`-th. -/
def InDeletedNodeLattice (a : Fin n → ℤ) (k : Fin n) (x : Fin n → ℤ) : Prop :=
  ∃ (m : ℤ) (c : Fin n → ℤ), c k = 0 ∧ x = m • a + c

/-- **THE LATTICE OF A DELETED NODE IS CUT OUT BY ONE DIVISIBILITY.** -/
theorem inDeletedNodeLattice_iff (a : Fin n → ℤ) (k : Fin n) (x : Fin n → ℤ) :
    InDeletedNodeLattice a k x ↔ a k ∣ x k := by
  constructor
  · rintro ⟨m, c, hc, rfl⟩
    refine ⟨m, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, add_zero]
    ring
  · rintro ⟨m, hm⟩
    refine ⟨m, x - m • a, ?_, ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hm]
      ring
    · abel

theorem inDeletedNodeLattice_self (a : Fin n → ℤ) (k : Fin n) : InDeletedNodeLattice a k a :=
  (inDeletedNodeLattice_iff a k a).mpr (dvd_refl _)

theorem inDeletedNodeLattice_single (a : Fin n → ℤ) {k i : Fin n} (h : i ≠ k) :
    InDeletedNodeLattice a k (Pi.single i 1) := by
  rw [inDeletedNodeLattice_iff, Pi.single_eq_of_ne h.symm]
  exact dvd_zero _

/-- The `k`-th unit vector is in the lattice exactly when `a k` is a unit. -/
theorem inDeletedNodeLattice_single_self_iff (a : Fin n → ℤ) (k : Fin n) :
    InDeletedNodeLattice a k (Pi.single k 1) ↔ IsUnit (a k) := by
  rw [inDeletedNodeLattice_iff, Pi.single_eq_same]
  exact isUnit_iff_dvd_one.symm

/-- **THE QUOTIENT IS CYCLIC.**  Two vectors differ by a member of the lattice exactly when their
`k`-th coordinates are congruent modulo `a k`. -/
theorem sub_inDeletedNodeLattice_iff (a : Fin n → ℤ) (k : Fin n) (x y : Fin n → ℤ) :
    InDeletedNodeLattice a k (x - y) ↔ x k ≡ y k [ZMOD a k] := by
  rw [inDeletedNodeLattice_iff, Pi.sub_apply, Int.modEq_iff_dvd, dvd_sub_comm]

/-- The unit matrix with the vector `v` in the place of the `k`-th column. -/
def nodeMatrix (v : Fin n → ℤ) (k : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if j = k then v i else if i = j then 1 else 0

theorem nodeMatrix_eq_updateCol (v : Fin n → ℤ) (k : Fin n) :
    nodeMatrix v k = (1 : Matrix (Fin n) (Fin n) ℤ).updateCol k v := by
  ext i j
  simp [nodeMatrix, Matrix.updateCol_apply, Matrix.one_apply]

/-- **THE INDEX OF THE LATTICE.**  The determinant of the unit matrix with `v` in the place of
the `k`-th column is `v k`. -/
theorem nodeMatrix_det (v : Fin n → ℤ) (k : Fin n) : (nodeMatrix v k).det = v k := by
  rw [nodeMatrix_eq_updateCol, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]

/-- **THE DETERMINANT OF THE DIAGRAM LEFT BY A DELETED NODE.** -/
theorem det_deletedNode (C : Matrix (Fin n) (Fin n) ℤ) (m c : Fin n → ℤ) (k : Fin n) :
    ((nodeMatrix (-m) k).transpose * C * nodeMatrix (-c) k).det = m k * c k * C.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, nodeMatrix_det, nodeMatrix_det]
  simp only [Pi.neg_apply]
  ring

end General

/-! ## Part 2. `G₂`, `F₄`, `E₈` -/

/-! ### `G₂` (Mathlib's `CartanMatrix.G₂`: node `0` long, node `1` short) -/

/-- The marks of `G₂`: the highest root is `2 α₀ + 3 α₁`. -/
def g2m : Fin 2 → ℤ := ![2, 3]

theorem g2_marks : Matrix.vecMul g2m CartanMatrix.G₂ = ![1, 0] := by decide

/-- Node `0` (mark `2`, comark `2`) deleted: two nodes that are not joined. -/
theorem g2_delete_long :
    (nodeMatrix (-g2m) 0).transpose * CartanMatrix.G₂ * nodeMatrix (-g2a) 0 = !![2, 0; 0, 2] := by
  decide

/-- Node `1` (mark `3`, comark `1`) deleted: type `A₂`. -/
theorem g2_delete_short :
    (nodeMatrix (-g2m) 1).transpose * CartanMatrix.G₂ * nodeMatrix (-g2a) 1 = CartanMatrix.A 2 := by
  decide

theorem g2_deleted_det :
    ((nodeMatrix (-g2m) 0).transpose * CartanMatrix.G₂ * nodeMatrix (-g2a) 0).det = 4 ∧
    ((nodeMatrix (-g2m) 1).transpose * CartanMatrix.G₂ * nodeMatrix (-g2a) 1).det = 3 := by
  rw [det_deletedNode, det_deletedNode, CartanMatrix.G₂_det]
  decide

theorem g2_deleted_lattice_long (x : Fin 2 → ℤ) : InDeletedNodeLattice g2m 0 x ↔ 2 ∣ x 0 := by
  have h := inDeletedNodeLattice_iff g2m 0 x
  have e : g2m 0 = 2 := by decide
  rwa [e] at h

theorem g2_deleted_lattice_short (x : Fin 2 → ℤ) : InDeletedNodeLattice g2m 1 x ↔ 3 ∣ x 1 := by
  have h := inDeletedNodeLattice_iff g2m 1 x
  have e : g2m 1 = 3 := by decide
  rwa [e] at h

/-- A vector lies in both lattices of `G₂` exactly when `6` divides `3 x₀ + 2 x₁`. -/
theorem g2_two_nodes_lattice (x : Fin 2 → ℤ) :
    (InDeletedNodeLattice g2m 0 x ∧ InDeletedNodeLattice g2m 1 x) ↔ (6 : ℤ) ∣ 3 * x 0 + 2 * x 1 := by
  rw [g2_deleted_lattice_long, g2_deleted_lattice_short]
  omega

/-! ### `F₄` (Mathlib's `CartanMatrix.F₄`: nodes `0`, `1` long, nodes `2`, `3` short) -/

/-- The marks of `F₄`: the highest root is `2 α₀ + 3 α₁ + 4 α₂ + 2 α₃`. -/
def f4m : Fin 4 → ℤ := ![2, 3, 4, 2]

theorem f4_marks : Matrix.vecMul f4m CartanMatrix.F₄ = ![1, 0, 0, 0] := by decide

/-- The chain of the diagram left when the node `3` is deleted: the extended node (in the place
`3`), then the nodes `0`, `1`, `2`. -/
def f4ChainB : Fin 4 → Fin 4 := ![3, 0, 1, 2]

/-- Node `3` (mark `2`, comark `1`) deleted: type `B₄`. -/
theorem f4_delete_three :
    ((nodeMatrix (-f4m) 3).transpose * CartanMatrix.F₄ * nodeMatrix (-f4a) 3).submatrix
      f4ChainB f4ChainB = CartanMatrix.B 4 := by
  decide

/-- Node `1` (mark `3`, comark `3`) deleted: two copies of type `A₂`, not joined. -/
theorem f4_delete_one :
    (nodeMatrix (-f4m) 1).transpose * CartanMatrix.F₄ * nodeMatrix (-f4a) 1 =
      !![2, -1, 0, 0; -1, 2, 0, 0; 0, 0, 2, -1; 0, 0, -1, 2] := by
  decide

theorem f4_deleted_three_det :
    ((nodeMatrix (-f4m) 3).transpose * CartanMatrix.F₄ * nodeMatrix (-f4a) 3).det = 2 := by
  rw [det_deletedNode, CartanMatrix.F₄_det]
  decide

theorem f4_deleted_one_det :
    ((nodeMatrix (-f4m) 1).transpose * CartanMatrix.F₄ * nodeMatrix (-f4a) 1).det = 9 := by
  rw [det_deletedNode, CartanMatrix.F₄_det]
  decide

theorem f4_deleted_lattice_three (x : Fin 4 → ℤ) : InDeletedNodeLattice f4m 3 x ↔ 2 ∣ x 3 := by
  have h := inDeletedNodeLattice_iff f4m 3 x
  have e : f4m 3 = 2 := by decide
  rwa [e] at h

theorem f4_deleted_lattice_one (x : Fin 4 → ℤ) : InDeletedNodeLattice f4m 1 x ↔ 3 ∣ x 1 := by
  have h := inDeletedNodeLattice_iff f4m 1 x
  have e : f4m 1 = 3 := by decide
  rwa [e] at h

/-- **THE CYCLIC GROUP OF ORDER SIX INSIDE `F₄`.**  A vector lies in both lattices exactly when
`6` divides `3 x₃ + 2 x₁`. -/
theorem f4_two_nodes_lattice (x : Fin 4 → ℤ) :
    (InDeletedNodeLattice f4m 3 x ∧ InDeletedNodeLattice f4m 1 x) ↔ (6 : ℤ) ∣ 3 * x 3 + 2 * x 1 := by
  rw [f4_deleted_lattice_three, f4_deleted_lattice_one]
  omega

/-! ### `E₈` (Mathlib's `CartanMatrix.E 8`: the node `3` has three neighbours) -/

set_option maxRecDepth 8000 in
theorem e8_marks : Matrix.vecMul e8a (CartanMatrix.E 8) = e8w := by decide

/-- The matrix of the diagram left when the node `3` (mark `6`) of the extended diagram of `E₈`
is deleted; the extended node stands in the place `3`. -/
def e8Deleted : Matrix (Fin 8) (Fin 8) ℤ :=
  (nodeMatrix (-e8a) 3).transpose * CartanMatrix.E 8 * nodeMatrix (-e8a) 3

set_option maxRecDepth 20000 in
theorem e8Deleted_eq :
    e8Deleted = !![ 2,  0, -1,  0,  0,  0,  0,  0;
                    0,  2,  0,  0,  0,  0,  0,  0;
                   -1,  0,  2,  0,  0,  0,  0,  0;
                    0,  0,  0,  2,  0,  0,  0, -1;
                    0,  0,  0,  0,  2, -1,  0,  0;
                    0,  0,  0,  0, -1,  2, -1,  0;
                    0,  0,  0,  0,  0, -1,  2, -1;
                    0,  0,  0, -1,  0,  0, -1,  2] := by
  decide

/-- The nodes `0`, `2`. -/
def e8PairA2 : Fin 2 → Fin 8 := ![0, 2]
/-- The node `1`. -/
def e8SingleA1 : Fin 1 → Fin 8 := ![1]
/-- The chain `4, 5, 6, 7` and the extended node (in the place `3`). -/
def e8ChainA5 : Fin 5 → Fin 8 := ![4, 5, 6, 7, 3]

set_option maxRecDepth 20000 in
/-- **THE NODE OF MARK SIX OF `E₈`.**  The diagram left is of type `A₂ + A₁ + A₅`. -/
theorem e8Deleted_blocks :
    e8Deleted.submatrix e8PairA2 e8PairA2 = CartanMatrix.A 2 ∧
    e8Deleted.submatrix e8SingleA1 e8SingleA1 = CartanMatrix.A 1 ∧
    e8Deleted.submatrix e8ChainA5 e8ChainA5 = CartanMatrix.A 5 := by
  rw [e8Deleted_eq]
  decide

set_option maxRecDepth 20000 in
/-- No entry joins two of the three parts. -/
theorem e8Deleted_cross :
    (∀ i j, e8Deleted (e8PairA2 i) (e8SingleA1 j) = 0 ∧ e8Deleted (e8SingleA1 j) (e8PairA2 i) = 0) ∧
    (∀ i j, e8Deleted (e8PairA2 i) (e8ChainA5 j) = 0 ∧ e8Deleted (e8ChainA5 j) (e8PairA2 i) = 0) ∧
    (∀ i j, e8Deleted (e8SingleA1 i) (e8ChainA5 j) = 0 ∧
      e8Deleted (e8ChainA5 j) (e8SingleA1 i) = 0) := by
  rw [e8Deleted_eq]
  decide

theorem e8Deleted_det : e8Deleted.det = 36 := by
  unfold e8Deleted
  rw [det_deletedNode, CartanMatrix.E₈_det]
  decide

/-- A vector is in the lattice of the deleted node of mark six exactly when `6` divides its
coordinate at that node. -/
theorem e8_deleted_lattice (x : Fin 8 → ℤ) : InDeletedNodeLattice e8a 3 x ↔ 6 ∣ x 3 := by
  have h := inDeletedNodeLattice_iff e8a 3 x
  have e : e8a 3 = 6 := by decide
  rwa [e] at h

/-! ## Part 3. The building of rank four -/

section Building

/-- **THE DEGREE OF THE FIRST COLOURED OPERATOR.**  The projective space of a five-dimensional
space over a finite field of `q` elements has `1 + q + q² + q³ + q⁴` points. -/
theorem card_lines_five (K : Type*) [Field K] [Finite K] :
    Nat.card (Projectivization K (Fin 5 → K)) =
      1 + Nat.card K + Nat.card K ^ 2 + Nat.card K ^ 3 + Nat.card K ^ 4 := by
  have h := Projectivization.card_of_finrank (k := K) (V := Fin 5 → K)
    (Module.finrank_fin_fun K)
  rw [h]
  simp [Finset.sum_range_succ]

theorem card_lines_five_zmod_two :
    Nat.card (Projectivization (ZMod 2) (Fin 5 → ZMod 2)) = 31 := by
  rw [card_lines_five, Nat.card_zmod]
  norm_num

/-- The number of lines of a five-dimensional space, as a real function of `q`. -/
def lines5 (q : ℝ) : ℝ := 1 + q + q ^ 2 + q ^ 3 + q ^ 4

/-- The number of planes of a five-dimensional space, as a real function of `q`. -/
def planes5 (q : ℝ) : ℝ := (1 + q + q ^ 2 + q ^ 3 + q ^ 4) * (1 + q ^ 2)

/-- The ordered pairs `i < j` of five indices. -/
def pairs5 : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p ↦ p.1 < p.2

theorem pairs5_card : pairs5.card = 10 := by decide

/-- The value of the first coloured operator at the parameters `z`. -/
noncomputable def heckeOne (q : ℝ) (z : Fin 5 → ℂ) : ℂ := (q : ℂ) ^ 2 * ∑ i, z i

/-- The value of the second coloured operator at the parameters `z`. -/
noncomputable def heckeTwo (q : ℝ) (z : Fin 5 → ℂ) : ℂ :=
  (q : ℂ) ^ 3 * ∑ p ∈ pairs5, z p.1 * z p.2

/-- At parameters of modulus one the first value has norm at most `5 q²`. -/
theorem norm_heckeOne_le {q : ℝ} (hq : 0 ≤ q) {z : Fin 5 → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ‖heckeOne q z‖ ≤ 5 * q ^ 2 := by
  unfold heckeOne
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq]
  have h : ‖∑ i, z i‖ ≤ 5 := by
    calc ‖∑ i, z i‖ ≤ ∑ i, ‖z i‖ := norm_sum_le _ _
      _ = 5 := by simp [hz]
  calc q ^ 2 * ‖∑ i, z i‖ ≤ q ^ 2 * 5 := mul_le_mul_of_nonneg_left h (pow_nonneg hq 2)
    _ = 5 * q ^ 2 := by ring

/-- At parameters of modulus one the second value has norm at most `10 q³`. -/
theorem norm_heckeTwo_le {q : ℝ} (hq : 0 ≤ q) {z : Fin 5 → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ‖heckeTwo q z‖ ≤ 10 * q ^ 3 := by
  unfold heckeTwo
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq]
  have h : ‖∑ p ∈ pairs5, z p.1 * z p.2‖ ≤ 10 := by
    calc ‖∑ p ∈ pairs5, z p.1 * z p.2‖ ≤ ∑ p ∈ pairs5, ‖z p.1 * z p.2‖ := norm_sum_le _ _
      _ = ∑ p ∈ pairs5, (1 : ℝ) :=
          Finset.sum_congr rfl fun p _ ↦ by rw [norm_mul, hz, hz, mul_one]
      _ = 10 := by rw [Finset.sum_const, pairs5_card]; norm_num
  calc q ^ 3 * ‖∑ p ∈ pairs5, z p.1 * z p.2‖ ≤ q ^ 3 * 10 :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hq 3)
    _ = 10 * q ^ 3 := by ring

/-- The parameters of the constant function: `q², q, 1, q⁻¹, q⁻²`. -/
noncomputable def trivialParam (q : ℝ) : Fin 5 → ℂ :=
  ![(q : ℂ) ^ 2, (q : ℂ), 1, (q : ℂ)⁻¹, ((q : ℂ)⁻¹) ^ 2]

theorem trivialParam_values (q : ℝ) :
    trivialParam q 0 = (q : ℂ) ^ 2 ∧ trivialParam q 1 = (q : ℂ) ∧ trivialParam q 2 = 1 ∧
    trivialParam q 3 = (q : ℂ)⁻¹ ∧ trivialParam q 4 = ((q : ℂ)⁻¹) ^ 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- At the parameters of the constant function the first value is the number of lines. -/
theorem heckeOne_trivialParam {q : ℝ} (hq : q ≠ 0) :
    heckeOne q (trivialParam q) = ((lines5 q : ℝ) : ℂ) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  obtain ⟨e0, e1, e2, e3, e4⟩ := trivialParam_values q
  unfold heckeOne lines5
  rw [Fin.sum_univ_five, e0, e1, e2, e3, e4]
  push_cast
  field_simp
  ring

/-- At the parameters of the constant function the second value is the number of planes. -/
theorem heckeTwo_trivialParam {q : ℝ} (hq : q ≠ 0) :
    heckeTwo q (trivialParam q) = ((planes5 q : ℝ) : ℂ) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hp : pairs5 = {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4),
      (3, 4)} := by decide
  obtain ⟨e0, e1, e2, e3, e4⟩ := trivialParam_values q
  unfold heckeTwo planes5
  rw [hp]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_false, and_true,
    or_self, not_false_eq_true, false_and, or_false]
  rw [e0, e1, e2, e3, e4]
  push_cast
  field_simp
  ring

theorem lines5_sub (q : ℝ) : lines5 q - 5 * q ^ 2 = (q - 1) ^ 2 * (q ^ 2 + 3 * q + 1) := by
  unfold lines5
  ring

theorem planes5_sub (q : ℝ) :
    planes5 q - 10 * q ^ 3 = (q - 1) ^ 2 * (q ^ 4 + 3 * q ^ 3 + 7 * q ^ 2 + 3 * q + 1) := by
  unfold planes5
  ring

/-- **THE FIRST DEGREE IS ABOVE ITS BOUND, EXCEPT AT `q = 1`.** -/
theorem tempered_lt_lines5 {q : ℝ} (hq : 0 < q) (h1 : q ≠ 1) : 5 * q ^ 2 < lines5 q := by
  have h := lines5_sub q
  have h0 : q - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h2 : 0 < (q - 1) ^ 2 := by positivity
  have h3 : 0 < q ^ 2 + 3 * q + 1 := by positivity
  have h4 := mul_pos h2 h3
  linarith

/-- **THE SECOND DEGREE IS ABOVE ITS BOUND, EXCEPT AT `q = 1`.** -/
theorem tempered_lt_planes5 {q : ℝ} (hq : 0 < q) (h1 : q ≠ 1) : 10 * q ^ 3 < planes5 q := by
  have h := planes5_sub q
  have h0 : q - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h2 : 0 < (q - 1) ^ 2 := by positivity
  have h3 : 0 < q ^ 4 + 3 * q ^ 3 + 7 * q ^ 2 + 3 * q + 1 := by positivity
  have h4 := mul_pos h2 h3
  linarith

theorem lines5_one : lines5 1 = 5 := by unfold lines5; norm_num

theorem planes5_one : planes5 1 = 10 := by unfold planes5; norm_num

/-- Rank one: the degree `q + 1` of the tree against `2 √q`. -/
theorem tree_degree_sub {q : ℝ} (hq : 0 ≤ q) : q + 1 - 2 * Real.sqrt q = (Real.sqrt q - 1) ^ 2 := by
  have h := Real.sq_sqrt hq
  nlinarith [h]

/-! ### The third and the fourth coloured operators, and the Levi of type `(3, 2)` -/

/-- The ordered triples `i < j < k` of five indices. -/
def triples5 : Finset (Fin 5 × Fin 5 × Fin 5) :=
  Finset.univ.filter fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2

theorem triples5_card : triples5.card = 10 := by decide

/-- The value of the third coloured operator at the parameters `z`. -/
noncomputable def heckeThree (q : ℝ) (z : Fin 5 → ℂ) : ℂ :=
  (q : ℂ) ^ 3 * ∑ t ∈ triples5, z t.1 * z t.2.1 * z t.2.2

/-- The value of the fourth coloured operator at the parameters `z`. -/
noncomputable def heckeFour (q : ℝ) (z : Fin 5 → ℂ) : ℂ :=
  (q : ℂ) ^ 2 * ∑ i, ∏ k ∈ Finset.univ.erase i, z k

theorem sum_pairs5 (z : Fin 5 → ℂ) :
    ∑ p ∈ pairs5, z p.1 * z p.2 =
      z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 0 * z 4 + z 1 * z 2 + z 1 * z 3 + z 1 * z 4 +
        z 2 * z 3 + z 2 * z 4 + z 3 * z 4 := by
  have hp : pairs5 = {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4),
      (3, 4)} := by decide
  rw [hp]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

theorem sum_triples5 (z : Fin 5 → ℂ) :
    ∑ t ∈ triples5, z t.1 * z t.2.1 * z t.2.2 =
      z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 1 * z 4 + z 0 * z 2 * z 3 + z 0 * z 2 * z 4 +
        z 0 * z 3 * z 4 + z 1 * z 2 * z 3 + z 1 * z 2 * z 4 + z 1 * z 3 * z 4 +
        z 2 * z 3 * z 4 := by
  have ht : triples5 = {(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (0, 3, 4),
      (1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)} := by decide
  rw [ht]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

theorem sum_prod_erase5 (z : Fin 5 → ℂ) :
    ∑ i, ∏ k ∈ Finset.univ.erase i, z k =
      z 1 * z 2 * z 3 * z 4 + z 0 * z 2 * z 3 * z 4 + z 0 * z 1 * z 3 * z 4 +
        z 0 * z 1 * z 2 * z 4 + z 0 * z 1 * z 2 * z 3 := by
  have e0 : Finset.univ.erase (0 : Fin 5) = {1, 2, 3, 4} := by decide
  have e1 : Finset.univ.erase (1 : Fin 5) = {0, 2, 3, 4} := by decide
  have e2 : Finset.univ.erase (2 : Fin 5) = {0, 1, 3, 4} := by decide
  have e3 : Finset.univ.erase (3 : Fin 5) = {0, 1, 2, 4} := by decide
  have e4 : Finset.univ.erase (4 : Fin 5) = {0, 1, 2, 3} := by decide
  rw [Fin.sum_univ_five, e0, e1, e2, e3, e4]
  repeat rw [Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton]
  ring

/-- At parameters of modulus one the third value has norm at most `10 q³`. -/
theorem norm_heckeThree_le {q : ℝ} (hq : 0 ≤ q) {z : Fin 5 → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ‖heckeThree q z‖ ≤ 10 * q ^ 3 := by
  unfold heckeThree
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq]
  have h : ‖∑ t ∈ triples5, z t.1 * z t.2.1 * z t.2.2‖ ≤ 10 := by
    calc ‖∑ t ∈ triples5, z t.1 * z t.2.1 * z t.2.2‖
        ≤ ∑ t ∈ triples5, ‖z t.1 * z t.2.1 * z t.2.2‖ := norm_sum_le _ _
      _ = ∑ t ∈ triples5, (1 : ℝ) :=
          Finset.sum_congr rfl fun t _ ↦ by rw [norm_mul, norm_mul, hz, hz, hz, mul_one, mul_one]
      _ = 10 := by rw [Finset.sum_const, triples5_card]; norm_num
  calc q ^ 3 * ‖∑ t ∈ triples5, z t.1 * z t.2.1 * z t.2.2‖ ≤ q ^ 3 * 10 :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hq 3)
    _ = 10 * q ^ 3 := by ring

/-- At parameters of modulus one the fourth value has norm at most `5 q²`. -/
theorem norm_heckeFour_le {q : ℝ} (hq : 0 ≤ q) {z : Fin 5 → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ‖heckeFour q z‖ ≤ 5 * q ^ 2 := by
  unfold heckeFour
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq]
  have h : ‖∑ i, ∏ k ∈ Finset.univ.erase i, z k‖ ≤ 5 := by
    calc ‖∑ i, ∏ k ∈ Finset.univ.erase i, z k‖ ≤ ∑ i, ‖∏ k ∈ Finset.univ.erase i, z k‖ :=
          norm_sum_le _ _
      _ = ∑ _i : Fin 5, (1 : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_prod]
            exact Finset.prod_eq_one fun k _ ↦ hz k
      _ = 5 := by simp
  calc q ^ 2 * ‖∑ i, ∏ k ∈ Finset.univ.erase i, z k‖ ≤ q ^ 2 * 5 :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hq 2)
    _ = 5 * q ^ 2 := by ring

/-- A number of modulus one times its conjugate is one. -/
theorem mul_conj_of_norm_one {w : ℂ} (hw : ‖w‖ = 1) : w * (starRingEnd ℂ) w = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
  norm_num

/-- Among five numbers of product one, the product of three is the conjugate of the product of
the other two, when these two have modulus one. -/
theorem three_eq_conj_two {a b c d e : ℂ} (hd : ‖d‖ = 1) (he : ‖e‖ = 1)
    (hP : a * b * c * d * e = 1) : a * b * c = (starRingEnd ℂ) d * (starRingEnd ℂ) e := by
  have h3 := mul_conj_of_norm_one hd
  have h4 := mul_conj_of_norm_one he
  linear_combination (-(a * b * c) * (e * (starRingEnd ℂ) e)) * h3 + (-(a * b * c)) * h4 +
    ((starRingEnd ℂ) d * (starRingEnd ℂ) e) * hP

/-- **THE FOURTH OPERATOR IS THE CONJUGATE OF THE FIRST**, at parameters of modulus one and of
product one. -/
theorem heckeFour_eq_conj {q : ℝ} {z : Fin 5 → ℂ} (hz : ∀ i, ‖z i‖ = 1) (hP : ∏ i, z i = 1) :
    heckeFour q z = (starRingEnd ℂ) (heckeOne q z) := by
  unfold heckeFour heckeOne
  rw [map_mul, map_pow, Complex.conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : z i * ∏ k ∈ Finset.univ.erase i, z k = 1 := by
    rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i), hP]
  have h2 := mul_conj_of_norm_one (hz i)
  have hzi : z i ≠ 0 := norm_ne_zero_iff.mp (by rw [hz i]; exact one_ne_zero)
  exact mul_left_cancel₀ hzi (h1.trans h2.symm)

/-- **THE THIRD OPERATOR IS THE CONJUGATE OF THE SECOND**, at parameters of modulus one and of
product one. -/
theorem heckeThree_eq_conj {q : ℝ} {z : Fin 5 → ℂ} (hz : ∀ i, ‖z i‖ = 1) (hP : ∏ i, z i = 1) :
    heckeThree q z = (starRingEnd ℂ) (heckeTwo q z) := by
  have hP' : z 0 * z 1 * z 2 * z 3 * z 4 = 1 := by rw [← hP, Fin.prod_univ_five]
  have e012 := three_eq_conj_two (hz 3) (hz 4) (a := z 0) (b := z 1) (c := z 2) hP'
  have e013 := three_eq_conj_two (hz 2) (hz 4) (a := z 0) (b := z 1) (c := z 3)
    (by rw [← hP']; ring)
  have e014 := three_eq_conj_two (hz 2) (hz 3) (a := z 0) (b := z 1) (c := z 4)
    (by rw [← hP']; ring)
  have e023 := three_eq_conj_two (hz 1) (hz 4) (a := z 0) (b := z 2) (c := z 3)
    (by rw [← hP']; ring)
  have e024 := three_eq_conj_two (hz 1) (hz 3) (a := z 0) (b := z 2) (c := z 4)
    (by rw [← hP']; ring)
  have e034 := three_eq_conj_two (hz 1) (hz 2) (a := z 0) (b := z 3) (c := z 4)
    (by rw [← hP']; ring)
  have e123 := three_eq_conj_two (hz 0) (hz 4) (a := z 1) (b := z 2) (c := z 3)
    (by rw [← hP']; ring)
  have e124 := three_eq_conj_two (hz 0) (hz 3) (a := z 1) (b := z 2) (c := z 4)
    (by rw [← hP']; ring)
  have e134 := three_eq_conj_two (hz 0) (hz 2) (a := z 1) (b := z 3) (c := z 4)
    (by rw [← hP']; ring)
  have e234 := three_eq_conj_two (hz 0) (hz 1) (a := z 2) (b := z 3) (c := z 4)
    (by rw [← hP']; ring)
  unfold heckeThree heckeTwo
  rw [map_mul, map_pow, Complex.conj_ofReal, sum_triples5, sum_pairs5]
  simp only [map_add, map_mul]
  linear_combination ((q : ℂ) ^ 3) *
    (e012 + e013 + e014 + e023 + e024 + e034 + e123 + e124 + e134 + e234)

/-- At the parameters of the constant function the third value is the number of planes: the
number of the subspaces of dimension three is the number of those of dimension two. -/
theorem heckeThree_trivialParam {q : ℝ} (hq : q ≠ 0) :
    heckeThree q (trivialParam q) = ((planes5 q : ℝ) : ℂ) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  obtain ⟨e0, e1, e2, e3, e4⟩ := trivialParam_values q
  unfold heckeThree planes5
  rw [sum_triples5, e0, e1, e2, e3, e4]
  push_cast
  field_simp
  ring

/-- At the parameters of the constant function the fourth value is the number of lines: the
number of the subspaces of dimension four is the number of those of dimension one. -/
theorem heckeFour_trivialParam {q : ℝ} (hq : q ≠ 0) :
    heckeFour q (trivialParam q) = ((lines5 q : ℝ) : ℂ) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  obtain ⟨e0, e1, e2, e3, e4⟩ := trivialParam_values q
  unfold heckeFour lines5
  rw [sum_prod_erase5, e0, e1, e2, e3, e4]
  push_cast
  field_simp

/-- The parameters of the trivial representation of the Levi of type `(3, 2)` at `q = s²`:
`s², 1, s⁻²` on the block of three and `s, s⁻¹` on the block of two. -/
noncomputable def leviParam (s : ℝ) : Fin 5 → ℂ :=
  ![(s : ℂ) ^ 2, 1, ((s : ℂ)⁻¹) ^ 2, (s : ℂ), (s : ℂ)⁻¹]

theorem leviParam_values (s : ℝ) :
    leviParam s 0 = (s : ℂ) ^ 2 ∧ leviParam s 1 = 1 ∧ leviParam s 2 = ((s : ℂ)⁻¹) ^ 2 ∧
    leviParam s 3 = (s : ℂ) ∧ leviParam s 4 = (s : ℂ)⁻¹ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The parameters of the Levi have product one. -/
theorem leviParam_prod {s : ℝ} (hs : s ≠ 0) : ∏ i, leviParam s i = 1 := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  obtain ⟨e0, e1, e2, e3, e4⟩ := leviParam_values s
  rw [Fin.prod_univ_five, e0, e1, e2, e3, e4]
  field_simp

/-- **THE FOUR VALUES AT THE LEVI OF TYPE `(3, 2)`** (the column that was not guessed): at
`q = s²` they are `s² · lines5 s`, `s³ · planes5 s`, `s³ · planes5 s`, `s² · lines5 s`: the values
of the constant function at `s`, the square root of `q`. -/
theorem hecke_leviParam {s : ℝ} (hs : s ≠ 0) :
    heckeOne (s ^ 2) (leviParam s) = ((s ^ 2 * lines5 s : ℝ) : ℂ) ∧
    heckeTwo (s ^ 2) (leviParam s) = ((s ^ 3 * planes5 s : ℝ) : ℂ) ∧
    heckeThree (s ^ 2) (leviParam s) = ((s ^ 3 * planes5 s : ℝ) : ℂ) ∧
    heckeFour (s ^ 2) (leviParam s) = ((s ^ 2 * lines5 s : ℝ) : ℂ) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  obtain ⟨e0, e1, e2, e3, e4⟩ := leviParam_values s
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold heckeOne lines5
    rw [Fin.sum_univ_five, e0, e1, e2, e3, e4]
    push_cast
    field_simp
    ring
  · unfold heckeTwo planes5
    rw [sum_pairs5, e0, e1, e2, e3, e4]
    push_cast
    field_simp
    ring
  · unfold heckeThree planes5
    rw [sum_triples5, e0, e1, e2, e3, e4]
    push_cast
    field_simp
    ring
  · unfold heckeFour lines5
    rw [sum_prod_erase5, e0, e1, e2, e3, e4]
    push_cast
    field_simp
    ring

theorem lines5_levi_sub (s : ℝ) :
    lines5 (s ^ 2) - s ^ 2 * lines5 s =
      (s - 1) ^ 2 * (s ^ 2 + s + 1) * (s ^ 4 + s ^ 3 + s ^ 2 + s + 1) := by
  unfold lines5
  ring

theorem planes5_levi_sub (s : ℝ) :
    planes5 (s ^ 2) - s ^ 3 * planes5 s =
      (s - 1) ^ 2 * (s ^ 2 + s + 1) * (s ^ 4 + s ^ 3 + s ^ 2 + s + 1) * (s ^ 4 + s ^ 2 + 1) := by
  unfold planes5
  ring

/-- **THE LEVI OF TYPE `(3, 2)` BREAKS ALL FOUR BOUNDS AND STAYS BELOW ALL FOUR DEGREES.** For
`s > 0`, `s ≠ 1` and `q = s²`: its two values are above the bounds `5 q²`, `10 q³` of the
parameters of modulus one, and below the degrees `lines5 q`, `planes5 q` of the constant
function. -/
theorem levi_between {s : ℝ} (hs : 0 < s) (h1 : s ≠ 1) :
    5 * (s ^ 2) ^ 2 < s ^ 2 * lines5 s ∧ s ^ 2 * lines5 s < lines5 (s ^ 2) ∧
      10 * (s ^ 2) ^ 3 < s ^ 3 * planes5 s ∧ s ^ 3 * planes5 s < planes5 (s ^ 2) := by
  have h0 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h2 : 0 < (s - 1) ^ 2 := by positivity
  have hl := tempered_lt_lines5 hs h1
  have hp := tempered_lt_planes5 hs h1
  have hs2 : 0 < s ^ 2 := by positivity
  have hs3 : 0 < s ^ 3 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := mul_lt_mul_of_pos_left hl hs2
    nlinarith [this]
  · have h3 : 0 < (s - 1) ^ 2 * (s ^ 2 + s + 1) * (s ^ 4 + s ^ 3 + s ^ 2 + s + 1) := by
      positivity
    have := lines5_levi_sub s
    linarith
  · have := mul_lt_mul_of_pos_left hp hs3
    nlinarith [this]
  · have h3 : 0 < (s - 1) ^ 2 * (s ^ 2 + s + 1) * (s ^ 4 + s ^ 3 + s ^ 2 + s + 1) *
        (s ^ 4 + s ^ 2 + 1) := by positivity
    have := planes5_levi_sub s
    linarith

end Building

/-! ## Part 4. The Fourier matrix of the symmetric group on three letters -/

/-- Six times the Fourier matrix of the symmetric group on three letters.  The labels are the
pairs of an element up to conjugacy and an irreducible character of its centraliser: the unit
element with the trivial, the two-dimensional and the sign character; a transposition with its
two characters; a three-cycle with its three characters. -/
def fourierS3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1,  2,  1,  3,  3,  2,  2,  2;
     2,  4,  2,  0,  0, -2, -2, -2;
     1,  2,  1, -3, -3,  2,  2,  2;
     3,  0, -3,  3, -3,  0,  0,  0;
     3,  0, -3, -3,  3,  0,  0,  0;
     2, -2,  2,  0,  0,  4, -2, -2;
     2, -2,  2,  0,  0, -2, -2,  4;
     2, -2,  2,  0,  0, -2,  4, -2]

set_option maxRecDepth 20000 in
theorem fourierS3_symm : fourierS3.transpose = fourierS3 := by decide

set_option maxRecDepth 20000 in
/-- **THE FOURIER MATRIX IS AN INVOLUTION.**  The square of six times the matrix is `36`. -/
theorem fourierS3_sq : fourierS3 * fourierS3 = Matrix.diagonal fun _ ↦ 36 := by decide

set_option maxRecDepth 20000 in
theorem fourierS3_first_row_sq : ∑ j, fourierS3 0 j ^ 2 = 36 := by decide

theorem card_perm_three : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide

set_option maxRecDepth 100000 in
/-- The symmetric group on three letters has `18 = 6 · 3` ordered pairs of commuting elements. -/
theorem s3_commuting_pairs :
    Fintype.card {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) // p.1 * p.2 = p.2 * p.1} = 18 := by
  decide

set_option maxRecDepth 100000 in
/-- The symmetric group on three letters has `48 = 6 · 8` ordered triples of elements that commute
two by two. -/
theorem s3_commuting_triples :
    Fintype.card {t : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) //
      t.1 * t.2.1 = t.2.1 * t.1 ∧ t.1 * t.2.2 = t.2.2 * t.1 ∧ t.2.1 * t.2.2 = t.2.2 * t.2.1} = 48 := by
  decide

/-! ## Part 5. The centre of `SL₅` over a finite field -/

/-- **THE CENTRE OF `SL₅` OVER A FINITE FIELD WITH `5` PRIME TO `q - 1` IS TRIVIAL.** -/
theorem sl5_center_trivial (K : Type*) [Field K] [Finite K]
    (h : Nat.Coprime 5 (Nat.card K - 1))
    (A : Matrix.SpecialLinearGroup (Fin 5) K)
    (hA : A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 5) K)) : A = 1 := by
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have hr5 : r ^ 5 = 1 := by simpa using hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr5
  have hu : (Units.mk0 r hr0) ^ 5 = 1 := by
    apply Units.ext
    simpa using hr5
  have h1 : orderOf (Units.mk0 r hr0) ∣ 5 := orderOf_dvd_of_pow_eq_one hu
  have h2 : orderOf (Units.mk0 r hr0) ∣ Nat.card K - 1 := by
    have := orderOf_dvd_natCard (Units.mk0 r hr0)
    rwa [Nat.card_units] at this
  have h3 : orderOf (Units.mk0 r hr0) = 1 := by
    have := Nat.dvd_gcd h1 h2
    rw [Nat.Coprime.gcd_eq_one h] at this
    exact Nat.dvd_one.mp this
  have hu1 : Units.mk0 r hr0 = 1 := orderOf_eq_one_iff.mp h3
  have hr1 : r = 1 := by
    have := congrArg Units.val hu1
    simpa using this
  have hval : (A : Matrix (Fin 5) (Fin 5) K) = 1 := by rw [← hrA, hr1, map_one]
  exact Subtype.ext (hval.trans Matrix.SpecialLinearGroup.coe_one.symm)

/-- The places of the table: `5` is prime to `q - 1` at `q = 2, 3, 4, 5, 7, 9, 13`, and not at
`q = 11, 16, 31`. -/
theorem coprime_five_at_places :
    (∀ q ∈ ({2, 3, 4, 5, 7, 9, 13} : Finset ℕ), Nat.Coprime 5 (q - 1)) ∧
    (∀ q ∈ ({11, 16, 31} : Finset ℕ), ¬ Nat.Coprime 5 (q - 1)) := by
  decide

theorem sl5_center_trivial_zmod (p : ℕ) [Fact p.Prime] (h : Nat.Coprime 5 (p - 1))
    (A : Matrix.SpecialLinearGroup (Fin 5) (ZMod p))
    (hA : A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 5) (ZMod p))) : A = 1 :=
  sl5_center_trivial (ZMod p) (by rwa [Nat.card_zmod]) A hA

/-- **THE CONTROL AT THE PLACE `11`.**  The scalar `3` is an element of the centre of
`SL₅(ℤ/11)` other than `1`. -/
theorem sl5_center_nontrivial_eleven :
    ∃ A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 5) (ZMod 11)), A ≠ 1 := by
  have hdet : (Matrix.diagonal fun _ : Fin 5 ↦ (3 : ZMod 11)).det = 1 := by
    rw [Matrix.det_diagonal]
    decide
  refine ⟨⟨Matrix.diagonal fun _ : Fin 5 ↦ (3 : ZMod 11), hdet⟩, ?_, ?_⟩
  · exact Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨3, by decide, rfl⟩
  · intro h
    have h00 := congrArg
      (fun B : Matrix.SpecialLinearGroup (Fin 5) (ZMod 11) ↦ B.val 0 0) h
    have h31 : (3 : ZMod 11) = 1 := by simpa using h00
    exact absurd h31 (by decide)

end Aperanton.AffineNodeDeletion
