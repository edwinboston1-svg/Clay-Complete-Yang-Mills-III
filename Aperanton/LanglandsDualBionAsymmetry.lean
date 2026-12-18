/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.AffineNodeUniversalDet
import Aperanton.LanglandsCentreDuality

/-!
# `B r` and `C r` under the duality, at every rank: the asymmetry of the extended diagrams

Page: `DOCS/III-HEXAPYLON-THE-SIX-GATES-PREREGISTRATION.md`, Gate 1 (G1-a to G1-g), staked at
`9837918ba0` before this file existed.

The duality of Langlands exchanges the types `B r` and `C r`: their Cartan matrices are the
transposes of one another, with one determinant, one rank and one dimension. The extended diagrams
are not exchanged. This file reads both, at every rank, on Mathlib's `CartanMatrix.B` and
`CartanMatrix.C` (anchors this file does not own).

## What this file proves
* Part 1. `prependNode`, `prependNode_det`: a node prepended to a diagram, and the determinant
  `2 det M - det M'`. `B_succ`, `B_det`, `C_det`: `det (B r) = det (C r) = 2` at every `r ≥ 1`
  (Mathlib holds the determinant of `E n` only).
* Part 2. `bComark`, `cComark`, `B_attach`, `C_attach`: the comarks `(1, 2, …, 2, 1)` and
  `(1, …, 1)`; the Cartan matrix carries them to the unit vector at the node `1` (`B r`, `r ≥ 3`)
  and at the node `0` (`C r`, `r ≥ 2`). `one_add_sum_bComark`, `one_add_sum_cComark`: `1 + Σ a` is
  `CompactSimpleRootType.dualCoxeter`.
* Part 3. `edgeConnected_of_pred`, `B_edgeForm_pos`, `C_edgeForm_pos`: the extended diagram is
  connected and its edge form is positive on every nonzero vector, at every rank.
* Part 4. `bParent`, `cParent` (the trees), `bGram`, `cGram` (the Grams of the coroots, of
  determinants `4` and `2 ^ r`), `gram_exchange` (`D_B G^∨_C D_B = 2 G^∨_B`), `B_bion_det`
  (`4 (2r - 1)²`), `C_bion_det` (`2 ^ r (r + 1)²`), and `bion_asymmetry`: at every rank `r ≥ 3`
  the dual Coxeter number of `B r` is the larger and the determinant of its edge Gram the smaller.
* Part 5. `oneLoop_split` (`11 h^∨(B r) - 11 h^∨(C r) = 11 (r - 2)`, equal ranks, dimensions and
  centres), `cartan_duality`, `centreDualBC`, `centreDualCB` (the quotient of `ℤ^r` by the columns
  of one Cartan matrix is the character group of the quotient by the columns of the other, as an
  isomorphism), `rank_two_equal` (`36 = 36`).
* Part 6. Both members of every dual pair: `edgeForm_pos_of_pred`, `A_det` (`r + 1`),
  `A_edgeForm_pos`, `D_det` (`4`), `D_attach`, `D_edgeForm_pos`, `e6_edgeForm_pos`,
  `e7_edgeForm_pos`, `g2Dual_edgeForm_pos`, `f4Dual_edgeForm_pos` (the tree holds `G₂`, `F₄`,
  `E₈`; `E₈` is its own transpose).

## What it does not prove
The words "bion" and "one-loop" name a matrix and an integer. No measure is in a statement of this
file, and nothing here bounds a correlation of the Wilson measure. The structure
`RootDatumQuotient` of the tree is not imported here, so that this file keeps a light cone: the
duality on that structure (`spinDatum_langlandsDual`, `dualPair_asymmetry`) is in
`LanglandsCentreDualityRootDatum`, which imports this file.
-/

set_option autoImplicit false

namespace Aperanton.LanglandsDualBionAsymmetry

open Matrix
open Aperanton.AffineNode Aperanton.AffineNodeUniversalDet Aperanton.AllCompactSimpleLieGroups

/-! ## Part 1. A node prepended to a diagram, and the determinants of `B r` and `C r` -/

/-- Close a goal of integer literals from arithmetic hypotheses that may hold `∨ False`. -/
macro "omega_or" : tactic =>
  `(tactic| first | rfl | omega |
      (simp only [or_false, false_or, and_false, false_and, and_true, true_and, or_true, true_or,
        not_false_eq_true, not_true_eq_false] at * <;> omega))

/-- Prepend a node to a diagram: the new node `0` has the diagonal entry `2` and is joined to the
old first node by a simple bond. -/
def prependNode {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 2 (fun j' : Fin (n + 1) => if j'.val = 0 then -1 else 0) j)
      (fun i' : Fin (n + 1) =>
        Fin.cases (if i'.val = 0 then -1 else 0) (fun j' : Fin (n + 1) => M i' j') j) i

@[simp] theorem prependNode_zero_zero {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    prependNode M 0 0 = 2 := rfl

@[simp] theorem prependNode_zero_succ {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (j : Fin (n + 1)) : prependNode M 0 j.succ = if j.val = 0 then -1 else 0 := rfl

@[simp] theorem prependNode_succ_zero {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (i : Fin (n + 1)) : prependNode M i.succ 0 = if i.val = 0 then -1 else 0 := rfl

@[simp] theorem prependNode_succ_succ {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (i j : Fin (n + 1)) : prependNode M i.succ j.succ = M i j := rfl

theorem prependNode_submatrix {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    (prependNode M).submatrix Fin.succ Fin.succ = M := by
  ext i j
  simp

/-- The minor of the prepended matrix along the row `0` and the column `1`. -/
theorem prependNode_minor_det {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    ((prependNode M).submatrix Fin.succ (Fin.succAbove (1 : Fin (n + 2)))).det =
      -(M.submatrix Fin.succ Fin.succ).det := by
  set N := (prependNode M).submatrix Fin.succ (Fin.succAbove (1 : Fin (n + 2))) with hN
  have hcol : ∀ i : Fin (n + 1), N i 0 = if i.val = 0 then -1 else 0 := by
    intro i
    have h1 : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := rfl
    simp only [hN, submatrix_apply, h1, Fin.succ_succAbove_zero, prependNode_succ_zero]
  have hmin : N.submatrix Fin.succ Fin.succ = M.submatrix Fin.succ Fin.succ := by
    ext i j
    have h1 : (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := rfl
    simp only [hN, submatrix_apply, h1, Fin.succ_succAbove_succ, Fin.succAbove_zero,
      prependNode_succ_succ]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hrest : ∑ i : Fin n, (-1 : ℤ) ^ (i.succ : ℕ) * N i.succ 0 *
      (N.submatrix i.succ.succAbove Fin.succ).det = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [hcol]
  rw [hrest, hcol 0]
  simp [hmin]

/-- **The determinant of a prepended diagram**: twice the determinant, less the determinant of the
diagram without its first node. -/
theorem prependNode_det {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    (prependNode M).det = 2 * M.det - (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∑ j : Fin n, (-1 : ℤ) ^ (j.succ.succ : ℕ) * prependNode M 0 j.succ.succ *
      ((prependNode M).submatrix Fin.succ j.succ.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ => by simp
  have h1 : ((0 : Fin (n + 1)).succ : Fin (n + 2)) = 1 := rfl
  have h01 : prependNode M 0 (1 : Fin (n + 2)) = -1 := by
    rw [← h1, prependNode_zero_succ]
    simp
  rw [hrest, h1, prependNode_minor_det, h01, Fin.succAbove_zero, prependNode_submatrix,
    prependNode_zero_zero]
  simp
  ring

theorem B_succ (n : ℕ) : CartanMatrix.B (n + 3) = prependNode (CartanMatrix.B (n + 2)) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · rw [CartanMatrix.B_diag, prependNode_zero_zero]
    · have hj := j'.isLt
      have hne : (0 : Fin (n + 3)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [prependNode_zero_succ, CartanMatrix.B, of_apply, hne, ↓reduceIte, Fin.val_zero,
        Fin.val_succ]
      split_ifs <;> omega
  · refine Fin.cases ?_ (fun j' => ?_) j
    · have hne : i'.succ ≠ (0 : Fin (n + 3)) := Fin.succ_ne_zero i'
      simp only [prependNode_succ_zero, CartanMatrix.B, of_apply, hne, ↓reduceIte,
        Fin.val_zero, Fin.val_succ]
      by_cases h0 : (i' : ℕ) = 0
      · simp [h0]
      · have h1 : ¬ (0 + 1 = (i' : ℕ) + 1) := by omega
        have h2 : ¬ ((i' : ℕ) + 1 + 1 = 0) := by omega
        simp only [h0, h1, h2, ↓reduceIte]
    · have hi := i'.isLt
      have hj := j'.isLt
      simp only [prependNode_succ_succ, CartanMatrix.B, of_apply, Fin.val_succ, Fin.succ_inj]
      split_ifs <;> omega

theorem B_submatrix_succ (n : ℕ) :
    (CartanMatrix.B (n + 2)).submatrix Fin.succ Fin.succ = CartanMatrix.B (n + 1) := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [submatrix_apply, CartanMatrix.B, of_apply, Fin.val_succ, Fin.succ_inj]
  split_ifs <;> omega

/-- **The determinant of the Cartan matrix of `B r` is `2` at every rank `r ≥ 1`.** -/
theorem B_det : ∀ r : ℕ, 1 ≤ r → (CartanMatrix.B r).det = 2
  | 1, _ => by decide
  | 2, _ => by decide
  | (n + 3), _ => by
    rw [B_succ, prependNode_det, B_submatrix_succ, B_det (n + 2) (by omega),
      B_det (n + 1) (by omega)]
    norm_num

/-- **The determinant of the Cartan matrix of `C r` is `2` at every rank `r ≥ 1`.** -/
theorem C_det (r : ℕ) (hr : 1 ≤ r) : (CartanMatrix.C r).det = 2 := by
  rw [← CartanMatrix.B_transpose, Matrix.det_transpose, B_det r hr]

theorem prependNode_transpose {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    (prependNode M)ᵀ = prependNode Mᵀ := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> simp

theorem C_succ (n : ℕ) : CartanMatrix.C (n + 3) = prependNode (CartanMatrix.C (n + 2)) := by
  rw [← CartanMatrix.B_transpose, B_succ, prependNode_transpose, CartanMatrix.B_transpose]

/-! ## Part 2. The comarks of `B r` and `C r`, and the node that the extended node joins -/

/-- The product of a prepended matrix with a vector. -/
theorem prependNode_mulVec_cons {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (c : ℤ)
    (v : Fin (n + 1) → ℤ) :
    (prependNode M).mulVec (Fin.cons c v) =
      Fin.cons (2 * c - v 0) (fun i => (if i.val = 0 then -c else 0) + M.mulVec v i) := by
  ext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp only [mulVec, dotProduct, Fin.sum_univ_succ, prependNode_zero_zero, Fin.cons_zero,
      prependNode_zero_succ, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
    simp
    ring
  · simp only [mulVec, dotProduct, Fin.sum_univ_succ (n := n + 1), prependNode_succ_zero,
      Fin.cons_zero, prependNode_succ_succ, Fin.cons_succ]
    split_ifs <;> ring

/-- The vector `(2, …, 2, 1)`. -/
def bTail (n : ℕ) : Fin n → ℤ := fun i => if i.val + 1 = n then 1 else 2

/-- The comarks of `B r`: `(1, 2, …, 2, 1)`. -/
def bComark (r : ℕ) : Fin r → ℤ := fun i => if i.val = 0 ∨ i.val + 1 = r then 1 else 2

/-- The comarks of `C r`: `(1, …, 1)`. -/
def cComark (r : ℕ) : Fin r → ℤ := fun _ => 1

theorem bTail_succ (n : ℕ) : bTail (n + 2) = Fin.cons 2 (bTail (n + 1)) := by
  ext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [bTail]
  · simp [bTail]

theorem bComark_succ (n : ℕ) : bComark (n + 2) = Fin.cons 1 (bTail (n + 1)) := by
  ext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [bComark]
  · simp [bComark, bTail]

theorem cComark_succ (n : ℕ) : cComark (n + 1) = Fin.cons 1 (cComark n) := by
  ext i
  refine Fin.cases ?_ (fun i' => ?_) i <;> simp [cComark]

theorem B_mulVec_bTail : ∀ n : ℕ,
    (CartanMatrix.B (n + 2)).mulVec (bTail (n + 2)) = Pi.single (0 : Fin (n + 2)) 2
  | 0 => by decide
  | (n + 1) => by
    rw [B_succ, bTail_succ (n + 1), prependNode_mulVec_cons, B_mulVec_bTail n]
    have hb : bTail (n + 2) 0 = 2 := by simp [bTail]
    ext i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [hb]
    · by_cases h : i' = 0
      · subst h
        simp
      · simp [Pi.single_apply, h]

/-- **The extended node of `B r` joins the node `1`** (`r ≥ 3`): the Cartan matrix carries the
comarks to the unit vector there. -/
theorem B_attach (n : ℕ) :
    (CartanMatrix.B (n + 3)).mulVec (bComark (n + 3)) = Pi.single (1 : Fin (n + 3)) 1 := by
  rw [B_succ, bComark_succ (n + 1), prependNode_mulVec_cons, B_mulVec_bTail n]
  have hb : bTail (n + 2) 0 = 2 := by simp [bTail]
  ext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [hb]
  · by_cases h : i' = 0
    · subst h
      simp
    · have h1 : i'.succ ≠ (1 : Fin (n + 3)) := by
        intro h1
        exact h (Fin.succ_injective _ (h1.trans Fin.succ_zero_eq_one.symm))
      simp [Pi.single_apply, h, h1]

/-- **The extended node of `C r` joins the node `0`** (`r ≥ 2`). -/
theorem C_attach : ∀ n : ℕ,
    (CartanMatrix.C (n + 2)).mulVec (cComark (n + 2)) = Pi.single (0 : Fin (n + 2)) 1
  | 0 => by decide
  | (n + 1) => by
    rw [C_succ, cComark_succ (n + 2), prependNode_mulVec_cons, C_attach n]
    ext i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [cComark]
    · by_cases h : i' = 0
      · subst h
        simp
      · simp [Pi.single_apply, h]

theorem sum_bTail : ∀ n : ℕ, ∑ i, bTail (n + 1) i = 2 * (n : ℤ) + 1
  | 0 => by decide
  | (n + 1) => by
    rw [bTail_succ, Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [sum_bTail n]
    push_cast
    ring

/-- `1 + Σ a` is the dual Coxeter number `2r - 1` of `B r`. -/
theorem one_add_sum_bComark (n : ℕ) :
    1 + ∑ i, bComark (n + 2) i = ((CompactSimpleRootType.typeB (n + 2)).dualCoxeter : ℤ) := by
  rw [bComark_succ, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  rw [sum_bTail n]
  simp only [CompactSimpleRootType.dualCoxeter]
  have h : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
  rw [h]
  push_cast
  ring

/-- `1 + Σ a` is the dual Coxeter number `r + 1` of `C r`. -/
theorem one_add_sum_cComark (r : ℕ) :
    1 + ∑ i, cComark r i = ((CompactSimpleRootType.typeC r).dualCoxeter : ℤ) := by
  simp [cComark, CompactSimpleRootType.dualCoxeter]
  ring

/-! ## Part 3. The extended diagram is connected, and its edge form is positive -/

/-- An extended diagram in which every simple node but the first is joined to an earlier one, and
the extended node to some simple node, is connected. -/
theorem edgeConnected_of_pred {n : ℕ} (K : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℤ)
    (hw : ∃ j, w j ≠ 0)
    (hpred : ∀ i : Fin n, 0 < i.val → ∃ j : Fin n, j.val < i.val ∧ K i j ≠ 0) :
    EdgeConnected (affAdj K w) := by
  intro g hg
  obtain ⟨j0, hj0⟩ := hw
  have hn : 0 < n := j0.pos
  have hbase : ∀ m : ℕ, ∀ i : Fin n, i.val = m → g (some i) = g (some ⟨0, hn⟩) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · have hi0 : i = ⟨0, hn⟩ := Fin.ext (by change i.val = 0; omega)
        rw [hi0]
      · obtain ⟨j, hjlt, hK⟩ := hpred i (by omega)
        have hadj : affAdj K w (some i) (some j) :=
          ⟨fun h => by rw [h] at hjlt; exact lt_irrefl _ hjlt, hK⟩
        rw [hg (some i) (some j) hadj]
        exact ih j.val (by omega) j rfl
  have hall : ∀ p : Option (Fin n), g p = g (some ⟨0, hn⟩) := by
    intro p
    rcases p with _ | i
    · have hadj : affAdj K w none (some j0) := hj0
      rw [hg none (some j0) hadj]
      exact hbase _ j0 rfl
    · exact hbase _ i rfl
  intro p q
  rw [hall p, hall q]

theorem B_pred (r : ℕ) (i : Fin r) (hi : 0 < i.val) :
    ∃ j : Fin r, j.val < i.val ∧ CartanMatrix.B r i j ≠ 0 := by
  refine ⟨⟨i.val - 1, by omega⟩, by simp; omega, ?_⟩
  have h1 : i ≠ (⟨i.val - 1, by omega⟩ : Fin r) := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  have h2 : ¬ (i.val + 1 = i.val - 1) := by omega
  have h3 : i.val - 1 + 1 = i.val := by omega
  simp [CartanMatrix.B, h1, h2, h3]

theorem C_pred (r : ℕ) (i : Fin r) (hi : 0 < i.val) :
    ∃ j : Fin r, j.val < i.val ∧ CartanMatrix.C r i j ≠ 0 := by
  refine ⟨⟨i.val - 1, by omega⟩, by simp; omega, ?_⟩
  have h1 : i ≠ (⟨i.val - 1, by omega⟩ : Fin r) := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  have h2 : ¬ (i.val + 1 = i.val - 1) := by omega
  have h3 : i.val - 1 + 1 = i.val := by omega
  simp only [CartanMatrix.C, of_apply, h1, h2, h3, ↓reduceIte]
  split_ifs <;> norm_num

theorem B_connected (n : ℕ) :
    EdgeConnected (affAdj (CartanMatrix.B (n + 3)) (Pi.single (1 : Fin (n + 3)) 1)) :=
  edgeConnected_of_pred _ _ ⟨1, by simp⟩ (B_pred (n + 3))

theorem C_connected (n : ℕ) :
    EdgeConnected (affAdj (CartanMatrix.C (n + 2)) (Pi.single (0 : Fin (n + 2)) 1)) :=
  edgeConnected_of_pred _ _ ⟨0, by simp⟩ (C_pred (n + 2))

/-- **The edge form of the extended diagram of `B r` is positive on every nonzero vector**, at
every rank `r ≥ 3`. -/
theorem B_edgeForm_pos (n : ℕ) (x : Fin (n + 3) → ℝ) (hx : x ≠ 0) :
    0 < edgeForm (affAdj (CartanMatrix.B (n + 3)) (Pi.single (1 : Fin (n + 3)) 1))
      (fun i ↦ (bComark (n + 3) i : ℝ)) x := by
  refine edgeForm_pos _ (B_connected n) _ ?_ x hx
  have h := one_add_sum_bComark (n + 1)
  have hR : (1 : ℝ) + ∑ i, (bComark (n + 3) i : ℝ) =
      ((CompactSimpleRootType.typeB (n + 3)).dualCoxeter : ℝ) := by
    exact_mod_cast h
  rw [hR]
  simp only [CompactSimpleRootType.dualCoxeter]
  have : (0 : ℝ) < ((2 * (n + 3) - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * (n + 3) - 1)
  exact this.ne'

/-- **The edge form of the extended diagram of `C r` is positive on every nonzero vector**, at
every rank `r ≥ 2`. -/
theorem C_edgeForm_pos (n : ℕ) (x : Fin (n + 2) → ℝ) (hx : x ≠ 0) :
    0 < edgeForm (affAdj (CartanMatrix.C (n + 2)) (Pi.single (0 : Fin (n + 2)) 1))
      (fun i ↦ (cComark (n + 2) i : ℝ)) x := by
  refine edgeForm_pos _ (C_connected n) _ ?_ x hx
  simp only [cComark, Int.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  positivity

/-! ## Part 4. The trees of the extended diagrams, the coroot Grams, and the determinants -/

/-- The neighbour of each simple node of `B r` on the way to the extended node: the extended node
joins the node `1`, the node `0` hangs from `1`, and a node `k ≥ 2` from `k - 1`. -/
def bParent (n : ℕ) : Fin (n + 3) → Option (Fin (n + 3)) := fun k =>
  if k.val = 1 then none
  else if k.val = 0 then some 1
  else some ⟨k.val - 1, by have := k.isLt; omega⟩

/-- The neighbour of each simple node of `C r` on the way to the extended node: a chain. -/
def cParent (n : ℕ) : Fin (n + 2) → Option (Fin (n + 2)) := fun k =>
  if k.val = 0 then none else some ⟨k.val - 1, by have := k.isLt; omega⟩

theorem bParent_top (n : ℕ) (j k : Fin (n + 3)) (hkj : k ≤ j) :
    bParent n (Equiv.swap (0 : Fin (n + 3)) 1 k) ≠ some (Equiv.swap (0 : Fin (n + 3)) 1 j) := by
  intro h
  have hkjv : k.val ≤ j.val := hkj
  by_cases hk0 : k = 0
  · subst hk0
    rw [Equiv.swap_apply_left] at h
    simp [bParent] at h
  · by_cases hk1 : k = 1
    · subst hk1
      rw [Equiv.swap_apply_right] at h
      have hb : bParent n 0 = some 1 := by simp [bParent]
      rw [hb] at h
      have h1 : Equiv.swap (0 : Fin (n + 3)) 1 j = 1 := (Option.some.inj h).symm
      have hj : j = 0 := by
        have h2 := congrArg (Equiv.swap (0 : Fin (n + 3)) 1) h1
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at h2
      subst hj
      simp at hkjv
    · rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1] at h
      have hk0v : k.val ≠ 0 := fun h0 => hk0 (Fin.ext h0)
      have hk1v : k.val ≠ 1 := fun h1 => hk1 (Fin.ext h1)
      have hj0 : j ≠ 0 := fun hj0 => by rw [hj0] at hkjv; simp at hkjv; omega
      have hj1 : j ≠ 1 := fun hj1 => by rw [hj1] at hkjv; simp at hkjv; omega
      rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1] at h
      simp only [bParent, hk1v, hk0v, ↓reduceIte, Option.some.injEq] at h
      have hv : k.val - 1 = j.val := congrArg Fin.val h
      omega

theorem cParent_top (n : ℕ) (j k : Fin (n + 2)) (hkj : k ≤ j) :
    cParent n (Equiv.refl (Fin (n + 2)) k) ≠ some (Equiv.refl (Fin (n + 2)) j) := by
  intro h
  have hkjv : k.val ≤ j.val := hkj
  rw [Equiv.refl_apply, Equiv.refl_apply] at h
  by_cases h0 : k.val = 0
  · simp [cParent, h0] at h
  · have h' : cParent n k = some ⟨k.val - 1, by have := k.isLt; omega⟩ := by
      simp [cParent, h0]
    rw [h'] at h
    have hv : k.val - 1 = j.val := congrArg Fin.val (Option.some.inj h)
    omega

/-- Half the squared lengths of the simple coroots of `B r` (the long roots of squared length
`2`): `(1, …, 1, 2)`. -/
def bEps (r : ℕ) : Fin r → ℤ := fun i => if i.val + 1 = r then 2 else 1

/-- Half the squared lengths of the simple coroots of `C r`: `(2, …, 2, 1)`. -/
def cEps (r : ℕ) : Fin r → ℤ := fun i => if i.val + 1 = r then 1 else 2

theorem bEps_succ (n : ℕ) : bEps (n + 2) = Fin.cons 1 (bEps (n + 1)) := by
  ext i
  refine Fin.cases ?_ (fun i' => ?_) i <;> simp [bEps]

theorem cEps_succ (n : ℕ) : cEps (n + 2) = Fin.cons 2 (cEps (n + 1)) := by
  ext i
  refine Fin.cases ?_ (fun i' => ?_) i <;> simp [cEps]

theorem prod_bEps : ∀ n : ℕ, ∏ i, bEps (n + 1) i = 2
  | 0 => by decide
  | (n + 1) => by
    rw [bEps_succ, Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [prod_bEps n, one_mul]

theorem prod_cEps : ∀ n : ℕ, ∏ i, cEps (n + 1) i = 2 ^ n
  | 0 => by decide
  | (n + 1) => by
    rw [cEps_succ, Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [prod_cEps n]
    ring

/-- The Gram matrix of the simple coroots of `B r`. -/
def bGram (r : ℕ) : Matrix (Fin r) (Fin r) ℤ := Matrix.diagonal (bEps r) * CartanMatrix.B r

/-- The Gram matrix of the simple coroots of `C r`. -/
def cGram (r : ℕ) : Matrix (Fin r) (Fin r) ℤ := Matrix.diagonal (cEps r) * CartanMatrix.C r

theorem bGram_det (n : ℕ) : (bGram (n + 1)).det = 4 := by
  rw [bGram, Matrix.det_mul, Matrix.det_diagonal, prod_bEps, B_det (n + 1) (by omega)]
  norm_num

theorem cGram_det (n : ℕ) : (cGram (n + 1)).det = 2 ^ (n + 1) := by
  rw [cGram, Matrix.det_mul, Matrix.det_diagonal, prod_cEps, C_det (n + 1) (by omega)]
  ring

theorem bGram_symm_entry (r : ℕ) (i j : Fin r) :
    bEps r i * CartanMatrix.B r i j = bEps r j * CartanMatrix.B r j i := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases hij : i = j
  · subst hij
    rfl
  · have hji : j ≠ i := fun h => hij h.symm
    simp only [bEps, CartanMatrix.B, of_apply, hij, hji, ↓reduceIte]
    split_ifs <;> omega

/-- The Gram matrix of the coroots of `B r` is symmetric. -/
theorem bGram_isSymm (r : ℕ) : (bGram r).IsSymm := by
  ext i j
  simp only [bGram, Matrix.transpose_apply, Matrix.diagonal_mul]
  exact bGram_symm_entry r j i

/-- **The inversion of the root lengths exchanges the two coroot Grams**:
`D_B G^∨_C D_B = 2 G^∨_B`, `D_B` the diagonal matrix of `bEps`. -/
theorem gram_exchange (r : ℕ) :
    Matrix.diagonal (bEps r) * cGram r * Matrix.diagonal (bEps r) = 2 • bGram r := by
  ext i j
  have hC : CartanMatrix.C r i j = CartanMatrix.B r j i := by
    rw [← CartanMatrix.B_transpose]
    rfl
  have hbe : bEps r i * cEps r i = 2 := by
    simp only [bEps, cEps]
    split_ifs <;> norm_num
  have hsym := bGram_symm_entry r i j
  simp only [cGram, bGram, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, hC,
    nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination (bEps r j * CartanMatrix.B r j i) * hbe - 2 * hsym

/-- **The determinant of the edge Gram of the extended diagram of `B r` is `4 (2r - 1)²`**, at
every rank `r = n + 3`. -/
theorem B_bion_det (n : ℕ) :
    ((edgeMatrix (bComark (n + 3)) (bParent n))ᵀ * bGram (n + 3) *
        edgeMatrix (bComark (n + 3)) (bParent n)).det = 4 * (2 * ((n : ℤ) + 3) - 1) ^ 2 := by
  rw [universal_bion_gram_det _ _ _ (Equiv.swap 0 1) (bParent_top n),
    one_add_sum_bComark (n + 1), bGram_det (n + 2)]
  simp only [CompactSimpleRootType.dualCoxeter]
  have h : 2 * (n + 1 + 2) - 1 = 2 * n + 5 := by omega
  rw [h]
  push_cast
  ring

/-- **The determinant of the edge Gram of the extended diagram of `C r` is `2^r (r + 1)²`**, at
every rank `r = n + 2`. -/
theorem C_bion_det (n : ℕ) :
    ((edgeMatrix (cComark (n + 2)) (cParent n))ᵀ * cGram (n + 2) *
        edgeMatrix (cComark (n + 2)) (cParent n)).det =
      2 ^ (n + 2) * (((n : ℤ) + 2) + 1) ^ 2 := by
  rw [universal_bion_gram_det _ _ _ (Equiv.refl _) (cParent_top n),
    one_add_sum_cComark (n + 2), cGram_det (n + 1)]
  simp only [CompactSimpleRootType.dualCoxeter]
  push_cast
  ring

/-- **THE ASYMMETRY.** At every rank `r = n + 3 ≥ 3` the dual Coxeter number of `B r` is the
larger and the determinant of its edge Gram the smaller. -/
theorem bion_asymmetry (n : ℕ) :
    (CompactSimpleRootType.typeC (n + 3)).dualCoxeter <
        (CompactSimpleRootType.typeB (n + 3)).dualCoxeter ∧
      4 * (2 * ((n : ℤ) + 3) - 1) ^ 2 < 2 ^ (n + 3) * (((n : ℤ) + 3) + 1) ^ 2 := by
  refine ⟨by simp only [CompactSimpleRootType.dualCoxeter]; omega, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have h16 : (16 : ℤ) ≤ 2 ^ (n + 3) := by
      calc (16 : ℤ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (n + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    have h1 : 4 * (2 * ((n : ℤ) + 3) - 1) ^ 2 < 16 * (((n : ℤ) + 3) + 1) ^ 2 := by nlinarith
    have h2 : 16 * (((n : ℤ) + 3) + 1) ^ 2 ≤ 2 ^ (n + 3) * (((n : ℤ) + 3) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right h16 (sq_nonneg _)
    exact lt_of_lt_of_le h1 h2

/-! ## Part 5. The duality, the one-loop integers, and rank two -/

/-- **The one-loop integers of `B r` and `C r`**: equal ranks, equal dimensions `r (2r + 1)`,
equal centres, and `11 h^∨(B r) - 11 h^∨(C r) = 11 (r - 2)`. -/
theorem oneLoop_split (r : ℕ) (hr : 1 ≤ r) :
    (CompactSimpleRootType.typeB r).rank = (CompactSimpleRootType.typeC r).rank ∧
    (CompactSimpleRootType.typeB r).lieDim = (CompactSimpleRootType.typeC r).lieDim ∧
    (CompactSimpleRootType.typeB r).centerOrderSimplyConnected =
      (CompactSimpleRootType.typeC r).centerOrderSimplyConnected ∧
    ((CompactSimpleRootType.typeB r).oneLoopBetaNum : ℤ) -
      (CompactSimpleRootType.typeC r).oneLoopBetaNum = 11 * ((r : ℤ) - 2) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [CompactSimpleRootType.oneLoopBetaNum, CompactSimpleRootType.dualCoxeter]
  have h : 2 * r - 1 = 2 * r - 1 := rfl
  have hc : ((2 * r - 1 : ℕ) : ℤ) = 2 * (r : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  push_cast [hc]
  ring

/-- The Cartan matrices of `B r` and `C r` have the same determinant, and each is the transpose
of the other: the duality exchanges them. -/
theorem cartan_duality (r : ℕ) (hr : 1 ≤ r) :
    (CartanMatrix.B r)ᵀ = CartanMatrix.C r ∧ (CartanMatrix.C r)ᵀ = CartanMatrix.B r ∧
      (CartanMatrix.B r).det = 2 ∧ (CartanMatrix.C r).det = 2 :=
  ⟨CartanMatrix.B_transpose r, CartanMatrix.C_transpose r, B_det r hr, C_det r hr⟩

/-- **The fundamental group of the adjoint group of type `C r` is the character group of the
centre of the simply connected group of type `B r`**, as an isomorphism: the quotient of `ℤ^r` by
the columns of `C r` is the group of the characters of the quotient by the columns of `B r`. -/
noncomputable def centreDualBC (r : ℕ) (hr : 1 ≤ r) :
    ((Fin r → ℤ) ⧸ Aperanton.CentreDuality.colLattice (CartanMatrix.C r)) ≃+
      ((Fin r → ℤ) ⧸ Aperanton.CentreDuality.colLattice (CartanMatrix.B r) →+
        Aperanton.CentreDuality.QmodZ) :=
  (QuotientAddGroup.quotientAddEquivOfEq (by rw [CartanMatrix.B_transpose])).trans
    (Aperanton.CentreDuality.centreDualEquiv (CartanMatrix.B r)
      (by rw [B_det r hr]; norm_num))

/-- The same with the two types exchanged. -/
noncomputable def centreDualCB (r : ℕ) (hr : 1 ≤ r) :
    ((Fin r → ℤ) ⧸ Aperanton.CentreDuality.colLattice (CartanMatrix.B r)) ≃+
      ((Fin r → ℤ) ⧸ Aperanton.CentreDuality.colLattice (CartanMatrix.C r) →+
        Aperanton.CentreDuality.QmodZ) :=
  (QuotientAddGroup.quotientAddEquivOfEq (by rw [CartanMatrix.C_transpose])).trans
    (Aperanton.CentreDuality.centreDualEquiv (CartanMatrix.C r)
      (by rw [C_det r hr]; norm_num))

/-- At rank two the two types are one root system typed twice, and the two determinants of the
edge Grams are equal: `36`. -/
theorem rank_two_equal :
    ((edgeMatrix (bComark 2) ![some 1, none])ᵀ * bGram 2 *
        edgeMatrix (bComark 2) ![some 1, none]).det = 36 ∧
    ((edgeMatrix (cComark 2) (cParent 0))ᵀ * cGram 2 *
        edgeMatrix (cComark 2) (cParent 0)).det = 36 := by
  refine ⟨by decide, ?_⟩
  rw [C_bion_det 0]
  norm_num

/-! ## Part 6. Every type: the positivity of the edge form of the extended diagram -/

/-- **A positive edge form from three facts**: a Cartan matrix of nonzero determinant in which
every node but the first is joined to an earlier one, and a nonzero vector `a` with
`1 + Σ a ≠ 0`. The extended node joins the nodes where `K a` is not zero. -/
theorem edgeForm_pos_of_pred {n : ℕ} (K : Matrix (Fin n) (Fin n) ℤ) (a : Fin n → ℤ)
    (hdet : K.det ≠ 0) (ha : a ≠ 0)
    (hpred : ∀ i : Fin n, 0 < i.val → ∃ j : Fin n, j.val < i.val ∧ K i j ≠ 0)
    (hh : (1 : ℝ) + ∑ i, (a i : ℝ) ≠ 0) (x : Fin n → ℝ) (hx : x ≠ 0) :
    0 < edgeForm (affAdj K (K.mulVec a)) (fun i ↦ (a i : ℝ)) x := by
  have hw : ∃ j, K.mulVec a j ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact ha (Matrix.eq_zero_of_mulVec_eq_zero hdet (funext hall))
  exact edgeForm_pos _ (edgeConnected_of_pred K _ hw hpred) _ hh x hx

/-! ### `A r` -/

theorem A_succ (n : ℕ) : CartanMatrix.A (n + 2) = prependNode (CartanMatrix.A (n + 1)) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [CartanMatrix.A, of_apply, ↓reduceIte, prependNode_zero_zero]
    · have hne : (0 : Fin (n + 2)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [prependNode_zero_succ, CartanMatrix.A, of_apply, hne, ↓reduceIte, Fin.val_zero,
        Fin.val_succ]
      split_ifs <;> omega_or
  · refine Fin.cases ?_ (fun j' => ?_) j
    · have hne : i'.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero i'
      simp only [prependNode_succ_zero, CartanMatrix.A, of_apply, hne, ↓reduceIte, Fin.val_zero,
        Fin.val_succ]
      by_cases h0 : (i' : ℕ) = 0
      · simp [h0]
      · have h1 : ¬ ((i' : ℕ) + 1 + 1 = 0 ∨ 0 + 1 = (i' : ℕ) + 1) := by omega
        simp only [h0, h1, ↓reduceIte]
    · simp only [prependNode_succ_succ, CartanMatrix.A, of_apply, Fin.val_succ, Fin.succ_inj]
      split_ifs <;> omega_or

theorem A_submatrix_succ (n : ℕ) :
    (CartanMatrix.A (n + 1)).submatrix Fin.succ Fin.succ = CartanMatrix.A n := by
  ext i j
  simp only [submatrix_apply, CartanMatrix.A, of_apply, Fin.val_succ, Fin.succ_inj]
  split_ifs <;> omega_or

/-- **The determinant of the Cartan matrix of `A r` is `r + 1`.** -/
theorem A_det : ∀ r : ℕ, (CartanMatrix.A r).det = (r : ℤ) + 1
  | 0 => by simp
  | 1 => by decide
  | (n + 2) => by
    rw [A_succ, prependNode_det, A_submatrix_succ, A_det (n + 1), A_det n]
    push_cast
    ring

theorem A_pred (r : ℕ) (i : Fin r) (hi : 0 < i.val) :
    ∃ j : Fin r, j.val < i.val ∧ CartanMatrix.A r i j ≠ 0 := by
  refine ⟨⟨i.val - 1, by omega⟩, by simp; omega, ?_⟩
  have h1 : i ≠ (⟨i.val - 1, by omega⟩ : Fin r) := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  have h3 : i.val + 1 = i.val - 1 ∨ i.val - 1 + 1 = i.val := Or.inr (by omega)
  simp [CartanMatrix.A, h1, h3]

/-- **The edge form of the extended diagram of `A r` is positive on every nonzero vector**, at
every rank `r ≥ 1`: the comarks are `1` and the extended node joins the two ends. -/
theorem A_edgeForm_pos (r : ℕ) (hr : 1 ≤ r) (x : Fin r → ℝ) (hx : x ≠ 0) :
    0 < edgeForm (affAdj (CartanMatrix.A r) ((CartanMatrix.A r).mulVec (fun _ => 1)))
      (fun _ ↦ (((1 : ℤ)) : ℝ)) x := by
  refine edgeForm_pos_of_pred (CartanMatrix.A r) (fun _ => 1) ?_ ?_ (A_pred r) ?_ x hx
  · rw [A_det]
    positivity
  · intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this
  · simp only [Int.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    positivity

/-! ### `D r` -/

theorem D_succ (n : ℕ) : CartanMatrix.D (n + 4) = prependNode (CartanMatrix.D (n + 3)) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [CartanMatrix.D, of_apply, ↓reduceIte, prependNode_zero_zero]
    · have hj := j'.isLt
      have hne : (0 : Fin (n + 4)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [prependNode_zero_succ, CartanMatrix.D, of_apply, hne, ↓reduceIte, Fin.val_zero,
        Fin.val_succ]
      split_ifs <;> omega_or
  · refine Fin.cases ?_ (fun j' => ?_) j
    · have hi := i'.isLt
      have hne : i'.succ ≠ (0 : Fin (n + 4)) := Fin.succ_ne_zero i'
      simp only [prependNode_succ_zero, CartanMatrix.D, of_apply, hne, ↓reduceIte, Fin.val_zero,
        Fin.val_succ]
      split_ifs <;> omega_or
    · have hi := i'.isLt
      have hj := j'.isLt
      simp only [prependNode_succ_succ, CartanMatrix.D, of_apply, Fin.val_succ, Fin.succ_inj]
      split_ifs <;> omega_or

theorem D_submatrix_succ (n : ℕ) :
    (CartanMatrix.D (n + 3)).submatrix Fin.succ Fin.succ = CartanMatrix.D (n + 2) := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [submatrix_apply, CartanMatrix.D, of_apply, Fin.val_succ, Fin.succ_inj]
  split_ifs <;> omega_or

/-- **The determinant of the Cartan matrix of `D r` is `4` at every rank `r ≥ 2`.** -/
theorem D_det : ∀ r : ℕ, 2 ≤ r → (CartanMatrix.D r).det = 4
  | 2, _ => by decide
  | 3, _ => by decide
  | (n + 4), _ => by
    rw [D_succ, prependNode_det, D_submatrix_succ, D_det (n + 3) (by omega),
      D_det (n + 2) (by omega)]
    norm_num

theorem D_pred (r : ℕ) (hr : 3 ≤ r) (i : Fin r) (hi : 0 < i.val) :
    ∃ j : Fin r, j.val < i.val ∧ CartanMatrix.D r i j ≠ 0 := by
  have hlt := i.isLt
  by_cases hlast : i.val + 1 = r
  · refine ⟨⟨r - 3, by omega⟩, by simp; omega, ?_⟩
    have h1 : i ≠ (⟨r - 3, by omega⟩ : Fin r) := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    simp only [CartanMatrix.D, of_apply, h1, ↓reduceIte]
    split_ifs <;> omega_or
  · refine ⟨⟨i.val - 1, by omega⟩, by simp; omega, ?_⟩
    have h1 : i ≠ (⟨i.val - 1, by omega⟩ : Fin r) := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    simp only [CartanMatrix.D, of_apply, h1, ↓reduceIte]
    split_ifs <;> omega_or

/-- The vector `(2, …, 2, 1, 1)`. -/
def dTail (n : ℕ) : Fin n → ℤ := fun i => if i.val + 2 < n then 2 else 1

/-- The comarks of `D r`: `(1, 2, …, 2, 1, 1)`. -/
def dComark (r : ℕ) : Fin r → ℤ := fun i => if i.val = 0 ∨ r ≤ i.val + 2 then 1 else 2

theorem dTail_succ (n : ℕ) : dTail (n + 4) = Fin.cons 2 (dTail (n + 3)) := by
  ext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [dTail]
  · simp [dTail]

theorem dComark_succ (n : ℕ) : dComark (n + 4) = Fin.cons 1 (dTail (n + 3)) := by
  ext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [dComark]
  · simp only [dComark, dTail, Fin.val_succ, Fin.cons_succ]
    split_ifs <;> omega_or

theorem D_mulVec_dTail : ∀ n : ℕ,
    (CartanMatrix.D (n + 3)).mulVec (dTail (n + 3)) = Pi.single (0 : Fin (n + 3)) 2
  | 0 => by decide
  | (n + 1) => by
    rw [D_succ, dTail_succ n, prependNode_mulVec_cons, D_mulVec_dTail n]
    have hb : dTail (n + 3) 0 = 2 := by simp [dTail]
    ext i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [hb]
    · by_cases h : i' = 0
      · subst h
        simp
      · simp [Pi.single_apply, h]

/-- **The extended node of `D r` joins the node `1`** (`r ≥ 4`). -/
theorem D_attach (n : ℕ) :
    (CartanMatrix.D (n + 4)).mulVec (dComark (n + 4)) = Pi.single (1 : Fin (n + 4)) 1 := by
  rw [D_succ, dComark_succ n, prependNode_mulVec_cons, D_mulVec_dTail n]
  have hb : dTail (n + 3) 0 = 2 := by simp [dTail]
  ext i
  refine Fin.cases ?_ (fun i' => ?_) i
  · simp [hb]
  · by_cases h : i' = 0
    · subst h
      simp
    · have h1 : i'.succ ≠ (1 : Fin (n + 4)) := by
        intro h1
        exact h (Fin.succ_injective _ (h1.trans Fin.succ_zero_eq_one.symm))
      simp [Pi.single_apply, h, h1]

theorem sum_dTail : ∀ n : ℕ, ∑ i, dTail (n + 3) i = 2 * (n : ℤ) + 4
  | 0 => by decide
  | (n + 1) => by
    rw [dTail_succ, Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [sum_dTail n]
    push_cast
    ring

/-- `1 + Σ a` is the dual Coxeter number `2r - 2` of `D r`. -/
theorem one_add_sum_dComark (n : ℕ) :
    1 + ∑ i, dComark (n + 4) i = ((CompactSimpleRootType.typeD (n + 4)).dualCoxeter : ℤ) := by
  rw [dComark_succ, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  rw [sum_dTail n]
  simp only [CompactSimpleRootType.dualCoxeter]
  have h : 2 * (n + 4) - 2 = 2 * n + 6 := by omega
  rw [h]
  push_cast
  ring

/-- **The edge form of the extended diagram of `D r` is positive on every nonzero vector**, at
every rank `r ≥ 4`. -/
theorem D_edgeForm_pos (n : ℕ) (x : Fin (n + 4) → ℝ) (hx : x ≠ 0) :
    0 < edgeForm (affAdj (CartanMatrix.D (n + 4)) (Pi.single (1 : Fin (n + 4)) 1))
      (fun i ↦ (dComark (n + 4) i : ℝ)) x := by
  refine edgeForm_pos _
    (edgeConnected_of_pred _ _ ⟨1, by simp⟩ (D_pred (n + 4) (by omega))) _ ?_ x hx
  have h := one_add_sum_dComark n
  have hR : (1 : ℝ) + ∑ i, (dComark (n + 4) i : ℝ) =
      ((CompactSimpleRootType.typeD (n + 4)).dualCoxeter : ℝ) := by
    exact_mod_cast h
  rw [hR]
  simp only [CompactSimpleRootType.dualCoxeter]
  have : (0 : ℝ) < ((2 * (n + 4) - 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * (n + 4) - 2)
  exact this.ne'

/-! ### `E₆`, `E₇`, and the transposes of `G₂` and `F₄` -/

/-- The comarks of `E₆` (Mathlib's labelling). -/
def e6a : Fin 6 → ℤ := ![1, 2, 2, 3, 2, 1]
/-- The extended node of `E₆` joins the node `1`. -/
def e6w : Fin 6 → ℤ := ![0, 1, 0, 0, 0, 0]

theorem e6_attach : (CartanMatrix.E 6).mulVec e6a = e6w := by decide

theorem e6_dualCoxeter :
    1 + ∑ i, e6a i = (CompactSimpleRootType.typeE6.dualCoxeter : ℤ) := by decide

theorem e6_connected : EdgeConnected (affAdj (CartanMatrix.E 6) e6w) := by
  intro g hg
  have h1 : g (some 1) = g none := hg (some 1) none (by decide)
  have h3 : g (some 3) = g none := (hg (some 3) (some 1) (by decide)).trans h1
  have h2 : g (some 2) = g none := (hg (some 2) (some 3) (by decide)).trans h3
  have h0 : g (some 0) = g none := (hg (some 0) (some 2) (by decide)).trans h2
  have h4 : g (some 4) = g none := (hg (some 4) (some 3) (by decide)).trans h3
  have h5 : g (some 5) = g none := (hg (some 5) (some 4) (by decide)).trans h4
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
  intro p q
  rw [hall p, hall q]

/-- **The edge form of the extended diagram of `E₆` is positive definite.** -/
theorem e6_edgeForm_pos (x : Fin 6 → ℝ) (hx : x ≠ 0) :
    0 < edgeForm (affAdj (CartanMatrix.E 6) e6w) (fun i ↦ (e6a i : ℝ)) x :=
  edgeForm_pos _ e6_connected _ (by norm_num [e6a, Fin.sum_univ_six]) x hx

/-- The comarks of `E₇` (Mathlib's labelling). -/
def e7a : Fin 7 → ℤ := ![2, 2, 3, 4, 3, 2, 1]
/-- The extended node of `E₇` joins the node `0`. -/
def e7w : Fin 7 → ℤ := ![1, 0, 0, 0, 0, 0, 0]

theorem e7_attach : (CartanMatrix.E 7).mulVec e7a = e7w := by decide

theorem e7_dualCoxeter :
    1 + ∑ i, e7a i = (CompactSimpleRootType.typeE7.dualCoxeter : ℤ) := by decide

theorem e7_connected : EdgeConnected (affAdj (CartanMatrix.E 7) e7w) := by
  intro g hg
  have h0 : g (some 0) = g none := hg (some 0) none (by decide)
  have h2 : g (some 2) = g none := (hg (some 2) (some 0) (by decide)).trans h0
  have h3 : g (some 3) = g none := (hg (some 3) (some 2) (by decide)).trans h2
  have h1 : g (some 1) = g none := (hg (some 1) (some 3) (by decide)).trans h3
  have h4 : g (some 4) = g none := (hg (some 4) (some 3) (by decide)).trans h3
  have h5 : g (some 5) = g none := (hg (some 5) (some 4) (by decide)).trans h4
  have h6 : g (some 6) = g none := (hg (some 6) (some 5) (by decide)).trans h5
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
  intro p q
  rw [hall p, hall q]

/-- **The edge form of the extended diagram of `E₇` is positive definite.** -/
theorem e7_edgeForm_pos (x : Fin 7 → ℝ) (hx : x ≠ 0) :
    0 < edgeForm (affAdj (CartanMatrix.E 7) e7w) (fun i ↦ (e7a i : ℝ)) x :=
  edgeForm_pos _ e7_connected _ (by norm_num [e7a, Fin.sum_univ_seven]) x hx

/-- The comarks of the dual of `G₂` (the transposed Cartan matrix): the coefficients of the
highest short root. -/
def g2aDual : Fin 2 → ℤ := ![1, 2]
/-- The comarks of the dual of `F₄`. -/
def f4aDual : Fin 4 → ℤ := ![1, 2, 3, 2]

theorem g2Dual_attach : (CartanMatrix.G₂)ᵀ.mulVec g2aDual = ![0, 1] := by decide

theorem f4Dual_attach : (CartanMatrix.F₄)ᵀ.mulVec f4aDual = ![0, 0, 0, 1] := by decide

theorem g2Dual_dualCoxeter :
    1 + ∑ i, g2aDual i = (CompactSimpleRootType.typeG2.dualCoxeter : ℤ) := by decide

theorem f4Dual_dualCoxeter :
    1 + ∑ i, f4aDual i = (CompactSimpleRootType.typeF4.dualCoxeter : ℤ) := by decide

/-- **The edge form of the extended diagram of the dual of `G₂` is positive definite.** -/
theorem g2Dual_edgeForm_pos (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    0 < edgeForm (affAdj (CartanMatrix.G₂)ᵀ ((CartanMatrix.G₂)ᵀ.mulVec g2aDual))
      (fun i ↦ (g2aDual i : ℝ)) x :=
  edgeForm_pos_of_pred _ _ (by rw [Matrix.det_transpose, CartanMatrix.G₂_det]; norm_num)
    (by decide)
    (fun i hi => by
      fin_cases i
      · exact absurd hi (by decide)
      · exact ⟨0, by decide, by decide⟩)
    (by norm_num [g2aDual, Fin.sum_univ_two]) x hx

/-- **The edge form of the extended diagram of the dual of `F₄` is positive definite.** -/
theorem f4Dual_edgeForm_pos (x : Fin 4 → ℝ) (hx : x ≠ 0) :
    0 < edgeForm (affAdj (CartanMatrix.F₄)ᵀ ((CartanMatrix.F₄)ᵀ.mulVec f4aDual))
      (fun i ↦ (f4aDual i : ℝ)) x :=
  edgeForm_pos_of_pred _ _ (by rw [Matrix.det_transpose, CartanMatrix.F₄_det]; norm_num)
    (by decide)
    (fun i hi => by
      fin_cases i
      · exact absurd hi (by decide)
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩)
    (by norm_num [f4aDual, Fin.sum_univ_four]) x hx

end Aperanton.LanglandsDualBionAsymmetry
