/-
  Aperanton/E8JacobiAndCompactKilling4D.lean — Explicit 248-Dimensional `E_8` Fierz–Jacobi Closure,
    Compact (`E_{8(-248)}`) vs. Split (`E_{8(8)}`) Real Forms, Exact Killing Form `-60`,
    `LieAlgebra.IsKilling`, and Ideal Simplicity `LieAlgebra.IsSimple` (`Step B1`, `EJ1`–`EJ5`).

  Serves: `DOCS/III-E8-JACOBI-AND-COMPACT-KILLING-4D-PREREGISTRATION.md` (committed strictly prior at `8480927b1a`).

  What this module proves unconditionally (`0 sorry`, `0 custom axiom`, `0 native_decide`):
    1. `EJ1` (`octLeftInt_cayley_swap`, `octLeftInt_double_fierz`, `majR1_cyclic`, `majR2_fierz`,
       `e8Spinor_fierz_jacobi`): `Spin(7)` Cayley 4-form swap & double-product identities on `Fin 8`
       (`8^4 = 4,096` integer tuples via kernel `decide`), `SO(9)` symmetric Majorana cyclic Fierz &
       commutator-square identities on `Fin 16` via `Fin 8 × Fin 2`, and the `128`-dimensional
       `Spin(16)` half-spinor Fierz–Jacobi identity;
    2. `EJ2` (`e8Bracket_leibniz`, `instLieRingE8Compact`, `instLieAlgebraE8Compact`, `finrank_e8Compact`):
       4-sector Jacobi / Leibniz identity for `e8GenBracket α` across all `α : ℝ` — covering both
       `e8Bracket` (`α = 1`, split `E_{8(8)}`) and `e8CompactBracket` (`α = -1`, compact `E_{8(-248)}`) —
       and exact dimension `Module.finrank ℝ E8Compact = 248 = CompactSimpleRootType.typeE8.lieDim`;
    3. `EJ3` (`e8SpinorGen_trace_mul`, `e8Inner_pos_of_ne_zero`, `e8Compact_ad_skew`,
       `e8Compact_killingForm_eq_neg_sixty`, `instIsKillingE8Compact`): pure commutator-trace
       orthogonality `Tr(Σ_{ab} Σ_{cd}) = -32 (δ_{ac} δ_{bd} - δ_{ad} δ_{bc})`, positive-definite
       `ad`-invariant Euclidean inner product `e8Inner`, exact Mathlib Killing form evaluation
       `LieAlgebra.killingForm ℝ E8Compact x y = -60 * e8Inner x y` (`-2 h^∨(E_8) = -60`), and
       `LieAlgebra.IsKilling ℝ E8Compact` + `LieAlgebra.IsSemisimple ℝ E8Compact`;
    4. `EJ4` (`e8Compact_ideal_dichotomy`, `instIsSimpleLieAlgebraE8Compact`): genuine Mathlib
       `LieAlgebra.IsSimple ℝ E8Compact` via `ad_{J_{01}}^4 + ad_{J_{01}}^2` spectral separation and
       4-step `𝔰𝔬(16)` generator projection;
    5. `EJ5` (`e8Split_killingForm_indefinite`, `not_isKilling_e8Abelian248`): split `E_{8(8)}`
       indefinite Killing signature (`-60` on `𝔰𝔬(16)` vs. `+60` on `S_+`) and abelian `ℝ^{248}` refusal.

  Scope Note (Law 51):
    Classical `E_8 = 𝔰𝔬(16) ⊕ S_+` Lie structure, Fierz identity, Killing form `-60`, and ideal
    simplicity carry `W = 0`. `(UNB)` and the 4D continuum Yang–Mills mass gap are not proved here.
-/
import Aperanton.ExceptionalAndSpinMatrixGroups4D
import Mathlib.Algebra.Lie.Killing

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.hashCommand false
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Aperanton.E8JacobiAndCompactKilling4D

open Matrix Finset
open scoped BigOperators Matrix Kronecker
open Aperanton.AllCompactSimpleLieGroups
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ExceptionalAndSpinMatrixGroups4D

/-! ## Section 1 (`EJ1`): `Spin(7)` `Fin 8` Octonion Identities, `SO(9)` Majorana Fierz, & `128`D `Spin(16)` Fierz–Jacobi -/

/-- Integer Kronecker delta on `Fin 8`. -/
def kd8 (a b : Fin 8) : ℤ := if a = b then 1 else 0

/-- Integer Kronecker delta on `Fin 16`. -/
def kd16 (a b : Fin 16) : ℤ := if a = b then 1 else 0

/-- `Spin(7)` single-generator octonion contraction `∑_{u < 7} C_u(a, b) C_u(c, d)` on `Fin 8`. -/
def octQ1 (a b c d : Fin 8) : ℤ :=
  ∑ u : Fin 7, octLeftInt u a b * octLeftInt u c d

/-- `Spin(7)` distinct-pair octonion product contraction `∑_{u ≠ v} (C_u C_v)(a, b) (C_u C_v)(c, d)` on `Fin 8`. -/
def octQ2 (a b c d : Fin 8) : ℤ :=
  ∑ u : Fin 7, ∑ v : Fin 7,
    if u = v then 0 else (octLeftInt u * octLeftInt v) a b * (octLeftInt u * octLeftInt v) c d

/-- **EJ1a (`octLeftInt_cayley_swap`):** Polarized octonion norm-orthogonality / Cayley 4-form swap on `Fin 8`. -/
theorem octLeftInt_cayley_swap :
    ∀ a b c d : Fin 8,
      octQ1 a b c d + octQ1 a c b d =
        kd8 a b * kd8 c d + kd8 a c * kd8 b d - 2 * (kd8 b c * kd8 a d) := by
  decide

/-- **EJ1b (`octLeftInt_double_fierz`):** `Spin(7)` double-product contraction in terms of `octQ1` on `Fin 8`. -/
theorem octLeftInt_double_fierz :
    ∀ a b c d : Fin 8,
      octQ2 a b c d =
        -2 * octQ1 a b c d + 8 * (kd8 a c * kd8 b d) - 8 * (kd8 a d * kd8 b c) := by
  decide

/-- Index symmetries of `octQ1` on `Fin 8`. -/
theorem octQ1_symm_skew :
    ∀ a b c d : Fin 8,
      octQ1 b a c d = -octQ1 a b c d ∧
      octQ1 a b d c = -octQ1 a b c d ∧
      octQ1 c d a b = octQ1 a b c d := by
  decide

private def pauliJ2Z : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]
private def pauliX2Z : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
private def pauliZ2Z : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

private abbrev eqv82 : Fin 8 × Fin 2 ≃ Fin 16 := finProdFinEquiv

/-- Integer `9` symmetric `16 × 16` `SO(9)` Majorana Clifford matrices matching `majorana9Real`. -/
def maj9Int (p : Fin 9) : Matrix (Fin 16) (Fin 16) ℤ :=
  let M : Matrix (Fin 8 × Fin 2) (Fin 8 × Fin 2) ℤ :=
    if h : p.val < 7 then
      octLeftInt ⟨p.val, h⟩ ⊗ₖ pauliJ2Z
    else if p.val = 7 then
      (1 : Matrix (Fin 8) (Fin 8) ℤ) ⊗ₖ pauliX2Z
    else
      (1 : Matrix (Fin 8) (Fin 8) ℤ) ⊗ₖ pauliZ2Z
  Matrix.reindex eqv82 eqv82 M

/-- `SO(9)` Majorana single-generator contraction `∑_{p < 9} M_p(a, b) M_p(c, d)` on `Fin 16`. -/
def majR1 (a b c d : Fin 16) : ℤ :=
  ∑ p : Fin 9, maj9Int p a b * maj9Int p c d

/-- `SO(9)` Majorana distinct-pair product contraction `∑_{p ≠ q} (M_p M_q)(a, b) (M_p M_q)(c, d)` on `Fin 16`. -/
def majR2 (a b c d : Fin 16) : ℤ :=
  ∑ p : Fin 9, ∑ q : Fin 9,
    if p = q then 0 else (maj9Int p * maj9Int q) a b * (maj9Int p * maj9Int q) c d

noncomputable section

private lemma majorana9Real_eq_cast (p : Fin 9) :
    majorana9Real p = (maj9Int p).map Int.cast := by
  unfold majorana9Real maj9Int eqv82
  by_cases h1 : p.val < 7
  · simp only [h1, ↓reduceDIte]
    ext i j
    rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective i with ⟨⟨vi, εi⟩, rfl⟩
    rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective j with ⟨⟨vj, εj⟩, rfl⟩
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    change (((octLeftInt ⟨p.val, h1⟩).map Int.cast) ⊗ₖ !![(0 : ℝ), 1; -1, 0]) (vi, εi) (vj, εj) =
      Int.cast ((octLeftInt ⟨p.val, h1⟩ ⊗ₖ pauliJ2Z) (vi, εi) (vj, εj))
    fin_cases εi <;> fin_cases εj <;> simp [pauliJ2Z, Matrix.kroneckerMap_apply]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : p.val = 7
    · simp only [h2, ↓reduceIte]
      ext i j
      rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective i with ⟨⟨vi, εi⟩, rfl⟩
      rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective j with ⟨⟨vj, εj⟩, rfl⟩
      simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      change ((1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ !![(0 : ℝ), 1; 1, 0]) (vi, εi) (vj, εj) =
        Int.cast (((1 : Matrix (Fin 8) (Fin 8) ℤ) ⊗ₖ pauliX2Z) (vi, εi) (vj, εj))
      by_cases hv : vi = vj <;> fin_cases εi <;> fin_cases εj <;>
        simp [hv, pauliX2Z, Matrix.kroneckerMap_apply, Matrix.one_apply]
    · simp only [h2, ↓reduceIte]
      ext i j
      rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective i with ⟨⟨vi, εi⟩, rfl⟩
      rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective j with ⟨⟨vj, εj⟩, rfl⟩
      simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      change ((1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ !![(1 : ℝ), 0; 0, -1]) (vi, εi) (vj, εj) =
        Int.cast (((1 : Matrix (Fin 8) (Fin 8) ℤ) ⊗ₖ pauliZ2Z) (vi, εi) (vj, εj))
      by_cases hv : vi = vj <;> fin_cases εi <;> fin_cases εj <;>
        simp [hv, pauliZ2Z, Matrix.kroneckerMap_apply, Matrix.one_apply]

private lemma clifford16WeylG_eq_kronecker (μ : Fin 16) :
    clifford16WeylG μ =
      if h : μ.val < 7 then
        ((octLeftInt ⟨μ.val, h⟩).map Int.cast) ⊗ₖ (1 : Matrix (Fin 16) (Fin 16) ℝ)
      else
        (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ ((maj9Int ⟨μ.val - 7, by omega⟩).map Int.cast) := by
  by_cases h : μ.val < 7
  · unfold clifford16WeylG
    simp only [h, ↓reduceDIte]
    rfl
  · unfold clifford16WeylG
    simp only [h, ↓reduceDIte, majorana9Real_eq_cast]

private lemma sum_fin9_split {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    (∑ p : Fin 9, f p) = (∑ u : Fin 7, f ⟨u.val, by omega⟩) + f ⟨7, by decide⟩ + f ⟨8, by decide⟩ := by
  have h9 : (∑ p : Fin 9, f p) = ∑ k ∈ Finset.range 9, if hk : k < 9 then f ⟨k, hk⟩ else 0 := by
    refine Finset.sum_bij (fun (p : Fin 9) _ ↦ p.val) (fun p _ ↦ Finset.mem_range.mpr p.isLt)
      (fun a _ b _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
      (fun p _ ↦ by simp [p.isLt])
  have h7 : (∑ u : Fin 7, f ⟨u.val, by omega⟩) =
      ∑ k ∈ Finset.range 7, if hk : k < 9 then f ⟨k, hk⟩ else 0 := by
    refine Finset.sum_bij (fun (u : Fin 7) _ ↦ u.val) (fun u _ ↦ Finset.mem_range.mpr u.isLt)
      (fun a _ b _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
      (fun u _ ↦ by split_ifs <;> first | rfl | omega)
  have hsp1 := Finset.sum_range_succ (fun k ↦ if hk : k < 9 then f ⟨k, hk⟩ else 0) 8
  have hsp2 := Finset.sum_range_succ (fun k ↦ if hk : k < 9 then f ⟨k, hk⟩ else 0) 7
  rw [h9, hsp1, hsp2, ← h7]
  simp

private lemma sum_fin16_split7_9 {M : Type*} [AddCommMonoid M] (f : Fin 16 → M) :
    (∑ μ : Fin 16, f μ) =
      (∑ u : Fin 7, f ⟨u.val, by omega⟩) + (∑ p : Fin 9, f ⟨p.val + 7, by omega⟩) := by
  have h16 : (∑ μ : Fin 16, f μ) = ∑ k ∈ Finset.range 16, if hk : k < 16 then f ⟨k, hk⟩ else 0 := by
    refine Finset.sum_bij (fun (μ : Fin 16) _ ↦ μ.val) (fun μ _ ↦ Finset.mem_range.mpr μ.isLt)
      (fun a _ b _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
      (fun μ _ ↦ by simp [μ.isLt])
  have h7 : (∑ u : Fin 7, f ⟨u.val, by omega⟩) =
      ∑ k ∈ Finset.range 7, if hk : k < 16 then f ⟨k, hk⟩ else 0 := by
    refine Finset.sum_bij (fun (u : Fin 7) _ ↦ u.val) (fun u _ ↦ Finset.mem_range.mpr u.isLt)
      (fun a _ b _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
      (fun u _ ↦ by split_ifs <;> first | rfl | omega)
  have h9 : (∑ p : Fin 9, f ⟨p.val + 7, by omega⟩) =
      ∑ j ∈ Finset.range 9, if hk : 7 + j < 16 then f ⟨7 + j, hk⟩ else 0 := by
    refine Finset.sum_bij (fun (p : Fin 9) _ ↦ p.val) (fun p _ ↦ Finset.mem_range.mpr p.isLt)
      (fun a _ b _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
      (fun p _ ↦ by
        have hp : 7 + p.val < 16 := by omega
        simp only [hp, ↓reduceDIte]
        exact congr_arg f (Fin.ext (by dsimp; omega)))
  rw [h16, h7, h9]
  exact Finset.sum_range_add (fun k ↦ if hk : k < 16 then f ⟨k, hk⟩ else 0) 7 9

private lemma kd16_finProd (x y : Fin 8 × Fin 2) :
    kd16 (eqv82 x) (eqv82 y) = kd8 x.1 y.1 * (if x.2 = y.2 then 1 else 0) := by
  simp only [kd16, kd8, Equiv.apply_eq_iff_eq, Prod.ext_iff]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2]

private lemma maj9Int_finProd_lt7 (u : Fin 7) (x y : Fin 8 × Fin 2) :
    maj9Int ⟨u.val, by omega⟩ (eqv82 x) (eqv82 y) =
      octLeftInt u x.1 y.1 * pauliJ2Z x.2 y.2 := by
  unfold maj9Int
  simp [u.isLt, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

private lemma maj9Int_finProd_7 (x y : Fin 8 × Fin 2) :
    maj9Int ⟨7, by decide⟩ (eqv82 x) (eqv82 y) =
      kd8 x.1 y.1 * pauliX2Z x.2 y.2 := by
  unfold maj9Int
  have hnot : ¬ ((⟨7, by decide⟩ : Fin 9).val < 7) := by decide
  have heq : (⟨7, by decide⟩ : Fin 9).val = 7 := rfl
  simp only [hnot, heq, ↓reduceDIte, ↓reduceIte, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, kd8]

private lemma maj9Int_finProd_8 (x y : Fin 8 × Fin 2) :
    maj9Int ⟨8, by decide⟩ (eqv82 x) (eqv82 y) =
      kd8 x.1 y.1 * pauliZ2Z x.2 y.2 := by
  unfold maj9Int
  have hnot : ¬ ((⟨8, by decide⟩ : Fin 9).val < 7) := by decide
  have hne : ¬ ((⟨8, by decide⟩ : Fin 9).val = 7) := by decide
  simp only [hnot, hne, ↓reduceDIte, ↓reduceIte, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, kd8]

private lemma majR1_finProd (a b c d : Fin 8 × Fin 2) :
    majR1 (eqv82 a) (eqv82 b) (eqv82 c) (eqv82 d) =
      octQ1 a.1 b.1 c.1 d.1 * (pauliJ2Z a.2 b.2 * pauliJ2Z c.2 d.2) +
        kd8 a.1 b.1 * kd8 c.1 d.1 *
          (pauliX2Z a.2 b.2 * pauliX2Z c.2 d.2 + pauliZ2Z a.2 b.2 * pauliZ2Z c.2 d.2) := by
  unfold majR1
  rw [sum_fin9_split]
  simp only [maj9Int_finProd_lt7, maj9Int_finProd_7, maj9Int_finProd_8]
  have hs : (∑ u : Fin 7,
      (octLeftInt u a.1 b.1 * pauliJ2Z a.2 b.2) * (octLeftInt u c.1 d.1 * pauliJ2Z c.2 d.2)) =
      octQ1 a.1 b.1 c.1 d.1 * (pauliJ2Z a.2 b.2 * pauliJ2Z c.2 d.2) := by
    unfold octQ1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hs]
  ring

/-- Symmetry of `majR1` in each index pair (`(maj9Int p)ᵀ = maj9Int p`). -/
theorem majR1_symm (a b c d : Fin 16) :
    majR1 b a c d = majR1 a b c d ∧ majR1 a b d c = majR1 a b c d := by
  rcases eqv82.surjective a with ⟨⟨va, εa⟩, rfl⟩
  rcases eqv82.surjective b with ⟨⟨vb, εb⟩, rfl⟩
  rcases eqv82.surjective c with ⟨⟨vc, εc⟩, rfl⟩
  rcases eqv82.surjective d with ⟨⟨vd, εd⟩, rfl⟩
  simp only [majR1_finProd]
  have hsk1 := (octQ1_symm_skew va vb vc vd).1
  have hsk2 := (octQ1_symm_skew va vb vc vd).2.1
  have hkba : kd8 vb va = kd8 va vb := by simp [kd8, eq_comm]
  have hkdc : kd8 vd vc = kd8 vc vd := by simp [kd8, eq_comm]
  rw [hsk1, hsk2, hkba, hkdc]
  fin_cases εa <;> fin_cases εb <;> fin_cases εc <;> fin_cases εd <;>
    simp [pauliJ2Z, pauliX2Z, pauliZ2Z]

/-- **EJ1c (`majR1_cyclic`):** `SO(9)` `16 × 16` Majorana cyclic Fierz identity. -/
theorem majR1_cyclic (a b c d : Fin 16) :
    majR1 a b c d + majR1 a c b d + majR1 a d b c =
      kd16 a b * kd16 c d + kd16 a c * kd16 b d + kd16 a d * kd16 b c := by
  rcases eqv82.surjective a with ⟨⟨va, εa⟩, rfl⟩
  rcases eqv82.surjective b with ⟨⟨vb, εb⟩, rfl⟩
  rcases eqv82.surjective c with ⟨⟨vc, εc⟩, rfl⟩
  rcases eqv82.surjective d with ⟨⟨vd, εd⟩, rfl⟩
  simp only [majR1_finProd, kd16_finProd]
  have hc1 := octLeftInt_cayley_swap va vb vc vd
  have hc2 := octLeftInt_cayley_swap va vb vd vc
  have hc3 := octLeftInt_cayley_swap va vc vd vb
  have hs1 := (octQ1_symm_skew va vb vc vd).2.1
  have hs2 := (octQ1_symm_skew va vd vb vc).2.1
  have hs3 := (octQ1_symm_skew va vc vb vd).2.1
  have hk_cb : kd8 vc vb = kd8 vb vc := by simp [kd8, eq_comm]
  have hk_db : kd8 vd vb = kd8 vb vd := by simp [kd8, eq_comm]
  have hk_dc : kd8 vd vc = kd8 vc vd := by simp [kd8, eq_comm]
  rw [hk_dc] at hc2
  rw [hk_cb, hk_db] at hc3
  fin_cases εa <;> fin_cases εb <;> fin_cases εc <;> fin_cases εd <;>
    (simp only [Fin.zero_eta, Fin.mk_one, pauliJ2Z, pauliX2Z, pauliZ2Z, Matrix.of_apply,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
       show ¬ ((0 : Fin 2) = 1) by decide, show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte] ;
     try ring_nf at hc1 hc2 hc3 hs1 hs2 hs3 ⊢ ;
     try linarith)

private lemma maj9Int_mul_finProd (p q : Fin 9) (x y : Fin 8 × Fin 2) :
    (maj9Int p * maj9Int q) (eqv82 x) (eqv82 y) =
      (((maj9Int p).submatrix eqv82 eqv82 : Matrix (Fin 8 × Fin 2) (Fin 8 × Fin 2) ℤ) *
       ((maj9Int q).submatrix eqv82 eqv82 : Matrix (Fin 8 × Fin 2) (Fin 8 × Fin 2) ℤ)) x y := by
  have h := Matrix.submatrix_mul (maj9Int p) (maj9Int q) eqv82 eqv82 eqv82 eqv82.bijective
  exact congr_fun (congr_fun h x) y

private lemma maj9Int_submatrix (p : Fin 9) :
    (maj9Int p).submatrix eqv82 eqv82 =
      if h : p.val < 7 then octLeftInt ⟨p.val, h⟩ ⊗ₖ pauliJ2Z
      else if p.val = 7 then (1 : Matrix (Fin 8) (Fin 8) ℤ) ⊗ₖ pauliX2Z
      else (1 : Matrix (Fin 8) (Fin 8) ℤ) ⊗ₖ pauliZ2Z := by
  ext x y
  unfold maj9Int
  simp [Matrix.reindex_apply]

/-- **EJ1d (`majR2_fierz`):** `SO(9)` commutator-square contraction in terms of `majR1` and Kronecker deltas. -/
theorem majR2_fierz (a b c d : Fin 16) :
    majR2 a b c d =
      2 * majR1 a c b d - 2 * majR1 a d b c +
        6 * (kd16 a c * kd16 b d) - 6 * (kd16 a d * kd16 b c) := by
  rcases eqv82.surjective a with ⟨⟨va, εa⟩, rfl⟩
  rcases eqv82.surjective b with ⟨⟨vb, εb⟩, rfl⟩
  rcases eqv82.surjective c with ⟨⟨vc, εc⟩, rfl⟩
  rcases eqv82.surjective d with ⟨⟨vd, εd⟩, rfl⟩
  simp only [majR1_finProd, kd16_finProd]
  unfold majR2
  simp_rw [maj9Int_mul_finProd, maj9Int_submatrix]
  rw [sum_fin9_split]
  simp_rw [sum_fin9_split]
  simp only [Fin.ext_iff]
  have hlt7 : ∀ u : Fin 7, u.val < 7 := fun u ↦ u.isLt
  have hnot7 : ¬ ((⟨7, by decide⟩ : Fin 9).val < 7) := by decide
  have hnot8 : ¬ ((⟨8, by decide⟩ : Fin 9).val < 7) := by decide
  have heq7 : (⟨7, by decide⟩ : Fin 9).val = 7 := rfl
  have hne87 : ¬ ((⟨8, by decide⟩ : Fin 9).val = 7) := by decide
  have hne78 : ¬ ((⟨7, by decide⟩ : Fin 9).val = 8) := by decide
  have heq8 : (⟨8, by decide⟩ : Fin 9).val = 8 := rfl
  simp only [hlt7, hnot7, hnot8, heq7, hne87, hne78, heq8, ↓reduceDIte, ↓reduceIte]
  have hne_u7 : ∀ u : Fin 7, ¬ (u.val = 7) := fun u ↦ by omega
  have hne_u8 : ∀ u : Fin 7, ¬ (u.val = 8) := fun u ↦ by omega
  have hne_7u : ∀ u : Fin 7, ¬ (7 = u.val) := fun u ↦ by omega
  have hne_8u : ∀ u : Fin 7, ¬ (8 = u.val) := fun u ↦ by omega
  simp only [hne_u7, hne_u8, hne_7u, hne_8u, show ¬ (7 = 8) by decide,
    show ¬ (8 = 7) by decide, ↓reduceIte]
  simp_rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hJJ : pauliJ2Z * pauliJ2Z = -(1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hJX_XJ : pauliX2Z * pauliJ2Z = -(pauliJ2Z * pauliX2Z) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hJZ_ZJ : pauliZ2Z * pauliJ2Z = -(pauliJ2Z * pauliZ2Z) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hZX_XZ : pauliZ2Z * pauliX2Z = -(pauliX2Z * pauliZ2Z) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  simp_rw [hJJ, hJX_XJ, hJZ_ZJ, hZX_XZ, Matrix.kroneckerMap_apply]
  have hblk_uu : (∑ u : Fin 7, ∑ v : Fin 7,
      if u.val = v.val then (0 : ℤ)
      else (octLeftInt u * octLeftInt v) va vb * (-(1 : Matrix (Fin 2) (Fin 2) ℤ)) εa εb *
           ((octLeftInt u * octLeftInt v) vc vd * (-(1 : Matrix (Fin 2) (Fin 2) ℤ)) εc εd)) =
      octQ2 va vb vc vd * ((-(1 : Matrix (Fin 2) (Fin 2) ℤ)) εa εb *
        (-(1 : Matrix (Fin 2) (Fin 2) ℤ)) εc εd) := by
    unfold octQ2
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Fin.ext_iff]
    split_ifs <;> ring
  have hblk_uX : ∀ (M2 : Matrix (Fin 2) (Fin 2) ℤ),
      (∑ u : Fin 7,
        (octLeftInt u va vb * M2 εa εb) * (octLeftInt u vc vd * M2 εc εd)) =
      octQ1 va vb vc vd * (M2 εa εb * M2 εc εd) := fun M2 ↦ by
    unfold octQ1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  have hneg_sq : ∀ (M2 : Matrix (Fin 2) (Fin 2) ℤ),
      (∑ u : Fin 7, (octLeftInt u va vb * (-M2 εa εb)) * (octLeftInt u vc vd * (-M2 εc εd))) =
      octQ1 va vb vc vd * (M2 εa εb * M2 εc εd) := fun M2 ↦ by
    unfold octQ1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hblk_uu]
  simp only [Matrix.neg_apply]
  rw [hblk_uX (pauliJ2Z * pauliX2Z), hblk_uX (pauliJ2Z * pauliZ2Z),
      hneg_sq (pauliJ2Z * pauliX2Z), hneg_sq (pauliJ2Z * pauliZ2Z)]
  have h1one : ∀ i j : Fin 8, (1 : Matrix (Fin 8) (Fin 8) ℤ) i j = kd8 i j := fun i j ↦ by
    simp [Matrix.one_apply, kd8]
  simp only [h1one]
  rw [octLeftInt_double_fierz va vb vc vd]
  have hc1 := octLeftInt_cayley_swap va vb vc vd
  have hc2 := octLeftInt_cayley_swap va vb vd vc
  have hc3 := octLeftInt_cayley_swap va vc vd vb
  have hs1 := (octQ1_symm_skew va vb vc vd).2.1
  have hs2 := (octQ1_symm_skew va vd vb vc).2.1
  have hs3 := (octQ1_symm_skew va vc vb vd).2.1
  have hk_cb : kd8 vc vb = kd8 vb vc := by simp [kd8, eq_comm]
  have hk_db : kd8 vd vb = kd8 vb vd := by simp [kd8, eq_comm]
  have hk_dc : kd8 vd vc = kd8 vc vd := by simp [kd8, eq_comm]
  have hJX : pauliJ2Z * pauliX2Z = !![1, 0; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hJZ : pauliJ2Z * pauliZ2Z = !![0, -1; -1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hXZ : pauliX2Z * pauliZ2Z = !![0, -1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [hk_dc] at hc2
  rw [hk_cb, hk_db] at hc3
  rw [hJX, hJZ, hXZ]
  fin_cases εa <;> fin_cases εb <;> fin_cases εc <;> fin_cases εd <;>
    (simp only [id_eq, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
       pauliJ2Z, pauliX2Z, pauliZ2Z, Matrix.neg_apply,
       Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.head_cons, show ¬ ((0 : Fin 2) = 1) by decide, show ¬ ((1 : Fin 2) = 0) by decide,
       show ¬ ((0 : ℕ) = 1) by decide, show ¬ ((1 : ℕ) = 0) by decide,
       ↓reduceIte] ;
     try ring_nf at hc1 hc2 hc3 hs1 hs2 hs3 ⊢ ;
     try linarith)

/-- Four-index `Spin(16)` half-spinor contraction `∑_{μ, ν} Σ_{μν}(a, b) Σ_{μν}(c, d)`. -/
def e8T4 (a b c d : Fin 8 × Fin 16) : ℝ :=
  ∑ μ : Fin 16, ∑ ν : Fin 16, e8SpinorGen μ ν a b * e8SpinorGen μ ν c d

private lemma e8SpinorGen_diag (μ : Fin 16) : e8SpinorGen μ μ = 0 := by
  unfold e8SpinorGen; simp

private lemma e8SpinorGen_swap (μ ν : Fin 16) : e8SpinorGen ν μ = -e8SpinorGen μ ν := by
  unfold e8SpinorGen; ext i j; simp; ring

private lemma e8SpinorGen_transpose (μ ν : Fin 16) : (e8SpinorGen μ ν)ᵀ = -e8SpinorGen μ ν := by
  unfold e8SpinorGen
  rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose]
  ext i j; simp; ring

private lemma e8SpinorGen_eq_half_of_ne {μ ν : Fin 16} (h : μ ≠ ν) :
    e8SpinorGen μ ν = (1 / 2 : ℝ) • (clifford16WeylG μ * (clifford16WeylG ν)ᵀ) := by
  have hanti := (clifford16WeylG_anticomm μ ν).1
  simp only [h, ↓reduceIte, zero_smul] at hanti
  have hneg : clifford16WeylG ν * (clifford16WeylG μ)ᵀ =
      -(clifford16WeylG μ * (clifford16WeylG ν)ᵀ) := eq_neg_of_add_eq_zero_right hanti
  unfold e8SpinorGen
  rw [hneg]
  ext i j; simp; ring

private lemma octLeftInt_transpose_eq_neg : ∀ u : Fin 7, (octLeftInt u)ᵀ = -octLeftInt u := by
  decide

private lemma maj9Int_transpose_eq_self (p : Fin 9) : (maj9Int p)ᵀ = maj9Int p := by
  ext i j
  rcases eqv82.surjective i with ⟨⟨vi, εi⟩, rfl⟩
  rcases eqv82.surjective j with ⟨⟨vj, εj⟩, rfl⟩
  unfold maj9Int
  by_cases h1 : p.val < 7
  · simp only [h1, ↓reduceDIte, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
    have hsk : octLeftInt ⟨p.val, h1⟩ vj vi = -octLeftInt ⟨p.val, h1⟩ vi vj := by
      have ht := congr_fun (congr_fun (octLeftInt_transpose_eq_neg ⟨p.val, h1⟩) vi) vj
      simpa using ht
    rw [hsk]
    fin_cases εi <;> fin_cases εj <;> simp [pauliJ2Z]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : p.val = 7 <;>
      (simp only [h2, ↓reduceIte, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
         Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm] ;
       fin_cases εi <;> fin_cases εj <;> simp [pauliX2Z, pauliZ2Z])

private lemma four_mul_e8T4_eq (a b c d : Fin 8 × Fin 16) :
    4 * e8T4 a b c d =
      (octQ2 a.1 b.1 c.1 d.1 : ℝ) * (kd16 a.2 b.2 : ℝ) * (kd16 c.2 d.2 : ℝ) +
      2 * (octQ1 a.1 b.1 c.1 d.1 : ℝ) * (majR1 a.2 b.2 c.2 d.2 : ℝ) +
      (kd8 a.1 b.1 : ℝ) * (kd8 c.1 d.1 : ℝ) * (majR2 a.2 b.2 c.2 d.2 : ℝ) := by
  unfold e8T4
  rw [Finset.mul_sum]
  have hterm : ∀ μ ν : Fin 16,
      4 * (e8SpinorGen μ ν a b * e8SpinorGen μ ν c d) =
        if μ = ν then 0
        else (clifford16WeylG μ * (clifford16WeylG ν)ᵀ) a b *
             (clifford16WeylG μ * (clifford16WeylG ν)ᵀ) c d := fun μ ν ↦ by
    by_cases h : μ = ν
    · subst h; simp [e8SpinorGen_diag]
    · simp only [h, ↓reduceIte, e8SpinorGen_eq_half_of_ne h, Matrix.smul_apply, smul_eq_mul]
      ring
  simp_rw [Finset.mul_sum, hterm]
  rw [sum_fin16_split7_9]
  simp_rw [sum_fin16_split7_9]
  have hG_lt7 : ∀ u : Fin 7, clifford16WeylG ⟨u.val, by omega⟩ =
      ((octLeftInt u).map Int.cast) ⊗ₖ (1 : Matrix (Fin 16) (Fin 16) ℝ) := fun u ↦ by
    rw [clifford16WeylG_eq_kronecker]; simp [u.isLt]
  have hG_ge7 : ∀ p : Fin 9, clifford16WeylG ⟨p.val + 7, by omega⟩ =
      (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ ((maj9Int p).map Int.cast) := fun p ↦ by
    rw [clifford16WeylG_eq_kronecker]
    have hnot : ¬ ((⟨p.val + 7, by omega⟩ : Fin 16).val < 7) := by dsimp; omega
    simp only [hnot, ↓reduceDIte]
    have hp_eq : (⟨(⟨p.val + 7, by omega⟩ : Fin 16).val - 7, by omega⟩ : Fin 9) = p :=
      Fin.ext (by dsimp; omega)
    rw [hp_eq]
  have hG_lt7_tr : ∀ u : Fin 7, (clifford16WeylG ⟨u.val, by omega⟩)ᵀ =
      (-((octLeftInt u).map Int.cast)) ⊗ₖ (1 : Matrix (Fin 16) (Fin 16) ℝ) := fun u ↦ by
    rw [hG_lt7, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
    congr 1; ext i j
    have ht := congr_fun (congr_fun (octLeftInt_transpose_eq_neg u) i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply] at ht ⊢
    exact_mod_cast ht
  have hG_ge7_tr : ∀ p : Fin 9, (clifford16WeylG ⟨p.val + 7, by omega⟩)ᵀ =
      (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ ((maj9Int p).map Int.cast) := fun p ↦ by
    rw [hG_ge7, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
    congr 1; ext i j
    have ht := congr_fun (congr_fun (maj9Int_transpose_eq_self p) i) j
    simp only [Matrix.transpose_apply, Matrix.map_apply] at ht ⊢
    exact_mod_cast ht
  have hne_up : ∀ (u : Fin 7) (p : Fin 9), (⟨u.val, by omega⟩ : Fin 16) ≠ ⟨p.val + 7, by omega⟩ :=
    fun u p h ↦ by have := Fin.ext_iff.mp h; dsimp at this; omega
  have hne_pu : ∀ (p : Fin 9) (u : Fin 7), (⟨p.val + 7, by omega⟩ : Fin 16) ≠ ⟨u.val, by omega⟩ :=
    fun p u h ↦ by have := Fin.ext_iff.mp h; dsimp at this; omega
  have heq_uu : ∀ u v : Fin 7, ((⟨u.val, by omega⟩ : Fin 16) = ⟨v.val, by omega⟩) ↔ u = v :=
    fun u v ↦ by simp [Fin.ext_iff]
  have heq_pp : ∀ p q : Fin 9, ((⟨p.val + 7, by omega⟩ : Fin 16) = ⟨q.val + 7, by omega⟩) ↔ p = q :=
    fun p q ↦ by simp [Fin.ext_iff]
  have hmap_mul8 : ∀ u v : Fin 7,
      ((octLeftInt u).map (Int.cast (R := ℝ))) * (-((octLeftInt v).map (Int.cast (R := ℝ)))) =
        -((octLeftInt u * octLeftInt v).map (Int.cast (R := ℝ))) := fun u v ↦ by
    rw [mul_neg]; congr 1; ext i j; simp [Matrix.mul_apply]
  have hmap_mul16 : ∀ p q : Fin 9,
      ((maj9Int p).map (Int.cast (R := ℝ))) * ((maj9Int q).map (Int.cast (R := ℝ))) =
        (maj9Int p * maj9Int q).map (Int.cast (R := ℝ)) := fun p q ↦ by
    ext i j; simp [Matrix.mul_apply]
  have hone8 : ∀ x y : Fin 8, (1 : Matrix (Fin 8) (Fin 8) ℝ) x y = (kd8 x y : ℝ) := fun x y ↦ by
    simp [Matrix.one_apply, kd8]
  have hone16 : ∀ x y : Fin 16, (1 : Matrix (Fin 16) (Fin 16) ℝ) x y = (kd16 x y : ℝ) := fun x y ↦ by
    simp [Matrix.one_apply, kd16]
  have hb1 : (∑ u : Fin 7, ∑ v : Fin 7,
      if (⟨u.val, by omega⟩ : Fin 16) = ⟨v.val, by omega⟩ then (0 : ℝ)
      else (clifford16WeylG ⟨u.val, by omega⟩ * (clifford16WeylG ⟨v.val, by omega⟩)ᵀ) a b *
           (clifford16WeylG ⟨u.val, by omega⟩ * (clifford16WeylG ⟨v.val, by omega⟩)ᵀ) c d) =
      (octQ2 a.1 b.1 c.1 d.1 : ℝ) * (kd16 a.2 b.2 : ℝ) * (kd16 c.2 d.2 : ℝ) := by
    unfold octQ2; push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp
    · have hne : (⟨u.val, by omega⟩ : Fin 16) ≠ ⟨v.val, by omega⟩ := fun h ↦ huv ((heq_uu u v).mp h)
      simp only [hne, huv, ↓reduceIte]
      rw [hG_lt7_tr, hG_lt7]
      simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one,
        hmap_mul8, Matrix.kroneckerMap_apply, Matrix.neg_apply, Matrix.map_apply, hone16]
      ring
  have hb2 : (∑ u : Fin 7, ∑ p : Fin 9,
      if (⟨u.val, by omega⟩ : Fin 16) = ⟨p.val + 7, by omega⟩ then (0 : ℝ)
      else (clifford16WeylG ⟨u.val, by omega⟩ * (clifford16WeylG ⟨p.val + 7, by omega⟩)ᵀ) a b *
           (clifford16WeylG ⟨u.val, by omega⟩ * (clifford16WeylG ⟨p.val + 7, by omega⟩)ᵀ) c d) =
      (octQ1 a.1 b.1 c.1 d.1 : ℝ) * (majR1 a.2 b.2 c.2 d.2 : ℝ) := by
    unfold octQ1 majR1; push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [hne_up u p, ↓reduceIte, hG_ge7_tr, hG_lt7, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.kroneckerMap_apply, Matrix.map_apply]
    ring
  have hb3 : (∑ p : Fin 9, ∑ u : Fin 7,
      if (⟨p.val + 7, by omega⟩ : Fin 16) = ⟨u.val, by omega⟩ then (0 : ℝ)
      else (clifford16WeylG ⟨p.val + 7, by omega⟩ * (clifford16WeylG ⟨u.val, by omega⟩)ᵀ) a b *
           (clifford16WeylG ⟨p.val + 7, by omega⟩ * (clifford16WeylG ⟨u.val, by omega⟩)ᵀ) c d) =
      (octQ1 a.1 b.1 c.1 d.1 : ℝ) * (majR1 a.2 b.2 c.2 d.2 : ℝ) := by
    rw [Finset.sum_comm]
    unfold octQ1 majR1; push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [hne_pu p u, ↓reduceIte, hG_lt7_tr, hG_ge7, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.kroneckerMap_apply, Matrix.neg_apply, Matrix.map_apply]
    ring
  have hb4 : (∑ p : Fin 9, ∑ q : Fin 9,
      if (⟨p.val + 7, by omega⟩ : Fin 16) = ⟨q.val + 7, by omega⟩ then (0 : ℝ)
      else (clifford16WeylG ⟨p.val + 7, by omega⟩ * (clifford16WeylG ⟨q.val + 7, by omega⟩)ᵀ) a b *
           (clifford16WeylG ⟨p.val + 7, by omega⟩ * (clifford16WeylG ⟨q.val + 7, by omega⟩)ᵀ) c d) =
      (kd8 a.1 b.1 : ℝ) * (kd8 c.1 d.1 : ℝ) * (majR2 a.2 b.2 c.2 d.2 : ℝ) := by
    unfold majR2; push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : (⟨p.val + 7, by omega⟩ : Fin 16) ≠ ⟨q.val + 7, by omega⟩ :=
        fun h ↦ hpq ((heq_pp p q).mp h)
      simp only [hne, hpq, ↓reduceIte]
      rw [hG_ge7_tr, hG_ge7]
      simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one,
        hmap_mul16, Matrix.kroneckerMap_apply, Matrix.map_apply, hone8]
      ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hb1, hb2, hb3, hb4]
  ring

private lemma e8T4_symm (a b c d : Fin 8 × Fin 16) :
    e8T4 b a c d = -e8T4 a b c d ∧ e8T4 c d a b = e8T4 a b c d := by
  constructor
  · unfold e8T4
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have hsk : e8SpinorGen μ ν b a = -e8SpinorGen μ ν a b := by
      have ht := congr_fun (congr_fun (e8SpinorGen_transpose μ ν) a) b
      simpa using ht
    rw [hsk]; ring
  · unfold e8T4
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ mul_comm _ _

/-- Pointwise 4-index `Spin(16)` Fierz–Jacobi vanishing on `Fin 8 × Fin 16`. -/
theorem e8T4_fierz_pointwise (i j k l : Fin 8 × Fin 16) :
    e8T4 j k i l + e8T4 k l i j + e8T4 l j i k = 0 := by
  have hs1 : e8T4 j k i l = e8T4 i l j k := (e8T4_symm j k i l).2.symm
  have hs2 : e8T4 k l i j = e8T4 i j k l := (e8T4_symm k l i j).2.symm
  have hs3 : e8T4 l j i k = e8T4 i k l j := (e8T4_symm l j i k).2.symm
  rw [hs1, hs2, hs3]
  suffices h4 : 4 * e8T4 i l j k + 4 * e8T4 i j k l + 4 * e8T4 i k l j = 0 by linarith
  rw [four_mul_e8T4_eq i l j k, four_mul_e8T4_eq i j k l, four_mul_e8T4_eq i k l j]
  have hQ2_1 : (octQ2 i.1 l.1 j.1 k.1 : ℝ) =
      -2 * (octQ1 i.1 l.1 j.1 k.1 : ℝ) + 8 * ((kd8 i.1 j.1 : ℝ) * (kd8 l.1 k.1 : ℝ)) -
        8 * ((kd8 i.1 k.1 : ℝ) * (kd8 l.1 j.1 : ℝ)) := by
    exact_mod_cast octLeftInt_double_fierz i.1 l.1 j.1 k.1
  have hQ2_2 : (octQ2 i.1 j.1 k.1 l.1 : ℝ) =
      -2 * (octQ1 i.1 j.1 k.1 l.1 : ℝ) + 8 * ((kd8 i.1 k.1 : ℝ) * (kd8 j.1 l.1 : ℝ)) -
        8 * ((kd8 i.1 l.1 : ℝ) * (kd8 j.1 k.1 : ℝ)) := by
    exact_mod_cast octLeftInt_double_fierz i.1 j.1 k.1 l.1
  have hQ2_3 : (octQ2 i.1 k.1 l.1 j.1 : ℝ) =
      -2 * (octQ1 i.1 k.1 l.1 j.1 : ℝ) + 8 * ((kd8 i.1 l.1 : ℝ) * (kd8 k.1 j.1 : ℝ)) -
        8 * ((kd8 i.1 j.1 : ℝ) * (kd8 k.1 l.1 : ℝ)) := by
    exact_mod_cast octLeftInt_double_fierz i.1 k.1 l.1 j.1
  have hR2_1 : (majR2 i.2 l.2 j.2 k.2 : ℝ) =
      2 * (majR1 i.2 j.2 l.2 k.2 : ℝ) - 2 * (majR1 i.2 k.2 l.2 j.2 : ℝ) +
        6 * ((kd16 i.2 j.2 : ℝ) * (kd16 l.2 k.2 : ℝ)) -
        6 * ((kd16 i.2 k.2 : ℝ) * (kd16 l.2 j.2 : ℝ)) := by
    exact_mod_cast majR2_fierz i.2 l.2 j.2 k.2
  have hR2_2 : (majR2 i.2 j.2 k.2 l.2 : ℝ) =
      2 * (majR1 i.2 k.2 j.2 l.2 : ℝ) - 2 * (majR1 i.2 l.2 j.2 k.2 : ℝ) +
        6 * ((kd16 i.2 k.2 : ℝ) * (kd16 j.2 l.2 : ℝ)) -
        6 * ((kd16 i.2 l.2 : ℝ) * (kd16 j.2 k.2 : ℝ)) := by
    exact_mod_cast majR2_fierz i.2 j.2 k.2 l.2
  have hR2_3 : (majR2 i.2 k.2 l.2 j.2 : ℝ) =
      2 * (majR1 i.2 l.2 k.2 j.2 : ℝ) - 2 * (majR1 i.2 j.2 k.2 l.2 : ℝ) +
        6 * ((kd16 i.2 l.2 : ℝ) * (kd16 k.2 j.2 : ℝ)) -
        6 * ((kd16 i.2 j.2 : ℝ) * (kd16 k.2 l.2 : ℝ)) := by
    exact_mod_cast majR2_fierz i.2 k.2 l.2 j.2
  rw [hQ2_1, hQ2_2, hQ2_3, hR2_1, hR2_2, hR2_3]
  have hm_lk : (majR1 i.2 j.2 l.2 k.2 : ℝ) = (majR1 i.2 j.2 k.2 l.2 : ℝ) := by
    exact_mod_cast (majR1_symm i.2 j.2 k.2 l.2).2
  have hm_lj : (majR1 i.2 k.2 l.2 j.2 : ℝ) = (majR1 i.2 k.2 j.2 l.2 : ℝ) := by
    exact_mod_cast (majR1_symm i.2 k.2 j.2 l.2).2
  have hm_kj : (majR1 i.2 l.2 k.2 j.2 : ℝ) = (majR1 i.2 l.2 j.2 k.2 : ℝ) := by
    exact_mod_cast (majR1_symm i.2 l.2 j.2 k.2).2
  rw [hm_lk, hm_lj, hm_kj]
  have hQ_iljk : (octQ1 i.1 l.1 j.1 k.1 : ℝ) =
      (octQ1 i.1 j.1 k.1 l.1 : ℝ) +
        (kd8 i.1 l.1 : ℝ) * (kd8 j.1 k.1 : ℝ) +
        (kd8 i.1 j.1 : ℝ) * (kd8 k.1 l.1 : ℝ) -
        2 * ((kd8 j.1 l.1 : ℝ) * (kd8 i.1 k.1 : ℝ)) := by
    have c2 : (octQ1 i.1 l.1 j.1 k.1 : ℝ) + (octQ1 i.1 j.1 l.1 k.1 : ℝ) =
        (kd8 i.1 l.1 : ℝ) * (kd8 j.1 k.1 : ℝ) + (kd8 i.1 j.1 : ℝ) * (kd8 l.1 k.1 : ℝ) -
          2 * ((kd8 l.1 j.1 : ℝ) * (kd8 i.1 k.1 : ℝ)) := by
      exact_mod_cast octLeftInt_cayley_swap i.1 l.1 j.1 k.1
    have sk_jlk : (octQ1 i.1 j.1 l.1 k.1 : ℝ) = -(octQ1 i.1 j.1 k.1 l.1 : ℝ) := by
      exact_mod_cast (octQ1_symm_skew i.1 j.1 k.1 l.1).2.1
    have hk_lk : (kd8 l.1 k.1 : ℝ) = (kd8 k.1 l.1 : ℝ) := by simp [kd8, eq_comm]
    have hk_lj : (kd8 l.1 j.1 : ℝ) = (kd8 j.1 l.1 : ℝ) := by simp [kd8, eq_comm]
    rw [hk_lk, hk_lj, sk_jlk] at c2
    linarith
  have hQ_iklj : (octQ1 i.1 k.1 l.1 j.1 : ℝ) =
      (octQ1 i.1 j.1 k.1 l.1 : ℝ) -
        (kd8 i.1 j.1 : ℝ) * (kd8 k.1 l.1 : ℝ) - (kd8 i.1 k.1 : ℝ) * (kd8 j.1 l.1 : ℝ) +
          2 * ((kd8 j.1 k.1 : ℝ) * (kd8 i.1 l.1 : ℝ)) := by
    have c1 : (octQ1 i.1 j.1 k.1 l.1 : ℝ) + (octQ1 i.1 k.1 j.1 l.1 : ℝ) =
        (kd8 i.1 j.1 : ℝ) * (kd8 k.1 l.1 : ℝ) + (kd8 i.1 k.1 : ℝ) * (kd8 j.1 l.1 : ℝ) -
          2 * ((kd8 j.1 k.1 : ℝ) * (kd8 i.1 l.1 : ℝ)) := by
      exact_mod_cast octLeftInt_cayley_swap i.1 j.1 k.1 l.1
    have sk_klj : (octQ1 i.1 k.1 l.1 j.1 : ℝ) = -(octQ1 i.1 k.1 j.1 l.1 : ℝ) := by
      exact_mod_cast (octQ1_symm_skew i.1 k.1 j.1 l.1).2.1
    linarith
  have hR_cyc : (majR1 i.2 j.2 k.2 l.2 : ℝ) + (majR1 i.2 k.2 j.2 l.2 : ℝ) +
      (majR1 i.2 l.2 j.2 k.2 : ℝ) =
      (kd16 i.2 j.2 : ℝ) * (kd16 k.2 l.2 : ℝ) + (kd16 i.2 k.2 : ℝ) * (kd16 j.2 l.2 : ℝ) +
      (kd16 i.2 l.2 : ℝ) * (kd16 j.2 k.2 : ℝ) := by
    exact_mod_cast majR1_cyclic i.2 j.2 k.2 l.2
  have hk8_lk : (kd8 l.1 k.1 : ℝ) = (kd8 k.1 l.1 : ℝ) := by simp [kd8, eq_comm]
  have hk8_lj : (kd8 l.1 j.1 : ℝ) = (kd8 j.1 l.1 : ℝ) := by simp [kd8, eq_comm]
  have hk8_kj : (kd8 k.1 j.1 : ℝ) = (kd8 j.1 k.1 : ℝ) := by simp [kd8, eq_comm]
  have hk16_lk : (kd16 l.2 k.2 : ℝ) = (kd16 k.2 l.2 : ℝ) := by simp [kd16, eq_comm]
  have hk16_lj : (kd16 l.2 j.2 : ℝ) = (kd16 j.2 l.2 : ℝ) := by simp [kd16, eq_comm]
  have hk16_kj : (kd16 k.2 j.2 : ℝ) = (kd16 j.2 k.2 : ℝ) := by simp [kd16, eq_comm]
  rw [hQ_iljk, hQ_iklj]
  simp only [hk8_lk, hk8_lj, hk8_kj, hk16_lk, hk16_lj, hk16_kj]
  linear_combination
    (2 * (octQ1 i.1 j.1 k.1 l.1 : ℝ) +
     2 * ((kd8 i.1 l.1 : ℝ) * (kd8 j.1 k.1 : ℝ)) -
     2 * ((kd8 i.1 k.1 : ℝ) * (kd8 j.1 l.1 : ℝ))) * hR_cyc

/-- **EJ1e (`e8Spinor_fierz_jacobi`):** Unconditional `128`-dimensional `Spin(16)` half-spinor Fierz–Jacobi identity. -/
theorem e8Spinor_fierz_jacobi (ψ φ χ : (Fin 8 × Fin 16) → ℝ) :
    ∑ μ : Fin 16, ∑ ν : Fin 16,
      (dotProduct ψ ((e8SpinorGen μ ν).mulVec φ) • (e8SpinorGen μ ν).mulVec χ +
       dotProduct φ ((e8SpinorGen μ ν).mulVec χ) • (e8SpinorGen μ ν).mulVec ψ +
       dotProduct χ ((e8SpinorGen μ ν).mulVec ψ) • (e8SpinorGen μ ν).mulVec φ) = 0 := by
  ext i
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  have hdp : ∀ (M : Matrix (Fin 8 × Fin 16) (Fin 8 × Fin 16) ℝ) (a b c : (Fin 8 × Fin 16) → ℝ),
      dotProduct a (M.mulVec b) * (M.mulVec c i) =
        ∑ j, ∑ k, ∑ l, (a j * b k * c l) * (M j k * M i l) := fun M a b c ↦ by
    change (∑ j, a j * ∑ k, M j k * b k) * (∑ l, M i l * c l) = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    have hl : (∑ l, (a j * ∑ k, M j k * b k) * (M i l * c l)) =
        ∑ l, ∑ k, (a j * b k * c l) * (M j k * M i l) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hl, Finset.sum_comm]
  have hexpand : ∀ μ ν : Fin 16,
      dotProduct ψ ((e8SpinorGen μ ν).mulVec φ) * ((e8SpinorGen μ ν).mulVec χ i) +
      dotProduct φ ((e8SpinorGen μ ν).mulVec χ) * ((e8SpinorGen μ ν).mulVec ψ i) +
      dotProduct χ ((e8SpinorGen μ ν).mulVec ψ) * ((e8SpinorGen μ ν).mulVec φ i) =
      ∑ j : Fin 8 × Fin 16, ∑ k : Fin 8 × Fin 16, ∑ l : Fin 8 × Fin 16,
        (ψ j * φ k * χ l) *
          (e8SpinorGen μ ν j k * e8SpinorGen μ ν i l +
           e8SpinorGen μ ν k l * e8SpinorGen μ ν i j +
           e8SpinorGen μ ν l j * e8SpinorGen μ ν i k) := fun μ ν ↦ by
    rw [hdp (e8SpinorGen μ ν) ψ φ χ, hdp (e8SpinorGen μ ν) φ χ ψ, hdp (e8SpinorGen μ ν) χ ψ φ]
    have t2 : (∑ k, ∑ l, ∑ j, (φ k * χ l * ψ j) * (e8SpinorGen μ ν k l * e8SpinorGen μ ν i j)) =
        ∑ j, ∑ k, ∑ l, (ψ j * φ k * χ l) * (e8SpinorGen μ ν k l * e8SpinorGen μ ν i j) := by
      have s1 : (∑ k, ∑ l, ∑ j, (φ k * χ l * ψ j) * (e8SpinorGen μ ν k l * e8SpinorGen μ ν i j)) =
          ∑ k, ∑ j, ∑ l, (φ k * χ l * ψ j) * (e8SpinorGen μ ν k l * e8SpinorGen μ ν i j) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      rw [s1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ by ring
    have t3 : (∑ l, ∑ j, ∑ k, (χ l * ψ j * φ k) * (e8SpinorGen μ ν l j * e8SpinorGen μ ν i k)) =
        ∑ j, ∑ k, ∑ l, (ψ j * φ k * χ l) * (e8SpinorGen μ ν l j * e8SpinorGen μ ν i k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [t2, t3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexpand]
  have hswap1 : ∀ (F : Fin 16 → Fin 8 × Fin 16 → ℝ),
      (∑ ν : Fin 16, ∑ j : Fin 8 × Fin 16, F ν j) = ∑ j : Fin 8 × Fin 16, ∑ ν : Fin 16, F ν j :=
    fun _ ↦ Finset.sum_comm
  rw [show (∑ μ : Fin 16, ∑ ν : Fin 16, ∑ j : Fin 8 × Fin 16, ∑ k : Fin 8 × Fin 16, ∑ l : Fin 8 × Fin 16,
        (ψ j * φ k * χ l) *
          (e8SpinorGen μ ν j k * e8SpinorGen μ ν i l +
           e8SpinorGen μ ν k l * e8SpinorGen μ ν i j +
           e8SpinorGen μ ν l j * e8SpinorGen μ ν i k)) =
      ∑ j : Fin 8 × Fin 16, ∑ k : Fin 8 × Fin 16, ∑ l : Fin 8 × Fin 16, ∑ μ : Fin 16, ∑ ν : Fin 16,
        (ψ j * φ k * χ l) *
          (e8SpinorGen μ ν j k * e8SpinorGen μ ν i l +
           e8SpinorGen μ ν k l * e8SpinorGen μ ν i j +
           e8SpinorGen μ ν l j * e8SpinorGen μ ν i k) by
    calc _ = ∑ μ, ∑ j, ∑ ν, ∑ k, ∑ l, _ := Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ μ, ∑ ν, ∑ k, ∑ l, _ := Finset.sum_comm
      _ = ∑ j, ∑ μ, ∑ k, ∑ ν, ∑ l, _ := Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ μ, ∑ ν, ∑ l, _ := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ μ, ∑ l, ∑ ν, _ := Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ l, ∑ μ, ∑ ν, _ := Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  have hsum_t4 : (∑ μ : Fin 16, ∑ ν : Fin 16,
      (e8SpinorGen μ ν j k * e8SpinorGen μ ν i l +
       e8SpinorGen μ ν k l * e8SpinorGen μ ν i j +
       e8SpinorGen μ ν l j * e8SpinorGen μ ν i k)) =
      e8T4 j k i l + e8T4 k l i j + e8T4 l j i k := by
    unfold e8T4
    simp_rw [Finset.sum_add_distrib]
  rw [hsum_t4, e8T4_fierz_pointwise i j k l, mul_zero]

/-! ## Section 2 (`EJ2`): Elementary `𝔰𝔬(16)` Basis, 4-Sector Jacobi Identity (`α = ±1`), `E8Compact`, & `finrank = 248` -/

/-- Elementary skew-symmetric `16 × 16` matrix `E_{ab} - E_{ba} ∈ so16Submodule`. -/
def so16Elem (a b : Fin 16) : so16Submodule :=
  ⟨Matrix.single a b (1 : ℝ) - Matrix.single b a (1 : ℝ), by
    change (Matrix.single a b (1 : ℝ) - Matrix.single b a (1 : ℝ))ᵀ =
      -(Matrix.single a b (1 : ℝ) - Matrix.single b a (1 : ℝ))
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.single]
    by_cases h1 : a = j ∧ b = i <;> by_cases h2 : b = j ∧ a = i <;>
      simp [h1, h2, and_comm, eq_comm] <;> ring⟩

@[simp]
lemma so16Elem_apply (a b i j : Fin 16) :
    (so16Elem a b).1 i j = (if i = a ∧ j = b then 1 else 0) - (if i = b ∧ j = a then 1 else 0) := by
  simp [so16Elem, Matrix.single, eq_comm]

lemma so16Elem_diag (a : Fin 16) : so16Elem a a = 0 := by
  apply Subtype.ext; ext i j; simp

lemma so16Elem_swap (a b : Fin 16) : so16Elem b a = -so16Elem a b := by
  apply Subtype.ext; ext i j; simp

private lemma so16_skew_entry (A : so16Submodule) (i j : Fin 16) : A.1 j i = -A.1 i j := by
  have h := congr_fun (congr_fun A.2 i) j
  simpa using h

private lemma so16_diag_zero (A : so16Submodule) (i : Fin 16) : A.1 i i = 0 := by
  have h := so16_skew_entry A i i; linarith

/-- Every `A ∈ so16Submodule` decomposes as `(1 / 2) ∑_{a, b} A_{ab} • so16Elem a b`. -/
lemma so16_eq_half_sum_elem (A : so16Submodule) :
    A = (1 / 2 : ℝ) • ∑ a : Fin 16, ∑ b : Fin 16, A.1 a b • so16Elem a b := by
  apply Subtype.ext
  ext i j
  simp only [Submodule.coe_smul_of_tower, Submodule.coe_sum, Matrix.smul_apply, Matrix.sum_apply,
    so16Elem_apply, smul_eq_mul]
  have hs : (∑ a : Fin 16, ∑ b : Fin 16,
      A.1 a b * ((if i = a ∧ j = b then (1 : ℝ) else 0) - (if i = b ∧ j = a then (1 : ℝ) else 0))) =
      A.1 i j - A.1 j i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ a : Fin 16, ∑ b : Fin 16, A.1 a b * (if i = a ∧ j = b then (1 : ℝ) else 0)) =
        A.1 i j := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2 : (∑ a : Fin 16, ∑ b : Fin 16, A.1 a b * (if i = b ∧ j = a then (1 : ℝ) else 0)) =
        A.1 j i := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [h1, h2]
  rw [hs, so16_skew_entry A i j]
  ring

lemma e8SpinorAct_so16Elem (a b : Fin 16) (ψ : (Fin 8 × Fin 16) → ℝ) :
    e8SpinorAct (so16Elem a b).1 ψ = (e8SpinorGen a b).mulVec ψ := by
  ext k
  unfold e8SpinorAct
  simp only [Pi.smul_apply, Finset.sum_apply, so16Elem_apply, smul_eq_mul]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ μ : Fin 16, ∑ ν : Fin 16,
      (if μ = a ∧ ν = b then (1 : ℝ) else 0) * (e8SpinorGen μ ν).mulVec ψ k) =
      (e8SpinorGen a b).mulVec ψ k := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro ν _ hν; simp [hν]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro μ _ hμ; exact Finset.sum_eq_zero fun ν _ ↦ by simp [hμ]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have h2 : (∑ μ : Fin 16, ∑ ν : Fin 16,
      (if μ = b ∧ ν = a then (1 : ℝ) else 0) * (e8SpinorGen μ ν).mulVec ψ k) =
      (e8SpinorGen b a).mulVec ψ k := by
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro ν _ hν; simp [hν]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro μ _ hμ; exact Finset.sum_eq_zero fun ν _ ↦ by simp [hμ]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [h1, h2, e8SpinorGen_swap b a, Matrix.neg_mulVec, Pi.neg_apply]
  ring

lemma so16Elem_comm (a b c d : Fin 16) :
    (so16Elem a b).1 * (so16Elem c d).1 - (so16Elem c d).1 * (so16Elem a b).1 =
      ((if b = c then (1 : ℝ) else 0) • so16Elem a d -
       (if a = c then (1 : ℝ) else 0) • so16Elem b d -
       (if b = d then (1 : ℝ) else 0) • so16Elem a c +
       (if a = d then (1 : ℝ) else 0) • so16Elem b c).1 := by
  have hmul : ∀ p q r s : Fin 16,
      Matrix.single p q (1 : ℝ) * Matrix.single r s (1 : ℝ) =
        (if q = r then (1 : ℝ) else 0) • Matrix.single p s (1 : ℝ) := fun p q r s ↦ by
    by_cases h : q = r
    · subst h; simp [Matrix.single_mul_single_same]
    · simp [h, Matrix.single_mul_single_of_ne]
  change (Matrix.single a b (1 : ℝ) - Matrix.single b a (1 : ℝ)) *
      (Matrix.single c d (1 : ℝ) - Matrix.single d c (1 : ℝ)) -
    (Matrix.single c d (1 : ℝ) - Matrix.single d c (1 : ℝ)) *
      (Matrix.single a b (1 : ℝ) - Matrix.single b a (1 : ℝ)) = _
  simp only [mul_sub, sub_mul, hmul, Submodule.coe_add, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, so16Elem]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, eq_comm (a := c),
    eq_comm (a := d)]
  split_ifs <;> ring

private lemma e8SpinorGen_comm (a b c d : Fin 16) :
    e8SpinorGen a b * e8SpinorGen c d - e8SpinorGen c d * e8SpinorGen a b =
      (if b = c then (1 : ℝ) else 0) • e8SpinorGen a d -
      (if a = c then (1 : ℝ) else 0) • e8SpinorGen b d -
      (if b = d then (1 : ℝ) else 0) • e8SpinorGen a c +
      (if a = d then (1 : ℝ) else 0) • e8SpinorGen b c :=
  (e8_128_clifford_so16_comm_and_killing60 (by decide : (0 : Fin 16) ≠ 1)).2.2.2.2.1 a b c d

/-- Bilinear `LinearMap` wrapper for `e8SpinorAct`. -/
def e8SpinorActLin : Matrix (Fin 16) (Fin 16) ℝ →ₗ[ℝ] ((Fin 8 × Fin 16) → ℝ) →ₗ[ℝ] ((Fin 8 × Fin 16) → ℝ) where
  toFun A :=
    { toFun := e8SpinorAct A
      map_add' := fun ψ φ ↦ by
        ext k; unfold e8SpinorAct
        simp only [Matrix.mulVec_add, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ν _ ↦ by ring
      map_smul' := fun r ψ ↦ by
        ext k; unfold e8SpinorAct
        simp only [Matrix.mulVec_smul, Pi.smul_apply, Finset.sum_apply, RingHom.id_apply, smul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ν _ ↦ by ring }
  map_add' A B := by
    refine LinearMap.ext fun ψ ↦ funext fun k ↦ ?_
    unfold e8SpinorAct
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Matrix.add_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ by ring
  map_smul' r A := by
    refine LinearMap.ext fun ψ ↦ funext fun k ↦ ?_
    unfold e8SpinorAct
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      Pi.smul_apply, Finset.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ by ring

@[simp]
lemma e8SpinorActLin_apply (A : Matrix (Fin 16) (Fin 16) ℝ) (ψ : (Fin 8 × Fin 16) → ℝ) :
    e8SpinorActLin A ψ = e8SpinorAct A ψ := rfl

private lemma dotProduct_mulVec_transpose {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (u v : n → ℝ) :
    dotProduct u (M.mulVec v) = dotProduct (Mᵀ.mulVec u) v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Bilinear `LinearMap` wrapper for `e8SpinorBilin`. -/
def e8SpinorBilinLin : ((Fin 8 × Fin 16) → ℝ) →ₗ[ℝ] ((Fin 8 × Fin 16) → ℝ) →ₗ[ℝ] so16Submodule where
  toFun ψ :=
    { toFun := e8SpinorBilin ψ
      map_add' := fun φ₁ φ₂ ↦ by
        apply Subtype.ext; ext μ ν; simp [e8SpinorBilin, Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun r φ ↦ by
        apply Subtype.ext; ext μ ν; simp [e8SpinorBilin, Matrix.mulVec_smul, dotProduct_smul] }
  map_add' ψ₁ ψ₂ := by
    apply LinearMap.ext; intro φ; apply Subtype.ext; ext μ ν
    change (e8SpinorBilin (ψ₁ + ψ₂) φ).1 μ ν = (e8SpinorBilin ψ₁ φ + e8SpinorBilin ψ₂ φ).1 μ ν
    simp [e8SpinorBilin, add_dotProduct]
  map_smul' r ψ := by
    apply LinearMap.ext; intro φ; apply Subtype.ext; ext μ ν
    change (e8SpinorBilin (r • ψ) φ).1 μ ν = (r • e8SpinorBilin ψ φ).1 μ ν
    simp [e8SpinorBilin, smul_dotProduct]

@[simp]
lemma e8SpinorBilinLin_apply (ψ φ : (Fin 8 × Fin 16) → ℝ) :
    e8SpinorBilinLin ψ φ = e8SpinorBilin ψ φ := rfl

lemma e8SpinorBilin_skew (ψ φ : (Fin 8 × Fin 16) → ℝ) :
    e8SpinorBilin φ ψ = -e8SpinorBilin ψ φ := by
  apply Subtype.ext; ext a b
  simp only [e8SpinorBilin, Submodule.coe_neg, Matrix.of_apply, Matrix.neg_apply]
  rw [dotProduct_mulVec_transpose (e8SpinorGen a b) φ ψ, e8SpinorGen_transpose a b,
    Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

/-- Representation homomorphism `e8SpinorAct [A, B] ψ = [e8SpinorAct A, e8SpinorAct B] ψ` (`(𝔰𝔬, 𝔰𝔬, S_+)`). -/
theorem e8SpinorAct_comm (A B : so16Submodule) (ψ : (Fin 8 × Fin 16) → ℝ) :
    e8SpinorAct (A.1 * B.1 - B.1 * A.1) ψ =
      e8SpinorAct A.1 (e8SpinorAct B.1 ψ) - e8SpinorAct B.1 (e8SpinorAct A.1 ψ) := by
  let D : so16Submodule →ₗ[ℝ] so16Submodule →ₗ[ℝ] ((Fin 8 × Fin 16) → ℝ) :=
    { toFun := fun X ↦
        { toFun := fun Y ↦
            e8SpinorActLin (X.1 * Y.1 - Y.1 * X.1) ψ -
              (e8SpinorActLin X.1 (e8SpinorActLin Y.1 ψ) -
               e8SpinorActLin Y.1 (e8SpinorActLin X.1 ψ))
          map_add' := fun Y₁ Y₂ ↦ by
            have hm : X.1 * (Y₁ + Y₂).1 - (Y₁ + Y₂).1 * X.1 =
                (X.1 * Y₁.1 - Y₁.1 * X.1) + (X.1 * Y₂.1 - Y₂.1 * X.1) := by
              simp only [Submodule.coe_add, mul_add, add_mul]; abel
            rw [hm]; simp only [Submodule.coe_add, map_add, LinearMap.add_apply]; abel
          map_smul' := fun r Y ↦ by
            ext k
            have hm : X.1 * (r • Y).1 - (r • Y).1 * X.1 = r • (X.1 * Y.1 - Y.1 * X.1) := by
              simp only [Submodule.coe_smul_of_tower, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
                smul_sub]
            rw [hm]; simp only [Submodule.coe_smul_of_tower, map_smul, LinearMap.smul_apply,
              RingHom.id_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring }
      map_add' := fun X₁ X₂ ↦ by
        ext Y k
        have hm : (X₁ + X₂).1 * Y.1 - Y.1 * (X₁ + X₂).1 =
            (X₁.1 * Y.1 - Y.1 * X₁.1) + (X₂.1 * Y.1 - Y.1 * X₂.1) := by
          simp only [Submodule.coe_add, add_mul, mul_add]; abel
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [hm]; simp only [Submodule.coe_add, map_add, LinearMap.add_apply, Pi.add_apply, Pi.sub_apply]; ring
      map_smul' := fun r X ↦ by
        ext Y k
        have hm : (r • X).1 * Y.1 - Y.1 * (r • X).1 = r • (X.1 * Y.1 - Y.1 * X.1) := by
          simp only [Submodule.coe_smul_of_tower, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            smul_sub]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [hm]; simp only [Submodule.coe_smul_of_tower, map_smul, LinearMap.smul_apply,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring }
  have helem : ∀ a b c d : Fin 16, D (so16Elem a b) (so16Elem c d) = 0 := fun a b c d ↦ by
    change e8SpinorActLin ((so16Elem a b).1 * (so16Elem c d).1 -
        (so16Elem c d).1 * (so16Elem a b).1) ψ -
      (e8SpinorActLin (so16Elem a b).1 (e8SpinorActLin (so16Elem c d).1 ψ) -
       e8SpinorActLin (so16Elem c d).1 (e8SpinorActLin (so16Elem a b).1 ψ)) = 0
    rw [so16Elem_comm a b c d]
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
      map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      e8SpinorActLin_apply, e8SpinorAct_so16Elem]
    have hc := congr_arg (fun M ↦ M.mulVec ψ) (e8SpinorGen_comm a b c d)
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec] at hc
    rw [← hc]
    simp only [Matrix.mulVec_mulVec, sub_self]
  have hzero : D A B = 0 := by
    rw [so16_eq_half_sum_elem A, so16_eq_half_sum_elem B]
    simp [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, helem]
  exact sub_eq_zero.mp hzero

/-- `𝔰𝔬(16)`-equivariance of `e8SpinorBilin` (`(𝔰𝔬, S_+, S_+)` sector). -/
theorem e8SpinorBilin_equivariant (A : so16Submodule) (ψ φ : (Fin 8 × Fin 16) → ℝ) :
    (e8SpinorBilin (e8SpinorAct A.1 ψ) φ).1 + (e8SpinorBilin ψ (e8SpinorAct A.1 φ)).1 =
      A.1 * (e8SpinorBilin ψ φ).1 - (e8SpinorBilin ψ φ).1 * A.1 := by
  let E : so16Submodule →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ :=
    { toFun := fun X ↦
        (e8SpinorBilinLin (e8SpinorActLin X.1 ψ) φ).1 +
          (e8SpinorBilinLin ψ (e8SpinorActLin X.1 φ)).1 -
          (X.1 * (e8SpinorBilin ψ φ).1 - (e8SpinorBilin ψ φ).1 * X.1)
      map_add' := fun X₁ X₂ ↦ by
        simp only [Submodule.coe_add, map_add, LinearMap.add_apply, add_mul, mul_add]; abel
      map_smul' := fun r X ↦ by
        simp only [Submodule.coe_smul_of_tower, map_smul, LinearMap.smul_apply, RingHom.id_apply,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm]; module }
  have helem : ∀ a b : Fin 16, E (so16Elem a b) = 0 := fun a b ↦ by
    ext c d
    change ((e8SpinorBilin (e8SpinorAct (so16Elem a b).1 ψ) φ).1 +
        (e8SpinorBilin ψ (e8SpinorAct (so16Elem a b).1 φ)).1 -
        ((so16Elem a b).1 * (e8SpinorBilin ψ φ).1 - (e8SpinorBilin ψ φ).1 * (so16Elem a b).1)) c d = 0
    rw [e8SpinorAct_so16Elem, e8SpinorAct_so16Elem]
    simp only [Matrix.add_apply, Matrix.sub_apply, e8SpinorBilin, Matrix.of_apply]
    have htr_dp : dotProduct ((e8SpinorGen a b).mulVec ψ) ((e8SpinorGen c d).mulVec φ) =
        -dotProduct ψ ((e8SpinorGen a b * e8SpinorGen c d).mulVec φ) := by
      rw [dotProduct_comm, dotProduct_mulVec_transpose (e8SpinorGen a b) ((e8SpinorGen c d).mulVec φ) ψ,
        e8SpinorGen_transpose a b, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_dotProduct,
        dotProduct_comm]
    have hcomb : dotProduct ((e8SpinorGen a b).mulVec ψ) ((e8SpinorGen c d).mulVec φ) +
        dotProduct ψ ((e8SpinorGen c d).mulVec ((e8SpinorGen a b).mulVec φ)) =
        -dotProduct ψ ((e8SpinorGen a b * e8SpinorGen c d -
          e8SpinorGen c d * e8SpinorGen a b).mulVec φ) := by
      rw [htr_dp, Matrix.mulVec_mulVec, Matrix.sub_mulVec, dotProduct_sub]; ring
    rw [hcomb, e8SpinorGen_comm a b c d]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    set M := Matrix.of fun μ ν : Fin 16 ↦ dotProduct ψ ((e8SpinorGen μ ν).mulVec φ)
    have hM_skew : ∀ x y : Fin 16, M y x = -M x y := fun x y ↦ by
      dsimp [M]; rw [e8SpinorGen_swap x y, Matrix.neg_mulVec, dotProduct_neg]
    have hmul1 : ((so16Elem a b).1 * M) c d =
        (if c = a then 1 else 0) * M b d - (if c = b then 1 else 0) * M a d := by
      rw [Matrix.mul_apply]
      simp_rw [so16Elem_apply, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · by_cases hca : c = a
        · subst hca
          rw [Finset.sum_eq_single b]
          · simp
          · intro x _ hxb; simp [hxb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · simp only [hca, ↓reduceIte, zero_mul]
          exact Finset.sum_eq_zero fun x _ ↦ by simp [hca]
      · by_cases hcb : c = b
        · subst hcb
          rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hxa; simp [hxa]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · simp only [hcb, ↓reduceIte, zero_mul]
          exact Finset.sum_eq_zero fun x _ ↦ by simp [hcb]
    have hmul2 : (M * (so16Elem a b).1) c d =
        (if d = b then 1 else 0) * M c a - (if d = a then 1 else 0) * M c b := by
      rw [Matrix.mul_apply]
      simp_rw [so16Elem_apply, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · by_cases hdb : d = b
        · subst hdb
          rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hxa; simp [hxa]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · simp only [hdb, ↓reduceIte, zero_mul]
          exact Finset.sum_eq_zero fun x _ ↦ by simp [hdb]
      · by_cases hda : d = a
        · subst hda
          rw [Finset.sum_eq_single b]
          · simp
          · intro x _ hxb; simp [hxb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · simp only [hda, ↓reduceIte, zero_mul]
          exact Finset.sum_eq_zero fun x _ ↦ by simp [hda]
    change -(
        (if b = c then 1 else 0) * M a d -
        (if a = c then 1 else 0) * M b d -
        (if b = d then 1 else 0) * M a c +
        (if a = d then 1 else 0) * M b c) -
      (((so16Elem a b).1 * M) c d - (M * (so16Elem a b).1) c d) = 0
    rw [hmul1, hmul2, hM_skew a c, hM_skew b c]
    simp only [eq_comm (a := c), eq_comm (a := d)]
    ring
  have hzero : E A = 0 := by
    rw [so16_eq_half_sum_elem A]
    simp [map_smul, map_sum, helem]
  exact sub_eq_zero.mp hzero

/-- Parameterized `E_8` bracket on `E8Carrier` (`α = 1` gives split `e8Bracket`; `α = -1` gives compact `E_{8(-248)}`). -/
def e8GenBracket (α : ℝ) (x y : E8Carrier) : E8Carrier :=
  (⟨(x.1.1 * y.1.1 - y.1.1 * x.1.1) + α • (e8SpinorBilin x.2 y.2).1,
      so16Submodule.add_mem
        (by
          change (x.1.1 * y.1.1 - y.1.1 * x.1.1)ᵀ = -(x.1.1 * y.1.1 - y.1.1 * x.1.1)
          have hx : x.1.1ᵀ = -x.1.1 := x.1.2
          have hy : y.1.1ᵀ = -y.1.1 := y.1.2
          rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hx, hy]
          simp only [neg_mul, mul_neg, neg_neg]; abel)
        (so16Submodule.smul_mem α (e8SpinorBilin x.2 y.2).2)⟩,
   e8SpinorAct x.1.1 y.2 - e8SpinorAct y.1.1 x.2)

/-- **EJ2a (`e8GenBracket_leibniz`):** Full 4-sector Jacobi / Leibniz identity for `e8GenBracket α` for every `α : ℝ`. -/
theorem e8GenBracket_leibniz (α : ℝ) (x y z : E8Carrier) :
    e8GenBracket α x (e8GenBracket α y z) =
      e8GenBracket α (e8GenBracket α x y) z + e8GenBracket α y (e8GenBracket α x z) := by
  rcases x with ⟨A, ψ⟩; rcases y with ⟨B, φ⟩; rcases z with ⟨C, χ⟩
  apply Prod.ext
  · apply Subtype.ext
    change (A.1 * ((B.1 * C.1 - C.1 * B.1) + α • (e8SpinorBilin φ χ).1) -
        ((B.1 * C.1 - C.1 * B.1) + α • (e8SpinorBilin φ χ).1) * A.1) +
        α • (e8SpinorBilin ψ (e8SpinorAct B.1 χ - e8SpinorAct C.1 φ)).1 =
      (((A.1 * B.1 - B.1 * A.1) + α • (e8SpinorBilin ψ φ).1) * C.1 -
        C.1 * ((A.1 * B.1 - B.1 * A.1) + α • (e8SpinorBilin ψ φ).1) +
        α • (e8SpinorBilin (e8SpinorAct A.1 φ - e8SpinorAct B.1 ψ) χ).1) +
      ((B.1 * ((A.1 * C.1 - C.1 * A.1) + α • (e8SpinorBilin ψ χ).1) -
        ((A.1 * C.1 - C.1 * A.1) + α • (e8SpinorBilin ψ χ).1) * B.1) +
        α • (e8SpinorBilin φ (e8SpinorAct A.1 χ - e8SpinorAct C.1 ψ)).1)
    have hb1 : (e8SpinorBilin ψ (e8SpinorAct B.1 χ - e8SpinorAct C.1 φ)).1 =
        (e8SpinorBilin ψ (e8SpinorAct B.1 χ)).1 - (e8SpinorBilin ψ (e8SpinorAct C.1 φ)).1 := by
      change (e8SpinorBilinLin ψ (e8SpinorAct B.1 χ - e8SpinorAct C.1 φ)).1 = _
      rw [map_sub]; rfl
    have hb2 : (e8SpinorBilin (e8SpinorAct A.1 φ - e8SpinorAct B.1 ψ) χ).1 =
        (e8SpinorBilin (e8SpinorAct A.1 φ) χ).1 - (e8SpinorBilin (e8SpinorAct B.1 ψ) χ).1 := by
      change (e8SpinorBilinLin (e8SpinorAct A.1 φ - e8SpinorAct B.1 ψ) χ).1 = _
      rw [map_sub, LinearMap.sub_apply]; rfl
    have hb3 : (e8SpinorBilin φ (e8SpinorAct A.1 χ - e8SpinorAct C.1 ψ)).1 =
        (e8SpinorBilin φ (e8SpinorAct A.1 χ)).1 - (e8SpinorBilin φ (e8SpinorAct C.1 ψ)).1 := by
      change (e8SpinorBilinLin φ (e8SpinorAct A.1 χ - e8SpinorAct C.1 ψ)).1 = _
      rw [map_sub]; rfl
    have hsk_C : (e8SpinorBilin φ (e8SpinorAct C.1 ψ)).1 =
        -(e8SpinorBilin (e8SpinorAct C.1 ψ) φ).1 :=
      congr_arg Subtype.val (e8SpinorBilin_skew _ _)
    have eqA := e8SpinorBilin_equivariant A φ χ
    have eqB := e8SpinorBilin_equivariant B ψ χ
    have eqC := e8SpinorBilin_equivariant C ψ φ
    rw [hb1, hb2, hb3, hsk_C]
    have hmat_jac : (A.1 * (B.1 * C.1 - C.1 * B.1) - (B.1 * C.1 - C.1 * B.1) * A.1) =
        ((A.1 * B.1 - B.1 * A.1) * C.1 - C.1 * (A.1 * B.1 - B.1 * A.1)) +
        (B.1 * (A.1 * C.1 - C.1 * A.1) - (A.1 * C.1 - C.1 * A.1) * B.1) := by
      noncomm_ring
    ext i j
    have hijA := congr_fun (congr_fun eqA i) j
    have hijB := congr_fun (congr_fun eqB i) j
    have hijC := congr_fun (congr_fun eqC i) j
    have hijM := congr_fun (congr_fun hmat_jac i) j
    simp only [Matrix.mul_add, Matrix.add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hijA hijB hijC hijM ⊢
    linear_combination hijM - α * hijA + α * hijB - α * hijC
  · change e8SpinorActLin A.1 (e8SpinorActLin B.1 χ - e8SpinorActLin C.1 φ) -
        e8SpinorActLin ((B.1 * C.1 - C.1 * B.1) + α • (e8SpinorBilin φ χ).1) ψ =
      (e8SpinorActLin ((A.1 * B.1 - B.1 * A.1) + α • (e8SpinorBilin ψ φ).1) χ -
        e8SpinorActLin C.1 (e8SpinorActLin A.1 φ - e8SpinorActLin B.1 ψ)) +
      (e8SpinorActLin B.1 (e8SpinorActLin A.1 χ - e8SpinorActLin C.1 ψ) -
        e8SpinorActLin ((A.1 * C.1 - C.1 * A.1) + α • (e8SpinorBilin ψ χ).1) φ)
    rw [(e8SpinorActLin A.1).map_sub, (e8SpinorActLin C.1).map_sub, (e8SpinorActLin B.1).map_sub]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, e8SpinorActLin_apply]
    rw [e8SpinorAct_comm B C ψ, e8SpinorAct_comm A B χ, e8SpinorAct_comm A C φ]
    have hfierz : e8SpinorAct (e8SpinorBilin ψ φ).1 χ +
        e8SpinorAct (e8SpinorBilin φ χ).1 ψ -
        e8SpinorAct (e8SpinorBilin ψ χ).1 φ = 0 := by
      have hsk : (e8SpinorBilin ψ χ).1 = -(e8SpinorBilin χ ψ).1 :=
        congr_arg Subtype.val (e8SpinorBilin_skew χ ψ)
      rw [hsk, show e8SpinorAct (-(e8SpinorBilin χ ψ).1) φ = -e8SpinorAct (e8SpinorBilin χ ψ).1 φ by
        change e8SpinorActLin (-(e8SpinorBilin χ ψ).1) φ = _; rw [map_neg, LinearMap.neg_apply]; rfl,
        sub_neg_eq_add]
      unfold e8SpinorAct e8SpinorBilin
      simp only [Matrix.of_apply]
      have hsum : (1 / 2 : ℝ) • ∑ μ : Fin 16, ∑ ν : Fin 16,
          dotProduct ψ ((e8SpinorGen μ ν).mulVec φ) • (e8SpinorGen μ ν).mulVec χ +
        (1 / 2 : ℝ) • ∑ μ : Fin 16, ∑ ν : Fin 16,
          dotProduct φ ((e8SpinorGen μ ν).mulVec χ) • (e8SpinorGen μ ν).mulVec ψ +
        (1 / 2 : ℝ) • ∑ μ : Fin 16, ∑ ν : Fin 16,
          dotProduct χ ((e8SpinorGen μ ν).mulVec ψ) • (e8SpinorGen μ ν).mulVec φ =
        (1 / 2 : ℝ) • ∑ μ : Fin 16, ∑ ν : Fin 16,
          (dotProduct ψ ((e8SpinorGen μ ν).mulVec φ) • (e8SpinorGen μ ν).mulVec χ +
           dotProduct φ ((e8SpinorGen μ ν).mulVec χ) • (e8SpinorGen μ ν).mulVec ψ +
           dotProduct χ ((e8SpinorGen μ ν).mulVec ψ) • (e8SpinorGen μ ν).mulVec φ) := by
        simp_rw [Finset.sum_add_distrib]
        module
      rw [hsum, e8Spinor_fierz_jacobi ψ φ χ, smul_zero]
    ext k
    have hk := congr_fun hfierz k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
    linear_combination -α * hk

/-- **EJ2b (`e8Bracket_leibniz`):** Jacobi / Leibniz identity for `ExceptionalAndSpinMatrixGroups4D.e8Bracket`. -/
theorem e8Bracket_leibniz (x y z : E8Carrier) :
    e8Bracket x (e8Bracket y z) =
      e8Bracket (e8Bracket x y) z + e8Bracket y (e8Bracket x z) := by
  have h1 : ∀ u v : E8Carrier, e8Bracket u v = e8GenBracket 1 u v := fun u v ↦ by
    apply Prod.ext
    · apply Subtype.ext; simp [e8Bracket, e8GenBracket]
    · rfl
  simpa only [← h1] using e8GenBracket_leibniz 1 x y z

/-- Dedicated wrapper type for the compact real form `E_{8(-248)}` (`α = -1`, `-e8SpinorBilin`). -/
@[ext]
structure E8Compact : Type where
  val : E8Carrier

/-- Dedicated wrapper type for the split real form `E_{8(8)}` (`α = +1`, `+e8SpinorBilin`). -/
@[ext]
structure E8Split : Type where
  val : E8Carrier

instance : Zero E8Compact := ⟨⟨0⟩⟩
instance : Add E8Compact := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg E8Compact := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub E8Compact := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ E8Compact := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℤ E8Compact := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℝ E8Compact := ⟨fun r x ↦ ⟨r • x.val⟩⟩

instance instAddCommGroupE8Compact : AddCommGroup E8Compact where
  add_assoc a b c := E8Compact.ext (add_assoc a.val b.val c.val)
  zero_add a := E8Compact.ext (zero_add a.val)
  add_zero a := E8Compact.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := E8Compact.ext (zero_smul ℕ a.val)
  nsmul_succ n a := E8Compact.ext (succ_nsmul a.val n)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := E8Compact.ext (zero_smul ℤ a.val)
  zsmul_succ' n a := E8Compact.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := E8Compact.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := E8Compact.ext (neg_add_cancel a.val)
  add_comm a b := E8Compact.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := E8Compact.ext (sub_eq_add_neg a.val b.val)

instance instModuleE8Compact : Module ℝ E8Compact where
  one_smul a := E8Compact.ext (one_smul ℝ a.val)
  mul_smul r s a := E8Compact.ext (mul_smul r s a.val)
  smul_zero r := E8Compact.ext (smul_zero r)
  smul_add r a b := E8Compact.ext (smul_add r a.val b.val)
  add_smul r s a := E8Compact.ext (add_smul r s a.val)
  zero_smul a := E8Compact.ext (zero_smul ℝ a.val)

instance : Bracket E8Compact E8Compact := ⟨fun x y ↦ ⟨e8GenBracket (-1) x.val y.val⟩⟩

@[simp] lemma e8Compact_zero_val : (0 : E8Compact).val = 0 := rfl
@[simp] lemma e8Compact_add_val (x y : E8Compact) : (x + y).val = x.val + y.val := rfl
@[simp] lemma e8Compact_neg_val (x : E8Compact) : (-x).val = -x.val := rfl
@[simp] lemma e8Compact_sub_val (x y : E8Compact) : (x - y).val = x.val - y.val := rfl
@[simp] lemma e8Compact_smul_val (r : ℝ) (x : E8Compact) : (r • x).val = r • x.val := rfl
@[simp] lemma e8Compact_lie_val (x y : E8Compact) : ⁅x, y⁆.val = e8GenBracket (-1) x.val y.val := rfl

instance instLieRingE8Compact : LieRing E8Compact where
  add_lie x y z := by
    apply E8Compact.ext; apply Prod.ext
    · apply Subtype.ext
      simp only [e8Compact_add_val, e8Compact_lie_val, e8GenBracket, Prod.fst_add, Submodule.coe_add]
      change ((x.val.1.1 + y.val.1.1) * z.val.1.1 - z.val.1.1 * (x.val.1.1 + y.val.1.1)) +
          (-1 : ℝ) • (e8SpinorBilinLin (x.val.2 + y.val.2) z.val.2).1 =
        ((x.val.1.1 * z.val.1.1 - z.val.1.1 * x.val.1.1) + (-1 : ℝ) • (e8SpinorBilinLin x.val.2 z.val.2).1) +
        ((y.val.1.1 * z.val.1.1 - z.val.1.1 * y.val.1.1) + (-1 : ℝ) • (e8SpinorBilinLin y.val.2 z.val.2).1)
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, add_mul, mul_add, smul_add]; abel
    · simp only [e8Compact_add_val, e8Compact_lie_val, e8GenBracket, Prod.snd_add]
      change e8SpinorActLin (x.val.1.1 + y.val.1.1) z.val.2 -
          e8SpinorActLin z.val.1.1 (x.val.2 + y.val.2) =
        (e8SpinorActLin x.val.1.1 z.val.2 - e8SpinorActLin z.val.1.1 x.val.2) +
        (e8SpinorActLin y.val.1.1 z.val.2 - e8SpinorActLin z.val.1.1 y.val.2)
      simp only [map_add, LinearMap.add_apply]; abel
  lie_add x y z := by
    apply E8Compact.ext; apply Prod.ext
    · apply Subtype.ext
      simp only [e8Compact_add_val, e8Compact_lie_val, e8GenBracket, Prod.fst_add, Submodule.coe_add]
      change (x.val.1.1 * (y.val.1.1 + z.val.1.1) - (y.val.1.1 + z.val.1.1) * x.val.1.1) +
          (-1 : ℝ) • (e8SpinorBilinLin x.val.2 (y.val.2 + z.val.2)).1 =
        ((x.val.1.1 * y.val.1.1 - y.val.1.1 * x.val.1.1) + (-1 : ℝ) • (e8SpinorBilinLin x.val.2 y.val.2).1) +
        ((x.val.1.1 * z.val.1.1 - z.val.1.1 * x.val.1.1) + (-1 : ℝ) • (e8SpinorBilinLin x.val.2 z.val.2).1)
      simp only [map_add, Submodule.coe_add, mul_add, add_mul, smul_add]; abel
    · simp only [e8Compact_add_val, e8Compact_lie_val, e8GenBracket, Prod.snd_add]
      change e8SpinorActLin x.val.1.1 (y.val.2 + z.val.2) -
          e8SpinorActLin (y.val.1.1 + z.val.1.1) x.val.2 =
        (e8SpinorActLin x.val.1.1 y.val.2 - e8SpinorActLin y.val.1.1 x.val.2) +
        (e8SpinorActLin x.val.1.1 z.val.2 - e8SpinorActLin z.val.1.1 x.val.2)
      simp only [map_add, LinearMap.add_apply]; abel
  lie_self x := by
    apply E8Compact.ext; apply Prod.ext
    · apply Subtype.ext
      have hb0 : e8SpinorBilin x.val.2 x.val.2 = 0 := by
        have h := e8SpinorBilin_skew x.val.2 x.val.2
        apply Subtype.ext; ext a b
        have hab := congr_fun (congr_fun (congr_arg Subtype.val h) a) b
        simp only [Submodule.coe_neg, Matrix.neg_apply] at hab; simp; linarith
      change (x.val.1.1 * x.val.1.1 - x.val.1.1 * x.val.1.1) + (-1 : ℝ) • (e8SpinorBilin x.val.2 x.val.2).1 = 0
      rw [hb0]; simp
    · change e8SpinorAct x.val.1.1 x.val.2 - e8SpinorAct x.val.1.1 x.val.2 = 0; simp
  leibniz_lie x y z := E8Compact.ext (e8GenBracket_leibniz (-1) x.val y.val z.val)

instance instLieAlgebraE8Compact : LieAlgebra ℝ E8Compact where
  lie_smul r x y := by
    apply E8Compact.ext; apply Prod.ext
    · apply Subtype.ext
      simp only [e8Compact_smul_val, e8Compact_lie_val, e8GenBracket, Prod.smul_fst, Prod.smul_snd,
        Submodule.coe_smul_of_tower]
      change (x.val.1.1 * (r • y.val.1.1) - (r • y.val.1.1) * x.val.1.1) +
          (-1 : ℝ) • (e8SpinorBilinLin x.val.2 (r • y.val.2)).1 =
        r • ((x.val.1.1 * y.val.1.1 - y.val.1.1 * x.val.1.1) + (-1 : ℝ) • (e8SpinorBilinLin x.val.2 y.val.2).1)
      simp only [map_smul, Submodule.coe_smul_of_tower, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      ext i j; simp; ring
    · simp only [e8Compact_smul_val, e8Compact_lie_val, e8GenBracket, Prod.smul_fst, Prod.smul_snd,
        Submodule.coe_smul_of_tower]
      change e8SpinorActLin x.val.1.1 (r • y.val.2) - e8SpinorActLin (r • y.val.1.1) x.val.2 =
        r • (e8SpinorActLin x.val.1.1 y.val.2 - e8SpinorActLin y.val.1.1 x.val.2)
      simp only [map_smul, LinearMap.smul_apply]
      ext k; simp; ring

instance : Zero E8Split := ⟨⟨0⟩⟩
instance : Add E8Split := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg E8Split := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub E8Split := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ E8Split := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℤ E8Split := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℝ E8Split := ⟨fun r x ↦ ⟨r • x.val⟩⟩

instance instAddCommGroupE8Split : AddCommGroup E8Split where
  add_assoc a b c := E8Split.ext (add_assoc a.val b.val c.val)
  zero_add a := E8Split.ext (zero_add a.val)
  add_zero a := E8Split.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := E8Split.ext (zero_smul ℕ a.val)
  nsmul_succ n a := E8Split.ext (succ_nsmul a.val n)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := E8Split.ext (zero_smul ℤ a.val)
  zsmul_succ' n a := E8Split.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := E8Split.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := E8Split.ext (neg_add_cancel a.val)
  add_comm a b := E8Split.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := E8Split.ext (sub_eq_add_neg a.val b.val)

instance instModuleE8Split : Module ℝ E8Split where
  one_smul a := E8Split.ext (one_smul ℝ a.val)
  mul_smul r s a := E8Split.ext (mul_smul r s a.val)
  smul_zero r := E8Split.ext (smul_zero r)
  smul_add r a b := E8Split.ext (smul_add r a.val b.val)
  add_smul r s a := E8Split.ext (add_smul r s a.val)
  zero_smul a := E8Split.ext (zero_smul ℝ a.val)

instance : Bracket E8Split E8Split := ⟨fun x y ↦ ⟨e8GenBracket 1 x.val y.val⟩⟩

@[simp] lemma e8Split_zero_val : (0 : E8Split).val = 0 := rfl
@[simp] lemma e8Split_add_val (x y : E8Split) : (x + y).val = x.val + y.val := rfl
@[simp] lemma e8Split_neg_val (x : E8Split) : (-x).val = -x.val := rfl
@[simp] lemma e8Split_sub_val (x y : E8Split) : (x - y).val = x.val - y.val := rfl
@[simp] lemma e8Split_smul_val (r : ℝ) (x : E8Split) : (r • x).val = r • x.val := rfl
@[simp] lemma e8Split_lie_val (x y : E8Split) : ⁅x, y⁆.val = e8GenBracket 1 x.val y.val := rfl

instance instLieRingE8Split : LieRing E8Split where
  add_lie x y z := by
    apply E8Split.ext; apply Prod.ext
    · apply Subtype.ext
      simp only [e8Split_add_val, e8Split_lie_val, e8GenBracket, Prod.fst_add, Submodule.coe_add]
      change ((x.val.1.1 + y.val.1.1) * z.val.1.1 - z.val.1.1 * (x.val.1.1 + y.val.1.1)) +
          (1 : ℝ) • (e8SpinorBilinLin (x.val.2 + y.val.2) z.val.2).1 =
        ((x.val.1.1 * z.val.1.1 - z.val.1.1 * x.val.1.1) + (1 : ℝ) • (e8SpinorBilinLin x.val.2 z.val.2).1) +
        ((y.val.1.1 * z.val.1.1 - z.val.1.1 * y.val.1.1) + (1 : ℝ) • (e8SpinorBilinLin y.val.2 z.val.2).1)
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, add_mul, mul_add, smul_add]; abel
    · simp only [e8Split_add_val, e8Split_lie_val, e8GenBracket, Prod.snd_add]
      change e8SpinorActLin (x.val.1.1 + y.val.1.1) z.val.2 -
          e8SpinorActLin z.val.1.1 (x.val.2 + y.val.2) =
        (e8SpinorActLin x.val.1.1 z.val.2 - e8SpinorActLin z.val.1.1 x.val.2) +
        (e8SpinorActLin y.val.1.1 z.val.2 - e8SpinorActLin z.val.1.1 y.val.2)
      simp only [map_add, LinearMap.add_apply]; abel
  lie_add x y z := by
    apply E8Split.ext; apply Prod.ext
    · apply Subtype.ext
      simp only [e8Split_add_val, e8Split_lie_val, e8GenBracket, Prod.fst_add, Submodule.coe_add]
      change (x.val.1.1 * (y.val.1.1 + z.val.1.1) - (y.val.1.1 + z.val.1.1) * x.val.1.1) +
          (1 : ℝ) • (e8SpinorBilinLin x.val.2 (y.val.2 + z.val.2)).1 =
        ((x.val.1.1 * y.val.1.1 - y.val.1.1 * x.val.1.1) + (1 : ℝ) • (e8SpinorBilinLin x.val.2 y.val.2).1) +
        ((x.val.1.1 * z.val.1.1 - z.val.1.1 * x.val.1.1) + (1 : ℝ) • (e8SpinorBilinLin x.val.2 z.val.2).1)
      simp only [map_add, Submodule.coe_add, mul_add, add_mul, smul_add]; abel
    · simp only [e8Split_add_val, e8Split_lie_val, e8GenBracket, Prod.snd_add]
      change e8SpinorActLin x.val.1.1 (y.val.2 + z.val.2) -
          e8SpinorActLin (y.val.1.1 + z.val.1.1) x.val.2 =
        (e8SpinorActLin x.val.1.1 y.val.2 - e8SpinorActLin y.val.1.1 x.val.2) +
        (e8SpinorActLin x.val.1.1 z.val.2 - e8SpinorActLin z.val.1.1 x.val.2)
      simp only [map_add, LinearMap.add_apply]; abel
  lie_self x := by
    apply E8Split.ext; apply Prod.ext
    · apply Subtype.ext
      have hb0 : e8SpinorBilin x.val.2 x.val.2 = 0 := by
        have h := e8SpinorBilin_skew x.val.2 x.val.2
        apply Subtype.ext; ext a b
        have hab := congr_fun (congr_fun (congr_arg Subtype.val h) a) b
        simp only [Submodule.coe_neg, Matrix.neg_apply] at hab; simp; linarith
      change (x.val.1.1 * x.val.1.1 - x.val.1.1 * x.val.1.1) + (1 : ℝ) • (e8SpinorBilin x.val.2 x.val.2).1 = 0
      rw [hb0]; simp
    · change e8SpinorAct x.val.1.1 x.val.2 - e8SpinorAct x.val.1.1 x.val.2 = 0; simp
  leibniz_lie x y z := E8Split.ext (e8GenBracket_leibniz 1 x.val y.val z.val)

instance instLieAlgebraE8Split : LieAlgebra ℝ E8Split where
  lie_smul r x y := by
    apply E8Split.ext; apply Prod.ext
    · apply Subtype.ext
      simp only [e8Split_smul_val, e8Split_lie_val, e8GenBracket, Prod.smul_fst, Prod.smul_snd,
        Submodule.coe_smul_of_tower]
      change (x.val.1.1 * (r • y.val.1.1) - (r • y.val.1.1) * x.val.1.1) +
          (1 : ℝ) • (e8SpinorBilinLin x.val.2 (r • y.val.2)).1 =
        r • ((x.val.1.1 * y.val.1.1 - y.val.1.1 * x.val.1.1) + (1 : ℝ) • (e8SpinorBilinLin x.val.2 y.val.2).1)
      simp only [map_smul, Submodule.coe_smul_of_tower, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      ext i j; simp; ring
    · simp only [e8Split_smul_val, e8Split_lie_val, e8GenBracket, Prod.smul_fst, Prod.smul_snd,
        Submodule.coe_smul_of_tower]
      change e8SpinorActLin x.val.1.1 (r • y.val.2) - e8SpinorActLin (r • y.val.1.1) x.val.2 =
        r • (e8SpinorActLin x.val.1.1 y.val.2 - e8SpinorActLin y.val.1.1 x.val.2)
      simp only [map_smul, LinearMap.smul_apply]
      ext k; simp; ring

/-- Strict upper-triangular index subtype `{p : Fin 16 × Fin 16 // p.1 < p.2}` (`120` elements). -/
abbrev UpperPair16 : Type := {p : Fin 16 × Fin 16 // p.1 < p.2}

private lemma card_upperPair16 : Fintype.card UpperPair16 = 120 := by
  let S_lt : Finset (Fin 16 × Fin 16) := Finset.univ.filter (fun q ↦ q.1 < q.2)
  let S_gt : Finset (Fin 16 × Fin 16) := Finset.univ.filter (fun q ↦ q.2 < q.1)
  let S_eq : Finset (Fin 16 × Fin 16) := Finset.univ.filter (fun q ↦ q.1 = q.2)
  have hpart : (Finset.univ : Finset (Fin 16 × Fin 16)) = S_lt ∪ (S_gt ∪ S_eq) := by
    ext q; simp only [S_lt, S_gt, S_eq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hdisj1 : Disjoint S_lt (S_gt ∪ S_eq) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    rw [Finset.mem_filter] at h1
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h2
    rcases h2 with ⟨_, hgt⟩ | ⟨_, heq⟩
    · exact lt_asymm h1.2 hgt
    · exact (ne_of_lt h1.2) heq
  have hdisj2 : Disjoint S_gt S_eq := by
    rw [Finset.disjoint_left]; intro q h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact (ne_of_lt h1.2) h2.2.symm
  have htot : 256 = S_lt.card + (S_gt.card + S_eq.card) := by
    have hu : (Finset.univ : Finset (Fin 16 × Fin 16)).card = 256 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [← hu, hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
  have heq_lt_gt : S_gt.card = S_lt.card :=
    Finset.card_bij (fun q _ ↦ (q.2, q.1))
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
      (fun ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h ↦ by simp at h; exact Prod.ext h.2 h.1)
      (fun ⟨p1, p2⟩ hp ↦ ⟨(p2, p1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
  have heq_diag : S_eq.card = 16 := by
    have hb : S_eq.card = (Finset.univ : Finset (Fin 16)).card :=
      Finset.card_bij (fun q _ ↦ q.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb h ↦ by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          subst h; exact Prod.ext rfl (ha'.symm.trans hb'))
        (fun a _ ↦ ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    rw [hb, Finset.card_univ, Fintype.card_fin]
  have hsub : Fintype.card UpperPair16 = S_lt.card := by
    rw [← Finset.card_univ]
    exact Finset.card_bij (fun p _ ↦ p.1)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
  omega

/-- Explicit `120`-dimensional coordinate equivalence `so16Submodule ≃ₗ[ℝ] (UpperPair16 → ℝ)`. -/
def so16CoordEquiv : so16Submodule ≃ₗ[ℝ] (UpperPair16 → ℝ) where
  toFun A p := A.1 p.1.1 p.1.2
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl
  invFun c := ∑ p : UpperPair16, c p • so16Elem p.1.1 p.1.2
  left_inv A := by
    apply Subtype.ext; ext i j
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Matrix.sum_apply, Matrix.smul_apply,
      so16Elem_apply, smul_eq_mul]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
      · have hne : ¬ (i = j ∧ j = i) := fun h ↦ (ne_of_lt hij) h.1
        simp [hne]
      · intro p _ hp
        have h1 : ¬ (i = p.1.1 ∧ j = p.1.2) := by
          rintro ⟨rfl, rfl⟩; exact hp (Subtype.ext rfl)
        have h2 : ¬ (i = p.1.2 ∧ j = p.1.1) := by
          rintro ⟨rfl, rfl⟩; exact lt_asymm hij p.2
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [so16_diag_zero A i]
      exact Finset.sum_eq_zero fun p _ ↦ by
        have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
        by_cases h1 : i = p.1.1 <;> simp [h1, hne, hne.symm]
    · rw [Finset.sum_eq_single ⟨(j, i), hji⟩]
      · have hne : ¬ (i = j ∧ j = i) := fun h ↦ (ne_of_lt hji) h.2
        simp [hne, so16_skew_entry A j i]
      · intro p _ hp
        have h1 : ¬ (i = p.1.1 ∧ j = p.1.2) := by
          rintro ⟨rfl, rfl⟩; exact lt_asymm hji p.2
        have h2 : ¬ (i = p.1.2 ∧ j = p.1.1) := by
          rintro ⟨rfl, rfl⟩; exact hp (Subtype.ext rfl)
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
  right_inv c := by
    ext q
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Matrix.sum_apply, Matrix.smul_apply,
      so16Elem_apply, smul_eq_mul]
    rw [Finset.sum_eq_single q]
    · have hne : ¬ (q.1.1 = q.1.2 ∧ q.1.2 = q.1.1) := fun h ↦ (ne_of_lt q.2) h.1
      simp [hne]
    · intro p _ hp
      have h1 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := by
        rintro ⟨h1, h2⟩; exact hp (Subtype.ext (Prod.ext h1.symm h2.symm))
      have h2 : ¬ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) := by
        rintro ⟨h1, h2⟩; exact lt_asymm q.2 (by rw [h1, h2]; exact p.2)
      simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ q) h

/-- Canonical `248`-element basis index `UpperPair16 ⊕ (Fin 8 × Fin 16)`. -/
abbrev E8BasisIdx : Type := UpperPair16 ⊕ (Fin 8 × Fin 16)

/-- Explicit `248`-dimensional coordinate equivalence `E8Compact ≃ₗ[ℝ] (E8BasisIdx → ℝ)`. -/
def e8CompactCoordEquiv : E8Compact ≃ₗ[ℝ] (E8BasisIdx → ℝ) where
  toFun x := Sum.elim (so16CoordEquiv x.val.1) x.val.2
  map_add' _ _ := by ext idx; cases idx <;> rfl
  map_smul' _ _ := by ext idx; cases idx <;> rfl
  invFun f := ⟨(so16CoordEquiv.symm (f ∘ Sum.inl), f ∘ Sum.inr)⟩
  left_inv x := by
    apply E8Compact.ext; apply Prod.ext
    · exact so16CoordEquiv.symm_apply_apply x.val.1
    · rfl
  right_inv f := by
    ext idx; cases idx with
    | inl p =>
      change so16CoordEquiv (so16CoordEquiv.symm (f ∘ Sum.inl)) p = f (Sum.inl p)
      rw [so16CoordEquiv.apply_symm_apply]; rfl
    | inr _ => rfl

/-- Explicit `248`-element `Module.Basis E8BasisIdx ℝ E8Compact`. -/
def e8CompactBasis : Module.Basis E8BasisIdx ℝ E8Compact :=
  Module.Basis.ofEquivFun e8CompactCoordEquiv

/-- Explicit `248`-dimensional coordinate equivalence `E8Split ≃ₗ[ℝ] (E8BasisIdx → ℝ)`. -/
def e8SplitCoordEquiv : E8Split ≃ₗ[ℝ] (E8BasisIdx → ℝ) where
  toFun x := Sum.elim (so16CoordEquiv x.val.1) x.val.2
  map_add' _ _ := by ext idx; cases idx <;> rfl
  map_smul' _ _ := by ext idx; cases idx <;> rfl
  invFun f := ⟨(so16CoordEquiv.symm (f ∘ Sum.inl), f ∘ Sum.inr)⟩
  left_inv x := by
    apply E8Split.ext; apply Prod.ext
    · exact so16CoordEquiv.symm_apply_apply x.val.1
    · rfl
  right_inv f := by
    ext idx; cases idx with
    | inl p =>
      change so16CoordEquiv (so16CoordEquiv.symm (f ∘ Sum.inl)) p = f (Sum.inl p)
      rw [so16CoordEquiv.apply_symm_apply]; rfl
    | inr _ => rfl

def e8SplitBasis : Module.Basis E8BasisIdx ℝ E8Split :=
  Module.Basis.ofEquivFun e8SplitCoordEquiv

instance instModuleFiniteE8Compact : Module.Finite ℝ E8Compact :=
  Module.Finite.of_basis e8CompactBasis

instance instModuleFreeE8Compact : Module.Free ℝ E8Compact :=
  Module.Free.of_basis e8CompactBasis

instance instModuleFiniteE8Split : Module.Finite ℝ E8Split :=
  Module.Finite.of_basis e8SplitBasis

instance instModuleFreeE8Split : Module.Free ℝ E8Split :=
  Module.Free.of_basis e8SplitBasis

/-- **EJ2c (`finrank_e8Compact`):** Exact `248 = 120 + 128` real Lie algebra dimension of `E8Compact`. -/
theorem finrank_e8Compact : Module.finrank ℝ E8Compact = 248 := by
  rw [Module.finrank_eq_card_basis e8CompactBasis, Fintype.card_sum, card_upperPair16,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem finrank_e8Compact_eq_lieDim :
    Module.finrank ℝ E8Compact = CompactSimpleRootType.typeE8.lieDim := by
  rw [finrank_e8Compact]; rfl

/-! ## Section 3 (`EJ3`): Trace Orthogonality, `e8Inner`, Killing Form `-60`, & `LieAlgebra.IsKilling ℝ E8Compact` -/

/-- **EJ3a (`e8SpinorGen_trace_mul`):** Exact commutator-trace orthogonality across all `a, b, c, d : Fin 16`. -/
theorem e8SpinorGen_trace_mul (a b c d : Fin 16) :
    (e8SpinorGen a b * e8SpinorGen c d).trace =
      -32 * ((if a = c ∧ b = d then (1 : ℝ) else 0) - (if a = d ∧ b = c then (1 : ℝ) else 0)) := by
  by_cases hab : a = b
  · subst hab
    by_cases hcd : a = c ∧ a = d <;> simp [e8SpinorGen_diag, hcd, and_comm]
  · by_cases hcd : c = d
    · subst hcd
      by_cases hac : a = c ∧ b = c <;> simp [e8SpinorGen_diag, hac, hab]
    · by_cases hsame1 : a = c ∧ b = d
      · rcases hsame1 with ⟨rfl, rfl⟩
        have hnot2 : ¬ (a = b ∧ b = a) := fun h ↦ hab h.1
        simp only [and_self, ↓reduceIte, hnot2]
        rw [(e8_128_clifford_so16_comm_and_killing60 hab).2.2.2.2.2.2.1]
        ring
      · by_cases hsame2 : a = d ∧ b = c
        · rcases hsame2 with ⟨rfl, rfl⟩
          simp only [hsame1, ↓reduceIte, and_self]
          rw [e8SpinorGen_swap a b, mul_neg, Matrix.trace_neg,
            (e8_128_clifford_so16_comm_and_killing60 hab).2.2.2.2.2.2.1]
          ring
        · simp only [hsame1, hsame2, ↓reduceIte, sub_self, mul_zero]
          by_cases hca : c = a
          · subst hca
            have hda : d ≠ c := Ne.symm hcd
            have hdb : d ≠ b := fun h ↦ hsame1 ⟨rfl, h.symm⟩
            have hc := e8SpinorGen_comm b d c b
            simp only [show ¬ (d = c) from hda, show ¬ (b = c) from Ne.symm hab,
              show ¬ (d = b) from hdb, ↓reduceIte, zero_smul, zero_sub, sub_self, zero_add] at hc
            have hcd_eq : e8SpinorGen c d =
                -(e8SpinorGen b d * e8SpinorGen c b - e8SpinorGen c b * e8SpinorGen b d) := by
              rw [hc, one_smul, e8SpinorGen_swap c d, neg_neg]
            rw [hcd_eq, mul_neg, Matrix.trace_neg, mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc,
              Matrix.trace_mul_comm (e8SpinorGen c b * e8SpinorGen b d) (e8SpinorGen c b),
              ← Matrix.mul_assoc, sub_self, neg_zero]
          · by_cases hcb : c = b
            · subst hcb
              have hda : d ≠ a := fun h ↦ hsame2 ⟨h.symm, rfl⟩
              have hc := e8SpinorGen_comm a d c a
              simp only [show ¬ (d = c) from Ne.symm hcd, show ¬ (a = c) from hab,
                show ¬ (d = a) from hda, ↓reduceIte, zero_smul, zero_sub, sub_self, zero_add] at hc
              have hcd_eq : e8SpinorGen c d =
                  e8SpinorGen a d * e8SpinorGen a c - e8SpinorGen a c * e8SpinorGen a d := by
                rw [e8SpinorGen_swap a c, one_smul, e8SpinorGen_swap c d, mul_neg, neg_mul] at hc
                exact neg_inj.mp (by rw [← hc]; abel)
              rw [hcd_eq, mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc,
                Matrix.trace_mul_comm (e8SpinorGen a c * e8SpinorGen a d) (e8SpinorGen a c),
                ← Matrix.mul_assoc, sub_self]
            · by_cases hda : d = a
              · subst hda
                have hc := e8SpinorGen_comm b c d b
                simp only [show ¬ (c = d) from hcd, show ¬ (b = d) from Ne.symm hab,
                  show ¬ (c = b) from hcb, ↓reduceIte, zero_smul, zero_sub, sub_self, zero_add] at hc
                have hcd_eq : e8SpinorGen c d =
                    e8SpinorGen b c * e8SpinorGen d b - e8SpinorGen d b * e8SpinorGen b c := by
                  rw [hc, one_smul]
                rw [hcd_eq, mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc,
                  Matrix.trace_mul_comm (e8SpinorGen d b * e8SpinorGen b c) (e8SpinorGen d b),
                  ← Matrix.mul_assoc, sub_self]
              · by_cases hdb : d = b
                · subst hdb
                  have hc := e8SpinorGen_comm a c a d
                  simp only [show ¬ (c = a) from hca, show ¬ (c = d) from hcd,
                    show ¬ (a = d) from hab, ↓reduceIte, zero_smul, zero_sub, sub_zero, add_zero] at hc
                  have hcd_eq : e8SpinorGen c d =
                      -(e8SpinorGen a c * e8SpinorGen a d - e8SpinorGen a d * e8SpinorGen a c) := by
                    rw [hc, one_smul, neg_neg]
                  rw [hcd_eq, mul_neg, Matrix.trace_neg, mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc,
                    Matrix.trace_mul_comm (e8SpinorGen a d * e8SpinorGen a c) (e8SpinorGen a d),
                    ← Matrix.mul_assoc, sub_self, neg_zero]
                · have hne_set : (Finset.univ \ ({a, b, c, d} : Finset (Fin 16))).Nonempty := by
                    rw [Finset.nonempty_iff_ne_empty]
                    intro hemp
                    have hcard := Finset.card_sdiff_add_card_inter Finset.univ ({a, b, c, d} : Finset (Fin 16))
                    rw [hemp, Finset.card_empty, zero_add, Finset.card_univ, Fintype.card_fin] at hcard
                    have hle4 : (Finset.univ ∩ ({a, b, c, d} : Finset (Fin 16))).card ≤ 4 := by
                      calc (Finset.univ ∩ ({a, b, c, d} : Finset (Fin 16))).card
                          ≤ ({a, b, c, d} : Finset (Fin 16)).card := Finset.card_le_card Finset.inter_subset_right
                        _ ≤ 4 := by
                          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
                          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
                          refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
                          simp
                    omega
                  obtain ⟨e, he⟩ := hne_set
                  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert,
                    Finset.mem_insert, Finset.mem_singleton] at he
                  rcases he with ⟨_, hnot_e⟩
                  push Not at hnot_e
                  rcases hnot_e with ⟨hea, heb, hec, hed⟩
                  have hcd_eq : e8SpinorGen c d =
                      e8SpinorGen c e * e8SpinorGen e d - e8SpinorGen e d * e8SpinorGen c e := by
                    have hc := e8SpinorGen_comm c e e d
                    simp only [↓reduceIte, show ¬ (c = e) from Ne.symm hec,
                      show ¬ (e = d) from hed, show ¬ (c = d) from hcd,
                      one_smul, zero_smul, sub_zero, add_zero] at hc
                    exact hc.symm
                  have hcomm_ce : e8SpinorGen a b * e8SpinorGen c e =
                      e8SpinorGen c e * e8SpinorGen a b := by
                    have hc := e8SpinorGen_comm a b c e
                    simp only [show ¬ (b = c) from Ne.symm hcb, show ¬ (a = c) from Ne.symm hca,
                      show ¬ (b = e) from Ne.symm heb, show ¬ (a = e) from Ne.symm hea,
                      ↓reduceIte, zero_smul, sub_self, add_zero] at hc
                    exact sub_eq_zero.mp hc
                  rw [hcd_eq, mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, hcomm_ce,
                    Matrix.mul_assoc,
                    Matrix.trace_mul_comm (e8SpinorGen c e) (e8SpinorGen a b * e8SpinorGen e d),
                    ← Matrix.mul_assoc, sub_self]

/-- Positive-definite Euclidean inner product on `E8Compact` (`‖A‖_{𝔰𝔬}^2 + ‖ψ‖^2`). -/
def e8Inner (x y : E8Compact) : ℝ :=
  (1 / 2 : ℝ) * (∑ μ : Fin 16, ∑ ν : Fin 16, x.val.1.1 μ ν * y.val.1.1 μ ν) +
    dotProduct x.val.2 y.val.2

lemma e8Inner_symm (x y : E8Compact) : e8Inner x y = e8Inner y x := by
  unfold e8Inner
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ mul_comm _ _
  · exact dotProduct_comm _ _

/-- Bilinear `LinearMap` wrapper for `e8Inner`. -/
def e8InnerBilin : E8Compact →ₗ[ℝ] E8Compact →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := e8Inner x
      map_add' := fun y₁ y₂ ↦ by
        unfold e8Inner
        simp only [e8Compact_add_val, Prod.fst_add, Prod.snd_add, Submodule.coe_add,
          Matrix.add_apply, dotProduct_add]
        have hs : (∑ μ : Fin 16, ∑ ν : Fin 16, x.val.1.1 μ ν * (y₁.val.1.1 μ ν + y₂.val.1.1 μ ν)) =
            (∑ μ : Fin 16, ∑ ν : Fin 16, x.val.1.1 μ ν * y₁.val.1.1 μ ν) +
            (∑ μ : Fin 16, ∑ ν : Fin 16, x.val.1.1 μ ν * y₂.val.1.1 μ ν) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hs]; ring
      map_smul' := fun r y ↦ by
        unfold e8Inner
        simp only [e8Compact_smul_val, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
          Matrix.smul_apply, dotProduct_smul, RingHom.id_apply, smul_eq_mul]
        have hs : (∑ μ : Fin 16, ∑ ν : Fin 16, x.val.1.1 μ ν * (r * y.val.1.1 μ ν)) =
            r * ∑ μ : Fin 16, ∑ ν : Fin 16, x.val.1.1 μ ν * y.val.1.1 μ ν := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ by ring
        rw [hs]; ring }
  map_add' x₁ x₂ := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [e8Inner_symm (x₁ + x₂) y, e8Inner_symm x₁ y, e8Inner_symm x₂ y]
    unfold e8Inner
    simp only [e8Compact_add_val, Prod.fst_add, Prod.snd_add, Submodule.coe_add,
      Matrix.add_apply, dotProduct_add]
    have hs : (∑ μ : Fin 16, ∑ ν : Fin 16, y.val.1.1 μ ν * (x₁.val.1.1 μ ν + x₂.val.1.1 μ ν)) =
        (∑ μ : Fin 16, ∑ ν : Fin 16, y.val.1.1 μ ν * x₁.val.1.1 μ ν) +
        (∑ μ : Fin 16, ∑ ν : Fin 16, y.val.1.1 μ ν * x₂.val.1.1 μ ν) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hs]; ring
  map_smul' r x := by
    ext y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [e8Inner_symm (r • x) y, e8Inner_symm x y]
    unfold e8Inner
    simp only [e8Compact_smul_val, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
      Matrix.smul_apply, dotProduct_smul, smul_eq_mul]
    have hs : (∑ μ : Fin 16, ∑ ν : Fin 16, y.val.1.1 μ ν * (r * x.val.1.1 μ ν)) =
        r * ∑ μ : Fin 16, ∑ ν : Fin 16, y.val.1.1 μ ν * x.val.1.1 μ ν := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hs]; ring

/-- **EJ3b (`e8Inner_pos_of_ne_zero`):** Strict positive-definiteness of `e8Inner`. -/
theorem e8Inner_pos_of_ne_zero {x : E8Compact} (hx : x ≠ 0) : 0 < e8Inner x x := by
  have h1_nn : 0 ≤ ∑ μ : Fin 16, ∑ ν : Fin 16, x.val.1.1 μ ν * x.val.1.1 μ ν :=
    Finset.sum_nonneg fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦ mul_self_nonneg _
  have h2_nn : 0 ≤ dotProduct x.val.2 x.val.2 :=
    Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
  by_contra hnot
  have h0 : e8Inner x x ≤ 0 := not_lt.mp hnot
  unfold e8Inner at h0
  have hA0 : ∑ μ : Fin 16, ∑ ν : Fin 16, x.val.1.1 μ ν * x.val.1.1 μ ν = 0 := by linarith
  have hψ0 : dotProduct x.val.2 x.val.2 = 0 := by linarith
  apply hx
  apply E8Compact.ext; apply Prod.ext
  · apply Subtype.ext; ext μ ν
    have hrow : ∑ ν' : Fin 16, x.val.1.1 μ ν' * x.val.1.1 μ ν' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)).mp
        hA0 μ (Finset.mem_univ μ)
    have hent : x.val.1.1 μ ν * x.val.1.1 μ ν = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)).mp hrow ν (Finset.mem_univ ν)
    exact mul_self_eq_zero.mp hent
  · ext k
    have hk : x.val.2 k * x.val.2 k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)).mp hψ0 k (Finset.mem_univ k)
    exact mul_self_eq_zero.mp hk

/-- **EJ3c (`e8Compact_ad_skew`):** `ad`-invariance (`ad_x` skew-symmetry) of `e8Inner` on `E8Compact`. -/
theorem e8Compact_ad_skew (x y z : E8Compact) :
    e8Inner ⁅x, y⁆ z + e8Inner y ⁅x, z⁆ = 0 := by
  rcases x with ⟨⟨A, ψ⟩⟩; rcases y with ⟨⟨B, φ⟩⟩; rcases z with ⟨⟨C, χ⟩⟩
  unfold e8Inner
  simp only [e8Compact_lie_val, e8GenBracket, Matrix.add_apply, Matrix.smul_apply, neg_one_smul,
    Matrix.neg_apply, sub_eq_add_neg]
  change (1 / 2 : ℝ) * (∑ μ, ∑ ν,
        ((A.1 * B.1 - B.1 * A.1) μ ν - (e8SpinorBilin ψ φ).1 μ ν) * C.1 μ ν) +
      dotProduct (e8SpinorAct A.1 φ - e8SpinorAct B.1 ψ) χ +
    ((1 / 2 : ℝ) * (∑ μ, ∑ ν,
        B.1 μ ν * ((A.1 * C.1 - C.1 * A.1) μ ν - (e8SpinorBilin ψ χ).1 μ ν)) +
      dotProduct φ (e8SpinorAct A.1 χ - e8SpinorAct C.1 ψ)) = 0
  have htr_skew : ∀ M N : so16Submodule,
      (∑ μ : Fin 16, ∑ ν : Fin 16, M.1 μ ν * N.1 μ ν) = -(M.1 * N.1).trace := fun M N ↦ by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [so16_skew_entry N μ ν]; ring
  let AB : so16Submodule := ⟨A.1 * B.1 - B.1 * A.1, by
    change (A.1 * B.1 - B.1 * A.1)ᵀ = -(A.1 * B.1 - B.1 * A.1)
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, A.2, B.2]
    simp only [neg_mul, mul_neg, neg_neg]; abel⟩
  let AC : so16Submodule := ⟨A.1 * C.1 - C.1 * A.1, by
    change (A.1 * C.1 - C.1 * A.1)ᵀ = -(A.1 * C.1 - C.1 * A.1)
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, A.2, C.2]
    simp only [neg_mul, mul_neg, neg_neg]; abel⟩
  have hs1 : (∑ μ, ∑ ν, ((A.1 * B.1 - B.1 * A.1) μ ν - (e8SpinorBilin ψ φ).1 μ ν) * C.1 μ ν) =
      -(AB.1 * C.1).trace - ∑ μ, ∑ ν, (e8SpinorBilin ψ φ).1 μ ν * C.1 μ ν := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [htr_skew AB C]
  have hs2 : (∑ μ, ∑ ν, B.1 μ ν * ((A.1 * C.1 - C.1 * A.1) μ ν - (e8SpinorBilin ψ χ).1 μ ν)) =
      -(B.1 * AC.1).trace - ∑ μ, ∑ ν, B.1 μ ν * (e8SpinorBilin ψ χ).1 μ ν := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [htr_skew B AC]
  have htr_ad : (AB.1 * C.1).trace + (B.1 * AC.1).trace = 0 := by
    dsimp [AB, AC]
    rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub]
    have t1 : (A.1 * B.1 * C.1).trace = (B.1 * (C.1 * A.1)).trace := by
      rw [Matrix.mul_assoc A.1 B.1 C.1, Matrix.trace_mul_comm A.1 (B.1 * C.1),
        Matrix.mul_assoc B.1 C.1 A.1]
    have t2 : (B.1 * A.1 * C.1).trace = (B.1 * (A.1 * C.1)).trace := by
      rw [Matrix.mul_assoc B.1 A.1 C.1]
    rw [t1, t2]; ring
  have hact_skew : ∀ (M : Matrix (Fin 16) (Fin 16) ℝ) (u v : (Fin 8 × Fin 16) → ℝ),
      dotProduct (e8SpinorAct M u) v =
        (1 / 2 : ℝ) * ∑ μ : Fin 16, ∑ ν : Fin 16, M μ ν * (e8SpinorBilin v u).1 μ ν := fun M u v ↦ by
    unfold e8SpinorAct e8SpinorBilin
    simp only [Matrix.of_apply]
    have h1 : dotProduct ((1 / 2 : ℝ) • ∑ μ, ∑ ν, M μ ν • (e8SpinorGen μ ν).mulVec u) v =
        (1 / 2 : ℝ) * ∑ μ, ∑ ν, M μ ν * dotProduct ((e8SpinorGen μ ν).mulVec u) v := by
      rw [smul_dotProduct, smul_eq_mul]; congr 1
      rw [sum_dotProduct]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [sum_dotProduct]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [smul_dotProduct, smul_eq_mul]
    rw [h1]; congr 1
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by
      rw [dotProduct_comm _ v]
  have hdp1 : dotProduct (e8SpinorAct A.1 φ - e8SpinorAct B.1 ψ) χ =
      (1 / 2 : ℝ) * (∑ μ, ∑ ν, A.1 μ ν * (e8SpinorBilin χ φ).1 μ ν) -
      (1 / 2 : ℝ) * (∑ μ, ∑ ν, B.1 μ ν * (e8SpinorBilin χ ψ).1 μ ν) := by
    rw [sub_dotProduct, hact_skew A.1 φ χ, hact_skew B.1 ψ χ]
  have hdp2 : dotProduct φ (e8SpinorAct A.1 χ - e8SpinorAct C.1 ψ) =
      (1 / 2 : ℝ) * (∑ μ, ∑ ν, A.1 μ ν * (e8SpinorBilin φ χ).1 μ ν) -
      (1 / 2 : ℝ) * (∑ μ, ∑ ν, C.1 μ ν * (e8SpinorBilin φ ψ).1 μ ν) := by
    rw [dotProduct_sub, dotProduct_comm φ, dotProduct_comm φ, hact_skew A.1 χ φ, hact_skew C.1 ψ φ]
  have hsk_A : (∑ μ, ∑ ν, A.1 μ ν * (e8SpinorBilin χ φ).1 μ ν) +
      (∑ μ, ∑ ν, A.1 μ ν * (e8SpinorBilin φ χ).1 μ ν) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    have h := congr_fun (congr_fun (congr_arg Subtype.val (e8SpinorBilin_skew φ χ)) μ) ν
    simp only [Submodule.coe_neg, Matrix.neg_apply] at h; rw [h]; ring
  have hsk_B : (∑ μ, ∑ ν, B.1 μ ν * (e8SpinorBilin ψ χ).1 μ ν) +
      (∑ μ, ∑ ν, B.1 μ ν * (e8SpinorBilin χ ψ).1 μ ν) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    have h := congr_fun (congr_fun (congr_arg Subtype.val (e8SpinorBilin_skew ψ χ)) μ) ν
    simp only [Submodule.coe_neg, Matrix.neg_apply] at h; rw [h]; ring
  have hsk_C : (∑ μ, ∑ ν, (e8SpinorBilin ψ φ).1 μ ν * C.1 μ ν) +
      (∑ μ, ∑ ν, C.1 μ ν * (e8SpinorBilin φ ψ).1 μ ν) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    have h := congr_fun (congr_fun (congr_arg Subtype.val (e8SpinorBilin_skew ψ φ)) μ) ν
    simp only [Submodule.coe_neg, Matrix.neg_apply] at h; rw [h]; ring
  rw [hs1, hs2, hdp1, hdp2]
  linarith

private lemma e8CompactBasis_inl (p : UpperPair16) :
    e8CompactBasis (Sum.inl p) = ⟨(so16Elem p.1.1 p.1.2, 0)⟩ := by
  dsimp only [e8CompactBasis]
  rw [Module.Basis.coe_ofEquivFun]
  dsimp only
  rw [LinearEquiv.symm_apply_eq]
  ext idx; cases idx with
  | inl q =>
    unfold e8CompactCoordEquiv so16CoordEquiv
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, so16Elem_apply]
    by_cases h : q = p
    · subst h
      have hne : ¬ (q.1.1 = q.1.2 ∧ q.1.2 = q.1.1) := fun hc ↦ (ne_of_lt q.2) hc.1
      simp [hne]
    · have hne : (Sum.inl q : E8BasisIdx) ≠ Sum.inl p := fun hc ↦ h (Sum.inl.inj hc)
      have h1 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) :=
        fun ⟨c1, c2⟩ ↦ h (Subtype.ext (Prod.ext c1 c2))
      have h2 : ¬ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) :=
        fun ⟨c1, c2⟩ ↦ lt_asymm q.2 (by rw [c1, c2]; exact p.2)
      simp [h1, h2, Pi.single_eq_of_ne hne]
  | inr m =>
    unfold e8CompactCoordEquiv
    simp

private lemma e8CompactBasis_inr (k : Fin 8 × Fin 16) :
    e8CompactBasis (Sum.inr k) = ⟨(0, Pi.single k 1)⟩ := by
  dsimp only [e8CompactBasis]
  rw [Module.Basis.coe_ofEquivFun]
  dsimp only
  rw [LinearEquiv.symm_apply_eq]
  ext idx; cases idx with
  | inl q =>
    unfold e8CompactCoordEquiv so16CoordEquiv
    simp [Submodule.coe_zero]
  | inr m =>
    unfold e8CompactCoordEquiv
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr]
    by_cases h : m = k
    · subst h; simp
    · have hne : (Sum.inr m : E8BasisIdx) ≠ Sum.inr k := fun hc ↦ h (Sum.inr.inj hc)
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]

private lemma e8CompactBasis_repr_eq_inner (v : E8Compact) (idx : E8BasisIdx) :
    e8CompactBasis.repr v idx = e8Inner (e8CompactBasis idx) v := by
  have hrepr : e8CompactBasis.repr v idx = e8CompactCoordEquiv v idx := rfl
  rw [hrepr]
  cases idx with
  | inl p =>
    rw [e8CompactBasis_inl p]
    unfold e8Inner e8CompactCoordEquiv so16CoordEquiv
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, zero_dotProduct,
      add_zero, so16Elem_apply]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ μ : Fin 16, ∑ ν : Fin 16,
        (if μ = p.1.1 ∧ ν = p.1.2 then (1 : ℝ) else 0) * v.val.1.1 μ ν) = v.val.1.1 p.1.1 p.1.2 := by
      rw [Finset.sum_eq_single p.1.1]
      · rw [Finset.sum_eq_single p.1.2]
        · simp
        · intro ν _ hν; simp [hν]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro μ _ hμ; exact Finset.sum_eq_zero fun ν _ ↦ by simp [hμ]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ μ : Fin 16, ∑ ν : Fin 16,
        (if μ = p.1.2 ∧ ν = p.1.1 then (1 : ℝ) else 0) * v.val.1.1 μ ν) = v.val.1.1 p.1.2 p.1.1 := by
      rw [Finset.sum_eq_single p.1.2]
      · rw [Finset.sum_eq_single p.1.1]
        · simp
        · intro ν _ hν; simp [hν]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro μ _ hμ; exact Finset.sum_eq_zero fun ν _ ↦ by simp [hμ]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, so16_skew_entry v.val.1 p.1.1 p.1.2]
    ring
  | inr k =>
    rw [e8CompactBasis_inr k]
    unfold e8Inner e8CompactCoordEquiv
    simp [Submodule.coe_zero]

private lemma sum_upperPair16_eq_half_sum (f : Fin 16 → Fin 16 → ℝ)
    (hdiag : ∀ a : Fin 16, f a a = 0) (hsym : ∀ a b : Fin 16, f b a = f a b) :
    (∑ p : UpperPair16, f p.1.1 p.1.2) = (1 / 2 : ℝ) * ∑ a : Fin 16, ∑ b : Fin 16, f a b := by
  have htot : (∑ a : Fin 16, ∑ b : Fin 16, f a b) =
      (∑ p : UpperPair16, f p.1.1 p.1.2) + (∑ p : UpperPair16, f p.1.2 p.1.1) := by
    have hprod : (∑ a : Fin 16, ∑ b : Fin 16, f a b) = ∑ q : Fin 16 × Fin 16, f q.1 q.2 :=
      (Fintype.sum_prod_type (fun q : Fin 16 × Fin 16 ↦ f q.1 q.2)).symm
    rw [hprod]
    let S_lt : Finset (Fin 16 × Fin 16) := Finset.univ.filter (fun q ↦ q.1 < q.2)
    let S_gt : Finset (Fin 16 × Fin 16) := Finset.univ.filter (fun q ↦ q.2 < q.1)
    let S_eq : Finset (Fin 16 × Fin 16) := Finset.univ.filter (fun q ↦ q.1 = q.2)
    have hpart : (Finset.univ : Finset (Fin 16 × Fin 16)) = S_lt ∪ (S_gt ∪ S_eq) := by
      ext q; simp only [S_lt, S_gt, S_eq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy q.1 q.2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have hdisj1 : Disjoint S_lt (S_gt ∪ S_eq) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rw [Finset.mem_filter] at h1
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h2
      rcases h2 with ⟨_, hgt⟩ | ⟨_, heq⟩
      · exact lt_asymm h1.2 hgt
      · exact (ne_of_lt h1.2) heq
    have hdisj2 : Disjoint S_gt S_eq := by
      rw [Finset.disjoint_left]; intro q h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact (ne_of_lt h1.2) h2.2.symm
    rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have h0 : ∑ q ∈ S_eq, f q.1 q.2 = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2, hdiag]
    have h1 : ∑ q ∈ S_lt, f q.1 q.2 = ∑ p : UpperPair16, f p.1.1 p.1.2 :=
      Finset.sum_bij (fun q hq ↦ ⟨q, (Finset.mem_filter.mp hq).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ congr_arg Subtype.val h)
        (fun p _ ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩) (fun _ _ ↦ rfl)
    have h2 : ∑ q ∈ S_gt, f q.1 q.2 = ∑ p : UpperPair16, f p.1.2 p.1.1 :=
      Finset.sum_bij (fun q hq ↦ ⟨(q.2, q.1), (Finset.mem_filter.mp hq).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h ↦ by
          have hp := congr_arg Subtype.val h; simp at hp; exact Prod.ext hp.2 hp.1)
        (fun ⟨⟨p1, p2⟩, hp⟩ _ ↦ ⟨(p2, p1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [h0, add_zero, h1, h2]
  have heq_p : (∑ p : UpperPair16, f p.1.2 p.1.1) = ∑ p : UpperPair16, f p.1.1 p.1.2 :=
    Finset.sum_congr rfl fun p _ ↦ hsym p.1.1 p.1.2
  linarith

private lemma sum_so16Elem_sandwich (M : Matrix (Fin 16) (Fin 16) ℝ) :
    (∑ a : Fin 16, ∑ b : Fin 16, (so16Elem a b).1 * M * (so16Elem a b).1) =
      (2 : ℝ) • Mᵀ - (2 * M.trace) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.one_apply, Matrix.trace, Matrix.diag_apply, smul_eq_mul]
  have h1 : ∀ a b : Fin 16, ((so16Elem a b).1 * M * (so16Elem a b).1) i j =
      (if i = a ∧ j = b then M b a else 0) - (if i = a ∧ j = a then M b b else 0) -
      (if i = b ∧ j = b then M a a else 0) + (if i = b ∧ j = a then M a b else 0) := fun a b ↦ by
    have hm1 : ∀ k : Fin 16, ((so16Elem a b).1 * M) i k =
        (if i = a then M b k else 0) - (if i = b then M a k else 0) := fun k ↦ by
      rw [Matrix.mul_apply]
      simp_rw [so16Elem_apply, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · by_cases hia : i = a
        · subst hia
          rw [Finset.sum_eq_single b]
          · simp
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hia, ↓reduceIte]
          exact Finset.sum_eq_zero fun _ _ ↦ by simp
      · by_cases hib : i = b
        · subst hib
          rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hib, ↓reduceIte]
          exact Finset.sum_eq_zero fun _ _ ↦ by simp
    rw [Matrix.mul_apply]
    simp_rw [hm1, so16Elem_apply]
    have hsplit : ∀ k : Fin 16,
        ((if i = a then M b k else 0) - (if i = b then M a k else 0)) *
          ((if k = a ∧ j = b then 1 else 0) - (if k = b ∧ j = a then 1 else 0)) =
        (if k = a then (if i = a ∧ j = b then M b a else 0) else 0) -
        (if k = b then (if i = a ∧ j = a then M b b else 0) else 0) -
        (if k = a then (if i = b ∧ j = b then M a a else 0) else 0) +
        (if k = b then (if i = b ∧ j = a then M a b else 0) else 0) := fun k ↦ by
      by_cases hab : a = b
      · subst hab
        by_cases hka : k = a <;> by_cases hia : i = a <;> by_cases hja : j = a <;>
          simp [hka, hia, hja] <;> ring
      · by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hia : i = a <;>
          by_cases hib : i = b <;> by_cases hja : j = a <;> by_cases hjb : j = b <;>
          simp [hab, Ne.symm hab, hka, hkb, hia, hib, hja, hjb] <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have s1 : (∑ a : Fin 16, ∑ b : Fin 16, if i = a ∧ j = b then M b a else 0) = M j i := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have s4 : (∑ a : Fin 16, ∑ b : Fin 16, if i = b ∧ j = a then M a b else 0) = M j i := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have s2 : (∑ a : Fin 16, ∑ b : Fin 16, if i = a ∧ j = a then M b b else 0) =
      if i = j then ∑ b : Fin 16, M b b else 0 := by
    by_cases hij : i = j
    · subst hij; rw [Finset.sum_eq_single i]
      · simp
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hnot : ¬ (i = a ∧ j = a) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
      simp [hnot]
  have s3 : (∑ a : Fin 16, ∑ b : Fin 16, if i = b ∧ j = b then M a a else 0) =
      if i = j then ∑ a : Fin 16, M a a else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · simp
      · intro b _ hb; exact Finset.sum_eq_zero fun a _ ↦ by simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      have hnot : ¬ (i = b ∧ j = b) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
      simp [hnot]
  rw [s1, s2, s3, s4]
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- **EJ3d (`e8Compact_killingForm_eq_neg_sixty`):** Exact Mathlib Killing form `= -60 * e8Inner` on `E8Compact`. -/
theorem e8Compact_killingForm_eq_neg_sixty (x y : E8Compact) :
    killingForm ℝ E8Compact x y = -60 * e8Inner x y := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ e8CompactBasis,
    Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    LieAlgebra.ad_apply, e8CompactBasis_repr_eq_inner]
  have hstep : ∀ idx : E8BasisIdx,
      e8Inner (e8CompactBasis idx) ⁅x, ⁅y, e8CompactBasis idx⁆⁆ =
        -e8Inner ⁅x, e8CompactBasis idx⁆ ⁅y, e8CompactBasis idx⁆ := fun idx ↦ by
    have h1 := e8Compact_ad_skew x (e8CompactBasis idx) ⁅y, e8CompactBasis idx⁆
    rw [e8Inner_symm (e8CompactBasis idx)] at *
    linarith [e8Inner_symm ⁅x, e8CompactBasis idx⁆ ⁅y, e8CompactBasis idx⁆]
  simp_rw [hstep, Fintype.sum_sum_type, Finset.sum_neg_distrib]
  rcases x with ⟨⟨A, ψ⟩⟩; rcases y with ⟨⟨B, φ⟩⟩
  have hcnt_ab : (∑ a : Fin 16, ∑ b : Fin 16, if a = b then (0 : ℝ) else 1 / 4) = 60 := by
    have hrow : ∀ a : Fin 16, (∑ b : Fin 16, if a = b then (0 : ℝ) else 1 / 4) = 15 / 4 := fun a ↦ by
      have hs : (∑ b : Fin 16, ((1 / 4 : ℝ) - if a = b then 1 / 4 else 0)) =
          ∑ b : Fin 16, if a = b then (0 : ℝ) else 1 / 4 :=
        Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> norm_num
      rw [← hs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp; norm_num
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hgen_dp : ∀ a b : Fin 16,
      dotProduct ((e8SpinorGen a b).mulVec ψ) ((e8SpinorGen a b).mulVec φ) =
        (if a = b then (0 : ℝ) else 1 / 4) * dotProduct ψ φ := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simp [e8SpinorGen_diag]
    · rw [dotProduct_comm,
        ← Matrix.dotProduct_transpose_mulVec (e8SpinorGen a b) ψ ((e8SpinorGen a b).mulVec φ),
        e8SpinorGen_transpose a b, Matrix.neg_mulVec, Matrix.mulVec_mulVec,
        (e8_128_clifford_so16_comm_and_killing60 hab).2.2.2.2.2.1,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_neg,
        dotProduct_smul, smul_eq_mul]
      simp [hab]
  have htr_skew : ∀ M N : so16Submodule,
      (∑ μ : Fin 16, ∑ ν : Fin 16, M.1 μ ν * N.1 μ ν) = -(M.1 * N.1).trace := fun M N ↦ by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [so16_skew_entry N μ ν]; ring
  -- Part 1: Sum over `Sum.inl p` (`p : UpperPair16`):
  have hinl : (∑ p : UpperPair16,
      e8Inner ⁅(⟨(A, ψ)⟩ : E8Compact), e8CompactBasis (Sum.inl p)⁆
              ⁅(⟨(B, φ)⟩ : E8Compact), e8CompactBasis (Sum.inl p)⁆) =
      28 * ((1 / 2 : ℝ) * ∑ i : Fin 16, ∑ j : Fin 16, A.1 i j * B.1 i j) +
      30 * dotProduct ψ φ := by
    simp_rw [e8CompactBasis_inl]
    let f : Fin 16 → Fin 16 → ℝ := fun a b ↦
      e8Inner ⁅(⟨(A, ψ)⟩ : E8Compact), ⟨(so16Elem a b, 0)⟩⁆
              ⁅(⟨(B, φ)⟩ : E8Compact), ⟨(so16Elem a b, 0)⟩⁆
    have hf_diag : ∀ a : Fin 16, f a a = 0 := fun a ↦ by
      dsimp [f]; rw [so16Elem_diag]
      have hz : (⟨(0, 0)⟩ : E8Compact) = 0 := rfl
      rw [hz, lie_zero, lie_zero]; unfold e8Inner; simp [Submodule.coe_zero]
    have hf_sym : ∀ a b : Fin 16, f b a = f a b := fun a b ↦ by
      dsimp [f]; rw [so16Elem_swap a b]
      have hn : (⟨(-so16Elem a b, 0)⟩ : E8Compact) = -⟨(so16Elem a b, 0)⟩ := by
        apply E8Compact.ext; apply Prod.ext <;> simp
      rw [hn, lie_neg, lie_neg]
      change e8InnerBilin (-_) (-_) = e8InnerBilin _ _
      rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    rw [sum_upperPair16_eq_half_sum f hf_diag hf_sym]
    have hf_val : ∀ a b : Fin 16, f a b =
        -(1 / 2 : ℝ) * ((A.1 * (so16Elem a b).1 - (so16Elem a b).1 * A.1) *
                        (B.1 * (so16Elem a b).1 - (so16Elem a b).1 * B.1)).trace +
        dotProduct ((e8SpinorGen a b).mulVec ψ) ((e8SpinorGen a b).mulVec φ) := fun a b ↦ by
      dsimp [f]; unfold e8Inner
      have hb0 : ∀ u : (Fin 8 × Fin 16) → ℝ, (e8SpinorBilin u 0).1 = 0 := fun u ↦ by
        change (e8SpinorBilinLin u 0).1 = 0; rw [map_zero]; rfl
      have ha0 : ∀ M : Matrix (Fin 16) (Fin 16) ℝ, e8SpinorAct M 0 = 0 := fun M ↦ by
        change e8SpinorActLin M 0 = 0; rw [map_zero]
      let CA : so16Submodule := ⟨A.1 * (so16Elem a b).1 - (so16Elem a b).1 * A.1, by
        change (A.1 * (so16Elem a b).1 - (so16Elem a b).1 * A.1)ᵀ = _
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, A.2, (so16Elem a b).2]
        simp only [neg_mul, mul_neg, neg_neg]; abel⟩
      let CB : so16Submodule := ⟨B.1 * (so16Elem a b).1 - (so16Elem a b).1 * B.1, by
        change (B.1 * (so16Elem a b).1 - (so16Elem a b).1 * B.1)ᵀ = _
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, B.2, (so16Elem a b).2]
        simp only [neg_mul, mul_neg, neg_neg]; abel⟩
      change (1 / 2 : ℝ) * (∑ i, ∑ j,
          (CA.1 + (-1 : ℝ) • (e8SpinorBilin ψ 0).1) i j *
          (CB.1 + (-1 : ℝ) • (e8SpinorBilin φ 0).1) i j) +
        dotProduct (e8SpinorAct A.1 0 - e8SpinorAct (so16Elem a b).1 ψ)
                   (e8SpinorAct B.1 0 - e8SpinorAct (so16Elem a b).1 φ) = _
      rw [hb0 ψ, hb0 φ, ha0 A.1, ha0 B.1, e8SpinorAct_so16Elem, e8SpinorAct_so16Elem]
      simp only [smul_zero, add_zero, zero_sub, neg_dotProduct, dotProduct_neg, neg_neg]
      rw [htr_skew CA CB]; ring
    simp_rw [hf_val, Finset.sum_add_distrib]
    have hsp : (1 / 2 : ℝ) * (∑ a : Fin 16, ∑ b : Fin 16,
        dotProduct ((e8SpinorGen a b).mulVec ψ) ((e8SpinorGen a b).mulVec φ)) =
        30 * dotProduct ψ φ := by
      simp_rw [hgen_dp, ← Finset.sum_mul, hcnt_ab]; ring
    have hso : (1 / 2 : ℝ) * (∑ a : Fin 16, ∑ b : Fin 16,
        -(1 / 2 : ℝ) * ((A.1 * (so16Elem a b).1 - (so16Elem a b).1 * A.1) *
                        (B.1 * (so16Elem a b).1 - (so16Elem a b).1 * B.1)).trace) =
        28 * ((1 / 2 : ℝ) * ∑ i : Fin 16, ∑ j : Fin 16, A.1 i j * B.1 i j) := by
      have htr_exp : ∀ a b : Fin 16,
          ((A.1 * (so16Elem a b).1 - (so16Elem a b).1 * A.1) *
           (B.1 * (so16Elem a b).1 - (so16Elem a b).1 * B.1)).trace =
          2 * (A.1 * ((so16Elem a b).1 * B.1 * (so16Elem a b).1)).trace -
          (A.1 * B.1 * ((so16Elem a b).1 * (so16Elem a b).1)).trace -
          (B.1 * A.1 * ((so16Elem a b).1 * (so16Elem a b).1)).trace := fun a b ↦ by
        set J := (so16Elem a b).1
        rw [sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
        have t1 : (A.1 * J * (B.1 * J)).trace = (A.1 * (J * B.1 * J)).trace := by
          simp only [Matrix.mul_assoc]
        have t2 : (J * A.1 * (J * B.1)).trace = (A.1 * (J * B.1 * J)).trace := by
          rw [← Matrix.mul_assoc (J * A.1) J B.1, Matrix.trace_mul_comm (J * A.1 * J) B.1]
          have : B.1 * (J * A.1 * J) = (B.1 * J) * (A.1 * J) := by simp only [Matrix.mul_assoc]
          rw [this, Matrix.trace_mul_comm, t1]
        have t3 : (A.1 * J * (J * B.1)).trace = (B.1 * A.1 * (J * J)).trace := by
          have : A.1 * J * (J * B.1) = (A.1 * (J * J)) * B.1 := by simp only [Matrix.mul_assoc]
          rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc B.1 A.1 (J * J)]
        have t4 : (J * A.1 * (B.1 * J)).trace = (A.1 * B.1 * (J * J)).trace := by
          have : J * A.1 * (B.1 * J) = J * (A.1 * B.1 * J) := by simp only [Matrix.mul_assoc]
          rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc]
        rw [t1, t2, t3, t4]; ring
      simp_rw [htr_exp, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Matrix.trace_sum,
        ← Finset.mul_sum]
      have hsand_B : (∑ a : Fin 16, ∑ b : Fin 16, (so16Elem a b).1 * B.1 * (so16Elem a b).1) =
          (-2 : ℝ) • B.1 := by
        have hBtr : B.1.trace = 0 := by
          rw [Matrix.trace]; exact Finset.sum_eq_zero fun i _ ↦ so16_diag_zero B i
        rw [sum_so16Elem_sandwich B.1, B.2, hBtr]
        ext i j; simp
      have hsand_1 : (∑ a : Fin 16, ∑ b : Fin 16, (so16Elem a b).1 * (so16Elem a b).1) =
          (-30 : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
        have h1 : (∑ a : Fin 16, ∑ b : Fin 16, (so16Elem a b).1 * (1 : Matrix (Fin 16) (Fin 16) ℝ) *
            (so16Elem a b).1) = (2 : ℝ) • (1 : Matrix (Fin 16) (Fin 16) ℝ)ᵀ -
            (2 * (1 : Matrix (Fin 16) (Fin 16) ℝ).trace) • 1 := sum_so16Elem_sandwich 1
        simp only [Matrix.mul_one, Matrix.transpose_one, Matrix.trace_one, Fintype.card_fin] at h1
        rw [h1]; ext i j; simp; ring
      rw [hsand_B, hsand_1]
      simp only [Algebra.mul_smul_comm, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_mul_comm B.1 A.1]
      rw [htr_skew A B]
      ring
    rw [mul_add, hso, hsp]
  -- Part 2: Sum over `Sum.inr k` (`k : Fin 8 × Fin 16`):
  have hinr : (∑ k : Fin 8 × Fin 16,
      e8Inner ⁅(⟨(A, ψ)⟩ : E8Compact), e8CompactBasis (Sum.inr k)⁆
              ⁅(⟨(B, φ)⟩ : E8Compact), e8CompactBasis (Sum.inr k)⁆) =
      32 * ((1 / 2 : ℝ) * ∑ a : Fin 16, ∑ b : Fin 16, A.1 a b * B.1 a b) +
      30 * dotProduct ψ φ := by
    simp_rw [e8CompactBasis_inr]
    have hterm_k : ∀ k : Fin 8 × Fin 16,
        e8Inner ⁅(⟨(A, ψ)⟩ : E8Compact), ⟨((0 : so16Submodule), Pi.single k 1)⟩⁆
                ⁅(⟨(B, φ)⟩ : E8Compact), ⟨((0 : so16Submodule), Pi.single k 1)⟩⁆ =
        (1 / 2 : ℝ) * (∑ c : Fin 16, ∑ d : Fin 16,
          ((e8SpinorGen c d)ᵀ.mulVec ψ k) * ((e8SpinorGen c d)ᵀ.mulVec φ k)) +
        dotProduct (e8SpinorAct A.1 (Pi.single k 1)) (e8SpinorAct B.1 (Pi.single k 1)) := fun k ↦ by
      unfold e8Inner
      have ha0 : e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) ψ = 0 ∧
          e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) φ = 0 := by
        constructor <;> (change e8SpinorActLin 0 _ = 0; rw [map_zero]; rfl)
      have hbil : ∀ (u : (Fin 8 × Fin 16) → ℝ) (c d : Fin 16),
          (e8SpinorBilin u (Pi.single k 1)).1 c d = (e8SpinorGen c d)ᵀ.mulVec u k := fun u c d ↦ by
        simp only [e8SpinorBilin, Matrix.of_apply, Matrix.mulVec_single, mul_one]
        unfold dotProduct Matrix.mulVec
        exact Finset.sum_congr rfl fun m _ ↦ by
          simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
            mul_one, one_mul, Matrix.col_apply, Matrix.transpose_apply, mul_comm]
      change (1 / 2 : ℝ) * (∑ c, ∑ d,
          ((A.1 * (0 : Matrix (Fin 16) (Fin 16) ℝ) - (0 : Matrix (Fin 16) (Fin 16) ℝ) * A.1) +
            (-1 : ℝ) • (e8SpinorBilin ψ (Pi.single k 1)).1) c d *
          ((B.1 * (0 : Matrix (Fin 16) (Fin 16) ℝ) - (0 : Matrix (Fin 16) (Fin 16) ℝ) * B.1) +
            (-1 : ℝ) • (e8SpinorBilin φ (Pi.single k 1)).1) c d) +
        dotProduct (e8SpinorAct A.1 (Pi.single k 1) - e8SpinorAct 0 ψ)
                   (e8SpinorAct B.1 (Pi.single k 1) - e8SpinorAct 0 φ) = _
      rw [ha0.1, ha0.2]
      simp only [mul_zero, zero_mul, sub_zero, zero_add, Matrix.smul_apply, smul_eq_mul, hbil]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    simp_rw [hterm_k, Finset.sum_add_distrib]
    have hsp2 : (∑ k : Fin 8 × Fin 16, (1 / 2 : ℝ) * ∑ c : Fin 16, ∑ d : Fin 16,
        ((e8SpinorGen c d)ᵀ.mulVec ψ k) * ((e8SpinorGen c d)ᵀ.mulVec φ k)) =
        30 * dotProduct ψ φ := by
      rw [← Finset.mul_sum, Finset.sum_comm,
        show (∑ c : Fin 16, ∑ k : Fin 8 × Fin 16, ∑ d : Fin 16,
            ((e8SpinorGen c d)ᵀ.mulVec ψ k) * ((e8SpinorGen c d)ᵀ.mulVec φ k)) =
          ∑ c : Fin 16, ∑ d : Fin 16, ∑ k : Fin 8 × Fin 16,
            ((e8SpinorGen c d)ᵀ.mulVec ψ k) * ((e8SpinorGen c d)ᵀ.mulVec φ k) from
          Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm]
      have hdp_tr : ∀ c d : Fin 16,
          (∑ k : Fin 8 × Fin 16, ((e8SpinorGen c d)ᵀ.mulVec ψ k) * ((e8SpinorGen c d)ᵀ.mulVec φ k)) =
          (if c = d then (0 : ℝ) else 1 / 4) * dotProduct ψ φ := fun c d ↦ by
        change dotProduct ((e8SpinorGen c d)ᵀ.mulVec ψ) ((e8SpinorGen c d)ᵀ.mulVec φ) = _
        rw [e8SpinorGen_transpose c d, Matrix.neg_mulVec, Matrix.neg_mulVec,
          neg_dotProduct, dotProduct_neg, neg_neg, hgen_dp c d]
      simp_rw [hdp_tr, ← Finset.sum_mul, hcnt_ab]; ring
    have hso2 : (∑ k : Fin 8 × Fin 16,
        dotProduct (e8SpinorAct A.1 (Pi.single k 1)) (e8SpinorAct B.1 (Pi.single k 1))) =
        32 * ((1 / 2 : ℝ) * ∑ a : Fin 16, ∑ b : Fin 16, A.1 a b * B.1 a b) := by
      let MA : Matrix (Fin 8 × Fin 16) (Fin 8 × Fin 16) ℝ :=
        (1 / 2 : ℝ) • ∑ a : Fin 16, ∑ b : Fin 16, A.1 a b • e8SpinorGen a b
      let MB : Matrix (Fin 8 × Fin 16) (Fin 8 × Fin 16) ℝ :=
        (1 / 2 : ℝ) • ∑ c : Fin 16, ∑ d : Fin 16, B.1 c d • e8SpinorGen c d
      have hact_M : ∀ (M : Matrix (Fin 16) (Fin 16) ℝ) (k : Fin 8 × Fin 16),
          e8SpinorAct M (Pi.single k 1) =
            ((1 / 2 : ℝ) • ∑ a : Fin 16, ∑ b : Fin 16, M a b • e8SpinorGen a b).mulVec
              (Pi.single k 1) := fun M k ↦ by
        ext m; unfold e8SpinorAct Matrix.mulVec dotProduct
        simp only [Pi.smul_apply, Finset.sum_apply, Matrix.smul_apply, Matrix.sum_apply,
          Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      simp_rw [hact_M A.1, hact_M B.1]
      change (∑ k : Fin 8 × Fin 16,
          dotProduct (MA.mulVec (Pi.single k 1)) (MB.mulVec (Pi.single k 1))) = _
      have htr_M : (∑ k : Fin 8 × Fin 16,
          dotProduct (MA.mulVec (Pi.single k 1)) (MB.mulVec (Pi.single k 1))) =
          -(MA * MB).trace := by
        have hMB_skew : ∀ m k : Fin 8 × Fin 16, MB m k = -MB k m := fun m k ↦ by
          dsimp [MB]
          simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← mul_neg,
            ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          have h := congr_fun (congr_fun (e8SpinorGen_transpose c d) k) m
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
          rw [h]
        have hdp_k : ∀ k : Fin 8 × Fin 16,
            dotProduct (MA.mulVec (Pi.single k 1)) (MB.mulVec (Pi.single k 1)) =
              ∑ m : Fin 8 × Fin 16, MA m k * MB m k := fun k ↦ by
          simp [dotProduct, Matrix.mulVec_single]
        simp_rw [hdp_k]
        rw [Finset.sum_comm, Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [hMB_skew m k]; ring
      rw [htr_M]
      conv_lhs =>
        dsimp [MA, MB]
        simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Finset.sum_mul,
          Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum, e8SpinorGen_trace_mul, smul_eq_mul]
      have hpull : (∑ c : Fin 16, ∑ d : Fin 16, ∑ a : Fin 16, ∑ b : Fin 16,
          (1 / 2 : ℝ) * (B.1 c d * (1 / 2) * (A.1 a b * (-32 *
            ((if a = c ∧ b = d then (1 : ℝ) else 0) - (if a = d ∧ b = c then (1 : ℝ) else 0)))))) =
          (1 / 4 : ℝ) * ∑ c : Fin 16, ∑ d : Fin 16, ∑ a : Fin 16, ∑ b : Fin 16,
            B.1 c d * (A.1 a b * (-32 *
              ((if a = c ∧ b = d then (1 : ℝ) else 0) - (if a = d ∧ b = c then (1 : ℝ) else 0)))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      have hcoll : (∑ c : Fin 16, ∑ d : Fin 16, ∑ a : Fin 16, ∑ b : Fin 16,
          B.1 c d * (A.1 a b * (-32 * ((if a = c ∧ b = d then (1 : ℝ) else 0) -
            (if a = d ∧ b = c then (1 : ℝ) else 0))))) =
          -64 * ∑ c : Fin 16, ∑ d : Fin 16, A.1 c d * B.1 c d := by
        have hcd : ∀ c d : Fin 16,
            (∑ a : Fin 16, ∑ b : Fin 16,
              B.1 c d * (A.1 a b * (-32 * ((if a = c ∧ b = d then (1 : ℝ) else 0) -
                (if a = d ∧ b = c then (1 : ℝ) else 0))))) =
              -64 * (A.1 c d * B.1 c d) := fun c d ↦ by
          have hs : ∀ a b : Fin 16,
              B.1 c d * (A.1 a b * (-32 * ((if a = c ∧ b = d then (1 : ℝ) else 0) -
                (if a = d ∧ b = c then (1 : ℝ) else 0)))) =
              (if a = c ∧ b = d then -32 * (A.1 a b * B.1 c d) else 0) +
              (if a = d ∧ b = c then 32 * (A.1 a b * B.1 c d) else 0) := fun a b ↦ by
            split_ifs <;> ring
          simp_rw [hs, Finset.sum_add_distrib]
          have p1 : (∑ a : Fin 16, ∑ b : Fin 16,
              if a = c ∧ b = d then -32 * (A.1 a b * B.1 c d) else 0) = -32 * (A.1 c d * B.1 c d) := by
            rw [Finset.sum_eq_single c]
            · rw [Finset.sum_eq_single d]
              · simp
              · intro b _ hb; simp [hb]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          have p2 : (∑ a : Fin 16, ∑ b : Fin 16,
              if a = d ∧ b = c then 32 * (A.1 a b * B.1 c d) else 0) = -32 * (A.1 c d * B.1 c d) := by
            rw [Finset.sum_eq_single d]
            · rw [Finset.sum_eq_single c]
              · simp [so16_skew_entry A c d]
              · intro b _ hb; simp [hb]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [p1, p2]; ring
        simp_rw [hcd, ← Finset.mul_sum]
      rw [hpull, hcoll]; ring
    rw [hsp2, hso2]; ring
  rw [hinl, hinr]; unfold e8Inner; ring


/-- **EJ3e (`e8Compact_killingForm_neg_of_ne_zero`):** Strict negativity of the Killing form on `E8Compact`. -/
theorem e8Compact_killingForm_neg_of_ne_zero {x : E8Compact} (hx : x ≠ 0) :
    killingForm ℝ E8Compact x x < 0 := by
  rw [e8Compact_killingForm_eq_neg_sixty]
  linarith [e8Inner_pos_of_ne_zero hx]

/-- **EJ3f (`instIsKillingE8Compact`):** Genuine Mathlib `LieAlgebra.IsKilling ℝ E8Compact` instance. -/
instance instIsKillingE8Compact : LieAlgebra.IsKilling ℝ E8Compact where
  killingCompl_top_eq_bot := by
    rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_bot]
    by_contra hx0
    have h0 : killingForm ℝ E8Compact x x = 0 :=
      (LieIdeal.mem_killingCompl (R := ℝ) (L := E8Compact) (I := ⊤)).mp hx x trivial
    exact (e8Compact_killingForm_neg_of_ne_zero hx0).ne h0

/-! ## Section 4 (`EJ4`): Ideal Simplicity `LieAlgebra.IsSimple ℝ E8Compact` -/

private def so16LieElem (a b : Fin 16) : E8Compact := ⟨(so16Elem a b, 0)⟩

@[simp] private lemma so16LieElem_val (a b : Fin 16) :
    (so16LieElem a b).val = (so16Elem a b, 0) := rfl

@[simp] private lemma so16LieElem_diag_eq (a : Fin 16) :
    so16LieElem a a = 0 := by
  apply E8Compact.ext; apply Prod.ext; exact so16Elem_diag a; rfl

private lemma so16LieElem_swap_eq (a b : Fin 16) :
    so16LieElem b a = -so16LieElem a b := by
  apply E8Compact.ext; apply Prod.ext
  · simp only [so16LieElem_val, e8Compact_neg_val, Prod.fst_neg]
    exact so16Elem_swap a b
  · simp

private lemma e8Compact_val_fst_sum {ι : Type*} (s : Finset ι) (f : ι → E8Compact) :
    (∑ i ∈ s, f i).val.1 = ∑ i ∈ s, (f i).val.1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma e8Compact_val_snd_sum {ι : Type*} (s : Finset ι) (f : ι → E8Compact) :
    (∑ i ∈ s, f i).val.2 = ∑ i ∈ s, (f i).val.2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma e8Compact_so16_eq_half_sum (B : so16Submodule) :
    (⟨(B, 0)⟩ : E8Compact) =
      (1 / 2 : ℝ) • ∑ a : Fin 16, ∑ b : Fin 16, B.1 a b • so16LieElem a b := by
  apply E8Compact.ext; apply Prod.ext
  · simp only [e8Compact_smul_val, Prod.smul_fst, e8Compact_val_fst_sum, so16LieElem_val]
    exact so16_eq_half_sum_elem B
  · simp only [e8Compact_smul_val, Prod.smul_snd, e8Compact_val_snd_sum, so16LieElem_val,
      smul_zero, Finset.sum_const_zero]

private lemma bracket_so16LieElem (a b c d : Fin 16) :
    ⁅so16LieElem a b, so16LieElem c d⁆ =
      (if b = c then (1 : ℝ) else 0) • so16LieElem a d -
      (if a = c then (1 : ℝ) else 0) • so16LieElem b d -
      (if b = d then (1 : ℝ) else 0) • so16LieElem a c +
      (if a = d then (1 : ℝ) else 0) • so16LieElem b c := by
  have hb0 : (e8SpinorBilin (0 : (Fin 8 × Fin 16) → ℝ) 0).1 = 0 := by
    change (e8SpinorBilinLin 0 0).1 = 0; rw [map_zero]; rfl
  have ha0 : ∀ M : Matrix (Fin 16) (Fin 16) ℝ, e8SpinorAct M 0 = 0 := fun M ↦ by
    change e8SpinorActLin M 0 = 0; rw [map_zero]
  apply E8Compact.ext; apply Prod.ext
  · apply Subtype.ext
    change ((so16Elem a b).1 * (so16Elem c d).1 - (so16Elem c d).1 * (so16Elem a b).1) +
        (-1 : ℝ) • (e8SpinorBilin 0 0).1 = _
    rw [hb0, smul_zero, add_zero, so16Elem_comm a b c d]
    rfl
  · change e8SpinorAct (so16Elem a b).1 0 - e8SpinorAct (so16Elem c d).1 0 = _
    rw [ha0 (so16Elem a b).1, ha0 (so16Elem c d).1, sub_self]
    simp only [e8Compact_add_val, e8Compact_sub_val, e8Compact_smul_val, so16LieElem_val,
      Prod.add_def, Prod.sub_def, Prod.smul_mk, smul_zero, add_zero, sub_zero]

private lemma ad4_add_ad2_J01 (x : E8Compact) :
    ⁅so16LieElem 0 1, ⁅so16LieElem 0 1, ⁅so16LieElem 0 1, ⁅so16LieElem 0 1, x⁆⁆ + x⁆⁆ =
      ⟨(0, (-3 / 16 : ℝ) • x.val.2)⟩ := by
  let ad01 : E8Compact →ₗ[ℝ] E8Compact := LieAlgebra.ad ℝ E8Compact (so16LieElem 0 1)
  let P : E8Compact →ₗ[ℝ] E8Compact :=
    ad01.comp (ad01.comp ((ad01.comp ad01) + LinearMap.id))
  change P x = ⟨(0, (-3 / 16 : ℝ) • x.val.2)⟩
  have hsplit : x = ⟨(x.val.1, 0)⟩ + ⟨(0, x.val.2)⟩ := by
    apply E8Compact.ext; apply Prod.ext <;> simp
  have hP_so16 : P ⟨(x.val.1, 0)⟩ = 0 := by
    have helem : ∀ a b : Fin 16, P (so16LieElem a b) = 0 := fun a b ↦ by
      change ⁅so16LieElem 0 1, ⁅so16LieElem 0 1,
        ⁅so16LieElem 0 1, ⁅so16LieElem 0 1, so16LieElem a b⁆⁆ + so16LieElem a b⁆⁆ = 0
      by_cases ha0 : a = 0
      · subst ha0
        by_cases hb0 : b = 0
        · subst hb0; simp
        · by_cases hb1 : b = 1
          · subst hb1; simp [lie_self]
          · have h1 : ⁅so16LieElem 0 1, so16LieElem 0 b⁆ = -so16LieElem 1 b := by
              rw [bracket_so16LieElem]
              simp [hb0, hb1, Ne.symm hb0, Ne.symm hb1, show ¬ ((1 : Fin 16) = 0) by decide]
            have h2 : ⁅so16LieElem 0 1, so16LieElem 1 b⁆ = so16LieElem 0 b := by
              rw [bracket_so16LieElem]
              simp [hb0, hb1, Ne.symm hb0, Ne.symm hb1, show ¬ ((0 : Fin 16) = 1) by decide]
            rw [h1, lie_neg, h2, neg_add_cancel, lie_zero, lie_zero]
      · by_cases ha1 : a = 1
        · subst ha1
          by_cases hb0 : b = 0
          · subst hb0
            have hsw : so16LieElem 1 0 = -so16LieElem 0 1 := so16LieElem_swap_eq 0 1
            rw [hsw, lie_neg, lie_self, neg_zero, lie_zero, zero_add, lie_neg, lie_self,
              neg_zero, lie_zero]
          · by_cases hb1 : b = 1
            · subst hb1; simp
            · have h1 : ⁅so16LieElem 0 1, so16LieElem 1 b⁆ = so16LieElem 0 b := by
                rw [bracket_so16LieElem]
                simp [hb0, hb1, Ne.symm hb0, Ne.symm hb1, show ¬ ((0 : Fin 16) = 1) by decide]
              have h2 : ⁅so16LieElem 0 1, so16LieElem 0 b⁆ = -so16LieElem 1 b := by
                rw [bracket_so16LieElem]
                simp [hb0, hb1, Ne.symm hb0, Ne.symm hb1, show ¬ ((1 : Fin 16) = 0) by decide]
              rw [h1, h2, neg_add_cancel, lie_zero, lie_zero]
        · -- `a ∉ {0, 1}`:
          by_cases hb0 : b = 0
          · subst hb0
            have hsw : so16LieElem a 0 = -so16LieElem 0 a := so16LieElem_swap_eq 0 a
            have h1 : ⁅so16LieElem 0 1, so16LieElem 0 a⁆ = -so16LieElem 1 a := by
              rw [bracket_so16LieElem]
              simp [ha0, ha1, Ne.symm ha0, Ne.symm ha1, show ¬ ((1 : Fin 16) = 0) by decide]
            have h2 : ⁅so16LieElem 0 1, so16LieElem 1 a⁆ = so16LieElem 0 a := by
              rw [bracket_so16LieElem]
              simp [ha0, ha1, Ne.symm ha0, Ne.symm ha1, show ¬ ((0 : Fin 16) = 1) by decide]
            rw [hsw, lie_neg, h1, neg_neg, h2, add_neg_cancel, lie_zero, lie_zero]
          · by_cases hb1 : b = 1
            · subst hb1
              have hsw : so16LieElem a 1 = -so16LieElem 1 a := so16LieElem_swap_eq 1 a
              have h1 : ⁅so16LieElem 0 1, so16LieElem 1 a⁆ = so16LieElem 0 a := by
                rw [bracket_so16LieElem]
                simp [ha0, ha1, Ne.symm ha0, Ne.symm ha1, show ¬ ((0 : Fin 16) = 1) by decide]
              have h2 : ⁅so16LieElem 0 1, so16LieElem 0 a⁆ = -so16LieElem 1 a := by
                rw [bracket_so16LieElem]
                simp [ha0, ha1, Ne.symm ha0, Ne.symm ha1, show ¬ ((1 : Fin 16) = 0) by decide]
              rw [hsw, lie_neg, h1, lie_neg, h2, neg_neg, add_neg_cancel, lie_zero, lie_zero]
            · -- `{a, b} ∩ {0, 1} = ∅`:
              have h0 : ⁅so16LieElem 0 1, so16LieElem a b⁆ = 0 := by
                rw [bracket_so16LieElem]
                simp [Ne.symm ha0, Ne.symm ha1, Ne.symm hb0, Ne.symm hb1]
              rw [h0, lie_zero, zero_add, h0, lie_zero]
    rw [e8Compact_so16_eq_half_sum x.val.1]
    simp [map_smul, map_sum, helem]
  have hP_spin : P ⟨(0, x.val.2)⟩ = ⟨(0, (-3 / 16 : ℝ) • x.val.2)⟩ := by
    have had1 : ∀ u : (Fin 8 × Fin 16) → ℝ,
        ad01 ⟨(0, u)⟩ = ⟨(0, (e8SpinorGen 0 1).mulVec u)⟩ := fun u ↦ by
      apply E8Compact.ext; apply Prod.ext
      · apply Subtype.ext
        have hb0 : (e8SpinorBilin (0 : (Fin 8 × Fin 16) → ℝ) u).1 = 0 := by
          change (e8SpinorBilinLin 0 u).1 = 0; rw [map_zero, LinearMap.zero_apply]; rfl
        change ((so16Elem 0 1).1 * 0 - 0 * (so16Elem 0 1).1) + (-1 : ℝ) • (e8SpinorBilin 0 u).1 = 0
        rw [hb0]; simp
      · have ha0 : e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) (0 : (Fin 8 × Fin 16) → ℝ) = 0 := by
          change e8SpinorActLin 0 0 = 0; rw [map_zero]
        change e8SpinorAct (so16Elem 0 1).1 u - e8SpinorAct 0 0 = _
        rw [ha0, sub_zero, e8SpinorAct_so16Elem]
    have had2 : ∀ u : (Fin 8 × Fin 16) → ℝ,
        ad01 (ad01 ⟨(0, u)⟩) = ⟨(0, (-1 / 4 : ℝ) • u)⟩ := fun u ↦ by
      rw [had1, had1, Matrix.mulVec_mulVec,
        (e8_128_clifford_so16_comm_and_killing60 (by decide : (0 : Fin 16) ≠ 1)).2.2.2.2.2.1,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      norm_num
    change ad01 (ad01 (ad01 (ad01 ⟨(0, x.val.2)⟩) + ⟨(0, x.val.2)⟩)) = _
    rw [had2 x.val.2]
    have hsum : (⟨(0, (-1 / 4 : ℝ) • x.val.2)⟩ : E8Compact) + ⟨(0, x.val.2)⟩ =
        ⟨(0, (3 / 4 : ℝ) • x.val.2)⟩ := by
      apply E8Compact.ext; apply Prod.ext
      · simp
      · ext k; change (-1 / 4 : ℝ) * x.val.2 k + x.val.2 k = (3 / 4 : ℝ) * x.val.2 k; ring
    rw [hsum, had2 ((3 / 4 : ℝ) • x.val.2)]
    apply E8Compact.ext; apply Prod.ext
    · rfl
    · ext k; simp only [Pi.smul_apply, smul_eq_mul]; ring
  conv_lhs => rw [hsplit]
  rw [map_add, hP_so16, zero_add, hP_spin]

private lemma so16_proj34 (M : so16Submodule) :
    ⁅so16LieElem 2 4, ⁅so16LieElem 1 3, ⁅so16LieElem 0 2,
      ⟨(M, 0)⟩ + ⁅so16LieElem 0 1, ⁅so16LieElem 0 1, ⟨(M, 0)⟩⁆⁆⁆⁆⁆ =
      (M.1 0 1) • so16LieElem 3 4 := by
  let ad (i j : Fin 16) : E8Compact →ₗ[ℝ] E8Compact := LieAlgebra.ad ℝ E8Compact (so16LieElem i j)
  let Q : E8Compact →ₗ[ℝ] E8Compact :=
    (ad 2 4).comp ((ad 1 3).comp ((ad 0 2).comp (LinearMap.id + (ad 0 1).comp (ad 0 1))))
  change Q ⟨(M, 0)⟩ = (M.1 0 1) • so16LieElem 3 4
  have helem : ∀ a b : Fin 16, Q (so16LieElem a b) =
      (if a = 0 ∧ b = 1 then (1 : ℝ) else 0) • so16LieElem 3 4 -
      (if a = 1 ∧ b = 0 then (1 : ℝ) else 0) • so16LieElem 3 4 := fun a b ↦ by
    change ⁅so16LieElem 2 4, ⁅so16LieElem 1 3, ⁅so16LieElem 0 2,
      so16LieElem a b + ⁅so16LieElem 0 1, ⁅so16LieElem 0 1, so16LieElem a b⁆⁆⁆⁆⁆ = _
    -- Step 1: evaluate `so16LieElem a b + ⁅01, ⁅01, so16LieElem a b⁆⁆`:
    by_cases ha01 : a = 0 ∨ a = 1
    · by_cases hb01 : b = 0 ∨ b = 1
      · rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl
        · simp
        · -- `(a, b) = (0, 1)`:
          simp only [lie_self, lie_zero, add_zero, and_self, ↓reduceIte,
            show ¬ ((0 : Fin 16) = 1 ∧ (1 : Fin 16) = 0) by decide, zero_smul, sub_zero, one_smul]
          -- Use explicit `bracket_so16LieElem` without `decide +kernel` on ℝ:
          have s1' : ⁅so16LieElem 0 2, so16LieElem 0 1⁆ = so16LieElem 1 2 := by
            rw [bracket_so16LieElem]
            simp only [show ¬ ((2 : Fin 16) = 0) by decide, show ((0 : Fin 16) = 0) from rfl,
              show ¬ ((2 : Fin 16) = 1) by decide, show ¬ ((0 : Fin 16) = 1) by decide,
              ↓reduceIte, zero_smul, one_smul, zero_sub, sub_zero, add_zero]
            apply E8Compact.ext; apply Prod.ext
            · simp [Submodule.coe_neg, so16Elem_swap 2 1]
            · simp [so16LieElem]
          have s2' : ⁅so16LieElem 1 3, so16LieElem 1 2⁆ = so16LieElem 2 3 := by
            rw [bracket_so16LieElem]
            simp only [show ¬ ((3 : Fin 16) = 1) by decide, show ((1 : Fin 16) = 1) from rfl,
              show ¬ ((3 : Fin 16) = 2) by decide, show ¬ ((1 : Fin 16) = 2) by decide,
              ↓reduceIte, zero_smul, one_smul, zero_sub, sub_zero, add_zero]
            apply E8Compact.ext; apply Prod.ext
            · simp [Submodule.coe_neg, so16Elem_swap 3 2]
            · simp [so16LieElem]
          have s3' : ⁅so16LieElem 2 4, so16LieElem 2 3⁆ = so16LieElem 3 4 := by
            rw [bracket_so16LieElem]
            simp only [show ¬ ((4 : Fin 16) = 2) by decide, show ((2 : Fin 16) = 2) from rfl,
              show ¬ ((4 : Fin 16) = 3) by decide, show ¬ ((2 : Fin 16) = 3) by decide,
              ↓reduceIte, zero_smul, one_smul, zero_sub, sub_zero, add_zero]
            apply E8Compact.ext; apply Prod.ext
            · simp [Submodule.coe_neg, so16Elem_swap 4 3]
            · simp [so16LieElem]
          rw [s1', s2', s3']
        · -- `(a, b) = (1, 0)`:
          have hsw : so16LieElem 1 0 = -so16LieElem 0 1 := so16LieElem_swap_eq 0 1
          simp only [show ¬ ((1 : Fin 16) = 0 ∧ (0 : Fin 16) = 1) by decide, and_self, ↓reduceIte,
            zero_smul, one_smul, zero_sub]
          rw [hsw, lie_neg, lie_self, neg_zero, lie_zero, add_zero, lie_neg, lie_neg, lie_neg]
          congr 1
          have s1' : ⁅so16LieElem 0 2, so16LieElem 0 1⁆ = so16LieElem 1 2 := by
            rw [bracket_so16LieElem]
            simp only [show ¬ ((2 : Fin 16) = 0) by decide, show ((0 : Fin 16) = 0) from rfl,
              show ¬ ((2 : Fin 16) = 1) by decide, show ¬ ((0 : Fin 16) = 1) by decide,
              ↓reduceIte, zero_smul, one_smul, zero_sub, sub_zero, add_zero]
            apply E8Compact.ext; apply Prod.ext
            · simp [Submodule.coe_neg, so16Elem_swap 2 1]
            · simp [so16LieElem]
          have s2' : ⁅so16LieElem 1 3, so16LieElem 1 2⁆ = so16LieElem 2 3 := by
            rw [bracket_so16LieElem]
            simp only [show ¬ ((3 : Fin 16) = 1) by decide, show ((1 : Fin 16) = 1) from rfl,
              show ¬ ((3 : Fin 16) = 2) by decide, show ¬ ((1 : Fin 16) = 2) by decide,
              ↓reduceIte, zero_smul, one_smul, zero_sub, sub_zero, add_zero]
            apply E8Compact.ext; apply Prod.ext
            · simp [Submodule.coe_neg, so16Elem_swap 3 2]
            · simp [so16LieElem]
          have s3' : ⁅so16LieElem 2 4, so16LieElem 2 3⁆ = so16LieElem 3 4 := by
            rw [bracket_so16LieElem]
            simp only [show ¬ ((4 : Fin 16) = 2) by decide, show ((2 : Fin 16) = 2) from rfl,
              show ¬ ((4 : Fin 16) = 3) by decide, show ¬ ((2 : Fin 16) = 3) by decide,
              ↓reduceIte, zero_smul, one_smul, zero_sub, sub_zero, add_zero]
            apply E8Compact.ext; apply Prod.ext
            · simp [Submodule.coe_neg, so16Elem_swap 4 3]
            · simp [so16LieElem]
          rw [s1', s2', s3']
        · simp
      · -- `a ∈ {0, 1}`, `b ∉ {0, 1}`: `id + ad01^2 = 0`!
        push Not at hb01
        rcases hb01 with ⟨hb0, hb1⟩
        have hf1 : ¬ (a = 0 ∧ b = 1) := fun h ↦ hb1 h.2
        have hf2 : ¬ (a = 1 ∧ b = 0) := fun h ↦ hb0 h.2
        simp only [hf1, hf2, ↓reduceIte, zero_smul, sub_zero]
        rcases ha01 with rfl | rfl
        · have h1 : ⁅so16LieElem 0 1, so16LieElem 0 b⁆ = -so16LieElem 1 b := by
            rw [bracket_so16LieElem]
            simp [hb0, hb1, Ne.symm hb0, Ne.symm hb1, show ¬ ((1 : Fin 16) = 0) by decide]
          have h2 : ⁅so16LieElem 0 1, so16LieElem 1 b⁆ = so16LieElem 0 b := by
            rw [bracket_so16LieElem]
            simp [hb0, hb1, Ne.symm hb0, Ne.symm hb1, show ¬ ((0 : Fin 16) = 1) by decide]
          rw [h1, lie_neg, h2, add_neg_cancel, lie_zero, lie_zero, lie_zero]
        · have h1 : ⁅so16LieElem 0 1, so16LieElem 1 b⁆ = so16LieElem 0 b := by
            rw [bracket_so16LieElem]
            simp [hb0, hb1, Ne.symm hb0, Ne.symm hb1, show ¬ ((0 : Fin 16) = 1) by decide]
          have h2 : ⁅so16LieElem 0 1, so16LieElem 0 b⁆ = -so16LieElem 1 b := by
            rw [bracket_so16LieElem]
            simp [hb0, hb1, Ne.symm hb0, Ne.symm hb1, show ¬ ((1 : Fin 16) = 0) by decide]
          rw [h1, h2, add_neg_cancel, lie_zero, lie_zero, lie_zero]
    · push Not at ha01
      rcases ha01 with ⟨ha0, ha1⟩
      have hf1 : ¬ (a = 0 ∧ b = 1) := fun h ↦ ha0 h.1
      have hf2 : ¬ (a = 1 ∧ b = 0) := fun h ↦ ha1 h.1
      simp only [hf1, hf2, ↓reduceIte, zero_smul, sub_zero]
      by_cases hb01 : b = 0 ∨ b = 1
      · rcases hb01 with rfl | rfl
        · have hsw : so16LieElem a 0 = -so16LieElem 0 a := so16LieElem_swap_eq 0 a
          have h1 : ⁅so16LieElem 0 1, so16LieElem 0 a⁆ = -so16LieElem 1 a := by
            rw [bracket_so16LieElem]
            simp [ha0, ha1, Ne.symm ha0, Ne.symm ha1, show ¬ ((1 : Fin 16) = 0) by decide]
          have h2 : ⁅so16LieElem 0 1, so16LieElem 1 a⁆ = so16LieElem 0 a := by
            rw [bracket_so16LieElem]
            simp [ha0, ha1, Ne.symm ha0, Ne.symm ha1, show ¬ ((0 : Fin 16) = 1) by decide]
          rw [hsw, lie_neg, h1, neg_neg, h2, neg_add_cancel, lie_zero, lie_zero, lie_zero]
        · have hsw : so16LieElem a 1 = -so16LieElem 1 a := so16LieElem_swap_eq 1 a
          have h1 : ⁅so16LieElem 0 1, so16LieElem 1 a⁆ = so16LieElem 0 a := by
            rw [bracket_so16LieElem]
            simp [ha0, ha1, Ne.symm ha0, Ne.symm ha1, show ¬ ((0 : Fin 16) = 1) by decide]
          have h2 : ⁅so16LieElem 0 1, so16LieElem 0 a⁆ = -so16LieElem 1 a := by
            rw [bracket_so16LieElem]
            simp [ha0, ha1, Ne.symm ha0, Ne.symm ha1, show ¬ ((1 : Fin 16) = 0) by decide]
          rw [hsw, lie_neg, h1, lie_neg, h2, neg_neg, neg_add_cancel, lie_zero, lie_zero, lie_zero]
      · -- `a ∉ {0, 1}` AND `b ∉ {0, 1}`:
        push Not at hb01
        rcases hb01 with ⟨hb0, hb1⟩
        have h01_z : ⁅so16LieElem 0 1, so16LieElem a b⁆ = 0 := by
          rw [bracket_so16LieElem]; simp [Ne.symm ha0, Ne.symm ha1, Ne.symm hb0, Ne.symm hb1]
        rw [h01_z, lie_zero, add_zero]
        -- Now evaluate `⁅24, ⁅13, ⁅02, so16LieElem a b⁆⁆⁆` for `a, b ∉ {0, 1}`:
        by_cases ha2 : a = 2
        · subst ha2
          by_cases hb2 : b = 2
          · subst hb2; simp
          · have h02 : ⁅so16LieElem 0 2, so16LieElem 2 b⁆ = so16LieElem 0 b := by
              rw [bracket_so16LieElem]
              simp [hb0, hb2, Ne.symm hb0, Ne.symm hb2, show ¬ ((0 : Fin 16) = 2) by decide]
            rw [h02]
            by_cases hb3 : b = 3
            · subst hb3
              have h13 : ⁅so16LieElem 1 3, so16LieElem 0 3⁆ = -so16LieElem 1 0 := by
                rw [bracket_so16LieElem]
                simp [show ¬ ((3 : Fin 16) = 0) by decide, show ¬ ((1 : Fin 16) = 0) by decide,
                  show ¬ ((1 : Fin 16) = 3) by decide]
              have h24 : ⁅so16LieElem 2 4, so16LieElem 1 0⁆ = 0 := by
                rw [bracket_so16LieElem]; simp
              rw [h13, lie_neg, h24, neg_zero]
            · have h13 : ⁅so16LieElem 1 3, so16LieElem 0 b⁆ = 0 := by
                rw [bracket_so16LieElem]; simp [Ne.symm hb1, Ne.symm hb3]
              rw [h13, lie_zero]
        · by_cases hb2 : b = 2
          · subst hb2
            have h02 : ⁅so16LieElem 0 2, so16LieElem a 2⁆ = -so16LieElem 0 a := by
              rw [bracket_so16LieElem]; simp [Ne.symm ha2, Ne.symm ha0]
            rw [h02, lie_neg, lie_neg]
            by_cases ha3 : a = 3
            · subst ha3
              have h13 : ⁅so16LieElem 1 3, so16LieElem 0 3⁆ = -so16LieElem 1 0 := by
                rw [bracket_so16LieElem]
                simp [show ¬ ((3 : Fin 16) = 0) by decide, show ¬ ((1 : Fin 16) = 0) by decide,
                  show ¬ ((1 : Fin 16) = 3) by decide]
              have h24 : ⁅so16LieElem 2 4, so16LieElem 1 0⁆ = 0 := by
                rw [bracket_so16LieElem]; simp
              rw [h13, lie_neg, h24, neg_zero, neg_zero]
            · have h13 : ⁅so16LieElem 1 3, so16LieElem 0 a⁆ = 0 := by
                rw [bracket_so16LieElem]; simp [Ne.symm ha1, Ne.symm ha3]
              rw [h13, lie_zero, neg_zero]
          · have h02 : ⁅so16LieElem 0 2, so16LieElem a b⁆ = 0 := by
              rw [bracket_so16LieElem]; simp [Ne.symm ha0, Ne.symm ha2, Ne.symm hb0, Ne.symm hb2]
            rw [h02, lie_zero, lie_zero]
  rw [e8Compact_so16_eq_half_sum M]
  simp only [map_smul, map_sum, helem, smul_sub, Finset.sum_sub_distrib, smul_smul]
  have p1 : (∑ a : Fin 16, ∑ b : Fin 16,
      (M.1 a b * if a = 0 ∧ b = 1 then (1 : ℝ) else 0) • so16LieElem 3 4) =
      (M.1 0 1) • so16LieElem 3 4 := by
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have p2 : (∑ a : Fin 16, ∑ b : Fin 16,
      (M.1 a b * if a = 1 ∧ b = 0 then (1 : ℝ) else 0) • so16LieElem 3 4) =
      -(M.1 0 1) • so16LieElem 3 4 := by
    rw [Finset.sum_eq_single 1]
    · rw [Finset.sum_eq_single 0]
      · simp [so16_skew_entry M 0 1]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [p1, p2]
  module

/-- **EJ4a (`e8Compact_ideal_dichotomy`):** Every Lie ideal `J : LieIdeal ℝ E8Compact` is `⊥` or `⊤`. -/
theorem e8Compact_ideal_dichotomy (J : LieIdeal ℝ E8Compact) : J = ⊥ ∨ J = ⊤ := by
  classical
  by_cases hbot : J = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ x : E8Compact, x ∈ J ∧ x ≠ 0 := by
      by_contra hall; push Not at hall; apply hbot; rw [eq_bot_iff]
      intro x hx; rw [LieSubmodule.mem_bot]; exact hall x hx
    rcases hex with ⟨x, hx_mem, hx_ne⟩
    -- Step 1: Project `x` onto its spinor and `𝔰𝔬(16)` parts in `J`:
    have hP_mem : ⁅so16LieElem 0 1, ⁅so16LieElem 0 1,
        ⁅so16LieElem 0 1, ⁅so16LieElem 0 1, x⁆⁆ + x⁆⁆ ∈ J :=
      J.lie_mem (J.lie_mem (J.add_mem (J.lie_mem (J.lie_mem hx_mem)) hx_mem))
    rw [ad4_add_ad2_J01 x] at hP_mem
    have hspin_mem : (⟨(0, x.val.2)⟩ : E8Compact) ∈ J := by
      have hsc := J.smul_mem (-16 / 3 : ℝ) hP_mem
      have heq : (-16 / 3 : ℝ) • (⟨(0, (-3 / 16 : ℝ) • x.val.2)⟩ : E8Compact) = ⟨(0, x.val.2)⟩ := by
        apply E8Compact.ext; apply Prod.ext
        · simp
        · ext k; simp only [e8Compact_smul_val, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring
      rwa [heq] at hsc
    have hso_mem : (⟨(x.val.1, 0)⟩ : E8Compact) ∈ J := by
      have hsub := J.sub_mem hx_mem hspin_mem
      have heq : x - (⟨(0, x.val.2)⟩ : E8Compact) = ⟨(x.val.1, 0)⟩ := by
        apply E8Compact.ext; apply Prod.ext <;> simp
      rwa [heq] at hsub
    -- Step 2: Obtain a nonzero pure spinor `⟨(0, φ)⟩ ∈ J`:
    have hex_spin : ∃ φ : (Fin 8 × Fin 16) → ℝ, (⟨(0, φ)⟩ : E8Compact) ∈ J ∧ φ ≠ 0 := by
      by_cases hψ : x.val.2 ≠ 0
      · exact ⟨x.val.2, hspin_mem, hψ⟩
      · push Not at hψ
        have hA_ne : x.val.1 ≠ 0 := by
          intro hA0; apply hx_ne
          apply E8Compact.ext; exact Prod.ext hA0 hψ
        -- If `∀ k, e8SpinorAct x.val.1.1 (Pi.single k 1) = 0`, then `32 * ‖A‖^2 = 0`, impossible!
        have hex_k : ∃ k : Fin 8 × Fin 16, e8SpinorAct x.val.1.1 (Pi.single k 1) ≠ 0 := by
          by_contra hall_k; push Not at hall_k
          have hAx_ne : (⟨(x.val.1, 0)⟩ : E8Compact) ≠ 0 := by
            intro hz; exact hA_ne (congr_arg (fun u : E8Compact ↦ u.val.1) hz)
          let MA : Matrix (Fin 8 × Fin 16) (Fin 8 × Fin 16) ℝ :=
            (1 / 2 : ℝ) • ∑ a : Fin 16, ∑ b : Fin 16, x.val.1.1 a b • e8SpinorGen a b
          have hMA_zero : MA = 0 := by
            ext m k
            have hk0 := congr_fun (hall_k k) m
            unfold e8SpinorAct Matrix.mulVec dotProduct at hk0
            simp only [Pi.smul_apply, Finset.sum_apply, Pi.zero_apply, Pi.single_apply,
              mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk0
            dsimp [MA]
            simp only [Matrix.smul_apply, Matrix.sum_apply]
            exact hk0
          have htr0 : (MA * MA).trace = 0 := by rw [hMA_zero, mul_zero, Matrix.trace_zero]
          have htr_val : (MA * MA).trace =
              -16 * ∑ c : Fin 16, ∑ d : Fin 16, x.val.1.1 c d * x.val.1.1 c d := by
            dsimp [MA]
            simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Finset.sum_mul,
              Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum, e8SpinorGen_trace_mul, smul_eq_mul]
            have hpull : (∑ c : Fin 16, ∑ d : Fin 16, ∑ a : Fin 16, ∑ b : Fin 16,
                (1 / 2 : ℝ) * (x.val.1.1 c d * (1 / 2) * (x.val.1.1 a b * (-32 *
                  ((if a = c ∧ b = d then (1 : ℝ) else 0) - (if a = d ∧ b = c then (1 : ℝ) else 0)))))) =
                (1 / 4 : ℝ) * ∑ c : Fin 16, ∑ d : Fin 16, ∑ a : Fin 16, ∑ b : Fin 16,
                  x.val.1.1 c d * (x.val.1.1 a b * (-32 *
                    ((if a = c ∧ b = d then (1 : ℝ) else 0) - (if a = d ∧ b = c then (1 : ℝ) else 0)))) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
            have hcd : ∀ c d : Fin 16,
                (∑ a : Fin 16, ∑ b : Fin 16,
                  x.val.1.1 c d * (x.val.1.1 a b * (-32 * ((if a = c ∧ b = d then (1 : ℝ) else 0) -
                    (if a = d ∧ b = c then (1 : ℝ) else 0))))) =
                  -64 * (x.val.1.1 c d * x.val.1.1 c d) := fun c d ↦ by
              have hs : ∀ a b : Fin 16,
                  x.val.1.1 c d * (x.val.1.1 a b * (-32 * ((if a = c ∧ b = d then (1 : ℝ) else 0) -
                    (if a = d ∧ b = c then (1 : ℝ) else 0)))) =
                  (if a = c ∧ b = d then -32 * (x.val.1.1 a b * x.val.1.1 c d) else 0) +
                  (if a = d ∧ b = c then 32 * (x.val.1.1 a b * x.val.1.1 c d) else 0) := fun a b ↦ by
                split_ifs <;> ring
              simp_rw [hs, Finset.sum_add_distrib]
              have p1 : (∑ a : Fin 16, ∑ b : Fin 16,
                  if a = c ∧ b = d then -32 * (x.val.1.1 a b * x.val.1.1 c d) else 0) =
                  -32 * (x.val.1.1 c d * x.val.1.1 c d) := by
                rw [Finset.sum_eq_single c]
                · rw [Finset.sum_eq_single d]
                  · simp
                  · intro b _ hb; simp [hb]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
                · intro h; exact absurd (Finset.mem_univ _) h
              have p2 : (∑ a : Fin 16, ∑ b : Fin 16,
                  if a = d ∧ b = c then 32 * (x.val.1.1 a b * x.val.1.1 c d) else 0) =
                  -32 * (x.val.1.1 c d * x.val.1.1 c d) := by
                rw [Finset.sum_eq_single d]
                · rw [Finset.sum_eq_single c]
                  · simp [so16_skew_entry x.val.1 c d]
                  · intro b _ hb; simp [hb]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [p1, p2]; ring
            rw [hpull]
            simp_rw [hcd, ← Finset.mul_sum]; ring
          have hpos := e8Inner_pos_of_ne_zero hAx_ne
          unfold e8Inner at hpos
          simp only [zero_dotProduct, add_zero] at hpos
          linarith
        rcases hex_k with ⟨k, hk_ne⟩
        refine ⟨e8SpinorAct x.val.1.1 (Pi.single k 1), ?_, hk_ne⟩
        let xso : E8Compact := ⟨(x.val.1, 0)⟩
        let ek : E8Compact := ⟨(0, Pi.single k 1)⟩
        have hbr_mem : ⁅ek, xso⁆ ∈ J := J.lie_mem hso_mem
        have hbr_eq : ⁅ek, xso⁆ = -(⟨(0, e8SpinorAct x.val.1.1 (Pi.single k 1))⟩ : E8Compact) := by
          dsimp [ek, xso]
          apply E8Compact.ext; apply Prod.ext
          · apply Subtype.ext
            have hb0 : (e8SpinorBilin (Pi.single k 1) 0).1 = 0 := by
              change (e8SpinorBilinLin (Pi.single k 1) 0).1 = 0; rw [map_zero]; rfl
            simp only [e8Compact_lie_val, e8Compact_neg_val, Prod.fst_neg, Submodule.coe_neg,
              Submodule.coe_zero, neg_zero]
            change ((0 : Matrix (Fin 16) (Fin 16) ℝ) * x.val.1.1 - x.val.1.1 * 0) +
                (-1 : ℝ) • (e8SpinorBilin (Pi.single k 1) 0).1 = 0
            rw [hb0]; simp
          · have ha0 : e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) (0 : (Fin 8 × Fin 16) → ℝ) = 0 := by
              change e8SpinorActLin 0 0 = 0; rw [map_zero]
            change e8SpinorAct 0 0 - e8SpinorAct x.val.1.1 (Pi.single k 1) = _
            rw [ha0, zero_sub]; rfl
        rw [hbr_eq] at hbr_mem
        have hneg := J.neg_mem hbr_mem
        rwa [neg_neg] at hneg
    rcases hex_spin with ⟨φ, hφ_mem, hφ_ne⟩
    -- Step 3: Bracket `⟨(0, φ)⟩ ∈ J` with `⟨(0, Σ_{01} φ)⟩` to get `⟨(M, 0)⟩ ∈ J` with `M 0 1 ≠ 0`:
    let M : so16Submodule := e8SpinorBilin φ ((e8SpinorGen 0 1).mulVec φ)
    have hM_mem : (⟨(M, 0)⟩ : E8Compact) ∈ J := by
      have hbr : ⁅(⟨((0 : so16Submodule), (e8SpinorGen 0 1).mulVec φ)⟩ : E8Compact), ⟨(0, φ)⟩⁆ ∈ J :=
        J.lie_mem hφ_mem
      have heq : ⁅(⟨((0 : so16Submodule), (e8SpinorGen 0 1).mulVec φ)⟩ : E8Compact), ⟨(0, φ)⟩⁆ =
          (⟨(M, 0)⟩ : E8Compact) := by
        apply E8Compact.ext; apply Prod.ext
        · apply Subtype.ext
          have hsk := congr_arg Subtype.val (e8SpinorBilin_skew φ ((e8SpinorGen 0 1).mulVec φ))
          change ((0 : Matrix (Fin 16) (Fin 16) ℝ) * 0 - 0 * 0) +
            (-1 : ℝ) • (e8SpinorBilin ((e8SpinorGen 0 1).mulVec φ) φ).1 = M.1
          dsimp [M]; rw [hsk]; simp
        · have ha0 : ∀ u : (Fin 8 × Fin 16) → ℝ, e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) u = 0 :=
            fun u ↦ by change e8SpinorActLin 0 u = 0; rw [map_zero]; rfl
          change e8SpinorAct 0 φ - e8SpinorAct 0 ((e8SpinorGen 0 1).mulVec φ) = 0
          rw [ha0 φ, ha0 ((e8SpinorGen 0 1).mulVec φ), sub_self]
      rwa [heq] at hbr
    have hM01_ne : M.1 0 1 ≠ 0 := by
      dsimp [M]
      simp only [e8SpinorBilin, Matrix.of_apply,
        Matrix.mulVec_mulVec,
        (e8_128_clifford_so16_comm_and_killing60 (by decide : (0 : Fin 16) ≠ 1)).2.2.2.2.2.1,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_neg,
        dotProduct_smul, smul_eq_mul]
      have hpos : 0 < dotProduct φ φ := by
        have hne : (⟨(0, φ)⟩ : E8Compact) ≠ 0 := fun hz ↦
          hφ_ne (congr_arg (fun u : E8Compact ↦ u.val.2) hz)
        have hp := e8Inner_pos_of_ne_zero hne
        unfold e8Inner at hp; simpa [Submodule.coe_zero] using hp
      linarith
    -- Step 4: Project `⟨(M, 0)⟩ ∈ J` onto `so16LieElem 3 4 ∈ J`:
    have hproj_mem : ⁅so16LieElem 2 4, ⁅so16LieElem 1 3, ⁅so16LieElem 0 2,
        ⟨(M, 0)⟩ + ⁅so16LieElem 0 1, ⁅so16LieElem 0 1, ⟨(M, 0)⟩⁆⁆⁆⁆⁆ ∈ J :=
      J.lie_mem (J.lie_mem (J.lie_mem (J.add_mem hM_mem (J.lie_mem (J.lie_mem hM_mem)))))
    rw [so16_proj34 M] at hproj_mem
    have hj34_mem : so16LieElem 3 4 ∈ J := by
      have hsc := J.smul_mem (M.1 0 1)⁻¹ hproj_mem
      rwa [smul_smul, inv_mul_cancel₀ hM01_ne, one_smul] at hsc
    -- Step 5: Generate all `so16LieElem a b ∈ J` and all `⟨(0, χ)⟩ ∈ J`:
    have hj3_all : ∀ j : Fin 16, so16LieElem 3 j ∈ J := fun j ↦ by
      by_cases hj3 : j = 3
      · subst hj3; rw [show so16LieElem 3 3 = 0 by
          apply E8Compact.ext; apply Prod.ext; exact so16Elem_diag 3; rfl]
        exact J.zero_mem
      · by_cases hj4 : j = 4
        · subst hj4; exact hj34_mem
        · have hbr : ⁅so16LieElem 4 j, so16LieElem 3 4⁆ ∈ J := J.lie_mem hj34_mem
          have heq : ⁅so16LieElem 4 j, so16LieElem 3 4⁆ = -so16LieElem 3 j := by
            rw [bracket_so16LieElem]
            simp only [show ¬ (j = (3 : Fin 16)) from hj3, show ¬ ((4 : Fin 16) = 3) by decide,
              show ¬ (j = (4 : Fin 16)) from hj4, ↓reduceIte, zero_smul, one_smul, zero_sub, sub_zero, zero_add]
            apply E8Compact.ext; apply Prod.ext
            · simp only [so16LieElem_val, e8Compact_neg_val, Prod.fst_neg]
              exact so16Elem_swap 3 j
            · simp
          rw [heq] at hbr
          have hneg := J.neg_mem hbr
          rwa [neg_neg] at hneg
    have hall_elem : ∀ a b : Fin 16, so16LieElem a b ∈ J := fun a b ↦ by
      by_cases ha3 : a = 3
      · subst ha3; exact hj3_all b
      · by_cases hb3 : b = 3
        · subst hb3
          have hsw : so16LieElem a 3 = -so16LieElem 3 a := by
            apply E8Compact.ext; apply Prod.ext
            · simp only [so16LieElem_val, e8Compact_neg_val, Prod.fst_neg]
              exact so16Elem_swap 3 a
            · simp
          rw [hsw]; exact J.neg_mem (hj3_all a)
        · by_cases hab : a = b
          · subst hab
            rw [show so16LieElem a a = 0 by
              apply E8Compact.ext; apply Prod.ext; exact so16Elem_diag a; rfl]
            exact J.zero_mem
          · have hbr : ⁅so16LieElem a 3, so16LieElem 3 b⁆ ∈ J := J.lie_mem (hj3_all b)
            have heq : ⁅so16LieElem a 3, so16LieElem 3 b⁆ = so16LieElem a b := by
              rw [bracket_so16LieElem]
              simp [ha3, Ne.symm hb3, hab]
            rwa [heq] at hbr
    have hall_so : ∀ B : so16Submodule, (⟨(B, 0)⟩ : E8Compact) ∈ J := fun B ↦ by
      rw [e8Compact_so16_eq_half_sum B]
      exact J.smul_mem _ (J.sum_mem fun a _ ↦ J.sum_mem fun b _ ↦ J.smul_mem _ (hall_elem a b))
    have hall_spin : ∀ χ : (Fin 8 × Fin 16) → ℝ, (⟨(0, χ)⟩ : E8Compact) ∈ J := fun χ ↦ by
      have hj01 : so16LieElem 0 1 ∈ J := hall_elem 0 1
      let ech : E8Compact := ⟨(0, (4 : ℝ) • (e8SpinorGen 0 1).mulVec χ)⟩
      have hbr : ⁅ech, so16LieElem 0 1⁆ ∈ J := J.lie_mem hj01
      have heq : ⁅ech, so16LieElem 0 1⁆ = (⟨(0, χ)⟩ : E8Compact) := by
        dsimp [ech]
        apply E8Compact.ext; apply Prod.ext
        · apply Subtype.ext
          have hb0 : (e8SpinorBilin ((4 : ℝ) • (e8SpinorGen 0 1).mulVec χ) 0).1 = 0 := by
            change (e8SpinorBilinLin _ 0).1 = 0; rw [map_zero]; rfl
          change ((0 : Matrix (Fin 16) (Fin 16) ℝ) * (so16Elem 0 1).1 - (so16Elem 0 1).1 * 0) +
            (-1 : ℝ) • (e8SpinorBilin ((4 : ℝ) • (e8SpinorGen 0 1).mulVec χ) 0).1 = 0
          rw [hb0]; simp
        · have ha0 : e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) (0 : (Fin 8 × Fin 16) → ℝ) = 0 := by
            change e8SpinorActLin 0 0 = 0; rw [map_zero]
          change e8SpinorAct 0 0 - e8SpinorAct (so16Elem 0 1).1 ((4 : ℝ) • (e8SpinorGen 0 1).mulVec χ) = χ
          rw [ha0, zero_sub, show e8SpinorAct (so16Elem 0 1).1 ((4 : ℝ) • (e8SpinorGen 0 1).mulVec χ) =
              (4 : ℝ) • e8SpinorAct (so16Elem 0 1).1 ((e8SpinorGen 0 1).mulVec χ) by
              change e8SpinorActLin _ _ = _; rw [map_smul]; rfl,
            e8SpinorAct_so16Elem, Matrix.mulVec_mulVec,
            (e8_128_clifford_so16_comm_and_killing60 (by decide : (0 : Fin 16) ≠ 1)).2.2.2.2.2.1,
            Matrix.smul_mulVec, Matrix.one_mulVec]
          ext k; simp
      rwa [heq] at hbr
    rw [eq_top_iff]
    intro y _
    have hy : y = ⟨(y.val.1, 0)⟩ + ⟨(0, y.val.2)⟩ := by
      apply E8Compact.ext; apply Prod.ext <;> simp
    rw [hy]
    exact J.add_mem (hall_so y.val.1) (hall_spin y.val.2)

/-- **EJ4b (`instIsSimpleLieAlgebraE8Compact`):** Genuine Mathlib `LieAlgebra.IsSimple ℝ E8Compact` instance. -/
instance instIsSimpleLieAlgebraE8Compact : LieAlgebra.IsSimple ℝ E8Compact where
  eq_bot_or_eq_top := e8Compact_ideal_dichotomy
  non_abelian := by
    intro hab
    have hsub : Subsingleton E8Compact :=
      (LieAlgebra.IsKilling.isLieAbelian_iff_subsingleton ℝ E8Compact).mp hab
    have hne : so16LieElem 0 1 ≠ 0 := by
      intro hz
      have h01 := congr_fun (congr_fun (congr_arg (fun u : E8Compact ↦ u.val.1.1) hz) 0) 1
      simp [so16LieElem] at h01
    exact hne (hsub.elim _ _)

/-! ## Section 5 (`EJ5`): Split `E_{8(8)}` Indefinite Signature (`-60` vs. `+60`) & Abelian `ℝ^{248}` Refusal -/

private lemma e8SplitBasis_inl (p : UpperPair16) :
    e8SplitBasis (Sum.inl p) = ⟨(so16Elem p.1.1 p.1.2, 0)⟩ := by
  dsimp only [e8SplitBasis]
  rw [Module.Basis.coe_ofEquivFun]
  dsimp only
  rw [LinearEquiv.symm_apply_eq]
  ext idx; cases idx with
  | inl q =>
    unfold e8SplitCoordEquiv so16CoordEquiv
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, so16Elem_apply]
    by_cases h : q = p
    · subst h
      have hne : ¬ (q.1.1 = q.1.2 ∧ q.1.2 = q.1.1) := fun hc ↦ (ne_of_lt q.2) hc.1
      simp [hne]
    · have hne : (Sum.inl q : E8BasisIdx) ≠ Sum.inl p := fun hc ↦ h (Sum.inl.inj hc)
      have h1 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) :=
        fun ⟨c1, c2⟩ ↦ h (Subtype.ext (Prod.ext c1 c2))
      have h2 : ¬ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) :=
        fun ⟨c1, c2⟩ ↦ lt_asymm q.2 (by rw [c1, c2]; exact p.2)
      simp [h1, h2, Pi.single_eq_of_ne hne]
  | inr m =>
    unfold e8SplitCoordEquiv
    simp

private lemma e8SplitBasis_inr (k : Fin 8 × Fin 16) :
    e8SplitBasis (Sum.inr k) = ⟨(0, Pi.single k 1)⟩ := by
  dsimp only [e8SplitBasis]
  rw [Module.Basis.coe_ofEquivFun]
  dsimp only
  rw [LinearEquiv.symm_apply_eq]
  ext idx; cases idx with
  | inl q =>
    unfold e8SplitCoordEquiv so16CoordEquiv
    simp [Submodule.coe_zero]
  | inr m =>
    unfold e8SplitCoordEquiv
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr]
    by_cases h : m = k
    · subst h; simp
    · have hne : (Sum.inr m : E8BasisIdx) ≠ Sum.inr k := fun hc ↦ h (Sum.inr.inj hc)
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]

/-- **EJ5a (`e8Split_killingForm_indefinite`):** On split `E8Split` (`+ e8SpinorBilin`), the Killing form
    takes `-60` on `(so16Elem 0 1, 0)` and `+60` on `(0, e_{(0,0)})`. -/
theorem e8Split_killingForm_indefinite :
    ∃ u v : E8Split,
      killingForm ℝ E8Split u u = -60 ∧
      killingForm ℝ E8Split v v = 60 := by
  let u : E8Split := ⟨(so16Elem 0 1, 0)⟩
  let uC : E8Compact := ⟨(so16Elem 0 1, 0)⟩
  let k0 : Fin 8 × Fin 16 := (0, 0)
  let v : E8Split := ⟨(0, Pi.single k0 1)⟩
  refine ⟨u, v, ?_, ?_⟩
  · -- On `u = (so16Elem 0 1, 0)`, `ad u` has zero spinor bilinear part so `ad u ∘ ad u` agrees with `E8Compact`!
    have heq_u : killingForm ℝ E8Split u u = killingForm ℝ E8Compact uC uC := by
      rw [killingForm_apply_apply, killingForm_apply_apply,
        LinearMap.trace_eq_matrix_trace ℝ e8SplitBasis, LinearMap.trace_eq_matrix_trace ℝ e8CompactBasis,
        Matrix.trace, Matrix.trace]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply]
      have hrepr_sp : ∀ w : E8Split, e8SplitBasis.repr w idx = e8SplitCoordEquiv w idx := fun _ ↦ rfl
      have hrepr_cp : ∀ w : E8Compact, e8CompactBasis.repr w idx = e8CompactCoordEquiv w idx := fun _ ↦ rfl
      rw [hrepr_sp, hrepr_cp]
      have hb0 : ∀ φ : (Fin 8 × Fin 16) → ℝ, (e8SpinorBilin (0 : (Fin 8 × Fin 16) → ℝ) φ).1 = 0 := fun φ ↦ by
        change (e8SpinorBilinLin 0 φ).1 = 0; rw [map_zero]; rfl
      have hval_eq : ∀ (xS : E8Split) (xC : E8Compact), xS.val = xC.val →
          (⁅u, xS⁆ : E8Split).val = (⁅uC, xC⁆ : E8Compact).val := fun xS xC h ↦ by
        apply Prod.ext
        · apply Subtype.ext
          change ((so16Elem 0 1).1 * xS.val.1.1 - xS.val.1.1 * (so16Elem 0 1).1) +
              (1 : ℝ) • (e8SpinorBilin 0 xS.val.2).1 =
            ((so16Elem 0 1).1 * xC.val.1.1 - xC.val.1.1 * (so16Elem 0 1).1) +
              (-1 : ℝ) • (e8SpinorBilin 0 xC.val.2).1
          rw [hb0, hb0, h]; simp
        · change e8SpinorAct (so16Elem 0 1).1 xS.val.2 - e8SpinorAct xS.val.1.1 0 =
            e8SpinorAct (so16Elem 0 1).1 xC.val.2 - e8SpinorAct xC.val.1.1 0
          rw [h]
      have hb_eq : (e8SplitBasis idx).val = (e8CompactBasis idx).val := by
        cases idx with
        | inl p => rw [e8SplitBasis_inl, e8CompactBasis_inl]
        | inr k => rw [e8SplitBasis_inr, e8CompactBasis_inr]
      have h2 := hval_eq _ _ (hval_eq _ _ hb_eq)
      unfold e8SplitCoordEquiv e8CompactCoordEquiv
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, h2]
    rw [heq_u, e8Compact_killingForm_eq_neg_sixty]
    have hinn : e8Inner uC uC = 1 := by
      have hr := e8CompactBasis_repr_eq_inner uC (Sum.inl ⟨(0, 1), by decide⟩)
      rw [e8CompactBasis_inl ⟨(0, 1), by decide⟩] at hr
      dsimp [uC] at hr ⊢
      rw [← hr]
      change e8CompactCoordEquiv uC (Sum.inl ⟨(0, 1), by decide⟩) = 1
      unfold e8CompactCoordEquiv so16CoordEquiv
      simp [uC]
    rw [hinn]; norm_num
  · -- On `v = (0, e_{k0})`, `ad v ∘ ad v` is the exact NEGATION of `ad vC ∘ ad vC`!
    let vC : E8Compact := ⟨(0, Pi.single k0 1)⟩
    have heq_v : killingForm ℝ E8Split v v = -killingForm ℝ E8Compact vC vC := by
      rw [killingForm_apply_apply, killingForm_apply_apply,
        LinearMap.trace_eq_matrix_trace ℝ e8SplitBasis, LinearMap.trace_eq_matrix_trace ℝ e8CompactBasis,
        Matrix.trace, Matrix.trace, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply]
      have hrepr_sp : ∀ w : E8Split, e8SplitBasis.repr w idx = e8SplitCoordEquiv w idx := fun _ ↦ rfl
      have hrepr_cp : ∀ w : E8Compact, e8CompactBasis.repr w idx = e8CompactCoordEquiv w idx := fun _ ↦ rfl
      rw [hrepr_sp, hrepr_cp, ← Pi.neg_apply, ← map_neg]
      have ha0 : ∀ φ : (Fin 8 × Fin 16) → ℝ, e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) φ = 0 :=
        fun φ ↦ by change e8SpinorActLin 0 φ = 0; rw [map_zero]; rfl
      have had2_opp : ∀ (xS : E8Split) (xC : E8Compact), xS.val = xC.val →
          (⁅v, ⁅v, xS⁆⁆ : E8Split).val = (-(⁅vC, ⁅vC, xC⁆⁆ : E8Compact)).val := fun xS xC h ↦ by
        apply Prod.ext
        · apply Subtype.ext
          change ((0 : Matrix (Fin 16) (Fin 16) ℝ) * _ - _ * (0 : Matrix (Fin 16) (Fin 16) ℝ)) +
              (1 : ℝ) • (e8SpinorBilin (Pi.single k0 1)
                (e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) xS.val.2 -
                  e8SpinorAct xS.val.1.1 (Pi.single k0 1))).1 =
            -(((0 : Matrix (Fin 16) (Fin 16) ℝ) * _ - _ * (0 : Matrix (Fin 16) (Fin 16) ℝ)) +
              (-1 : ℝ) • (e8SpinorBilin (Pi.single k0 1)
                (e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) xC.val.2 -
                  e8SpinorAct xC.val.1.1 (Pi.single k0 1))).1)
          rw [h]; simp
        · change e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) _ -
              e8SpinorActLin (((0 : Matrix (Fin 16) (Fin 16) ℝ) * xS.val.1.1 -
                xS.val.1.1 * (0 : Matrix (Fin 16) (Fin 16) ℝ)) +
                (1 : ℝ) • (e8SpinorBilin (Pi.single k0 1) xS.val.2).1) (Pi.single k0 1) =
            -(e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) _ -
              e8SpinorActLin (((0 : Matrix (Fin 16) (Fin 16) ℝ) * xC.val.1.1 -
                xC.val.1.1 * (0 : Matrix (Fin 16) (Fin 16) ℝ)) +
                (-1 : ℝ) • (e8SpinorBilin (Pi.single k0 1) xC.val.2).1) (Pi.single k0 1))
          rw [ha0, ha0, h]
          simp only [zero_mul, mul_zero, sub_self, zero_add, one_smul, neg_one_smul, map_neg,
            LinearMap.neg_apply, zero_sub, neg_neg]
      have hb_eq : (e8SplitBasis idx).val = (e8CompactBasis idx).val := by
        cases idx with
        | inl p => rw [e8SplitBasis_inl, e8CompactBasis_inl]
        | inr k => rw [e8SplitBasis_inr, e8CompactBasis_inr]
      have h2 := had2_opp _ _ hb_eq
      unfold e8SplitCoordEquiv e8CompactCoordEquiv
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, h2]
    rw [heq_v, e8Compact_killingForm_eq_neg_sixty]
    have hinn : e8Inner vC vC = 1 := by
      unfold e8Inner; simp [vC, Submodule.coe_zero]
    rw [hinn]; norm_num

/-- Dedicated `248`-dimensional abelian Lie algebra wrapper (`⁅x, y⁆ = 0`). -/
@[ext]
structure E8Abelian248 : Type where
  val : Fin 248 → ℝ

instance : Zero E8Abelian248 := ⟨⟨0⟩⟩
instance : Add E8Abelian248 := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg E8Abelian248 := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub E8Abelian248 := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ E8Abelian248 := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℤ E8Abelian248 := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℝ E8Abelian248 := ⟨fun r x ↦ ⟨r • x.val⟩⟩

instance : AddCommGroup E8Abelian248 where
  add_assoc a b c := E8Abelian248.ext (add_assoc a.val b.val c.val)
  zero_add a := E8Abelian248.ext (zero_add a.val)
  add_zero a := E8Abelian248.ext (add_zero a.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := E8Abelian248.ext (zero_smul ℕ a.val)
  nsmul_succ n a := E8Abelian248.ext (succ_nsmul a.val n)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := E8Abelian248.ext (zero_smul ℤ a.val)
  zsmul_succ' n a := E8Abelian248.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := E8Abelian248.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := E8Abelian248.ext (neg_add_cancel a.val)
  add_comm a b := E8Abelian248.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := E8Abelian248.ext (sub_eq_add_neg a.val b.val)

instance : Module ℝ E8Abelian248 where
  one_smul a := E8Abelian248.ext (one_smul ℝ a.val)
  mul_smul r s a := E8Abelian248.ext (mul_smul r s a.val)
  smul_zero r := E8Abelian248.ext (smul_zero r)
  smul_add r a b := E8Abelian248.ext (smul_add r a.val b.val)
  add_smul r s a := E8Abelian248.ext (add_smul r s a.val)
  zero_smul a := E8Abelian248.ext (zero_smul ℝ a.val)

instance : Bracket E8Abelian248 E8Abelian248 := ⟨fun _ _ ↦ 0⟩

instance : LieRing E8Abelian248 where
  add_lie _ _ _ := by change (0 : E8Abelian248) = 0 + 0; simp
  lie_add _ _ _ := by change (0 : E8Abelian248) = 0 + 0; simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by change (0 : E8Abelian248) = 0 + 0; simp

instance : LieAlgebra ℝ E8Abelian248 where
  lie_smul _ _ _ := by change (0 : E8Abelian248) = _ • 0; simp

@[simp] lemma e8Abelian248_zero_val : (0 : E8Abelian248).val = 0 := rfl

/-- **EJ5b (`not_isKilling_e8Abelian248`):** Abelian `ℝ^{248}` does not satisfy `LieAlgebra.IsKilling`. -/
theorem not_isKilling_e8Abelian248 : ¬ LieAlgebra.IsKilling ℝ E8Abelian248 := by
  intro hK
  let e0 : E8Abelian248 := ⟨Pi.single 0 1⟩
  have he0_ne : e0 ≠ 0 := by
    intro hz
    have h0 := congr_fun (congr_arg E8Abelian248.val hz) 0
    simp [e0] at h0
  have htop : e0 ∈ LieIdeal.killingCompl ℝ E8Abelian248 ⊤ := by
    rw [LieIdeal.mem_killingCompl]
    intro y _
    rw [killingForm_apply_apply]
    have had0 : LieAlgebra.ad ℝ E8Abelian248 y = 0 := by ext z; rfl
    rw [had0, LinearMap.zero_comp, map_zero]
  rw [hK.killingCompl_top_eq_bot, LieSubmodule.mem_bot] at htop
  exact he0_ne htop

end

end Aperanton.E8JacobiAndCompactKilling4D

#print axioms Aperanton.E8JacobiAndCompactKilling4D.octLeftInt_cayley_swap
#print axioms Aperanton.E8JacobiAndCompactKilling4D.octLeftInt_double_fierz
#print axioms Aperanton.E8JacobiAndCompactKilling4D.e8Spinor_fierz_jacobi
#print axioms Aperanton.E8JacobiAndCompactKilling4D.e8Bracket_leibniz
#print axioms Aperanton.E8JacobiAndCompactKilling4D.finrank_e8Compact
#print axioms Aperanton.E8JacobiAndCompactKilling4D.e8SpinorGen_trace_mul
#print axioms Aperanton.E8JacobiAndCompactKilling4D.e8Compact_killingForm_eq_neg_sixty
#print axioms Aperanton.E8JacobiAndCompactKilling4D.instIsKillingE8Compact
#print axioms Aperanton.E8JacobiAndCompactKilling4D.e8Compact_ideal_dichotomy
#print axioms Aperanton.E8JacobiAndCompactKilling4D.instIsSimpleLieAlgebraE8Compact
#print axioms Aperanton.E8JacobiAndCompactKilling4D.e8Split_killingForm_indefinite
#print axioms Aperanton.E8JacobiAndCompactKilling4D.not_isKilling_e8Abelian248
