/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExceptionalCompactLieGroups4D
import Batteries.Tactic.OpenPrivate

/-!
# The door of `Spin(9)` on the 26 of the compact group `F₄`

Page: `DOCS/III-HEXAPYLON-THE-SIX-GATES-PREREGISTRATION.md`, Addendum VII (G3-e).

## What this file holds

The public statements that `StandardModelGroupInSU5`, Part 6, draws from the construction of
`F4CompactGroup` in `ExceptionalCompactLieGroups4D`: the generators of the `𝔰𝔬(9)` of the indices
`7..15` as elements of `𝔣₄` (`f4Spin9Gen`), the 26 by its matrices (`f4Rep26`), four times the
matrix of each generator as an integer matrix (`f4Spin9Int`, `f4Rep26_spin9Gen`), the reality of
the matrices (`f4Rep26_map_conj`), the exponential of the matrix of an element of `𝔣₄` as the
matrix of an element of `F4CompactGroup` (`exists_f4CompactGroup_exp`), and the determinant of the
exponential of a matrix of trace zero (`det_exp_eq_one_of_trace_eq_zero`).

## Where the text stood, and why it stands here

The declarations below are, character for character, the 172 lines that `f805f17d18` wrote into
`ExceptionalCompactLieGroups4D`, at the end of its section `F4FundSection`. They keep their
namespace, `Aperanton.ExceptionalCompactLieGroups4D`, and so their full names.

At `0598f3b3bb`, 642 modules of the library import `ExceptionalCompactLieGroups4D`, directly or
through others (read from their import lines). Lake compiles a module again when the compiled
form of one of its imports, direct or not, has changed, and a declaration added to a module
changes its compiled form. In a module of its own the text is compiled once, and the compiled
form of `ExceptionalCompactLieGroups4D` stays the one those modules were compiled against.

The objects of `ExceptionalCompactLieGroups4D` that the statements name are private to that
module. They are reached here by `open private` (`Batteries.Tactic.OpenPrivate`), which gives a
private declaration of an imported module a name in the current scope and changes nothing in that
module. The options and the open namespaces are those in force at that place of
`ExceptionalCompactLieGroups4D`.
-/

set_option autoImplicit false

namespace Aperanton.ExceptionalCompactLieGroups4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators Matrix Kronecker Nat
open Aperanton Aperanton.AllCompactSimpleLieGroups Aperanton.CompactSimpleGaugeData4D
open Aperanton.ExceptionalAndSpinMatrixGroups4D Aperanton.E8JacobiAndCompactKilling4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.MonopoleFreeOpenCylinder4D

open private bos_mem_f4 bracket_e8Bos bracket_e8Bos_spin det_exp_smul_eq_one_of_trace_zero
  e8Inner_bos_left e8Inner_spin_left e8Inner_zero_left_ex e8Inner_zero_right_ex
  e8SpinorGen_ge7_ge7_ex exp_mem_f4AmbSubgroup f4AmbSubgroup f4FundBasis f4FundRho
  f4FundRho_irred_and_schur f4FundRho_lie f4FundRho_skew f4FundRho_trace_zero f4RawVec
  f4RawVec_eq0 f4RawVec_eq1 f4RawVec_eq2 f4RawVec_eq3 lie_e8Bos_disjoint repExp s9IntEx
  from Aperanton.ExceptionalCompactLieGroups4D

noncomputable section

set_option maxSynthPendingDepth 6

/-!
### The door of `Spin(9)` on the 26 (2026-12-17)

Public statements for `StandardModelGroupInSU5`, Part 6: the generators of the `𝔰𝔬(9)` of the
indices `7..15` as elements of `𝔣₄`, the 26 by its matrices, four times the matrix of each
generator as an integer matrix, the reality of the matrices, the exponential of the matrix of an
element of `𝔣₄` as the matrix of an element of `F4CompactGroup`, and the determinant of the
exponential of a matrix of trace zero.
-/

/-- The generator `E_{p+7, q+7} - E_{q+7, p+7}` of the `𝔰𝔬(9)` of the indices `7..15`, in `𝔣₄`. -/
def f4Spin9Gen (p q : Fin 9) : AdjointCompactSimpleGroup4D.f4Subalgebra :=
  ⟨AdjointCompactSimpleGroup4D.e8BosElem ⟨p.val + 7, by omega⟩ ⟨q.val + 7, by omega⟩,
    bos_mem_f4 (Nat.le_add_left 7 p.val) (Nat.le_add_left 7 q.val)⟩

/-- The 26 of `𝔣₄`, by its matrices. -/
def f4Rep26 : AdjointCompactSimpleGroup4D.f4Subalgebra →ₗ[ℝ] Matrix (Fin 26) (Fin 26) ℂ :=
  f4FundRho

/-- The place among the nine vectors `e8BosElem 0 μ`, `7 ≤ μ`, of an index of the 26 below ten
other than one: `0 ↦ 0` and `k ↦ k - 1`. -/
def f4VecIdx (k : ℕ) : ℕ := if k = 0 then 0 else k - 1

/-- The matrix `f4Spin9Int p q` below, with the matrix `K` on the sixteen spinors as a parameter:
`K` on the spinors, four times the generator of the rotations on the nine vectors, and zero at the
fixed vector. -/
def f4Spin9IntOf (K : Matrix (Fin 16) (Fin 16) ℤ) (p q : Fin 9) : Matrix (Fin 26) (Fin 26) ℤ :=
  Matrix.of fun i j =>
    if hi : i.val < 10 then
      if j.val < 10 then
        if i.val = 1 ∨ j.val = 1 then 0
        else 4 * ((if f4VecIdx i.val = p.val ∧ f4VecIdx j.val = q.val then 1 else 0)
              - (if f4VecIdx i.val = q.val ∧ f4VecIdx j.val = p.val then 1 else 0))
      else 0
    else
      if hj : j.val < 10 then 0
      else K ⟨i.val - 10, by omega⟩ ⟨j.val - 10, by omega⟩

/-- Four times the matrix of `f4Spin9Gen p q` on the 26, in integers: on the spinors the
commutator of the two Majorana matrices. -/
def f4Spin9Int (p q : Fin 9) : Matrix (Fin 26) (Fin 26) ℤ :=
  f4Spin9IntOf (maj9Int p * maj9Int q - maj9Int q * maj9Int p) p q

private lemma f4RawVec_vec {k : Fin 26} (h1 : k.val ≠ 1) (h10 : k.val < 10) :
    f4RawVec k = AdjointCompactSimpleGroup4D.e8BosElem 0
      ⟨f4VecIdx k.val + 7, by unfold f4VecIdx; split_ifs <;> omega⟩ := by
  by_cases h0 : k.val = 0
  · rw [f4RawVec_eq0 h0]; congr 1; ext; simp [f4VecIdx, h0]
  · rw [f4RawVec_eq2 h0 h1 h10]; congr 1; ext; simp only [f4VecIdx, h0, ↓reduceIte]; omega

private lemma inner_bos0_lie_bos_bos0 {a b c c' : Fin 16} (ha : 7 ≤ a.val) (hb : 7 ≤ b.val)
    (hc : 7 ≤ c.val) (hc' : 7 ≤ c'.val) :
    e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 0 c')
        ⁅AdjointCompactSimpleGroup4D.e8BosElem a b, AdjointCompactSimpleGroup4D.e8BosElem 0 c⁆
      = (if c' = a ∧ c = b then 1 else 0) - (if c' = b ∧ c = a then 1 else 0) := by
  have h0c' : (0 : Fin 16) < c' := Fin.lt_def.mpr (by simp; omega)
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hc
  have hc'0 : c' ≠ 0 := fun h ↦ by simp [h] at hc'
  rw [bracket_e8Bos a b 0 c]
  rw [e8Inner_bos_left h0c']
  simp only [AdjointCompactSimpleGroup4D.e8BosElem]
  by_cases h1 : b = c <;> by_cases h2 : a = c <;> by_cases h3 : c' = a <;> by_cases h4 : c' = b <;>
    simp_all [eq_comm]

private lemma lie_bos_ge7_j6 {a b : Fin 16} (ha : 7 ≤ a.val) (hb : 7 ≤ b.val) :
    ⁅AdjointCompactSimpleGroup4D.e8BosElem a b, AdjointCompactSimpleGroup4D.j6Elem⁆ = 0 := by
  have hd : ∀ c d : Fin 16, c.val < 7 → d.val < 7 →
      ⁅AdjointCompactSimpleGroup4D.e8BosElem a b,
        AdjointCompactSimpleGroup4D.e8BosElem c d⁆ = 0 := fun c d hc hd ↦
    lie_e8Bos_disjoint (fun h ↦ by rw [h] at hb; omega) (fun h ↦ by rw [h] at ha; omega)
      (fun h ↦ by rw [h] at hb; omega) (fun h ↦ by rw [h] at ha; omega)
  unfold AdjointCompactSimpleGroup4D.j6Elem
  rw [lie_sub, lie_add, hd 1 2 (by decide) (by decide), hd 3 4 (by decide) (by decide),
    hd 5 6 (by decide) (by decide)]
  simp

private lemma inner_spin_lie_bos_bos0 {a b c : Fin 16} (k : Fin 8 × Fin 16) :
    e8Inner (AdjointCompactSimpleGroup4D.e8SpinElem k)
        ⁅AdjointCompactSimpleGroup4D.e8BosElem a b, AdjointCompactSimpleGroup4D.e8BosElem 0 c⁆
      = 0 := by
  rw [bracket_e8Bos a b 0 c, e8Inner_spin_left]
  simp only [AdjointCompactSimpleGroup4D.e8BosElem, e8Compact_add_val, e8Compact_sub_val,
    e8Compact_smul_val, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_zero, sub_zero, add_zero,
    Pi.zero_apply]

private lemma inner_bos0_lie_bos_spin {a b c' : Fin 16} (hab : a ≠ b) (hc' : 7 ≤ c'.val)
    (k : Fin 8 × Fin 16) :
    e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 0 c')
        ⁅AdjointCompactSimpleGroup4D.e8BosElem a b, AdjointCompactSimpleGroup4D.e8SpinElem k⁆
      = 0 := by
  have h0c' : (0 : Fin 16) < c' := Fin.lt_def.mpr (by simp; omega)
  rw [bracket_e8Bos_spin hab k, e8Inner_bos_left h0c']
  rfl

/-- **The door of `Spin(9)` on the 26.** Four times the matrix on the 26 of the generator
`E_{p+7, q+7} - E_{q+7, p+7}` of `𝔰𝔬(9) ⊂ 𝔣₄` is the integer matrix `f4Spin9Int p q`: the matrix
`4 (E_{pq} - E_{qp})` on the nine vectors `e8BosElem 0 μ`, zero on `j6Elem`, the commutator of the
Majorana matrices `maj9Int p`, `maj9Int q` on the sixteen spinors. -/
theorem f4Rep26_spin9Gen (p q : Fin 9) (hpq : p ≠ q) :
    (4 : ℂ) • f4Rep26 (f4Spin9Gen p q) = (f4Spin9Int p q).map (Int.cast : ℤ → ℂ) := by
  have ha : 7 ≤ (⟨p.val + 7, by omega⟩ : Fin 16).val := Nat.le_add_left 7 _
  have hb : 7 ≤ (⟨q.val + 7, by omega⟩ : Fin 16).val := Nat.le_add_left 7 _
  have hab : (⟨p.val + 7, by omega⟩ : Fin 16) ≠ ⟨q.val + 7, by omega⟩ := fun h ↦
    hpq (Fin.ext (by have := congrArg Fin.val h; simpa using this))
  have key : ∀ i j : Fin 26,
      (4 : ℝ) * e8Inner (f4RawVec i)
          ⁅AdjointCompactSimpleGroup4D.e8BosElem ⟨p.val + 7, by omega⟩ ⟨q.val + 7, by omega⟩,
            f4RawVec j⁆ = ((f4Spin9Int p q i j : ℤ) : ℝ) := by
    intro i j
    by_cases hj1 : j.val = 1
    · rw [f4RawVec_eq1 hj1, lie_smul, lie_bos_ge7_j6 ha hb, smul_zero, e8Inner_zero_right_ex]
      simp [f4Spin9Int, f4Spin9IntOf, hj1]
    by_cases hi1 : i.val = 1
    · have hsk := e8Compact_ad_skew
        (AdjointCompactSimpleGroup4D.e8BosElem ⟨p.val + 7, by omega⟩ ⟨q.val + 7, by omega⟩)
        (f4RawVec i) (f4RawVec j)
      rw [f4RawVec_eq1 hi1, lie_smul, lie_bos_ge7_j6 ha hb, smul_zero, e8Inner_zero_left_ex,
        zero_add] at hsk
      rw [f4RawVec_eq1 hi1, hsk]
      simp [f4Spin9Int, f4Spin9IntOf, hi1]
    by_cases hj : j.val < 10
    · rw [f4RawVec_vec hj1 hj]
      by_cases hi : i.val < 10
      · rw [f4RawVec_vec hi1 hi, inner_bos0_lie_bos_bos0 ha hb (Nat.le_add_left 7 _)
          (Nat.le_add_left 7 _)]
        simp only [f4Spin9Int, f4Spin9IntOf, Matrix.of_apply, hi, hj, hi1, hj1, ↓reduceDIte,
          ↓reduceIte, or_self, Fin.mk.injEq, Nat.add_right_cancel_iff]
        push_cast
        ring
      · have hi0 : i.val ≠ 0 := by omega
        rw [f4RawVec_eq3 hi0 hi1 hi, inner_spin_lie_bos_bos0]
        simp [f4Spin9Int, f4Spin9IntOf, hi, hj]
    · have hj0 : j.val ≠ 0 := by omega
      rw [f4RawVec_eq3 hj0 hj1 hj]
      by_cases hi : i.val < 10
      · rw [f4RawVec_vec hi1 hi, inner_bos0_lie_bos_spin hab (Nat.le_add_left 7 _)]
        simp [f4Spin9Int, f4Spin9IntOf, hi, hj]
      · have hi0 : i.val ≠ 0 := by omega
        rw [f4RawVec_eq3 hi0 hi1 hi, bracket_e8Bos_spin hab, e8Inner_spin_left]
        change (4 : ℝ) * e8SpinorGen _ _ (1, _) (1, _) = _
        rw [e8SpinorGen_ge7_ge7_ex ha hb]
        simp only [↓reduceIte]
        simp only [f4Spin9Int, f4Spin9IntOf, Matrix.of_apply, hi, hj, ↓reduceDIte, s9IntEx,
          Nat.add_sub_cancel, Fin.eta]
        ring
  ext i j
  have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (key i j)
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast] at h
  simpa [f4Rep26, f4FundRho, f4Spin9Gen] using h

/-- **The door of the exponential.** The exponential of the matrix on the 26 of an element of
`𝔣₄` is the matrix of an element of `F4CompactGroup`. -/
theorem exists_f4CompactGroup_exp (x : AdjointCompactSimpleGroup4D.f4Subalgebra) :
    ∃ g : F4CompactGroup, (g.1.1 : Matrix (Fin 26) (Fin 26) ℂ) = NormedSpace.exp (f4Rep26 x) := by
  refine ⟨repExp (by decide : 2 ≤ 26) f4FundBasis f4FundRho f4FundRho_skew f4FundRho_trace_zero
    f4FundRho_lie f4FundRho_irred_and_schur.1 f4AmbSubgroup exp_mem_f4AmbSubgroup x 1, ?_⟩
  change NormedSpace.exp ((1 : ℝ) • f4FundRho x) = NormedSpace.exp (f4Rep26 x)
  rw [one_smul]; rfl

/-- The matrices of the 26 have real entries. -/
theorem f4Rep26_map_conj (x : AdjointCompactSimpleGroup4D.f4Subalgebra) :
    (f4Rep26 x).map (starRingEnd ℂ) = f4Rep26 x := by
  ext i j
  simp [f4Rep26, f4FundRho]

/-- The determinant of the exponential of a matrix of trace zero is one. -/
theorem det_exp_eq_one_of_trace_eq_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.trace = 0) : (NormedSpace.exp A).det = 1 := by
  simpa using det_exp_smul_eq_one_of_trace_zero hA 1

end

end Aperanton.ExceptionalCompactLieGroups4D
