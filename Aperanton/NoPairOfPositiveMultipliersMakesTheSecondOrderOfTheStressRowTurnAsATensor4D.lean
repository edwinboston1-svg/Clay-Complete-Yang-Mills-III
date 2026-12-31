/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LatticeStressFieldOfSU2OnConstantFieldsOfOneColourAndTheTensorLawAtSecondOrder4D

/-!
# No pair of positive multipliers makes the second order of the stress row turn as a tensor

Namespace `Aperanton.StressRowMultipliersAtSecondOrder4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The second order of the lattice stress field of SU(2) on constant fields of one colour (root
2579): `secondOrderAsDefined`, the second order of the field of root 383, and
`secondOrderSignChanged`, the second order of the field of root 2577, with the turn `turn34`
and the potential `pot13` of its example.

## The row

The target (root 391, `hPin_stress2pp`) and the channel observable of a tower (root 473) type
the stress channel `(μ, ν)` as one multiplier on the diagonal and one off it times a lattice
stress field, plus a term on the diagonal alone, and ask both multipliers positive. Until
2026-12-26 that field was the one of root 383; since that day it is the one of root 2577, by
statements 2 and 5 below. `rowOf` is the row on a matrix: `z_d * S μ μ + c` on the
diagonal and `z_o * S μ ν` off it. `rowSecondOrder` is the row on the second order of the field
of root 383 at a potential, with the term `q A` on the diagonal.

## What it holds

1. `rowSecondOrder_turn_entry_iff`: at the turn `turn34` and the potential `pot13` the entry
   `(1, 2)` of the row at the turned potential is the entry `(1, 2)` of the turned row IF AND
   ONLY IF `z_o = - z_d`, whatever the term `q`. The entry at the turned potential is
   `z_o * (6 / 25)`; the entry of the turned row is `- (z_d * (6 / 25))`, the term on the
   diagonal dropping out of an off-diagonal entry.
2. `rowSecondOrder_turn_ne_of_pos`: with `0 < z_d` and `0 < z_o`, for EVERY term `q`, the row
   does not turn as a tensor at that turn and that potential.
3. `neg_of_rowSecondOrder_turns`: if the row turns as a tensor under every orthogonal matrix
   at every potential, then `z_o = - z_d`.
4. `rowSecondOrder_neg_eq`: the row with the multiplier `- z` on the diagonal and `z` off it is
   `z` times the second order of the field of root 2577 plus the term on the diagonal.
5. `signChanged_row_turns`: `z` times the second order of the field of root 2577 plus a term
   `q A` on the diagonal turns as a tensor under every orthogonal matrix, when `q` is unchanged
   by the turns.
6. `tendsto_stressRow_linConf`: on the configurations of root 2579, the row of the lattice
   field of root 383 with a term `g t` on the diagonal, over `t²`, tends to `rowOf` of the
   second order of the field, when `g t / t²` tends to `c`.

## What it does not hold

No statement on a measure and none on a limit of the lattice spacing: it is a statement on
configurations, on constant fields of one colour of SU(2). The term on the diagonal is a free
function here; the second order of the trace mixing of a tower is not computed. It changes no
pin of root 391 or of root 473.

## The field it works towards

`hZ_2pp_diag_pos` and `hZ_2pp_off_pos` beside `hPin_stress2pp` of the target (root 391), and the
two positivities of the stress row of a tower (root 473): at the second order on this family, a
row typed on the field of root 383 turns as a tensor only with multipliers of opposite signs,
and a row typed on the field of root 2577 turns as a tensor with one multiplier.
-/

set_option autoImplicit false

open Filter Topology Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGroup4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LatticeStressFieldDiagonalSignChanged4D
open Aperanton.StressFieldOnConstantFieldsOfOneColour4D

namespace Aperanton.StressRowMultipliersAtSecondOrder4D

noncomputable section

/-! ## 1. The row -/

/-- The stress row on a matrix `S`: the multiplier `z_d` and the term `c` on the diagonal, the
multiplier `z_o` off it. -/
def rowOf (z_d z_o c : ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν ↦ if μ = ν then z_d * S μ ν + c else z_o * S μ ν

lemma rowOf_apply_self (z_d z_o c : ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) :
    rowOf z_d z_o c S μ μ = z_d * S μ μ + c := by
  unfold rowOf
  rw [Matrix.of_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

lemma rowOf_apply_of_ne (z_d z_o c : ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ) {μ ν : Fin 4}
    (h : μ ≠ ν) : rowOf z_d z_o c S μ ν = z_o * S μ ν := by
  unfold rowOf
  rw [Matrix.of_apply]
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- On a diagonal matrix the row is the diagonal multiplier times the matrix plus the term
times the unit matrix: the off-diagonal multiplier is not read. -/
lemma rowOf_of_diagonal (z_d z_o c : ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ)
    (hS : ∀ μ ν : Fin 4, μ ≠ ν → S μ ν = 0) :
    rowOf z_d z_o c S = z_d • S + c • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases h : i = j
  · rw [h, rowOf_apply_self, Matrix.one_apply_eq]
    ring
  · rw [rowOf_apply_of_ne z_d z_o c S h, hS i j h, Matrix.one_apply_ne h]
    ring

/-- The second order of a stress row typed on the field of root 383: the multiplier `z_d` and
the term `q A` on the diagonal, the multiplier `z_o` off it. -/
def rowSecondOrder (z_d z_o : ℝ) (q : Matrix (Fin 4) (Fin 4) ℝ → ℝ)
    (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  rowOf z_d z_o (q A) (secondOrderAsDefined A)

/-! ## 2. The entry `(1, 2)` at the turn of root 2579 -/

/-- The entry `(1, 2)` of the row at the turned potential reads the off-diagonal multiplier. -/
theorem rowSecondOrder_turned_apply (z_d z_o : ℝ) (q : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    rowSecondOrder z_d z_o q (turn34 * pot13 * turn34ᵀ) 1 2 = z_o * (6 / 25) := by
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  unfold rowSecondOrder
  rw [rowOf_apply_of_ne z_d z_o _ _ h12, secondOrderAsDefined_turned_apply]

/-- The second order of the field of root 383 at `pot13` is a diagonal matrix. -/
lemma secondOrderAsDefined_pot13_of_ne {μ ν : Fin 4} (h : μ ≠ ν) :
    secondOrderAsDefined pot13 μ ν = 0 := by
  rw [secondOrderAsDefined_pot13]
  fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl h | norm_num

/-- The row at `pot13`: the diagonal multiplier times the second order plus the term times the
unit matrix. -/
lemma rowSecondOrder_pot13 (z_d z_o : ℝ) (q : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    rowSecondOrder z_d z_o q pot13 =
      z_d • secondOrderAsDefined pot13 + q pot13 • (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
  rowOf_of_diagonal z_d z_o (q pot13) (secondOrderAsDefined pot13)
    fun _ _ h ↦ secondOrderAsDefined_pot13_of_ne h

/-- The entry `(1, 2)` of the turned row reads the diagonal multiplier alone, with the sign
`-`; the term on the diagonal drops out. -/
theorem turned_rowSecondOrder_apply (z_d z_o : ℝ) (q : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    (turn34 * rowSecondOrder z_d z_o q pot13 * turn34ᵀ) 1 2 = -(z_d * (6 / 25)) := by
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have hmat : turn34 * rowSecondOrder z_d z_o q pot13 * turn34ᵀ =
      z_d • (turn34 * secondOrderAsDefined pot13 * turn34ᵀ) +
        q pot13 • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [rowSecondOrder_pot13, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, turn34_mul_transpose]
  rw [hmat, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    turned_secondOrderAsDefined_apply, Matrix.one_apply_ne h12, smul_eq_mul, smul_eq_mul]
  ring

/-- **THE LAW OF A TENSOR AT ONE TURN READS `z_o = - z_d`.** At the turn `turn34` and the
potential `pot13`, whatever the term on the diagonal: the entry `(1, 2)` of the row at the
turned potential is the entry `(1, 2)` of the turned row if and only if the off-diagonal
multiplier is minus the diagonal one. -/
theorem rowSecondOrder_turn_entry_iff (z_d z_o : ℝ) (q : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    rowSecondOrder z_d z_o q (turn34 * pot13 * turn34ᵀ) 1 2 =
        (turn34 * rowSecondOrder z_d z_o q pot13 * turn34ᵀ) 1 2 ↔ z_o = -z_d := by
  rw [rowSecondOrder_turned_apply, turned_rowSecondOrder_apply]
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    ring

/-- **NO PAIR OF POSITIVE MULTIPLIERS.** With a positive multiplier on the diagonal and a
positive multiplier off it, for every term on the diagonal, the second order of the row typed
on the field of root 383 does not turn as a tensor at the turn `turn34` and the potential
`pot13`. -/
theorem rowSecondOrder_turn_ne_of_pos {z_d z_o : ℝ} (hd : 0 < z_d) (ho : 0 < z_o)
    (q : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    rowSecondOrder z_d z_o q (turn34 * pot13 * turn34ᵀ) ≠
      turn34 * rowSecondOrder z_d z_o q pot13 * turn34ᵀ := by
  intro h
  have h1 : rowSecondOrder z_d z_o q (turn34 * pot13 * turn34ᵀ) 1 2 =
      (turn34 * rowSecondOrder z_d z_o q pot13 * turn34ᵀ) 1 2 := by
    rw [h]
  have h2 := (rowSecondOrder_turn_entry_iff z_d z_o q).mp h1
  linarith

/-- With two positive multipliers there are an orthogonal matrix and a potential at which the
row does not turn as a tensor, for every term on the diagonal. -/
theorem exists_turn_rowSecondOrder_ne_of_pos {z_d z_o : ℝ} (hd : 0 < z_d) (ho : 0 < z_o)
    (q : Matrix (Fin 4) (Fin 4) ℝ → ℝ) :
    ∃ R A : Matrix (Fin 4) (Fin 4) ℝ, Rᵀ * R = 1 ∧ R * Rᵀ = 1 ∧
      rowSecondOrder z_d z_o q (R * A * Rᵀ) ≠ R * rowSecondOrder z_d z_o q A * Rᵀ :=
  ⟨turn34, pot13, turn34_transpose_mul, turn34_mul_transpose,
    rowSecondOrder_turn_ne_of_pos hd ho q⟩

/-- **THE LAW OF A TENSOR FORCES OPPOSITE SIGNS.** If the second order of the row typed on the
field of root 383 turns as a tensor under every orthogonal matrix at every potential, the
off-diagonal multiplier is minus the diagonal one. -/
theorem neg_of_rowSecondOrder_turns (z_d z_o : ℝ) (q : Matrix (Fin 4) (Fin 4) ℝ → ℝ)
    (h : ∀ R A : Matrix (Fin 4) (Fin 4) ℝ, Rᵀ * R = 1 → R * Rᵀ = 1 →
      rowSecondOrder z_d z_o q (R * A * Rᵀ) = R * rowSecondOrder z_d z_o q A * Rᵀ) :
    z_o = -z_d := by
  have h1 : rowSecondOrder z_d z_o q (turn34 * pot13 * turn34ᵀ) 1 2 =
      (turn34 * rowSecondOrder z_d z_o q pot13 * turn34ᵀ) 1 2 := by
    rw [h turn34 pot13 turn34_transpose_mul turn34_mul_transpose]
  exact (rowSecondOrder_turn_entry_iff z_d z_o q).mp h1

/-! ## 3. The row with opposite signs is the row of the field of root 2577 -/

/-- The row with the multiplier `- z` on the diagonal and `z` off it is `z` times the second
order of the field of root 2577 plus the term on the diagonal. -/
theorem rowSecondOrder_neg_eq (z : ℝ) (q : Matrix (Fin 4) (Fin 4) ℝ → ℝ)
    (A : Matrix (Fin 4) (Fin 4) ℝ) :
    rowSecondOrder (-z) z q A =
      z • secondOrderSignChanged A + q A • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  unfold rowSecondOrder
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have hS : secondOrderAsDefined A i j = stressDiagSign i j * secondOrderSignChanged A i j := by
    unfold secondOrderAsDefined secondOrderSignChanged
    rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    rw [rowOf_apply_self, Matrix.one_apply_eq, hS, stressDiagSign_self]
    ring
  · rw [rowOf_apply_of_ne (-z) z (q A) _ h, hS, stressDiagSign_of_ne h, Matrix.one_apply_ne h]
    ring

/-- **THE ROW ON THE FIELD OF ROOT 2577 TURNS AS A TENSOR WITH ONE MULTIPLIER.** `z` times the
second order of the field of root 2577 plus a term on the diagonal that is unchanged by the
turns turns as a tensor under every orthogonal matrix. -/
theorem signChanged_row_turns (z : ℝ) (q : Matrix (Fin 4) (Fin 4) ℝ → ℝ)
    (hq : ∀ R A : Matrix (Fin 4) (Fin 4) ℝ, Rᵀ * R = 1 → R * Rᵀ = 1 → q (R * A * Rᵀ) = q A)
    (R A : Matrix (Fin 4) (Fin 4) ℝ) (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1) :
    z • secondOrderSignChanged (R * A * Rᵀ) +
        q (R * A * Rᵀ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) =
      R * (z • secondOrderSignChanged A + q A • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * Rᵀ := by
  rw [secondOrderSignChanged_conj R A hR hR', hq R A hR hR', Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hR']

/-- The row with opposite signs turns as a tensor: the converse of
`neg_of_rowSecondOrder_turns` for a term unchanged by the turns. -/
theorem rowSecondOrder_neg_turns (z : ℝ) (q : Matrix (Fin 4) (Fin 4) ℝ → ℝ)
    (hq : ∀ R A : Matrix (Fin 4) (Fin 4) ℝ, Rᵀ * R = 1 → R * Rᵀ = 1 → q (R * A * Rᵀ) = q A)
    (R A : Matrix (Fin 4) (Fin 4) ℝ) (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1) :
    rowSecondOrder (-z) z q (R * A * Rᵀ) = R * rowSecondOrder (-z) z q A * Rᵀ := by
  rw [rowSecondOrder_neg_eq, rowSecondOrder_neg_eq]
  exact signChanged_row_turns z q hq R A hR hR'

/-! ## 4. The row of the lattice field on the configurations of root 2579 -/

/-- **THE SECOND ORDER OF THE ROW OF THE LATTICE FIELD.** On a torus of a side at least 2, at
the configurations `linConf` of root 2579 with the potential `t A`: the row of the field of
root 383 with the multiplier `z_d` and a term `g t` on the diagonal and the multiplier `z_o` off
it, over `t²`, tends to `rowOf z_d z_o c` of the second order of the field, when `g t / t²`
tends to `c`. -/
theorem tendsto_stressRow_linConf {L : ℕ} (hL : 2 ≤ L) (z_d z_o : ℝ)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (g : ℝ → ℝ) (c : ℝ)
    (hg : Tendsto (fun t : ℝ ↦ g t / t ^ 2) (𝓝[≠] 0) (𝓝 c)) (μ ν : Fin 4) :
    Tendsto (fun t : ℝ ↦
        ((if μ = ν then z_d else z_o) *
            plaqStressTensorField su2GaugeCarrier.wilsonPlaq μ ν (0 : Site4D (cube4 L))
              (linConf fun κ ν' ↦ t * A κ ν') +
          (if μ = ν then g t else 0)) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (rowOf z_d z_o c (secondOrderAsDefined A) μ ν)) := by
  have hT := tendsto_plaqStressTensorField_matrix hL A μ ν
  by_cases h : μ = ν
  · have hl : rowOf z_d z_o c (secondOrderAsDefined A) μ ν =
        z_d * secondOrderAsDefined A μ ν + c := by
      rw [← h]
      exact rowOf_apply_self z_d z_o c (secondOrderAsDefined A) μ
    rw [hl]
    have he : ∀ t : ℝ,
        z_d * (plaqStressTensorField su2GaugeCarrier.wilsonPlaq μ ν (0 : Site4D (cube4 L))
            (linConf fun κ ν' ↦ t * A κ ν') / t ^ 2) + g t / t ^ 2 =
          ((if μ = ν then z_d else z_o) *
              plaqStressTensorField su2GaugeCarrier.wilsonPlaq μ ν (0 : Site4D (cube4 L))
                (linConf fun κ ν' ↦ t * A κ ν') +
            (if μ = ν then g t else 0)) / t ^ 2 := by
      intro t
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', ite_eq_left_iff.mpr fun h' ↦ absurd h h']
      ring
    exact ((hT.const_mul z_d).add hg).congr he
  · rw [rowOf_apply_of_ne z_d z_o c (secondOrderAsDefined A) h]
    have he : ∀ t : ℝ,
        z_o * (plaqStressTensorField su2GaugeCarrier.wilsonPlaq μ ν (0 : Site4D (cube4 L))
            (linConf fun κ ν' ↦ t * A κ ν') / t ^ 2) =
          ((if μ = ν then z_d else z_o) *
              plaqStressTensorField su2GaugeCarrier.wilsonPlaq μ ν (0 : Site4D (cube4 L))
                (linConf fun κ ν' ↦ t * A κ ν') +
            (if μ = ν then g t else 0)) / t ^ 2 := by
      intro t
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      ring
    exact (hT.const_mul z_o).congr he

end

end Aperanton.StressRowMultipliersAtSecondOrder4D
