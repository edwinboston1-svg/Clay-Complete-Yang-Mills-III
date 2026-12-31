/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D

/-!
# Positive KATs & Axiom Audit for `GaugeFormSchurComplementAndTrilinearCochainBlockStep4D`

## What this file proves
1. `K1` (`kat1_degenerate_zero_gaugeForm_mgf_eq_one`): `GFSC1a` at completely degenerate gauge
   form `q_fib = 0` (`D = 2`, `V_f = 0`, constant `f = 3`) yields centred MGF `≤ 1`.
2. `K2` (`kat2_2d_degenerate_psd_exact_matrix_schur`): `GFSC2b` on `D₁ = 2, D₂ = 1` with rank-1
   degenerate PSD `A = diag(4, 0)` (`ker A ≠ 0`), `B = [[2], [0]]`, `C = [[3]]`, `dy = [2]`,
   `w = [1, 0]` certifies the exact Schur defect `(1 / 8) * (12 - 4) = 1`.
3. `K3` (`kat3_trilinear_const_and_grad_two_to_four`): `GFSC3` and `GFSC4` on `(2,2,2,2) →
   (4,4,4,4)` (`E = ℝ`), verifying factor-`4` constant-link attainment and exact zero fine curl +
   exact `linStapledAvg` preservation on every coarse gradient after `projectNonTreeGauge4D`.
4. `#print axioms` audit on all main theorems (strictly inside
   `[propext, Classical.choice, Quot.sound]`).

## What this file does not prove
`(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hmgf` and `hoffB` are NOT PROVED.
-/

set_option autoImplicit false

namespace Aperanton.GaugeFormSchurComplementProbe

open Finset Matrix
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D

/-- `K1`: Completely degenerate zero gauge form `q_fib = 0` on `[-1, 1]^2`. -/
theorem kat1_degenerate_zero_gaugeForm_mgf_eq_one (t : ℝ) :
    let W : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    let f : (Fin 2 → ℝ) → ℝ := fun _ ↦ 3
    let E_K := boxProbExpect 2 (-1) 1 W
    E_K (fun x ↦ Real.exp (t * (f x - E_K f))) ≤ 1 := by
  intro W f E_K
  have h := (maurey_box_gaugeForm_subgaussian_mgf 2 (a := -1) (b := 1) (V_f := 0)
    (q_fib := fun _ ↦ 0) (W := W) (f := f) (by norm_num) le_rfl (fun _ ↦ le_rfl)
    continuous_const continuous_const
    (fun _ _ _ _ ↦ by dsimp [W]; norm_num)
    (fun _ _ _ _ ↦ by dsimp [f]; norm_num) t).2
  simpa using h

/-- `K2`: 2D degenerate rank-1 PSD matrix `A = diag(4, 0)` exact Schur complement (`= 1`). -/
theorem kat2_2d_degenerate_psd_exact_matrix_schur :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![2], ![0]]
    let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![3]]
    let Φ : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x y_v ↦
      (1 / 2 : ℝ) * dotProduct x (A.mulVec x) -
        dotProduct x (B.mulVec y_v) +
        (1 / 2 : ℝ) * dotProduct y_v (C.mulVec y_v)
    boxMarginalNegLog 2 (-1) 1 Φ ![0] + 1 ≤
      (boxMarginalNegLog 2 (-1) 1 Φ ![1] + boxMarginalNegLog 2 (-1) 1 Φ ![-1]) / 2 := by
  intro A B C Φ
  have hA_sym : A.transpose = A := Matrix.diagonal_transpose _
  have hA_psd : ∀ u : Fin 2 → ℝ, 0 ≤ dotProduct u (A.mulVec u) := fun u ↦ by
    simp only [A, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (u 0)]
  have hC_sym : C.transpose = C := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hw : A.mulVec ![1, 0] = B.mulVec (fun j : Fin 1 ↦ (![1] : Fin 1 → ℝ) j - ![-1] j) := by
    ext i; fin_cases i
    · simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    · simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h := quadraticTwoBlock_exact_matrix_schur_marginal_defect (a := -1) (b := 1)
    (by norm_num) 2 1 hA_sym hA_psd B hC_sym ![1] ![-1] ![1, 0] hw
  have hym : (fun j : Fin 1 ↦ ((![1] : Fin 1 → ℝ) j + ![-1] j) / 2) = ![0] := by
    ext j; fin_cases j; norm_num
  have hval : (1 / 8 : ℝ) *
      (dotProduct (fun j : Fin 1 ↦ (![1] : Fin 1 → ℝ) j - ![-1] j)
          (C.mulVec (fun j : Fin 1 ↦ (![1] : Fin 1 → ℝ) j - ![-1] j)) -
        dotProduct (![1, 0] : Fin 2 → ℝ)
          (B.mulVec (fun j : Fin 1 ↦ (![1] : Fin 1 → ℝ) j - ![-1] j))) = 1 := by
    simp only [B, C, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  dsimp only at h
  rw [hym, hval] at h
  exact h

/-- `K3`: Concrete `(2,2,2,2) → (4,4,4,4)` attainment and pure-gradient exactness on `ℝ`. -/
theorem kat3_trilinear_const_and_grad_two_to_four
    (g : Site4D (fun _ ↦ 2) → ℝ) :
    (∑ e : Link4D (fun _ ↦ 4),
      ‖trilinearHalfLinkLift4D (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4) (fun _ ↦ rfl)
        (fun _ ↦ (1 : ℝ)) e‖ ^ 2) =
      4 * (∑ _ℓ : Link4D (fun _ ↦ 2), ‖(1 : ℝ)‖ ^ 2) ∧
    (∀ p : Plaquette4D (fun _ ↦ 4),
      linPlaqCurl (extendTreeZero
        (projectNonTreeGauge4D (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4) (fun _ ↦ rfl)
          (trilinearHalfLinkLift4D (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4) (fun _ ↦ rfl)
            (latticeGrad4D g)))) p = 0) ∧
    (∀ ℓ : Link4D (fun _ ↦ 2),
      linStapledAvg (extendTreeZero
        (projectNonTreeGauge4D (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4) (fun _ ↦ rfl)
          (trilinearHalfLinkLift4D (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4) (fun _ ↦ rfl)
            (latticeGrad4D g)))) ℓ = latticeGrad4D g ℓ) := by
  have hc := (trilinearHalfLinkLift4D_const_link_sum_sq_eq_four
    (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4) (fun _ ↦ rfl) (fun _ ↦ (1 : ℝ))).2
  have hg := (quadraticBlockStep_trilinear_upper_and_zero_on_grad
    (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4) (fun _ ↦ rfl)
    (β := 1) (a_0 := 1) zero_le_one zero_le_one (latticeGrad4D g)).2 g
  exact ⟨hc, hg.1, hg.2⟩

end Aperanton.GaugeFormSchurComplementProbe

section AxiomAudit
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.GaugeFormSchurComplementProbe

#print axioms kat1_degenerate_zero_gaugeForm_mgf_eq_one
#print axioms kat2_2d_degenerate_psd_exact_matrix_schur
#print axioms kat3_trilinear_const_and_grad_two_to_four
end AxiomAudit
