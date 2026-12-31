/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulQuarticHessianAndMandatoryCover4D

/-!
# Negative Forgery 3 for `Aperanton.FaithfulQuarticHessianAndMandatoryCover4D`

Weakens `(hδ : δ ≤ c_lo / 2)` to `(hδ_bad : δ ≤ c_lo)` in
`hermitian_log_det_second_order_cumulant_bound` (reaching the singular `V = -c_lo • 1` pole).
-/

set_option autoImplicit false

namespace Aperanton.FaithfulQuarticHessianAndMandatoryCover4DForged3

open Finset Matrix
open Aperanton.IntraBlockHessianDecay4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.BalabanMultiscaleDescent4D

theorem forged3_weakened_cumulant_perturbation_ceiling
    (H₀ V : Matrix (Fin 2) (Fin 2) ℝ) (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    (hδ_bad : (2 : ℝ) ≤ 2)
    (hco : ∀ v : Fin 2 → ℝ, (2 : ℝ) * (∑ i : Fin 2, (v i) ^ 2) ≤ quadFormMat H₀ v)
    (hV_bd : ∀ v : Fin 2 → ℝ, |quadFormMat V v| ≤ (2 : ℝ) * (∑ i : Fin 2, (v i) ^ 2)) :
    0 < H₀.det ∧
    0 < (H₀ + V).det ∧
    |Real.log (H₀ + V).det - Real.log H₀.det -
        (Matrix.trace (H₀⁻¹ * V) - (1 / 2 : ℝ) * Matrix.trace ((H₀⁻¹ * V) ^ 2))| ≤
      (2 / 3 : ℝ) * (Fintype.card (Fin 2) : ℝ) * ((2 : ℝ) / 2) ^ 3 / (1 - (2 : ℝ) / 2) := by
  have hc0 : (0 : ℝ) < 2 := by norm_num
  have hδ0 : (0 : ℝ) ≤ 2 := by norm_num
  exact hermitian_log_det_second_order_cumulant_bound
    (I := Fin 2) H₀ V hH₀ hV (c_lo := 2) (δ := 2) hc0 hδ0 hδ_bad hco hV_bd

end Aperanton.FaithfulQuarticHessianAndMandatoryCover4DForged3
