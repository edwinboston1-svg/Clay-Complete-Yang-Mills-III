/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HelfferSjostrandZeroVarianceBEL4D

/-!
# Forged Probe 1 (`HSBL4` — Lattice-Measure Control on `linkHaar4D (SUNGroup 3)`)

Weakens `(hW0_pos : ∀ U, 0 < W0 U)` to `(hW0_bad : ∀ U, 0 ≤ W0 U)` in
`interiorFieldDeformation_variational_minU_iff_zeroVar` on `linkHaar4D (SUNGroup 3)`.
Must fail (`LEAN_RC=1`, 1 error, `0` `?m`).
-/

set_option autoImplicit false

namespace Aperanton.HelfferSjostrandZeroVarianceBEL4DForged1

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.HelfferSjostrandZeroVarianceBEL4D

theorem forged1_nonneg_weight_su3_haar_rejected
    (W0 : (Link4D (fun _ : Fin 4 ↦ 2) → SUNGroup 3) → ℝ)
    (hW0_bad : ∀ U, 0 ≤ W0 U)
    (hW0_int : Integrable W0 (linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)))
    (κ : ℝ) :
    0 < ∫ U : Link4D (fun _ : Fin 4 ↦ 2) → SUNGroup 3, W0 U
      ∂(linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) :=
  (interiorFieldDeformation_variational_minU_iff_zeroVar
    (linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2))
    W0 (fun _ ↦ (0 : ℝ)) hW0_bad hW0_int
    (by
      have heq :
          (fun U : Link4D (fun _ : Fin 4 ↦ 2) → SUNGroup 3 ↦
            ((0 : ℝ) - (∫ U', (0 : ℝ) * W0 U' ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2)) /
              (∫ U', W0 U' ∂linkHaar4D (SUNGroup 3) (fun _ : Fin 4 ↦ 2))) ^ 2 * W0 U) =
          fun _ ↦ (0 : ℝ) := funext fun _ ↦ by simp
      rw [heq]
      exact integrable_const (0 : ℝ))
    (κ := κ) (U_V := κ) (by simp)).1

end Aperanton.HelfferSjostrandZeroVarianceBEL4DForged1
