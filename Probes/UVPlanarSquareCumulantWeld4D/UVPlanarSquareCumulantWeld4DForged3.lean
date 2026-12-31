/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPlanarSquareCumulantWeld4D

/-!
# Forged Probe 3: Halved `8`-Cycle Coefficient Instead of `16`-Cycle in Gaussian 4-Point Cumulant
# (`LEAN_RC=1`)

Claims `multidim_gauss_quad_four_conn_eq` yields `8 * (...)` instead of `16 * (...)` (must fail
with a type mismatch at the theorem application).
-/

set_option autoImplicit false

open MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.UVPlanarSquareCumulantWeld4D

theorem forged3_halved_eight_cycle_gauss_quad_cumulant
    {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin 4 → I → ℝ) :
    let g := fun r s : Fin 4 ↦ dotProduct (ℓ r) (Q⁻¹.mulVec (ℓ s))
    let Z := multidimGaussZ Q
    let E4 := (∫ v : I → ℝ, (∏ r : Fin 4, gaussCentredSq Q (ℓ r) v) *
      Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / Z
    let E2 := fun r s : Fin 4 ↦ (∫ v : I → ℝ,
      gaussCentredSq Q (ℓ r) v * gaussCentredSq Q (ℓ s) v *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / Z
    E4 - E2 0 1 * E2 2 3 - E2 0 2 * E2 1 3 - E2 0 3 * E2 1 2 =
      8 * (g 0 1 * g 1 2 * g 2 3 * g 0 3 +
            g 0 1 * g 1 3 * g 2 3 * g 0 2 +
            g 0 2 * g 1 2 * g 1 3 * g 0 3) :=
  multidim_gauss_quad_four_conn_eq Q hQ hc hcoerc ℓ
