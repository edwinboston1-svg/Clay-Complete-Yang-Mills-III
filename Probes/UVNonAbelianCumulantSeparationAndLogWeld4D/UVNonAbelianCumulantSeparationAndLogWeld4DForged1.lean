/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D

/-!
# Forged Control 1 (`UNCS1`): Free-Gaussian Linear-Field `κ₄ = 1` vs `0`

Must fail to typecheck (`LEAN_RC=1`, `0` `?m`): claims the 1D standard Gaussian linear field
has fourth cumulant `1` instead of `0`.
-/

set_option autoImplicit false

namespace UVNonAbelianCumulantSeparationAndLogWeld4DForged1

open Matrix
open Aperanton.BalabanMultiscaleDescent4D Aperanton.UVCurvedPyramidAndBoxCumulant4D
open Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D

noncomputable section

theorem forged_free_gauss_linear_cumulant4_eq_one
    (hQ : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian)
    (hcoerc : ∀ v : Fin 1 → ℝ, (1 : ℝ) * (∑ i : Fin 1, (v i) ^ 2) ≤
      quadFormMat (1 : Matrix (Fin 1) (Fin 1) ℝ) v) :
    gaussFullCumulant4 (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ v ↦ dotProduct (fun _ ↦ 1) v) = 1 :=
  multidim_gauss_linear_cumulant4_eq_zero (1 : Matrix (Fin 1) (Fin 1) ℝ) hQ zero_lt_one hcoerc
    (fun _ _ ↦ (1 : ℝ))

end

end UVNonAbelianCumulantSeparationAndLogWeld4DForged1
