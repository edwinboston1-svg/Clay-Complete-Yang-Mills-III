/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVMultiscaleCollarAndSymanzikAF4D

set_option autoImplicit false

namespace Aperanton.UVMultiscaleCollarAndSymanzikAF4DForged1

open Matrix Finset
open Aperanton.DressedBlockedTheory4D
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D

/-- Forged1: weakens `4 * lam * ∑ quadFormMat Q⁻¹ (ℓ j) ≤ 1` to `2 * lam * ∑ ... ≤ 1` (`hlam_bad`),
    admitting `lam = 1 / 2` at `Q = 1` where `UMCS4` proves the Gaussian MGF diverges. Must fail
    with a single `Application type mismatch` at `hlam_bad` and `0` `?m`. -/
theorem forged_hanson_wright_threshold
    (Q : Matrix (Fin 1) (Fin 1) ℝ) (hQ : Q.IsHermitian)
    (hcoerc : ∀ v : Fin 1 → ℝ, (1 : ℝ) * (∑ i : Fin 1, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin 1 → Fin 1 → ℝ) (lam : ℝ) (hlam_nn : 0 ≤ lam)
    (hlam_bad : 2 * lam * (∑ j : Fin 1, quadFormMat Q⁻¹ (ℓ j)) ≤ 1) :
    0 < multidimGaussZ Q :=
  (gaussian_multidim_quadSum_centred_subexp_mgf_le (I := Fin 1) (J := Fin 1)
    Q hQ one_pos hcoerc ℓ hlam_nn hlam_bad).1

end Aperanton.UVMultiscaleCollarAndSymanzikAF4DForged1
