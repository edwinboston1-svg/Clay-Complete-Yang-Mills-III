/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedPyramidAndBoxCumulant4D

/-!
# Forged Probe 3: Wrong Wick Prefactor `8 * N_g` vs `16 * N_g` on Multi-Channel Gaussian Cumulant
# (`LEAN_RC=1`)

Claims `gaussFullCumulant4 (blockDiagColorMat N_g Q) Φ = 8 * N_g * (...)` where `16 * N_g * (...)`
holds in `multidim_gauss_color_multiChan_quad_four_conn_eq` (`UCPB2a`; must fail with a type
mismatch).
-/

set_option autoImplicit false

open scoped BigOperators
open Matrix
open Aperanton Aperanton.BalabanMultiscaleDescent4D Aperanton.UVPlanarSquareCumulantWeld4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D

theorem forged3_wrong_prefactor_color_multiChan_cumulant
    {I J : Type*} [iI : Fintype I] [dI : DecidableEq I] [iJ : Fintype J]
    (N_g : ℕ) (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin 4 → J → I → ℝ) :
    let Q_blk := blockDiagColorMat N_g Q
    let M := interChanCovMat Q ℓ
    let Φ := fun (r : Fin 4) (v : (Fin N_g × I) → ℝ) ↦ gaussColorMultiChanQuad Q N_g (ℓ r) v
    gaussFullCumulant4 Q_blk Φ =
      8 * (N_g : ℝ) *
        ((M 0 1 * M 1 2 * M 2 3 * M 3 0).trace +
          (M 0 1 * M 1 3 * M 3 2 * M 2 0).trace +
          (M 0 2 * M 2 1 * M 1 3 * M 3 0).trace) :=
  @multidim_gauss_color_multiChan_quad_four_conn_eq I J iI dI iJ N_g Q hQ c_min hc hcoerc ℓ
