/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HelfferSjostrandZeroVarianceBEL4D

/-!
# Forged Probe 3 (`HSBL1` — Broken Chain-Complex Exactness Refusal)

Supplies a non-zero chain composition `C ∘ D_adj ≠ 0` (passing `hCD_bad : ∀ φ : ℝ, φ = φ`) in
place of `hCD : ∀ φ, C (D_adj φ) = 0` in `hodgeTransverse_curlSquare_inv_eq_self`.
Must fail (`LEAN_RC=1`, 1 error, `0` `?m`).
-/

set_option autoImplicit false

namespace Aperanton.HelfferSjostrandZeroVarianceBEL4DForged3

open Aperanton.HelfferSjostrandZeroVarianceBEL4D

theorem forged3_broken_chain_exactness_rejected
    (hCD_bad : ∀ φ : ℝ, (LinearMap.id : ℝ →ₗ[ℝ] ℝ) ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) φ) = φ) :
    ∀ x : ℝ, (LinearMap.id : ℝ →ₗ[ℝ] ℝ) ((LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      (((1 / 2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ((0 : ℝ →ₗ[ℝ] ℝ) x))) =
      (0 : ℝ →ₗ[ℝ] ℝ) x := by
  let idR : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  let halfR : ℝ →ₗ[ℝ] ℝ := (1 / 2 : ℝ) • LinearMap.id
  let zR : ℝ →ₗ[ℝ] ℝ := 0
  have hC : ∀ u v : ℝ, inner ℝ u (idR v) = inner ℝ (idR u) v := fun _ _ ↦ rfl
  have hD : ∀ u v : ℝ, inner ℝ u (idR v) = inner ℝ (idR u) v := fun _ _ ↦ rfl
  have hLinv : ∀ v : ℝ, (idR.comp idR + idR.comp idR) (halfR v) = v := by
    intro v
    simp only [halfR, idR, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul]
    ring
  have hQ : ∀ x : ℝ, idR (zR x) = 0 := fun _ ↦ rfl
  exact (hodgeTransverse_curlSquare_inv_eq_self idR idR idR idR
    hC hD hCD_bad halfR hLinv zR hQ).2.2

end Aperanton.HelfferSjostrandZeroVarianceBEL4DForged3
