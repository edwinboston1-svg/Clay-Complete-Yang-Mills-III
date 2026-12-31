/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HelfferSjostrandZeroVarianceBEL4D

/-!
# Forged Probe 2 (`HSBL2` — Zero Action Normalization Refusal)

Weakens `(hc_S : 0 < c_S)` to `(hc_S_bad : 0 ≤ c_S)` in
`helfferSjostrand_oneLoop_score_contraction`. Must fail (`LEAN_RC=1`, 1 error, `0` `?m`).
-/

set_option autoImplicit false

namespace Aperanton.HelfferSjostrandZeroVarianceBEL4DForged2

open Aperanton.HelfferSjostrandZeroVarianceBEL4D

theorem forged2_zero_cS_rejected {c_S : ℝ} (hc_S_bad : 0 ≤ c_S) (α A : ℝ) :
    let idR : ℝ →ₗ[ℝ] ℝ := LinearMap.id
    inner ℝ (helfferSjostrandShift1Loop c_S idR idR α A) ((2 * c_S) • idR (idR A)) =
      -α * ((1 / 2 : ℝ) * inner ℝ A (idR A)) := by
  let idR : ℝ →ₗ[ℝ] ℝ := LinearMap.id
  let zR : ℝ →ₗ[ℝ] ℝ := 0
  have hC : ∀ u v : ℝ, inner ℝ u (idR v) = inner ℝ (idR u) v := fun _ _ ↦ rfl
  have hD : ∀ u v : ℝ, inner ℝ u (zR v) = inner ℝ (zR u) v := by intro u v; simp [zR]
  have hCD : ∀ φ : ℝ, idR (zR φ) = 0 := fun _ ↦ rfl
  have hLinv : ∀ v : ℝ, (idR.comp idR + zR.comp zR) (idR v) = v := by intro v; simp [idR, zR]
  have hQ : ∀ x : ℝ, zR (idR x) = 0 := fun _ ↦ rfl
  exact (helfferSjostrand_oneLoop_score_contraction idR idR zR zR
    hC hD hCD idR hLinv idR hQ hc_S_bad α A).1

end Aperanton.HelfferSjostrandZeroVarianceBEL4DForged2
