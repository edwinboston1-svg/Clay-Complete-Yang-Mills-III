/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientCoverAndUVEquiv4D

/-!
# Negative Control G2 for `Aperanton.QuotientCoverAndUVEquiv4D`

Hands a non-vanishing asymptotic difference `Tendsto (Sk₁ k n F - Sk₂ k n F) atTop (𝓝 1)`
(instead of `𝓝 0`) to `meshContraction_of_asymptotic_schwinger_diff`
(must be refused with one `Application type mismatch` at `hdiff_bad`).
-/

set_option autoImplicit false

namespace Aperanton.QuotientCoverAndUVEquiv4DForged2

open Filter Topology
open Aperanton Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.QuotientCoverAndUVEquiv4D

theorem forged_cq_g2
    {Sk₁ Sk₂ : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hdiff_bad : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ Sk₁ k n F - Sk₂ k n F) atTop (𝓝 1))
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ Sk₁ k n F) atTop (𝓝 (S n F))) :
    (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ Sk₂ k n F) atTop (𝓝 (S n F))) ∧
    (∀ {Δ δ : ℝ}, MeshContraction Sk₁ Δ δ → MeshContraction Sk₂ Δ δ) :=
  meshContraction_of_asymptotic_schwinger_diff hdiff_bad hconv

end Aperanton.QuotientCoverAndUVEquiv4DForged2
