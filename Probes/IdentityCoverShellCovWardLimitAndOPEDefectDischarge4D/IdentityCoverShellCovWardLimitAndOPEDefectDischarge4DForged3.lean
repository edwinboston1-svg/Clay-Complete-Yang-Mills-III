/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D

/-!
# Forged Control 3 (`IdentityCoverShellCovWardLimitAndOPEDefectDischarge4DForged3`)

Relaxes the negative-shift cubic Taylor bound to `0 ≤ B₃ * a ^ 3` in
`symDiffSchwartz_quadratic_error_bound`. Must fail to compile (`LEAN_RC=1`, `errors=1`,
`warnings=0`, `mvars=0`); refuted by `k5c_forged3_countermodel` in `Probe.lean`.

## What this file does not prove

- Intentionally forged control; must fail compilation.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4DForged3

open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D

theorem forged_symDiffSchwartz_without_neg_shift
    {a B₃ : ℝ} (ha : 0 < a) (n : ℕ) (i₀ : Fin n) (u : Spacetime4)
    (G_fn : SchwartzMap (SpacetimeN n) ℂ) (x : SpacetimeN n) (c₁ c₂ : ℂ)
    (hpos : ‖G_fn (x + a • Function.update (0 : SpacetimeN n) i₀ u) -
        (G_fn x + c₁ * (a : ℂ) + c₂ * (a : ℂ) ^ 2)‖ ≤ B₃ * a ^ 3)
    (hB : 0 ≤ B₃ * a ^ 3) :
    ‖symDiffSchwartz a n i₀ u G_fn x - c₁‖ ≤ B₃ * a ^ 2 :=
  symDiffSchwartz_quadratic_error_bound (a := a) (B₃ := B₃) ha n i₀ u G_fn x c₁ c₂ hpos hB

end Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4DForged3
