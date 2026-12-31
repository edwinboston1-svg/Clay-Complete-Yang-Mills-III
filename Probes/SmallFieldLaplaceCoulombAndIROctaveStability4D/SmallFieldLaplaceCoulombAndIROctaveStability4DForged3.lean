/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

/-!
# Forged Control 3 for `Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D`

Relaxes `1 < γ_ir` to `1 <= γ_ir` in `dyadic_octave_geom_telescoping` (`SFLC3c-1`) at
`f k = (k : ℝ), C_step = 1, γ_ir = 1, k₀ = 0, T = 1` (refuted by unbounded linear growth
`|f T - f 0| = T`). Must fail with `LEAN_RC=1, errors=1, warnings=0, mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4DForged3

open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

noncomputable section

theorem forged3_relax_strict_gamma_ir_gt_one
    (hstep : ∀ k : ℕ, |(((k + 1 : ℕ) : ℝ) - (k : ℝ))| ≤ (1 : ℝ) / (1 : ℝ) ^ k) :
    |(((0 + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ))| ≤
      ((1 : ℝ) * 1 / ((1 : ℝ) - 1)) / (1 : ℝ) ^ 0 :=
  @dyadic_octave_geom_telescoping
    (fun k : ℕ ↦ (k : ℝ)) 1 1 zero_le_one (le_rfl : (1 : ℝ) ≤ 1) hstep 0 1

end

end Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4DForged3
