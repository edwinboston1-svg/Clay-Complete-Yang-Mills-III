/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D

/-!
# Forged Control 1 (`BCOW1a` parity bend): `Even (deg4D α)` instead of `Odd (deg4D α)`

Bends `Odd (deg4D α)` in `monom4D_neg_and_symShell_odd_vanish` to `Even (deg4D α)`.
Countermodel (compiled in `Probe.k5_compiled_countermodels_for_forged1_and_forged4`): on
`S = {![1, 0, 0, 0], ![-1, 0, 0, 0]}` with `K_sh ≡ 1`, `a = 1`, and `α = ![2, 0, 0, 0]`
(`Even (deg4D α)`), the shell sum equals `1^2 + (-1)^2 = 2 ≠ 0`.
Must fail with `LEAN_RC=1`, `errors=1`, `warnings=0`, and `0` `?m.` metavariables.

## What this file does not prove
Intentional negative control; proves no theorem.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4DForged1

open Finset
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D

noncomputable section

theorem forged_even_degree_shell_vanish
    (S : Finset (Fin 4 → ℤ)) (hS_sym : ∀ k ∈ S, -k ∈ S)
    (K_sh : (Fin 4 → ℤ) → ℝ) (hK_even : ∀ k ∈ S, K_sh (-k) = K_sh k)
    (a : ℝ) (α : Fin 4 → ℕ) (heven : Even (deg4D α)) :
    ∑ k ∈ S, K_sh k * monom4D α (fun μ ↦ (k μ : ℝ) * a) = 0 :=
  (monom4D_neg_and_symShell_odd_vanish S hS_sym K_sh hK_even a).1 α heven

end

end Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4DForged1
