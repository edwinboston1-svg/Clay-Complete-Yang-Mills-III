/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D

/-!
# Forged Control 4 (`BCOW1c` omitting inversion symmetry): `F v = F v` instead of `F (-v) = F v`

Bends `hEven : F (-v) = F v` in `even_kernel_odd_taylor_drop_preserves_bound` to `F v = F v`.
Countermodel (compiled in `Probe.k5_compiled_countermodels_for_forged1_and_forged4`): for the pure
dipole `F v = (v 0 : ℂ)` at `v = ![1, 0, 0, 0]` with `S_jet = {![1, 0, 0, 0]}`, `c ≡ 1`, and
`B_rem = 0`, the full jet has error `0 ≤ 0` at `±v`, whereas dropping odd degrees leaves error
`‖1 - 0‖ = 1 > 0`.
Must fail with `LEAN_RC=1`, `errors=1`, `warnings=0`, and `0` `?m.` metavariables.

## What this file does not prove
Intentional negative control; proves no theorem.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4DForged4

open Finset
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D

noncomputable section

theorem forged_odd_taylor_drop_without_evenness
    (F : Spacetime4 → ℂ) (S_jet : Finset (Fin 4 → ℕ)) (c : (Fin 4 → ℕ) → ℂ)
    {v : Spacetime4} {B_rem : ℝ}
    (hRefl : F v = F v)
    (h_pos : ‖F v - ∑ α ∈ S_jet, c α * (monom4D α v : ℂ)‖ ≤ B_rem)
    (h_neg : ‖F (-v) - ∑ α ∈ S_jet, c α * (monom4D α (-v) : ℂ)‖ ≤ B_rem) :
    ‖F v - ∑ α ∈ S_jet.filter (fun α ↦ deg4D α % 2 = 0), c α * (monom4D α v : ℂ)‖ ≤ B_rem :=
  even_kernel_odd_taylor_drop_preserves_bound F S_jet c (v := v) (B_rem := B_rem)
    hRefl h_pos h_neg

end

end Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4DForged4
