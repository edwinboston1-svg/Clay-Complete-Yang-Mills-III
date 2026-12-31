/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

/-!
# Forged Control 2 for `Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D`

Bends `exists_frustrated_plaquette_on_twoTorus` (`MFCI3b`) by omitting `hodd` (odd `ZMod 2` flux
through the `(0, 1)` 2-torus).
Countermodel: on `N = fun _ ↦ 2`, take `ζ = 0` and `σ = 0`; then `ζ p + isingD1 σ p = 0` for every
plaquette `p`, so zero plaquettes are frustrated.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D.Forged2

open Aperanton.LatticeGaugeModel4D
open Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

theorem forged_frustrated_plaquette_without_odd_flux {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (x₂ : ZMod (N 2)) (x₃ : ZMod (N 3)) (ζ : Plaquette4D N → ZMod 2) :
    ∀ σ : Link4D N → ZMod 2, ∃ ty : ZMod (N 0) × ZMod (N 1),
      ζ (site4DOf ty.1 ty.2 x₂ x₃, ⟨(0, 1), zero_lt_one⟩) +
        isingD1 σ (site4DOf ty.1 ty.2 x₂ x₃, ⟨(0, 1), zero_lt_one⟩) ≠ 0 :=
  exists_frustrated_plaquette_on_twoTorus x₂ x₃ ζ

end Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D.Forged2
