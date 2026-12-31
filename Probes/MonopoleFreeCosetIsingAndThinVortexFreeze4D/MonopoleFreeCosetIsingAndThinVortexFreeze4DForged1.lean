/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

/-!
# Forged Control 1 for `Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D`

Bends `isingGaugePartition4D_thick_vortex_match` (`MFCI2d`) by omitting the monopole-free sector
matching hypothesis `hmatch : ∀ p, realNegBit (K p) = ζ p + isingD1 γ p`.
Countermodel: on `N = fun _ ↦ 2`, take `K ≡ 1` (`realNegBit ∘ K ≡ 0`) and `ζ` with odd sum `1` on
one `(0, 1)` 2-torus; then every `σ` leaves at least one plaquette frustrated (`MFCI3b`), so
`isingGaugePartition4D K ζ < isingGaugePartition4D |K| 0`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D.Forged1

open Aperanton.LatticeGaugeModel4D
open Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

noncomputable section

theorem forged_thick_vortex_match_without_hmatch {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (K : Plaquette4D N → ℝ) (ζ : Plaquette4D N → ZMod 2) (γ : Link4D N → ZMod 2) :
    isingGaugePartition4D K ζ = isingGaugePartition4D (fun p ↦ |K p|) 0 :=
  isingGaugePartition4D_thick_vortex_match K ζ γ

end

end Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D.Forged1
