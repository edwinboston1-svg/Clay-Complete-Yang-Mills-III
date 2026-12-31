/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

/-!
# Forged Control 4 for `Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D`

Bends `gks_second_ginibre_cov_nonneg` (`MFCI4d`) by omitting `hJ : ∀ i ∈ S, 0 ≤ J i`.
Countermodel: on `E = Fin 2`, `ι = Unit`, `S = {()}`, `A () = fun _ ↦ 1`, `J () = -1 < 0`,
`B = Pi.single 0 1`, `C = Pi.single 1 1`, both one-spin sums vanish while the two-spin expectation
is negative (`sinh (-1) < 0`), making the unnormalized covariance strictly negative.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D.Forged4

open Finset BigOperators
open Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D

noncomputable section

theorem forged_gks_second_without_ferromagnetic_couplings {E ι : Type*} [Fintype E] [DecidableEq E]
    (S : Finset ι) (J : ι → ℝ) (A : ι → E → ZMod 2) :
    ∀ B C : E → ZMod 2,
      0 ≤ (∑ σ : E → ZMod 2, Real.exp (walshHamiltonian S J A σ)) *
            (∑ σ : E → ZMod 2,
              walshChar B σ * walshChar C σ * Real.exp (walshHamiltonian S J A σ)) -
          (∑ σ : E → ZMod 2, walshChar B σ * Real.exp (walshHamiltonian S J A σ)) *
            (∑ σ : E → ZMod 2, walshChar C σ * Real.exp (walshHamiltonian S J A σ)) :=
  @gks_second_ginibre_cov_nonneg E ι inferInstance inferInstance S J A

end

end Aperanton.MonopoleFreeCosetIsingAndThinVortexFreeze4D.Forged4
