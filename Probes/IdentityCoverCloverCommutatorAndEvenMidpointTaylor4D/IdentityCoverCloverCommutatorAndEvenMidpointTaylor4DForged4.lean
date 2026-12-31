/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D

/-!
# Forged Control 4 (`IdentityCoverCloverCommutatorAndEvenMidpointTaylor4DForged4`)

Relaxes `0 < δ` to `0 ≤ δ` in `uvAnnulusRadius_eventually_ge_rung_and_combesThomas_weibull`. Must
fail to compile (`LEAN_RC=1`, `errors=1`, `warnings=0`, `mvars=0`); refuted by
`p5d_forged4_countermodel` in `Probe.lean`.

## What this file does not prove

- Intentionally forged control; must fail compilation.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4DForged4

open Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D

theorem forged_uvAnnulusRadius_with_zero_delta
    {ℓ_conf δ : ℝ} (M₁ : ℕ) [hM₁ : NeZero M₁]
    (hℓ : 0 < ℓ_conf) (hδ_nn : 0 ≤ δ) :
    ∀ᶠ m : ℕ in atTop,
      1 ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) ∧
      m ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) :=
  @uvAnnulusRadius_eventually_ge_rung_and_combesThomas_weibull.2.1 ℓ_conf δ M₁ hM₁ hℓ hδ_nn

end Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4DForged4
