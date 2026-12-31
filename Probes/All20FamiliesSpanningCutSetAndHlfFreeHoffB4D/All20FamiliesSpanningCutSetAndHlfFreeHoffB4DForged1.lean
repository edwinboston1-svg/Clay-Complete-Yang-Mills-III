/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D

/-!
# Forged Control 1 for `Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D`

Drops `0 < ε₀` (passes `0 ≤ ε₀` at `ε₀ = 0`) in `spanningCutSet_hlf_discharge_of_tendsto_atTop`,
directly refuted by `SCHF4`'s `ε₀ = 0` foil (`ymExpect4D = 1` at all `β`). Must fail with `1`
type error and `0` `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4DForged1

open Filter Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D

noncomputable section

private def su3F : FaithfulGaugeCarrier (SUNGroup 3) 3 :=
  sunFaithfulGaugeCarrier 3 (by decide)

theorem forged1_drop_eps_pos
    {β_sc : ℕ → ℝ} (hβ_top : Tendsto β_sc atTop atTop) :
    ∀ᶠ m : ℕ in atTop, ∀ (M n R : ℕ) [NeZero M], M = 2 * n → 1 ≤ R →
      ymExpect4D (SUNGroup 3) su3F.wilsonPlaq (β_sc m) (cube4 M)
          ((spanningCutSetGoodEvent4D su3F 0 M R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
  have h := spanningCutSet_hlf_discharge_of_tendsto_atTop su3F (ε₀ := 0)
  exact h (le_rfl : (0 : ℝ) ≤ 0) hβ_top

end

end Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4DForged1
