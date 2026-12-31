/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D

/-!
# Forged Control 2 for `Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D`

Drops `Tendsto β_sc atTop atTop` (passes constant `β_sc ≡ 0` with `0 ≤ β_sc m`) in
`spanningCutSet_hlf_discharge_of_tendsto_atTop`. Must fail with `1` type error and `0` `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4DForged2

open Filter Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D

noncomputable section

private def su3F : FaithfulGaugeCarrier (SUNGroup 3) 3 :=
  sunFaithfulGaugeCarrier 3 (by decide)

theorem forged2_drop_beta_tendsto_atTop
    (hβ_nn : ∀ m : ℕ, (0 : ℝ) ≤ (fun _ : ℕ ↦ (0 : ℝ)) m) :
    ∀ᶠ m : ℕ in atTop, ∀ (M n R : ℕ) [NeZero M], M = 2 * n → 1 ≤ R →
      ymExpect4D (SUNGroup 3) su3F.wilsonPlaq 0 (cube4 M)
          ((spanningCutSetGoodEvent4D su3F (1 / 4) M R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) * Real.exp (-(kappaBanachUV * (R : ℝ))) := by
  have h := spanningCutSet_hlf_discharge_of_tendsto_atTop su3F (ε₀ := 1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 4) (β_sc := fun _ ↦ (0 : ℝ))
  exact h hβ_nn

end

end Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4DForged2
