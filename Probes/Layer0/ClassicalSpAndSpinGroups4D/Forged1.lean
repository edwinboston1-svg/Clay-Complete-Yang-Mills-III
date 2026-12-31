/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClassicalSpAndSpinGroups4D

/-!
# Forged Control 1 for `Aperanton.ClassicalSpAndSpinGroups4D`

Anti-island coupling forgery on `wilsonProb4D`: weakens `1 ≤ β` to `0 ≤ β` in
`spin4k2_plaquette_largeField_sharp_evenBox` (false at `β = 0` where `β ^ (8 * d_𝔤) = 0`; must
fail with `Application type mismatch` at `hβ_bad`).

As first written the proof was a `fun` whose binders did not line up with the implicit binders of
the statement, so Lean refused the side condition `hN` and never reached `hβ_bad`: a refusal of
the binders, not of the claim. Rewritten 2026-11-22 with `intro`, so that the weakened hypothesis
is what Lean refuses.
-/

set_option autoImplicit false

namespace Aperanton.ClassicalSpAndSpinGroups4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.ClayYangMillsDefs Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.ClassicalSpAndSpinGroups4D

theorem forged_beta_nonneg_on_spin4k2_plaquette (k : ℕ) (hk : 2 ≤ k) :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 0 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D (Spin4k2Group k)
            (spin4k2IsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq β N
            {U | δ ≤ ((spin4k2IsCompactConnectedSimpleLieGroup k hk).repDim : ℝ) -
              (spin4k2IsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
                (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ (8 * simpleLieDim (spin4k2IsCompactConnectedSimpleLieGroup k hk)) *
            Real.exp (-(β * δ)) := by
  obtain ⟨C_rate, hC, hbound⟩ := spin4k2_plaquette_largeField_sharp_evenBox k hk
  refine ⟨C_rate, hC, ?_⟩
  intro N _ n hN β hβ_bad p δ
  exact hbound n hN hβ_bad p δ

end Aperanton.ClassicalSpAndSpinGroups4DForged1
