/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExceptionalCompactLieGroups4D

/-!
# Control `Forged1` for `Aperanton.ExceptionalCompactLieGroups4D`

The single-plaquette bound of `G_2` under the lattice measure `wilsonProb4D`, claimed for every
`0 ≤ β` where `g2_plaquette_largeField_evenBox` gives it for `1 ≤ β`. Lean must refuse the
argument `hβ` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.Probes.Layer0.ExceptionalCompactLieGroups4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.ClayYangMillsDefs Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.ExceptionalCompactLieGroups4D

theorem forged1_g2_plaquette_bound_for_every_nonnegative_coupling :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 0 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D G2CompactGroup g2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N
            {U | δ ≤ 7 - g2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ 112 * Real.exp (-(β * δ)) := by
  obtain ⟨_, C_rate, hC, hbound⟩ := g2_plaquette_largeField_evenBox
  exact ⟨C_rate, hC, fun {N} _ n hN {β} hβ p δ ↦ hbound n hN hβ p δ⟩

end Aperanton.Probes.Layer0.ExceptionalCompactLieGroups4DForged1
