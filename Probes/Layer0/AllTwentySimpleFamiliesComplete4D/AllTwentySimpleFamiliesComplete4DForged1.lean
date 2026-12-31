/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllTwentySimpleFamiliesComplete4D

/-!
# Forged control 1 for `Aperanton.AllTwentySimpleFamiliesComplete4D`

Bends `1 ≤ β` to `0 ≤ β` in the 4D `wilsonProb4D` single-plaquette bound of
`every_compactSimpleGaugeFamily_realized` (`Application type mismatch` at `hβ`).
-/

set_option autoImplicit false

namespace Aperanton.Probes.Layer0.AllTwentySimpleFamiliesComplete4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.AllTwentySimpleFamiliesComplete4D

example (F : CompactSimpleGaugeFamily) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F) (C_rate : ℝ),
      0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 0 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D G_F L_F.carrier.wilsonPlaq β N
            {U | δ ≤ (L_F.repDim : ℝ) - L_F.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ (8 * simpleLieDim L_F) * Real.exp (-(β * δ)) := by
  obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, _,
    _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    C_rate, hC, hbound⟩ := every_compactSimpleGaugeFamily_realized F
  let _ := iG1; let _ := iG2; let _ := iG3; let _ := iG4
  let _ := iG5; let _ := iG6; let _ := iG7; let _ := iG8
  exact ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F, C_rate, hC,
    fun {N} instN n hN {β} hβ p δ ↦ @hbound N instN n hN β hβ p δ⟩

end Aperanton.Probes.Layer0.AllTwentySimpleFamiliesComplete4D
