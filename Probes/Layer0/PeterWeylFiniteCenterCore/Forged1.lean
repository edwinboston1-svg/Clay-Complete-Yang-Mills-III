import Aperanton.PeterWeylFiniteCenterCore
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Forged Control 1 for `Aperanton.PeterWeylFiniteCenterCore`

Claims the large-field bound of `faithful_wilsonProb4D_plaquette_largeField_of_simple` on
`SU3Group` at every coupling `0 ≤ β`, where the theorem gives it at `1 ≤ β`: the weaker hypothesis
`hβ0 : 0 ≤ β` is handed in the place of `1 ≤ β` (must fail with `LEAN_RC=1`, a type mismatch at
`hβ0`). The bound is on `wilsonProb4D`, the lattice measure.

The first form of this file was a `def … : Prop := by obtain …`: its goal was the type `Prop`, the
existential could not be opened, and Lean stopped at `cases` before the forged step. Rewritten
2026-11-21 as a theorem, so that the bent hypothesis is what Lean refuses.
-/

set_option linter.style.header false
set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PeterWeylFiniteCenterCore

theorem forged1_largeField_bound_at_every_nonneg_coupling :
    ∃ (d : ℕ) (F : FaithfulGaugeCarrier SU3Group d) (C_rate : ℝ),
      2 ≤ d ∧ 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ),
        (∀ μ, N μ = 2 * n μ) →
        ∀ {β : ℝ}, 0 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
          wilsonProb4D SU3Group F.wilsonPlaq β N
              {U | δ ≤ (d : ℝ) -
                F.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
            C_rate * β ^ (8 * simpleLieDim su3IsCompactConnectedSimpleLieGroup) *
              Real.exp (-(β * δ)) := by
  obtain ⟨d, F, C_rate, hd, hC, hbound⟩ :=
    faithful_wilsonProb4D_plaquette_largeField_of_simple SU3Group
      su3IsCompactConnectedSimpleLieGroup
  refine ⟨d, F, C_rate, hd, hC, ?_⟩
  intro N _ n hN β hβ0 p δ
  exact hbound n hN hβ0 p δ
