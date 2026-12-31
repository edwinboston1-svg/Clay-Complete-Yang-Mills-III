/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExceptionalCompactLieGroups4D

/-!
# Control `Forged4` for `Aperanton.ExceptionalCompactLieGroups4D`

The bound of `exceptional7_central_cover_and_plaquette_largeField` with the hypothesis of even
sides dropped: it is claimed on every box. The proof has to hand the theorem a proof that the
sides are even, and offers `rfl`. Lean must refuse that `rfl` with a type mismatch.

The box is named in the call (`N := N`). Left to be inferred, Lean takes the `rfl` at its word and
reads the box as `fun μ ↦ 2 * n μ`, and then stops later, at the plaquette, for another reason.
-/

set_option autoImplicit false

namespace Aperanton.Probes.Layer0.ExceptionalCompactLieGroups4DForged4

open MeasureTheory Aperanton Aperanton.LatticeGaugeModel4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.ExceptionalCompactLieGroups4D

theorem forged4_plaquette_bound_on_every_box
    (F : CompactSimpleGaugeFamily) (hF : IsExceptionalFamily F) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : SecondCountableTopology G)
      (_ : MeasurableSpace G) (_ : BorelSpace G)
      (L : IsCompactConnectedSimpleLieGroup G),
      ∃ C_rate : ℝ, 0 < C_rate ∧
        ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ),
        ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
          wilsonProb4D G L.carrier.wilsonPlaq β N
              {U | δ ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
            C_rate * β ^ (8 * F.lieDim) * Real.exp (-(β * δ)) := by
  obtain ⟨G, _, _, _, _, _, _, _, _, L, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, C_rate, hC, hplaq⟩ :=
    exceptional7_central_cover_and_plaquette_largeField F hF
  exact ⟨G, _, _, _, _, _, _, _, _, L, C_rate, hC,
    fun {N} _ n {β} hβ p δ ↦ hplaq (N := N) n (fun _ ↦ rfl) hβ p δ⟩

end Aperanton.Probes.Layer0.ExceptionalCompactLieGroups4DForged4
