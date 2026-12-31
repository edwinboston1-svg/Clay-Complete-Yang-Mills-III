/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AllTwentySimpleFamiliesComplete4D

/-!
# Forged control 3 for `Aperanton.AllTwentySimpleFamiliesComplete4D`

Bends `Continuous Obs` to `Measurable Obs` in the 4D `ymExpect4D` cover pullback of
`all20_ymExpect4D_faithful_closedLoop_gauge_inv` (`Application type mismatch` at `hObs`).
-/

set_option autoImplicit false

namespace Aperanton.Probes.Layer0.AllTwentySimpleFamiliesComplete4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClayCompleteJaffeWittenTarget4D Aperanton.AllTwentySimpleFamiliesComplete4D

example (F : CompactSimpleGaugeFamily) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (FC_F : FaithfulGaugeCarrier G_F F.faithfulRepDim)
      (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc)
      (_ : IsTopologicalGroup G_sc) (_ : CompactSpace G_sc) (_ : T2Space G_sc)
      (_ : SecondCountableTopology G_sc) (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
      (π : G_sc →* G_F),
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ)
        (Obs : (Link4D N → G_F) → ℝ), Measurable Obs →
        ymExpect4D G_sc (FC_F.wilsonPlaq ∘ π) β N (fun U ↦ Obs (fun e ↦ π (U e))) =
          ymExpect4D G_F FC_F.wilsonPlaq β N Obs := by
  obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, _, FC_F,
    G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, _, π,
    _, _, _, _, _, hpull⟩ := all20_ymExpect4D_faithful_closedLoop_gauge_inv F
  let _ := iG1; let _ := iG2; let _ := iG3; let _ := iG4
  let _ := iG5; let _ := iG6; let _ := iG7; let _ := iG8
  let _ := iS1; let _ := iS2; let _ := iS3; let _ := iS4
  let _ := iS5; let _ := iS6; let _ := iS7; let _ := iS8
  exact ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, FC_F,
    G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, π,
    fun {N} _ β Obs hObs ↦ (hpull β).2.2 Obs hObs⟩

end Aperanton.Probes.Layer0.AllTwentySimpleFamiliesComplete4D
