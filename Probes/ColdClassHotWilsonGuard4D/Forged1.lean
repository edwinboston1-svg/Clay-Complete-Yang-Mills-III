/- Forged1: the defect's threshold is bent from 1/80 to 1. Expected: a type mismatch. -/
import Aperanton.ColdClassHotWilsonGuard4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.GradedBridgeReduction4D Aperanton.ColdClassHotWilsonGuard4D

example
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} [NeZero M]
    {𝒜 : Set (SideTheory G)}
    (hweak : ∀ T ∈ 𝒜, theoryDefect G T M ≤ 1) :
    ∃ b : ℝ, ∀ β : ℝ, b < β → 0 ≤ β →
      wilsonTheory G L.carrier.continuous_wilsonPlaq β ∉ 𝒜 :=
  exists_threshold_wilsonTheory_notMem_of_coldAt L hweak
