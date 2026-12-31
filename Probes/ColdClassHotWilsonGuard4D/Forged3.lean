/- Forged3: membership at coupling 0 only goes to CG2. Expected: a type mismatch. -/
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
    (hzero : wilsonTheory G L.carrier.continuous_wilsonPlaq 0 ∈ 𝒜) :
    ¬ ColdAt G 𝒜 M :=
  not_coldAt_of_unbounded_wilsonTheory_mem L hzero
