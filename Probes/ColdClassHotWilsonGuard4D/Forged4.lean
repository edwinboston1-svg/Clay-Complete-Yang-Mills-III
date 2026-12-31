/- Forged4: CG1 is asked for exclusion with no threshold. Expected: a type mismatch. -/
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
    (hcold : ColdAt G 𝒜 M) :
    ∀ β : ℝ, 0 ≤ β → wilsonTheory G L.carrier.continuous_wilsonPlaq β ∉ 𝒜 :=
  exists_threshold_wilsonTheory_notMem_of_coldAt L hcold
