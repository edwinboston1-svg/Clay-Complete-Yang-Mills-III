/- Forged2: membership for couplings up to 1 only goes to CG3. Expected: a type mismatch. -/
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
    (hsmall : ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
      wilsonTheory G L.carrier.continuous_wilsonPlaq β ∈ 𝒜) :
    ¬ ColdAt G 𝒜 M :=
  not_coldAt_of_forall_wilsonTheory_mem L hsmall
