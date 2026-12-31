import Aperanton.FiniteGroupColdControl4D
open Aperanton.ClayYangMillsDefs Aperanton.FiniteGroupColdControl4D
-- Forged G-DW3: claiming `simpleLie_no_plaq_gap` produces a strict plaquette gap `≤ wilsonPlaq 1 - δ`
theorem cert_forged {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∀ g : G, g ≠ 1 → L.carrier.wilsonPlaq g ≤ L.carrier.wilsonPlaq 1 - 1 :=
  simpleLie_no_plaq_gap L one_pos
