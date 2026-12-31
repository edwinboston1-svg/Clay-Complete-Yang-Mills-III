import Aperanton.FiniteGroupColdControl4D

set_option linter.style.header false
set_option linter.style.longLine false
set_option autoImplicit false

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.FiniteGroupColdControl4D

-- Forged 1 (written 2026-12-02): a HYPOTHESIS is bent and handed to the module's own row.
-- `simpleLie_no_plaq_gap` asks a margin `0 < δ`; here only `0 ≤ δ` is assumed. The unbent copy
-- is K-FG1 of `FiniteGroupColdControlProbe`.
theorem forged_no_plaq_gap_at_zero_margin {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ g : G, g ≠ 1 ∧ L.carrier.wilsonPlaq 1 - δ < L.carrier.wilsonPlaq g :=
  simpleLie_no_plaq_gap L hδ
