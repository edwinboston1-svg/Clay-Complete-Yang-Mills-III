import Aperanton.LevelsHalveFromZeroCouplingRefutedAndSecondLevel4D

/-! Control 2 of `LevelsHalveFromZeroCouplingRefutedAndSecondLevel4D`:
LZ5 at the truncation 0: a proof of `0 ≤ 0` is given where `1 ≤ 0` is asked. Lean must refuse
it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.LevelsHalvingUnboundedCold4D
open Aperanton.LevelsHalveFromZeroCouplingRefutedAndSecondLevel4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ} (hβ : 0 < β) :
    ¬ LevelsHalve G (slice4 1) C.rep 0 β 0 :=
  not_levelsHalve_from_zero G C hβ (le_refl 0)
