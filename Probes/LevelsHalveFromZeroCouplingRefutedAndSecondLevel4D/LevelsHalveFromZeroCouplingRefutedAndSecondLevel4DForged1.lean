import Aperanton.LevelsHalveFromZeroCouplingRefutedAndSecondLevel4D

/-! Control 1 of `LevelsHalveFromZeroCouplingRefutedAndSecondLevel4D`:
LZ5 at the coupling 0: a proof of `0 ≤ 0` is given where `0 < 0` is asked. Lean must refuse
it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.LevelsHalvingUnboundedCold4D
open Aperanton.LevelsHalveFromZeroCouplingRefutedAndSecondLevel4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {K : ℕ} (hK : 1 ≤ K) :
    ¬ LevelsHalve G (slice4 1) C.rep 0 0 K :=
  not_levelsHalve_from_zero G C (le_refl (0 : ℝ)) hK
