import Aperanton.GaugeAveragedBlockKernelAndInvariantFibre4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.GaugeAveragedBlockKernelAndInvariantFibre4D

/- FORGED CONTROL. It must fail on its claim: the average of the constant kernel factor `1` is
   claimed to be `2`; the theorem gives `1`. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} (ν : Measure (Site4D N → G)) [IsProbabilityMeasure ν]
    (U : Link4D N → G) :
    gaugeAveraged G ν (fun _ ↦ (1 : ℝ)) U = 2 :=
  gaugeAveraged_const G ν 1 U
