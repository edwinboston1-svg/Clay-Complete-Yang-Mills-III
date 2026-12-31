import Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D

/- FORGED CONTROL. A false claim that must be rejected: the free-landing statement FAILS at the
   empty window `[1, 0)` (the module proves that it holds there, with nothing asked). -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G) :
    ¬ CompactWindowColdGainHyp L 1 0 :=
  compactWindowColdGain_of_window_empty L (by norm_num : (0 : ℝ) ≤ 1)
