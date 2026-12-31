import Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CompactCrossoverColdCarryingAndAllCoverUNB4D
open Aperanton.CompactWindowFreeLandingColdGainAndTwoStageWeld4D

/- PROBE 1 (the degenerate instance: the empty window). At `β_uv = 0 ≤ β_anchor = 1` no coupling
   is asked and the statement holds. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G) :
    CompactWindowColdGainHyp L 1 0 :=
  compactWindowColdGain_of_window_empty L (by norm_num)

/- PROBE 2 (root 943's exact-landing statement gives the free-landing statement at the level of
   the swap defect). -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {β_anchor β_uv : ℝ} (h0 : 0 ≤ β_anchor)
    (h : CompactWindowColdTiltCarryHyp L β_anchor β_uv) :
    CompactWindowColdGainHyp L β_anchor β_uv :=
  compactWindowColdGain_of_coldTiltFreeLanding L h0
    (compactWindowColdTiltFreeLanding_of_carry L h)

/- PROBE 3 (an exact landing meets a given coupling). For a step `δ` with
   `0 < δ ≤ β_b - β_anchor`, the coupling `b = β_b - δ` lies in `[β_anchor, β_b)` and its exact
   landing `b + δ` is `β_b`. -/
example (β_anchor β_b δ : ℝ) (hδ : 0 < δ) (h : δ ≤ β_b - β_anchor) :
    β_anchor ≤ β_b - δ ∧ β_b - δ < β_b ∧ β_b - δ + δ = β_b :=
  ⟨by linarith, by linarith, by ring⟩
