import Aperanton.ColdPointRatesCorrelatorClayWeld4D

/-! Known answer of `ColdPointRatesCorrelatorClayWeld4D` (section 32.6 of the pair-tensor page):
the weld is RC4 of root 814 followed by `CFP1`; so (UNB) alone, with the same two other
hypotheses, gives the same conclusion with the same constant, and the weld's hypothesis on the
rates is used only through (UNB). -/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold
open Aperanton.OneSidedRatesAtColdPointsUnboundedCold4D
open Aperanton.ColdPointRatesCorrelatorClayWeld4D

noncomputable section

/-- The rates at cold points give (UNB) for the carrier of record of a simple group: the one
    step of the weld that is not `CFP1`. -/
example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {c : ℝ} (hc : 0 < c)
    (h : ColdPointRatesHyp G L.carrier (1 / (430 * (L.repDim : ℝ))) c) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_coldPointRates G L.carrier hc h

end
