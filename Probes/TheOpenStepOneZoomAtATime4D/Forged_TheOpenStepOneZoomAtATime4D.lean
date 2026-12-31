/-
  A forged claim against the module TheOpenStepOneZoomAtATime4D. STAKED 2026-12-24 BEFORE THE RUN:
  the claim below says that there are cold boxes at settings beyond every bound, with no hypothesis.
  The module holds this only from the hypothesis that each zoom loses less than a tenth. The compile
  is to end with LEAN_RC=1 and one error, a type mismatch at the term of the claim.
-/
import Aperanton.TheOpenStepOneZoomAtATime4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.LatticeGaugeModel4D Aperanton.EachZoom4D
open Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold (UnboundedCold)

theorem forged_unboundedCold {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_each_zoom L
