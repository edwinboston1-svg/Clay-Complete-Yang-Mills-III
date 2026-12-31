/-
  OptionsForged138.lean -- G138 (the Clay spec page's section 89): row UR4 handed a term of the
  rung contract at the base `1`.  `carrier_unboundedCold_of_rung3_from_zero` asks the base `0`,
  where the base box is free; at the base `1` a cold box would have to be supplied.
  Expected: REFUSED, one error, an application type mismatch at `R3`.
-/
import Aperanton.RungOrbitUnboundedCold4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D

theorem forged138 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R3 : InterfaceIRung3 (swapDefect4D G C.wilsonPlaq) 1)
    (h : ∀ B : ℝ, ∃ m : ℕ, B ≤ rungβ R3 m) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  carrier_unboundedCold_of_rung3_from_zero G C R3 h
