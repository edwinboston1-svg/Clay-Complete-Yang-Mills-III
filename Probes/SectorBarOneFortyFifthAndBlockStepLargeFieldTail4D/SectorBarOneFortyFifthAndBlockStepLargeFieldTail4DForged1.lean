import Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4D

/-!
# Forged control 1 (the hypothesis on the sectors of Wilson's measure, bent), written 2026-12-01

Gives `su2_unboundedCold_of_neutralFlux_le_one_fortyfifth` the sector hypothesis at the bar
`1/40` where the theorem asks `1/45`. Must fail with one type mismatch at `hhot_bad`.
-/

set_option autoImplicit false

namespace Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4D

theorem forged1_bar_one_fortieth
    (hhot_bad : ∀ B : ℝ, ∃ (β : ℝ) (L : ℕ) (hL : NeZero L),
      B ≤ β ∧ 0 ≤ β ∧
      (letI := hL
       su2NeutralDefect β L + 2 * Real.log (1 + su2FluxHalf β L) ≤ 1 / 40)) :
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
  (su2_unboundedCold_of_neutralFlux_le_one_fortyfifth hhot_bad).2

end Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4DForged1
