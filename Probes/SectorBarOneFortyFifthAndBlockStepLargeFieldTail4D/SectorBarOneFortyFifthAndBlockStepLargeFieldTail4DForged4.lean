import Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4D

/-!
# Forged control 4 (the sign of the coupling, bent), written 2026-12-01

Gives `su2_cold_sixteen_of_neutralFlux_le_one_fortyfifth` a coupling with `−1 ≤ β` where the
theorem asks `0 ≤ β` (the sector split of the swap defect is proved for `β ≥ 0`). Must fail
with one type mismatch at `hβ_bad`.
-/

set_option autoImplicit false

namespace Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4D

theorem forged4_negative_coupling {β : ℝ} (hβ_bad : -1 ≤ β) (L : ℕ) [NeZero L]
    (h : su2NeutralDefect β L + 2 * Real.log (1 + su2FluxHalf β L) ≤ 1 / 45) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β (16 * L) ≤ 1 / 80 :=
  su2_cold_sixteen_of_neutralFlux_le_one_fortyfifth hβ_bad L h

end Aperanton.SectorBarOneFortyFifthAndBlockStepLargeFieldTail4DForged4
