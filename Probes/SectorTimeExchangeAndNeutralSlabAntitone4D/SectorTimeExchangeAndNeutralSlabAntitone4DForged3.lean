/-
Control 3 of the module SectorTimeExchangeAndNeutralSlabAntitone4D
(the Clay-synthesis page, section 9AG). 2026-11-29.
The slice half is claimed from STX5: the neutral defect of the box of side 2 L (over the slice
(4L)^3) against the neutral defect of the box of side L.
Expected: exactly one error.
-/
import Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4D

set_option autoImplicit false

namespace Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4DForged3

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSlab4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4D

theorem forged3 {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] [NeZero (2 * L)] :
    su2NeutralDefect β (2 * L) ≤ su2NeutralDefect β L :=
  su2_slabNeutralDefect_le hβ L (2 * L) (Nat.le_mul_of_pos_left L two_pos)

end Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4DForged3
