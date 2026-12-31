/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpatialSectorExchangeAndNeutralDoubling4D

/-!
Control 3 of SpatialSectorExchangeAndNeutralDoubling4D:
Bends the ferromagnetic coupling hypothesis `0 ≤ β` on the lattice Boltzmann measure to `β ≤ 0`
in `slabNeutralDefect_double_le_B_map_and_B_sharp`.
Expected: `LEAN_RC=1`, `errors=1` (type mismatch at `hβ_bad`).
-/

set_option autoImplicit false

namespace Aperanton.SpatialSectorExchangeAndNeutralDoubling4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSlab4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorTimeExchangeAndNeutralSlabAntitone4D
open Aperanton.SpatialSectorExchangeAndNeutralDoubling4D

theorem forged3 {β : ℝ} (hβ_bad : β ≤ 0) (L : ℕ) [NeZero L] [NeZero (2 * L)]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] :
    slabNeutralDefect SU2Group su2FundRep β (2 * L) Ms su2Twist ≤
      SwapDefectSpine.B_map (slabNeutralDefect SU2Group su2FundRep β L Ms su2Twist) :=
  (slabNeutralDefect_double_le_B_map_and_B_sharp SU2Group su2FundRep hβ_bad L Ms
    (fun a _ ↦ su2Twist_mem_center a _) su2Twist_ρ su2Eta_pm su2Eta_add).1

end Aperanton.SpatialSectorExchangeAndNeutralDoubling4DForged3
