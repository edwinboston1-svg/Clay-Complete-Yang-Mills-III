/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpatialSectorExchangeAndNeutralDoubling4D

/-!
Control 2 of SpatialSectorExchangeAndNeutralDoubling4D:
Claims `0 ≤ spatialNeutralDefect` in place of `-Real.log 4 ≤ spatialNeutralDefect`
(false on 4D Z_2 at beta = 0.85 where spatialNeutralDefect = -0.192504 < 0).
Expected: `LEAN_RC=1`, `errors=1` (type mismatch at `neg_log_four_le_spatialNeutralDefect`).
-/

set_option autoImplicit false

namespace Aperanton.SpatialSectorExchangeAndNeutralDoubling4DForged2

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SpatialSectorExchangeAndNeutralDoubling4D

theorem forged2 {β : ℝ} (hβ : 0 ≤ β)
    (j : Fin 3) (T : ℕ) [NeZero T] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (X : ℕ) [NeZero X] :
    0 ≤ spatialNeutralDefect SU2Group su2FundRep β j T Ms X su2Twist :=
  neg_log_four_le_spatialNeutralDefect SU2Group su2FundRep hβ j T Ms X
    su2NegOne_mem_center su2FundRep_ρ_negOne

end Aperanton.SpatialSectorExchangeAndNeutralDoubling4DForged2
