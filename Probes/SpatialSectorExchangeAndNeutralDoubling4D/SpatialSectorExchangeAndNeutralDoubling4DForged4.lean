/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpatialSectorExchangeAndNeutralDoubling4D

/-!
Control 4 of SpatialSectorExchangeAndNeutralDoubling4D:
Bends the sharp `1 / 70` contracting bar hypothesis to the non-contracting `1 / 69` bar
(`1 / 69 < F_4d_sharp (1 / 69)`) in `swapDefect4D_sixteen_mul_le_eighty_of_le_seventy`.
Expected: `LEAN_RC=1`, `errors=1` (type mismatch at `h_too_hot`).
-/

set_option autoImplicit false

namespace Aperanton.SpatialSectorExchangeAndNeutralDoubling4DForged4

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SwapDefectEnlargement
open Aperanton.SpatialSectorExchangeAndNeutralDoubling4D

theorem forged4 (β : ℝ) (N : ℕ)
    (h_too_hot : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 69) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β (16 * N) ≤ 1 / 80 :=
  swapDefect4D_sixteen_mul_le_eighty_of_le_seventy SU2Group su2FundRep β N h_too_hot

end Aperanton.SpatialSectorExchangeAndNeutralDoubling4DForged4
