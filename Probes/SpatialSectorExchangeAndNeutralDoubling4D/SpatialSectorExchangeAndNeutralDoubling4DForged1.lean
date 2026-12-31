/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpatialSectorExchangeAndNeutralDoubling4D

/-!
Control 1 of SpatialSectorExchangeAndNeutralDoubling4D:
Reverses the spatial exchange inequality of `su2_sector_zero_spatial_exchange`.
Expected: `LEAN_RC=1`, `errors=1` (type mismatch at `su2_sector_zero_spatial_exchange`).
-/

set_option autoImplicit false

namespace Aperanton.SpatialSectorExchangeAndNeutralDoubling4DForged1

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SpatialSectorExchangeAndNeutralDoubling4D

theorem forged1 {β : ℝ} (hβ : 0 ≤ β)
    (T : ℕ) [NeZero T] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (j : Fin 3)
    (X : ℕ) [NeZero X] (p r : ℕ) {Xp Xr Xpr : ℕ} [NeZero Xp] [NeZero Xr] [NeZero Xpr]
    (hp : Xp = X + p) (hr : Xr = X + r) (hpr : Xpr = X + p + r)
    [∀ a, NeZero (Function.update Ms j X a)]
    [∀ a, NeZero (Function.update Ms j Xp a)]
    [∀ a, NeZero (Function.update Ms j Xr a)]
    [∀ a, NeZero (Function.update Ms j Xpr a)] :
    sector SU2Group (charPlaq SU2Group su2FundRep) β
        (cons4 T (Function.update Ms j X)) su2Twist 0 *
      sector SU2Group (charPlaq SU2Group su2FundRep) β
        (cons4 T (Function.update Ms j Xpr)) su2Twist 0 ≤
    sector SU2Group (charPlaq SU2Group su2FundRep) β
        (cons4 T (Function.update Ms j Xp)) su2Twist 0 *
      sector SU2Group (charPlaq SU2Group su2FundRep) β
        (cons4 T (Function.update Ms j Xr)) su2Twist 0 :=
  su2_sector_zero_spatial_exchange hβ T Ms j X p r hp hr hpr

end Aperanton.SpatialSectorExchangeAndNeutralDoubling4DForged1
