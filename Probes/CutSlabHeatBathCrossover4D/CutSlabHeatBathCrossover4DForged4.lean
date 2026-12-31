/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CutSlabHeatBathCrossover4D

/-! # Negative Control `Forged4` for `Aperanton.CutSlabHeatBathCrossover4D` -/

set_option autoImplicit false

namespace Aperanton.CutSlabHeatBathCrossover4DForged4

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CutSlabHeatBathCrossover4D

/-- `Forged4`: Passes a bare algebraic homomorphism `(φ : G →* Circle)` with `(hone : φ 1 = 1)`
    in place of `(hcont : Continuous φ)` in `simpleLie_continuous_circleHom_eq_one`. -/
theorem forged_discontinuous_circleHom
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (φ : G →* Circle) (hone : φ 1 = 1) :
    0 < killingRatio L ∧ φ = 1 :=
  simpleLie_continuous_circleHom_eq_one (G := G) L φ hone

end Aperanton.CutSlabHeatBathCrossover4DForged4
