/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

/-!
# Forged Control 1 for `Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D`

Countermodel: for any `K ≥ 1` slice mode `i` with `gramModeDegMean > 0` (`polyModeFn` carries
`(√β)^deg`), `gramFactoredRayleigh i / gramEig i` strictly exceeds `gramModeSpatialMean i` by
`gramModeDegMean i / β > 0`. Forges dropping `+ gramModeDegMean ... / β` in `GSFD1c`. Must fail
with 1 error, 0 warnings, and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D.Forged1

open Aperanton.LatticeGaugeModel4D
open Aperanton.TraceRung
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

theorem forged_drop_temporal_degree_term
    (M : Fin 3 → ℕ) [instM : ∀ a, NeZero (M a)] (K : ℕ) (β : ℝ) (hβ : 0 < β)
    (i : SliceMode M 3 K) (hi : 0 < gramEig SU3Group M su3FundRep β K i) :
    gramFactoredRayleigh SU3Group M su3FundRep β K i /
      gramEig SU3Group M su3FundRep β K i =
        gramModeSpatialMean SU3Group M su3FundRep β K i := by
  let i1 : Group SU3Group := inferInstance
  let i2 : TopologicalSpace SU3Group := inferInstance
  let i3 : IsTopologicalGroup SU3Group := inferInstance
  let i4 : CompactSpace SU3Group := inferInstance
  let i5 : SecondCountableTopology SU3Group := inferInstance
  let i6 : MeasurableSpace SU3Group := inferInstance
  let i7 : BorelSpace SU3Group := inferInstance
  exact (@gramFactoredRayleigh_div_gramEig_eq_spatial_add_deg
    SU3Group i1 i2 i3 i4 i5 i6 i7 M instM 3 K su3FundRep β hβ).2.1 hi

end Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D.Forged1
