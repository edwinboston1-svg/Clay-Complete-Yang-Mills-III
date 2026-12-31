/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelEuclideanWardOPEAndCP104D

/-!
# Control `Forged2` for `Aperanton.MultiChannelEuclideanWardOPEAndCP104D`

Bends the unit-vector condition `euclidNorm4 u₁ = 1` in `clayComplete_ope_identity_uv_isotropy`
on `SU2Group` to `0 ≤ euclidNorm4 u₁` (mathematically sharp since `u₁ = 0` collapses `r • u₁ = 0`).
Lean must refuse `hu1_bad` with a single type mismatch and zero metavariables.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelEuclideanWardOPEAndCP104DForged2

open Filter Set Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelEuclideanWardOPEAndCP104D

theorem forged2_zero_allowed_u1_in_ope_isotropy
    (Q : ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup)
    (u₁ u₂ : Spacetime4) (hu1_bad : 0 ≤ euclidNorm4 u₁) (hu₂ : euclidNorm4 u₂ = 1) :
    Tendsto (fun r : ℝ ↦
        Q.jw4_wilson_ope.wilsonIdentityC .scalar0pp .scalar0pp (r • u₁) /
          Q.jw4_wilson_ope.wilsonIdentityC .scalar0pp .scalar0pp (r • u₂))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) :=
  (@clayComplete_ope_identity_uv_isotropy SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    su2IsCompactConnectedSimpleLieGroup Q u₁ u₂ hu1_bad hu₂).1

end Aperanton.MultiChannelEuclideanWardOPEAndCP104DForged2
