/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelLatticeUVAndCover4D

/-!
# Control `Forged1` for `Aperanton.MultiChannelLatticeUVAndCover4D`

Bends the surjectivity hypothesis `Function.Surjective π_G` of `pullbackGaugeCarrier` to
`Continuous π_G` alone (`hπ_cont` passed in the `Function.Surjective` slot). For a non-surjective
homomorphism such as `1 : SU2Group →* SONGroup 3`, `1`-dimensional subspaces are invariant so
`IsSubspaceIrreducible` is false (`MCLU1b`). Lean must refuse `hπ_cont` with a single type
mismatch.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelLatticeUVAndCover4DForged1

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.MultiChannelLatticeUVAndCover4D

theorem forged1_pullbackGaugeCarrier_without_surjective
    (π_G : SU2Group →* SONGroup 3) (hπ_cont : Continuous π_G) :
    Nonempty (CompactNonAbelianGaugeCarrier SU2Group 3) :=
  ⟨@pullbackGaugeCarrier SU2Group (SONGroup 3)
      inferInstance inferInstance inferInstance inferInstance 3
      π_G hπ_cont hπ_cont so3IsCompactConnectedSimpleLieGroup.carrier⟩

end Aperanton.MultiChannelLatticeUVAndCover4DForged1
