/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D

/-!
# Forged Control 1 for `Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D`

Bends the lattice-measure coupling positivity hypothesis `0 < β_G` of
`feynmanPlaquette_quarticTadpole_cancels_hasenfratzShift` (`QDBD2b`) to `hβ_bad : 0 ≤ β_G`
(since at `β_G = 0` the Feynman plaquette propagator `1 / (2 * β_G)` degenerates).
Lean must refuse with `LEAN_RC=1`, `errors=1`, `warnings=0`, and zero `?m` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.QuotientDuhamelAndTwoBridgeDischarge4DForged1

open Set
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D

theorem forged1_tadpole_cancel_with_nonneg_beta_instead_of_pos
    (G_sc G : Type)
    [iGsc : Group G_sc] [tGsc : TopologicalSpace G_sc] [cGsc : CompactSpace G_sc]
    [iG : Group G] [tG : TopologicalSpace G] [tgG : IsTopologicalGroup G]
    [cG : CompactSpace G] [t2G : T2Space G] [scG : SecondCountableTopology G]
    [mG : MeasurableSpace G] [bG : BorelSpace G]
    (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite)
    (β_G : ℝ) (hβ_bad : 0 ≤ β_G) (X : F_sc.lieAlg) :
    True := by
  have _h := @feynmanPlaquette_quarticTadpole_cancels_hasenfratzShift
    G_sc G iGsc tGsc cGsc iG tG tgG cG t2G scG mG bG
    d_sc F_sc L π hπ_cont hπ_surj hker_fin β_G hβ_bad X
  trivial

end Aperanton.QuotientDuhamelAndTwoBridgeDischarge4DForged1
