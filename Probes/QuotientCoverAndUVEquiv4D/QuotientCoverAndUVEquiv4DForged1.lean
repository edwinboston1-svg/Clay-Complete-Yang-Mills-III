/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientCoverAndUVEquiv4D

/-!
# Negative Control G1 for `Aperanton.QuotientCoverAndUVEquiv4D`

Bends the Wilson coupling `β` to a foreign coupling `β'` inside `ymExpect4D_eq_carrierRange`
(must be refused with one `Application type mismatch` at the theorem application).
-/

set_option autoImplicit false

namespace Aperanton.QuotientCoverAndUVEquiv4DForged1

open Aperanton
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.QuotientCoverAndUVEquiv4D

theorem forged_cq_g1
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (β β' : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {F_G : (Link4D N → G) → ℝ} {F_H : (Link4D N → carrierRange L) → ℝ}
    (hcont : Continuous F_H)
    (hfac : ∀ U : Link4D N → G, F_G U = F_H (fun e ↦ carrierOnto L (U e))) :
    ymExpect4D G L.carrier.wilsonPlaq β N F_G =
      ymExpect4D (carrierRange L) (carrierRangeGaugeCarrier L).wilsonPlaq β' N F_H :=
  ymExpect4D_eq_carrierRange L β N hcont hfac

end Aperanton.QuotientCoverAndUVEquiv4DForged1
