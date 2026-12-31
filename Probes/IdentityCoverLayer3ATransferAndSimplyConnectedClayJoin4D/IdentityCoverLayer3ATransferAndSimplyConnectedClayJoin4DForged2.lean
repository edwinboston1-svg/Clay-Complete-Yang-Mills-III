/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D

/-!
# Forged control 2: `IC2` with the plaquette functions equal at the identity only

`IC2` asks `F_sc.wilsonPlaq = L.carrier.wilsonPlaq` as functions on the group. Here they are
given equal at the one point `1`.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4DForged2

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.UVOctaveScales4D Aperanton.QuotientContinuumUniversality4D
open Aperanton.LatticeGaugeModel4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D

noncomputable section

theorem forged_ic2_plaq_equal_at_one
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq_bad : F_sc.wilsonPlaq 1 = L.carrier.wilsonPlaq 1)
    (hcR : F_sc.c_R = killingRatio L) (ℓ_conf : ℝ) : True := by
  have _ := layer3A_transfer_of_same_plaq_and_killing L F_sc hplaq_bad hcR ℓ_conf
    (M₁ := 1) (β_cross := 1)
  trivial

end

end Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4DForged2
