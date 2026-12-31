/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D

/-!
# Forged control 1: `IC1` with the Killing ratio only bounded

`IC1` asks `F_sc.c_R = killingRatio L`. Here the equality is weakened to `≤`.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4DForged1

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

theorem forged_ic1_killing_ratio_bounded
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hcR_bad : F_sc.c_R ≤ killingRatio L) :
    killingCouplingRatio F_sc L = 1 ∧ killingAmplitudeRatio F_sc L = 1 :=
  killingRatios_eq_one_of_same_killing L F_sc hcR_bad

end

end Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4DForged1
