/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D

/-!
# Forged Control 1 for `Spin4kAndQuotientBridgeIIDuhamelCollar4D`

Weakens `htriv : ∀ z : π_G.ker, z = 1` to `hsurj : Function.Surjective π_G` in
`trivialKer_bridgeI_monopole_coset_vanish_and_pureRepDiff`. Must fail with
`errors = 1, warnings = 0, mvars = 0` (refuted in `Probe` `K3` by `sun2ToSO3Group : SUNGroup 2 →*
SONGroup 3`, where `sheetWeight ... 0 1 ≤ 1 / 2 ≠ 1`).
-/

set_option autoImplicit false

namespace Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DForged1

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientContinuumUniversality4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D

theorem forged1_surjective_without_trivialKer_sheetWeight_eq_one
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    [Fintype π_G.ker] (hsurj : Function.Surjective π_G) :
    Fintype.card π_G.ker = 1 ∧
    (¬ ∃ z : π_G.ker, z ≠ 1) ∧
    (∀ (α : ℝ) (u : G_sc), sheetWeight F_sc π_G α u = 1) ∧
    (∀ (s : G → ℝ) (β_G α : ℝ), sheetTamedCoverPlaq F_sc π_G s β_G α = s ∘ π_G) ∧
    (∀ (β_G α β_sc : ℝ) (u : G_sc),
      bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc u =
        pureRepChangePlaqDiff F_sc π_G L.carrier.wilsonPlaq β_G β_sc u) ∧
    (∀ (β_G α β_sc : ℝ) (u : G_sc),
      |pureRepChangePlaqDiff F_sc π_G L.carrier.wilsonPlaq β_G β_sc u| ≤
        pureRepChangeSupBound d_sc L.repDim β_G β_sc ∧
      pureRepChangeSupBound d_sc L.repDim β_G β_sc ≤
        bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker) β_G α β_sc) ∧
    (∀ (β_G α Z_G : ℝ) (M : ℕ) [NeZero M] (a : ℝ) (n : ℕ) (y : SpacetimeN n),
      |siteCorr L.carrier.wilsonPlaq β_G (cube4 M) a
          (rescaledCubeField L.carrier Z_G β_G (cube4 M)) n y -
        siteCorr (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_G (cube4 M) a
          (aff Z_G
            (fieldMean (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_G (cube4 M)
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| = 0) :=
  trivialKer_bridgeI_monopole_coset_vanish_and_pureRepDiff F_sc L π_G hπG_cont hπG_haar hsurj

end Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DForged1
