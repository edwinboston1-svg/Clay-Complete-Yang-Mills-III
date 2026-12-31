/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D

/-!
# Forged Control 4 for `CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D`

Weakens `(d_sc : ℝ) - F_sc.wilsonPlaq u ≤ centralKernelPlaqGap F_sc π_G / 4` to
`(d_sc : ℝ) - F_sc.wilsonPlaq u ≤ 2 * (d_sc : ℝ)` in
`bridgeIIPlaqActionDiff_vacuum_decomp_and_smallField_coercivity` (`COGS2a.3`). Must fail with
`errors = 1, warnings = 0, mvars = 0` (paired with verbatim `unbent_forged4` and refuted in
`Probe` `K6` at `z ∈ sun2ToSO3Group.ker \ {1}`).
-/

set_option autoImplicit false

namespace Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4DForged4

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D Aperanton.PlaquetteChessboard4D
open Aperanton.EvenBoxPlaquetteChessboard4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClassicalSpAndSpinGroups4D Aperanton.AdjointCompactSimpleGroup4D
open Aperanton.ExceptionalCompactLieGroups4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.PathHomotopyUniversalCover4D Aperanton.PeterWeylFiniteCenterCore
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientContinuumUniversality4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D
open Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D

theorem forged4_coercivity_with_global_deficit_bound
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
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hfaith_G : Function.Injective L.carrier.rep.ρ) :
    ∃ c_coerc : ℝ, 0 < c_coerc ∧ c_coerc ≤ killingCouplingRatio F_sc L ∧
      ∀ (u : G_sc), (d_sc : ℝ) - F_sc.wilsonPlaq u ≤
          2 * (d_sc : ℝ) →
        c_coerc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ≤
          (L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u) := by
  let _ : Fintype π_G.ker := hπG_ker_fin.fintype
  obtain ⟨c_coerc, hc_pos, hc_le, hcoerc⟩ :=
    (bridgeIIPlaqActionDiff_vacuum_decomp_and_smallField_coercivity
      F_sc L π_G hπG_cont π hπ_cont hπ_surj hπ_ker_fin hcompat).2.2.1 hfaith_G
  exact ⟨c_coerc, hc_pos, hc_le, fun u hu ↦ (hcoerc u hu).1⟩

end Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4DForged4
