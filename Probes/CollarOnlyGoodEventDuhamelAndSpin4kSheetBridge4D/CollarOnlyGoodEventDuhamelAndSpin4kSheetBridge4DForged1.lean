/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D

/-!
# Forged Control 1 for `CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D`

Weakens `hβG : β_G ≠ 0` to `hβG : 0 ≤ β_G` in
`bridgeIIPlaqActionDiff_vacuum_decomp_and_smallField_coercivity` (`COGS2a.1`). Must fail with
`errors = 1, warnings = 0, mvars = 0` (paired with verbatim `unbent_forged1` and refuted in
`Probe` `K3` at `β_G = 0`).
-/

set_option autoImplicit false

namespace Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4DForged1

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

theorem forged1_vacuum_decomp_at_nonneg_beta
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
    [Fintype π_G.ker]
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    {β_G : ℝ} (hβG : 0 ≤ β_G) (α Δβ : ℝ) (u : G_sc) :
    bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α
        (killingCouplingRatio F_sc L * β_G + Δβ) u -
      (β_G * (L.repDim : ℝ) - (killingCouplingRatio F_sc L * β_G + Δβ) * (d_sc : ℝ)) =
    β_G * (L.repDim : ℝ) * killingRatio L * singlePlaqQuarticDefect F_sc L π_G 1 u +
      Δβ * ((d_sc : ℝ) - F_sc.wilsonPlaq u) +
      Real.log (sheetWeight F_sc π_G α u) := by
  obtain ⟨hdecomp, _⟩ := bridgeIIPlaqActionDiff_vacuum_decomp_and_smallField_coercivity
    F_sc L π_G hπG_cont π hπ_cont hπ_surj hπ_ker_fin hcompat
  exact hdecomp (β_G := β_G) hβG α Δβ u

end Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4DForged1
