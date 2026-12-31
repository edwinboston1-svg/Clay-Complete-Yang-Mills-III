/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D

/-!
# Forged Control 4 for `SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D`

Weakens `2 ≤ β_sc` to `0 ≤ β_sc` in `plaqQuarticDefectVar_evenBox_logPow_div_betaPow4_bound`
(`SPQV1b`). Must fail with `errors = 1, warnings = 0, mvars = 0` (paired with verbatim
`unbent_forged4` and refuted in `Probe` `K6` at `β_sc = 1` where `(Real.log 1) ^ 4 = 0` while
`0 < plaqQuarticDefectVar` on `SU(2) → SO(3)`).
-/

set_option autoImplicit false

namespace Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4DForged4

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D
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

theorem forged4_plaqQuarticDefectVar_bound_at_nonneg_beta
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
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u)) :
    ∃ C_var : ℝ, 0 < C_var ∧
      ∀ {M n : ℕ} [NeZero M], M = 2 * n → ∀ {β_sc : ℝ}, 0 ≤ β_sc → ∀ (a : ℝ),
        0 ≤ plaqQuarticDefectVar F_sc L π_G β_sc M a ∧
          plaqQuarticDefectVar F_sc L π_G β_sc M a ≤
            C_var * |a|⁻¹ ^ 8 * (Real.log β_sc) ^ 4 / β_sc ^ 4 := by
  obtain ⟨C_var, hCvar_pos, hbd⟩ :=
    plaqQuarticDefectVar_evenBox_logPow_div_betaPow4_bound F_sc L π_G hπG_cont
      π hπ_cont hπ_surj hπ_ker_fin hcompat
  exact ⟨C_var, hCvar_pos, fun {M n} [NeZero M] hM {β_sc} hβ0 a ↦
    hbd (M := M) (n := n) hM (β_sc := β_sc) hβ0 a⟩

end Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4DForged4
