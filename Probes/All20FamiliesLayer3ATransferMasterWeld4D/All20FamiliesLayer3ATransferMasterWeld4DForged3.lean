/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.All20FamiliesLayer3ATransferMasterWeld4D

/-!
# Forged Control 3 for `All20FamiliesLayer3ATransferMasterWeld4D`

Replaces `hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin` by naive tree-level shift `0`
in `hcold_sc` of `hlayer3A_transfer_of_minimal_goodEvent_hyp`. Must fail with
`errors = 1, warnings = 0, mvars = 0` (refuted in `Probe` on `SU(2) → SO(3)`, where
`hasenfratzOneLoopShift = -5 / 8 ≠ 0`).
-/

set_option autoImplicit false

namespace Aperanton.All20FamiliesLayer3ATransferMasterWeld4DForged3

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

theorem forged3_unshifted_zero_oneLoopShift_in_layer3A_transfer
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hmin : MinimalLayer3AGoodEventHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold_zero : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + 0)
        (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          let β_G := twoLoopBetaSchedule G L β_cross δβ m
          let β_sc := killingCouplingRatio F_sc L * β_G +
            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
          let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
          let Z_sc := killingAmplitudeRatio F_sc L *
            canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
          |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc Z_sc β_sc
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m :=
  hlayer3A_transfer_of_minimal_goodEvent_hyp F_sc L π_G π hπG_cont hπG_haar
    hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat (ℓ_conf := ℓ_conf) hℓ hmin
    (M₁ := M₁) (β_cross := β_cross) hβc (δβ := δβ) hδ_lo hδ_zero K hK_top hcold_zero

end Aperanton.All20FamiliesLayer3ATransferMasterWeld4DForged3
