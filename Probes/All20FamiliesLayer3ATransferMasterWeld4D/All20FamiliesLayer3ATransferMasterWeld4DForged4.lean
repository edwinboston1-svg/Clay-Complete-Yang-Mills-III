/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.All20FamiliesLayer3ATransferMasterWeld4D

/-!
# Forged Control 4 for `All20FamiliesLayer3ATransferMasterWeld4D`

Weakens `hℓ : 0 < ℓ_conf` to `hℓ : 0 ≤ ℓ_conf` in
`spanningCutSet_fourLayer_clayComplete4D_of_minimal_layer3A`. Must fail with
`errors = 1, warnings = 0, mvars = 0` (refuted in `Probe` at `ℓ_conf = 0`, where
`twoLoopSpacing 0 M₁ m = 0`).
-/

set_option autoImplicit false

namespace Aperanton.All20FamiliesLayer3ATransferMasterWeld4DForged4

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

theorem forged4_nonneg_confScale_in_j2_weld
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    {ℓ_conf : ℝ} (hℓ : 0 ≤ ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hmin_3A : MinimalLayer3AGoodEventHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf)
    (hlayer3B : Layer3BSubExpMGFAtLatticeLimitHyp (iFinKerG := hπG_ker_fin.fintype)
      L_sc F_sc π_G L ℓ_conf (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_fourLayer_clayComplete4D_of_minimal_layer3A L_sc F_sc L π_G π hπG_cont hπG_haar
    hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat (ℓ_conf := ℓ_conf) hℓ (M₀ := M₀)
    (β_sc₀ := β_sc₀) hβ_sc₀ (δβ_sc := δβ_sc) hδ_sc_lo hδ_sc_zero hcold_sc
    hlayer2A_span hmin_3A hlayer3B

end Aperanton.All20FamiliesLayer3ATransferMasterWeld4DForged4
