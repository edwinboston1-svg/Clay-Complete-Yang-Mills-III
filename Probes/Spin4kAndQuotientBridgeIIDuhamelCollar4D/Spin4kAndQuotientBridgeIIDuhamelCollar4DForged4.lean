/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D

/-!
# Forged Control 4 for `Spin4kAndQuotientBridgeIIDuhamelCollar4D`

Replaces `killingCouplingRatio F₈ L₈` (`= 1 / 2`) by naive unit ratio `1` in `hcold_sc` of
`(spin4k_pureRepChangeBridgeII_and_layer3A_transfer 2 le_rfl).2.2.2.2.2`. Must fail with
`errors = 1, warnings = 0, mvars = 0` (refuted in `Probe` `K6`, since `killingCouplingRatio F₈ L₈ =
1 / 2 ≠ 1`).
-/

set_option autoImplicit false

namespace Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DForged4

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClassicalSpAndSpinGroups4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CentralQuotientLocalEquiv4D Aperanton.QuotientContinuumUniversality4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D

theorem forged4_unit_couplingRatio_in_spin8_pureBridgeII_transfer
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hpure : PureRepChangeBridgeIIHyp (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ℓ_conf)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ}
    (hβc : 2 * oneLoopBetaSlope4D (Spin4kGroup 2)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ≤ β_cross)
    {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup 2)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold_one : ∀ m : ℕ,
      swapDefect4D (Spin4kGroup 2) (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
        (1 * twoLoopBetaSchedule (Spin4kGroup 2)
            (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) β_cross δβ m +
          identityHasenfratzShift (spin4kDiracFaithfulCarrier 2 le_rfl)
            (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))
        (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq
              (twoLoopBetaSchedule (Spin4kGroup 2)
                (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier
                (canonicalCubeScale
                  (killingRatio (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))
                  (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule (Spin4kGroup 2)
                  (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) n y -
            siteCorr (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
              (killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
                  (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) *
                twoLoopBetaSchedule (Spin4kGroup 2)
                  (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) β_cross δβ m +
                identityHasenfratzShift (spin4kDiracFaithfulCarrier 2 le_rfl)
                  (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField (spin4kDiracFaithfulCarrier 2 le_rfl)
                (killingAmplitudeRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
                    (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) *
                  canonicalCubeScale (spin4kDiracFaithfulCarrier 2 le_rfl).c_R
                    (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
                    (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) *
                  twoLoopBetaSchedule (Spin4kGroup 2)
                    (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) β_cross δβ m +
                  identityHasenfratzShift (spin4kDiracFaithfulCarrier 2 le_rfl)
                    (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))
                (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m :=
  (spin4k_pureRepChangeBridgeII_and_layer3A_transfer 2 le_rfl).2.2.2.2.2
    (ℓ_conf := ℓ_conf) hℓ hpure (M₁ := M₁) (β_cross := β_cross) hβc
    (δβ := δβ) hδ_lo hδ_zero K hK_top hcold_one

end Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DForged4
