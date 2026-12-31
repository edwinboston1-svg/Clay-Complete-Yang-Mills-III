/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.All20FamiliesLayer3ATransferMasterWeld4D

/-!
# Forged Control 1 for `All20FamiliesLayer3ATransferMasterWeld4D`

Weakens `hcyc : isCyclicSCTag20 F.tag = true` (`9` cyclic-center simply-connected families) to
`hpi1 : F.pi1Order = 1` (`10` simply-connected families, including `Spin(4k)`) in
`nineCyclicSC_families_layer3A_unconditional`. Must fail with `errors = 1, warnings = 0, mvars = 0`
(refuted in `Probe` by `F = .spinDeven 2 le_rfl`, where `F.pi1Order = 1` yet
`killingCouplingRatio = 1 / 2 ≠ 1` and `killingAmplitudeRatio = 1 / 2 ≠ 1`).
-/

set_option autoImplicit false

namespace Aperanton.All20FamiliesLayer3ATransferMasterWeld4DForged1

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

theorem forged1_all_pi1Order_one_unit_ratios
    (F : CompactSimpleGaugeFamily) (hpi1 : F.pi1Order = 1) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F)
      (hfaith : Function.Injective L_F.carrier.rep.ρ)
      (honto_c : Continuous (carrierOnto L_F))
      (honto_s : Function.Surjective (carrierOnto L_F))
      (honto_f : ((carrierOnto L_F).ker : Set G_F).Finite),
      let F_sc := FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith
      L_F.quotientDatum = F.toCentralQuotientDatum ∧
      killingCouplingRatio F_sc L_F = 1 ∧
      killingAmplitudeRatio F_sc L_F = 1 ∧
      hasenfratzOneLoopShift F_sc L_F (carrierOnto L_F) honto_c honto_s honto_f = 0 ∧
      (∀ (ℓ_conf : ℝ) {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G_F L_F ≤ β_cross →
        ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G_F L_F ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        (∀ m : ℕ,
          swapDefect4D G_F F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L_F * twoLoopBetaSchedule G_F L_F β_cross δβ m + 0)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
          ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
            ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              let β_G := twoLoopBetaSchedule G_F L_F β_cross δβ m
              let β_sc := killingCouplingRatio F_sc L_F * β_G + 0
              let Z_G := canonicalCubeScale (killingRatio L_F) (twoLoopSpacing ℓ_conf M₁) m
              let Z_sc := killingAmplitudeRatio F_sc L_F *
                canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
              |siteCorr L_F.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField L_F.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
                siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc Z_sc β_sc
                    (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m) :=
  nineCyclicSC_families_layer3A_unconditional F hpi1

end Aperanton.All20FamiliesLayer3ATransferMasterWeld4DForged1
