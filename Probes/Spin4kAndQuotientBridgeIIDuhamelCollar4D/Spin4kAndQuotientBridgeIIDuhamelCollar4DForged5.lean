import Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D

set_option autoImplicit false

namespace Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DForged5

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

-- Control (written 2026-12-02). It bends the hypothesis `hpure` of
-- `hlayer3A_transfer_of_pureRepChangeBridgeII` (`B2DC1b-2`) at the kernel's SU(2): the bundle
-- `PureRepChangeBridgeIIHyp` is given only under the guard `1 ≤ ℓ_conf`, where the row asks it
-- outright. It must be refused at that hypothesis. Its unbent copy is `unbent_forged5` of the
-- second positive text of this folder (the argument `@hpure` as there).
theorem forged_transfer_with_pure_bundle_under_a_guard
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier SU2Group d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hpure : 1 ≤ ℓ_conf →
      PureRepChangeBridgeIIHyp F_sc su2IsCompactConnectedSimpleLieGroup ℓ_conf)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ}
    (hβc : 2 * oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup ≤ β_cross)
    {δβ : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ,
      -oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D SU2Group F_sc.wilsonPlaq
        (killingCouplingRatio F_sc su2IsCompactConnectedSimpleLieGroup *
            twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup β_cross δβ m +
          identityHasenfratzShift F_sc su2IsCompactConnectedSimpleLieGroup)
        (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField su2IsCompactConnectedSimpleLieGroup.carrier
                (canonicalCubeScale (killingRatio su2IsCompactConnectedSimpleLieGroup)
                  (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq
              (killingCouplingRatio F_sc su2IsCompactConnectedSimpleLieGroup *
                  twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup β_cross
                    δβ m +
                identityHasenfratzShift F_sc su2IsCompactConnectedSimpleLieGroup)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (killingAmplitudeRatio F_sc su2IsCompactConnectedSimpleLieGroup *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio F_sc su2IsCompactConnectedSimpleLieGroup *
                    twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup β_cross
                      δβ m +
                  identityHasenfratzShift F_sc su2IsCompactConnectedSimpleLieGroup)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m :=
  hlayer3A_transfer_of_pureRepChangeBridgeII F_sc su2IsCompactConnectedSimpleLieGroup
    hℓ @hpure (M₁ := M₁) hβc hδ_lo hδ_zero K hK_top hcold_sc

end Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DForged5
