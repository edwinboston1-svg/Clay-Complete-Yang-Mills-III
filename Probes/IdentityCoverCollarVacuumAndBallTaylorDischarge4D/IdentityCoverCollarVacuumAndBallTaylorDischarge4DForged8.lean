import Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D
import Aperanton.AllTwentySimpleFamiliesComplete4D

set_option autoImplicit false

namespace Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged8

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

-- Control (written 2026-12-02). It bends the hypothesis `hlayer3B_mwk` of
-- `spanningCutSet_clayComplete4D_of_simplyConnected_minimalWardKernel` (`CVBT3e`) at the
-- kernel's SU(2): the 36-clause bundle at the lattice limit is given under the guard
-- `1 ≤ ℓ_conf` alone, where the row asks it at the confinement length of the statement.
-- It must be refused at that hypothesis. Its unbent copy is `unbent_forged8` of the second
-- positive text of this folder. The argument is written `@hlayer3B_mwk` in both texts: the
-- bundle is a definition whose body opens with an implicit binder, and the `@` keeps Lean
-- from unfolding it before the comparison, so the record names the bundle and the application.
theorem forged_clayComplete_with_the_bundle_under_a_guard
    (F_sc : FaithfulGaugeCarrier SU2Group su2IsCompactConnectedSimpleLieGroup.repDim)
    (hplaq : F_sc.wilsonPlaq = su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio su2IsCompactConnectedSimpleLieGroup)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D SU2Group F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D SU2Group F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp su2IsCompactConnectedSimpleLieGroup F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_mwk : 1 ≤ ℓ_conf → Layer3BIdentityCoverMinimalWardKernelAtLatticeLimitHyp
      su2IsCompactConnectedSimpleLieGroup F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier SU2Group d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_minimalWardKernel
    su2IsCompactConnectedSimpleLieGroup F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span @hlayer3B_mwk

end Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged8
