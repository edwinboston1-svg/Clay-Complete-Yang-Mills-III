import Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D

set_option autoImplicit false

namespace Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DForged6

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

-- Control (written 2026-12-02). It bends the hypothesis `hη_b` of the second conclusion of
-- `ballCondExpect_sub_eq_intervalIntegral_collarPlaqCov_and_le` (`B2DC2c`) at the kernel's
-- SU(2): the bound of the collar covariances is given on the half interval `[0, 1/2]` of the
-- interpolation alone, where the row asks it on `[0, 1]`. It must be refused at that
-- hypothesis. Its unbent copy is `unbent_forged6` of the second positive text of this folder.
theorem forged_collar_bound_from_half_the_interpolation
    {s : SU2Group → ℝ} (hs : Continuous s) (β : ℝ)
    {M R : ℕ} [NeZero M] (hr : 1 ≤ R) (z : Site4D (cube4 M))
    {Y : (Link4D (cube4 M) → SU2Group) → ℝ} (hY_cont : Continuous Y)
    (hY_loc : ∀ U₁ U₂ : Link4D (cube4 M) → SU2Group,
      (∀ e : Link4D (cube4 M), ballLinkPred M R z e → U₁ e = U₂ e) → Y U₁ = Y U₂)
    (W₀ W₁ : Link4D (cube4 M) → SU2Group)
    {η_col : ℝ} (hη_nn : 0 ≤ η_col)
    (hη_b : ∀ τ ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ q ∈ ballCollarPlaqFinset M R z,
      |duhamelActionCovPair (ballLinkHaar SU2Group M R z)
          (fun u_in ↦ ballBulkAction s β M R z u_in + ballCollarAction s β M R z W₀ u_in)
          (fun u_in ↦ ballBulkAction s β M R z u_in + ballCollarAction s β M R z W₁ u_in)
          (fun u_in ↦ Y (patchBallLinks M R z u_in (fun _ ↦ 1)))
          (fun u_in ↦ β * (s (plaquetteHolonomy4D (patchBallLinks M R z u_in W₁) q) -
            s (plaquetteHolonomy4D (patchBallLinks M R z u_in W₀) q))) τ| ≤ η_col) :
    |ballCondExpect SU2Group s β M R z Y W₁ - ballCondExpect SU2Group s β M R z Y W₀| ≤
      (768 * ((R + 2 : ℕ) : ℝ) ^ 3) * η_col :=
  (ballCondExpect_sub_eq_intervalIntegral_collarPlaqCov_and_le hs β hr z hY_cont hY_loc
    W₀ W₁).2 hη_nn hη_b

end Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DForged6
