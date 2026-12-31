import Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D

set_option autoImplicit false

namespace Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DForged7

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

-- Control (written 2026-12-02). It bends the hypothesis `hcol_b` of the third conclusion of
-- `shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split` (`B2DC2d`) at the kernel's
-- SU(2): the bound of the collar covariances is given at the one exterior `fun _ ↦ 1` alone,
-- where the row asks it at every exterior of the good event. It must be refused at that
-- hypothesis. Its unbent copy is `unbent_forged7` of the second positive text of this folder.
theorem forged_collar_split_from_the_cold_exterior_alone
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier SU2Group d_sc) (ε₀ : ℝ) {M : ℕ} [NeZero M]
    {s_F s_T : SU2Group → ℝ} (hsF : Continuous s_F) (hsT : Continuous s_T)
    (β_sc β_G t : ℝ) {R : ℕ} (hR1 : 1 ≤ R)
    (p : Plaquette4D (cube4 M))
    {Ψ Y : (Link4D (cube4 M) → SU2Group) → ℝ}
    (hΨ_c : Continuous Ψ) (hY_c : Continuous Y)
    (hΨ_ext : ∀ U₁ U₂ : Link4D (cube4 M) → SU2Group,
      (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R p.1 e → U₁ e = U₂ e) → Ψ U₁ = Ψ U₂)
    (hY_loc : ∀ U₁ U₂ : Link4D (cube4 M) → SU2Group,
      (∀ e : Link4D (cube4 M), ballLinkPred M R p.1 e → U₁ e = U₂ e) → Y U₁ = Y U₂)
    {B_Ψ B_Y : ℝ} (hBΨ : 0 ≤ B_Ψ) (hBY : 0 ≤ B_Y)
    (hΨ_b : ∀ U, |Ψ U| ≤ B_Ψ) (hY_b : ∀ U, |Y U| ≤ B_Y)
    {η_col : (Link4D (cube4 M) → SU2Group) → ℝ}
    (hη_c : Continuous η_col) (hη_nn : ∀ W, 0 ≤ η_col W)
    (hcol_b : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ ballCollarPlaqFinset M R p.1,
        |duhamelActionCovPair (ballLinkHaar SU2Group M R p.1)
            (fun u_in ↦ ballBulkAction (duhamelBridgePlaq s_F s_T β_sc β_G t) 1 M R p.1 u_in +
              ballCollarAction (duhamelBridgePlaq s_F s_T β_sc β_G t) 1 M R p.1 (fun _ ↦ 1) u_in)
            (fun u_in ↦ ballBulkAction (duhamelBridgePlaq s_F s_T β_sc β_G t) 1 M R p.1 u_in +
              ballCollarAction (duhamelBridgePlaq s_F s_T β_sc β_G t) 1 M R p.1 (fun _ ↦ 1) u_in)
            (fun u_in ↦ Y (patchBallLinks M R p.1 u_in (fun _ ↦ 1)))
            (fun u_in ↦ 1 *
              (duhamelBridgePlaq s_F s_T β_sc β_G t
                (plaquetteHolonomy4D (patchBallLinks M R p.1 u_in (fun _ ↦ 1)) q) -
              duhamelBridgePlaq s_F s_T β_sc β_G t
                (plaquetteHolonomy4D (patchBallLinks M R p.1 u_in (fun _ ↦ 1)) q))) τ| ≤
          η_col (fun _ ↦ 1)) :
    |duhamelActionExpect (linkHaar4D SU2Group (cube4 M))
        (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
        ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) p.1).indicator (fun U ↦
          (Ψ U - duhamelActionExpect (linkHaar4D SU2Group (cube4 M))
            (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G) Ψ t) *
          (Y U - duhamelActionExpect (linkHaar4D SU2Group (cube4 M))
            (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G) Y t))) t| ≤
      2 * Real.sqrt (duhamelActionExpect (linkHaar4D SU2Group (cube4 M))
          (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
          (fun U ↦ (Ψ U - duhamelActionExpect (linkHaar4D SU2Group (cube4 M))
            (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G) Ψ t) ^ 2) t) *
        (768 * ((R + 2 : ℕ) : ℝ) ^ 3 *
          Real.sqrt (duhamelActionExpect (linkHaar4D SU2Group (cube4 M))
            (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
            ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) p.1).indicator
              (fun W ↦ (η_col W) ^ 2)) t)) +
      4 * B_Ψ * B_Y * duhamelActionExpect (linkHaar4D SU2Group (cube4 M))
          (wilsonAction4D s_F β_sc) (wilsonAction4D s_T β_G)
          ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) p.1)ᶜ.indicator
            (fun _ ↦ (1 : ℝ))) t :=
  (shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split F_sc ε₀ (M := M)).2.2
    hsF hsT β_sc β_G t hR1 p hΨ_c hY_c hΨ_ext hY_loc hBΨ hBY hΨ_b hY_b hη_c hη_nn hcol_b

end Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4DForged7
