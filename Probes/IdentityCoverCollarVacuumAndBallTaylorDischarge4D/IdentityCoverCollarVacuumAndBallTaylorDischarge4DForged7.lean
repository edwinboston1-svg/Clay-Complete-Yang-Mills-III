import Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

set_option autoImplicit false

namespace Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged7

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

-- Control (written 2026-12-02). It bends the hypothesis `hcov_shell` of
-- `collarWeibullMGF_of_singlePlaq_shellCov` (`CVBT1c`) at the kernel's SU(2): the
-- single-plaquette collar covariance is bounded with the power `p_uv + 2` of the shell
-- radius, one power fewer than the `p_uv + 3` the row asks (the surface of a shell holds
-- of the order of the cube of its radius of plaquettes). It must be refused at that
-- hypothesis. Its unbent copy is `unbent_forged7` of the second positive text of this folder.
theorem forged_collarWeibullMGF_with_one_power_fewer
    {s : SU2Group → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR1 : 1 ≤ R)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → SU2Group) → ℝ) (hψ_cont : Continuous (ψ 0))
    (hψ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → SU2Group,
      (∀ e : Link4D (cube4 M), ballLinkPred M R 0 e → U₁ e = U₂ e) → ψ 0 U₁ = ψ 0 U₂)
    (c_shell : ℝ) (p_uv L_w : ℕ)
    (E_good : Set (Link4D (cube4 M) → SU2Group))
    (hcov_shell : ∀ U ∈ E_good, ∀ (j : Fin R),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ collarBoundaryPlaqs M (R + j.1) 0,
        |duhamelSinglePlaqCollarCov SU2Group s β M (R + j.1) 0 (ψ 0) 1 U p t| ≤
          max 0 c_shell / (((R + j.1 + 2 : ℕ) : ℝ) ^ (p_uv + 2))) :
    (∀ U ∈ E_good,
      |annulusCollarDiff SU2Group s β M R ψ 0 U| ≤
        (768 * max 1 c_shell) * (((R : ℝ))⁻¹) ^ p_uv ∧
      intrinsicCollarWeibullVar SU2Group s β M R ψ (768 * max 1 c_shell) p_uv L_w U ≤ 1) ∧
    ∀ W : Link4D (cube4 M) → SU2Group,
      ballCondExpect SU2Group s β M (2 * R + 1) 0
        (E_good.indicator fun U ↦
          Real.exp (intrinsicCollarWeibullVar SU2Group s β M R ψ
            (768 * max 1 c_shell) p_uv L_w U)) W ≤
        Real.exp 1 :=
  collarWeibullMGF_of_singlePlaq_shellCov SU2Group hs β hR1 ψ hψ_cont hψ_loc
    c_shell p_uv L_w E_good hcov_shell

end Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged7
