import Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D

set_option autoImplicit false

namespace Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged6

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

-- Control (written 2026-12-02). It bends ONE clause of the hypothesis `hev_mgf_tail` of
-- `coldVacuum_shift_of_collarDiff_mgf_and_tail` (`CVBT1b-2`) at the kernel's SU(2): the
-- tail of the event is a POWER of the inverse lattice radius (the power `p_uv α + 1`),
-- where the row asks a tail that is exponentially small in the radius. It must be refused
-- at that hypothesis. Its unbent copy is `unbent_forged5_6` of the second positive text of
-- this folder.
theorem forged_coldVacuum_shift_with_a_power_tail
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier SU2Group d_sc)
    (F_faith : FaithfulGaugeCarrier SU2Group d_F)
    {ℓ_conf γ_lf M_mgf c_col C_lf_1 : ℝ} (hℓ : 0 < ℓ_conf) (hγ_lf : 0 < γ_lf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (d_poly p_uv : FullChannelIdx4D → ℕ) (L_w : ℕ) (base_renorm : CurvatureRenormTower4D)
    (α : FullChannelIdx4D)
    (G_loc : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group))
    (hG_meas : ∀ m R, MeasurableSet (G_loc m R))
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hev_mgf_tail : ∀ᶠ m : ℕ in atTop,
      (∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → SU2Group,
        ballCondExpect SU2Group F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1) 0
          ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))).indicator
            (fun U ↦ Real.exp
              (intrinsicCollarWeibullVar SU2Group F_sc.wilsonPlaq (β_sc m)
                (twoLoopTorusSide M₁ K m)
                (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                (idcRawField su2IsCompactConnectedSimpleLieGroup F_faith ℓ_conf M₁ β_cross δβ K
                  (polyClampedCenteredTower4D su2IsCompactConnectedSimpleLieGroup F_faith ℓ_conf
                    M₁ β_cross δβ K d_poly base_renorm)
                  p_uv α m) c_col (p_uv α) L_w U))) W ≤
          max 1 M_mgf) ∧
      ymExpect4D SU2Group F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        C_lf_1 *
          (((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))⁻¹) ^ (p_uv α + 1)) :
    ∀ᶠ m : ℕ in atTop,
      |annulusCondCentred SU2Group F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
          (idcRawField su2IsCompactConnectedSimpleLieGroup F_faith ℓ_conf M₁ β_cross δβ K
            (polyClampedCenteredTower4D su2IsCompactConnectedSimpleLieGroup F_faith ℓ_conf
              M₁ β_cross δβ K d_poly base_renorm)
            p_uv α m) 0 1| ≤
        (max 1 c_col * (Nat.factorial (max 1 L_w) : ℝ) * max 1 M_mgf + 1) *
          (((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))⁻¹) ^ (p_uv α) :=
  coldVacuum_shift_of_collarDiff_mgf_and_tail
    (G := SU2Group) (d_sc := d_sc) (d_F := d_F) F_sc su2IsCompactConnectedSimpleLieGroup F_faith
    (ℓ_conf := ℓ_conf) (γ_lf := γ_lf) (M_mgf := M_mgf) (c_col := c_col) (C_lf_1 := C_lf_1)
    hℓ hγ_lf M₁ β_cross δβ β_sc K d_poly p_uv L_w base_renorm α G_loc hG_meas
    (δ := δ) hδ_pos hev_mgf_tail

end Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DForged6
