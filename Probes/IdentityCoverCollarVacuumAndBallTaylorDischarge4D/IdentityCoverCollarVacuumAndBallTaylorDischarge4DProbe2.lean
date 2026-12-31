import Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D
import Aperanton.AllTwentySimpleFamiliesComplete4D

set_option autoImplicit false

namespace Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DProbe2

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

noncomputable section

-- Second positive text (written 2026-12-02). It holds the UNBENT copy of each control of this
-- folder (the four of the landing and the four written this day), with the three rows that
-- carry hypotheses on the measure kept WHOLE at the kernel's SU(2) (`SU2Group` with
-- `su2IsCompactConnectedSimpleLieGroup`).

-- The unbent copy of `Forged1` (the control states the identity at any site `z`; the row
-- states it at the site 0).
theorem unbent_forged1
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (M R : ℕ) [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ) (hψ0 : Continuous (ψ 0)) :
    ymExpect4D G s β (cube4 M) (annulusCondCentred G s β M R ψ 0) = 0 :=
  (ymExpect4D_annulusCondCentred_eq_zero_and_coldVacuum_eq_neg_collarDiff
    G hs β M R ψ hψ0).1

-- The unbent copy of `Forged2` (the bound at the negative step as the row asks it).
theorem unbent_forged2
    (c₀ c₁ c₂ : ℂ) (f : ℝ → ℂ) {a B₃ : ℝ} (ha : 0 < a)
    (hpos : ‖f a - (c₀ + c₁ * (a : ℂ) + c₂ * (a : ℂ) ^ 2)‖ ≤ B₃ * a ^ 3)
    (hneg : ‖f (-a) - (c₀ + c₁ * (-(a : ℂ)) + c₂ * (-(a : ℂ)) ^ 2)‖ ≤ B₃ * a ^ 3) :
    ‖(f a - f (-a)) / (2 * (a : ℂ)) - c₁‖ ≤ B₃ * a ^ 2 :=
  (symCentralDiff_even_quadratic_cancel_and_cubic_bound c₀ c₁ c₂ 0 0 0).2.1 f ha hpos hneg

-- The unbent copy of `Forged3` (the unit ball as the row asks it).
theorem unbent_forged3
    (E_ope : OPERemainderExponent4D) (K_ord : ℕ) {z : Spacetime4} {ρ : ℝ}
    (hz_pos : 0 < euclidNorm4 z) (hz_le1 : euclidNorm4 z ≤ 1)
    (hρ_cap : ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9)) :
    ρ / (euclidNorm4 z) ^ 9 ≤ (euclidNorm4 z) ^ (E_ope.M K_ord) :=
  rho_mul_inv_pow9_le_rpow_opeRem E_ope K_ord (z := z) (ρ := ρ) hz_pos hz_le1 hρ_cap

-- The unbent copy of `Forged4`: `CVBT1b-2` with the rate `0 < γ_lf`, for every group, with
-- the binders of the control.
theorem unbent_forged4
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf γ_lf M_mgf c_col C_lf_1 : ℝ} (hℓ : 0 < ℓ_conf) (hγ_lf : 0 < γ_lf)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (d_poly p_uv : FullChannelIdx4D → ℕ) (L_w : ℕ) (base_renorm : CurvatureRenormTower4D)
    (α : FullChannelIdx4D)
    (G_loc : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
    (hG_meas : ∀ m R, MeasurableSet (G_loc m R))
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hev_mgf_tail : ∀ᶠ m : ℕ in atTop,
      (∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
        ballCondExpect G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1) 0
          ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))).indicator
            (fun U ↦ Real.exp
              (intrinsicCollarWeibullVar G F_sc.wilsonPlaq (β_sc m)
                (twoLoopTorusSide M₁ K m)
                (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv α m) c_col (p_uv α) L_w U))) W ≤
          max 1 M_mgf) ∧
      ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        C_lf_1 * Real.exp
          (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) :
    ∀ᶠ m : ℕ in atTop,
      |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
          (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
          (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
            (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
            p_uv α m) 0 1| ≤
        (max 1 c_col * (Nat.factorial (max 1 L_w) : ℝ) * max 1 M_mgf + 1) *
          (((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))⁻¹) ^ (p_uv α) :=
  coldVacuum_shift_of_collarDiff_mgf_and_tail
    (G := G) (d_sc := d_sc) (d_F := d_F) F_sc L F_faith
    (ℓ_conf := ℓ_conf) (γ_lf := γ_lf) (M_mgf := M_mgf) (c_col := c_col) (C_lf_1 := C_lf_1)
    hℓ hγ_lf M₁ β_cross δβ β_sc K d_poly p_uv L_w base_renorm α G_loc hG_meas
    (δ := δ) hδ_pos hev_mgf_tail

-- The unbent copy of `Forged5` and of `Forged6`: `CVBT1b-2` kept WHOLE at the kernel's SU(2).
-- Its hypothesis on the measure, `hev_mgf_tail`, has two clauses: the conditional moment
-- generating function on the event at EVERY exterior configuration `W`, and a tail of the
-- event that is exponentially small in the lattice radius. Neither is proved.
theorem unbent_forged5_6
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
        C_lf_1 * Real.exp
          (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) :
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

-- The unbent copy of `Forged7`: `CVBT1c` kept WHOLE at the kernel's SU(2). Its hypothesis on
-- the measure, `hcov_shell`, is a bound of the single-plaquette collar covariance on every
-- shell with the power `p_uv + 3` of the shell radius. It is not proved.
theorem unbent_forged7
    {s : SU2Group → ℝ} (hs : Continuous s) (β : ℝ) {M R : ℕ} [NeZero M] (hR1 : 1 ≤ R)
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → SU2Group) → ℝ) (hψ_cont : Continuous (ψ 0))
    (hψ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → SU2Group,
      (∀ e : Link4D (cube4 M), ballLinkPred M R 0 e → U₁ e = U₂ e) → ψ 0 U₁ = ψ 0 U₂)
    (c_shell : ℝ) (p_uv L_w : ℕ)
    (E_good : Set (Link4D (cube4 M) → SU2Group))
    (hcov_shell : ∀ U ∈ E_good, ∀ (j : Fin R),
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ collarBoundaryPlaqs M (R + j.1) 0,
        |duhamelSinglePlaqCollarCov SU2Group s β M (R + j.1) 0 (ψ 0) 1 U p t| ≤
          max 0 c_shell / (((R + j.1 + 2 : ℕ) : ℝ) ^ (p_uv + 3))) :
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

-- The unbent copy of `Forged8`: `CVBT3e`, the module's row that ends at
-- `GroundedYangMills4D` and at the two Clay-complete structures, kept WHOLE at the kernel's
-- SU(2). Its three hypotheses on the measure are the cold boxes of the schedule, the
-- Layer-2A bundle and the 36-clause bundle at the lattice limit; none of them is proved.
theorem unbent_forged8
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
    (hlayer3B_mwk : Layer3BIdentityCoverMinimalWardKernelAtLatticeLimitHyp
      su2IsCompactConnectedSimpleLieGroup F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier SU2Group d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_minimalWardKernel
    su2IsCompactConnectedSimpleLieGroup F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span @hlayer3B_mwk

#print axioms unbent_forged1
#print axioms unbent_forged2
#print axioms unbent_forged3
#print axioms unbent_forged4
#print axioms unbent_forged5_6
#print axioms unbent_forged7
#print axioms unbent_forged8

end

end Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4DProbe2
