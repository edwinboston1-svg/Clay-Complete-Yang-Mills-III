/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelLatticeUVAndCover4D

/-!
# Known answers `K1`–`K6` for `Aperanton.MultiChannelLatticeUVAndCover4D`

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 12.3:

1. `K1` (`k1_su2_to_so3_pullbackGaugeCarrier_and_mclu1a`): concrete verification of
   `pullbackGaugeCarrier` and `cover_pullback_latticeChannelObs4D_and_schwinger_eq` on
   `su2ToSO3 : SU2Group →* SONGroup 3` and `MonoidHom.id SU2Group`.
2. `K2` (`k2_su2_to_so3_faithfulPullback_dichotomy`): concrete instantiation of
   `cover_faithfulPullback_dichotomy_and_su2_so3_foil` on `su2ToSO3` (`SU(2) → SO(3)` central
   kernel `{-1, 1}` refuting `FaithfulGaugeCarrier` pullback) and `MonoidHom.id SU2Group`.
3. `K3` (`k3_sun2_faithful_self_multichannel_transfer`): concrete instantiation of
   `faithful_self_multichannel_quotient_transfer_exact` on `SUNGroup 2` across `FullChannelIdx4D`.
4. `K4` (`k4_su2_cube4_symDiffSchwartz_stress_ibp`): concrete verification of
   `integral_symDiffSchwartz_stress_eq_neg_latRenormSymDivStress` on `SU2Group`, `cube4 4`.
5. `K5` (`k5_euclid_stress_ward_iff_and_so4_covariance`): concrete instantiation of
   `euclid_stress_ward_iff_lattice_symDivStress_tendsto_zero` and
   `multichannel_so4_schwinger_covariance_from_cover_defect`.
6. `K6` (`k6_so3_parametric_jw2_at_16_div_121`): concrete instantiation of
   `layer3B_multichannel_subseq_and_parametric_jw2` at `c_AF = cAFCube 3 1 3 = 16 / 121 > 0` on
   `SONGroup 3`.

Controls `Forged1`–`Forged4` bend one hypothesis each (`Function.Surjective π_G`, `0 < a`,
`0 < c_AF`, and `∀ α, θ_sign α * θ_sign α = 1`).
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelLatticeUVAndCover4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.MultiChannelLatticeUVAndCover4D

/-- **K1:** `pullbackGaugeCarrier`, `cover_pullback_latticeChannelObs4D_and_schwinger_eq`, and
    `cover_pullback_latticeChannelObs4D_gauge_inv` on `su2ToSO3 : SU2Group →* SONGroup 3` and
    `MonoidHom.id SU2Group`. -/
theorem k1_su2_to_so3_pullbackGaugeCarrier_and_mclu1a
    (P : CurvatureRenormTower4D) (α : FullChannelIdx4D)
    (x : Site4D (cube4 4)) (g_sc : Site4D (cube4 4) → SU2Group)
    (z U : Link4D (cube4 4) → SU2Group)
    (hz : ∀ e, z e ∈ su2ToSO3.ker)
    (β a : ℝ) (n : ℕ) (αs : Fin n → FullChannelIdx4D)
    (F : SchwartzMap (SpacetimeN n) ℂ) (u : SU2Group) :
    let C_so3 := so3IsCompactConnectedSimpleLieGroup.carrier
    let R_so3 := (sonFaithfulGaugeCarrier 3 (by decide)).rep
    let C_sc := pullbackGaugeCarrier su2ToSO3 continuous_su2ToSO3 surjective_su2ToSO3 C_so3
    let R_sc := pullbackContUnitaryRep su2ToSO3 continuous_su2ToSO3 R_so3
    (pullbackGaugeCarrier (MonoidHom.id SU2Group) continuous_id Function.surjective_id
        su2IsCompactConnectedSimpleLieGroup.carrier).wilsonPlaq u =
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq u ∧
    latticeChannelObs4D C_sc R_sc (fun _ ↦ 4) (fun _ _ _ ↦ 0) P α 0 x
        (gaugeTransform4D g_sc U) =
      latticeChannelObs4D C_sc R_sc (fun _ ↦ 4) (fun _ _ _ ↦ 0) P α 0 x U ∧
    latticeChannelObs4D C_sc R_sc (fun _ ↦ 4) (fun _ _ _ ↦ 0) P α 0 x (fun e ↦ z e * U e) =
      latticeChannelObs4D C_sc R_sc (fun _ ↦ 4) (fun _ _ _ ↦ 0) P α 0 x U ∧
    latticeMixedSchwinger C_sc.wilsonPlaq β (cube4 4) a n
        (fun i ↦ latticeChannelObs4D C_sc R_sc (fun _ ↦ 4) (fun _ _ _ ↦ 0) P (αs i) 0) F =
      latticeMixedSchwinger C_so3.wilsonPlaq β (cube4 4) a n
        (fun i ↦ latticeChannelObs4D C_so3 R_so3 (fun _ ↦ 4) (fun _ _ _ ↦ 0) P (αs i) 0) F := by
  intro C_so3 R_so3 C_sc R_sc
  have hm := cover_pullback_latticeChannelObs4D_and_schwinger_eq su2ToSO3 continuous_su2ToSO3
    surjective_su2ToSO3 C_so3 R_so3 (fun _ ↦ 4) (fun _ _ _ ↦ 0) (fun _ _ ↦ continuous_const) P
    (fun _ ↦ 1)
  have hg := cover_pullback_latticeChannelObs4D_gauge_inv su2ToSO3 continuous_su2ToSO3
    surjective_su2ToSO3 C_so3 R_so3 (fun _ ↦ 4) (fun _ _ _ ↦ 0) (fun _ _ ↦ continuous_const)
    (fun _ _ _ _ ↦ rfl) P α 0 x g_sc U
  exact ⟨rfl, hg.1, (hm.2.2.1 α 0 x z U hz).1, hm.2.2.2.2.2.1 0 β a n αs F⟩

/-- **K2:** `cover_faithfulPullback_dichotomy_and_su2_so3_foil` on `su2ToSO3` (`SU(2) → SO(3)`)
    and `MonoidHom.id SU2Group`. -/
theorem k2_su2_to_so3_faithfulPullback_dichotomy :
    (¬ ∃ F_pull : FaithfulGaugeCarrier SU2Group 3,
        ∀ u : SU2Group,
          F_pull.rep.ρ u = (sonFaithfulGaugeCarrier 3 (by decide)).rep.ρ (su2ToSO3 u)) ∧
    ¬ (pullbackContUnitaryRep (1 : SU2Group →* SONGroup 3) continuous_const
        (sonFaithfulGaugeCarrier 3 (by decide)).rep).IsSubspaceIrreducible ∧
    (pullbackFaithfulCarrierOfBij (MonoidHom.id (SUNGroup 2)) continuous_id Function.bijective_id
        (sunFaithfulGaugeCarrier 2 le_rfl)).c_R =
      (sunFaithfulGaugeCarrier 2 le_rfl).c_R :=
  ⟨cover_faithfulPullback_dichotomy_and_su2_so3_foil.2.1,
    cover_faithfulPullback_dichotomy_and_su2_so3_foil.2.2.1 (by decide)
      (sonFaithfulGaugeCarrier 3 (by decide)).rep,
    (cover_faithfulPullback_dichotomy_and_su2_so3_foil.2.2.2 (MonoidHom.id (SUNGroup 2))
      continuous_id Function.bijective_id (sunFaithfulGaugeCarrier 2 le_rfl)).1⟩

/-- **K3:** `faithful_self_multichannel_quotient_transfer_exact` on `SUNGroup 2` across all
    `FullChannelIdx4D`. -/
theorem k3_sun2_faithful_self_multichannel_transfer
    (a_lat β_G : ℕ → ℝ) (P : CurvatureRenormTower4D)
    (m n : ℕ) (αs : Fin n → FullChannelIdx4D)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    let L2 := sunIsCompactConnectedSimpleLieGroup 2 le_rfl
    let F2 := sunFaithfulGaugeCarrier 2 le_rfl
    let C_sc := pullbackGaugeCarrier (MonoidHom.id (SUNGroup 2)) continuous_id
      Function.surjective_id L2.carrier
    let R_sc := pullbackContUnitaryRep (MonoidHom.id (SUNGroup 2)) continuous_id F2.rep
    let Z_2 := fun k : ℕ ↦ canonicalCubeScale (killingRatio L2) a_lat k
    let Z_sc := fun k : ℕ ↦ canonicalCubeScale F2.c_R a_lat k
    latticeMixedSchwinger L2.carrier.wilsonPlaq (β_G m) (cube4 4) (a_lat m) n
        (fun i ↦ latticeChannelObs4D L2.carrier F2.rep (fun _ ↦ 4)
          (fun k ↦ rescaledCubeField L2.carrier (Z_2 k) (β_G k) (cube4 4)) P (αs i) m) F -
      latticeMixedSchwinger F2.wilsonPlaq (β_G m) (cube4 4) (a_lat m) n
        (fun i ↦ latticeChannelObs4D C_sc R_sc (fun _ ↦ 4)
          (fun k ↦ rescaledCubeField C_sc (Z_sc k) (β_G k) (cube4 4)) P (αs i) m) F = 0 :=
  (faithful_self_multichannel_quotient_transfer_exact
    (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)
    (sunFaithfulGaugeCarrier 2 le_rfl) (sunFaithfulGaugeCarrier 2 le_rfl)
    (MonoidHom.id (SUNGroup 2)) continuous_id Function.surjective_id
    (fun _ ↦ rfl) rfl (fun _ ↦ 4) a_lat β_G P).2 m n αs F

/-- **K4:** `integral_symDiffSchwartz_stress_eq_neg_latRenormSymDivStress` on `SU2Group`,
    `cube4 4`, `a = 1 / 2`. -/
theorem k4_su2_cube4_symDiffSchwartz_stress_ibp
    (P : CurvatureRenormTower4D) (β : ℝ)
    (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D)
    (i₀ : Fin (m + 1)) (ν : Fin 4)
    (G_fn : SchwartzMap (SpacetimeN (m + 1)) ℂ)
    (x : Site4D (cube4 4)) :
    let C2 := su2IsCompactConnectedSimpleLieGroup.carrier
    ymExpect4D SU2Group C2.wilsonPlaq β (cube4 4)
        (latRenormSymDivStress C2 C2.rep (fun _ ↦ 4) (fun _ _ _ ↦ 0) P (1 / 2) 0 ν x) = 0 ∧
    (∑ μ : Fin 4,
      latticeMixedSchwinger C2.wilsonPlaq β (cube4 4) (1 / 2) (m + 1)
        (fun j ↦ latticeChannelObs4D C2 C2.rep (fun _ ↦ 4) (fun _ _ _ ↦ 0) P
          (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν)) j) 0)
        (symDiffSchwartz (1 / 2) (m + 1) i₀ (basisVec4 μ) G_fn)) =
      -latticeMixedSchwinger C2.wilsonPlaq β (cube4 4) (1 / 2) (m + 1)
        (Function.update
          (fun j ↦ latticeChannelObs4D C2 C2.rep (fun _ ↦ 4) (fun _ _ _ ↦ 0) P (ξ₀ j) 0) i₀
          (latRenormSymDivStress C2 C2.rep (fun _ ↦ 4) (fun _ _ _ ↦ 0) P (1 / 2) 0 ν)) G_fn := by
  intro C2
  have h := integral_symDiffSchwartz_stress_eq_neg_latRenormSymDivStress C2 C2.rep
    (fun _ ↦ 4) (fun _ _ _ ↦ 0) (fun _ _ ↦ continuous_const) P (a := (1 / 2 : ℝ)) (by norm_num)
  exact ⟨h.2.2.1 0 β ν x (fun _ _ _ ↦ rfl), h.2.2.2 0 m β ξ₀ i₀ ν G_fn⟩

/-- **K5:** `euclid_stress_ward_iff_lattice_symDivStress_tendsto_zero` and
    `multichannel_so4_schwinger_covariance_from_cover_defect`. -/
theorem k5_euclid_stress_ward_iff_and_so4_covariance
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (a_lat β_G β_sc : ℕ → ℝ) (ha_pos : ∀ k : ℕ, 0 < a_lat k)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun k : ℕ ↦ (N_lat k : ℝ) * a_lat k) atTop atTop)
    (P : CurvatureRenormTower4D)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_G k)
          (cube4 (N_lat k)) (a_lat k) n
          (fun j ↦ latticeChannelObs4D so3IsCompactConnectedSimpleLieGroup.carrier
            (sonFaithfulGaugeCarrier 3 (by decide)).rep N_lat (fun _ _ _ ↦ 0) P (αs j) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat k : ℝ) * a_lat k / 4) →
        |latticeMixedSiteCorr so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_G k)
          (cube4 (N_lat k)) (a_lat k) n
          (fun j ↦ latticeChannelObs4D so3IsCompactConnectedSimpleLieGroup.carrier
            (sonFaithfulGaugeCarrier 3 (by decide)).rep N_lat (fun _ _ _ ↦ 0) P (αs j) k) y| ≤
          M_shell n αs δ)
    (φ_sc : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → SU2Group) → ℝ)
    (hmixed_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_G k)
            (cube4 (N_lat k)) (a_lat k) n
            (fun j ↦ latticeChannelObs4D so3IsCompactConnectedSimpleLieGroup.carrier
              (sonFaithfulGaugeCarrier 3 (by decide)).rep N_lat (fun _ _ _ ↦ 0) P (αs j) k) F.1 -
          latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_sc k)
            (cube4 (N_lat k)) (a_lat k) n (fun j ↦ φ_sc (αs j) k) F.1)
        atTop (𝓝 0))
    (basisChan : (Σ _ : Unit, Fin 1) ↪ FullChannelIdx4D)
    (hrot_sc : ∀ (n : ℕ) (us : Fin n → Σ _ : Unit, Fin 1)
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_sc k)
            (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_sc (basisChan (us i)) k) (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ _ : Fin n, Fin 1),
            ((∏ _ : Fin n, (1 : ℝ) : ℝ) : ℂ) *
              latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_sc k)
                (cube4 (N_lat k)) (a_lat k) n
                (fun i ↦ φ_sc (basisChan ⟨(us i).1, js i⟩) k) F.1)
        atTop (𝓝 0))
    (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D) (i₀ : Fin (m + 1)) (ν : Fin 4)
    (G_s : OffDiagSchwartzSubmodule (m + 1))
    (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (us : Fin (m + 1) → Σ _ : Unit, Fin 1) :
    (Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_G k)
          (cube4 (N_lat k)) (a_lat k) (m + 1)
          (Function.update
            (fun j ↦ latticeChannelObs4D so3IsCompactConnectedSimpleLieGroup.carrier
              (sonFaithfulGaugeCarrier 3 (by decide)).rep N_lat (fun _ _ _ ↦ 0) P (ξ₀ j) k) i₀
            (latRenormSymDivStress so3IsCompactConnectedSimpleLieGroup.carrier
              (sonFaithfulGaugeCarrier 3 (by decide)).rep N_lat (fun _ _ _ ↦ 0) P
              (a_lat k) k ν)) G_s.1)
        atTop (𝓝 0) ↔
      (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν)))
          (slotDirDerivOffDiag (m + 1) i₀ (basisVec4 μ) G_s)) = 0) ∧
    S_mix (m + 1) (fun i ↦ basisChan (us i)) (offDiagO4N (m + 1) ⟨R.1, R.2.1⟩ G_s) =
      ∑ js : (∀ _ : Fin (m + 1), Fin 1),
        ((∏ _ : Fin (m + 1), (1 : ℝ) : ℝ) : ℂ) *
          S_mix (m + 1) (fun i ↦ basisChan ⟨(us i).1, js i⟩) G_s :=
  ⟨(euclid_stress_ward_iff_lattice_symDivStress_tendsto_zero
      so3IsCompactConnectedSimpleLieGroup.carrier (sonFaithfulGaugeCarrier 3 (by decide)).rep
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq N_lat a_lat β_G β_sc
      ha_pos ha_zero hIR (fun _ _ _ ↦ 0) (fun _ _ ↦ continuous_const) P S_mix hLat_mix
      M_shell hM_shell m ξ₀ i₀ ν G_s).2.1,
    multichannel_so4_schwinger_covariance_from_cover_defect
      so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq N_lat a_lat β_G β_sc
      (fun α k ↦ latticeChannelObs4D so3IsCompactConnectedSimpleLieGroup.carrier
        (sonFaithfulGaugeCarrier 3 (by decide)).rep N_lat (fun _ _ _ ↦ 0) P α k)
      φ_sc S_mix hLat_mix hmixed_diff (fun _ : Unit ↦ 1) basisChan (fun _ _ _ _ ↦ 1)
      hrot_sc (m + 1) us R G_s⟩

/-- **K6:** `layer3B_multichannel_subseq_and_parametric_jw2` on `SONGroup 3` at
    `c_AF = cAFCube 3 1 3 = 16 / 121 > 0`. -/
theorem k6_so3_parametric_jw2_at_16_div_121
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D (SONGroup 3)
      so3IsCompactConnectedSimpleLieGroup ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D (SONGroup 3)
      so3IsCompactConnectedSimpleLieGroup ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν₀ : ℕ → ℕ} (hν₀ : StrictMono ν₀)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          (twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross δβ (ν₀ k))
          (cube4 (twoLoopTorusSide 2 K (ν₀ k)))
          (twoLoopSpacing 1 2 (ν₀ k))
          (rescaledCubeField so3IsCompactConnectedSimpleLieGroup.carrier
            (canonicalCubeScale (killingRatio so3IsCompactConnectedSimpleLieGroup)
              (twoLoopSpacing 1 2) (ν₀ k))
            (twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross δβ
              (ν₀ k))
            (cube4 (twoLoopTorusSide 2 K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
    (hUrs : ∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0)
    (hLat_af_ν₀ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross δβ
                (ν₀ k))
              (cube4 (twoLoopTorusSide 2 K (ν₀ k)))
              (twoLoopSpacing 1 2 (ν₀ k))
              (rescaledCubeField so3IsCompactConnectedSimpleLieGroup.carrier
                (canonicalCubeScale (killingRatio so3IsCompactConnectedSimpleLieGroup)
                  (twoLoopSpacing 1 2) (ν₀ k))
                (twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross δβ
                  (ν₀ k))
                (cube4 (twoLoopTorusSide 2 K (ν₀ k)))) 2 x -
            twoPointRadialAF (cAFCube 3 1 3) (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (renorm : CurvatureRenormTower4D)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop,
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide 2 K (ν₀ k) : ℝ) * twoLoopSpacing 1 2 (ν₀ k) / 4) →
          |latticeMixedSiteCorr so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            (twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross δβ
              (ν₀ k))
            (cube4 (twoLoopTorusSide 2 K (ν₀ k)))
            (twoLoopSpacing 1 2 (ν₀ k)) n
            (fun i ↦ latticeChannelObs4D so3IsCompactConnectedSimpleLieGroup.carrier
              (sonFaithfulGaugeCarrier 3 (by decide)).rep
              (fun j ↦ twoLoopTorusSide 2 K (ν₀ j))
              (fun j ↦ rescaledCubeField so3IsCompactConnectedSimpleLieGroup.carrier
                (canonicalCubeScale (killingRatio so3IsCompactConnectedSimpleLieGroup)
                  (twoLoopSpacing 1 2) (ν₀ j))
                (twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross δβ
                  (ν₀ j))
                (cube4 (twoLoopTorusSide 2 K (ν₀ j)))) renorm (αs i) k) y| ≤
            M_shell n αs δ) :
    cAFCube 3 1 3 = 16 / 121 ∧
    ∃ base : GroundedYangMills4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup,
      Nonempty (ShortDistanceAsymptoticFreedomClause4D (SONGroup 3)
        so3IsCompactConnectedSimpleLieGroup base.toGroundedYangMills4DCore) := by
  have hc_val : cAFCube 3 1 3 = 16 / 121 := by unfold cAFCube; norm_num
  have hc_pos : 0 < cAFCube 3 1 3 := by rw [hc_val]; norm_num
  obtain ⟨_, _μ, _, _, _, _, _, _, _, _, _, ⟨base, _, _, _, _, hjw2⟩, _⟩ :=
    layer3B_multichannel_subseq_and_parametric_jw2 so3IsCompactConnectedSimpleLieGroup
      (sonFaithfulGaugeCarrier 3 (by decide)) (M₁ := 2) one_pos hβc hδ_lo hδ_zero K hK_top hν₀
      hC₀ S hlaws hconv_G ho4 hreal hEuclid hgap hSchw1_zero hUrs hc_pos hLat_af_ν₀ renorm
      M_shell hM_shell
  exact ⟨hc_val, base, hjw2⟩

end Aperanton.MultiChannelLatticeUVAndCover4DProbe
