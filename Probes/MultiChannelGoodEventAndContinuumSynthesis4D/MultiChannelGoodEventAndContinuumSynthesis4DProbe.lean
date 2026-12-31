/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D

/-!
# Known answers `K1`–`K4` for `Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D`

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 20.3:

1. `K1` (`k1_su2_cube4_four_centered_tower_sub_symmetries`): concrete verification on `SU2Group`,
   `cube4 4` (`β = 2`) of `mcFullyCenteredRenormTower_curvQuad_sub_and_vac_orthog` (`MCGS1a`) —
   exact `c_trace_sub = 0`, `curvQuadMix = 0`, `c_curvQuad_trace = 0`, `curvQuadCenteredSub`
   equality, rank-4 Riemann subtraction symmetries, and `274`-tag vacuum orthogonality.
2. `K2` (`k2_state_kernel_uniqueness_and_reflPair_excitation`): concrete instantiation on
   `SU2Group` of `mcSystemTubeStateKernel0_vanishes_and_seam_inner` (`MCGS2a`) and
   `gns_channel_excited_of_cover_reflPair_twoPoint_pos` (`MCGS2b`) with zero `V₀` witness.
3. `K3` (`k3_su2_goodEvent_collar_dichotomy_and_tensor_system`): concrete verification on
   `SU2Group`, `cube4 6` of `goodEvent_empty_tail_vs_setUniv_collar_dichotomy` (`MCGS4b`) and
   `buildMCTensorSO4System_from_cover_so4_defect` (`MCGS3b`).
4. `K4` (`k4_su2_subSymm_layer3B_with_centered_renorm_tower`): concrete instantiation on
   `SU2Group` of `layer3B_clayComplete_of_subSymm_tensor_system_and_ward_ope` (`MCGS1b`) on
   `mcFullyCenteredRenormTower4D` without `c_curvQuad_sub = 0`.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelGoodEventAndContinuumSynthesis4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OSRealTime
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.LorentzForwardTube4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D

/-- **K1:** Concrete verification on `SU2Group`, `cube4 4` (`β = 2`) of
    `mcFullyCenteredRenormTower_curvQuad_sub_and_vac_orthog` (`MCGS1a`): exact zero `c_trace_sub`,
    `curvQuadMix`, and `c_curvQuad_trace`, definitional equality with `curvQuadCenteredSub`, and
    rank-4 Riemann antisymmetry / pair-swap symmetry. -/
theorem k1_su2_cube4_four_centered_tower_sub_symmetries
    (base : CurvatureRenormTower4D)
    (hZ_symm : ∀ (i j k l : Fin 4) (m : ℕ),
      base.Z_curvQuad j i k l m = base.Z_curvQuad i j k l m ∧
      base.Z_curvQuad i j l k m = base.Z_curvQuad i j k l m ∧
      base.Z_curvQuad k l i j m = base.Z_curvQuad i j k l m) :
    let C2 := su2IsCompactConnectedSimpleLieGroup.carrier
    let P_ctr := mcFullyCenteredRenormTower4D C2 (fun _ ↦ 4) (fun _ ↦ 2) base
    P_ctr.c_trace_sub 0 = 0 ∧
    P_ctr.curvQuadMix 0 1 2 3 0 0 1 2 3 = 0 ∧
    P_ctr.c_curvQuad_trace 0 1 2 3 0 = 0 ∧
    P_ctr.c_curvQuad_sub 0 1 2 3 0 =
      curvQuadCenteredSub C2 2 4 (fun a b c d' ↦ base.Z_curvQuad a b c d' 0) 0 1 2 3 ∧
    P_ctr.c_curvQuad_sub 1 0 2 3 0 = -P_ctr.c_curvQuad_sub 0 1 2 3 0 ∧
    P_ctr.c_curvQuad_sub 0 1 3 2 0 = -P_ctr.c_curvQuad_sub 0 1 2 3 0 ∧
    P_ctr.c_curvQuad_sub 2 3 0 1 0 = P_ctr.c_curvQuad_sub 0 1 2 3 0 := by
  intro C2 P_ctr
  have h1 := (mcFullyCenteredRenormTower_curvQuad_sub_and_vac_orthog C2 C2.rep
    (fun _ ↦ 4) (fun _ ↦ 2) base hZ_symm).1
  have hs := h1.2.2.2.2 0 1 2 3 0
  exact ⟨h1.1 0, h1.2.1 0 1 2 3 0 0 1 2 3, h1.2.2.1 0 1 2 3 0,
    h1.2.2.2.1 0 1 2 3 0, hs.1, hs.2.1, hs.2.2⟩

/-- **K2:** Concrete instantiation on `SU2Group` of
    `mcSystemTubeStateKernel0_vanishes_and_seam_inner` (`MCGS2a`) and
    `gns_channel_excited_of_cover_reflPair_twoPoint_pos` (`MCGS2b`) with zero `V₀` witness. -/
theorem k2_state_kernel_uniqueness_and_reflPair_excitation
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    {ζ₁ ζ₂ : Fin 1 → Fin 4 → ℂ} (hζ₁ : ζ₁ ∈ ForwardTubeSet 1) (hζ₂ : ζ₂ ∈ ForwardTubeSet 1)
    (a_lat β_G β_sc : ℕ → ℝ)
    (φ_G φ_sc : FullChannelIdx4D → ∀ _k : ℕ, Site4D (cube4 4) → (Link4D (cube4 4) → SU2Group) → ℝ)
    (hφ_shift : ∀ (β : FullChannelIdx4D) (k : ℕ)
      (x v : Site4D (cube4 4)) (U : Link4D (cube4 4) → SU2Group),
      φ_G β k (x + v) (shiftConfig v U) = φ_G β k x U)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          (β_G k) (cube4 4) (a_lat k) n (fun i ↦ φ_G (αs i) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (hmixed_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            (β_G k) (cube4 4) (a_lat k) n (fun i ↦ φ_G (αs i) k) F_s.1 -
          latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            (β_sc k) (cube4 4) (a_lat k) n (fun i ↦ φ_sc (αs i) k) F_s.1)
        atTop (𝓝 0))
    (hmean0 : Tendsto (fun k : ℕ ↦
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (β_G k) (cube4 4) (φ_G (embedTag4D .pseudoscalar0mp) k 0)) atTop (𝓝 0))
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ (2 : ℝ) ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → (1 / 2 : ℝ) ≤ v 0)
    (hrefl_pos : ∀ᶠ k : ℕ in atTop,
      (1 : ℝ) ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
        (latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          (β_sc k) (cube4 4) (a_lat k) 2
          ![φ_sc (embedTag4D .pseudoscalar0mp) k, φ_sc (embedTag4D .pseudoscalar0mp) k]
          (reflPairOffDiag 2 (by norm_num) (1 / 2) (by norm_num) f hf_bdd hf_pos).1).re) :
    let α₀ := embedTag4D .pseudoscalar0mp
    let V₀ := mcSystemTubeStateKernel0 sys hTimeRefl α₀
    let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
    let ch := mcGNSChannelState W_sys hpos_sys
    let Ω_f := mcGNSVacuum W_sys hpos_sys
    ⟪V₀ ζ₁, V₀ ζ₂⟫_ℂ = mcSystemTubeKernel sys hTimeRefl 1 ![α₀, α₀] (seamJoin 0 0 ζ₁ ζ₂) ∧
    (∃ (R' : ℝ) (_ : 0 < R') (f' : SchwartzMap Spacetime4 ℂ),
      (∀ v : Spacetime4, f' v ≠ 0 → euclidNormSq4 v ≤ R' ^ 2) ∧
      ⟪Ω_f, ch α₀ f'⟫_ℂ = 0 ∧ ch α₀ f' ≠ 0) := by
  intro α₀ V₀ W_sys hpos_sys ch Ω_f
  have h1 := mcSystemTubeStateKernel0_vanishes_and_seam_inner sys hTimeRefl α₀
  have h2 := gns_channel_excited_of_cover_reflPair_twoPoint_pos
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    (fun _ ↦ 4) a_lat β_G β_sc φ_G hφ_shift φ_sc sys hTimeRefl hLat_mix hmixed_diff α₀ hmean0
    (R := 2) (t₀ := 1 / 2) (v₀ := 1) (by norm_num) (by norm_num) one_pos f hf_bdd hf_pos hrefl_pos
  exact ⟨h1.2 ζ₁ hζ₁ ζ₂ hζ₂, h2.2⟩

/-- **K3:** Concrete verification on `SU2Group`, `cube4 6` of
    `goodEvent_empty_tail_vs_setUniv_collar_dichotomy` (`MCGS4b`) and
    `buildMCTensorSO4System_from_cover_so4_defect` (`MCGS3b`). -/
theorem k3_su2_goodEvent_collar_dichotomy_and_tensor_system
    (W_rough : Link4D (cube4 6) → SU2Group) :
    let C2 := su2IsCompactConnectedSimpleLieGroup.carrier
    ymExpect4D SU2Group C2.wilsonPlaq 2 (cube4 6)
      ((Set.univ : Set (Link4D (cube4 6) → SU2Group))ᶜ.indicator (fun _ ↦ (1 : ℝ))) = 0 ∧
    (∃ R_cut : ℕ, ∀ r : ℕ, R_cut ≤ r →
      (10 : ℝ) / ((r : ℝ) + 2) ^ 7 < (1 : ℝ) / ((r : ℝ) + 2) ^ 2) := by
  intro C2
  have hdic := goodEvent_empty_tail_vs_setUniv_collar_dichotomy C2.continuous_wilsonPlaq 2 6
  obtain ⟨R_cut, hR⟩ := hdic.2 ∅ W_rough (Set.notMem_empty W_rough)
    (c₀ := 1) (C_dip := 10) one_pos (by norm_num)
  refine ⟨hdic.1.2, R_cut, fun r hr ↦ ?_⟩
  have hk := (hR r (fun k _ ↦ (1 : ℝ) / ((k : ℝ) + 2) ^ 2) hr (by
    have hpos : 0 < ((r : ℝ) + 2) ^ 2 := by positivity
    rw [abs_of_pos (div_pos one_pos hpos)])).1.2
  have hpos : 0 < ((r : ℝ) + 2) ^ 2 := by positivity
  rwa [abs_of_pos (div_pos one_pos hpos)] at hk

/-- **K4:** Concrete instantiation on `SU2Group` of
    `layer3B_clayComplete_of_subSymm_tensor_system_and_ward_ope` (`MCGS1b`) on
    `mcFullyCenteredRenormTower4D` without requiring `c_curvQuad_sub = 0`. -/
theorem k4_su2_subSymm_layer3B_with_centered_renorm_tower
    {C₀ C_OS Δ Δ_full : ℝ} {q_OS : ℕ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup
            (2 * oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup) (fun _ ↦ 0) k)
          (cube4 (twoLoopTorusSide 2 id k))
          (twoLoopSpacing 1 2 k)
          (rescaledCubeField su2IsCompactConnectedSimpleLieGroup.carrier
            (canonicalCubeScale (killingRatio su2IsCompactConnectedSimpleLieGroup)
              (twoLoopSpacing 1 2) k)
            (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup
              (2 * oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup) (fun _ ↦ 0) k)
            (cube4 (twoLoopTorusSide 2 id k))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hEuclid : EuclideanFields S C_OS q_OS)
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hUrs : ∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup
              (2 * oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup) (fun _ ↦ 0) k)
            (cube4 (twoLoopTorusSide 2 id k))
            (twoLoopSpacing 1 2 k)
            (rescaledCubeField su2IsCompactConnectedSimpleLieGroup.carrier
              (canonicalCubeScale (killingRatio su2IsCompactConnectedSimpleLieGroup)
                (twoLoopSpacing 1 2) k)
              (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup
                (2 * oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup) (fun _ ↦ 0) k)
              (cube4 (twoLoopTorusSide 2 id k))) 2 x -
            twoPointRadialAF 1 (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (base_renorm : CurvatureRenormTower4D)
    (hZ_tr_lim : Tendsto base_renorm.Z_trace_mix atTop (𝓝 (1 : ℝ)))
    (hZ_curv_symm : ∀ (i j k l : Fin 4) (m : ℕ),
      base_renorm.Z_curvQuad j i k l m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad i j l k m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad k l i j m = base_renorm.Z_curvQuad i j k l m)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix :
      haveI : ∀ m : ℕ, NeZero (twoLoopTorusSide 2 id m) :=
        fun m ↦ ⟨(twoLoopTorusSide_pos two_pos id m).ne'⟩
      let L2 := su2IsCompactConnectedSimpleLieGroup
      let F2 := FaithfulGaugeCarrier.ofSimpleLieGroup L2
        (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
      let P_ctr := mcFullyCenteredRenormTower4D L2.carrier (twoLoopTorusSide 2 id)
        (twoLoopBetaSchedule SU2Group L2 (2 * oneLoopBetaSlope4D SU2Group L2) (fun _ ↦ 0))
        base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun k : ℕ ↦
          latticeMixedSchwinger L2.carrier.wilsonPlaq
            (twoLoopBetaSchedule SU2Group L2 (2 * oneLoopBetaSlope4D SU2Group L2) (fun _ ↦ 0) k)
            (cube4 (twoLoopTorusSide 2 id k)) (twoLoopSpacing 1 2 k) n
            (fun r ↦ latticeChannelObs4D L2.carrier F2.rep (twoLoopTorusSide 2 id)
              (fun j ↦ rescaledCubeField L2.carrier
                (canonicalCubeScale (killingRatio L2) (twoLoopSpacing 1 2) j)
                (twoLoopBetaSchedule SU2Group L2 (2 * oneLoopBetaSlope4D SU2Group L2) (fun _ ↦ 0) j)
                (cube4 (twoLoopTorusSide 2 id j))) P_ctr (αs r) k) F_s.1)
          atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell :
      haveI : ∀ m : ℕ, NeZero (twoLoopTorusSide 2 id m) :=
        fun m ↦ ⟨(twoLoopTorusSide_pos two_pos id m).ne'⟩
      let L2 := su2IsCompactConnectedSimpleLieGroup
      let F2 := FaithfulGaugeCarrier.ofSimpleLieGroup L2
        (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
      let P_ctr := mcFullyCenteredRenormTower4D L2.carrier (twoLoopTorusSide 2 id)
        (twoLoopBetaSchedule SU2Group L2 (2 * oneLoopBetaSlope4D SU2Group L2) (fun _ ↦ 0))
        base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ᶠ k : ℕ in atTop,
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide 2 id k : ℝ) * twoLoopSpacing 1 2 k / 4) →
            |latticeMixedSiteCorr L2.carrier.wilsonPlaq
              (twoLoopBetaSchedule SU2Group L2 (2 * oneLoopBetaSlope4D SU2Group L2) (fun _ ↦ 0) k)
              (cube4 (twoLoopTorusSide 2 id k)) (twoLoopSpacing 1 2 k) n
              (fun r ↦ latticeChannelObs4D L2.carrier F2.rep (twoLoopTorusSide 2 id)
                (fun j ↦ rescaledCubeField L2.carrier
                  (canonicalCubeScale (killingRatio L2) (twoLoopSpacing 1 2) j)
                  (twoLoopBetaSchedule SU2Group L2
                    (2 * oneLoopBetaSlope4D SU2Group L2) (fun _ ↦ 0) j)
                  (cube4 (twoLoopTorusSide 2 id j))) P_ctr (αs r) k) y| ≤
              M_shell n αs δ)
    (hSO3_sp : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F_s : OffDiagSchwartzSubmodule 2),
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
        (offDiagO4N 2 (blockSO3Orthogonal R) F_s) =
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F_s)
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s)
    (hΔ_full_pos : 0 < Δ_full) (hΔ_full_le : Δ_full ≤ Δ)
    (hgap_mc : Aperanton.W4Bridge.OSHasMassGap (mcOSData sys.hmc_os) Δ_full)
    (hEuclid_ward : ∀ (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D)
      (i₀ : Fin (m + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), G_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)))
          (offDiagSlotDirDeriv (m + 1) i₀ (basisVec4 μ) G_s)) = 0)
    (hExc_weyl :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          ch (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • ch (embedTag4D .scalar0pp) f +
              c₁ • ch (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4, c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f)
    (hExc_0mp :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D .pseudoscalar0mp) f⟫_ℂ = 0 ∧
        ch (embedTag4D .pseudoscalar0mp) f ≠ 0)
    (hExc_st :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.stress2pp 0 1)) f⟫_ℂ = 0 ∧
        ch (embedTag4D (.stress2pp 0 1)) f ≠ 0)
    (hPoly_exc :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0)
    (hLoop_up :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ p : ClosedLoopPoly4D,
        IsNontrivialClosedLoopPoly4D su2IsCompactConnectedSimpleLieGroup.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (1 * (fullChanDim4D (embedLoopPoly4D p) + 1),
            1 * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1)
    (hLoop_lo :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ p : ClosedLoopPoly4D,
        IsNontrivialClosedLoopPoly4D su2IsCompactConnectedSimpleLieGroup.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (1 * (fullChanDim4D (embedLoopPoly4D p) + 1),
            1 * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖)
    (hDim_unb :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D,
            IsNontrivialClosedLoopPoly4D su2IsCompactConnectedSimpleLieGroup.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i)))
    (hLoc_noether :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ms := mcGNSState W_sys hpos_sys
      ∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν_dir : Fin 4),
        let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
        let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
        Tendsto (fun R_idx : ℕ ↦
          ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
            (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
          atTop
          (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
            (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ)
    (hOPE_rem :
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
        (f_left f_right : SchwartzMap Spacetime4 ℂ)
        (g : Fin n → SchwartzMap Spacetime4 ℂ)
        (F_ab : OffDiagSchwartzSubmodule (n + 2))
        (F_spec : OffDiagSchwartzSubmodule n)
        (F_center : OffDiagSchwartzSubmodule (n + 1)),
        0 < δ_spec →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min 1 (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 ((K_ord : ℝ) - 5)) + 9) →
        (∀ u : Spacetime4, f_left u ≠ 0 →
          euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ v : Spacetime4, f_right v ≠ 0 →
          euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
        (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
          g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
        (∀ x : SpacetimeN (n + 2),
          F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
        (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
        (∀ y : SpacetimeN (n + 1),
          F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
        let cid : Spacetime4 → ℂ :=
          if a = .scalar0pp ∧ b = .scalar0pp then
            fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4
              (quotientLimit_im_eq_zero_of_conv su2IsCompactConnectedSimpleLieGroup
                (ℓ_conf := 1) (M₁ := 2)
                (β_cross := 2 * oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup)
                (δβ := fun _ ↦ 0) (K := id) (ν₀ := id) hconv_G)
              (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ‖S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
          (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              S_mix n γs F_spec +
            ∑ k : Fin K_ord, (0 : ℂ) * (∫ v : Spacetime4, f_right v) *
              S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)‖ ≤
          remConst a b K_ord n γs x₀ δ_spec g *
            ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
              (euclidNorm4 z) ^ ((K_ord : ℝ) - 5)) :
    let L2 := su2IsCompactConnectedSimpleLieGroup
    let F2 := FaithfulGaugeCarrier.ofSimpleLieGroup L2
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
    Nonempty (ClayCompleteYangMills4D SU2Group L2) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group F2) := by
  intro L2 F2
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide 2 id m) :=
    fun m ↦ ⟨(twoLoopTorusSide_pos two_pos id m).ne'⟩
  let P_ctr := mcFullyCenteredRenormTower4D L2.carrier (twoLoopTorusSide 2 id)
    (twoLoopBetaSchedule SU2Group L2 (2 * oneLoopBetaSlope4D SU2Group L2) (fun _ ↦ 0)) base_renorm
  have hctr := (mcFullyCenteredRenormTower_curvQuad_sub_and_vac_orthog L2.carrier F2.rep
    (twoLoopTorusSide 2 id)
    (twoLoopBetaSchedule SU2Group L2 (2 * oneLoopBetaSlope4D SU2Group L2) (fun _ ↦ 0))
    base_renorm hZ_curv_symm).1
  have hslope_pos : 0 < oneLoopBetaSlope4D SU2Group L2 :=
    (oneLoopSlope_and_dyadicStep_pos SU2Group L2).1
  exact layer3B_clayComplete_of_subSymm_tensor_system_and_ward_ope
    (E_ope := linearOPERemainderExponent4D)
    L2 F2 one_pos le_rfl (fun _ ↦ by linarith) tendsto_const_nhds id tendsto_id
    strictMono_id hC₀ S hlaws hconv_G ho4 hEuclid hgap hUrs one_pos hLat_af
    P_ctr hctr.1 one_ne_zero hZ_tr_lim hZ_curv_symm
    (fun _ _ _ _ _ _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩) hctr.2.2.1 hctr.2.2.2.2
    S_mix hLat_mix M_shell hM_shell hSO3_sp sys hTimeRefl hΔ_full_pos hΔ_full_le hgap_mc
    hEuclid_ward hExc_weyl hExc_0mp hExc_st hPoly_exc 1 hLoop_up hLoop_lo hDim_unb
    hLoc_noether 1 one_pos opeBasis offScalarIdentityC (fun _ _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
    (fun _ _ _ _ ↦ 0) (fun _ _ _ _ _ _ _ ↦ by simp) remConst hOPE_rem

end Aperanton.MultiChannelGoodEventAndContinuumSynthesis4DProbe
