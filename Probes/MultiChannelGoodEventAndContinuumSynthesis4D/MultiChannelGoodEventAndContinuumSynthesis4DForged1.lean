/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D

/-!
# Control `Forged1` for `Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D`

Bends the lattice-measure hypothesis
`hG_meas : ∀ (m : ℕ) {δ : ℝ}, 0 < δ → MeasurableSet (G_good m δ)`
of `goodEvent_cover_to_quotient_schwinger_and_shell_growth` (`MCGS3a`) on `SU2Group` to
`hG_bad : ∀ (m : ℕ) {δ : ℝ}, 0 < δ → (G_good m δ).Nonempty`. Conditioning the finite-torus Haar
Wilson measure on small-field configurations requires Borel measurability of `G_good m δ`; Lean
must refuse `hG_bad` with a single type mismatch and zero metavariables.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelGoodEventAndContinuumSynthesis4DForged1

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D

theorem forged1_goodEvent_nonempty_instead_of_measurableSet_on_su2
    (F2 : FaithfulGaugeCarrier SU2Group 2)
    [SimplyConnectedSpace SU2Group]
    [Fintype (MonoidHom.id SU2Group).ker]
    (C₀ C_OS Δ c_AF κ C_lf δ_Z Δ_full δ_mesh : ℝ) (q_OS : ℕ)
    (hC₀ : 1 ≤ C₀)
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
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hEuclid : EuclideanFields S C_OS q_OS)
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
    (hUrs : ∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0)
    (hc_AF : 0 < c_AF)
    (hLat_af_ν₀ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup
                (2 * oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup)
                (fun _ ↦ 0) k)
              (cube4 (twoLoopTorusSide 2 id k))
              (twoLoopSpacing 1 2 k)
              (rescaledCubeField su2IsCompactConnectedSimpleLieGroup.carrier
                (canonicalCubeScale (killingRatio su2IsCompactConnectedSimpleLieGroup)
                  (twoLoopSpacing 1 2) k)
                (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup
                  (2 * oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup)
                  (fun _ ↦ 0) k)
                (cube4 (twoLoopTorusSide 2 id k))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (P_full : CurvatureRenormTower4D)
    (β_sc : ℕ → ℝ) (r_loc_sc : FullChannelIdx4D → ℕ) (r_max_sc : ℕ → ℕ)
    (hr_le_max : ∀ (α : FullChannelIdx4D) (m : ℕ), r_loc_sc α ≤ r_max_sc m)
    (hr_sc_zero : Tendsto (fun m : ℕ ↦ (r_max_sc m : ℝ) * twoLoopSpacing 1 2 m) atTop (𝓝 0))
    (hκ : 0 < κ) (c_amp C_dip B_ψ : FullChannelIdx4D → ℝ)
    (hCdip : ∀ α : FullChannelIdx4D, 0 ≤ C_dip α)
    (hBψ : ∀ α : FullChannelIdx4D, 0 ≤ B_ψ α)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide 2 id m)) →
      (Link4D (cube4 (twoLoopTorusSide 2 id m)) → SU2Group) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide 2 id m))),
      Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide 2 id m)))
      (U : Link4D (cube4 (twoLoopTorusSide 2 id m)) → SU2Group),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide 2 id m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide 2 id m)) → SU2Group),
      (∀ e : Link4D (cube4 (twoLoopTorusSide 2 id m)),
        SiteNear4D (cube4 (twoLoopTorusSide 2 id m)) (r_loc_sc α) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide 2 id m)))
      (U : Link4D (cube4 (twoLoopTorusSide 2 id m)) → SU2Group),
      |ψ_sc α m z U| ≤ B_ψ α)
    (G_good : ∀ m : ℕ, ℝ → Set (Link4D (cube4 (twoLoopTorusSide 2 id m)) → SU2Group))
    (hG_bad : ∀ (m : ℕ) {δ : ℝ}, 0 < δ → (G_good m δ).Nonempty)
    (hClf : 0 ≤ C_lf)
    (hlf_mc : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide 2 id m
      let R_m := uvAnnulusRadius δ (twoLoopSpacing 1 2 m)
      ymExpect4D SU2Group F2.wilsonPlaq (β_sc m) (cube4 M_m)
        ((G_good m δ)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          C_lf * Real.exp (-(2 * κ * (R_m : ℝ))))
    (hcov_good : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide 2 id m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing 1 2 m)
        ∀ r : ℕ, R_m ≤ r → r < 2 * R_m →
          ∀ W₀ ∈ G_good m δ, ∀ W₁ ∈ G_good m δ,
            ∀ p ∈ mcCollarBoundaryPlaqs M_m r 0,
              ∀ t ∈ Set.Icc (0 : ℝ) 1,
                |mcDuhamelSinglePlaqCollarCov SU2Group F2.wilsonPlaq (β_sc m) M_m r 0
                  (ψ_sc α m 0) W₀ W₁ p t| ≤
                  C_dip α / ((r : ℝ) + 2) ^ (3 + fullChanDim4D α))
    (hδ_Z : 0 < δ_Z) (L_box : ℕ) (q_ord : ℕ → ℕ) (C_mon : ℕ → ℝ)
    (φ_tamed : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide 2 id m)) →
        (Link4D (cube4 (twoLoopTorusSide 2 id m)) → SU2Group) → ℝ)
    (hbridge1_loc : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide 2 id m
          let a_m := twoLoopSpacing 1 2 m
          let β_m := twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup
            (2 * oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup) (fun _ ↦ 0) m
          haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos two_pos id m).ne'⟩
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
                β_m (cube4 M_m) a_m n
                (fun i ↦ latticeChannelObs4D su2IsCompactConnectedSimpleLieGroup.carrier F2.rep
                  (twoLoopTorusSide 2 id)
                  (fun j ↦ rescaledCubeField su2IsCompactConnectedSimpleLieGroup.carrier
                    (canonicalCubeScale (killingRatio su2IsCompactConnectedSimpleLieGroup)
                      (twoLoopSpacing 1 2) j)
                    (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup
                      (2 * oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup)
                      (fun _ ↦ 0) j)
                    (cube4 (twoLoopTorusSide 2 id j))) P_full (αs i) m) y -
              latticeMixedSiteCorr
                (sheetTamedCoverPlaq F2 (MonoidHom.id SU2Group)
                  su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing 1 2) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y| ≤
              ε_loc₁ m +
                |C_mon n| * a_m ^ (-(q_ord n : ℤ)) *
                  (6 * (L_box : ℝ) ^ 4 * (Fintype.card (MonoidHom.id SU2Group).ker : ℝ) *
                    Real.exp (-(freeAlphaSchedule δ_Z (twoLoopSpacing 1 2) (q_ord n) m *
                      (δ_Z / 2)))))
    (hbridge2 : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide 2 id m
          let a_m := twoLoopSpacing 1 2 m
          let β_m := twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup
            (2 * oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup) (fun _ ↦ 0) m
          haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos two_pos id m).ne'⟩
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr
                (sheetTamedCoverPlaq F2 (MonoidHom.id SU2Group)
                  su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing 1 2) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y -
              latticeMixedSiteCorr F2.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F2.wilsonPlaq
                  (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) y| ≤ ε₂ m)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ_sq : ∀ α : FullChannelIdx4D, θ_sign α * θ_sign α = 1)
    (hdiff_refl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide 2 id m
        let a_m := twoLoopSpacing 1 2 m
        let β_m := twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup
          (2 * oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup) (fun _ ↦ 0) m
        haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos two_pos id m).ne'⟩
        latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            β_m (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (latticeChannelObs4D su2IsCompactConnectedSimpleLieGroup.carrier F2.rep
                (twoLoopTorusSide 2 id)
                (fun j ↦ rescaledCubeField su2IsCompactConnectedSimpleLieGroup.carrier
                  (canonicalCubeScale (killingRatio su2IsCompactConnectedSimpleLieGroup)
                    (twoLoopSpacing 1 2) j)
                  (twoLoopBetaSchedule SU2Group su2IsCompactConnectedSimpleLieGroup
                    (2 * oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup)
                    (fun _ ↦ 0) j)
                  (cube4 (twoLoopTorusSide 2 id j))) P_full (αs i) m)) F_s.1 -
          latticeMixedSchwinger F2.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F2.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1)
        atTop (𝓝 0))
    (hrefl_sc_asymp : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide 2 id m
        let a_m := twoLoopSpacing 1 2 m
        haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos two_pos id m).ne'⟩
        latticeMixedSchwinger F2.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F2.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
          latticeMixedSchwinger F2.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F2.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0))
    (hΔ_full : 0 < Δ_full) (hδ_mesh : 0 < δ_mesh)
    (K_mesh : (MCPChain FullChannelIdx4D →₀ ℝ) → ℝ)
    (S_seq_full : ℕ → ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hS_seq_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide 2 id m
        let a_m := twoLoopSpacing 1 2 m
        haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos two_pos id m).ne'⟩
        S_seq_full m n αs F_s -
          latticeMixedSchwinger F2.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F2.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0))
    (hgapE_full : ∀ (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto κ_m atTop (𝓝 (K_mesh x)) ∧ Tendsto e_m atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq_full m) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
          κ_m m * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m m)
    (hδ_lo : ∀ _m : ℕ,
      -oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup ≤ (0 : ℝ)) :
    let c_loc : FullChannelIdx4D → ℝ := fun α ↦ max 1 (768 * C_dip α + 1)
    let A_chan : FullChannelIdx4D → ℝ := fun α ↦
      max 1 (|c_amp α| * c_loc α * (24 : ℝ) ^ (fullChanDim4D α))
    let C_chan : FullChannelIdx4D → ℝ := fun α ↦ 3 * A_chan α
    (∀ α : FullChannelIdx4D, 1 ≤ C_chan α) :=
  (@goodEvent_cover_to_quotient_schwinger_and_shell_growth SU2Group SU2Group
    inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 2 F2 (MonoidHom.id SU2Group) inferInstance su2IsCompactConnectedSimpleLieGroup F2
    1 one_pos 2 inferInstance
    (2 * oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup) le_rfl
    (fun _ ↦ 0) hδ_lo tendsto_const_nhds id tendsto_id id strictMono_id
    C₀ hC₀ S hlaws hconv_G ho4 hreal C_OS q_OS hEuclid Δ hgap hSchw1_zero hUrs c_AF hc_AF
    hLat_af_ν₀ P_full β_sc r_loc_sc r_max_sc hr_le_max hr_sc_zero κ hκ c_amp C_dip B_ψ hCdip hBψ
    ψ_sc hψ_cont hψ_shift hψ_loc hψ_bdd G_good hG_bad C_lf hClf hlf_mc hcov_good
    δ_Z hδ_Z L_box q_ord C_mon φ_tamed hbridge1_loc hbridge2 θ_sign hθ_sq hdiff_refl hrefl_sc_asymp
    Δ_full δ_mesh hΔ_full hδ_mesh K_mesh S_seq_full hS_seq_diff hgapE_full).1

end Aperanton.MultiChannelGoodEventAndContinuumSynthesis4DForged1
