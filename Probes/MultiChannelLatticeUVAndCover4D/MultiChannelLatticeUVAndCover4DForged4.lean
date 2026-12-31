/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelLatticeUVAndCover4D

/-!
# Control `Forged4` for `Aperanton.MultiChannelLatticeUVAndCover4D`

Bends the `cellRefl0` parity involution hypothesis `∀ α, θ_sign α * θ_sign α = 1` of
`mixed_cellRefl0_schwinger_and_os_gap_transfer` to `hθ_bad : ∀ α, 0 ≤ θ_sign α` (at `θ_sign α = 0`,
`cellRefl0SymPartner 0 φ` fails `φ_refl(cellRefl0 x, U) = θ_sign α * φ_refl(x, Θ_0 U)`). Lean must
refuse `hθ_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelLatticeUVAndCover4DForged4

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.MultiChannelLatticeUVAndCover4D

theorem forged4_cellRefl0_os_transfer_with_nonneg_theta
    (a_lat β_G β_sc : ℕ → ℝ) (ha_pos : ∀ k : ℕ, 0 < a_lat k)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun k : ℕ ↦ ((4 : ℕ) : ℝ) * a_lat k) atTop atTop)
    (φ_G : FullChannelIdx4D → ∀ _ : ℕ, Site4D (cube4 4) →
      (Link4D (cube4 4) → SONGroup 3) → ℝ)
    (φ_sc : FullChannelIdx4D → ∀ _ : ℕ, Site4D (cube4 4) →
      (Link4D (cube4 4) → SU2Group) → ℝ)
    (hr_zero : ∀ _ : FullChannelIdx4D,
      Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a_lat k) atTop (𝓝 0))
    (hloc : ∀ (α : FullChannelIdx4D) (k : ℕ) (x : Site4D (cube4 4))
      (U V : Link4D (cube4 4) → SONGroup 3),
      (∀ e : Link4D (cube4 4), SiteNear4D (cube4 4) 1 x e.1 → U e = V e) →
      φ_G α k x U = φ_G α k x V)
    (hcont : ∀ (α : FullChannelIdx4D) (k : ℕ) (x : Site4D (cube4 4)),
      Continuous (φ_G α k x))
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ_bad : ∀ α : FullChannelIdx4D, 0 ≤ θ_sign α)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix_G : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_G k)
          (cube4 4) (a_lat k) n (fun i ↦ φ_G (αs i) k) F.1) atTop (𝓝 (S_mix n αs F)))
    (hdiff_orig : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_G k)
            (cube4 4) (a_lat k) n (fun i ↦ φ_G (αs i) k) F.1 -
          latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_sc k)
            (cube4 4) (a_lat k) n (fun i ↦ φ_sc (αs i) k) F.1) atTop (𝓝 0))
    (hdiff_refl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_G k)
            (cube4 4) (a_lat k) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_G (αs i) k)) F.1 -
          latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_sc k)
            (cube4 4) (a_lat k) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_sc (αs i) k)) F.1) atTop (𝓝 0))
    (hrefl_sc_asymp : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_sc k)
            (cube4 4) (a_lat k) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_sc (αs i) k)) F.1 -
          latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_sc k)
            (cube4 4) (a_lat k) n (fun i ↦ φ_sc (αs i) k) F.1) atTop (𝓝 0))
    (hZero : ∀ (αs : Fin 0 → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule 0),
      S_mix 0 αs F = F.1 0)
    (hShift : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (a : Spacetime4)
      (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagShiftN n a F) = S_mix n αs F)
    (hShell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧
      ∀ F : OffDiagSchwartzSubmodule n,
        (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
        ‖S_mix n αs F‖ ≤ B * ∫ x : SpacetimeN n, ‖F.1 x‖)
    (K_mesh : (MCPChain FullChannelIdx4D →₀ ℝ) → ℝ)
    (hgapE : ∀ (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto κ_m atTop (𝓝 (K_mesh x)) ∧ Tendsto e_m atTop (𝓝 0) ∧ ∀ᶠ _ : ℕ in atTop,
        |mcForm S_mix θ_sign x (mcShiftLin ((n : ℝ) * 1) x) -
            (mcForm S_mix θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
          κ_m 0 * Real.exp (-1 * ((n : ℝ) * 1)) + e_m 0) :
    ∃ hmc_os : MCOffDiagOSHyp S_mix θ_sign,
      Aperanton.W4Bridge.OSHasMassGap (mcOSData hmc_os) 1 :=
  (@mixed_cellRefl0_schwinger_and_os_gap_transfer SU2Group (SONGroup 3)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    (fun _ ↦ 4) (fun _ ↦ inferInstance) (fun _ ↦ ⟨2, rfl⟩)
    a_lat β_G β_sc ha_pos ha_zero hIR
    so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    so3IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
    so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq_conj
    so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq_inv
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    φ_G φ_sc (fun _ _ ↦ 1) hr_zero hloc hcont
    θ_sign hθ_bad S_mix hLat_mix_G hdiff_orig hdiff_refl hrefl_sc_asymp
    hZero hShift hShell 1 1 one_pos one_pos K_mesh (fun _ ↦ S_mix)
    (fun _ _ _ ↦ tendsto_const_nhds) hgapE).2.2.2

end Aperanton.MultiChannelLatticeUVAndCover4DForged4
