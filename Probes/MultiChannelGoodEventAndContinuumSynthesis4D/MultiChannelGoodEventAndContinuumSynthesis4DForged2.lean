/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D

/-!
# Control `Forged2` for `Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D`

Bends strict reflection-pair positivity `0 < v₀` in
`gns_channel_excited_of_cover_reflPair_twoPoint_pos` (`MCGS2b`) to `hv_bad : 0 ≤ v₀`. When `v₀ = 0`,
a zero GNS channel `ch α = 0` satisfies `0 ≤ θ_sign α * (S_mix 2 ![α, α] F₂).re` trivially while
violating `ch α f' ≠ 0`; Lean must refuse `hv_bad` with a single type mismatch and zero
metavariables.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelGoodEventAndContinuumSynthesis4DForged2

open Filter Topology
open scoped InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D

theorem forged2_nonneg_reflPair_instead_of_pos_in_mcgs2b
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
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
    (α : FullChannelIdx4D)
    (hmean0 : Tendsto (fun k : ℕ ↦
      ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (β_G k) (cube4 4) (φ_G α k 0)) atTop (𝓝 0))
    (R t₀ v₀ : ℝ) (hR : 0 < R) (ht₀ : 0 < t₀) (hv_bad : 0 ≤ v₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hrefl_pos : ∀ᶠ k : ℕ in atTop,
      v₀ ≤ θ_sign α *
        (latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          (β_sc k) (cube4 4) (a_lat k) 2 ![φ_sc α k, φ_sc α k]
          (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re) :
    let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
    let ch := mcGNSChannelState W_sys hpos_sys
    let Ω_f := mcGNSVacuum W_sys hpos_sys
    v₀ ≤ θ_sign α * (S_mix 2 ![α, α] (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re ∧
    ∃ (R' : ℝ) (_ : 0 < R') (f' : SchwartzMap Spacetime4 ℂ),
      (∀ v : Spacetime4, f' v ≠ 0 → euclidNormSq4 v ≤ R' ^ 2) ∧
      ⟪Ω_f, ch α f'⟫_ℂ = 0 ∧ ch α f' ≠ 0 :=
  @gns_channel_excited_of_cover_reflPair_twoPoint_pos SU2Group SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    (fun _ ↦ 4) (fun _ ↦ inferInstance) a_lat β_G β_sc φ_G hφ_shift φ_sc
    S S_mix θ_sign sys hTimeRefl hLat_mix hmixed_diff α hmean0
    R t₀ v₀ hR ht₀ hv_bad f hf_bdd hf_pos hrefl_pos

end Aperanton.MultiChannelGoodEventAndContinuumSynthesis4DForged2
