/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelGlaserBoostAndOPE4D

/-!
# Control `Forged1` for `Aperanton.MultiChannelGlaserBoostAndOPE4D`

Bends the even-torus hypothesis `∀ m : ℕ, Even (N_lat m)` of
`mcOffDiagOSHyp_of_asymptotic_cellRefl0` on the 4D `SU(2)` Wilson lattice measure
`latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq` at odd torus side
`N_lat m = 3` (passing `hN_bad : ∀ m : ℕ, 0 < 3` in the `Even (N_lat m)` slot). Link-reflection
positivity across `cellRefl0` requires even torus period `2 * n_half` and fails on `cube4 3`. Lean
must refuse `hN_bad` with a single type mismatch and zero metavariables.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelGlaserBoostAndOPE4DForged1

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D

theorem forged1_odd_torus_latticeMixedSchwinger_reflection_positivity
    (a_lat β_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ ((3 : ℕ) : ℝ) * a_lat m) atTop atTop)
    (φ_m : FullChannelIdx4D → ∀ _m : ℕ, Site4D (cube4 3) → (Link4D (cube4 3) → SU2Group) → ℝ)
    (hloc : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 3))
      (U V : Link4D (cube4 3) → SU2Group),
      (∀ e : Link4D (cube4 3), SiteNear4D (cube4 3) 1 x e.1 → U e = V e) →
      φ_m α m x U = φ_m α m x V)
    (hcont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 3)), Continuous (φ_m α m x))
    (θ_sign : FullChannelIdx4D → ℝ) (hθ_sq : ∀ α : FullChannelIdx4D, θ_sign α * θ_sign α = 1)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          (β_lat m) (cube4 3) (a_lat m) n (fun i ↦ φ_m (αs i) m) F.1)
        atTop (𝓝 (S_mix n αs F)))
    (hRefl_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            (β_lat m) (cube4 3) (a_lat m) n (fun i ↦ φ_m (αs i) m) F.1 -
          latticeMixedSchwinger su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            (β_lat m) (cube4 3) (a_lat m) n
            (fun i ↦ reflSymObs (θ_sign (αs i)) (φ_m (αs i) m)) F.1)
        atTop (𝓝 0))
    (hZero : ∀ (αs : Fin 0 → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule 0),
      S_mix 0 αs F = F.1 0)
    (hShift : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (a : Spacetime4)
      (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagShiftN n a F) = S_mix n αs F)
    (hShell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧
      ∀ F : OffDiagSchwartzSubmodule n,
        (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
        ‖S_mix n αs F‖ ≤ B * ∫ x : SpacetimeN n, ‖F.1 x‖)
    (hr_zero : ∀ _α : FullChannelIdx4D, Tendsto (fun m : ℕ ↦ ((1 : ℕ) : ℝ) * a_lat m) atTop (𝓝 0))
    (hN_bad : ∀ _m : ℕ, 0 < (3 : ℕ)) :
    MCOffDiagOSHyp S_mix θ_sign :=
  @mcOffDiagOSHyp_of_asymptotic_cellRefl0 SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    FullChannelIdx4D (fun _ ↦ 3) (fun _ ↦ inferInstance)
    hN_bad a_lat β_lat ha_pos ha_zero hIR
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq_conj
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq_inv
    φ_m (fun _ _ ↦ 1) hr_zero hloc hcont θ_sign hθ_sq S_mix hLat_mix hRefl_diff hZero hShift hShell

end Aperanton.MultiChannelGlaserBoostAndOPE4DForged1
