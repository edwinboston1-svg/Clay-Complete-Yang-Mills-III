/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D

/-!
# Forged Control 4: Bending `Tendsto ... (𝓝 0)` to `Tendsto ... (𝓝 1)` in `IC-R1d`

Exhibits the concrete constant-field countermodel (`φ = 1`, `θ = -1`, `v = 0`) whose
`siteShiftReflRem` has constant magnitude `1 → 1` while `cellRefl0SymPartner (-1) 1 - 1 = -1 ≠ 0`,
and verifies that passing `Tendsto (fun _ ↦ 1) atTop (𝓝 1)` in place of `𝓝 0` in
`hrefl_sc_asymp_of_shift_and_rem_shell_decay` is rejected by the kernel.

## What this file does not prove

`(UNB)` is not proved. `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4DForged4

open Filter Topology
open Aperanton Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelLatticeUVAndCover4D Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D

noncomputable section

private def constOneField : Site4D (cube4 4) → (Link4D (cube4 4) → SU2Group) → ℝ :=
  fun _ _ ↦ 1

/-- Real countermodel: for constant field `φ = 1` with wrong parity sign `θ = -1` and `v = 0`,
    `siteShiftReflRem (-1) 0 φ = -1` and `cellRefl0SymPartner (-1) φ - φ = -1 ≠ 0`. -/
theorem countermodel_const_wrong_sign_unit_rem
    (x : Site4D (cube4 4)) (U : Link4D (cube4 4) → SU2Group) :
    siteShiftReflRem (-1) 0 constOneField x U = -1 ∧
    cellRefl0SymPartner (-1) constOneField x U - constOneField x U = -1 := by
  refine ⟨?_, ?_⟩
  · unfold siteShiftReflRem constOneField; ring
  · unfold cellRefl0SymPartner constOneField; ring

/-- Intentional bent invocation: passes `h_bent : Tendsto (fun _ ↦ 1) atTop (𝓝 1)` in place of
    `Tendsto ... atTop (𝓝 0)` for `hrem_zero`. -/
theorem forged4_bent_rem_tendsto_one
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (hM_shell : ∀ (n : ℕ) (_αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr su2GaugeCarrier.wilsonPlaq 0 (cube4 (N_lat m)) (a_lat m) n
          (fun _ _ _ ↦ (1 : ℝ)) y| ≤ 1)
    (hrem_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k : Fin n) {δ : ℝ}, 0 < δ →
      ¬ (∀ᶠ m : ℕ in atTop,
        siteShiftReflRem (-1) 0 (fun _ : Site4D (cube4 (N_lat m)) ↦
          fun _ : Link4D (cube4 (N_lat m)) → SU2Group ↦ (1 : ℝ)) = 0) →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr su2GaugeCarrier.wilsonPlaq 0 (cube4 (N_lat m)) (a_lat m) n
          (hybridReflRemSlot (fun _ : Fin n ↦ (-1 : ℝ)) (fun _ : Fin n ↦ (0 : Fin 4 → ℤ))
            (fun _ : Fin n ↦ fun _ _ ↦ (1 : ℝ)) k) y| ≤ 1)
    (αs : Fin 1 → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule 1)
    (h_bent : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun m : ℕ ↦
      latticeMixedSchwinger su2GaugeCarrier.wilsonPlaq 0 (cube4 (N_lat m)) (a_lat m) 1
          (fun _ ↦ cellRefl0SymPartner (-1) (fun _ _ ↦ (1 : ℝ))) F_s.1 -
        latticeMixedSchwinger su2GaugeCarrier.wilsonPlaq 0 (cube4 (N_lat m)) (a_lat m) 1
          (fun _ _ _ ↦ (1 : ℝ)) F_s.1)
      atTop (𝓝 0) :=
  hrefl_sc_asymp_of_shift_and_rem_shell_decay N_lat a_lat (fun _ ↦ 0) ha_pos ha_zero hIR
    su2GaugeCarrier.continuous_wilsonPlaq
    (fun _ _ _ _ ↦ 1) (fun _ _ _ ↦ continuous_const)
    (fun _ ↦ -1) (fun _ _ ↦ 0) (fun _ _ _ ↦ 1) hM_shell
    (fun _ _ _ _ _ ↦ 1)
    (fun _ _ _ {_} _ _ ↦ h_bent)
    hrem_shell 1 αs F_s

end

end Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4DForged4
