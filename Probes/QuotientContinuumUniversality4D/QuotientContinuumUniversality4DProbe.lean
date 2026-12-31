/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientContinuumUniversality4D

/-!
# Known answers `K1`–`K4` for `Aperanton.QuotientContinuumUniversality4D`

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
section 9.3:

1. `K1` (`k1_so3_killingRatio_and_su2_amplitudeRatio`): concrete evaluation of
   `so3_killingRatio_eq_one_and_amplitudeRatio_eq_32_div_3` verifying `killingRatio = 1` on
   `SONGroup 3`, `c_R = 4` on `sunFaithfulGaugeCarrier 2`, and
   `killingAmplitudeRatio = 32 / 3 ≠ 1`.
2. `K2` (`k2_sun2_cover_uv_bounds_at_32_div_3`): concrete instantiation of
   `cover_uv_bounds_of_rescaled_Z_sc` on `SUNGroup 2` at `ρ = 32 / 3`.
3. `K3` (`k3_su2_to_so3_sheetTamed_and_ball_twist_one`): concrete instantiation of
   `antipodalTwistExpect_zero_eq_ymExpect4D_sheetTamed` and
   `antipodalTwistCochain_eq_one_of_torusInfDist_lt` on the double cover
   `su2ToSO3 : SU2Group →* SONGroup 3` at `cube4 (2 * 2)`.
4. `K4` (`k4_quotient_latticeMixed_shell_and_schwinger_transfer`): instantiation of
   `quotient_latticeMixed_shell_and_schwinger_transfer` transferring `hM_shell` and
   `latticeMixedSchwinger` convergence across channels.

Controls `Forged1`–`Forged4` bend one hypothesis each (`0 < β`, `0 < ρ`, `torusInfDist < n`, and
`Measure.map π_G (probHaar G_sc) = probHaar G`).
-/

set_option autoImplicit false

namespace Aperanton.QuotientContinuumUniversality4DProbe

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.TorusH2ExactClassification4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.ClaySpecCompactness4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.MonopoleFreeOpenCylinder4D (Plane4D)
open Aperanton.OffDiagOSDatum
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.QuotientContinuumUniversality4D

/-- **K1:** `killingRatio = 1` on `SO(3)` and `killingAmplitudeRatio = 32 / 3 ≠ 1` on `SU(2)`. -/
theorem k1_so3_killingRatio_and_su2_amplitudeRatio :
    killingRatio so3IsCompactConnectedSimpleLieGroup = 1 ∧
    (sunFaithfulGaugeCarrier 2 le_rfl).c_R = 4 ∧
    killingAmplitudeRatio (sunFaithfulGaugeCarrier 2 le_rfl)
      so3IsCompactConnectedSimpleLieGroup = 32 / 3 ∧
    (32 / 3 : ℝ) ≠ 1 :=
  so3_killingRatio_eq_one_and_amplitudeRatio_eq_32_div_3

/-- **K2:** `cover_uv_bounds_of_rescaled_Z_sc` on `SUNGroup 2` at `ρ = 32 / 3`. -/
theorem k2_sun2_cover_uv_bounds_at_32_div_3
    (a_lat β_sc Z_sc : ℕ → ℝ) (K : ℕ → ℕ) (m k : ℕ) (y : SpacetimeN k)
    (T : SeparatedTestQuadruple4D) :
    siteCorr (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (β_sc m) (cube4 2) (a_lat m)
        (faithfulRescaledCubeField (sunFaithfulGaugeCarrier 2 le_rfl)
          ((32 / 3 : ℝ) * Z_sc m) (β_sc m) (cube4 2)) k y =
      (32 / 3 : ℝ) ^ k *
        siteCorr (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (β_sc m) (cube4 2) (a_lat m)
          (faithfulRescaledCubeField (sunFaithfulGaugeCarrier 2 le_rfl)
            (Z_sc m) (β_sc m) (cube4 2)) k y ∧
    ursellCumulant4
        (faithfulRescaledCubeFam (sunFaithfulGaugeCarrier 2 le_rfl) (fun _ ↦ 2)
          a_lat β_sc (fun j ↦ (32 / 3 : ℝ) * Z_sc j) m) T =
      ((32 / 3 : ℂ) ^ 4) *
        ursellCumulant4
          (faithfulRescaledCubeFam (sunFaithfulGaugeCarrier 2 le_rfl) (fun _ ↦ 2)
            a_lat β_sc Z_sc m) T := by
  have h := cover_uv_bounds_of_rescaled_Z_sc (sunFaithfulGaugeCarrier 2 le_rfl) (fun _ ↦ 2)
    a_lat β_sc Z_sc K (ρ := (32 / 3 : ℝ)) (by norm_num)
  have hc : ((32 / 3 : ℝ) : ℂ) = (32 / 3 : ℂ) := by norm_num
  have hu := h.2.2.1 m T
  rw [hc] at hu
  exact ⟨h.1 m k y, hu⟩

private noncomputable instance instFintypeKerSu2ToSO3 :
    Fintype su2ToSO3.ker := by
  have hfin : (su2ToSO3.ker : Set SU2Group).Finite := by
    rw [su2ToSO3_ker_eq_center]
    exact su2IsCompactConnectedSimpleLieGroup.hCenter_finite
  exact hfin.fintype

private lemma ker_su2ToSO3_le_center :
    su2ToSO3.ker ≤ Subgroup.center SU2Group :=
  su2ToSO3_ker_eq_center.le

private noncomputable def su2FaithfulCarrier : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h))

/-- **K3:** `antipodalTwistExpect_zero_eq_ymExpect4D_sheetTamed` and
    `antipodalTwistCochain_eq_one_of_torusInfDist_lt` on `su2ToSO3 : SU2Group →* SONGroup 3` at
    `cube4 (2 * 2)`. -/
theorem k3_su2_to_so3_sheetTamed_and_ball_twist_one
    (s_so3 : SONGroup 3 → ℝ) (α : ℝ)
    (Φ : (Link4D (cube4 (2 * 2)) → SU2Group) → ℝ)
    (f : Plane4D → Additive su2ToSO3.ker)
    (p : Plaquette4D (cube4 (2 * 2)))
    (hp : torusInfDist (2 * 2) 0 p.1 < 2) :
    antipodalTwistExpect su2FaithfulCarrier su2ToSO3 ker_su2ToSO3_le_center s_so3 1 α 2 0 Φ =
      ymExpect4D SU2Group (sheetTamedCoverPlaq su2FaithfulCarrier su2ToSO3 s_so3 1 α) 1
        (cube4 (2 * 2)) Φ ∧
    antipodalTwistCochain 2 su2ToSO3 ker_su2ToSO3_le_center f p = 1 :=
  ⟨(antipodalTwistExpect_zero_eq_ymExpect4D_sheetTamed su2FaithfulCarrier su2ToSO3
      ker_su2ToSO3_le_center s_so3 one_pos α 2 Φ).2,
    antipodalTwistCochain_eq_one_of_torusInfDist_lt 2 su2ToSO3 ker_su2ToSO3_le_center f p hp⟩

/-- **K4:** `quotient_latticeMixed_shell_and_schwinger_transfer` at its exact hypotheses. -/
theorem k4_quotient_latticeMixed_shell_and_schwinger_transfer
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {ι : Type*}
    (s_G : G → ℝ) (s_sc : G_sc → ℝ)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_G β_sc : ℕ → ℝ)
    (φ_G : ι → ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (φ_sc : ι → ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G_sc) → ℝ)
    (M_shell_sc : ∀ n : ℕ, (Fin n → ι) → ℝ → ℝ)
    (hM_shell_sc : ∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ_sc (αs i) m) y| ≤ M_shell_sc n αs δ)
    (hmixed_diff : ∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_G (αs i) m) y -
            latticeMixedSiteCorr s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_sc (αs i) m) y| ≤ ε_seq m) :
    (∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ_G (αs i) m) y| ≤ max 0 (M_shell_sc n αs δ) + 1) ∧
    (∀ (n : ℕ) (αs : Fin n → ι) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger s_G (β_G m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_G (αs i) m) F_s.1 -
          latticeMixedSchwinger s_sc (β_sc m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ_sc (αs i) m) F_s.1)
        atTop (𝓝 0)) :=
  quotient_latticeMixed_shell_and_schwinger_transfer s_G s_sc N_lat a_lat hIR β_G β_sc φ_G φ_sc
    M_shell_sc hM_shell_sc hmixed_diff

end Aperanton.QuotientContinuumUniversality4DProbe
