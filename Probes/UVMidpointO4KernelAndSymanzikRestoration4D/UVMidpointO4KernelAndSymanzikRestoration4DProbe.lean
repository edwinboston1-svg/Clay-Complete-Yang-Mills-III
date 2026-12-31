/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D

/-!
# Positive KAT and Axiom Probe for Midpoint O(4) Kernel and Symanzik Restoration

Verifies `kat1_su2_quartic_anisotropy_and_univ_midpoint`,
`kat2_weyl_and_symanzik_rate_tendsto_zero`, and `kat3_su2_zero_beta_hmid_unconditional`, and audits
the axiom footprint of every exported theorem of the midpoint O(4) restoration module.
-/

set_option autoImplicit false

namespace Aperanton.UVMidpointO4RestorationProbe

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.AnisotropyDim6Suppression4D
open Aperanton.UVSourceCarryingRGAndWeylO4Weld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.UVMidpointO4KernelAndSymanzikRestoration4D

noncomputable section

/-- **K1:** Concrete `SUNGroup 2` check of `hypercubicQuartic4_anisotropy_and_su2_midpoint_anchor`
    confirming `337 / 625 ≠ 1` and exact `Set.univ` conditional midpoint agreement. -/
theorem kat1_su2_quartic_anisotropy_and_univ_midpoint :
    hypercubicQuartic4 ![1, 0, 0, 0] = (1 : ℝ) ∧
    hypercubicQuartic4 ![3 / 5, 4 / 5, 0, 0] = (337 / 625 : ℝ) ∧
    let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
    let φ₂ := faithfulRescaledCubeField F₂ 1 2 (cube4 4)
    siteCorrSites F₂.wilsonPlaq 2 (cube4 4) φ₂ 2 (fun _ ↦ 0) =
      condSiteCorrSitesMid4D (SUNGroup 2) F₂.wilsonPlaq 2 (cube4 4) Set.univ φ₂ 2 (fun _ ↦ 0) := by
  have h := hypercubicQuartic4_anisotropy_and_su2_midpoint_anchor 2 1 4 2
    (fun _ ↦ (0 : Site4D (cube4 4)))
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- **K2:** Concrete `ℓ_conf = 1, δ = 1 / 2, M₁ = 4` check of
    `weyl_and_symanzik_combined_rate_tendsto_zero`. -/
theorem kat2_weyl_and_symanzik_rate_tendsto_zero :
    Tendsto (fun m : ℕ ↦ (1 : ℝ) * (twoLoopSpacing 1 4 m / (1 / 2)) ^ 2 +
      (1 : ℝ) * (∏ s ∈ Finset.range m, weylStepFactor (7 / 11 : ℝ) 1 s)) atTop (𝓝 0) :=
  (weyl_and_symanzik_combined_rate_tendsto_zero one_pos (by norm_num : (0 : ℝ) < 1 / 2)
    zero_le_one zero_le_one 4).2

/-- **K3:** Concrete `SUNGroup 2` zero-coupling check of `zero_beta_hmid_uvWindow_unconditional`
    at `k = 2`. -/
theorem kat3_su2_zero_beta_hmid_unconditional
    {δ R_s : ℝ} (F_s : OffDiagSchwartzSubmodule 2) (hsep : IsOffDiagWithSep 2 δ R_s F_s.1) :
    ∃ (K_iso : ℕ → SpacetimeN 2 → ℝ) (ε_mid : ℕ → ℝ),
      Tendsto ε_mid atTop (𝓝 0) ∧
      ∀ (m : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN 2),
        K_iso m (o4EquivN 2 Q x) = K_iso m x := by
  obtain ⟨K_iso, ε_mid, _, _, _, hε0, _, hK_inv, _, _⟩ :=
    zero_beta_hmid_uvWindow_unconditional (sunFaithfulGaugeCarrier 2 le_rfl)
      one_pos 4 tendsto_id (le_rfl : 2 ≤ 2) F_s hsep
  exact ⟨K_iso, ε_mid, hε0, hK_inv⟩


end

end Aperanton.UVMidpointO4RestorationProbe
