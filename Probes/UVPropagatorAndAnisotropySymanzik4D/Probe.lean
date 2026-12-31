/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPropagatorAndAnisotropySymanzik4D

/-!
# Positive Verification Probe for `Aperanton.UVPropagatorAndAnisotropySymanzik4D`

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md` (§3.3).
-/

set_option autoImplicit false

namespace Aperanton.Probes.UVPropagatorAndAnisotropySymanzik4D

open Filter Set Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecSmearedField4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.ShortDistanceVarianceFloor4D Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.LatticeGroup4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D

/-- **K1:** `SU2Group` `o4HaarIsoKernel_invariant` under Pythagorean `(3 / 5, 4 / 5)` rotation,
    binding `siteCorr`, `ymExpect4D`, `wilsonBoltzmann4D`, `wilsonAction4D`, and `linkHaar4D`. -/
theorem k1_su2_o4HaarIsoKernel_rot35_invariant
    (M : ℕ) [NeZero M] (Z β a : ℝ) (k : ℕ) (K : SpacetimeN k → ℝ) (y : SpacetimeN k) :
    let L := su2IsCompactConnectedSimpleLieGroup
    let R₃₅ := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
    o4HaarIsoKernel k K (o4EquivN k R₃₅ y) = o4HaarIsoKernel k K y ∧
    o4HaarIsoKernel k
        (siteCorr L.carrier.wilsonPlaq β (cube4 M) a
          (rescaledCubeField L.carrier Z β (cube4 M)) k)
        (o4EquivN k R₃₅ y) =
      o4HaarIsoKernel k
        (siteCorr L.carrier.wilsonPlaq β (cube4 M) a
          (rescaledCubeField L.carrier Z β (cube4 M)) k) y := by
  have h := o4HaarIsoKernel_invariant su2IsCompactConnectedSimpleLieGroup M Z β a k K
    (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) y
  exact ⟨h.1, h.2.2⟩

/-- **K2:** `SU2Group` (`pi1Order = 1`) `rescaled_hrot_of_simplyConnected` on
    `rot01Orthogonal (3 / 5) (4 / 5)`. -/
theorem k2_su2_rescaled_hrot_of_simplyConnected
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (hsym_ge2 : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_F : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
        let L := su2IsCompactConnectedSimpleLieGroup
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let β_m := twoLoopBetaSchedule SU2Group L β_cross δβ m
        let φ_m := rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
          β_m (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger L.carrier.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1 -
          o4HaarIsoSchwinger L.carrier.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1‖ ≤
          C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) :
    let L := su2IsCompactConnectedSimpleLieGroup
    L.quotientDatum.pi1Order = 1 ∧
    ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule SU2Group L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule SU2Group L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule SU2Group L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule SU2Group L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0) :=
  rescaled_hrot_of_simplyConnected su2IsCompactConnectedSimpleLieGroup rfl hℓ β_cross δβ K hsym_ge2

/-- **K3:** `SU2Group` (`pi1Order = 1`) `rescaled_hv_floor_of_simplyConnected` at deep-UV octave
    `s₀` together with `JW-2` `c_AF_ym` sharpness `= 9 / π⁴ < 10 / π⁴`. -/
theorem k3_su2_rescaled_hv_floor_and_jw2_sharpness
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (s₀ : ℕ) {c_uv : ℝ} (hc_uv : 0 < c_uv)
    (huv_prop : ∀ᶠ m : ℕ in atTop,
      let L := su2IsCompactConnectedSimpleLieGroup
      let B := deepUVRefBump4D ℓ_conf hℓ s₀
      ∀ x : SpacetimeN 2,
        (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
          siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule SU2Group L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (centred L.carrier.wilsonPlaq (twoLoopBetaSchedule SU2Group L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField L.carrier.wilsonPlaq)) 2 x) :
    let L := su2IsCompactConnectedSimpleLieGroup
    let B := deepUVRefBump4D ℓ_conf hℓ s₀
    c_AF_ym SU2Group L = 9 / Real.pi ^ 4 ∧
    c_AF_ym SU2Group L < 10 / Real.pi ^ 4 ∧
    L.quotientDatum.pi1Order = 1 ∧
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
        latVar L.carrier.wilsonPlaq (twoLoopBetaSchedule SU2Group L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField L.carrier.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos := by
  have hjw := jw2_c_AF_ym_floor_and_su2_sharpness su2IsCompactConnectedSimpleLieGroup
  have hv := rescaled_hv_floor_of_simplyConnected su2IsCompactConnectedSimpleLieGroup rfl
    hℓ β_cross δβ K s₀ hc_uv huv_prop
  exact ⟨hjw.2.2.2.1, hjw.2.2.2.2, hv.1, hv.2⟩

/-- **K4:** Three staked foil exclusions (`F1` Abelian `b₀ = 0` variance collapse at weak coupling,
    zero-packet `latVar = 0`, and dimension-4 anisotropic `O(1)` rotation defect `16 / 25`). -/
theorem k4_three_staked_foil_exclusions
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (c_R C_ab : ℝ) (a_lat β_lat : ℕ → ℝ)
    (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (hβ_top : Tendsto β_lat atTop atTop)
    (B : TimePositiveSchwartz4D)
    (hvar_nn : ∀ᶠ m : ℕ in atTop,
      0 ≤ latVar su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_lat m)
        (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
        B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos)
    (hvar_ab : ∀ᶠ m : ℕ in atTop,
      latVar su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_lat m)
        (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
        B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos ≤
        C_ab * (a_lat m) ^ 8 / (β_lat m) ^ 2) :
    let L := su2IsCompactConnectedSimpleLieGroup
    let hf_bdd : ∀ v : Spacetime4, (0 : SchwartzMap Spacetime4 ℂ) v ≠ 0 →
      euclidNormSq4 v ≤ 1 ^ 2 := fun _ h ↦ (h rfl).elim
    let hf_pos : ∀ v : Spacetime4, (0 : SchwartzMap Spacetime4 ℂ) v ≠ 0 → 1 ≤ v 0 :=
      fun _ h ↦ (h rfl).elim
    (¬ ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale c_R a_lat m) ^ 2 *
        latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (plaqCubeCellField L.carrier.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos) ∧
    (¬ ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale c_R a_lat m) ^ 2 *
        latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (plaqCubeCellField L.carrier.wilsonPlaq) 1 one_pos 1 one_pos 0 hf_bdd hf_pos) ∧
    singlePlaneCurvSq01 (elemPlane2Form 0 1) -
      singlePlaneCurvSq01 (actOrthog2Form rot02Orthogonal35 (elemPlane2Form 0 1)) = 16 / 25 :=
  ⟨(abelian_b0_zero_variance_collapse_at_weak_coupling
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq N_lat c_R C_ab a_lat β_lat
      ha_pos hβ_top B hvar_nn hvar_ab).2,
   (zero_packet_rescaled_latVar_eq_zero_refutes_floor
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq N_lat c_R a_lat β_lat).2,
   dim4_anisotropic_curvSq_and_taxicab_o1_defect_foil.2.2.1⟩

end Aperanton.Probes.UVPropagatorAndAnisotropySymanzik4D
