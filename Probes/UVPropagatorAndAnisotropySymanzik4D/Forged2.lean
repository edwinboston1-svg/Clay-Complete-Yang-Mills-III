/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPropagatorAndAnisotropySymanzik4D

/-!
# Forged Probe 2: Cubic `O(a_m^3)` Rotational Rate Refusal (`LEAN_RC=1`)
-/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D

-- Forged2: Demands `O(a_m^3)` instead of Symanzik `O(a_m^2 (1 + |log a_m|)^{p_k})` rotational
-- convergence (must fail typecheck with `LEAN_RC=1`).
theorem forged2_cubic_spacing_rot_bound
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (K : ℕ → ℕ) (β_lat : ℕ → ℝ) (c_R : ℝ)
    {k p_k : ℕ} {C₁ C₂ : ℝ} (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F_s : OffDiagSchwartzSubmodule k)
    (hiso₁ : ∀ᶠ m : ℕ in atTop,
      let L := su2IsCompactConnectedSimpleLieGroup
      let a_m := twoLoopSpacing ℓ_conf M₀ m
      let φ_m := rescaledCubeField L.carrier
        (canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₀) m)
        (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
      ‖latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
          (schwartzO4N k Q F_s.1) -
        o4HaarIsoSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
          (schwartzO4N k Q F_s.1)‖ ≤
        C₁ * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k)
    (hiso₂ : ∀ᶠ m : ℕ in atTop,
      let L := su2IsCompactConnectedSimpleLieGroup
      let a_m := twoLoopSpacing ℓ_conf M₀ m
      let φ_m := rescaledCubeField L.carrier
        (canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₀) m)
        (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
      ‖latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
          F_s.1 -
        o4HaarIsoSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
          F_s.1‖ ≤
        C₂ * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) :
    ∀ᶠ m : ℕ in atTop,
      let L := su2IsCompactConnectedSimpleLieGroup
      let a_m := twoLoopSpacing ℓ_conf M₀ m
      let φ_m := rescaledCubeField L.carrier
        (canonicalCubeScale c_R (twoLoopSpacing ℓ_conf M₀) m)
        (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
      ‖latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
          (schwartzO4N k Q F_s.1) -
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
          F_s.1‖ ≤
        (C₁ + C₂) * a_m ^ 3 * (1 + |Real.log a_m|) ^ p_k :=
  (symanzik_dim6_rotational_defect_bound su2IsCompactConnectedSimpleLieGroup.carrier
    hℓ K β_lat c_R Q F_s hiso₁ hiso₂).1
