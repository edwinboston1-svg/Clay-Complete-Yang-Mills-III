/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedShellSubGaussianAndHoffBMaster4D

/-!
# Forged Control 4 (`ymExpect4D SU2Group` Control Weakening `1 ≤ C₀` to `0 ≤ C₀` in `CSHM5`)

Must FAIL with a single Lean type error on bare 4D Wilson `ymExpect4D SU2Group`.
-/

set_option autoImplicit false

namespace Aperanton.CurvedShellSubGaussianAndHoffBMaster4DForged4

open Filter Set Topology
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ClayMillenniumSpec4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CurvedShellSubGaussianAndHoffBMaster4D

private lemma forged4_su2_weak_C0_nonneg
    {C₀ : ℝ} (hC₀_weak : 0 ≤ C₀) (β_lat : ℕ → ℝ)
    (hsplit_uv :
      let r_UV := ((1 : ℝ) / (4 : ℕ)) / (2 : ℝ) ^ 2
      ∀ (k : ℕ), 2 ≤ k → ∀ {δ_uv : ℝ}, 0 < δ_uv → δ_uv ≤ r_UV →
        ∃ C_span : ℝ,
          ∀ᶠ m : ℕ in atTop,
            ∀ σ : Fin k → Site4D (cube4 (twoLoopTorusSide 4 (fun n ↦ n + 1) m)),
              (∀ i j : Fin k, i ≠ j →
                ∀ z : Site4D (cube4 (twoLoopTorusSide 4 (fun n ↦ n + 1) m)),
                  SiteNear4D (cube4 (twoLoopTorusSide 4 (fun n ↦ n + 1) m)) 1 (σ i) z →
                  ¬ SiteNear4D (cube4 (twoLoopTorusSide 4 (fun n ↦ n + 1) m)) 1 (σ j) z) →
              (∀ i j : Fin k, i ≠ j →
                δ_uv / 3 ≤ twoLoopSpacing 1 4 m *
                  (torusInfDist (twoLoopTorusSide 4 (fun n ↦ n + 1) m) (σ i) (σ j) : ℝ)) →
              |ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
                  (β_lat m) (cube4 (twoLoopTorusSide 4 (fun n ↦ n + 1) m))
                  (fun U ↦ ∏ i : Fin k,
                    centred su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_lat m)
                      (cube4 (twoLoopTorusSide 4 (fun n ↦ n + 1) m))
                      (plaqCubeCellField su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)
                      (σ i) U)| ≤
                (killingRatio su2IsCompactConnectedSimpleLieGroup) ^ k * C₀ ^ k *
                  (Nat.factorial k : ℝ) ^ 2 *
                  (twoLoopSpacing 1 4 m) ^ (4 * k) * δ_uv ^ (-(4 * (k : ℤ))) +
                  C_span * Real.exp (-(kappaBanachUV * δ_uv / twoLoopSpacing 1 4 m))) :
    1 ≤ C₀ * (max 1 (((1 : ℝ) / (4 : ℕ)) / (2 : ℝ) ^ 2)⁻¹) ^ 4 := by
  have hk_ir : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop := tendsto_add_atTop_nat 1
  exact (curved_uvCapped_hoffB_twoLoopSchedule_master su2IsCompactConnectedSimpleLieGroup
    (ℓ_conf := 1) (C₀ := C₀) one_pos hC₀_weak (M₀ := 4) 2 hk_ir β_lat hsplit_uv).2.1

end Aperanton.CurvedShellSubGaussianAndHoffBMaster4DForged4
