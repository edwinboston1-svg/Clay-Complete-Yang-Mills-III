/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D

set_option autoImplicit false

namespace Aperanton.UVCurvedDuhamelCollarAndContinuumAF4DForged1

open Filter Topology Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D

/-- Forged1 (lattice-measure control): weakens good-event collar dipole/quadrupole covariance decay
    `(((R + j.1 : ℕ) : ℝ) + 2) ^ 7` to `(((R + j.1 : ℕ) : ℝ) + 2) ^ 6` (`hcov_bad`, losing
    surface-area `r³ * r⁻⁷ = r⁻⁴`) on `SU2Group` in
    `faithful_hann_and_hoffB_of_goodEvent_collar_cov_decay`. Must fail with `LEAN_RC=1` and `0`
    `?m`. -/
theorem forged_su2_collar_cov_sixth_power
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    (G_good : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide 1 id m)) → SU2Group))
    (hG_meas : ∀ (m R : ℕ), MeasurableSet (G_good m R))
    (hcov_bad : ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide 1 id m
      ∀ R : ℕ, 1 ≤ R →
        (R : ℝ) * twoLoopSpacing 1 1 m ≤ (1 : ℝ) / 16 →
        ∀ (W₀ W₁ : Link4D (cube4 M_m) → SU2Group),
          W₀ ∈ G_good m R → W₁ ∈ G_good m R →
          ∀ (j : Fin R) (p : Plaquette4D (cube4 M_m)),
            p ∈ collarBoundaryPlaqs M_m (R + j.1) 0 →
            ∀ t ∈ Set.Icc (0 : ℝ) 1,
              |duhamelSinglePlaqCollarCov SU2Group F_sc.wilsonPlaq 1 M_m (R + j.1) 0
                (plaqCubeCellField F_sc.wilsonPlaq 0) W₀ W₁ p t| ≤
                (1 : ℝ) * F_sc.c_R / (((R + j.1 : ℕ) : ℝ) + 2) ^ 6)
    (hlf_good : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing 1 1 m ≤ (1 : ℝ) / 16 →
      ymExpect4D SU2Group F_sc.wilsonPlaq 1 (cube4 (twoLoopTorusSide 1 id m))
        (Set.indicator (G_good m R)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        (1 : ℝ) * Real.exp (-(kappaBanachUV * (R : ℝ)))) :
    1 ≤ max (768 * (1 : ℝ) + 48 * (1 : ℝ) / (F_sc.c_R * kappaBanachUV ^ 4)) 1 := by
  have hf := faithful_hann_and_hoffB_of_goodEvent_collar_cov_decay F_sc (ℓ_conf := 1) (C_dip := 1)
    (C_lf := 1) (δ_uv := 1) one_pos zero_le_one zero_le_one one_pos le_rfl (M₀ := 1) (K := id)
    tendsto_id (fun _ ↦ 1) G_good hG_meas
  have hf1 := fun h ↦ (hf h hlf_good).1
  exact hf1 hcov_bad

end Aperanton.UVCurvedDuhamelCollarAndContinuumAF4DForged1
