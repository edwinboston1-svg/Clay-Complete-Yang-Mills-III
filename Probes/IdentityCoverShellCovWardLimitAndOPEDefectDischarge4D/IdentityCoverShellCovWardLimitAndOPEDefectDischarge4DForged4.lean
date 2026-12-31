/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D

/-!
# Forged Control 4 (`IdentityCoverShellCovWardLimitAndOPEDefectDischarge4DForged4`)

Relaxes `euclidNorm4 z ≤ 1` to `0 ≤ euclidNorm4 z` in `gball_ope_defect_of_symMidpoint_and_cellLip`.
Must fail to compile (`LEAN_RC=1`, `errors=1`, `warnings=0`, `mvars=0`); refuted by
`k5d_forged4_countermodel` in `Probe.lean`.

## What this file does not prove

- Intentionally forged control; must fail compilation.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4DForged4

open Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D

theorem forged_gball_ope_defect_without_unit_ball
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M r_pair K_ord : ℕ} [NeZero M]
    (E_ope : OPERemainderExponent4D)
    (x₀ z u_L u_R : Spacetime4) {a_sp ρ : ℝ}
    (hz_pos : 0 < euclidNorm4 z) (hz_nn : 0 ≤ euclidNorm4 z)
    (hρ_cap : ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9))
    (φ_a φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (c_id : ℂ) (c_ope : Fin K_ord → ℂ)
    (φ_ope : Fin K_ord → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (W : Link4D (cube4 M) → G)
    (C_mid C_lip ε_mid ε_lip : ℝ)
    (hmid : ‖mcboBallCondOPEDefect G s β M r_pair
        (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
        φ_a (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋))
        φ_b (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋))
        c_id K_ord c_ope φ_ope
        (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋)) W‖ ≤
      max 0 C_mid * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_mid|)
    (hlip : ‖mcboBallCondOPEDefect G s β M r_pair
          (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
          φ_a (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋))
          φ_b (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋))
          c_id K_ord c_ope φ_ope
          (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋)) W -
        mcboBallCondOPEDefect G s β M r_pair
          (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
          φ_a (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋))
          φ_b (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋))
          c_id K_ord c_ope φ_ope
          (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋)) W‖ ≤
      max 0 C_lip * (ρ / (euclidNorm4 z) ^ 9) + |ε_lip|) :
    ‖mcboBallCondOPEDefect G s β M r_pair
        (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
        φ_a (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋))
        φ_b (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋))
        c_id K_ord c_ope φ_ope
        (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋)) W‖ ≤
      (max 0 C_mid + max 0 C_lip) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
        (|ε_mid| + |ε_lip|) :=
  gball_ope_defect_of_symMidpoint_and_cellLip G s β
    (M := M) (r_pair := r_pair) (K_ord := K_ord) E_ope x₀ z u_L u_R
    (a_sp := a_sp) (ρ := ρ) hz_pos hz_nn hρ_cap φ_a φ_b c_id c_ope φ_ope W
    C_mid C_lip ε_mid ε_lip hmid hlip

end Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4DForged4
