/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D

/-!
# Forged Control 3 (`IdentityCoverLatticeWardAnomalyAndShortDistDischarge4DForged3`)

Relaxes `‖symMidpointPairExpect ... (-z) - symMidpointPairExpect ... z‖ ≤ |ε_par|` to `0 ≤ |ε_par|`
in `symMidpoint_diag_exact_even_and_oddTaylor_ope_bound`. Must fail to compile (`LEAN_RC=1`,
`errors=1`, `warnings=0`, `mvars=0`); refuted by `p5c_forged3_countermodel` in `Probe.lean`.

## What this file does not prove

- Intentionally forged control; must fail compilation.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4DForged3

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D

theorem forged_oddTaylor_drop_without_midpoint_parity
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M r_pair K_ord : ℕ} [NeZero M]
    (E_ope : OPERemainderExponent4D) (x₀ z u_L u_R : Spacetime4) (a_sp ρ : ℝ)
    (hz_pos : 0 < euclidNorm4 z) (hz_le1 : euclidNorm4 z ≤ 1)
    (hρ_cap : ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9))
    (φ_a φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (c_id : ℂ) (c_ope : Fin K_ord → ℂ)
    (φ_ope : Fin K_ord → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (S_jet : Finset (Fin 4 → ℕ)) (c_jet : (Fin 4 → ℕ) → ℂ)
    (W : Link4D (cube4 M) → G)
    (C_tay C_wmatch C_lip ε_tay ε_par ε_wmatch ε_lip : ℝ)
    (hpar_bad : 0 ≤ |ε_par|)
    (htay_pos : ‖symMidpointPairExpect G s β M r_pair x₀ a_sp φ_a φ_b W z -
        ∑ α ∈ S_jet, c_jet α * (monom4D α z : ℂ)‖ ≤
      max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay|)
    (htay_neg : ‖symMidpointPairExpect G s β M r_pair x₀ a_sp φ_a φ_b W (-z) -
        ∑ α ∈ S_jet, c_jet α * (monom4D α (-z) : ℂ)‖ ≤
      max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay|)
    (hwmatch : ‖(∑ α ∈ S_jet.filter (fun α ↦ deg4D α % 2 = 0), c_jet α * (monom4D α z : ℂ)) -
        (c_id + ∑ k : Fin K_ord, c_ope k *
          ((ballCondExpect G s β M r_pair
            (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
            (φ_ope k (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))) W : ℝ) : ℂ))‖ ≤
      max 0 C_wmatch * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_wmatch|)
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
      (max 0 C_tay + max 0 C_wmatch + max 0 C_lip) *
        (euclidNorm4 z) ^ (E_ope.M K_ord) +
      (|ε_tay| + |ε_par| + |ε_wmatch| + |ε_lip|) := by
  have h2 := (symMidpoint_diag_exact_even_and_oddTaylor_ope_bound G s β
    (M := M) (r_pair := r_pair) (K_ord := K_ord)).2
  exact @h2 E_ope x₀ z u_L u_R a_sp ρ hz_pos hz_le1 hρ_cap φ_a φ_b c_id c_ope φ_ope
    S_jet c_jet W C_tay C_wmatch C_lip ε_tay ε_par ε_wmatch ε_lip
    hpar_bad htay_pos htay_neg hwmatch hlip

end Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4DForged3
