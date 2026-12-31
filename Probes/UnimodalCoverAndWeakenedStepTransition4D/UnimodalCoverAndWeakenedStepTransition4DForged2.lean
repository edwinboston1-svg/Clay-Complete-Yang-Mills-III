/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UnimodalCoverAndWeakenedStepTransition4D

/-!
# Forged Control 2 for `Aperanton.UnimodalCoverAndWeakenedStepTransition4D`

Weakens `(hγ_pos : 0 < γ_aniso)` to `(hγ_bad : 0 ≤ γ_aniso)` in
`hybrid_additive_logAnisotropy_gronwall_bound` (testing that vanishing anomalous dimension
`γ_aniso = 0` cannot drive logarithmic rotational restoration). Must fail with `LEAN_RC=1` and a
single `Application type mismatch` error with zero `?m` metavariables.
-/

set_option autoImplicit false

namespace Aperanton.Probes.UnimodalCoverAndWeakenedStepTransition4D

open Filter Topology Finset
open Aperanton.UnimodalCoverAndWeakenedStepTransition4D

theorem forged2_zero_anomalous_dim_in_hybrid_gronwall
    {γ_aniso c_hi β_floor : ℝ}
    (hγ_bad : 0 ≤ γ_aniso) (hc_hi : 0 < c_hi) (hβ_fl : 0 < β_floor)
    (hγ_lt : γ_aniso < β_floor) :
    let κ_eff : ℝ := γ_aniso / (c_hi * (1 + c_hi / β_floor))
    0 < κ_eff ∧
    (∀ (m : ℕ) (β u r : ℕ → ℝ),
      (∀ k ≤ m, β_floor ≤ β k) →
      (∀ k < m, β k - β (k + 1) ≤ c_hi) →
      (∀ k ≤ m, 0 ≤ u k) →
      (∀ k < m, u (k + 1) ≤ (1 - γ_aniso / β k) * Real.exp (r k) * u k) →
      u m ≤ Real.exp (∑ k ∈ Finset.range m, r k) * (β m / β 0) ^ κ_eff * u 0) ∧
    (∀ {β_exit β_target c_lo R_tot u_init : ℝ},
      0 < β_exit → 0 ≤ β_target → 0 < c_lo →
      Tendsto
        (fun m : ℕ ↦
          Real.exp R_tot * (β_target / (β_exit + c_lo * (m : ℝ) * Real.log 2)) ^ κ_eff * u_init)
        atTop (nhds 0)) :=
  hybrid_additive_logAnisotropy_gronwall_bound
    (γ_aniso := γ_aniso) (c_hi := c_hi) (β_floor := β_floor)
    hγ_bad hc_hi hβ_fl hγ_lt

end Aperanton.Probes.UnimodalCoverAndWeakenedStepTransition4D
