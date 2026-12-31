import Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D

set_option autoImplicit false

open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D

namespace Aperanton.Probes.GradedKoteckyPreissDobrushinAndScopedExit4D

/-- **Forged2:** Weakens `ρ < 1` to `ρ ≤ 1` in `sum_succ_pow_mul_geom_le`. Must be rejected. -/
theorem forged2_rho_le_one (m K : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1_weak : ρ ≤ 1) :
    ∑ k ∈ Finset.Icc 1 K, ((k + 1 : ℕ) : ℝ) ^ m * ρ ^ k ≤
      (2 : ℝ) ^ m * (Nat.factorial m : ℝ) * ρ / (1 - ρ) ^ (m + 1) :=
  sum_succ_pow_mul_geom_le m K hρ0 hρ1_weak

end Aperanton.Probes.GradedKoteckyPreissDobrushinAndScopedExit4D
