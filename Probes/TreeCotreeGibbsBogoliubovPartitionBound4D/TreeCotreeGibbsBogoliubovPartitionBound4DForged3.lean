import Aperanton.TreeCotreeGibbsBogoliubovPartitionBound4D

set_option autoImplicit false

open Finset
open Aperanton.TreeCotreeGibbsBogoliubovPartitionBound4D

namespace Aperanton.Probes.TreeCotreeGibbsBogoliubovPartitionBound4D

/-- **Forged3:** Weakens `0 < z_6β` to `0 ≤ z_6β` in `cotree_vmf_six_beta_exact_cancellation`.
    Must be rejected. -/
theorem forged3_zero_z6beta
    (P : Finset (Fin 2)) (k_p : Fin 2 → ℕ) (n_cot : ℕ)
    (hdeg : ∑ p ∈ P, k_p p ≤ 6 * n_cot)
    {β u z_6β : ℝ} (hβ : 0 ≤ β) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hz_weak : 0 ≤ z_6β) :
    (n_cot : ℝ) * (6 * β - Real.log z_6β) =
      -(n_cot : ℝ) * Real.log (Real.exp (-(6 * β)) * z_6β) :=
  (cotree_vmf_six_beta_exact_cancellation P k_p n_cot hdeg
    (β := β) (u := u) (z_6β := z_6β) hβ hu0 hu1 hz_weak).2

end Aperanton.Probes.TreeCotreeGibbsBogoliubovPartitionBound4D
