import Aperanton.TreeCotreeGibbsBogoliubovPartitionBound4D

set_option autoImplicit false

open Aperanton.TreeCotreeGibbsBogoliubovPartitionBound4D

namespace Aperanton.Probes.TreeCotreeGibbsBogoliubovPartitionBound4D

/-- **Forged2:** weakens `0 ≤ u` to `-2 ≤ u` in `one_sub_pow_le_nat_mul_one_sub`.
    Countermodel: `u = -2`, `k = 5`: `1 - (-2) ^ 5 = 33` and `5 * (1 - (-2)) = 15`.
    Must be rejected.

    (Written on 2026-11-27 in the place of the control found here, which weakened `0 ≤ u` to
    `-1 ≤ u`: the inequality holds for every `u ≥ -1` and every `k`, so that statement was
    true and the control refuted nothing. It had been counted in the landing of commit
    `5a1a634d95`; that text is kept in
    `STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-27/probes_asfound/`.) -/
theorem forged2_u_down_to_minus_two {u : ℝ} (hu0_weak : -2 ≤ u) (hu1 : u ≤ 1) (k : ℕ) :
    1 - u ^ k ≤ (k : ℝ) * (1 - u) :=
  one_sub_pow_le_nat_mul_one_sub (u := u) hu0_weak hu1 k

end Aperanton.Probes.TreeCotreeGibbsBogoliubovPartitionBound4D
