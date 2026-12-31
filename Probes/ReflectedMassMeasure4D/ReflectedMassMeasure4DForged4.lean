import Aperanton.ReflectedMassMeasure4D

set_option autoImplicit false

open Finset
open Aperanton.ReflectedMassMeasure4D

namespace Aperanton.Probes.ReflectedMassMeasure4D

/-- **Forged4 (the level zero).** S3 with `0 ≤ t` in place of `0 < t`.  The statement is
false: `weight_bound_needs_pos` (one point `1` of weight `1`, `t = 0`, `k = 1`: the bound
would read `1 ≤ 1 / 0`, and `1 / 0 = 0` here).  Must be rejected. -/
theorem forged4_zero_level {m : ℕ} (pts w : Fin m → ℝ) (hw : ∀ a, 0 ≤ w a) {t : ℝ}
    (ht : 0 ≤ t) (k : ℕ) :
    ∑ a ∈ univ.filter (fun a ↦ t ≤ |pts a|), w a
      ≤ (∑ a, w a * pts a ^ (2 * k)) / t ^ (2 * k) :=
  weight_le_moment_div pts w hw ht k

end Aperanton.Probes.ReflectedMassMeasure4D
