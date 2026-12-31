import Aperanton.ReflectedMassMeasure4D

set_option autoImplicit false

open Finset
open Aperanton.ReflectedMassMeasure4D

namespace Aperanton.Probes.ReflectedMassMeasure4D

/-- **Forged2 (the window).** S1 with `k ≤ 2 J` in place of `k + 1 ≤ 2 J`.  The statement is
false: `window_sharp` gives a sequence with a positive semidefinite Hankel form on `0, 1, 2`
and no representation up to the index `4`.  Must be rejected. -/
theorem forged2_full_window (h : ℕ → ℝ) (J : ℕ)
    (hH : ∀ c : ℕ → ℝ,
      0 ≤ ∑ i ∈ range (J + 1), ∑ j ∈ range (J + 1), c i * c j * h (i + j)) :
    ∃ (m : ℕ) (pts w : Fin m → ℝ), (∀ a, 0 ≤ w a) ∧
      ∀ k : ℕ, k ≤ 2 * J → h k = ∑ a, w a * pts a ^ k :=
  atoms_of_hankel h J hH

end Aperanton.Probes.ReflectedMassMeasure4D
