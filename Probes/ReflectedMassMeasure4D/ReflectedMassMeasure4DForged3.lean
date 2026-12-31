import Aperanton.ReflectedMassMeasure4D

set_option autoImplicit false

open Finset
open Aperanton.ReflectedMassMeasure4D

namespace Aperanton.Probes.ReflectedMassMeasure4D

/-- **Forged3 (the diagonal alone).** S1 with `0 ≤ h (2 i)` for `i ≤ J` in place of the Hankel
form.  The statement is false: `diagonal_not_enough` gives the sequence `1, 2, 1, 0, 1`, whose
even entries are positive and which has no representation on the window.  Must be rejected. -/
theorem forged3_diagonal_only (h : ℕ → ℝ) (J : ℕ) (hd : ∀ i : ℕ, i ≤ J → 0 ≤ h (2 * i)) :
    ∃ (m : ℕ) (pts w : Fin m → ℝ), (∀ a, 0 ≤ w a) ∧
      ∀ k : ℕ, k + 1 ≤ 2 * J → h k = ∑ a, w a * pts a ^ k :=
  atoms_of_hankel h J hd

end Aperanton.Probes.ReflectedMassMeasure4D
