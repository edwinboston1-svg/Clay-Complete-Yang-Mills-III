import Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D

set_option autoImplicit false

namespace Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4DForged3

open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D

-- Forged3: Drops normalization `∑ w0 = 1` (passes `0 ≤ ∑ w0`) in `holley_stroock_poincare_fin`.
theorem forged3 {w0 R f dirSq : Fin 2 → ℝ} (hw0_nn : ∀ i, 0 ≤ w0 i)
    (hw0_bad : 0 ≤ ∑ i : Fin 2, w0 i)
    (hdir_nn : ∀ i, 0 ≤ dirSq i)
    (hR_bdd : ∀ i, (0 : ℝ) ≤ R i ∧ R i ≤ 1)
    (hpoinc0 : (1 : ℝ) * ∑ i : Fin 2, w0 i * (f i - ∑ j : Fin 2, w0 j * f j) ^ 2 ≤
      ∑ i : Fin 2, w0 i * dirSq i) :
    0 < ∑ i : Fin 2, w0 i * Real.exp (-R i) :=
  (@holley_stroock_poincare_fin (Fin 2) _ w0 R f dirSq 1 0 1
    hw0_nn hw0_bad zero_le_one hdir_nn hR_bdd hpoinc0).1

end Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4DForged3
