/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DyadicL2CurvedRGInvariantAndHafnian4D

set_option autoImplicit false

namespace Aperanton.Probes.DyadicL2CurvedRGInvariantAndHafnian4D

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.DyadicL2CurvedRGInvariantAndHafnian4D

/-- Forged probe 1 (lattice-measure control on `linkHaar4D SU2Group (cube4 2)`):
    weakens `1 ≤ n` to `0 ≤ n` in `prod_one_add_log_pow_le_factorial_sq` lifted to
    `linkHaar4D SU2Group (cube4 2)`. Must fail with 1 error and `0 ?m`. -/
theorem forged1_weakens_n_ge_1_on_linkHaar4D_su2
    {n : ℕ} (hn_weak : 0 ≤ n) (L : Fin n → ℕ) :
    (∫ _U : Link4D (cube4 2) → SU2Group,
        (∏ i : Fin n, (1 + Real.log (n : ℝ)) ^ (L i))
        ∂linkHaar4D SU2Group (cube4 2)) ≤
      (∏ i : Fin n, (Real.exp 1 * (L i : ℝ) ^ (L i))) *
        (Nat.factorial n : ℝ) ^ 2 := by
  simp only [integral_const, probReal_univ, one_smul]
  exact prod_one_add_log_pow_le_factorial_sq (n := n) hn_weak L

end Aperanton.Probes.DyadicL2CurvedRGInvariantAndHafnian4D
