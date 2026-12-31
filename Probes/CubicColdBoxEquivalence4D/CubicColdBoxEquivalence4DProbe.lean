/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CubicColdBoxEquivalence4D

/-!
# Positive Probe for `Aperanton.CubicColdBoxEquivalence4D`

Exercises `K1`–`K4` (`CCE1`–`CCE4`) symbolically across general `(G, R)` and concretely on `SU(2)`.
-/

set_option autoImplicit false

namespace Aperanton.CubicColdBoxEquivalence4DProbe

open SwapDefectSpine (Box bump boxDefect SymBox box4 B_sharp)
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D

/-- Test box function `gExp s = 2 ^ s 0 + 2 ^ s 1 + 2 ^ s 2 + 2 ^ s 3` for `K1`. -/
noncomputable def gExp (s : Box 4) : ℝ :=
  (2 : ℝ) ^ s 0 + (2 : ℝ) ^ s 1 + (2 : ℝ) ^ s 2 + (2 : ℝ) ^ s 3

/-- `K1`: Shifted staircase identity (`8 D^0(1,1,1,1) + 4 D^1(2,1,1,1) + 2 D^2(2,2,1,1) +
    D^3(2,2,2,1) = 112` on `gExp` via `shifted_cubic_eq_sum_boxDefect`) and abstract `140 * A ^ 2`
    quadratic contraction (`CCE1`). -/
theorem k1_shifted_staircase_and_abstract_bound
    (g : Box 4 → ℝ) (hsym : SymBox g)
    (hpos : ∀ (i : Fin 4) (s : Box 4), 0 ≤ boxDefect g i s)
    (hdoub : ∀ (i : Fin 4) (s : Box 4), boxDefect g i s ≤ Real.log 2 →
      boxDefect g i (bump s i 1) ≤ B_sharp (boxDefect g i s))
    (hA : boxDefect g 3 (box4 1 1 1 0) ≤ 1 / 80) :
    8 * boxDefect gExp 0 (box4 1 1 1 1) + 4 * boxDefect gExp 1 (box4 2 1 1 1) +
      2 * boxDefect gExp 2 (box4 2 2 1 1) + boxDefect gExp 3 (box4 2 2 2 1) = 112 ∧
    16 * g (box4 1 1 1 1) - g (box4 2 2 2 2) ≤
      140 * (boxDefect g 3 (box4 1 1 1 0)) ^ 2 :=
  ⟨by rw [← shifted_cubic_eq_sum_boxDefect gExp]; norm_num [gExp, box4],
    shifted_cubic_le_140_sq g hsym hpos hdoub hA⟩

/-- `K2`: Wilson `cubicDefect` quadratic contraction in both `swapDefect4D` and `cubicDefect`
    (`CCE2`). -/
theorem k2_cubic_quadratic_step_su2
    {β : ℝ} (hβ : 0 ≤ β) {M : ℕ} (hM : 0 < M)
    (hcub : cubicDefect SU2Group su2FundRep β M ≤ 1 / 80) :
    cubicDefect SU2Group su2FundRep β (2 * M) ≤
      140 * (cubicDefect SU2Group su2FundRep β M) ^ 2 :=
  cubicDefect_two_mul_le_140_sq SU2Group su2FundRep hβ hM hcub

/-- `K3`: Three-doubling cold transfer (`swapDefect4D ≤ 1 / 80 → cubicDefect (8 * N) ≤ 1 / 120`,
    certifying Reading Log Section 36.2, `CCE3`). -/
theorem k3_three_doublings_cold_transfer_su2
    {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (hbar : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β N ≤ 1 / 80) :
    cubicDefect SU2Group su2FundRep β (8 * N) ≤ 1 / 120 ∧
    cubicDefect SU2Group su2FundRep β (8 * N) ≤ 1 / 80 :=
  cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar SU2Group su2FundRep hβ hN hbar

/-- `K4`: Exact two-sided equivalence between `UnboundedCold (cubicDefect G R)` and
    `UnboundedCold (swapDefect4D G (charPlaq G R))` on `SU(2)` (`CCE4`). -/
theorem k4_unboundedCold_cubic_iff_su2 :
    UnboundedCold (cubicDefect SU2Group su2FundRep) ↔
      UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
  unboundedCold_cubicDefect_iff_swapDefect4D SU2Group su2FundRep

end Aperanton.CubicColdBoxEquivalence4DProbe
