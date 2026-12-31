/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D

/-!
# Forged Control 4: Cold Bar `swapDefect4D ≤ 1 / 80` Bent to `≤ 1` in `BACV3a`

Countermodel: in a symmetry-broken coexistence phase (`swapDefect4D ≤ 1`), a global order parameter
has `O(1)` extensive box-average variance independent of `Q.card`, violating `O(1 / Q.card)`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4DForged4

open Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4D

theorem forged_hot_boxAveraged_var_inv_card
    (R : ContUnitaryRep SU2Group 2) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold_bent : swapDefect4D SU2Group (charPlaq SU2Group R) β N₀ ≤ 1)
    (k : ℕ) (hk : 1 ≤ k) (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) (hM4 : 4 ≤ M)
    {Q : Finset (Site4D (cube4 (2 * M)))} (hQ : Q.Nonempty) :
    ymExpect4D SU2Group (charPlaq SU2Group R) β (cube4 (2 * M))
        (fun U ↦ (boxAveragedCubeField (charPlaq SU2Group R) Q U -
          fieldMean (charPlaq SU2Group R) β (cube4 (2 * M))
            (plaqCubeCellField (charPlaq SU2Group R))) ^ 2) ≤
      (8192 + ((3 * (2 : ℝ) + 2) / 2) ^ 2 *
        (64000000 * (N₀ : ℝ) ^ 4 +
          4 * ((2 * M : ℕ) : ℝ) ^ 4 * (17 / 20 : ℝ) ^ (2 ^ (k - 1)))) / (Q.card : ℝ) :=
  @cold_boxAveragedCubeField_var_le_inv_card SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β hβ N₀ hN₀ hcold_bent k hk M inferInstance hM hM4 Q hQ

end Aperanton.BoxAveragedCubeVarianceAndColdTopHoffB4DForged4
