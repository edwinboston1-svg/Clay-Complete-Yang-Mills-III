/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.L3KLineWickSunsetSplitAndPolymerBanachClosure4D

set_option autoImplicit false

namespace Aperanton.Probes.L3KLineWickSunsetSplitAndPolymerBanachClosure4D

open Aperanton
open Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.L3KLineWickSunsetSplitAndPolymerBanachClosure4D

/-- Forged probe 1 (lattice-measure control on `linkHaar4D (SUNGroup 3) N`): weakens `0 < ε`
    to `0 ≤ ε` in `l3_couplingFree_largeField_excision_beats_81_combinatorics_4D`.
    Must fail with 1 error and `0 ?m`. -/
theorem forged1_weakens_eps_pos_su3
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {ε C_comb β : ℝ} (hε_bad : 0 ≤ ε) (hC : 0 < C_comb)
    (hβ : (Real.log (486 * Real.exp 225) + Real.log (9 * C_comb)) / ε ≤ β) :
    l3CouplingFreeLargeFieldDefect (Real.exp 225) ε β ≤ 1 / (9 * C_comb) ∧
    linkHaar4D (SUNGroup 3) N Set.univ = 1 :=
  ⟨(l3_couplingFree_largeField_excision_beats_81_combinatorics_4D
     (Real.exp_pos 225) hε_bad hC hβ).2.2,
   linkHaar4D_univ (SUNGroup 3) N⟩

end Aperanton.Probes.L3KLineWickSunsetSplitAndPolymerBanachClosure4D
