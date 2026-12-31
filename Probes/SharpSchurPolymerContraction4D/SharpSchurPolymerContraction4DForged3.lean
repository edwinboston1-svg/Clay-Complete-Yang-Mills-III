/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SharpSchurPolymerContraction4D

/-!
# Negative Forgery 3 for `Aperanton.SharpSchurPolymerContraction4D`

Refuses claiming `1 / 4` contraction from `sharpNonTree_reblock_banach_half_contract` (`1 / 2`).
-/

set_option autoImplicit false

namespace Aperanton.SharpSchurPolymerContraction4DForged3

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.SharpSchurPolymerContraction4D

local instance instNeZeroBoxFullSSPCForged3 (L_c : ℕ) [NeZero L_c] :
    ∀ μ : Fin 4, NeZero (boxFull4D L_c μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L_c)⟩

theorem forged3_quarter_instead_of_half
    (L_c : ℕ) [NeZero L_c]
    (K_old : Finset (Site4D (boxFull4D (2 * L_c))) → ℝ) :
    polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2) (torusSpan4D (boxFull4D L_c))
        (reblockPolymerActivity (boxFull4D_double_eq L_c) sharpReblockPatchRadius K_old) ≤
      (1 / 4 : ℝ) * polymerBanachNorm (sharpNonTreeCTRate aBlockUV / 2)
        (torusSpan4D (boxFull4D (2 * L_c))) K_old :=
  (sharpNonTree_reblock_banach_half_contract (boxFull4D_double_eq L_c) K_old).2.1

end Aperanton.SharpSchurPolymerContraction4DForged3
