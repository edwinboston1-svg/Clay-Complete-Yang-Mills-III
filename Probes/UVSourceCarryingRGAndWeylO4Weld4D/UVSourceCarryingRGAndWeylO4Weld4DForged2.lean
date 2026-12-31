/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVSourceCarryingRGAndWeylO4Weld4D

set_option autoImplicit false

namespace Aperanton.UVSourceCarryingRGAndWeylO4Weld4DForged2

open Matrix
open Aperanton.ContinuumO4Restoration4D
open Aperanton.UVSourceCarryingRGAndWeylO4Weld4D

/-- Forged2: drops antisymmetry `Fᵀ = -F` (`hF_symm : Fᵀ = F` instead of `Fᵀ = -F`) in
    `rot01_preserves_weyl_vs_perm_kills_weyl`. Must fail with `LEAN_RC=1` and `0` `?m`. -/
theorem forged_rot01_weyl_on_symmetric_matrix
    (F : Matrix (Fin 4) (Fin 4) ℝ) (hF_bad : Fᵀ = F) :
    weylSplitQuad4D
      (actOrthogMat4D (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) =
      weylSplitQuad4D F := by
  have hf := @rot01_preserves_weyl_vs_perm_kills_weyl.1 (3 / 5) (4 / 5) (by norm_num) F
  have hres := hf hF_bad
  exact hres.1

end Aperanton.UVSourceCarryingRGAndWeylO4Weld4DForged2
