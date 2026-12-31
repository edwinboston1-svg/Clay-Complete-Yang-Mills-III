/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D

/-!
# Forged Control 2 (`UNCS2`): Commuting `U(1)` Cartan Tangent Pair Claiming `K_M = 1` vs `0`

Must fail to typecheck (`LEAN_RC=1`, `0` `?m`): claims a commuting Cartan (`i σ₃`) tangent pair on
`SU2Group` over `cube4 2` has O'Neill curvature form `1` instead of `0`.
-/

set_option autoImplicit false

namespace UVNonAbelianCumulantSeparationAndLogWeld4DForged2

open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVNonAbelianCumulantSeparationAndLogWeld4D

noncomputable section

theorem forged_abelian_cartan_oneill_curv_eq_one
    (X Y : Link4D (cube4 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (hcomm : ∀ e : Link4D (cube4 2), matCommC (X e) (Y e) = 0)
    (ζ : Site4D (cube4 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    oneillCurvForm4D (oneillVertBracket4D X Y) ζ = 1 :=
  oneillCurvForm4D_eq_zero_of_comm X Y hcomm ζ

end

end UVNonAbelianCumulantSeparationAndLogWeld4DForged2
