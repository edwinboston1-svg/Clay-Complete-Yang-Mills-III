/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WeibullJointMGFAndCrossoverLipschitz4D

set_option autoImplicit false

namespace Aperanton.Probes.WeibullJointMGFAndCrossoverLipschitz4D

open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D

/-- Forged probe 3 (`WJMC3` control): weakens `0 < E_Q` to `0 ≤ E_Q` in
    `stein_bel_cauchySchwarz_stiffness_upper`. Must fail with 1 error and `0 ?m`. -/
theorem forged3_weakens_E_Q_pos_to_nonneg
    {κ E_U Var_J E_num E_Q : ℝ}
    (hbel : κ ≤ E_U - Var_J) (hQ_weak : 0 ≤ E_Q) (hcs : E_num ^ 2 ≤ Var_J * E_Q) :
    κ ≤ E_U - E_num ^ 2 / E_Q :=
  stein_bel_cauchySchwarz_stiffness_upper (κ := κ) (E_U := E_U) (Var_J := Var_J)
    (E_num := E_num) (E_Q := E_Q) hbel hQ_weak hcs

end Aperanton.Probes.WeibullJointMGFAndCrossoverLipschitz4D
