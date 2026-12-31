/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D

/-!
# Forged Control 2 (`IdentityCoverShellCovWardLimitAndOPEDefectDischarge4DForged2`)

Relaxes `0 < m_CT` to `0 ≤ m_CT` in `exp_neg_mul_le_combesThomasToPolyConst_div_pow`. Must fail to
compile (`LEAN_RC=1`, `errors=1`, `warnings=0`, `mvars=0`); refuted by `k5b_forged2_countermodel`
in `Probe.lean`.

## What this file does not prove

- Intentionally forged control; must fail compilation.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4DForged2

open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D

theorem forged_exp_neg_mul_with_zero_mass
    (p_uv : ℕ) (C_CT : ℝ) {m_CT d : ℝ} (hm_nn : 0 ≤ m_CT) (hd : 0 < d) :
    C_CT * Real.exp (-(m_CT * d)) ≤
      combesThomasToPolyConst C_CT m_CT p_uv / d ^ (p_uv + 3) :=
  exp_neg_mul_le_combesThomasToPolyConst_div_pow p_uv C_CT (m_CT := m_CT) (d := d) hm_nn hd

end Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4DForged2
