/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NormalFormPinchedBandAndAffineSlopeS24D

/-!
# Forged Negative Control for `NormalFormPinchedBandAndAffineSlopeS24D`

Instantiates `foil_5d_geometric_rate_schedule_bounded` (`¬ Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop
atTop`) first, then claims the strictly false divergence `Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop
atTop`. Rejected with a `Type mismatch` at the claim (`LEAN_RC=1`).
-/

set_option autoImplicit false

open Filter
open Aperanton.NormalFormPinchedBandAndAffineSlopeS24D

namespace Aperanton.NormalFormPinchedBandAndAffineSlopeS2Forged1

theorem forged_5d_geometric_rate_diverges :
    Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop atTop := by
  have htrue : ¬ Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop atTop :=
    (foil_5d_geometric_rate_schedule_bounded (βs := fun _ ↦ 1)
      (γs := fun j ↦ (1 : ℝ) * (32 : ℝ) ^ j) zero_lt_one
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)).2
  exact htrue

end Aperanton.NormalFormPinchedBandAndAffineSlopeS2Forged1
