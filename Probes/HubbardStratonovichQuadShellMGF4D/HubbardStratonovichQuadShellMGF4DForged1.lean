/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HubbardStratonovichQuadShellMGF4D

/-!
# Forged Control 1: Pole Guard `4 * a * σ ^ 2 < 1` Bent to `4 * a * σ ^ 2 ≤ 2` in `HSQM1b`

Countermodel: on `(ℝ, Measure.dirac 0)` with `K_sf = Set.univ`, `Z ≡ 0`, `σ = 1`, `a = 1 / 4`
(`4 * a * σ^2 = 1`), LHS is `1` whereas `1 / Real.sqrt (1 - 1) = 1 / 0 = 0 < 1`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.HubbardStratonovichQuadShellMGF4DForged1

open MeasureTheory Set
open Aperanton.HubbardStratonovichQuadShellMGF4D

theorem forged1_pole_bent {a : ℝ} (ha : 0 ≤ a) (hpole_bad : 4 * a * (1 : ℝ) ^ 2 ≤ 2)
    (hsubg : ∀ s : ℝ,
      ∫ _x : ℝ, (Set.univ : Set ℝ).indicator (fun _ ↦ Real.exp (s * (0 : ℝ))) _x
          ∂(Measure.dirac (0 : ℝ)) ≤
        Real.exp ((1 : ℝ) ^ 2 * s ^ 2)) :
    ∫ _x : ℝ, (Set.univ : Set ℝ).indicator (fun _ ↦ Real.exp (a * (0 : ℝ) ^ 2)) _x
        ∂(Measure.dirac (0 : ℝ)) ≤
      1 / Real.sqrt (1 - 4 * a * (1 : ℝ) ^ 2) :=
  indicator_subgaussian_sq_mgf_le (Measure.dirac (0 : ℝ)) MeasurableSet.univ
    (Z := fun _ : ℝ ↦ (0 : ℝ)) measurable_const
    (B_Z := 1) (fun _ _ ↦ le_trans (le_of_eq abs_zero) zero_le_one) hsubg ha hpole_bad

end Aperanton.HubbardStratonovichQuadShellMGF4DForged1
