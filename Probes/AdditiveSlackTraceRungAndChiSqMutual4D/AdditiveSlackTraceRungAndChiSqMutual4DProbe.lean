/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive Probe for `Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D`

Instantiates `TRHC3a` (`unconditional_sideUniform_dyadic_defect_from_zero`) and `TRHC3b`
(`exists_positive_step_accepted_by_affine_rung_refuted_by_zeroSlack_d36`) unconditionally on
`SU(2)` (`SUNGroup 2`) across all dyadic sides `N = 2 ^ m * 8` (`∀ m : ℕ`).

## What this file does not prove

Probe instantiation only; `(UNB)` is not proved and `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.TraceRung Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AdditiveSlackTraceRungAndChiSqMutual4D

/-- Concrete unconditional side-uniform `SU(2)` instantiation of `TRHC3a` across all `m : ℕ` at the
    strictly positive coupling `β' = 1 / 1000 > 0`. -/
theorem probe_su2_sideUniform_positive_step (m : ℕ) :
    swapDefect4D (SUNGroup 2) (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq
      (1 / 1000) (2 * (2 ^ m * 8)) ≤ 1 / 900 := by
  have hdim : (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).repDim = 2 := rfl
  have hle : (1 / 1000 : ℝ) ≤
      1 / (430 * ((sunIsCompactConnectedSimpleLieGroup 2 (by decide)).repDim : ℝ)) := by
    rw [hdim]
    norm_num
  exact (unconditional_sideUniform_dyadic_defect_from_zero (SUNGroup 2)
    (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier (by norm_num) hle m).1

/-- Concrete `SU(2)` instantiation of `TRHC3b` at side `N = 8`, exhibiting `β_pos > 0` accepted by
    our affine defect rung and refuted by zero-slack `D36`. -/
theorem probe_su2_positive_witness_refuting_d36 :
    ∃ β_pos : ℝ, 0 < β_pos ∧
      β_pos < lastColdOf (SUNGroup 2) (sunIsCompactConnectedSimpleLieGroup 2 (by decide)) 16 ∧
      ¬ (exactAxis0Defect (SUNGroup 2)
          (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.rep β_pos 16 (slice4 8) ≤
        (25 / 18 : ℝ) * exactAxis0Defect (SUNGroup 2)
          (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.rep 0 8 (slice4 8)) := by
  obtain ⟨β_pos, hpos, hlt, _, _, href⟩ :=
    exists_positive_step_accepted_by_affine_rung_refuted_by_zeroSlack_d36
      (SUNGroup 2) (sunIsCompactConnectedSimpleLieGroup 2 (by decide)) 8
  exact ⟨β_pos, hpos, hlt, href⟩

end Aperanton.AdditiveSlackTraceRungAndChiSqMutual4DProbe
