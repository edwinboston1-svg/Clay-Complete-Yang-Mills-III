/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D

/-!
# Positive Probe for `Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D`

Instantiates `RHFD1`–`RHFD4` on concrete two-mode families and `SU(2)` (`SUNGroup 2`).

## What this file does not prove

Probe instantiation only; `(UNB)` is not proved and `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe Aperanton.TraceRung
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D

/-- Concrete `RHFD1` instantiation on `Fin 2` at `t = fun _ ↦ 1 / 2`. -/
theorem probe_renyi_half_defect_fin2 :
    ∑ _i : Fin 2, ((1 / 2 : ℝ)) ^ 2 * Real.log (1 / ((1 / 2 : ℝ)) ^ 2) ≤
      (1 + ∑ _i : Fin 2, ((1 / 2 : ℝ)) ^ 2) * renyiHalfDefectFn (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  have h := weighted_log_inv_le_two_log_ratio_and_renyiHalf (I := Fin 2)
    (t := fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
  exact h.1.trans h.2

/-- Concrete unconditional `SU(2)` instantiation of `RHFD2c` (`gramModeRatio` Rényi-`1/2` entropy)
    at truncation `K = 3`, `L = 4`, `β = 10` (`0` `SliceMode` cardinality factor!). -/
theorem probe_su2_gramModeRatio_renyiHalf_entropy :
    ∑ i : SliceMode (slice4 4) 2 3,
        (gramModeRatio SU2Group (slice4 4) su2FundRep 10 3 i) ^ 8 *
          Real.log (1 / (gramModeRatio SU2Group (slice4 4) su2FundRep 10 3 i) ^ 8) ≤
      normTrace SU2Group (slice4 4) su2FundRep 10 3 8 *
        polyAxis0Defect SU2Group su2FundRep 10 3 4 (slice4 4) := by
  simpa using gramModeRatio_renyiHalf_entropy_le_polyAxis0Defect SU2Group su2FundRep
    (K := 3) (by norm_num : (0 : ℝ) ≤ 10) 4 (slice4 4)

/-- Concrete unconditional `SU(2)` instantiation of `RHFD4` at `k = 2, N = 4, β = 1 / 1000`. -/
theorem probe_su2_unconditional_halfTime_decay :
    exactAxis0Defect (SUNGroup 2) (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.rep
      (1 / 1000) 4 (slice4 4) ≤ (1 / 8 : ℝ) * (17 / 20 : ℝ) ^ (2 ^ 2) := by
  have hdim : (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).repDim = 2 := rfl
  have hle : (1 / 1000 : ℝ) ≤
      1 / (430 * ((sunIsCompactConnectedSimpleLieGroup 2 (by decide)).repDim : ℝ)) := by
    rw [hdim]; norm_num
  exact unconditional_halfTime_defect_optQ0_dyadic_decay_4D (SUNGroup 2)
    (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier (by norm_num) hle 2 4 (by norm_num)

end Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4DProbe
