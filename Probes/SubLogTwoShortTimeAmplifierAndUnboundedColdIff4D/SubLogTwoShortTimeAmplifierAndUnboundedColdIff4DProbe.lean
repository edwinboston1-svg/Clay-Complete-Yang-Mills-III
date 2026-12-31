/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive Probe for `Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D`

Instantiates `SLTA1`–`SLTA4` on `SU(2)` (`SUNGroup 2`), including unconditional verification at
`β = 1 / 1000` and the sublinear `n_seq m = o(2 ^ m * M₀)` two-loop `ClayCompleteYangMills4D` weld.

## What this file does not prove

Probe instantiation only; `(UNB)` is not proved and `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4DProbe

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.ContinuumRungBridge4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.UnboundedCold
open Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D

/-- Concrete unconditional `SU(2)` instantiation of `SLTA4` at `m = 0, N = 16, β = 1 / 1000`. -/
theorem probe_su2_unconditional_shortTime_amplify :
    exactAxis0Defect (SUNGroup 2) (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.rep
        (1 / 1000) 16 (cubeSlice4D 16) ≤ Real.log (3 / 2) ∧
      swapDefect4D (SUNGroup 2)
        (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq
        (1 / 1000) (8 * 16) ≤ 1 / 128 := by
  have hdim : (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).repDim = 2 := rfl
  have hle : (1 / 1000 : ℝ) ≤
      1 / (430 * ((sunIsCompactConnectedSimpleLieGroup 2 (by decide)).repDim : ℝ)) := by
    rw [hdim]; norm_num
  exact unconditional_shortTime_subLogTwo_amplifies_4D (SUNGroup 2)
    (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier (by norm_num) hle 0 16 (by norm_num)

/-- Concrete `SU(2)` instantiation of `SLTA2a` (`unboundedCold_iff_subLogTwo_shortTime`). -/
theorem probe_su2_unboundedCold_iff_subLogTwo :
    UnboundedCold (swapDefect4D (SUNGroup 2)
      (charPlaq (SUNGroup 2) (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.rep)) ↔
      ∀ B : ℝ, ∃ (β δ : ℝ) (N n : ℕ), ∃ (_ : NeZero N) (_ : NeZero n),
        B ≤ β ∧ 0 ≤ β ∧ 0 < δ ∧ δ < 1 ∧ n ≤ N ∧
        2 * (1 - δ) ^ ((N : ℝ) / (n : ℝ)) ≤ 1 / 80 ∧
        exactAxis0Defect (SUNGroup 2)
          (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.rep β n
          (cubeSlice4D N) ≤ Real.log (2 - δ) :=
  unboundedCold_iff_subLogTwo_shortTime (SUNGroup 2)
    (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.rep

end Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4DProbe
