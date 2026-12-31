/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4D

/-!
# Forged Control 4: `Tendsto β_seq atTop atTop` Bent to `Tendsto β_seq atTop (𝓝 0)` in `OBKB2b`

Countermodel: a sequence `β_seq k → 0` stays inside `[0, 1]` and never witnesses cold boxes above
large couplings `B > 1`, so it cannot imply `UnboundedCold` on `U(1)` (`Circle`) above `1 / (4 π)`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4DForged4

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4D

theorem forged_bounded_coupling_iterated_fortyEight
    (R : ContUnitaryRep SU2Group 2)
    {β_seq : ℕ → ℝ} (hβ_nn : ∀ k : ℕ, 0 ≤ β_seq k) (hβ_bent : Tendsto β_seq atTop (𝓝 0))
    {L₀ : ℕ} (hL₀ : 0 < L₀)
    (hbase : swapDefect4D SU2Group (charPlaq SU2Group R) (β_seq 0) L₀ ≤ 1 / 80)
    (hstep : ∀ k : ℕ, ∀ [NeZero (48 ^ k * L₀)],
      ∃ a c_bulk δ_half δ_full : ℝ,
        2 * δ_half + δ_full ≤ 7 / 720 ∧
        (∫ V : Link4D (boxHalf4D (48 ^ k * L₀)) → SU2Group,
          klineBlockedEffBoltzmann4D SU2Group (N := boxHalf4D (3 * (48 ^ k * L₀)))
            (charPlaq SU2Group R) (β_seq (k + 1)) a V
            ∂(linkHaar4D SU2Group (boxHalf4D (48 ^ k * L₀)))) ≤
          Real.exp (8 * ((48 ^ k * L₀ : ℕ) : ℝ) ^ 4 * c_bulk + δ_half) *
            wilsonPartition4D SU2Group (charPlaq SU2Group R) (β_seq k) (boxHalf4D (48 ^ k * L₀)) ∧
        Real.exp (16 * ((48 ^ k * L₀ : ℕ) : ℝ) ^ 4 * c_bulk - δ_full) *
            wilsonPartition4D SU2Group (charPlaq SU2Group R) (β_seq k) (boxFull4D (48 ^ k * L₀)) ≤
          ∫ V : Link4D (boxFull4D (48 ^ k * L₀)) → SU2Group,
            klineBlockedEffBoltzmann4D SU2Group (N := boxFull4D (3 * (48 ^ k * L₀)))
              (charPlaq SU2Group R) (β_seq (k + 1)) a V
              ∂(linkHaar4D SU2Group (boxFull4D (48 ^ k * L₀)))) :
    (∀ k : ℕ, swapDefect4D SU2Group (charPlaq SU2Group R) (β_seq k) (48 ^ k * L₀) ≤ 1 / 80) ∧
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group R)) :=
  @kline_iterated_fortyEight_unboundedCold SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    2 R β_seq hβ_nn hβ_bent L₀ hL₀ hbase hstep

end Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4DForged4
