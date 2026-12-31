/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D

/-!
# Forged Control 4: Budget `160 * K m * Δβ_m ≤ 1` Bent to `10 * K m * Δβ_m ≤ 1` in `RHFD3c`

Countermodel: when `K m * Δβ_m = 1 / 10 = 0.1`, a starting defect of `1 / 160 = 0.00625` can grow
by `0.1` across `[β_sc m, β_sc (m + 1)]` to `0.10625 > 1 / 80`, escaping the cold sublevel.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4DForged4

open Set
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Klitys
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4D

theorem forged_excess_budget_doubledFirst
    (F_sc : FaithfulGaugeCarrier SU2Group 2)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hcold₀ : swapDefect4D SU2Group F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc 0) M₀ ≤ 1 / 80)
    (hstep_nn : ∀ m : ℕ, 0 ≤ faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m)
    (K : ℕ → ℝ) (hK : ∀ m : ℕ, 0 < K m)
    (hbudget_bent : ∀ m : ℕ, 10 * K m * faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m ≤ 1)
    (hslope_doubled : ∀ (m : ℕ) (b : ℝ),
      b ∈ Icc (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + 1)) →
      swapDefect4D SU2Group F_sc.wilsonPlaq b (dyadicConfBase M₀ (m + 1)) ≤ 1 / 80 →
      defectSlope F_sc.wilsonPlaq b (dyadicConfBase M₀ (m + 1)) ≤ K m) :
    ∀ m : ℕ,
      swapDefect4D SU2Group F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80 :=
  @hcold_sc_of_doubledFirst_wide_slope SU2Group
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance 2
    F_sc M₀ hM₀ β_sc₀ hβ_sc₀ δβ_sc hδ_sc_lo hcold₀ hstep_nn K hK hbudget_bent hslope_doubled

end Aperanton.RenyiHalfTimeFeynmanHellmannAndTruncationFreeSlope4DForged4
