/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D

set_option autoImplicit false

-- Forged4 (open stride-5 base-rung hypothesis bend on `hcold_sc` + `(UNB)` row `SLRP3.2.2.1`,
-- unbent copy `unbent_forged4` in `Probe.lean`): weakens `m < m_reset + 5` to `m < m_reset + 4` on
-- `SUNGroup 2`, leaving residue class `m_reset + 4 (mod 5)` ungrounded. Fails in row application.
namespace Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D.Forged4

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ContinuumRungBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UnboundedCold
open Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D

theorem forged4_stride5_missing_fifth_base_rung
    {M₀ : ℕ} [NeZero M₀] {β_sc₀ : ℝ}
    (hβ_sc₀ : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ}
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ δβ_sc m)
    (hδ_zero : Tendsto δβ_sc atTop (𝓝 0))
    (m_reset : ℕ) {β_reset C_stride : ℝ}
    (hCs : 0 ≤ C_stride) (hβr1 : 1 ≤ β_reset) (h720 : (720 / 7) * C_stride ≤ β_reset)
    (hbase : ∀ m : ℕ, m < m_reset + 4 →
      swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)
    (htail : ∀ q : ℕ, m_reset ≤ q →
      β_reset ≤ faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ δβ_sc q ∧
      swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
          (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ δβ_sc (q + 5))
          (2 * dyadicConfBase M₀ q) ≤
        swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
          (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ δβ_sc q)
          (dyadicConfBase M₀ q) +
            C_stride /
              faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ δβ_sc q) :
    (∀ m : ℕ,
      swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
        (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ δβ_sc m)
        (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
    UnboundedCold (swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq) :=
  hcold_and_clayComplete_of_postBulkWindow_and_highBetaStride5.2.2.1
    (sunFaithfulGaugeCarrier 2 le_rfl) (M₀ := M₀) (β_sc₀ := β_sc₀) hβ_sc₀
    (δβ_sc := δβ_sc) hδ_lo hδ_zero m_reset (β_reset := β_reset) (C_stride := C_stride)
    hCs hβr1 h720 hbase htail

end Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D.Forged4
