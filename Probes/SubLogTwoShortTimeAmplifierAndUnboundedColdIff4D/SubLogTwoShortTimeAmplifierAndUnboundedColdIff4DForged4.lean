/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Forged Control 4: Sublinear Ratio `n_seq / dyadicConfBase → 0` Bent to `→ 1` in `SLTA3`

Countermodel: on `SUNGroup 2` (`SU(2)`, simply connected), when `n_seq m = dyadicConfBase M₀ m`
(`ratio → 1` instead of `0`), `exactAxis0Defect ≤ log (2 - δ)` at `δ = 1 / 2` (`log (3 / 2) ≈
0.405`) allows `swapDefect4D = 0.4 > 1 / 80` and fails to trigger `TSB2`.

## What this file does not prove

Negative control expected to fail compilation with 1 error and 0 warnings.
-/

set_option autoImplicit false

namespace Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4DForged4

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D Aperanton.ContinuumRungBridge4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4D

theorem forged_su2_unit_ratio_twoLoop_weld
    (L : IsCompactConnectedSimpleLieGroup (SUNGroup 2))
    (F_sc : FaithfulGaugeCarrier (SUNGroup 2) L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (n_seq : ℕ → ℕ) [∀ m : ℕ, NeZero (n_seq m)]
    (hrat_bent : Tendsto (fun m : ℕ ↦ (n_seq m : ℝ) / (dyadicConfBase M₀ m : ℝ)) atTop (𝓝 1))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsub_ev : ∀ᶠ m : ℕ in atTop,
      exactAxis0Defect (SUNGroup 2) F_sc.rep
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (n_seq m)
        (cubeSlice4D (dyadicConfBase M₀ m)) ≤ Real.log (2 - δ))
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D (SUNGroup 2) F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D (SUNGroup 2) L) ∧
    Nonempty (ClayCompleteYangMills4D (SUNGroup 2) L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier (SUNGroup 2) d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D (SUNGroup 2) F_faith) :=
  @clayComplete4D_of_sublinear_subLogTwo_twoLoop (SUNGroup 2)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance
    L F_sc hplaq hcR ℓ_conf hℓ M₀ inferInstance β_sc₀ hβ_sc₀ δβ_sc hδ_sc_lo
    hδ_sc_zero n_seq inferInstance hrat_bent δ hδ0 hδ1 hsub_ev
    hlayer2A_span hlayer3B_cf

end Aperanton.SubLogTwoShortTimeAmplifierAndUnboundedColdIff4DForged4
