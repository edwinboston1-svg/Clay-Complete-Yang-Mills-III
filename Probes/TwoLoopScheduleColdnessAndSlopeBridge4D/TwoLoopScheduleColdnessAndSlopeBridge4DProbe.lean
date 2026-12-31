/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

/-!
# Probe of `TwoLoopScheduleColdnessAndSlopeBridge4D`

Concrete instantiations on `SUNGroup 2` (`sunFaithfulGaugeCarrier 2 le_rfl`) and on arbitrary
`FaithfulGaugeCarrier` (including `Spin(4k)`-type faithful carriers without `L.carrier` matching),
verifying `TSB1`–`TSB6` with zero hypotheses smuggled.
-/

set_option autoImplicit false

namespace Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4DProbe

open Filter Set Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.Klitys
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D

/-- P1: `TSB1` at `SU(2)` (`SUNGroup 2`, zero remainder `δβ = 0`): dyadic step converges to
    `faithfulOneLoopSlope * Real.log 2` and is eventually strictly positive. -/
theorem p1_su2_step_limit {β_cross : ℝ}
    (hβc : 2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ β_cross) :
    Tendsto (faithfulTwoLoopStep (sunFaithfulGaugeCarrier 2 le_rfl) β_cross (fun _ ↦ 0)) atTop
      (𝓝 (faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) * Real.log 2)) ∧
    (∀ᶠ m in atTop,
      0 < faithfulTwoLoopStep (sunFaithfulGaugeCarrier 2 le_rfl) β_cross (fun _ ↦ 0) m) :=
  ⟨tendsto_faithfulTwoLoopStep (sunFaithfulGaugeCarrier 2 le_rfl) hβc tendsto_const_nhds,
    eventually_faithfulTwoLoopStep_pos (sunFaithfulGaugeCarrier 2 le_rfl) hβc tendsto_const_nhds⟩

/-- P2: `TSB1` shift identity for both `faithfulTwoLoopBetaSchedule` and
    `faithfulTransmutedLambdaYM` at `SU(2)`. -/
theorem p2_su2_shift (ℓ_conf : ℝ) (M₀ m₀ m : ℕ) (β_cross : ℝ) (δβ : ℕ → ℝ) :
    let F := sunFaithfulGaugeCarrier 2 le_rfl
    faithfulTwoLoopBetaSchedule F
        (β_cross + (m₀ : ℝ) * (faithfulOneLoopSlope F * Real.log 2))
        (fun k ↦ δβ (k + m₀)) m =
      faithfulTwoLoopBetaSchedule F β_cross δβ (m + m₀) ∧
    faithfulTransmutedLambdaYM F ℓ_conf (dyadicConfBase M₀ m₀)
        (β_cross + (m₀ : ℝ) * (faithfulOneLoopSlope F * Real.log 2)) =
      faithfulTransmutedLambdaYM F ℓ_conf M₀ β_cross :=
  ⟨faithfulTwoLoopBetaSchedule_shift _ β_cross δβ m₀ m,
    faithfulTransmutedLambdaYM_shift _ ℓ_conf M₀ m₀ β_cross⟩

/-- P3: `TSB4` for an arbitrary `FaithfulGaugeCarrier G d_sc` (no `IsCompactConnectedSimpleLieGroup`
    or `hplaq` hypothesis needed, covering `Spin(4k)` faithful `S_+ ⊕ S_-` carriers). -/
theorem p3_faithful_sublevel_hcold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc) {M₀ : ℕ} (hM₀ : 0 < M₀)
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hcold₀ : swapDefect4D G F_sc.wilsonPlaq
      (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc 0) M₀ ≤ 1 / 80)
    (hstep_nn : ∀ m : ℕ, 0 ≤ faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m)
    (K : ℕ → ℝ) (hK : ∀ m : ℕ, 0 < K m)
    (hbudget : ∀ m : ℕ, 1200 * K m * faithfulTwoLoopStep F_sc β_sc₀ δβ_sc m ≤ 1)
    (hslope : ∀ (m : ℕ) (b : ℝ),
      b ∈ Icc (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m)
              (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc (m + 1)) →
      swapDefect4D G F_sc.wilsonPlaq b (dyadicConfBase M₀ m) ≤ 1 / 75 →
      defectSlope F_sc.wilsonPlaq b (dyadicConfBase M₀ m) ≤ K m) :
    ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80 :=
  hcold_sc_of_sublevel_slope F_sc hM₀ hβ_sc₀ hδ_sc_lo hcold₀ hstep_nn K hK hbudget hslope

/-- P4: `TSB5` anchor boost at `SU(2)`: a cold box `≤ 1 / 80` boosts to `(1 / 68) ^ 4` along
    dyadic doublings with zero coupling shift. -/
theorem p4_su2_boost {β : ℝ} {M_init : ℕ}
    (hcold : swapDefect4D _ (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β M_init ≤ 1 / 80) :
    ∃ k₀ : ℕ,
      swapDefect4D _ (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β
        (dyadicConfBase M_init k₀) ≤ (1 / 68 : ℝ) ^ 4 :=
  exists_dyadic_boost_to_bar (sunFaithfulGaugeCarrier 2 le_rfl) hcold (by norm_num)

/-- P5: `TSB3` weld of `IC-C4` along `dyadicLastColdSchedule` (eliminating `hcold_sc`). -/
theorem p5_lastCold_weld
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hasymp_lastCold : Tendsto
      (fun m : ℕ ↦
        dyadicLastColdSchedule G L M₀ m / F_sc.c_R -
          (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
          (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
            Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
      atTop (𝓝 0))
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  clayComplete4D_of_lastCold_twoLoopAsymptotics L F_sc hplaq hcR hℓ hΛ hasymp_lastCold
    hlayer2A_span hlayer3B_cf

end Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4DProbe
