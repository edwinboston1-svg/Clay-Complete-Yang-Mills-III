/-
  Aperanton.LastColdOneStepSignFromTheWindow4D
  The sign clause of the matching form follows from its window clause: the last cold couplings
  do not decrease with the side, so a window no wider than the first of them keeps the one-step
  coupling nonnegative.
-/
import Aperanton.LastColdGrowthAndIncrementsFromTheTwoLadderMatching4D

set_option linter.style.header false

/-!
# The sign of the one-step coupling from the window

The matching form of the flow asks five statements of the one-step coupling `S` along the last
cold schedule `L m`: the slope of the box test on a window of half-width `w` about `L m`, the
window `|S (L (m + 1)) - L m| ≤ w`, the two-loop form of `S`, the two-ladder base data, and the
sign `0 ≤ S (L (m + 1))`.

* `nonneg_of_window_of_monotone`: for a monotone sequence `L`, the window and `w ≤ L m₀` give
  `0 ≤ S (L (m + 1))` at every `m ≥ m₀`.
* `clayComplete4D_of_lastCold_twoLadder_matching_four_clauses`: the finish line of the matching
  form with the sign clause removed. Its hypotheses along the last cold schedule are the slope,
  the window with `w ≤ L m₀`, the two-loop form with a summable remainder, and the two-ladder
  base data with a summable oscillation; the sign is derived from the monotonicity of the last
  cold coupling in the side (`monotone_lastColdOf_dyadic`).
-/

namespace Aperanton.LastColdOneStepSignFromTheWindow4D

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.ContinuumRungBridge4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D
open Aperanton.PerfectCoverDecimation4D
open Aperanton.ColdPointRatesFromColdAnchorUnboundedCold4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.TwoLoopScheduleColdnessAndSlopeBridge4D
open Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D
open Aperanton.LastColdTwoLoopStepsFromOneStepMatchingOfBoxTests4D
open Aperanton.LastColdOneStepMatchingAtTheExactBar4D
open Aperanton.LastColdOneStepMatchingFromTheTwoLadderComparison4D
open Aperanton.LastColdGrowthAndIncrementsFromTheTwoLadderMatching4D

/-- **The sign from the window.** For a monotone sequence `L`, if `S (L (m + 1))` lies within `w`
of `L m` and `w ≤ L m₀`, then `0 ≤ S (L (m + 1))` at every `m ≥ m₀`. -/
theorem nonneg_of_window_of_monotone {L : ℕ → ℝ} (hmono : Monotone L) {S : ℝ → ℝ} {w : ℝ}
    {m₀ m : ℕ} (hm : m₀ ≤ m) (hw : w ≤ L m₀) (hwin : |S (L (m + 1)) - L m| ≤ w) :
    0 ≤ S (L (m + 1)) := by
  have h1 := (abs_le.mp hwin).1
  have h2 : L m₀ ≤ L m := hmono hm
  linarith

/-- **The finish line of the matching form, four clauses.** From some `m₀` on: the slope of the
box test on a window of half-width `w ≤ L m₀` about the last cold coupling, the window, the
two-loop form of the coupling `S` of the shorter ladder with a summable remainder, and the
two-ladder base data with a summable oscillation, together with the weld's Layer 2A span and
Layer 3B hypotheses, give the three Clay-complete structures. The sign of `S` is not asked. -/
theorem clayComplete4D_of_lastCold_twoLadder_matching_four_clauses
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {κ w : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hκ : 0 < κ) (hδ0 : ∀ m, 0 ≤ δ m) (hδs : Summable δ)
    (hrs : Summable fun m => |r (dyadicLastColdSchedule G L M₀ (m + 1))|)
    (hS : ∀ β, S β = β - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / β + r β)
    (hslope : ∀ m, m₀ ≤ m → ∀ β β',
      |β - dyadicLastColdSchedule G L M₀ m| ≤ w →
      |β' - dyadicLastColdSchedule G L M₀ m| ≤ w →
      κ * |β - β'| ≤
        |swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀) -
          swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ m * M₀)|)
    (hwin : ∀ m, m₀ ≤ m →
      |S (dyadicLastColdSchedule G L M₀ (m + 1)) - dyadicLastColdSchedule G L M₀ m| ≤ w)
    (hw : w ≤ dyadicLastColdSchedule G L M₀ m₀)
    (htwo : ∀ m, m₀ ≤ m →
      TwoLadderBaseData G L.carrier.continuous_wilsonPlaq M₀ m
        (dyadicLastColdSchedule G L M₀ (m + 1))
        (S (dyadicLastColdSchedule G L M₀ (m + 1))) (δ m))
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
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  have hmono : Monotone (dyadicLastColdSchedule G L M₀) :=
    monotone_lastColdOf_dyadic G L (NeZero.pos M₀)
  exact clayComplete4D_of_lastCold_twoLadder_matching_self_growing L F_sc hplaq hcR hℓ S r δ m₀
    hκ hδ0 hδs hrs hS hslope hwin
    (fun m hm => nonneg_of_window_of_monotone hmono hm hw (hwin m hm))
    htwo (@hlayer2A_span) hlayer3B_cf

end Aperanton.LastColdOneStepSignFromTheWindow4D
