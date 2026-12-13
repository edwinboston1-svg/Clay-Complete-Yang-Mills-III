/-
  Aperanton.ClayCompleteWeldFromSummableTwoLoopStepsOfTheLastColdSchedule4D
  S1 at the strength the O(4) route proves: the finish line welded on dyadic increments of
  the last cold coupling that match the two-loop law up to ANY summable error sequence, the
  per-rung remainder C_rem / b^2 being one way to supply such a sequence.
-/
import Aperanton.OddSeamTwistedStapledStepAndLastColdTransmutation4D

set_option linter.style.header false

/-!
# The finish line from summable two-loop steps of the last cold schedule

The two-dimensional analog of S1 is proved in OpenAI's *Sharp mass bounds for the two-dimensional
O(4) model* (2026-09-23) with a per-step error `O(b^{−1−ε})` plus a sequence of bounded total sum
(its Proposition 6.2), not with a remainder `C/b²` at every step. The library's transmutation
theorem `exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps` already takes any summable
error sequence; the weld `clayComplete4D_of_lastCold_forward_twoLoop_invSq_steps` reaches it
through the inverse-square form only. This module welds the finish line on the summable form
directly:

* `unboundedCold_and_transmutation_of_lastCold_summable_steps`: eventual floor `c₁ ≤ L(m)` and
  `|L(m+1) − L(m) − c₁ log 2 − (51/121) c₁² log 2 / L(m)| ≤ err m` eventually, with `err` summable,
  give `UnboundedCold` and the unique transmuted scale `Λ > 0` of the two-loop asymptotic law;
* `clayComplete4D_of_lastCold_forward_twoLoop_summable_steps`: the same steps with the weld's two
  remaining hypotheses (the Layer 2A span and the Layer 3B cluster-free identity cover) give the
  three Clay-complete structures.
-/

set_option autoImplicit false

namespace Aperanton.ClayCompleteWeldFromSummableTwoLoopStepsOfTheLastColdSchedule4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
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

/-- Summable two-loop steps of the last cold schedule give `UnboundedCold` and the unique
transmuted scale `Λ > 0` of the two-loop asymptotic law. -/
theorem unboundedCold_and_transmutation_of_lastCold_summable_steps
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (err : ℕ → ℝ) (hsum : Summable err)
    (hfloor : ∀ᶠ m : ℕ in atTop,
      faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m)
    (hstep : ∀ᶠ m : ℕ in atTop,
      |dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m -
        faithfulOneLoopSlope F_sc * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
          dyadicLastColdSchedule G L M₀ m| ≤ err m) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
    ∃! Λ : ℝ, 0 < Λ ∧
      Tendsto
        (fun m : ℕ ↦
          dyadicLastColdSchedule G L M₀ m / F_sc.c_R -
            (11 / (24 * Real.pi ^ 2)) * Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m)) -
            (11 / (24 * Real.pi ^ 2)) * (51 / 121 : ℝ) *
              Real.log (Real.log (1 / (Λ * twoLoopSpacing ℓ_conf M₀ m))))
        atTop (𝓝 0) := by
  obtain ⟨_, hL_top, hex_Λ⟩ :=
    exists_unique_lambda_and_hasymp_of_forward_twoLoop_steps F_sc hℓ hM₀
      (dyadicLastColdSchedule G L M₀) err hfloor hstep hsum
  exact ⟨RungOrbitUnboundedCold4D.unboundedCold_of_dyadic_tendsto G L hM₀ hL_top, hex_Λ⟩

/-- **The finish line from summable two-loop steps.** The Clay-complete weld of
`clayComplete4D_of_lastCold_forward_twoLoop_invSq_steps` with its inverse-square step hypothesis
replaced by dyadic increments of the last cold schedule that match the two-loop law up to a summable
error sequence, above an eventual floor `c₁ ≤ L(m)`. -/
theorem clayComplete4D_of_lastCold_forward_twoLoop_summable_steps
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (err : ℕ → ℝ) (hsum : Summable err)
    (hfloor : ∀ᶠ m : ℕ in atTop,
      faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m)
    (hstep : ∀ᶠ m : ℕ in atTop,
      |dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m -
        faithfulOneLoopSlope F_sc * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) /
          dyadicLastColdSchedule G L M₀ m| ≤ err m)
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
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  obtain ⟨_, Λ, ⟨hΛ_pos, hhasymp⟩, _⟩ :=
    unboundedCold_and_transmutation_of_lastCold_summable_steps L F_sc hℓ hM₀ err hsum
      hfloor hstep
  exact clayComplete4D_of_lastCold_twoLoopAsymptotics L F_sc hplaq hcR hℓ hΛ_pos hhasymp
    hlayer2A_span hlayer3B_cf

end Aperanton.ClayCompleteWeldFromSummableTwoLoopStepsOfTheLastColdSchedule4D
