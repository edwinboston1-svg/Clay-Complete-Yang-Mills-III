/-
  Aperanton.LastColdOneStepMatchingAtTheExactBar4D
  Two hypotheses of root 1079 discharged: the crossing of the bar at the last cold coupling is
  the library's exact bar identity, and the floor c1 <= L m follows from linear growth. What
  stays is the content of the renormalization: the slope, the window, the one-step matching,
  the two-loop form of the one-step coupling, linear growth and bounded increments.
-/
import Aperanton.LastColdTwoLoopStepsFromOneStepMatchingOfBoxTests4D

set_option linter.style.header false

/-!
# The one-step matching at the exact bar

Root 1079 welds the finish line on the one-step matching of box tests, with the crossing
`swapDefect4D (L m) (2^m M₀) = 1/80` and the floor `c₁ ≤ L m` among its hypotheses. The crossing is
the library's exact bar identity `lastColdOf_bar` at the side `2^m M₀`
(`swapDefect4D_dyadicLastCold_eq_bar`), and the floor holds from the index `⌈c₁/c⌉₊` on whenever
`c (m + 1) ≤ L m` (`eventually_floor_of_linear_growth`). The finish line
(`clayComplete4D_of_lastCold_oneStep_matching_at_the_bar`) then asks only the renormalization's
content.
-/

set_option autoImplicit false

namespace Aperanton.LastColdOneStepMatchingAtTheExactBar4D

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
open Aperanton.ClayCompleteWeldFromSummableTwoLoopStepsOfTheLastColdSchedule4D
open Aperanton.LastColdTwoLoopStepsFromOneStepMatchingOfBoxTests4D

/-- The box test at the dyadic last cold coupling is the bar `1/80` (the exact bar identity at the
side `2^m M₀`). -/
theorem swapDefect4D_dyadicLastCold_eq_bar
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} (hM₀ : 0 < M₀) (m : ℕ) :
    swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ m) (2 ^ m * M₀) =
      1 / 80 := by
  have hN : 0 < 2 ^ m * M₀ := Nat.mul_pos (pow_pos two_pos m) hM₀
  have h := lastColdOf_bar G L hN
  exact h

/-- Linear growth `c (m + 1) ≤ L m` from `m₀` on puts `L m` above any `b` eventually. -/
theorem eventually_floor_of_linear_growth {L : ℕ → ℝ} {c b : ℝ} {m₀ : ℕ} (hc : 0 < c)
    (hgrow : ∀ m, m₀ ≤ m → c * ((m : ℝ) + 1) ≤ L m) :
    ∀ᶠ m : ℕ in atTop, b ≤ L m := by
  refine eventually_atTop.mpr ⟨max m₀ ⌈b / c⌉₊, fun m hm => ?_⟩
  have hm₀ : m₀ ≤ m := le_trans (le_max_left _ _) hm
  have hmc : ⌈b / c⌉₊ ≤ m := le_trans (le_max_right _ _) hm
  have h1 : b / c ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hmc)
  have h2 : b ≤ c * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 hc.le
    rwa [mul_div_cancel₀ b hc.ne'] at this
  have h3 := hgrow m hm₀
  nlinarith

/-- **The finish line from the one-step matching at the exact bar.** Root 1079's weld with its
crossing discharged by the exact bar identity and its floor by linear growth: from some `m₀` on,
the box test has slope at least `κ` on a window of half-width `w` about `L m`, the one-step
coupling of `L (m+1)` lies in that window, the box tests match one step apart up to a summable
`ε`, the one-step coupling is the two-loop step up to `r` with `|r (L (m+1))|` summable, and `L`
grows linearly with bounded increments; with the weld's Layer 2A span and Layer 3B hypotheses the
three Clay-complete structures hold. -/
theorem clayComplete4D_of_lastCold_oneStep_matching_at_the_bar
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {κ w c D : ℝ} (ε : ℕ → ℝ) (m₀ : ℕ)
    (hκ : 0 < κ) (hc : 0 < c) (hD : 0 ≤ D) (hε0 : ∀ m, 0 ≤ ε m) (hεs : Summable ε)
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
    (hmatch : ∀ m, m₀ ≤ m →
      |swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ (m + 1))
          (2 ^ (m + 1) * M₀) -
        swapDefect4D G L.carrier.wilsonPlaq (S (dyadicLastColdSchedule G L M₀ (m + 1)))
          (2 ^ m * M₀)| ≤ ε m)
    (hgrow : ∀ m, m₀ ≤ m → c * ((m : ℝ) + 1) ≤ dyadicLastColdSchedule G L M₀ m)
    (hinc : ∀ m, m₀ ≤ m →
      |dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m| ≤ D)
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
  have hcross : ∀ m, m₀ ≤ m →
      swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ m) (2 ^ m * M₀) =
        1 / 80 := fun m _ => swapDefect4D_dyadicLastCold_eq_bar L hM₀ m
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp
    (eventually_floor_of_linear_growth (b := faithfulOneLoopSlope F_sc) hc hgrow)
  have hfloor : ∀ m, max m₀ m₁ ≤ m →
      faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m :=
    fun m hm => hm₁ m (le_trans (le_max_right _ _) hm)
  have up : ∀ m, max m₀ m₁ ≤ m → m₀ ≤ m := fun m hm => le_trans (le_max_left _ _) hm
  exact clayComplete4D_of_lastCold_oneStep_matching L F_sc hplaq hcR hℓ S r ε (max m₀ m₁)
    hκ hc hD hε0 hεs hrs hS (fun m hm => hcross m (up m hm)) (fun m hm => hslope m (up m hm))
    (fun m hm => hwin m (up m hm)) (fun m hm => hmatch m (up m hm))
    (fun m hm => hgrow m (up m hm)) (fun m hm => hinc m (up m hm)) hfloor hlayer2A_span
    hlayer3B_cf

end Aperanton.LastColdOneStepMatchingAtTheExactBar4D
