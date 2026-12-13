/-
  Aperanton.LastColdOneStepMatchingFromTheTwoLadderComparison4D
  The one-step matching of root 1080 is the library's two-ladder comparison: two stapled ladders
  one rung apart in depth, descending to the same base box, whose base log-weights differ by a
  bulk constant and an oscillation at most delta, have swap defects within 3 delta.
-/
import Aperanton.LastColdOneStepMatchingAtTheExactBar4D
import Aperanton.LatticeWholeExponentDialShareAndDyadicTwoLadderWeld4D

set_option linter.style.header false

/-!
# The one-step matching from the two-ladder comparison

In our construction one blocking step is one rung of the stapled ladder. At depth `m`, the ladder
of `m + 1` rungs from Wilson's weight at the last cold coupling `L (m + 1)` on the side
`2^{m+1} M₀`, and the ladder of `m` rungs from Wilson's weight at the coupling `S (L (m + 1))` on
the side `2^m M₀`, both descend to the base box `M₀` (`blockAlong`, `wilsonTheory`). Their swap
defects are the defects of their base weights (`theoryDefect_blockAlong`), the bulk constant of a
log-weight difference cancels in the doubling (`2 · 8 M₀⁴ c₀ − 16 M₀⁴ c₀ = 0`), and an
oscillation at most `δ m` moves the defect by at most `3 δ m` along the tilt between the two base
weights (`twoLadder_swapDefect4D_diff_le_of_baseLogRatio`). That is root 1080's one-step matching
with `ε m = 3 δ m`, and `S` is read as the coupling at which the shorter ladder's base weight meets
the longer ladder's in bulk. This module proves:

* `abs_swapDefect4D_oneStep_le_of_twoLadderBaseData`: the two-ladder base data at depth `m` with
  oscillation `δ m` give
  `|swapDefect(L (m+1), 2^{m+1} M₀) − swapDefect(S (L (m+1)), 2^m M₀)| ≤ 3 δ m`;
* `clayComplete4D_of_lastCold_twoLadder_matching`: the finish line with root 1080's one-step
  matching replaced by the two-ladder base data with a summable oscillation; the remaining
  hypotheses are the slope, the window, the two-loop form of `S`, linear growth and bounded
  increments, and the nonnegativity of the shorter ladder's coupling is derived from growth and
  the window.
-/

set_option autoImplicit false

namespace Aperanton.LastColdOneStepMatchingFromTheTwoLadderComparison4D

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
open Aperanton.LastColdOneStepMatchingAtTheExactBar4D

/-- The two-ladder base data at depth `m`: a ladder of `m + 1` rungs from Wilson's weight at
`βlong` and a ladder of `m` rungs from Wilson's weight at `βshort`, both descending to the base box
`M₀`, whose base log-weights differ by a bulk constant (`8 M₀⁴ c₀` on the half box, `16 M₀⁴ c₀` on
the full box) and continuous oscillations bounded by `δm`. -/
def TwoLadderBaseData (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (M₀ : ℕ) [NeZero M₀] (m : ℕ) (βlong βshort δm : ℝ) : Prop :=
  ∃ (as₀ as₁ : List ℝ), as₀.length = m ∧ as₁.length = m + 1 ∧
    ∃ (c₀ : ℝ) (r_h : (Link4D (boxHalf4D M₀) → G) → ℝ) (r_f : (Link4D (boxFull4D M₀) → G) → ℝ),
      Continuous r_h ∧ Continuous r_f ∧
      (∀ V : Link4D (boxHalf4D M₀) → G,
        Real.log ((blockAlong G hs as₁ (wilsonTheory G hs βlong) M₀).half V) -
          Real.log ((blockAlong G hs as₀ (wilsonTheory G hs βshort) M₀).half V) =
          8 * (M₀ : ℝ) ^ 4 * c₀ + r_h V) ∧
      (∀ V : Link4D (boxFull4D M₀) → G,
        Real.log ((blockAlong G hs as₁ (wilsonTheory G hs βlong) M₀).full V) -
          Real.log ((blockAlong G hs as₀ (wilsonTheory G hs βshort) M₀).full V) =
          16 * (M₀ : ℝ) ^ 4 * c₀ + r_f V) ∧
      (∀ V, |r_h V| ≤ δm) ∧ (∀ V, |r_f V| ≤ δm)

/-- **The one-step matching from the two ladders.** Two-ladder base data at depth `m` between the
longer ladder from `βlong` and the shorter from `βshort`, both couplings nonnegative, bound the
difference of the swap defects at the sides `2^{m+1} M₀` and `2^m M₀` by `3 δm`. -/
theorem abs_swapDefect4D_oneStep_le_of_twoLadderBaseData
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {M₀ : ℕ} [NeZero M₀] (m : ℕ) {βlong βshort δm : ℝ}
    (hlong : 0 ≤ βlong) (hshort : 0 ≤ βshort)
    (hdata : TwoLadderBaseData G hs M₀ m βlong βshort δm) :
    |swapDefect4D G s βlong (2 ^ (m + 1) * M₀) - swapDefect4D G s βshort (2 ^ m * M₀)| ≤
      3 * δm := by
  obtain ⟨as₀, as₁, h0, h1, c₀, r_h, r_f, hrh, hrf, hlh, hlf, hbh, hbf⟩ := hdata
  have h := twoLadder_swapDefect4D_diff_le_of_baseLogRatio G hs m as₀ as₁ h0 h1 hshort hlong
    hrh hrf c₀ hlh hlf hbh hbf
  have e : 2 ^ (m + 1) * M₀ = 2 * (2 ^ m * M₀) := by ring
  rw [e]
  exact h

/-- **The finish line from the two-ladder comparison.** Root 1080's weld with its one-step matching
supplied by the two-ladder base data: from some `m₀` on, the ladder of `m + 1` rungs from Wilson's
weight at `L (m + 1)` and the ladder of `m` rungs from Wilson's weight at `S (L (m + 1))` have base
log-weights within a bulk constant and an oscillation `δ m`, with `δ` summable; together with the
slope, the window, the two-loop form of `S`, linear growth and bounded increments, and the weld's
Layer 2A span and Layer 3B hypotheses, the three Clay-complete structures hold. -/
theorem clayComplete4D_of_lastCold_twoLadder_matching
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {κ w c D : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hκ : 0 < κ) (hc : 0 < c) (hD : 0 ≤ D) (hδ0 : ∀ m, 0 ≤ δ m) (hδs : Summable δ)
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
    (htwo : ∀ m, m₀ ≤ m →
      TwoLadderBaseData G L.carrier.continuous_wilsonPlaq M₀ m
        (dyadicLastColdSchedule G L M₀ (m + 1))
        (S (dyadicLastColdSchedule G L M₀ (m + 1))) (δ m))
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
  set Lseq := dyadicLastColdSchedule G L M₀ with hLseq
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp
    (eventually_floor_of_linear_growth (b := w) hc hgrow)
  set m₂ := max m₀ m₁ with hm₂
  have up : ∀ m, m₂ ≤ m → m₀ ≤ m := fun m hm => le_trans (le_max_left _ _) hm
  have hmatch : ∀ m, m₂ ≤ m →
      |swapDefect4D G L.carrier.wilsonPlaq (Lseq (m + 1)) (2 ^ (m + 1) * M₀) -
        swapDefect4D G L.carrier.wilsonPlaq (S (Lseq (m + 1))) (2 ^ m * M₀)| ≤ 3 * δ m := by
    intro m hm
    have hm0 := up m hm
    have hLm1 : 0 < Lseq (m + 1) :=
      lt_of_lt_of_le (by positivity) (hgrow (m + 1) (by omega))
    have hwL : w ≤ Lseq m := hm₁ m (le_trans (le_max_right _ _) hm)
    have hSnn : 0 ≤ S (Lseq (m + 1)) := by
      have := abs_le.mp (hwin m hm0)
      linarith [this.1]
    exact abs_swapDefect4D_oneStep_le_of_twoLadderBaseData G L.carrier.continuous_wilsonPlaq m
      hLm1.le hSnn (htwo m hm0)
  exact clayComplete4D_of_lastCold_oneStep_matching_at_the_bar L F_sc hplaq hcR hℓ S r
    (fun m => 3 * δ m) m₂ hκ hc hD (fun m => by have := hδ0 m; positivity)
    (hδs.mul_left 3) hrs hS (fun m hm => hslope m (up m hm)) (fun m hm => hwin m (up m hm))
    hmatch (fun m hm => hgrow m (up m hm)) (fun m hm => hinc m (up m hm)) hlayer2A_span
    hlayer3B_cf

end Aperanton.LastColdOneStepMatchingFromTheTwoLadderComparison4D
