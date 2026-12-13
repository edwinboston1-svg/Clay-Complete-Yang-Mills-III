/-
  Aperanton.LastColdSlopeFromTheLevelsOfTheBoxTest4D
  The slope clause of the matching form from a level sum of the box test whose level slopes lie
  in a band and whose level curvatures beat the spread of that band.
-/
import Aperanton.LastColdSlopeFromLogConcaveStepsAndTheColdEdge4D
import Aperanton.LogSumOfLevelsCurvaturePlusSpread4D

set_option linter.style.header false

/-!
# The slope clause from the levels of the box test

Root 1099: for `A = ∑ i, exp (f i)` the second derivative of `log A` is the mean of the level
curvatures plus the variance of the level slopes. Root 1105: the finish line of the matching form
asks the concavity of the logarithm of the box test across each step.

* `curvature_beats_spread_of_band`: if at `β` every level slope lies in `[lo, hi]`, every level
  curvature is at most `−κ₂`, and `(hi − lo) ^ 2 ≤ 4 κ₂`, then the curvature beats the spread:
  `C A ≤ B ^ 2`. The variance of slopes confined to a band of length `ℓ` is at most `ℓ ^ 2 / 4`,
  and `B ^ 2 − (lo + hi) A B + lo hi A ^ 2 + κ₂ A ^ 2 = (B − (lo + hi) A / 2) ^ 2 +
  (κ₂ − (hi − lo) ^ 2 / 4) A ^ 2`.
* `concaveOn_log_of_levels`: a function equal on `[a, b]` to a level sum whose levels satisfy that
  condition at every interior point has a concave logarithm on `[a, b]`.
* `clayComplete4D_of_lastCold_twoLadder_matching_levels`: the finish line of the matching form
  with the slope clause replaced by a level sum of the box test on each step
  `[L m − w, L (m + 1)]` with that condition, and the cold-edge value.
-/

namespace Aperanton.LastColdSlopeFromTheLevelsOfTheBoxTest4D

open Aperanton.LogSumOfLevelsCurvaturePlusSpread4D

/-- **The curvature beats the spread of a band.** -/
theorem curvature_beats_spread_of_band {ι : Type*} [Fintype ι] [Nonempty ι]
    (f f' f'' : ι → ℝ → ℝ) (β : ℝ) {lo hi κ₂ : ℝ}
    (hband : ∀ i, lo ≤ f' i β ∧ f' i β ≤ hi ∧ f'' i β ≤ -κ₂)
    (hspread : (hi - lo) ^ 2 ≤ 4 * κ₂) :
    curvSum f f' f'' β * levelSum f β ≤ slopeSum f f' β * slopeSum f f' β := by
  have hA : 0 < levelSum f β := levelSum_pos f β
  have hterm : ∀ i, (f'' i β + f' i β ^ 2) * Real.exp (f i β) ≤
      -κ₂ * Real.exp (f i β) + (lo + hi) * (f' i β * Real.exp (f i β)) -
        lo * hi * Real.exp (f i β) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hband i
    have he : 0 < Real.exp (f i β) := Real.exp_pos _
    have hq : f' i β ^ 2 ≤ (lo + hi) * f' i β - lo * hi := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
    have h4 := mul_le_mul_of_nonneg_right h3 he.le
    have h5 := mul_le_mul_of_nonneg_right hq he.le
    linarith
  have hC : curvSum f f' f'' β ≤
      -κ₂ * levelSum f β + (lo + hi) * slopeSum f f' β - lo * hi * levelSum f β := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum] at h
    exact h
  have h1 := mul_le_mul_of_nonneg_right hC hA.le
  nlinarith [sq_nonneg (slopeSum f f' β - (lo + hi) * levelSum f β / 2),
    mul_nonneg (sub_nonneg.mpr hspread) (sq_nonneg (levelSum f β))]

/-- **Concavity of the logarithm from the levels.** -/
theorem concaveOn_log_of_levels {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℝ → ℝ} {a b : ℝ}
    {f f' f'' : ι → ℝ → ℝ}
    (hf : ∀ i β, HasDerivAt (f i) (f' i β) β) (hf' : ∀ i β, HasDerivAt (f' i) (f'' i β) β)
    (hrep : ∀ β ∈ Set.Icc a b, B β = levelSum f β)
    (hband : ∀ β ∈ Set.Ioo a b, ∃ lo hi κ₂ : ℝ,
      (∀ i, lo ≤ f' i β ∧ f' i β ≤ hi ∧ f'' i β ≤ -κ₂) ∧ (hi - lo) ^ 2 ≤ 4 * κ₂) :
    ConcaveOn ℝ (Set.Icc a b) (fun β => Real.log (B β)) := by
  have h := concaveOn_log_levelSum hf hf' (convex_Icc a b) (fun β hβ => by
    rw [interior_Icc] at hβ
    obtain ⟨lo, hi, κ₂, h1, h2⟩ := hband β hβ
    exact curvature_beats_spread_of_band f f' f'' β h1 h2)
  refine ⟨convex_Icc a b, fun x hx y hy s t hs ht hst => ?_⟩
  have hxy : s • x + t • y ∈ Set.Icc a b := (convex_Icc a b) hx hy hs ht hst
  have h2 := h.2 hx hy hs ht hst
  change s • Real.log (B x) + t • Real.log (B y) ≤ Real.log (B (s • x + t • y))
  rw [hrep x hx, hrep y hy, hrep _ hxy]
  exact h2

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
open Aperanton.LastColdOneStepSignFromTheWindow4D
open Aperanton.LastColdWindowFromTheMonotoneBoxTest4D
open Aperanton.LastColdSlopeFromLogConcaveStepsAndTheColdEdge4D

/-- **The finish line of the matching form, the slope from the levels of the box test.** From
some `m₀` on, the box test of the side `2 ^ m * M₀` equals on the step `[L m − w, L (m + 1)]` a
sum `∑ i, exp (f m i β)` over finitely many levels; at every interior point of the step the level
slopes lie in a band `[lo, hi]`, the level curvatures are at most `−κ₂`, and
`(hi − lo) ^ 2 ≤ 4 κ₂`. With the cold-edge value, the monotone box test, the second-order bound
of the one-step coupling and the two-ladder base data, and the weld's Layer 2A span and Layer 3B
hypotheses. -/
theorem clayComplete4D_of_lastCold_twoLadder_matching_levels
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {w : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hδ0 : ∀ m, 0 ≤ δ m) (hδs : Summable δ)
    {β₀ K : ℝ} (hβ₀ : 0 < β₀)
    (hr : ∀ b, β₀ ≤ b → |r b| ≤ K / b ^ 2)
    (hstart : β₀ ≤ dyadicLastColdSchedule G L M₀ m₀)
    (hsmall : K / β₀ ^ 2 ≤ faithfulOneLoopSlope F_sc * Real.log 2 / 4)
    (hβ₀big : 5 / 4 * (faithfulOneLoopSlope F_sc * Real.log 2) +
      (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2 / β₀ ≤ β₀)
    (hS : ∀ β, S β = β - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / β + r β)
    (hw0 : 0 < w) (hw2 : w ≤ faithfulOneLoopSlope F_sc * Real.log 2 / 2)
    (hw : w ≤ dyadicLastColdSchedule G L M₀ m₀)
    (ι : ℕ → Type) [∀ m, Fintype (ι m)] [∀ m, Nonempty (ι m)]
    (f f' f'' : ∀ m, ι m → ℝ → ℝ)
    (hf : ∀ m i β, HasDerivAt (f m i) (f' m i β) β)
    (hf' : ∀ m i β, HasDerivAt (f' m i) (f'' m i β) β)
    (hrep : ∀ m, m₀ ≤ m → ∀ β ∈ Set.Icc (dyadicLastColdSchedule G L M₀ m - w)
        (dyadicLastColdSchedule G L M₀ (m + 1)),
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀) = levelSum (f m) β)
    (hband : ∀ m, m₀ ≤ m → ∀ β ∈ Set.Ioo (dyadicLastColdSchedule G L M₀ m - w)
        (dyadicLastColdSchedule G L M₀ (m + 1)), ∃ lo hi κ₂ : ℝ,
      (∀ i, lo ≤ f' m i β ∧ f' m i β ≤ hi ∧ f'' m i β ≤ -κ₂) ∧ (hi - lo) ^ 2 ≤ 4 * κ₂)
    (hedge : ∀ m, m₀ ≤ m → 1 / 80 - 1 / 2500 ≤
      swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ m - w) (2 ^ m * M₀))
    (hmono : ∀ m, m₀ ≤ m → MonotoneOn
      (fun β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀)) (Set.Ici 0))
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
  exact clayComplete4D_of_lastCold_twoLadder_matching_logConcave L F_sc hplaq hcR hℓ S r δ m₀
    hδ0 hδs hβ₀ hr hstart hsmall hβ₀big hS hw0 hw2 hw
    (fun m hm => concaveOn_log_of_levels (hf m) (hf' m) (hrep m hm) (hband m hm))
    hedge hmono htwo (@hlayer2A_span) hlayer3B_cf

end Aperanton.LastColdSlopeFromTheLevelsOfTheBoxTest4D
