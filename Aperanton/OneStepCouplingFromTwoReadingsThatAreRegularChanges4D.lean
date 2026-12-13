/-
  Aperanton.OneStepCouplingFromTwoReadingsThatAreRegularChanges4D
  If the long box and the short box each carry a reading of the coupling that is a regular change
  of it, and the one-step coupling matches the two readings, then the one-step coupling is the
  difference of the two changes up to second order: the clause of the matching form on the two
  coefficients, from two expansions and two numbers.
-/
import Aperanton.LastColdSlopeFromLogConcaveStepsAndTheColdEdge4D

set_option linter.style.header false

/-!
# The one-step coupling from two readings

A reading of the coupling is a function `φ` with `φ b = b + c + a / b` up to `K / b ^ 2` for large
`b` (a regular change of the coupling, root 1088). Root 1098 produces one from an observable with
an expansion to third order, `c / O b` for `O b = c (1/b + p/b² + s/b³)` up to `K / b⁴`: then the
change has `c = −p` and `a = p² − s`. On a box whose minimum is isolated the defect has such an
expansion after its limit is subtracted; the periodic box test has none, since at fixed size it
grows like `½ log β` (root 1092).

* `step_of_two_regular_changes`: numbers `b > 0`, `x ≥ b / 2`, `|x − b| ≤ D₀`, a long reading
  `φl` within `K₁ / b²` of `b + c₁ + a₁ / b`, a short reading `φs` within `K₂ / x²` of
  `x + c₂ + a₂ / x`, and `|φs − φl| ≤ E / b²`: then
  `|x − (b + (c₁ − c₂) + (a₁ − a₂) / b)| ≤ (K₁ + 4 K₂ + E + 2 |a₂| D₀) / b²`.
* `abs_step_sub_le_of_two_regular_changes`: the same for functions `φl`, `φs` and a map `S` with
  `|S b − b| ≤ D₀`, at every `b ≥ 2 β₁`, `b ≥ 2 D₀`.
* `clayComplete4D_of_lastCold_twoLadder_matching_two_readings`: the finish line of the matching
  form with the clause on the one-step coupling replaced by two readings that are regular changes
  with `c₂ − c₁ = γ` and `a₂ − a₁ = ν`, matched by `S` up to `E / b²`, and a bounded displacement of
  `S`.
-/

namespace Aperanton.OneStepCouplingFromTwoReadingsThatAreRegularChanges4D

/-- **Regular changes compose to second order.** -/
theorem step_of_two_regular_changes {b x φl φs c₁ a₁ c₂ a₂ K₁ K₂ E D₀ : ℝ}
    (hb : 0 < b) (hx : b / 2 ≤ x) (hD : |x - b| ≤ D₀)
    (hl : |φl - b - c₁ - a₁ / b| ≤ K₁ / b ^ 2)
    (hs : |φs - x - c₂ - a₂ / x| ≤ K₂ / x ^ 2)
    (hm : |φs - φl| ≤ E / b ^ 2) :
    |x - (b + (c₁ - c₂) + (a₁ - a₂) / b)| ≤ (K₁ + 4 * K₂ + E + 2 * |a₂| * D₀) / b ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hb2 : 0 < b ^ 2 := by positivity
  have hx2 : 0 < x ^ 2 := by positivity
  have hxb : 0 < x * b := mul_pos hx0 hb
  have hK₂ : 0 ≤ K₂ := by
    have h := le_trans (abs_nonneg _) hs
    by_contra hneg
    rw [not_le] at hneg
    have := div_neg_of_neg_of_pos hneg hx2
    linarith
  have hD0 : 0 ≤ D₀ := le_trans (abs_nonneg _) hD
  have hb2x : b ≤ 2 * x := by linarith
  have h1 : K₂ / x ^ 2 ≤ 4 * K₂ / b ^ 2 := by
    rw [div_le_div_iff₀ hx2 hb2]
    have h3 : b * b ≤ 2 * x * (2 * x) := mul_self_le_mul_self hb.le hb2x
    have h4 := mul_le_mul_of_nonneg_left h3 hK₂
    nlinarith
  have h2 : |a₂ * (x - b) / (x * b)| ≤ 2 * |a₂| * D₀ / b ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos hxb, div_le_div_iff₀ hxb hb2]
    have h3 : |a₂| * |x - b| ≤ |a₂| * D₀ := mul_le_mul_of_nonneg_left hD (abs_nonneg _)
    have h4 : b ^ 2 ≤ 2 * (x * b) := by nlinarith
    have h5 := mul_le_mul h3 h4 (by positivity) (mul_nonneg (abs_nonneg a₂) hD0)
    linarith
  have key : x - (b + (c₁ - c₂) + (a₁ - a₂) / b) =
      (φs - φl) - (φs - x - c₂ - a₂ / x) + (φl - b - c₁ - a₁ / b) +
        a₂ * (x - b) / (x * b) := by
    field_simp
    ring
  have hsum : (K₁ + 4 * K₂ + E + 2 * |a₂| * D₀) / b ^ 2 =
      K₁ / b ^ 2 + 4 * K₂ / b ^ 2 + E / b ^ 2 + 2 * |a₂| * D₀ / b ^ 2 := by ring
  have m := abs_le.mp hm
  have s := abs_le.mp hs
  have l := abs_le.mp hl
  have u := abs_le.mp h2
  rw [key, hsum, abs_le]
  constructor <;> linarith

/-- **The one-step coupling from two readings, as functions.** -/
theorem abs_step_sub_le_of_two_regular_changes {S φl φs : ℝ → ℝ}
    {c₁ a₁ c₂ a₂ K₁ K₂ E D₀ β₁ : ℝ} (hβ₁ : 0 < β₁)
    (hl : ∀ b, β₁ ≤ b → |φl b - b - c₁ - a₁ / b| ≤ K₁ / b ^ 2)
    (hs : ∀ x, β₁ ≤ x → |φs x - x - c₂ - a₂ / x| ≤ K₂ / x ^ 2)
    (hm : ∀ b, β₁ ≤ b → |φs (S b) - φl b| ≤ E / b ^ 2)
    (hD : ∀ b, β₁ ≤ b → |S b - b| ≤ D₀) {b : ℝ} (hb1 : 2 * β₁ ≤ b) (hbD : 2 * D₀ ≤ b) :
    |S b - (b + (c₁ - c₂) + (a₁ - a₂) / b)| ≤ (K₁ + 4 * K₂ + E + 2 * |a₂| * D₀) / b ^ 2 := by
  have hb : 0 < b := by linarith
  have hbβ : β₁ ≤ b := by linarith
  have hd := hD b hbβ
  have hx : b / 2 ≤ S b := by
    have := (abs_le.mp hd).1
    linarith
  exact step_of_two_regular_changes hb hx hd (hl b hbβ) (hs (S b) (by linarith)) (hm b hbβ)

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

/-- **The finish line of the matching form, the one-step coupling from two readings.** The clause
on the two coefficients asks: a reading `φl` of the coupling on the long box and a reading `φs` on
the short box, each a regular change of the coupling for `b ≥ β₁` with the constants `(c₁, a₁)` and
`(c₂, a₂)`; `c₂ − c₁` equal to the one-loop step `γ` and `a₂ − a₁` equal to the two-loop number `ν`;
the one-step coupling `S` matching the two readings up to `E / b²` and moving the coupling by at
most `D₀`; and the threshold `β₀` above `2 β₁` and `2 D₀`. The other clauses are those of root
1105. -/
theorem clayComplete4D_of_lastCold_twoLadder_matching_two_readings
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (S : ℝ → ℝ) {w : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hδ0 : ∀ m, 0 ≤ δ m) (hδs : Summable δ)
    (φl φs : ℝ → ℝ) {β₀ β₁ K₁ K₂ E D₀ c₁ a₁ c₂ a₂ : ℝ} (hβ₁ : 0 < β₁)
    (hl : ∀ b, β₁ ≤ b → |φl b - b - c₁ - a₁ / b| ≤ K₁ / b ^ 2)
    (hs : ∀ x, β₁ ≤ x → |φs x - x - c₂ - a₂ / x| ≤ K₂ / x ^ 2)
    (hm : ∀ b, β₁ ≤ b → |φs (S b) - φl b| ≤ E / b ^ 2)
    (hD : ∀ b, β₁ ≤ b → |S b - b| ≤ D₀)
    (hγ : c₂ - c₁ = faithfulOneLoopSlope F_sc * Real.log 2)
    (hν : a₂ - a₁ = (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2)
    (hβ₀ : 0 < β₀) (hβ₀1 : 2 * β₁ ≤ β₀) (hβ₀D : 2 * D₀ ≤ β₀)
    (hstart : β₀ ≤ dyadicLastColdSchedule G L M₀ m₀)
    (hsmall : (K₁ + 4 * K₂ + E + 2 * |a₂| * D₀) / β₀ ^ 2 ≤
      faithfulOneLoopSlope F_sc * Real.log 2 / 4)
    (hβ₀big : 5 / 4 * (faithfulOneLoopSlope F_sc * Real.log 2) +
      (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2 / β₀ ≤ β₀)
    (hw0 : 0 < w) (hw2 : w ≤ faithfulOneLoopSlope F_sc * Real.log 2 / 2)
    (hw : w ≤ dyadicLastColdSchedule G L M₀ m₀)
    (hconc : ∀ m, m₀ ≤ m → ConcaveOn ℝ
      (Set.Icc (dyadicLastColdSchedule G L M₀ m - w) (dyadicLastColdSchedule G L M₀ (m + 1)))
      (fun β => Real.log (swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀))))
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
  have hr : ∀ b, β₀ ≤ b →
      |S b - (b - faithfulOneLoopSlope F_sc * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / b)| ≤
        (K₁ + 4 * K₂ + E + 2 * |a₂| * D₀) / b ^ 2 := by
    intro b hb
    have h := abs_step_sub_le_of_two_regular_changes hβ₁ hl hs hm hD
      (le_trans hβ₀1 hb) (le_trans hβ₀D hb)
    have e : b + (c₁ - c₂) + (a₁ - a₂) / b =
        b - faithfulOneLoopSlope F_sc * Real.log 2 -
          ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / b := by
      rw [← hγ, ← hν]
      ring
    rw [e] at h
    exact h
  exact clayComplete4D_of_lastCold_twoLadder_matching_logConcave L F_sc hplaq hcR hℓ S
    (fun b => S b - (b - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / b)) δ m₀ hδ0 hδs hβ₀ hr
    hstart hsmall hβ₀big (fun β => by ring) hw0 hw2 hw hconc hedge hmono htwo (@hlayer2A_span)
    hlayer3B_cf

end Aperanton.OneStepCouplingFromTwoReadingsThatAreRegularChanges4D
