/-
  Aperanton.LastColdStepRemainderFromASecondOrderBound4D
  The summable remainder of the step law follows from a second-order bound on the one-step
  coupling map: the clause on the two coefficients becomes a statement about one function of
  one variable, with no reference to the schedule.
-/
import Aperanton.LastColdWindowFromTheMonotoneBoxTest4D

set_option linter.style.header false

/-!
# The step law's remainder from a second-order bound

The matching form asks the one-step coupling `S β = β − γ − ν / β + r β` with the remainder `r`
summable along the last cold schedule. The schedule is an unknown of the problem.

* `summable_remainder_of_second_order`: if `|r b| ≤ K / b ^ 2` for `b ≥ β₀ > 0`, and a sequence
  `L` stays above `β₀` and grows at least linearly, `c (m + 1) ≤ L m`, then `|r (L (m + 1))|` is
  summable.
* `clayComplete4D_of_lastCold_twoLadder_matching_second_order`: the finish line of the matching
  form with the summable remainder replaced by the bound `|r b| ≤ K / b ^ 2` for `b ≥ β₀`, with
  `β₀` at most the last cold coupling of the first depth and `K / β₀ ^ 2 ≤ γ / 4`. The schedule is
  monotone, so it stays above `β₀`; the bound keeps every late increment above `γ / 2`; the
  schedule grows linearly; the remainder is summable; root 1101 concludes.
-/

namespace Aperanton.LastColdStepRemainderFromASecondOrderBound4D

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

/-- **Summable remainder from a second-order bound.** -/
theorem summable_remainder_of_second_order {L : ℕ → ℝ} {r : ℝ → ℝ} {β₀ K c : ℝ} {m₁ : ℕ}
    (hc : 0 < c) (hβ₀ : 0 < β₀) (hr : ∀ b, β₀ ≤ b → |r b| ≤ K / b ^ 2)
    (hLβ : ∀ m, m₁ ≤ m → β₀ ≤ L (m + 1))
    (hgrow : ∀ m, m₁ ≤ m → c * ((m : ℝ) + 1) ≤ L m) :
    Summable fun m => |r (L (m + 1))| := by
  have hK : 0 ≤ K := by
    have h := le_trans (abs_nonneg _) (hr β₀ le_rfl)
    have h3 : 0 < β₀ ^ 2 := by positivity
    by_contra hneg
    rw [not_le] at hneg
    have := div_neg_of_neg_of_pos hneg h3
    linarith
  have hg : Summable fun m : ℕ => K / c ^ 2 * (1 / ((m + 2 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  filter_upwards [eventually_ge_atTop m₁] with m hm
  rw [Real.norm_eq_abs, abs_abs]
  have h1 := hr (L (m + 1)) (hLβ m hm)
  have h2 := hgrow (m + 1) (Nat.le_succ_of_le hm)
  push_cast at h2 ⊢
  have e : (m : ℝ) + 2 = (m : ℝ) + 1 + 1 := by ring
  rw [← e] at h2
  have hpos : 0 < c * ((m : ℝ) + 2) := by positivity
  have h3 : (c * ((m : ℝ) + 2)) ^ 2 ≤ L (m + 1) ^ 2 := pow_le_pow_left₀ hpos.le h2 2
  have h4 : K / L (m + 1) ^ 2 ≤ K / (c * ((m : ℝ) + 2)) ^ 2 :=
    div_le_div_of_nonneg_left hK (by positivity) h3
  have h5 : K / (c * ((m : ℝ) + 2)) ^ 2 = K / c ^ 2 * (1 / ((m : ℝ) + 2) ^ 2) := by
    rw [mul_pow, div_mul_div_comm, mul_one]
  linarith

/-- **The finish line of the matching form, the remainder bounded at second order.** The clause on
the two coefficients asks the one-step coupling `S β = β − γ − ν / β + r β` with `|r b| ≤ K / b ^ 2`
for `b ≥ β₀`, where `β₀` is at most the last cold coupling of the depth `m₀` and
`K / β₀ ^ 2 ≤ γ / 4`. Summability along the schedule is not asked. -/
theorem clayComplete4D_of_lastCold_twoLadder_matching_second_order
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {κ w : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hκ : 0 < κ) (hδ0 : ∀ m, 0 ≤ δ m) (hδs : Summable δ)
    {β₀ K : ℝ} (hβ₀ : 0 < β₀)
    (hr : ∀ b, β₀ ≤ b → |r b| ≤ K / b ^ 2)
    (hstart : β₀ ≤ dyadicLastColdSchedule G L M₀ m₀)
    (hsmall : K / β₀ ^ 2 ≤ faithfulOneLoopSlope F_sc * Real.log 2 / 4)
    (hS : ∀ β, S β = β - faithfulOneLoopSlope F_sc * Real.log 2 -
      ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / β + r β)
    (hslope : ∀ m, m₀ ≤ m → ∀ β β',
      |β - dyadicLastColdSchedule G L M₀ m| ≤ w →
      |β' - dyadicLastColdSchedule G L M₀ m| ≤ w →
      κ * |β - β'| ≤
        |swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀) -
          swapDefect4D G L.carrier.wilsonPlaq β' (2 ^ m * M₀)|)
    (hw0 : 0 < w)
    (hmono : ∀ m, m₀ ≤ m → MonotoneOn
      (fun β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀)) (Set.Ici 0))
    (hSnn : ∀ m, m₀ ≤ m → 0 ≤ S (dyadicLastColdSchedule G L M₀ (m + 1)))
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
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  set Lseq := dyadicLastColdSchedule G L M₀ with hLseq
  set γ : ℝ := faithfulOneLoopSlope F_sc * Real.log 2 with hγdef
  set ν : ℝ := (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2 with hνdef
  have hc₁ : 0 < faithfulOneLoopSlope F_sc := by
    unfold faithfulOneLoopSlope; have := F_sc.hc_R_pos; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ : 0 < γ := mul_pos hc₁ hlog2
  have hν : 0 ≤ ν := by rw [hνdef]; exact mul_nonneg (by positivity) hlog2.le
  have hLpos : ∀ m, 0 < Lseq m := fun m =>
    lastColdOf_pos G L (Nat.mul_pos (pow_pos two_pos m) hM₀)
  have hLmono : Monotone Lseq := monotone_lastColdOf_dyadic G L hM₀
  have hK : 0 ≤ K := by
    have h := le_trans (abs_nonneg _) (hr β₀ le_rfl)
    have h3 : 0 < β₀ ^ 2 := by positivity
    by_contra hneg
    rw [not_le] at hneg
    have := div_neg_of_neg_of_pos hneg h3
    linarith
  have hbar : ∀ m, swapDefect4D G L.carrier.wilsonPlaq (Lseq m) (2 ^ m * M₀) = 1 / 80 :=
    fun m => swapDefect4D_dyadicLastCold_eq_bar L hM₀ m
  have hmatch : ∀ m, m₀ ≤ m →
      |swapDefect4D G L.carrier.wilsonPlaq (Lseq (m + 1)) (2 ^ (m + 1) * M₀) -
        swapDefect4D G L.carrier.wilsonPlaq (S (Lseq (m + 1))) (2 ^ m * M₀)| ≤ 3 * δ m :=
    fun m hm => abs_swapDefect4D_oneStep_le_of_twoLadderBaseData G
      L.carrier.continuous_wilsonPlaq m (hLpos (m + 1)).le (hSnn m hm) (htwo m hm)
  have hδlim : ∀ᶠ m in atTop, δ m < κ * w / 3 ∧ δ m < κ * γ / 12 :=
    (hδs.tendsto_atTop_zero.eventually (eventually_lt_nhds (by positivity))).and
      (hδs.tendsto_atTop_zero.eventually (eventually_lt_nhds (by positivity)))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp hδlim
  set m₄ := max m₀ m₁ with hm₄
  have hwin : ∀ m, m₄ ≤ m → |S (Lseq (m + 1)) - Lseq m| ≤ w := by
    intro m hm
    have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm1 : m₁ ≤ m := le_trans (le_max_right _ _) hm
    have hwL : w ≤ Lseq m := le_trans hw (hLmono hm0)
    refine abs_sub_le_of_monotoneOn_of_slope
      (B := fun β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀)) hw0.le (hmono m hm0)
      (by linarith) (hSnn m hm0) (hslope m hm0) ?_
    have h1 := hmatch m hm0
    rw [hbar (m + 1)] at h1
    change |swapDefect4D G L.carrier.wilsonPlaq (S (Lseq (m + 1))) (2 ^ m * M₀) -
      swapDefect4D G L.carrier.wilsonPlaq (Lseq m) (2 ^ m * M₀)| < κ * w
    rw [hbar m, abs_sub_comm]
    linarith [(hm₁ m hm1).1]
  have hone : ∀ m, m₄ ≤ m → |S (Lseq (m + 1)) - Lseq m| ≤ 3 * δ m / κ := fun m hm =>
    abs_step_sub_le_of_matching
      (B := fun m β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀))
      (L := Lseq) (bar := 1 / 80) (ε := fun m => 3 * δ m) hκ (hbar m) (hbar (m + 1))
      (hslope m (le_trans (le_max_left _ _) hm)) (hwin m hm)
      (hmatch m (le_trans (le_max_left _ _) hm))
  have hLβ : ∀ m, m₀ ≤ m → β₀ ≤ Lseq (m + 1) := fun m hm =>
    le_trans hstart (hLmono (Nat.le_succ_of_le hm))
  have hrsmall : ∀ m, m₀ ≤ m → |r (Lseq (m + 1))| ≤ γ / 4 := by
    intro m hm
    have h1 := hr (Lseq (m + 1)) (hLβ m hm)
    have h2 : K / Lseq (m + 1) ^ 2 ≤ K / β₀ ^ 2 :=
      div_le_div_of_nonneg_left hK (by positivity) (pow_le_pow_left₀ hβ₀.le (hLβ m hm) 2)
    linarith
  have hinc : ∀ m, m₄ ≤ m → γ / 2 ≤ Lseq (m + 1) - Lseq m := by
    intro m hm
    have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm1 : m₁ ≤ m := le_trans (le_max_right _ _) hm
    have hb := increment_bounds_of_step (L := Lseq) (S := S) (r := r) (γ := γ) (ν := ν)
      (e := 3 * δ m / κ) hS hν (hLpos (m + 1)) (hone m hm)
    have he : 3 * δ m / κ ≤ γ / 4 := by
      rw [div_le_iff₀ hκ]
      nlinarith [(hm₁ m hm1).2]
    linarith [hb.1, hrsmall m hm0]
  have hgrow : ∀ m, 2 * m₄ + 1 ≤ m → γ / 4 * ((m : ℝ) + 1) ≤ Lseq m :=
    linear_growth_of_increments hγ hinc (hLpos m₄)
  have hrs : Summable fun m => |r (Lseq (m + 1))| :=
    summable_remainder_of_second_order (c := γ / 4) (m₁ := 2 * m₄ + 1) (by positivity) hβ₀ hr
      (fun m hm => hLβ m (by have : m₀ ≤ m₄ := le_max_left _ _; omega)) hgrow
  exact clayComplete4D_of_lastCold_twoLadder_matching_monotone L F_sc hplaq hcR hℓ S r δ m₀ hκ
    hδ0 hδs hrs hS hslope hw0 hmono hSnn hw htwo (@hlayer2A_span) hlayer3B_cf

end Aperanton.LastColdStepRemainderFromASecondOrderBound4D
