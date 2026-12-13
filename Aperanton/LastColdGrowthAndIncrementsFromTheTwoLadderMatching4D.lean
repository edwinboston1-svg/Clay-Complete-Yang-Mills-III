/-
  Aperanton.LastColdGrowthAndIncrementsFromTheTwoLadderMatching4D
  The growth and the bounded increments of the last cold schedule are consequences, not
  hypotheses: the last cold coupling is positive and grows with the side, and the one-step bound
  makes every late increment at least half the one-loop step and at most a fixed constant.
-/
import Aperanton.LastColdOneStepMatchingFromTheTwoLadderComparison4D

set_option linter.style.header false

/-!
# Growth and increments of the last cold schedule from the two-ladder matching

Root 1082 welds the finish line on the two-ladder matching with linear growth and bounded increments
of the last cold schedule `L m` among its hypotheses. Both follow from the rest. The last cold
coupling is positive (`lastColdOf_pos`) and does not decrease with the side
(`monotone_lastColdOf_dyadic`); the crossing, the slope, the window and the matching place
`S (L (m + 1))` within `3 δ m / κ` of `L m`; with the two-loop form of `S` the increment
`L (m + 1) − L m` is then at least `γ − 3 δ m / κ − |r|` and at most
`γ + 3 δ m / κ + ν / L (m + 1) + |r|` (`increment_bounds_of_step`), so it is at least `γ / 2` and
at most `3γ/2 + ν / L 0` once `δ` and `|r|` are small, and increments of at least `γ / 2` give the
linear growth `(γ / 4)(m + 1) ≤ L m` (`linear_growth_of_increments`). The finish line
(`clayComplete4D_of_lastCold_twoLadder_matching_self_growing`) asks only the slope, the window, the
two-loop form of `S`, the two-ladder base data with a summable oscillation and the nonnegativity of
the shorter ladder's coupling.
-/

set_option autoImplicit false

namespace Aperanton.LastColdGrowthAndIncrementsFromTheTwoLadderMatching4D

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

/-- **Linear growth from increments.** Increments of at least `γ / 2` from `m₁` on and a positive
value at `m₁` give `(γ / 4)(m + 1) ≤ L m` from `2 m₁ + 1` on. -/
theorem linear_growth_of_increments {L : ℕ → ℝ} {γ : ℝ} {m₁ : ℕ} (hγ : 0 < γ)
    (hinc : ∀ m, m₁ ≤ m → γ / 2 ≤ L (m + 1) - L m) (hpos : 0 < L m₁) :
    ∀ m, 2 * m₁ + 1 ≤ m → γ / 4 * ((m : ℝ) + 1) ≤ L m := by
  have hk : ∀ k : ℕ, L m₁ + γ / 2 * (k : ℝ) ≤ L (m₁ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hinc (m₁ + k) (by omega)
      have h2 : L (m₁ + (k + 1)) = L (m₁ + k + 1) := rfl
      push_cast
      linarith [h2]
  intro m hm
  have hmk := hk (m - m₁)
  have e : m₁ + (m - m₁) = m := by omega
  rw [e] at hmk
  have hcast : ((m - m₁ : ℕ) : ℝ) = (m : ℝ) - (m₁ : ℝ) := by
    rw [Nat.cast_sub (by omega)]
  rw [hcast] at hmk
  have hm' : (2 * (m₁ : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hm
  have hprod : 0 ≤ γ * ((m : ℝ) - 2 * (m₁ : ℝ) - 1) := mul_nonneg hγ.le (by linarith)
  nlinarith

/-- **The increment from the step.** With `S β = β − γ − ν/β + r β`, `ν ≥ 0`, `L (m + 1) > 0`
and `S (L (m + 1))` within `e` of `L m`, the increment is at least `γ − e − |r (L (m+1))|` and at
most `γ + e + ν / L (m + 1) + |r (L (m+1))|`. -/
theorem increment_bounds_of_step {L : ℕ → ℝ} {S r : ℝ → ℝ} {γ ν e : ℝ} {m : ℕ}
    (hS : ∀ β, S β = β - γ - ν / β + r β) (hν : 0 ≤ ν) (hL1 : 0 < L (m + 1))
    (hstep : |S (L (m + 1)) - L m| ≤ e) :
    γ - e - |r (L (m + 1))| ≤ L (m + 1) - L m ∧
      L (m + 1) - L m ≤ γ + e + ν / L (m + 1) + |r (L (m + 1))| := by
  have hS' := hS (L (m + 1))
  have key : L (m + 1) - L m =
      (S (L (m + 1)) - L m) + γ + ν / L (m + 1) - r (L (m + 1)) := by
    rw [hS']; ring
  have hνL : 0 ≤ ν / L (m + 1) := div_nonneg hν hL1.le
  have ha := abs_le.mp hstep
  have hr1 := neg_abs_le (r (L (m + 1)))
  have hr2 := le_abs_self (r (L (m + 1)))
  rw [key]
  constructor <;> linarith [ha.1, ha.2]

/-- **The finish line, the schedule growing by itself.** Root 1082's weld with linear growth and
bounded increments derived: from some `m₀` on, the slope of the box test on a window about the last
cold coupling, the window, the two-loop form of the coupling `S` of the shorter ladder with a
summable remainder, its nonnegativity, and the two-ladder base data with a summable oscillation,
together with the weld's Layer 2A span and Layer 3B hypotheses, give the three Clay-complete
structures. -/
theorem clayComplete4D_of_lastCold_twoLadder_matching_self_growing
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
    (hSnn : ∀ m, m₀ ≤ m → 0 ≤ S (dyadicLastColdSchedule G L M₀ (m + 1)))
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
  have hLpos : ∀ m, 0 < Lseq m := fun m => by
    have hN : 0 < 2 ^ m * M₀ := Nat.mul_pos (pow_pos two_pos m) hM₀
    exact lastColdOf_pos G L hN
  have hmono : Monotone Lseq := monotone_lastColdOf_dyadic G L hM₀
  -- the one-step matching and the one-step bound
  have hmatch : ∀ m, m₀ ≤ m →
      |swapDefect4D G L.carrier.wilsonPlaq (Lseq (m + 1)) (2 ^ (m + 1) * M₀) -
        swapDefect4D G L.carrier.wilsonPlaq (S (Lseq (m + 1))) (2 ^ m * M₀)| ≤ 3 * δ m :=
    fun m hm => abs_swapDefect4D_oneStep_le_of_twoLadderBaseData G
      L.carrier.continuous_wilsonPlaq m (hLpos (m + 1)).le (hSnn m hm) (htwo m hm)
  have hone : ∀ m, m₀ ≤ m → |S (Lseq (m + 1)) - Lseq m| ≤ 3 * δ m / κ := fun m hm =>
    abs_step_sub_le_of_matching
      (B := fun m β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀))
      (L := Lseq) (bar := 1 / 80) (ε := fun m => 3 * δ m) hκ
      (swapDefect4D_dyadicLastCold_eq_bar L hM₀ m)
      (swapDefect4D_dyadicLastCold_eq_bar L hM₀ (m + 1)) (hslope m hm) (hwin m hm) (hmatch m hm)
  -- late increments
  have hδlim : ∀ᶠ m in atTop, δ m < κ * γ / 12 :=
    hδs.tendsto_atTop_zero.eventually (eventually_lt_nhds (by positivity))
  have hrlim : ∀ᶠ m in atTop, |r (Lseq (m + 1))| < γ / 4 :=
    hrs.tendsto_atTop_zero.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨m₃, hm₃⟩ := eventually_atTop.mp (hδlim.and hrlim)
  set m₄ := max m₀ m₃ with hm₄
  have hinc_bounds : ∀ m, m₄ ≤ m →
      γ / 2 ≤ Lseq (m + 1) - Lseq m ∧ Lseq (m + 1) - Lseq m ≤ 3 * γ / 2 + ν / Lseq 0 := by
    intro m hm
    have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm3 : m₃ ≤ m := le_trans (le_max_right _ _) hm
    obtain ⟨hδm, hrm⟩ := hm₃ m hm3
    have hb := increment_bounds_of_step (L := Lseq) (S := S) (r := r) (γ := γ) (ν := ν)
      (e := 3 * δ m / κ) hS hν (hLpos (m + 1)) (hone m hm0)
    have he : 3 * δ m / κ ≤ γ / 4 := by
      rw [div_le_iff₀ hκ]
      nlinarith
    have hνL : ν / Lseq (m + 1) ≤ ν / Lseq 0 :=
      div_le_div_of_nonneg_left hν (hLpos 0) (hmono (Nat.zero_le _))
    constructor <;> linarith [hb.1, hb.2]
  have hgrow : ∀ m, 2 * m₄ + 1 ≤ m → γ / 4 * ((m : ℝ) + 1) ≤ Lseq m :=
    linear_growth_of_increments hγ (fun m hm => (hinc_bounds m hm).1) (hLpos m₄)
  set m₅ := 2 * m₄ + 1 with hm₅
  have up : ∀ m, m₅ ≤ m → m₀ ≤ m := fun m hm => by
    have : m₀ ≤ m₄ := le_max_left _ _
    omega
  have up4 : ∀ m, m₅ ≤ m → m₄ ≤ m := fun m hm => by omega
  have hD : 0 ≤ 3 * γ / 2 + ν / Lseq 0 := by
    have := div_nonneg hν (hLpos 0).le
    linarith
  have hinc : ∀ m, m₅ ≤ m → |Lseq (m + 1) - Lseq m| ≤ 3 * γ / 2 + ν / Lseq 0 := by
    intro m hm
    obtain ⟨h1, h2⟩ := hinc_bounds m (up4 m hm)
    rw [abs_le]
    constructor <;> linarith
  exact clayComplete4D_of_lastCold_oneStep_matching_at_the_bar L F_sc hplaq hcR hℓ S r
    (fun m => 3 * δ m) m₅ hκ (by positivity : (0 : ℝ) < γ / 4) hD
    (fun m => by have := hδ0 m; positivity) (hδs.mul_left 3) hrs hS
    (fun m hm => hslope m (up m hm)) (fun m hm => hwin m (up m hm))
    (fun m hm => hmatch m (up m hm)) hgrow hinc hlayer2A_span hlayer3B_cf

end Aperanton.LastColdGrowthAndIncrementsFromTheTwoLadderMatching4D
