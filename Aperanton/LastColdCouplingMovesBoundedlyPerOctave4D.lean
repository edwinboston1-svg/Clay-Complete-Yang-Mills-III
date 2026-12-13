/-
  Aperanton.LastColdCouplingMovesBoundedlyPerOctave4D
  The cold box pins the coupling at its own scale, and each octave moves it by a bounded,
  nonzero amount: the coupling a fixed number of octaves below the cold box is finite and
  nonzero, uniformly along the schedule.
-/
import Aperanton.LastColdOneStepSignFromTheWindow4D

set_option linter.style.header false

/-!
# The last cold coupling moves boundedly per octave

Along the last cold schedule `L m` of the sides `2 ^ m * M₀`, the box of side `2 ^ m * M₀` at the
coupling `L m` sits exactly at the bar of the box test: the cold box pins the coupling at its own
scale. This module records how far the pinned coupling moves between scales.

* `octave_window_of_increments`: if every late increment `L (m + 1) - L m` lies in `[lo, hi]`,
  then `L (m + k) - L m` lies in `[k lo, k hi]` for every `k`.
* `inv_octave_bounds`: for `lo > 0` and `L m > 0` the inverse coupling `k` octaves away satisfies
  `1 / (L m + k hi) ≤ 1 / L (m + k) ≤ 1 / (L m + k lo)`: it is finite and it is not zero, with
  bounds that depend on `k` and on `L m` only.
* `eventually_increment_bounds_of_lastCold_matching`: under the four clauses of the matching form
  (slope on a window of half-width `w ≤ L m₀`, window, the two-loop form of the one-step coupling
  with a summable remainder, two-ladder base data with a summable oscillation), every late
  increment of the last cold schedule lies in `[γ / 2, 3 γ / 2 + ν / L 0]`.
* `lastCold_octave_window`: the two together, on the last cold schedule.

The squared coupling at a scale is the inverse of the lattice coupling there. A cold box at the
scale `ℓ` therefore fixes the squared coupling at every scale a fixed number of octaves below `ℓ`
between two positive constants: this is the floor on the effective coupling.
-/

namespace Aperanton.LastColdCouplingMovesBoundedlyPerOctave4D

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

/-- **The window of `k` octaves.** If every increment `L (m + 1) - L m` with `m ≥ m₁` lies in
`[lo, hi]`, then `L (m + k) - L m` lies in `[k lo, k hi]` for every `m ≥ m₁` and every `k`. -/
theorem octave_window_of_increments {L : ℕ → ℝ} {lo hi : ℝ} {m₁ : ℕ}
    (h : ∀ m, m₁ ≤ m → lo ≤ L (m + 1) - L m ∧ L (m + 1) - L m ≤ hi) :
    ∀ m, m₁ ≤ m → ∀ k : ℕ,
      (k : ℝ) * lo ≤ L (m + k) - L m ∧ L (m + k) - L m ≤ (k : ℝ) * hi := by
  intro m hm k
  induction k with
  | zero => simp
  | succ j ih =>
    obtain ⟨h1, h2⟩ := h (m + j) (le_trans hm (Nat.le_add_right m j))
    have e : m + (j + 1) = m + j + 1 := by omega
    rw [e]
    push_cast
    constructor <;> nlinarith [ih.1, ih.2]

/-- **The inverse coupling `k` octaves away is finite and not zero.** With increments in
`[lo, hi]`, `lo > 0`, and `L m > 0`: `1 / (L m + k hi) ≤ 1 / L (m + k) ≤ 1 / (L m + k lo)`. -/
theorem inv_octave_bounds {L : ℕ → ℝ} {lo hi : ℝ} {m₁ : ℕ} (hlo : 0 < lo)
    (h : ∀ m, m₁ ≤ m → lo ≤ L (m + 1) - L m ∧ L (m + 1) - L m ≤ hi)
    {m : ℕ} (hm : m₁ ≤ m) (hL : 0 < L m) (k : ℕ) :
    0 < L (m + k) ∧ 1 / (L m + (k : ℝ) * hi) ≤ 1 / L (m + k) ∧
      1 / L (m + k) ≤ 1 / (L m + (k : ℝ) * lo) := by
  obtain ⟨h1, h2⟩ := octave_window_of_increments h m hm k
  have hk : (0 : ℝ) ≤ (k : ℝ) * lo := mul_nonneg (Nat.cast_nonneg k) hlo.le
  have hpos : 0 < L (m + k) := by linarith
  have hlow : 0 < L m + (k : ℝ) * lo := by linarith
  refine ⟨hpos, ?_, ?_⟩
  · exact one_div_le_one_div_of_le hpos (by linarith)
  · exact one_div_le_one_div_of_le hlow (by linarith)

/-- **The late increments of the last cold schedule.** Under the four clauses of the matching form,
with a one-step coupling `S β = β - γ - ν / β + r β`, `γ > 0`, `ν ≥ 0`: from some `m₁` on, every
increment of the last cold schedule lies in `[γ / 2, 3 γ / 2 + ν / L 0]`. -/
theorem eventually_increment_bounds_of_lastCold_matching
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {γ ν κ w : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hγ : 0 < γ) (hν : 0 ≤ ν) (hκ : 0 < κ) (hδs : Summable δ)
    (hrs : Summable fun m => |r (dyadicLastColdSchedule G L M₀ (m + 1))|)
    (hS : ∀ β, S β = β - γ - ν / β + r β)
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
        (S (dyadicLastColdSchedule G L M₀ (m + 1))) (δ m)) :
    ∃ m₁ : ℕ, ∀ m, m₁ ≤ m →
      γ / 2 ≤ dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m ∧
      dyadicLastColdSchedule G L M₀ (m + 1) - dyadicLastColdSchedule G L M₀ m ≤
        3 * γ / 2 + ν / dyadicLastColdSchedule G L M₀ 0 := by
  have hM₀ : 0 < M₀ := NeZero.pos M₀
  set Lseq := dyadicLastColdSchedule G L M₀ with hLseq
  have hLpos : ∀ m, 0 < Lseq m := fun m => by
    have hN : 0 < 2 ^ m * M₀ := Nat.mul_pos (pow_pos two_pos m) hM₀
    exact lastColdOf_pos G L hN
  have hmono : Monotone Lseq := monotone_lastColdOf_dyadic G L hM₀
  have hSnn : ∀ m, m₀ ≤ m → 0 ≤ S (Lseq (m + 1)) := fun m hm =>
    nonneg_of_window_of_monotone hmono hm hw (hwin m hm)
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
  have hδlim : ∀ᶠ m in atTop, δ m < κ * γ / 12 :=
    hδs.tendsto_atTop_zero.eventually (eventually_lt_nhds (by positivity))
  have hrlim : ∀ᶠ m in atTop, |r (Lseq (m + 1))| < γ / 4 :=
    hrs.tendsto_atTop_zero.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨m₃, hm₃⟩ := eventually_atTop.mp (hδlim.and hrlim)
  refine ⟨max m₀ m₃, fun m hm => ?_⟩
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

/-- **The octave window of the last cold schedule.** Under the four clauses of the matching form,
from some `m₁` on and for every `k`, the last cold coupling `k` octaves up differs from the one at
`m` by at least `k γ / 2` and at most `k (3 γ / 2 + ν / L 0)`. -/
theorem lastCold_octave_window
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} [NeZero M₀]
    (S r : ℝ → ℝ) {γ ν κ w : ℝ} (δ : ℕ → ℝ) (m₀ : ℕ)
    (hγ : 0 < γ) (hν : 0 ≤ ν) (hκ : 0 < κ) (hδs : Summable δ)
    (hrs : Summable fun m => |r (dyadicLastColdSchedule G L M₀ (m + 1))|)
    (hS : ∀ β, S β = β - γ - ν / β + r β)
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
        (S (dyadicLastColdSchedule G L M₀ (m + 1))) (δ m)) :
    ∃ m₁ : ℕ, ∀ m, m₁ ≤ m → ∀ k : ℕ,
      (k : ℝ) * (γ / 2) ≤
        dyadicLastColdSchedule G L M₀ (m + k) - dyadicLastColdSchedule G L M₀ m ∧
      dyadicLastColdSchedule G L M₀ (m + k) - dyadicLastColdSchedule G L M₀ m ≤
        (k : ℝ) * (3 * γ / 2 + ν / dyadicLastColdSchedule G L M₀ 0) := by
  obtain ⟨m₁, hm₁⟩ := eventually_increment_bounds_of_lastCold_matching L S r δ m₀ hγ hν hκ hδs hrs
    hS hslope hwin hw htwo
  exact ⟨m₁, octave_window_of_increments hm₁⟩

end Aperanton.LastColdCouplingMovesBoundedlyPerOctave4D
