/-
  Aperanton.LastColdWindowFromTheMonotoneBoxTest4D
  The window clause of the matching form follows from the monotonicity of the box test in the
  coupling: a coupling whose box test is close to the bar lies in the window where the slope
  holds, and the two-ladder matching makes it close.
-/
import Aperanton.LastColdOneStepSignFromTheWindow4D

set_option linter.style.header false

/-!
# The window from the monotone box test

* `abs_sub_le_of_monotoneOn_of_slope`: let `B` be nondecreasing on `[lo, ∞)` with
  `κ |β - β'| ≤ |B β - B β'|` on the window `|β - L| ≤ w`, `lo ≤ L - w`. If `x ≥ lo` and
  `|B x - B L| < κ w`, then `|x - L| ≤ w`: outside the window the function is already `κ w` away
  from its value at `L`.
* `clayComplete4D_of_lastCold_twoLadder_matching_monotone`: the finish line of the matching form
  with the window clause replaced by the monotonicity of the box test of each side on the
  nonnegative couplings and the sign of the one-step coupling. The two-ladder matching and the
  exact bar give `|B_m (S (L (m + 1))) - B_m (L m)| ≤ 3 δ m`, which is below `κ w` from some `m`
  on because `δ` is summable; the window follows, and root 1087 concludes.
-/

namespace Aperanton.LastColdWindowFromTheMonotoneBoxTest4D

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

/-- **The window from monotonicity.** A function nondecreasing on `[lo, ∞)` with slope at least `κ`
on the window of half-width `w` about `L` takes, at every `x ≥ lo` outside the window, a value at
least `κ w` away from its value at `L`. -/
theorem abs_sub_le_of_monotoneOn_of_slope {B : ℝ → ℝ} {lo L w κ x : ℝ} (hw : 0 ≤ w)
    (hmono : MonotoneOn B (Set.Ici lo)) (hlo : lo ≤ L - w) (hx : lo ≤ x)
    (hslope : ∀ β β', |β - L| ≤ w → |β' - L| ≤ w → κ * |β - β'| ≤ |B β - B β'|)
    (hclose : |B x - B L| < κ * w) : |x - L| ≤ w := by
  by_contra hcon
  rw [not_le] at hcon
  have hLlo : lo ≤ L := by linarith
  rcases lt_abs.mp hcon with h | h
  · have h1 : B (L + w) ≤ B x :=
      hmono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr hx) (by linarith)
    have h2 : B L ≤ B (L + w) :=
      hmono (Set.mem_Ici.mpr hLlo) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    have h3 := hslope (L + w) L (by rw [add_sub_cancel_left, abs_of_nonneg hw]) (by simp [hw])
    rw [add_sub_cancel_left, abs_of_nonneg hw,
      abs_of_nonneg (by linarith : 0 ≤ B (L + w) - B L)] at h3
    have h4 := (abs_lt.mp hclose).2
    linarith
  · have h1 : B x ≤ B (L - w) :=
      hmono (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hlo) (by linarith)
    have h2 : B (L - w) ≤ B L :=
      hmono (Set.mem_Ici.mpr hlo) (Set.mem_Ici.mpr hLlo) (by linarith)
    have h3 := hslope L (L - w) (by simp [hw])
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hw])
    rw [sub_sub_cancel, abs_of_nonneg hw,
      abs_of_nonneg (by linarith : 0 ≤ B L - B (L - w))] at h3
    have h4 := (abs_lt.mp hclose).1
    linarith

/-- **The finish line of the matching form, the window derived.** From some `m₀` on: the slope of
the box test on a window of half-width `w`, `0 < w ≤ L m₀`, about the last cold coupling; the box
test of each side nondecreasing on the nonnegative couplings; the sign of the one-step coupling;
its two-loop form with a summable remainder; and the two-ladder base data with a summable
oscillation; together with the weld's Layer 2A span and Layer 3B hypotheses. The window clause is
not asked: it holds from some `m` on. -/
theorem clayComplete4D_of_lastCold_twoLadder_matching_monotone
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
  have hLpos : ∀ m, 0 < dyadicLastColdSchedule G L M₀ m := fun m =>
    lastColdOf_pos G L (Nat.mul_pos (pow_pos two_pos m) hM₀)
  have hLmono : Monotone (dyadicLastColdSchedule G L M₀) := monotone_lastColdOf_dyadic G L hM₀
  have hmatch : ∀ m, m₀ ≤ m →
      |swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ (m + 1))
          (2 ^ (m + 1) * M₀) -
        swapDefect4D G L.carrier.wilsonPlaq (S (dyadicLastColdSchedule G L M₀ (m + 1)))
          (2 ^ m * M₀)| ≤ 3 * δ m :=
    fun m hm => abs_swapDefect4D_oneStep_le_of_twoLadderBaseData G
      L.carrier.continuous_wilsonPlaq m (hLpos (m + 1)).le (hSnn m hm) (htwo m hm)
  have hδlim : ∀ᶠ m in atTop, δ m < κ * w / 3 :=
    hδs.tendsto_atTop_zero.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp hδlim
  have hwin : ∀ m, max m₀ m₁ ≤ m →
      |S (dyadicLastColdSchedule G L M₀ (m + 1)) - dyadicLastColdSchedule G L M₀ m| ≤ w := by
    intro m hm
    have hm0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm1 : m₁ ≤ m := le_trans (le_max_right _ _) hm
    have hbar := swapDefect4D_dyadicLastCold_eq_bar L hM₀ m
    have hbar' := swapDefect4D_dyadicLastCold_eq_bar L hM₀ (m + 1)
    have hwL : w ≤ dyadicLastColdSchedule G L M₀ m := le_trans hw (hLmono hm0)
    refine abs_sub_le_of_monotoneOn_of_slope
      (B := fun β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀)) hw0.le (hmono m hm0)
      (by linarith) (hSnn m hm0) (hslope m hm0) ?_
    have h1 := hmatch m hm0
    rw [hbar', ← hbar, abs_sub_comm] at h1
    have h2 := hm₁ m hm1
    calc _ ≤ 3 * δ m := h1
      _ < κ * w := by linarith
  exact clayComplete4D_of_lastCold_twoLadder_matching_four_clauses L F_sc hplaq hcR hℓ S r δ
    (max m₀ m₁) hκ hδ0 hδs hrs hS (fun m hm => hslope m (le_trans (le_max_left _ _) hm)) hwin
    (le_trans hw (hLmono (le_max_left _ _)))
    (fun m hm => htwo m (le_trans (le_max_left _ _) hm)) (@hlayer2A_span) hlayer3B_cf

end Aperanton.LastColdWindowFromTheMonotoneBoxTest4D
