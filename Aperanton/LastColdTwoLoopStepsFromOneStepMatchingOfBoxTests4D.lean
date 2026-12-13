/-
  Aperanton.LastColdTwoLoopStepsFromOneStepMatchingOfBoxTests4D
  The assembly of S1 on the O(4) route: when the box test at depth m + 1 and a bare coupling
  is the box test at depth m and the one-step coupling up to eps_m, each box test crosses its
  bar at the last cold coupling with a slope bounded below, and the one-step coupling is the
  two-loop step up to r, the last cold couplings take two-loop steps with summable errors.
-/
import Aperanton.ClayCompleteWeldFromSummableTwoLoopStepsOfTheLastColdSchedule4D

set_option linter.style.header false

/-!
# The last cold couplings take two-loop steps when the box tests match one step apart

An exact blocking step carries the box test of a torus of side `2N` at the bare coupling `β` to the
box test of the blocked theory on the torus of side `N`; the blocked theory is Wilson's at the
one-step coupling `S(β)` up to corrections that the remaining blocking steps contract (Theorems 7.2
and 8.2 of OpenAI's *Sharp mass bounds for the two-dimensional O(4) model*, 2026-09-23). This module
proves the arithmetic that turns three such statements into the two-loop steps of the last cold
couplings `L m`:

* (one step) if `B (m + 1) (L (m + 1)) = bar = B m (L m)`, `B m` has slope at least `κ` on a window
  of half-width `w` about `L m`, `S (L (m + 1))` lies in that window and
  `|B (m + 1) (L (m + 1)) − B m (S (L (m + 1)))| ≤ ε m`, then `|S (L (m + 1)) − L m| ≤ ε m / κ`
  (`abs_step_sub_le_of_matching`);
* (two-loop step) if `S β = β − γ − ν/β + r β`, then
  `|L (m+1) − L m − γ − ν / L m| ≤ δ + |r (L (m+1))| + |ν| |L (m+1) − L m| / (L m · L (m+1))`
  whenever `|S (L (m + 1)) − L m| ≤ δ` (`abs_lastCold_twoLoop_step_le`);
* (summable) the error sequence is summable when `ε` and `|r (L (m+1))|` are, `L m ≥ c (m + 1)` and
  the increments are bounded, from some `m₀` on (`summable_lastColdError`);
* (finish line) with `L` the dyadic last cold schedule and `B m` the box test `swapDefect4D` at the
  side `2^m M₀`, the three statements give the three Clay-complete structures through root 1077
  (`clayComplete4D_of_lastCold_oneStep_matching`).
-/

set_option autoImplicit false

namespace Aperanton.LastColdTwoLoopStepsFromOneStepMatchingOfBoxTests4D

open Filter Topology

/-- **One step.** A crossing of the bar at both depths, a slope bound of the depth-`m` box test on
a window about `L m`, and the one-step matching at `L (m + 1)` place the one-step coupling of
`L (m + 1)` within `ε m / κ` of `L m`. -/
theorem abs_step_sub_le_of_matching {B : ℕ → ℝ → ℝ} {L : ℕ → ℝ} {S : ℝ → ℝ} {bar κ w : ℝ}
    {ε : ℕ → ℝ} {m : ℕ} (hκ : 0 < κ)
    (hcross_m : B m (L m) = bar) (hcross_m1 : B (m + 1) (L (m + 1)) = bar)
    (hslope : ∀ β β', |β - L m| ≤ w → |β' - L m| ≤ w → κ * |β - β'| ≤ |B m β - B m β'|)
    (hwin : |S (L (m + 1)) - L m| ≤ w)
    (hmatch : |B (m + 1) (L (m + 1)) - B m (S (L (m + 1)))| ≤ ε m) :
    |S (L (m + 1)) - L m| ≤ ε m / κ := by
  have hw0 : |L m - L m| ≤ w := by
    rw [sub_self, abs_zero]
    exact (abs_nonneg _).trans hwin
  have h1 := hslope (S (L (m + 1))) (L m) hwin hw0
  rw [hcross_m] at h1
  have h2 : |B m (S (L (m + 1))) - bar| ≤ ε m := by
    rw [← hcross_m1, abs_sub_comm]
    exact hmatch
  rw [le_div_iff₀ hκ]
  nlinarith [h1, h2]

/-- **The two-loop step.** With `S β = β − γ − ν/β + r β` and the one-step coupling of `L (m + 1)`
within `δ` of `L m`, the increment of the last cold coupling is the two-loop step up to
`δ + |r (L (m+1))| + |ν| |L (m+1) − L m| / (L m · L (m+1))`. -/
theorem abs_lastCold_twoLoop_step_le {L : ℕ → ℝ} {S r : ℝ → ℝ} {γ ν δ : ℝ} {m : ℕ}
    (hS : ∀ β, S β = β - γ - ν / β + r β)
    (hstep : |S (L (m + 1)) - L m| ≤ δ)
    (hLm : 0 < L m) (hLm1 : 0 < L (m + 1)) :
    |L (m + 1) - L m - γ - ν / L m| ≤
      δ + |r (L (m + 1))| + |ν| * |L (m + 1) - L m| / (L m * L (m + 1)) := by
  have hS' := hS (L (m + 1))
  have key : L (m + 1) - L m - γ - ν / L m =
      (S (L (m + 1)) - L m) + (ν / L (m + 1) - ν / L m) - r (L (m + 1)) := by
    rw [hS']; ring
  have hdiff : ν / L (m + 1) - ν / L m = -(ν * (L (m + 1) - L m) / (L m * L (m + 1))) := by
    field_simp
    ring
  have hb : |ν / L (m + 1) - ν / L m| = |ν| * |L (m + 1) - L m| / (L m * L (m + 1)) := by
    rw [hdiff, abs_neg, abs_div, abs_mul, abs_of_pos (mul_pos hLm hLm1)]
  have ha := abs_le.mp hstep
  have hb1 := neg_abs_le (ν / L (m + 1) - ν / L m)
  have hb2 := le_abs_self (ν / L (m + 1) - ν / L m)
  rw [hb] at hb1 hb2
  have hr1 := neg_abs_le (r (L (m + 1)))
  have hr2 := le_abs_self (r (L (m + 1)))
  rw [key, abs_le]
  constructor <;> linarith [ha.1, ha.2]

/-- The error sequence of the last cold two-loop steps: zero below `m₀`. -/
noncomputable def lastColdError (L : ℕ → ℝ) (r : ℝ → ℝ) (ν κ : ℝ) (ε : ℕ → ℝ) (m₀ : ℕ) (m : ℕ) :
    ℝ :=
  if m₀ ≤ m then ε m / κ + |r (L (m + 1))| + |ν| * |L (m + 1) - L m| / (L m * L (m + 1))
  else 0

/-- **Summability of the errors.** Summable `ε ≥ 0` and `|r (L (m + 1))|`, linear growth
`c (m + 1) ≤ L m` and bounded increments `|L (m + 1) − L m| ≤ D` from `m₀` on make the error
sequence summable. -/
theorem summable_lastColdError {L : ℕ → ℝ} {r : ℝ → ℝ} {ν κ c D : ℝ} {ε : ℕ → ℝ} {m₀ : ℕ}
    (hκ : 0 < κ) (hc : 0 < c) (hD : 0 ≤ D) (hε0 : ∀ m, 0 ≤ ε m) (hεs : Summable ε)
    (hrs : Summable fun m => |r (L (m + 1))|)
    (hgrow : ∀ m, m₀ ≤ m → c * ((m : ℝ) + 1) ≤ L m)
    (hinc : ∀ m, m₀ ≤ m → |L (m + 1) - L m| ≤ D) :
    Summable (lastColdError L r ν κ ε m₀) := by
  have hsq : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2 := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine h.congr fun m => ?_
    push_cast
    ring
  have hbound : Summable fun m : ℕ =>
      ε m / κ + |r (L (m + 1))| + |ν| * D / c ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) :=
    ((hεs.div_const κ).add hrs).add (hsq.mul_left _)
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hbound
  · unfold lastColdError
    split_ifs with hm
    · have hLm : 0 < L m := lt_of_lt_of_le (by positivity) (hgrow m hm)
      have hLm1 : 0 < L (m + 1) :=
        lt_of_lt_of_le (by positivity) (hgrow (m + 1) (by omega))
      have := hε0 m
      positivity
    · exact le_refl 0
  · unfold lastColdError
    split_ifs with hm
    · have hLm := hgrow m hm
      have hLm1 := hgrow (m + 1) (by omega)
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hpos : 0 < c * ((m : ℝ) + 1) := mul_pos hc hm1
      have hLmpos : 0 < L m := lt_of_lt_of_le hpos hLm
      have hpos1 : 0 < c * (((m + 1 : ℕ) : ℝ) + 1) := mul_pos hc (by positivity)
      have hLm1pos : 0 < L (m + 1) := lt_of_lt_of_le hpos1 hLm1
      have hprod : c ^ 2 * ((m : ℝ) + 1) ^ 2 ≤ L m * L (m + 1) := by
        have h1 : c * ((m : ℝ) + 1) ≤ L (m + 1) := by
          have : c * ((m : ℝ) + 1) ≤ c * (((m + 1 : ℕ) : ℝ) + 1) := by
            apply mul_le_mul_of_nonneg_left _ hc.le
            push_cast; linarith
          exact this.trans hLm1
        calc c ^ 2 * ((m : ℝ) + 1) ^ 2 = (c * ((m : ℝ) + 1)) * (c * ((m : ℝ) + 1)) := by ring
          _ ≤ L m * L (m + 1) :=
            mul_le_mul hLm h1 hpos.le hLmpos.le
      have hthird : |ν| * |L (m + 1) - L m| / (L m * L (m + 1)) ≤
          |ν| * D / c ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) := by
        have hnum : |ν| * |L (m + 1) - L m| ≤ |ν| * D :=
          mul_le_mul_of_nonneg_left (hinc m hm) (abs_nonneg _)
        have hden : 0 < c ^ 2 * ((m : ℝ) + 1) ^ 2 := by positivity
        calc |ν| * |L (m + 1) - L m| / (L m * L (m + 1))
            ≤ |ν| * D / (L m * L (m + 1)) :=
              div_le_div_of_nonneg_right hnum (mul_pos hLmpos hLm1pos).le
          _ ≤ |ν| * D / (c ^ 2 * ((m : ℝ) + 1) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) hden hprod
          _ = |ν| * D / c ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) := by
              rw [div_mul_div_comm, mul_one]
      linarith
    · have := hε0 m
      have h0 : 0 ≤ |ν| * D / c ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) := by positivity
      have h1 : 0 ≤ ε m / κ := div_nonneg this hκ.le
      have h2 := abs_nonneg (r (L (m + 1)))
      linarith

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

/-- **The finish line from the one-step matching of box tests.** With `L` the dyadic last cold
schedule, `B m` the box test `swapDefect4D` at the side `2^m M₀`, and from some `m₀` on: the box
test crosses the bar `1/80` at `L m` with slope at least `κ` on a window of half-width `w`, the
one-step coupling `S (L (m+1))` lies in that window, the box tests match one step apart up to a
summable `ε`, `S` is the two-loop step up to `r` with `|r (L (m+1))|` summable, `L` grows linearly
with bounded increments and sits above `c₁`; then the three Clay-complete structures hold, given
the weld's Layer 2A span and Layer 3B hypotheses. -/
theorem clayComplete4D_of_lastCold_oneStep_matching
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
    (hcross : ∀ m, m₀ ≤ m →
      swapDefect4D G L.carrier.wilsonPlaq (dyadicLastColdSchedule G L M₀ m) (2 ^ m * M₀) =
        1 / 80)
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
    (hfloor : ∀ m, m₀ ≤ m → faithfulOneLoopSlope F_sc ≤ dyadicLastColdSchedule G L M₀ m)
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
  set ν : ℝ := (51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2 with hν
  have hstep_pt : ∀ m, m₀ ≤ m →
      |Lseq (m + 1) - Lseq m - faithfulOneLoopSlope F_sc * Real.log 2 - ν / Lseq m| ≤
        lastColdError Lseq r ν κ ε m₀ m := by
    intro m hm
    have hone : |S (Lseq (m + 1)) - Lseq m| ≤ ε m / κ :=
      abs_step_sub_le_of_matching
        (B := fun m β => swapDefect4D G L.carrier.wilsonPlaq β (2 ^ m * M₀))
        (L := Lseq) (bar := 1 / 80) hκ (hcross m hm)
        (hcross (m + 1) (by omega)) (hslope m hm) (hwin m hm) (hmatch m hm)
    have hLm : 0 < Lseq m := lt_of_lt_of_le (by positivity) (hgrow m hm)
    have hLm1 : 0 < Lseq (m + 1) := lt_of_lt_of_le (by positivity) (hgrow (m + 1) (by omega))
    have h := abs_lastCold_twoLoop_step_le (L := Lseq) (S := S) (r := r)
      (γ := faithfulOneLoopSlope F_sc * Real.log 2) (ν := ν) hS hone hLm hLm1
    unfold lastColdError
    split_ifs
    exact h
  have hsum : Summable (lastColdError Lseq r ν κ ε m₀) :=
    summable_lastColdError hκ hc hD hε0 hεs hrs hgrow hinc
  have hfloor_ev : ∀ᶠ m : ℕ in atTop, faithfulOneLoopSlope F_sc ≤ Lseq m :=
    eventually_atTop.mpr ⟨m₀, fun m hm => hfloor m hm⟩
  have hstep_ev : ∀ᶠ m : ℕ in atTop,
      |Lseq (m + 1) - Lseq m - faithfulOneLoopSlope F_sc * Real.log 2 -
        ((51 / 121 : ℝ) * (faithfulOneLoopSlope F_sc) ^ 2 * Real.log 2) / Lseq m| ≤
          lastColdError Lseq r ν κ ε m₀ m :=
    eventually_atTop.mpr ⟨m₀, fun m hm => hstep_pt m hm⟩
  exact clayComplete4D_of_lastCold_forward_twoLoop_summable_steps L F_sc hplaq hcR hℓ
    (lastColdError Lseq r ν κ ε m₀) hsum hfloor_ev hstep_ev hlayer2A_span hlayer3B_cf

end Aperanton.LastColdTwoLoopStepsFromOneStepMatchingOfBoxTests4D
