/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.RelativeSlopeAlongTheTiltOfTheStapledStepAndRatesPaidByADepth4D
import Aperanton.ColdOrbitOfTheWilsonComparison4D
import Aperanton.FifteenDoublesOfABoxAndTheBarOneTenth4D
import Aperanton.EndTheoremOfSU2OnTheAnnulusMomentsAndStressExcessFromTheFormsOfTheFirstPremise4D

/-!
# A cold sequence from summable relative rates of the slope along the tilt, on the two-loop orbit

Namespace `Aperanton.ColdSequenceFromSummableRelativeRatesAlongTheTilt4D`.

`A(β; N) = swapDefect4D G F.wilsonPlaq β N` for a faithful carrier `F`, and `x_j` is the `j`-th
point of the orbit of a coupling `x > 0` under the explicit two-loop step of the carrier. The
tilt of the stapled step from `x_j` on the side `N` to `x_{j+1}` on the side `2N` has a
comparison `D(t)` with `D(0) = A(x_j; N)` and `D(1) = A(x_{j+1}; 2N)` (root 1472). The
statement `RelativeSlopeBoundAtCold G s a b β κ ū N` of that root asks, at the tilts `t` of
`[0, 1)` where `D(t) > 0` and `1 - exp (-D(t)) ≤ ū`, that the slope of the tilt is at most
`κ relRate (D(t))`, `relRate D = (exp D - 1) log (1 / (1 - exp (-D)))`. In the reading
`u = 1 - exp (-D)` this is `u' ≤ κ u log (1 / u)`: a slope relative to the comparison and its
logarithm, the form of the response of a cold box to a change of the weight.

The walks of the library that take this bound pay a rate by a depth: they give cold boxes at
unbounded couplings and no rate of the couplings in the side. Here the rates are summable along
the orbit, and the conclusion is the cold sequence with summable two-loop steps (the hinge of
root 1235), with which root 2492 gives a cold two-loop schedule.

## The statements
* `one_sub_exp_neg_le`, `le_exp_mul_one_sub_exp_neg`, `exp_le_of_one_sub_exp_neg_le`,
  `le_one_seventy_ninth_of_one_sub_exp_neg_le`, `one_sub_exp_neg_double_le`,
  `le_eightieth_of_double`, `le_zero_of_forall_le_rpow`: real numbers. `1 - exp (-a) ≤ a`;
  `a ≤ exp a (1 - exp (-a))`; `1 - exp (-a) ≤ c < 1` gives `exp a ≤ 1 / (1 - c)`;
  `1 - exp (-a) ≤ 1/80` gives `a ≤ 1/79`; the doubling law `a₂ ≤ (19/2) a²` under `21/200`
  gives `1 - exp (-a₂) ≤ 40 (1 - exp (-a))²` where `1 - exp (-a) ≤ 1/60`; `0 ≤ a ≤ 1/79` and
  `a₂ ≤ (19/2) a²` give `a₂ ≤ 1/80`; a number at most `w ^ ρ` for every `0 < w ≤ c` is at most
  zero.
* `expReading F β N = 1 - exp (-A(β; N))`, with `expReading_nonneg`, `expReading_le`,
  `swapDefect4D_le_of_expReading_le` (a reading at most `1/80` gives `A ≤ 1/79`),
  `expReading_double_le` (the doubling law of root 2459 in this reading, with the factor `40`
  under `1/60`) and `expReading_step` (one rung: the step of root 1472 on the orbit).
* `coldSequence_of_summable_relative_rates_along_the_orbit`: THE HINGE FROM SUMMABLE RELATIVE
  RATES. Let the box of the side `M₀ > 0` be cold at `x > 0`. Let `κ j ≥ 0` have partial sums
  at most `S`, let `S < S'` and `(1/80) ^ exp (-S') ≤ ū`. If on every base side `2 ^ r M₀` and
  at every rung `j` at which the box of the side `2 ^ j (2 ^ r M₀)` reads at most `1/79` at
  `x_j`, some sharpness `a` has `RelativeSlopeBoundAtCold` with the rate `κ j` and the bar `ū`
  for the step from `x_j` on that side to `x_{j+1}` on the doubled side, then on some base side
  `2 ^ r M₀` the orbit from `x` is cold and `ColdSequenceWithSummableTwoLoopSteps F (2 ^ r M₀)`
  holds.
* `su2_window_entry_box`: for SU(2) one side `M₀ > 0` is cold at every coupling
  `0 ≤ x ≤ 241/2000`, in the letters of the carrier (root 1260, the entry box from the
  decimation bound).
* `su2_exists_coldSchedule_of_summable_relative_rates`,
  `su2_complete_of_summable_relative_rates_annulus_orders_steps_and_stress_excess`: for SU(2),
  from a cold box at `x > 0` and the bound with summable rates along the orbit of `x`: a base
  side, a first coupling and corrections with `ColdSchedule` of the carrier; and with the bundle
  of root 2489 and the tower statement at every cold two-loop schedule, the three structures of
  the finish line.

## The constant at the values its hypotheses force
The bar `ū` has to be at least `(1/80) ^ exp (-S')`: `0.0190` at `S' = 1/10`, `0.1995` at
`S' = 1`, `0.5526` at `S' = 2`. The rates enter through the powers `exp (-κ j)`, whose products
are at least `exp (-S')`; the proof takes a base side `2 ^ (r + 1) M₀` with
`(1/2) ^ (2 ^ r) < (1/80) ^ exp S'`: `r = 3` for `S'` near zero, `r = 5` at `S' = 1`. A slope of
the form `-(m'/m) u log (2/u)` (a comparison `u = 2 exp (-m N)` whose rate `m` moves along the
tilt) has the rate `κ` equal to the relative speed of `m`, so the hypothesis asks that the
relative changes of the rate along the tilts of the rungs have a finite sum.

## The controls
The rates `κ j = 0` are admitted: the hypothesis then asks that the comparison does not rise
along the tilt where it is positive and under the bar. If every box reads above `1/80` at every
coupling from some coupling on, no orbit is cold (`no_cold_orbit_of_terminal_hot`, root 1367),
so the hypothesis fails there on every base side at some rung. The bound is asked only at the
rungs where the box reads at most `1/79`, and only at the tilts under the bar `ū`.

## The field it works towards
The hypothesis `hseq` of `su2_exists_coldSchedule_of_coldSequence` (root 2492), with it the
first premise `ColdSchedule` of the end theorems of SU(2); FROM the bound of the slope of the
tilt relative to the comparison at the rungs of one orbit, with summable rates, which is a
hypothesis.

The module was entered before its probe and its forged claim were run; the list of the roots
that owe them is `hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Aperanton.ColdSequenceFromSummableRelativeRatesAlongTheTilt4D

open Filter Topology MeasureTheory
open scoped InnerProductSpace Matrix
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.MeanSubtractedTunedTowerStressAndWeibullLayer3BWeld4D
open Aperanton.SignedWilsonIntervals4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
  (ColdSequenceWithSummableTwoLoopSteps carrierTwoLoopStep)
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
  (iterate_carrierTwoLoopStep_pos su2_entry_box_of_decimation)
open Aperanton.ColdBoxesAlongTheOrbitAtEverySize4D (ColdAlongTheOrbit orbitReading)
open Aperanton.ColdOrbitOfTheWilsonComparison4D
  (existsColdOrbit_of_powerTolerantStep coldSequence_of_coldAlongTheOrbit)
open Aperanton.RelativeSlopeAlongTheTiltOfTheStapledStepAndRatesPaidByADepth4D
  (RelativeSlopeBoundAtCold one_sub_exp_neg_swapDefect4D_le_rpow_of_relativeSlopeBoundAtCold)
open Aperanton.CompleteTheoryFromColdChainsOfTheHierarchyAtUnboundedCouplingsAndTheSandwich4D
  (su2DefCarrier)
open Aperanton.EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D
  (CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp)
open Aperanton.EndTheoremOfSU2OnAnnulusMomentsFromFormsOfFirstPremise4D
  (su2_exists_coldSchedule_of_coldSequence
    su2_complete_of_exists_coldSchedule_annulus_orders_steps_and_stress_excess)

noncomputable section

/-! ## Section 1. Real numbers: the reading `1 - exp (-a)` -/

/-- `1 - exp (-a) ≤ a`. -/
theorem one_sub_exp_neg_le (a : ℝ) : 1 - Real.exp (-a) ≤ a := by
  have h := Real.add_one_le_exp (-a)
  linarith

/-- `a ≤ exp a * (1 - exp (-a))`. -/
theorem le_exp_mul_one_sub_exp_neg (a : ℝ) : a ≤ Real.exp a * (1 - Real.exp (-a)) := by
  have h1 : Real.exp a * Real.exp (-a) = 1 := by
    rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos a).ne']
  have h2 := Real.add_one_le_exp a
  have h3 : Real.exp a * (1 - Real.exp (-a)) = Real.exp a - 1 := by
    rw [mul_sub, mul_one, h1]
  linarith

/-- From `1 - exp (-a) ≤ c < 1`: `exp a ≤ 1 / (1 - c)`. -/
theorem exp_le_of_one_sub_exp_neg_le {a c : ℝ} (hc : c < 1) (h : 1 - Real.exp (-a) ≤ c) :
    Real.exp a ≤ 1 / (1 - c) := by
  have h1 : 0 < 1 - c := by linarith
  have h2 : 1 - c ≤ Real.exp (-a) := by linarith
  have h3 : Real.exp a * Real.exp (-a) = 1 := by
    rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos a).ne']
  rw [le_div_iff₀ h1]
  calc Real.exp a * (1 - c) ≤ Real.exp a * Real.exp (-a) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos a).le
    _ = 1 := h3

/-- From `1 - exp (-a) ≤ 1/80`: `a ≤ 1/79`. -/
theorem le_one_seventy_ninth_of_one_sub_exp_neg_le {a : ℝ} (h : 1 - Real.exp (-a) ≤ 1 / 80) :
    a ≤ 1 / 79 := by
  have hexp : Real.exp a ≤ 1 / (1 - 1 / 80) := exp_le_of_one_sub_exp_neg_le (by norm_num) h
  have h3 : (1 / (1 - 1 / 80) : ℝ) = 80 / 79 := by norm_num
  rw [h3] at hexp
  have h2 := Real.add_one_le_exp a
  linarith

/-- **The doubling law in the reading `1 - exp (-a)`.** For `a ≥ 0` with
`1 - exp (-a) ≤ 1/60`, and a number `a₂` that is at most `(19/2) a²` whenever `a < 21/200`:
`1 - exp (-a₂) ≤ 40 (1 - exp (-a))²`. -/
theorem one_sub_exp_neg_double_le {a a₂ : ℝ} (ha : 0 ≤ a) (h : 1 - Real.exp (-a) ≤ 1 / 60)
    (hd : a < 21 / 200 → a₂ ≤ 19 / 2 * a ^ 2) :
    1 - Real.exp (-a₂) ≤ 40 * (1 - Real.exp (-a)) ^ 2 := by
  have hU0 : 0 ≤ 1 - Real.exp (-a) := by
    have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    linarith
  have hexp : Real.exp a ≤ 1 / (1 - 1 / 60) := exp_le_of_one_sub_exp_neg_le (by norm_num) h
  have h3 : (1 / (1 - 1 / 60) : ℝ) = 60 / 59 := by norm_num
  rw [h3] at hexp
  have hAU : a ≤ 60 / 59 * (1 - Real.exp (-a)) :=
    (le_exp_mul_one_sub_exp_neg a).trans (mul_le_mul_of_nonneg_right hexp hU0)
  have hd' : a₂ ≤ 19 / 2 * a ^ 2 := hd (by linarith)
  have hsq : a ^ 2 ≤ (60 / 59 * (1 - Real.exp (-a))) ^ 2 := pow_le_pow_left₀ ha hAU 2
  have h5 : (60 / 59 * (1 - Real.exp (-a))) ^ 2 = 3600 / 3481 * (1 - Real.exp (-a)) ^ 2 := by
    ring
  rw [h5] at hsq
  have h6 : 0 ≤ (1 - Real.exp (-a)) ^ 2 := sq_nonneg _
  have h2 := one_sub_exp_neg_le a₂
  linarith

/-- A number at most `(19/2) a²` with `0 ≤ a ≤ 1/79` is at most `1/80`. -/
theorem le_eightieth_of_double {a a₂ : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 79)
    (hd : a₂ ≤ 19 / 2 * a ^ 2) : a₂ ≤ 1 / 80 := by
  have hsq : a ^ 2 ≤ (1 / 79 : ℝ) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have h1 : (19 / 2 : ℝ) * (1 / 79) ^ 2 ≤ 1 / 80 := by norm_num
  have h2 : (19 / 2 : ℝ) * a ^ 2 ≤ 19 / 2 * (1 / 79) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by norm_num)
  linarith

/-- A number that is at most `w ^ ρ` for every `0 < w ≤ c`, with `ρ > 0` and `c > 0`, is at
most zero. -/
theorem le_zero_of_forall_le_rpow {v ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (h : ∀ w : ℝ, 0 < w → w ≤ c → v ≤ w ^ ρ) : v ≤ 0 := by
  refine not_lt.mp fun hv ↦ ?_
  have hv2 : 0 < v / 2 := half_pos hv
  have hw0 : 0 < min c ((v / 2) ^ (1 / ρ)) := lt_min hc (Real.rpow_pos_of_pos hv2 _)
  have hk := h _ hw0 (min_le_left _ _)
  have h3 : (min c ((v / 2) ^ (1 / ρ))) ^ ρ ≤ ((v / 2) ^ (1 / ρ)) ^ ρ :=
    Real.rpow_le_rpow hw0.le (min_le_right _ _) hρ.le
  have h4 : ((v / 2) ^ (1 / ρ)) ^ ρ = v / 2 := by
    rw [← Real.rpow_mul hv2.le, one_div_mul_cancel hρ.ne', Real.rpow_one]
  linarith

/-! ## Section 2. The reading `1 - exp (-A)` of the comparison of a carrier -/

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

variable (F : FaithfulGaugeCarrier G d)

/-- The reading `1 - exp (-A(β; N))` of the comparison of a faithful carrier. -/
def expReading (β : ℝ) (N : ℕ) : ℝ := 1 - Real.exp (-swapDefect4D G F.wilsonPlaq β N)

/-- The reading is not negative. -/
theorem expReading_nonneg (β : ℝ) (N : ℕ) : 0 ≤ expReading F β N := by
  unfold expReading
  have hA0 : 0 ≤ swapDefect4D G F.wilsonPlaq β N :=
    (interfaceICrit_swapDefect4D_char G F.rep).hA_nonneg β N
  have h1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA0)
  linarith

/-- The reading is at most the comparison. -/
theorem expReading_le (β : ℝ) (N : ℕ) : expReading F β N ≤ swapDefect4D G F.wilsonPlaq β N :=
  one_sub_exp_neg_le (swapDefect4D G F.wilsonPlaq β N)

/-- A reading at most `1/80` gives a comparison at most `1/79`. -/
theorem swapDefect4D_le_of_expReading_le {β : ℝ} {N : ℕ} (h : expReading F β N ≤ 1 / 80) :
    swapDefect4D G F.wilsonPlaq β N ≤ 1 / 79 :=
  le_one_seventy_ninth_of_one_sub_exp_neg_le (a := swapDefect4D G F.wilsonPlaq β N) h

/-- **The doubling law in the reading.** A reading at most `1/60` is at most forty times its
square on the doubled side (the law `19/2` under `21/200` of root 2459). -/
theorem expReading_double_le (β : ℝ) (N : ℕ) (h : expReading F β N ≤ 1 / 60) :
    expReading F β (2 * N) ≤ 40 * expReading F β N ^ 2 :=
  one_sub_exp_neg_double_le (a := swapDefect4D G F.wilsonPlaq β N)
    (a₂ := swapDefect4D G F.wilsonPlaq β (2 * N))
    ((interfaceICrit_swapDefect4D_char G F.rep).hA_nonneg β N) h
    (fun hlt ↦ Aperanton.FifteenDoubles4D.swapDefect4D_double_le G F.rep β N hlt)

/-- **One rung in the reading.** For `x > 0`, a rung `j`, a side `N`, `κ < κ'`, `0 ≤ κ'`,
`0 < w < 1` with the reading of the box of the side `N` at `x_j` at most `w` and
`w ^ exp (-κ') ≤ ū`: the bound of the slope of the tilt relative to the comparison, with the
rate `κ` on the tilts under `ū`, for the stapled step from `x_j` on the side `N` to `x_{j+1}`
on the side `2N`, gives the reading of the box of the side `2N` at `x_{j+1}` at most
`w ^ exp (-κ')`. -/
theorem expReading_step {x : ℝ} (hx : 0 < x) (a : ℝ) {κ κ' ū w : ℝ} (hκ : κ < κ')
    (hκ' : 0 ≤ κ') (hw0 : 0 < w) (hw1 : w < 1) (j N : ℕ) [NeZero N]
    (hcold : expReading F ((carrierTwoLoopStep F)^[j] x) N ≤ w)
    (hū : w ^ Real.exp (-κ') ≤ ū)
    (hbnd : RelativeSlopeBoundAtCold G F.wilsonPlaq a ((carrierTwoLoopStep F)^[j] x)
      ((carrierTwoLoopStep F)^[j + 1] x) κ ū N) :
    expReading F ((carrierTwoLoopStep F)^[j + 1] x) (2 * N) ≤ w ^ Real.exp (-κ') := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  exact one_sub_exp_neg_swapDefect4D_le_rpow_of_relativeSlopeBoundAtCold G hs a
    (iterate_carrierTwoLoopStep_pos F hx (j + 1)).le (iterate_carrierTwoLoopStep_pos F hx j).le
    hκ hκ' hw0 hw1 N hcold hū hbnd

/-! ## Section 3. The hinge from summable relative rates -/

/-- **THE HINGE FROM SUMMABLE RELATIVE RATES OF THE SLOPE ALONG THE TILT.** For a faithful
carrier `F`, let the box of the side `M₀ > 0` be cold at `x > 0`. Let `κ j ≥ 0` have partial
sums at most `S`, let `S < S'` and `(1/80) ^ exp (-S') ≤ ū`. If on every base side `2 ^ r * M₀`
and at every rung `j` at which the box of the side `2 ^ j * (2 ^ r * M₀)` reads at most `1/79`
at the `j`-th coupling of the orbit of `x` under the explicit two-loop step, some sharpness `a`
has the bound of the slope of the tilt relative to the comparison, with the rate `κ j` on the
tilts under `ū`, for the stapled step from that coupling on that side to the next coupling on
the doubled side, then on some base side `2 ^ r * M₀` the orbit from `x` is cold and
`ColdSequenceWithSummableTwoLoopSteps F (2 ^ r * M₀)` holds. -/
theorem coldSequence_of_summable_relative_rates_along_the_orbit {x : ℝ} (hx : 0 < x)
    {M₀ : ℕ} (hM₀ : 0 < M₀) (h0 : swapDefect4D G F.wilsonPlaq x M₀ ≤ 1 / 80)
    {κ : ℕ → ℝ} {S S' ū : ℝ} (hκ : ∀ j, 0 ≤ κ j)
    (hS : ∀ n, ∑ i ∈ Finset.range n, κ i ≤ S) (hSS' : S < S')
    (hū : (1 / 80 : ℝ) ^ Real.exp (-S') ≤ ū)
    (hstep : ∀ (r j : ℕ) [NeZero (2 ^ j * (2 ^ r * M₀))],
      swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x) (2 ^ j * (2 ^ r * M₀)) ≤
          1 / 79 →
        ∃ a : ℝ, RelativeSlopeBoundAtCold G F.wilsonPlaq a ((carrierTwoLoopStep F)^[j] x)
          ((carrierTwoLoopStep F)^[j + 1] x) (κ j) ū (2 ^ j * (2 ^ r * M₀))) :
    ∃ r : ℕ,
      ColdAlongTheOrbit (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F) (2 ^ r * M₀) x ∧
        ColdSequenceWithSummableTwoLoopSteps F (2 ^ r * M₀) := by
  -- rates strictly above the given ones, with partial sums at most `S'`
  obtain ⟨κ', hκ'def⟩ : ∃ κ' : ℕ → ℝ, ∀ j, κ' j = κ j + (S' - S) * (1 / 2 : ℝ) ^ (j + 1) :=
    ⟨fun j ↦ κ j + (S' - S) * (1 / 2 : ℝ) ^ (j + 1), fun _ ↦ rfl⟩
  have hgap : 0 < S' - S := by linarith
  have hκκ' : ∀ j, κ j < κ' j := by
    intro j
    have h1 : 0 < (S' - S) * (1 / 2 : ℝ) ^ (j + 1) := mul_pos hgap (by positivity)
    rw [hκ'def j]
    linarith
  have hκ'0 : ∀ j, 0 ≤ κ' j := fun j ↦ ((hκ j).trans_lt (hκκ' j)).le
  have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := by
    intro n
    have h1 := sum_geometric_two_le n
    have e : ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) =
        1 / 2 * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e]
    linarith
  have hS' : ∀ n, ∑ i ∈ Finset.range n, κ' i ≤ S' := by
    intro n
    have e : ∑ i ∈ Finset.range n, κ' i =
        ∑ i ∈ Finset.range n, κ i +
          (S' - S) * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hκ'def i
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left (hgeom n) hgap.le
    linarith [hS n]
  have hκ'_le : ∀ j, κ' j ≤ S' := by
    intro j
    have h1 : κ' j ≤ ∑ i ∈ Finset.range (j + 1), κ' i :=
      Finset.single_le_sum (f := κ') (fun i _ ↦ hκ'0 i) (Finset.self_mem_range_succ j)
    exact h1.trans (hS' (j + 1))
  -- the powers of the rungs
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℕ → ℝ, ∀ j, ρ j = Real.exp (-κ' j) :=
    ⟨fun j ↦ Real.exp (-κ' j), fun _ ↦ rfl⟩
  have hρ_pos : ∀ j, 0 < ρ j := fun j ↦ by
    rw [hρdef j]
    exact Real.exp_pos _
  have hρ_le : ∀ j, ρ j ≤ 1 := fun j ↦ by
    rw [hρdef j]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hκ'0 j))
  have hθ_le : ∀ n, Real.exp (-S') ≤ ∏ i ∈ Finset.range n, ρ i := by
    intro n
    have e : ∏ i ∈ Finset.range n, ρ i = Real.exp (-∑ i ∈ Finset.range n, κ' i) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ hρdef i
    rw [e]
    exact Real.exp_le_exp.mpr (neg_le_neg (hS' n))
  -- one rung, in the reading `1 - exp (-A)`
  have hstep' : ∀ r j : ℕ,
      orbitReading (expReading F) (faithfulOneLoopSlope F) (2 ^ r * M₀) x j ≤ 1 / 80 →
        orbitReading (expReading F) (faithfulOneLoopSlope F) (2 ^ r * M₀) x (j + 1) ≤
          (fun _ : ℕ ↦ (1 : ℝ)) j *
            (orbitReading (expReading F) (faithfulOneLoopSlope F) (2 ^ r * M₀) x j) ^
              (ρ j) := by
    intro r j hc
    have hN : 0 < 2 ^ j * (2 ^ r * M₀) :=
      Nat.mul_pos (pow_pos two_pos j) (Nat.mul_pos (pow_pos two_pos r) hM₀)
    have : NeZero (2 ^ j * (2 ^ r * M₀)) := ⟨hN.ne'⟩
    have hside : 2 ^ (j + 1) * (2 ^ r * M₀) = 2 * (2 ^ j * (2 ^ r * M₀)) := by ring
    have hU : expReading F ((carrierTwoLoopStep F)^[j] x) (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 80 :=
      hc
    obtain ⟨a, hbnd⟩ := hstep r j (swapDefect4D_le_of_expReading_le F hU)
    have key : ∀ w : ℝ, 0 < w → w ≤ 1 / 80 →
        expReading F ((carrierTwoLoopStep F)^[j] x) (2 ^ j * (2 ^ r * M₀)) ≤ w →
        expReading F ((carrierTwoLoopStep F)^[j + 1] x) (2 * (2 ^ j * (2 ^ r * M₀))) ≤
          w ^ ρ j := by
      intro w hw0 hw80 hle
      have hw1 : w < 1 := by linarith
      have h1 : w ^ Real.exp (-κ' j) ≤ (1 / 80 : ℝ) ^ Real.exp (-κ' j) :=
        Real.rpow_le_rpow hw0.le hw80 (Real.exp_pos _).le
      have h2 : (1 / 80 : ℝ) ^ Real.exp (-κ' j) ≤ (1 / 80 : ℝ) ^ Real.exp (-S') :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          (Real.exp_le_exp.mpr (neg_le_neg (hκ'_le j)))
      rw [hρdef j]
      exact expReading_step F hx a (hκκ' j) (hκ'0 j) hw0 hw1 j (2 ^ j * (2 ^ r * M₀)) hle
        (h1.trans (h2.trans hū)) hbnd
    change expReading F ((carrierTwoLoopStep F)^[j + 1] x) (2 ^ (j + 1) * (2 ^ r * M₀)) ≤
      1 * expReading F ((carrierTwoLoopStep F)^[j] x) (2 ^ j * (2 ^ r * M₀)) ^ ρ j
    rw [hside, one_mul]
    rcases (expReading_nonneg F ((carrierTwoLoopStep F)^[j] x)
      (2 ^ j * (2 ^ r * M₀))).lt_or_eq with hpos | hzero
    · exact key _ hpos hU le_rfl
    · rw [← hzero, Real.zero_rpow (hρ_pos j).ne']
      exact le_zero_of_forall_le_rpow (hρ_pos j) (by norm_num : (0 : ℝ) < 1 / 80)
        (fun w hw0 hw80 ↦ key w hw0 hw80 (by rw [← hzero]; exact hw0.le))
  -- a cold orbit in the reading, on some base side
  have hU0 : expReading F x M₀ ≤ 1 / 80 := (expReading_le F x M₀).trans h0
  obtain ⟨r, hr⟩ := existsColdOrbit_of_powerTolerantStep (A := expReading F)
    (c₁ := faithfulOneLoopSlope F) (K := fun _ ↦ (1 : ℝ)) (P := 1)
    (fun β N ↦ expReading_nonneg F β N) (fun β N h ↦ expReading_double_le F β N h) hU0
    (Real.exp_pos (-S')) hρ_pos hρ_le (fun _ ↦ le_rfl) hθ_le (fun n ↦ by simp) hstep'
  -- the comparison itself is cold on the doubled base side
  have hcoldA : ColdAlongTheOrbit (swapDefect4D G F.wilsonPlaq) (faithfulOneLoopSlope F)
      (2 ^ (r + 1) * M₀) x := by
    intro j
    have hU : expReading F ((carrierTwoLoopStep F)^[j] x) (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 80 :=
      hr j
    have hA79 := swapDefect4D_le_of_expReading_le F hU
    have hA0 : 0 ≤ swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
        (2 ^ j * (2 ^ r * M₀)) := (interfaceICrit_swapDefect4D_char G F.rep).hA_nonneg _ _
    have hlt : swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
        (2 ^ j * (2 ^ r * M₀)) < 21 / 200 := by linarith
    have hd : swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
        (2 * (2 ^ j * (2 ^ r * M₀))) ≤
        19 / 2 * swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
          (2 ^ j * (2 ^ r * M₀)) ^ 2 :=
      Aperanton.FifteenDoubles4D.swapDefect4D_double_le G F.rep
        ((carrierTwoLoopStep F)^[j] x) (2 ^ j * (2 ^ r * M₀)) hlt
    have hside : 2 ^ j * (2 ^ (r + 1) * M₀) = 2 * (2 ^ j * (2 ^ r * M₀)) := by ring
    change swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[j] x)
      (2 ^ j * (2 ^ (r + 1) * M₀)) ≤ 1 / 80
    rw [hside]
    exact le_eightieth_of_double hA0 hA79 hd
  exact ⟨r + 1, hcoldA, coldSequence_of_coldAlongTheOrbit F
    (Nat.mul_pos (pow_pos two_pos (r + 1)) hM₀) hx hcoldA⟩

/-! ## Section 4. SU(2) -/

/-- **The entry box of SU(2), in the letters of the carrier.** One side `M₀ > 0` is cold at
every coupling `0 ≤ x ≤ 241/2000` (root 1260, the entry box from the decimation bound). -/
theorem su2_window_entry_box :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 241 / 2000 →
      swapDefect4D SU2Group su2DefCarrier.wilsonPlaq x M₀ ≤ 1 / 80 := by
  obtain ⟨j, hj⟩ := su2_entry_box_of_decimation (Δ := 0) (by norm_num)
  refine ⟨4 * j + 7 + 1, by omega, fun x hx hx' ↦ ?_⟩
  have h : swapDefect4D SU2Group su2DefCarrier.wilsonPlaq x (4 * j + 7 + 1) + 0 ≤ 1 / 80 :=
    hj x hx hx'
  linarith

/-- **A COLD TWO-LOOP SCHEDULE OF SU(2) FROM SUMMABLE RELATIVE RATES.** From a cold box of the
side `M₀ > 0` at `x > 0` and the bound of the slope of the tilt relative to the comparison at
the rungs of the orbit of `x`, on every base side `2 ^ r * M₀`, with rates whose partial sums
are at most `S < S'` and the bar `ū ≥ (1/80) ^ exp (-S')`: a base side, a first coupling and
corrections with `ColdSchedule` of the carrier of SU(2). -/
theorem su2_exists_coldSchedule_of_summable_relative_rates {x : ℝ} (hx : 0 < x) {M₀ : ℕ}
    (hM₀ : 0 < M₀) (h0 : swapDefect4D SU2Group su2DefCarrier.wilsonPlaq x M₀ ≤ 1 / 80)
    {κ : ℕ → ℝ} {S S' ū : ℝ} (hκ : ∀ j, 0 ≤ κ j)
    (hS : ∀ n, ∑ i ∈ Finset.range n, κ i ≤ S) (hSS' : S < S')
    (hū : (1 / 80 : ℝ) ^ Real.exp (-S') ≤ ū)
    (hstep : ∀ (r j : ℕ) [NeZero (2 ^ j * (2 ^ r * M₀))],
      swapDefect4D SU2Group su2DefCarrier.wilsonPlaq ((carrierTwoLoopStep su2DefCarrier)^[j] x)
          (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 79 →
        ∃ a : ℝ, RelativeSlopeBoundAtCold SU2Group su2DefCarrier.wilsonPlaq a
          ((carrierTwoLoopStep su2DefCarrier)^[j] x)
          ((carrierTwoLoopStep su2DefCarrier)^[j + 1] x) (κ j) ū (2 ^ j * (2 ^ r * M₀))) :
    ∃ (M : ℕ) (_ : NeZero M) (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e := by
  obtain ⟨r, -, hseq⟩ := coldSequence_of_summable_relative_rates_along_the_orbit
    su2DefCarrier hx hM₀ h0 hκ hS hSS' hū hstep
  exact su2_exists_coldSchedule_of_coldSequence hseq

/-- **THE END THEOREM OF SU(2) FROM SUMMABLE RELATIVE RATES**, on the bundle of root 2489. From
a cold box of the side `M₀ > 0` at `x > 0`, the bound of the slope of the tilt relative to the
comparison at the rungs of the orbit of `x` with summable rates, and, at every cold two-loop
schedule of the carrier, the bundle of root 2489 and the tower statement, on the tori of any
`K` with `m ≤ K m`: the three structures of the finish line are inhabited. -/
theorem su2_complete_of_summable_relative_rates_annulus_orders_steps_and_stress_excess
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {x : ℝ} (hx : 0 < x) {M₀ : ℕ} (hM₀ : 0 < M₀)
    (h0 : swapDefect4D SU2Group su2DefCarrier.wilsonPlaq x M₀ ≤ 1 / 80)
    {κ : ℕ → ℝ} {S S' ū : ℝ} (hκ : ∀ j, 0 ≤ κ j)
    (hS : ∀ n, ∑ i ∈ Finset.range n, κ i ≤ S) (hSS' : S < S')
    (hū : (1 / 80 : ℝ) ^ Real.exp (-S') ≤ ū)
    (hstep : ∀ (r j : ℕ) [NeZero (2 ^ j * (2 ^ r * M₀))],
      swapDefect4D SU2Group su2DefCarrier.wilsonPlaq ((carrierTwoLoopStep su2DefCarrier)^[j] x)
          (2 ^ j * (2 ^ r * M₀)) ≤ 1 / 79 →
        ∃ a : ℝ, RelativeSlopeBoundAtCold SU2Group su2DefCarrier.wilsonPlaq a
          ((carrierTwoLoopStep su2DefCarrier)^[j] x)
          ((carrierTwoLoopStep su2DefCarrier)^[j + 1] x) (κ j) ū (2 ^ j * (2 ^ r * M₀)))
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      CoverAnnulusOrdersStepsAndStressExcessLayer2AHyp su2DefCarrier ℓ_conf M K
        (faithfulTwoLoopBetaSchedule su2DefCarrier b e))
    (hfb : ∀ (M : ℕ) [NeZero M] (b : ℝ) (e : ℕ → ℝ), ColdSchedule su2DefCarrier M b e →
      FreeBaseTowerClassLayer3BAtScheduleLimitHyp su2IsCompactConnectedSimpleLieGroup
        su2DefCarrier su2DefCarrier ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteYangMills4D SU2Group su2IsCompactConnectedSimpleLieGroup) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D SU2Group su2DefCarrier) :=
  su2_complete_of_exists_coldSchedule_annulus_orders_steps_and_stress_excess hℓ
    (su2_exists_coldSchedule_of_summable_relative_rates hx hM₀ h0 hκ hS hSS' hū hstep)
    K hK h2A hfb

end

end Aperanton.ColdSequenceFromSummableRelativeRatesAlongTheTilt4D
