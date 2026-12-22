/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WeightedIntegralOfTheCurvatureOfTheStapledTiltAndTheStepFromTheSlopeAtTiltZero4D

/-!
# A fall of the reading under a doubling of the side at one coupling gives cold boxes at
unbounded couplings

Namespace
`Aperanton.FallOfTheReadingUnderADoublingAtOneCouplingGivesColdBoxesAtUnboundedCouplings4D`.

`A(β; N) = swapDefect4D G s β N` is the comparison of the half box and the full box of the
side `N` at the coupling `β`. This module asks one coupling at a time: if, at every coupling
from `β₀` on, the reading falls by some `δ > 0` under each doubling of the side while it is
above the bar, then every coupling from `β₀` on has a cold box.

* `exists_le_of_fall_while_above`: a real sequence that falls by `δ > 0` at every index where
  it is above `bar` is at most `bar` at an index `k` with `k δ ≤ max (u 0 - bar) 0 + δ`.
* `unboundedCold_of_fall_under_doubling`: for any function `A` of a coupling and a side, the
  fall asked above `1 / 80` gives a cold box at every coupling from `β₀` on, and
  `UnboundedCold A`.
* `swapDefect4D_cold_of_fall_above_one_fortyfifth`,
  `unboundedCold_of_fall_above_one_fortyfifth`: for the plaquette function of a representation
  the fall is asked only above `1 / 45`; from there four doublings at the same coupling reach
  the bar `1 / 80` (`swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth`).
* `swapDefect4D_double_sub_eq_equalCoupling_tilt`: THE DOUBLING AT ONE COUPLING IS THE TILT AT
  EQUAL COUPLINGS. For every continuous plaquette function, every sharpness `a`, `β ≥ 0` and
  every side `L`,

  `A(β; 2L) - A(β; L) = tiltSlope a β β L 0 + ∫ τ in 0..1, (1 - τ) tiltCurvature a β β L τ`,

  the tilt of the stapled step whose fine coupling and coarse coupling are both `β`.
* `swapDefect4D_double_le_of_equalCoupling_tilt_ceiling`: the same with a ceiling `κ` of the
  curvature of the tilt on `[0, 1]`.
* `unboundedCold_of_equalCoupling_stapled_fall`: the fall asked of the tilt at equal
  couplings, `tiltSlope a β β N 0 + ∫ τ in 0..1, (1 - τ) κ τ ≤ -δ` on the sides
  `N = 2 ^ k N₀` that read above `1 / 45`.
* `simple_gap_along_lastCold_and_tendsto_of_fall_under_doubling`,
  `simple_gap_along_lastCold_and_tendsto_of_equalCoupling_stapled_fall`: for a compact
  connected simple Lie group, the three conclusions (cold boxes at unbounded couplings, the
  mass gap `(13 / 80) / (M a_UV)` along the last cold couplings, their divergence) from the
  fall of the reading, and from the fall of the tilt at equal couplings.

The base side `N₀` and the fall `δ` may depend on the coupling. The two boxes of the hypothesis
are at one coupling: no cold box and no second coupling stands in it.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.FallOfTheReadingUnderADoublingAtOneCouplingGivesColdBoxesAtUnboundedCouplings4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D
open Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.MultiscaleUVRGBlockPolymerEngine4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement Aperanton.Klitys
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
open Aperanton.WeightedIntegralOfTheCurvatureOfTheStapledTiltAndTheStepFromTheSlopeAtTiltZero4D

noncomputable section

/-! ## Section 1. A sequence that falls while it is above a bar -/

/-- **A sequence that falls by `δ` while it is above a bar ends under the bar.** If `δ > 0` and
    `u (k + 1) ≤ u k - δ` at every index `k` with `bar < u k`, there is an index `k` with
    `u k ≤ bar` and `k δ ≤ max (u 0 - bar) 0 + δ`. -/
theorem exists_le_of_fall_while_above {u : ℕ → ℝ} {bar δ : ℝ} (hδ : 0 < δ)
    (hfall : ∀ k : ℕ, bar < u k → u (k + 1) ≤ u k - δ) :
    ∃ k : ℕ, u k ≤ bar ∧ (k : ℝ) * δ ≤ max (u 0 - bar) 0 + δ := by
  have hex : ∃ k : ℕ, u k ≤ bar := by
    by_contra hno
    have hab : ∀ k : ℕ, bar < u k := fun k ↦ not_le.mp fun hk ↦ hno ⟨k, hk⟩
    have hlin : ∀ k : ℕ, u k ≤ u 0 - (k : ℝ) * δ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := hfall k (hab k)
        have e : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
        rw [e]
        linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((u 0 - bar) / δ)
    have h2 : u 0 - bar < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
    have h3 := hlin k
    have h4 := hab k
    linarith
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have hmin : ∀ j : ℕ, j < Nat.find hex → bar < u j := fun j hj ↦
    not_le.mp (Nat.find_min hex hj)
  have hlin : ∀ j : ℕ, j ≤ Nat.find hex → u j ≤ u 0 - (j : ℝ) * δ := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : j < Nat.find hex := hj
      have h1 := hfall j (hmin j hj')
      have h2 := ih hj'.le
      have e : ((j + 1 : ℕ) : ℝ) * δ = (j : ℝ) * δ + δ := by push_cast; ring
      rw [e]
      linarith
  have hmax0 : (0 : ℝ) ≤ max (u 0 - bar) 0 := le_max_right _ _
  have hmax1 : u 0 - bar ≤ max (u 0 - bar) 0 := le_max_left _ _
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, zero_mul]
    linarith
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hmlt : m < Nat.find hex := by omega
    have h1 := hmin m hmlt
    have h2 := hlin m hmlt.le
    have e : ((Nat.find hex : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ := by
      rw [hm]; push_cast; ring
    rw [e]
    linarith

/-! ## Section 2. Cold boxes from the fall of the reading at one coupling -/

/-- **Cold boxes at unbounded couplings from a fall under each doubling at one coupling.** Let
    `A` be any function of a coupling and a side. If at every coupling `β ≥ β₀` there are a
    base side `N₀ > 0` and a fall `δ > 0` such that the reading of the side `2 ^ (k + 1) N₀` is
    at most the reading of the side `2 ^ k N₀` less `δ` whenever the latter is above `1 / 80`,
    then every coupling `β ≥ β₀` has a cold box, and `UnboundedCold A`. -/
theorem unboundedCold_of_fall_under_doubling {A : ℝ → ℕ → ℝ} {β₀ : ℝ}
    (h : ∀ β : ℝ, β₀ ≤ β → ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ k : ℕ, 1 / 80 < A β (2 ^ k * N₀) →
        A β (2 ^ (k + 1) * N₀) ≤ A β (2 ^ k * N₀) - δ) :
    (∀ β : ℝ, β₀ ≤ β → ∃ N : ℕ, 0 < N ∧ A β N ≤ 1 / 80) ∧ UnboundedCold A := by
  have hcold : ∀ β : ℝ, β₀ ≤ β → ∃ N : ℕ, 0 < N ∧ A β N ≤ 1 / 80 := by
    intro β hβ
    obtain ⟨N₀, hN₀, δ, hδ, hfall⟩ := h β hβ
    obtain ⟨k, hk, -⟩ :=
      exists_le_of_fall_while_above (u := fun k : ℕ ↦ A β (2 ^ k * N₀)) hδ hfall
    exact ⟨2 ^ k * N₀, Nat.mul_pos (pow_pos two_pos k) hN₀, hk⟩
  refine ⟨hcold, fun B ↦ ?_⟩
  obtain ⟨N, hN, hA⟩ := hcold (max B β₀) (le_max_right _ _)
  exact ⟨max B β₀, le_max_left _ _, N, hN, hA⟩

section Rep

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **A cold box at one coupling from the fall asked above `1 / 45`.** For the plaquette
    function of a representation: if the reading of the side `2 ^ (k + 1) N₀` at `β` is at most
    the reading of the side `2 ^ k N₀` less `δ > 0` whenever the latter is above `1 / 45`, there
    is a `k` with `k δ ≤ max (A(β; N₀) - 1 / 45) 0 + δ` such that the box of the side
    `16 · 2 ^ k N₀` at `β` is cold. -/
theorem swapDefect4D_cold_of_fall_above_one_fortyfifth {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) {N₀ : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hfall : ∀ k : ℕ, 1 / 45 < swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) →
      swapDefect4D G (charPlaq G R) β (2 ^ (k + 1) * N₀) ≤
        swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) - δ) :
    ∃ k : ℕ,
      (k : ℝ) * δ ≤ max (swapDefect4D G (charPlaq G R) β N₀ - 1 / 45) 0 + δ ∧
      swapDefect4D G (charPlaq G R) β (16 * (2 ^ k * N₀)) ≤ 1 / 80 := by
  obtain ⟨k, hk, hcount⟩ := exists_le_of_fall_while_above
    (u := fun k : ℕ ↦ swapDefect4D G (charPlaq G R) β (2 ^ k * N₀)) hδ hfall
  refine ⟨k, ?_, swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth G R β (2 ^ k * N₀) hk⟩
  simpa using hcount

/-- **Cold boxes at unbounded couplings from the fall asked above `1 / 45`.** For the plaquette
    function of a representation: if at every coupling `β ≥ β₀` there are a base side `N₀ > 0`
    and a fall `δ > 0` such that each doubling of the side lowers the reading by `δ` while the
    reading is above `1 / 45`, then every coupling `β ≥ β₀` has a cold box and the boxes are
    cold at unbounded couplings. -/
theorem unboundedCold_of_fall_above_one_fortyfifth {d : ℕ} (R : ContUnitaryRep G d) {β₀ : ℝ}
    (h : ∀ β : ℝ, β₀ ≤ β → ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ k : ℕ, 1 / 45 < swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) →
        swapDefect4D G (charPlaq G R) β (2 ^ (k + 1) * N₀) ≤
          swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) - δ) :
    (∀ β : ℝ, β₀ ≤ β → ∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) β N ≤ 1 / 80) ∧
      UnboundedCold (swapDefect4D G (charPlaq G R)) := by
  have hcold : ∀ β : ℝ, β₀ ≤ β →
      ∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) β N ≤ 1 / 80 := by
    intro β hβ
    obtain ⟨N₀, hN₀, δ, hδ, hfall⟩ := h β hβ
    obtain ⟨k, -, hk⟩ := swapDefect4D_cold_of_fall_above_one_fortyfifth G R β hδ hfall
    exact ⟨16 * (2 ^ k * N₀),
      Nat.mul_pos (by norm_num) (Nat.mul_pos (pow_pos two_pos k) hN₀), hk⟩
  refine ⟨hcold, fun B ↦ ?_⟩
  obtain ⟨N, hN, hA⟩ := hcold (max B β₀) (le_max_right _ _)
  exact ⟨max B β₀, le_max_left _ _, N, hN, hA⟩

/-! ## Section 3. The doubling at one coupling is the tilt at equal couplings -/

/-- **THE DOUBLING AT ONE COUPLING IS THE TILT AT EQUAL COUPLINGS.** For every continuous
    plaquette function, every sharpness `a`, every coupling `β ≥ 0` and every side `L`: the
    reading of the side `2L` less the reading of the side `L`, both at `β`, is the slope at tilt
    zero of the stapled step from `β` to `β`, plus the integral over `[0, 1]` of `(1 - τ)` times
    the curvature of its tilt. -/
theorem swapDefect4D_double_sub_eq_equalCoupling_tilt {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] :
    swapDefect4D G s β (2 * L) - swapDefect4D G s β L =
      tiltSlope G s a β β L 0 +
        ∫ τ in (0 : ℝ)..1, (1 - τ) * tiltCurvature G s a β β L τ := by
  have h := swapDefect4D_eq_tiltSlope_zero_add_integral_tiltCurvature G hs a hβ hβ L
  linarith

/-- **The doubling at one coupling with a ceiling of the curvature of the tilt.** If the
    curvature of the tilt of the stapled step from `β` to `β` is at most `κ τ` on `[0, 1]` and
    `(1 - τ) κ τ` is integrable there, then

    `A(β; 2L) ≤ A(β; L) + (tiltSlope a β β L 0 + ∫ τ in 0..1, (1 - τ) κ τ)`. -/
theorem swapDefect4D_double_le_of_equalCoupling_tilt_ceiling {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {κ : ℝ → ℝ}
    (hκ : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) * κ τ) volume 0 1)
    (hcurv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, tiltCurvature G s a β β L τ ≤ κ τ) :
    swapDefect4D G s β (2 * L) ≤
      swapDefect4D G s β L +
        (tiltSlope G s a β β L 0 + ∫ τ in (0 : ℝ)..1, (1 - τ) * κ τ) := by
  have h := swapDefect4D_le_of_tiltSlope_zero_and_ceiling G hs a hβ hβ L hκ hcurv
  linarith

/-- **Cold boxes at unbounded couplings from the fall of the tilt at equal couplings.** For the
    plaquette function of a representation and `β₀ ≥ 0`: suppose that at every coupling
    `β ≥ β₀` there are a base side `N₀ > 0` and a fall `δ > 0` such that, on every side
    `N = 2 ^ k N₀` whose reading at `β` is above `1 / 45`, some sharpness `a` and some ceiling
    `κ` of the curvature of the tilt of the stapled step from `β` to `β`, with `(1 - τ) κ τ`
    integrable on `[0, 1]`, have

    `tiltSlope a β β N 0 + ∫ τ in 0..1, (1 - τ) κ τ ≤ -δ`.

    Then every coupling `β ≥ β₀` has a cold box and the boxes are cold at unbounded
    couplings. -/
theorem unboundedCold_of_equalCoupling_stapled_fall {d : ℕ} (R : ContUnitaryRep G d)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (h : ∀ β : ℝ, β₀ ≤ β → ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (k : ℕ) [NeZero (2 ^ k * N₀)],
        1 / 45 < swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) →
        ∃ (a : ℝ) (κ : ℝ → ℝ),
          IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) * κ τ) volume 0 1 ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1,
            tiltCurvature G (charPlaq G R) a β β (2 ^ k * N₀) τ ≤ κ τ) ∧
          tiltSlope G (charPlaq G R) a β β (2 ^ k * N₀) 0 +
              ∫ τ in (0 : ℝ)..1, (1 - τ) * κ τ ≤ -δ) :
    (∀ β : ℝ, β₀ ≤ β → ∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) β N ≤ 1 / 80) ∧
      UnboundedCold (swapDefect4D G (charPlaq G R)) := by
  refine unboundedCold_of_fall_above_one_fortyfifth G R fun β hβ ↦ ?_
  obtain ⟨N₀, hN₀, δ, hδ, hstep⟩ := h β hβ
  refine ⟨N₀, hN₀, δ, hδ, fun k hwarm ↦ ?_⟩
  have hpos : 0 < 2 ^ k * N₀ := Nat.mul_pos (pow_pos two_pos k) hN₀
  have : NeZero (2 ^ k * N₀) := ⟨hpos.ne'⟩
  obtain ⟨a, κ, hκ, hcurv, hbud⟩ := hstep k hwarm
  have hle := swapDefect4D_double_le_of_equalCoupling_tilt_ceiling G
    (continuous_charPlaq G R) a (hβ₀.trans hβ) (2 ^ k * N₀) hκ hcurv
  have hside : 2 ^ (k + 1) * N₀ = 2 * (2 ^ k * N₀) := by ring
  rw [hside]
  linarith

end Rep

/-! ## Section 4. The three conclusions -/

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from the fall of the reading under each doubling at one coupling.** Let `(G, L)`
    be a compact connected simple Lie group, `M > 0` a base side and `a_UV > 0` a spacing.
    Suppose that at every coupling `β ≥ β₀` there are a base side `N₀ > 0` and a fall `δ > 0`
    such that the reading of the side `2 ^ (k + 1) N₀` at `β` is at most the reading of the side
    `2 ^ k N₀` at `β` less `δ`, whenever the latter is above `1 / 45`. Then cold boxes exist at
    unbounded couplings, the datum of the time-slice fields along the last cold couplings of
    the base has the mass gap `(13 / 80) / (M a_UV)`, and the last cold couplings tend to
    infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_fall_under_doubling
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {β₀ : ℝ}
    (h : ∀ β : ℝ, β₀ ≤ β → ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ k : ℕ, 1 / 45 < swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * N₀) →
        swapDefect4D G L.carrier.wilsonPlaq β (2 ^ (k + 1) * N₀) ≤
          swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * N₀) - δ) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
    (unboundedCold_of_fall_above_one_fortyfifth G L.carrier.rep h).2
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

/-- **The three conclusions from the fall of the tilt of the stapled step at equal
    couplings.** With the group, the base side and the spacing as before and `β₀ ≥ 0`: suppose
    that at every coupling `β ≥ β₀` there are a base side `N₀ > 0` and a fall `δ > 0` such that,
    on every side `N = 2 ^ k N₀` whose reading at `β` is above `1 / 45`, some sharpness `a` and
    some ceiling `κ` of the curvature of the tilt of the stapled step from `β` to `β`, with
    `(1 - τ) κ τ` integrable on `[0, 1]`, have

    `tiltSlope a β β N 0 + ∫ τ in 0..1, (1 - τ) κ τ ≤ -δ`.

    Then the three conclusions hold. -/
theorem simple_gap_along_lastCold_and_tendsto_of_equalCoupling_stapled_fall
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (h : ∀ β : ℝ, β₀ ≤ β → ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (k : ℕ) [NeZero (2 ^ k * N₀)],
        1 / 45 < swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * N₀) →
        ∃ (a : ℝ) (κ : ℝ → ℝ),
          IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) * κ τ) volume 0 1 ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1,
            tiltCurvature G L.carrier.wilsonPlaq a β β (2 ^ k * N₀) τ ≤ κ τ) ∧
          tiltSlope G L.carrier.wilsonPlaq a β β (2 ^ k * N₀) 0 +
              ∫ τ in (0 : ℝ)..1, (1 - τ) * κ τ ≤ -δ) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hunb : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
    (unboundedCold_of_equalCoupling_stapled_fall G L.carrier.rep hβ₀ h).2
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

end Simple

end

end Aperanton.FallOfTheReadingUnderADoublingAtOneCouplingGivesColdBoxesAtUnboundedCouplings4D
