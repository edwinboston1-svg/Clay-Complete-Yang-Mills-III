/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FallOfTheReadingUnderADoublingAtOneCouplingGivesColdBoxesAtUnboundedCouplings4D
import Aperanton.OneColdBoxAboveTheThresholdIsTheAnchorOfTheTarget4D

/-!
# The anchor of the target from a fall of the reading at one coupling, and the converse of the
fall

Namespace
`Aperanton.AnchorOfTheTargetFromAFallOfTheReadingAtOneCouplingAndTheConverseOfTheFall4D`.

`A(β; N) = swapDefect4D G (charPlaq G R) β N`. The module before this one gives a cold box at a
coupling from a fall of the reading along the doublings of a base side while the reading is
above `1 / 45`. This module holds the converse and the use of that theorem as the anchor.

* `swapDefect4D_dyadic_le_one_fortyfifth`: a side that reads at most `1 / 45` at `β` has every
  doubled side `2 ^ k N` at most `1 / 45` at `β`
  (`swapDefect4D_double_le_sq_of_le_one_fortyfifth` and `(171 / 4) / 45 ^ 2 ≤ 1 / 45`).
* `fall_above_one_fortyfifth_of_le`: along the doublings of such a side no reading is above
  `1 / 45`, so the fall holds there with every `δ`.
* `exists_fall_base_iff_coldCoupling`: AT ONE COUPLING THE FALL FROM SOME BASE SIDE IS A COLD
  BOX. There are a base side `N₀ > 0` and a fall `δ > 0` with
  `A(β; 2 ^ (k + 1) N₀) ≤ A(β; 2 ^ k N₀) - δ` wherever `A(β; 2 ^ k N₀) > 1 / 45`, if and only if
  some box is cold at `β` (`ColdCoupling`).
* `unboundedCold_iff_fall_at_unbounded_couplings`: cold boxes at unbounded couplings hold if and
  only if the fall from some base side holds at couplings as large as asked.
* `swapDefect4D_cold_of_equalCoupling_stapled_fall_at_one_coupling`: at one coupling `β ≥ 0` and
  a base side GIVEN IN ADVANCE, the fall asked of the tilt of the stapled step at equal
  couplings on the sides that read above `1 / 45` gives a `k` with
  `k δ ≤ max (A(β; N₀) - 1 / 45) 0 + δ` and a cold box of the side `16 · 2 ^ k N₀`.
* `coldSequence_of_fall_at_one_coupling_and_sandwich`,
  `coldSequence_of_equalCoupling_stapled_fall_at_one_coupling_and_sandwich`: THE ANCHOR. The cold
  box that `coldSequence_of_one_cold_box_and_sandwich` asks at one coupling `β ≥ β_uv`, from the
  fall of the reading (of the tilt at equal couplings) along the doublings of one base side at
  that one coupling: a cold sequence with summable two-loop steps on the base side
  `16 · 2 ^ k N₀`.

With the base side free, the hypothesis of the fall and the cold box say the same of a
coupling. With the base side given in advance the hypothesis is a statement of its own: the
reading of that side and of each of its doublings falls until it is under `1 / 45`.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.AnchorOfTheTargetFromAFallOfTheReadingAtOneCouplingAndTheConverseOfTheFall4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement Aperanton.Klitys
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.UVTwistedStapledTwoLoopIncrement4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.OneColdBoxAnchor
open Aperanton.WeightedIntegralOfTheCurvatureOfTheStapledTiltAndTheStepFromTheSlopeAtTiltZero4D
open Aperanton.FallOfTheReadingUnderADoublingAtOneCouplingGivesColdBoxesAtUnboundedCouplings4D

noncomputable section

section Rep

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The converse of the fall -/

/-- **Every doubling of a side under `1 / 45` is under `1 / 45`.** For the plaquette function of
    a representation: if the box of the side `N` reads at most `1 / 45` at `β`, so does the box
    of every side `2 ^ k N`. -/
theorem swapDefect4D_dyadic_le_one_fortyfifth {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    {N : ℕ} (hN : swapDefect4D G (charPlaq G R) β N ≤ 1 / 45) (k : ℕ) :
    swapDefect4D G (charPlaq G R) β (2 ^ k * N) ≤ 1 / 45 := by
  induction k with
  | zero => simpa using hN
  | succ k ih =>
    have h0 : 0 ≤ swapDefect4D G (charPlaq G R) β (2 ^ k * N) :=
      (interfaceICrit_swapDefect4D_char G R).hA_nonneg β (2 ^ k * N)
    have h1 := swapDefect4D_double_le_sq_of_le_one_fortyfifth G R β (2 ^ k * N) ih
    have hsq : swapDefect4D G (charPlaq G R) β (2 ^ k * N) ^ 2 ≤ (1 / 45 : ℝ) ^ 2 :=
      pow_le_pow_left₀ h0 ih 2
    have h2 : (171 / 4 : ℝ) * swapDefect4D G (charPlaq G R) β (2 ^ k * N) ^ 2 ≤
        171 / 4 * (1 / 45 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    have h3 : (171 / 4 : ℝ) * (1 / 45 : ℝ) ^ 2 ≤ 1 / 45 := by norm_num
    have e : 2 ^ (k + 1) * N = 2 * (2 ^ k * N) := by ring
    rw [e]
    linarith

/-- **Along the doublings of a side under `1 / 45` the fall holds with every `δ`.** No side
    `2 ^ k N` reads above `1 / 45`. -/
theorem fall_above_one_fortyfifth_of_le {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {N : ℕ}
    (hN : swapDefect4D G (charPlaq G R) β N ≤ 1 / 45) (δ : ℝ) (k : ℕ)
    (hwarm : 1 / 45 < swapDefect4D G (charPlaq G R) β (2 ^ k * N)) :
    swapDefect4D G (charPlaq G R) β (2 ^ (k + 1) * N) ≤
      swapDefect4D G (charPlaq G R) β (2 ^ k * N) - δ :=
  absurd (swapDefect4D_dyadic_le_one_fortyfifth G R β hN k) (not_le.mpr hwarm)

/-- **AT ONE COUPLING THE FALL FROM SOME BASE SIDE IS A COLD BOX.** For the plaquette function
    of a representation and every coupling `β`: there are a base side `N₀ > 0` and a fall
    `δ > 0` such that each doubling of the side lowers the reading at `β` by `δ` while the
    reading is above `1 / 45`, if and only if some box is cold at `β`. -/
theorem exists_fall_base_iff_coldCoupling {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) :
    (∃ N₀ : ℕ, 0 < N₀ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ k : ℕ, 1 / 45 < swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) →
        swapDefect4D G (charPlaq G R) β (2 ^ (k + 1) * N₀) ≤
          swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) - δ) ↔
      ColdCoupling (swapDefect4D G (charPlaq G R)) β := by
  constructor
  · rintro ⟨N₀, hN₀, δ, hδ, hfall⟩
    obtain ⟨k, -, hk⟩ := swapDefect4D_cold_of_fall_above_one_fortyfifth G R β hδ hfall
    exact ⟨16 * (2 ^ k * N₀),
      Nat.mul_pos (by norm_num) (Nat.mul_pos (pow_pos two_pos k) hN₀), hk⟩
  · rintro ⟨N, hN, hc⟩
    have h45 : swapDefect4D G (charPlaq G R) β N ≤ 1 / 45 := hc.trans (by norm_num)
    exact ⟨N, hN, 1, one_pos,
      fun k hwarm ↦ fall_above_one_fortyfifth_of_le G R β h45 1 k hwarm⟩

/-- **Cold boxes at unbounded couplings are the fall at couplings as large as asked.** For the
    plaquette function of a representation: `UnboundedCold` holds if and only if for every
    bound `B` there is a coupling `β ≥ B` with a base side `N₀ > 0` and a fall `δ > 0` such that
    each doubling of the side lowers the reading at `β` by `δ` while it is above `1 / 45`. -/
theorem unboundedCold_iff_fall_at_unbounded_couplings {d : ℕ} (R : ContUnitaryRep G d) :
    UnboundedCold (swapDefect4D G (charPlaq G R)) ↔
      ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ k : ℕ, 1 / 45 < swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) →
          swapDefect4D G (charPlaq G R) β (2 ^ (k + 1) * N₀) ≤
            swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) - δ := by
  constructor
  · intro h B
    obtain ⟨β, hβ, hc⟩ := h B
    exact ⟨β, hβ, (exists_fall_base_iff_coldCoupling G R β).mpr hc⟩
  · intro h B
    obtain ⟨β, hβ, hf⟩ := h B
    exact ⟨β, hβ, (exists_fall_base_iff_coldCoupling G R β).mp hf⟩

/-! ## Section 2. One coupling and a base side given in advance: the tilt at equal couplings -/

/-- **A cold box at one coupling from the fall of the tilt at equal couplings, on a base side
    given in advance.** For the plaquette function of a representation, a coupling `β ≥ 0`, a
    base side `N₀ > 0` and a fall `δ > 0`: suppose that on every side `N = 2 ^ k N₀` whose
    reading at `β` is above `1 / 45`, some sharpness `a` and some ceiling `κ` of the curvature
    of the tilt of the stapled step from `β` to `β`, with `(1 - τ) κ τ` integrable on `[0, 1]`,
    have `tiltSlope a β β N 0 + ∫ τ in 0..1, (1 - τ) κ τ ≤ -δ`. Then there is a `k` with
    `k δ ≤ max (A(β; N₀) - 1 / 45) 0 + δ` such that the box of the side `16 · 2 ^ k N₀` is cold
    at `β`. -/
theorem swapDefect4D_cold_of_equalCoupling_stapled_fall_at_one_coupling {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) {N₀ : ℕ} (hN₀ : 0 < N₀) {δ : ℝ}
    (hδ : 0 < δ)
    (hstep : ∀ (k : ℕ) [NeZero (2 ^ k * N₀)],
      1 / 45 < swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) →
      ∃ (a : ℝ) (κ : ℝ → ℝ),
        IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) * κ τ) volume 0 1 ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1,
          tiltCurvature G (charPlaq G R) a β β (2 ^ k * N₀) τ ≤ κ τ) ∧
        tiltSlope G (charPlaq G R) a β β (2 ^ k * N₀) 0 +
            ∫ τ in (0 : ℝ)..1, (1 - τ) * κ τ ≤ -δ) :
    ∃ k : ℕ,
      (k : ℝ) * δ ≤ max (swapDefect4D G (charPlaq G R) β N₀ - 1 / 45) 0 + δ ∧
      swapDefect4D G (charPlaq G R) β (16 * (2 ^ k * N₀)) ≤ 1 / 80 := by
  refine swapDefect4D_cold_of_fall_above_one_fortyfifth G R β hδ fun k hwarm ↦ ?_
  have hpos : 0 < 2 ^ k * N₀ := Nat.mul_pos (pow_pos two_pos k) hN₀
  have : NeZero (2 ^ k * N₀) := ⟨hpos.ne'⟩
  obtain ⟨a, κ, hκ, hcurv, hbud⟩ := hstep k hwarm
  have hle := swapDefect4D_double_le_of_equalCoupling_tilt_ceiling G
    (continuous_charPlaq G R) a hβ (2 ^ k * N₀) hκ hcurv
  have hside : 2 ^ (k + 1) * N₀ = 2 * (2 ^ k * N₀) := by ring
  rw [hside]
  linarith

end Rep

/-! ## Section 3. The anchor -/

section Anchor

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE ANCHOR FROM A FALL OF THE READING AT ONE COUPLING.** Let `(G, L)` be a compact
    connected simple Lie group, `F` a faithful carrier with Wilson's plaquette function, `N₀ > 0`
    a base side, `β ≥ β_uv` one coupling and `δ > 0`. If each doubling of the side lowers the
    reading at `β` by `δ` while it is above `1 / 45`, then with the two size conditions on
    `β_uv` and the sandwich by cold tilts above `β_uv` there is a `k` with
    `k δ ≤ max (A(β; N₀) - 1 / 45) 0 + δ` and a cold sequence with summable two-loop steps on the
    base side `16 · 2 ^ k N₀`. -/
theorem coldSequence_of_fall_at_one_coupling_and_sandwich
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    {N₀ : ℕ} (hN₀ : 0 < N₀) {β β_uv C_rem δ : ℝ} (hβ : β_uv ≤ β) (hδ : 0 < δ)
    (hfall : ∀ k : ℕ, 1 / 45 < swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * N₀) →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ (k + 1) * N₀) ≤
        swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * N₀) - δ)
    (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem) :
    ∃ k : ℕ,
      (k : ℝ) * δ ≤ max (swapDefect4D G L.carrier.wilsonPlaq β N₀ - 1 / 45) 0 + δ ∧
      ColdSequenceWithSummableTwoLoopSteps F (16 * (2 ^ k * N₀)) := by
  obtain ⟨k, hcount, hcold⟩ :=
    swapDefect4D_cold_of_fall_above_one_fortyfifth G L.carrier.rep β hδ hfall
  have hpos : 0 < 16 * (2 ^ k * N₀) :=
    Nat.mul_pos (by norm_num) (Nat.mul_pos (pow_pos two_pos k) hN₀)
  exact ⟨k, hcount,
    coldSequence_of_one_cold_box_and_sandwich L F hplaq hpos hβ hcold hc1 hrem hsand⟩

/-- **THE ANCHOR FROM THE FALL OF THE TILT AT EQUAL COUPLINGS AT ONE COUPLING.** With the
    group, the carrier and the base side as before and one coupling `β ≥ β_uv`, `β ≥ 0`: if on
    every side `N = 2 ^ k N₀` whose reading at `β` is above `1 / 45` some sharpness `a` and some
    ceiling `κ` of the curvature of the tilt of the stapled step from `β` to `β`, with
    `(1 - τ) κ τ` integrable on `[0, 1]`, have
    `tiltSlope a β β N 0 + ∫ τ in 0..1, (1 - τ) κ τ ≤ -δ`, then with the two size conditions on
    `β_uv` and the sandwich by cold tilts above `β_uv` there is a `k` with
    `k δ ≤ max (A(β; N₀) - 1 / 45) 0 + δ` and a cold sequence with summable two-loop steps on the
    base side `16 · 2 ^ k N₀`. -/
theorem coldSequence_of_equalCoupling_stapled_fall_at_one_coupling_and_sandwich
    (L : IsCompactConnectedSimpleLieGroup G) {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (hplaq : F.wilsonPlaq = L.carrier.wilsonPlaq)
    {N₀ : ℕ} (hN₀ : 0 < N₀) {β β_uv C_rem δ : ℝ} (hβ : β_uv ≤ β) (hβ0 : 0 ≤ β)
    (hδ : 0 < δ)
    (hstep : ∀ (k : ℕ) [NeZero (2 ^ k * N₀)],
      1 / 45 < swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * N₀) →
      ∃ (a : ℝ) (κ : ℝ → ℝ),
        IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) * κ τ) volume 0 1 ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1,
          tiltCurvature G L.carrier.wilsonPlaq a β β (2 ^ k * N₀) τ ≤ κ τ) ∧
        tiltSlope G L.carrier.wilsonPlaq a β β (2 ^ k * N₀) 0 +
            ∫ τ in (0 : ℝ)..1, (1 - τ) * κ τ ≤ -δ)
    (hc1 : faithfulOneLoopSlope F ≤ β_uv)
    (hrem : C_rem ≤ (1 / 2 : ℝ) * (faithfulOneLoopSlope F * Real.log 2) * β_uv ^ (2 : ℕ))
    (hsand : UVColdTiltTwoLoopSandwichAboveHyp L F β_uv C_rem) :
    ∃ k : ℕ,
      (k : ℝ) * δ ≤ max (swapDefect4D G L.carrier.wilsonPlaq β N₀ - 1 / 45) 0 + δ ∧
      ColdSequenceWithSummableTwoLoopSteps F (16 * (2 ^ k * N₀)) := by
  obtain ⟨k, hcount, hcold⟩ :=
    swapDefect4D_cold_of_equalCoupling_stapled_fall_at_one_coupling G L.carrier.rep hβ0 hN₀ hδ
      hstep
  have hpos : 0 < 16 * (2 ^ k * N₀) :=
    Nat.mul_pos (by norm_num) (Nat.mul_pos (pow_pos two_pos k) hN₀)
  exact ⟨k, hcount,
    coldSequence_of_one_cold_box_and_sandwich L F hplaq hpos hβ hcold hc1 hrem hsand⟩

end Anchor

end

end Aperanton.AnchorOfTheTargetFromAFallOfTheReadingAtOneCouplingAndTheConverseOfTheFall4D
