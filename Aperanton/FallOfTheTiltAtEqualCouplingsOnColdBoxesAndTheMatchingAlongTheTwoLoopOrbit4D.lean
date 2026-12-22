/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AnchorOfTheTargetFromAFallOfTheReadingAtOneCouplingAndTheConverseOfTheFall4D
import Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D

/-!
# The fall of the tilt at equal couplings on cold boxes, and the matching along the two-loop
orbit

Namespace
`Aperanton.FallOfTheTiltAtEqualCouplingsOnColdBoxesAndTheMatchingAlongTheTwoLoopOrbit4D`.

`A(β; N) = swapDefect4D G s β N`. The tilt of the stapled step at equal couplings, on the side
`L` and at the sharpness `a`, is

`T(β; L) = tiltSlope a β β L 0 + ∫ τ in 0..1, (1 - τ) tiltCurvature a β β L τ`,

and `T(β; L) = A(β; 2L) - A(β; L)` for every `a` (the module before the last).

* `equalCoupling_tilt_fall_iff`: at one side, the fall asked of the tilt under a ceiling of its
  curvature and the fall of the reading are one statement: some sharpness `a` and some ceiling
  `κ` of the curvature, with `(1 - τ) κ τ` integrable, have
  `tiltSlope a β β L 0 + ∫ (1 - τ) κ ≤ -δ` if and only if `A(β; 2L) ≤ A(β; L) - δ`.
* `equalCoupling_tilt_le_of_le_one_fortyfifth`: THE FALL OF THE TILT AT EQUAL COUPLINGS ON
  EVERY BOX THAT READS AT MOST `1 / 45`. For the plaquette function of a representation, every
  sharpness, every coupling `β ≥ 0` and every side `L` with `A(β; L) ≤ 1 / 45`:
  `T(β; L) ≤ -(A(β; L) / 20)`. No hypothesis on the group, the coupling or the side stands in
  it beyond the reading of the box.
* `fall_on_base_iff_coldCoupling_and_strict`: ON A BASE SIDE GIVEN IN ADVANCE. At a coupling
  `β` and a base side `N₀ > 0`: some `δ > 0` has `A(β; 2 ^ (k + 1) N₀) ≤ A(β; 2 ^ k N₀) - δ`
  wherever `A(β; 2 ^ k N₀) > 1 / 45`, if and only if some box is cold at `β` and the reading
  falls strictly at each side `2 ^ k N₀` that reads above `1 / 45`. Those sides are fewer than
  `32 N` for a cold side `N`.
* `equalCoupling_tilt_le_of_step_and_rise`, `swapDefect4D_add_le_of_defectSlope_ge`,
  `equalCoupling_tilt_le_of_step_and_slope`: the fall of the tilt at equal couplings from a
  step between two couplings and the rise of the reading. If `A(β; 2L) ≤ A(b; L) + ℓ` and the
  slope of the reading in the coupling at the side `L` is at least `σ` on `[b, β]`, `0 ≤ b ≤ β`,
  with `ℓ + δ ≤ σ (β - b)`, then `T(β; L) ≤ -δ`.
* `EqualCouplingTiltPaysTheRise`, `equalCouplingTiltPaysTheRise_iff_oneSided_matching`: along
  the orbit `x_k` of the explicit two-loop step from `x₀ > 0`, on the sides `N_k = 2 ^ k M`: at
  every `k` the tilt at equal couplings at `x_{k+1}` on the side `N_k`, under a ceiling of its
  curvature, plus the rise `A(x_{k+1}; N_k) - A(x_k; N_k)` is at most `δ_k`, if and only if
  `A(x_{k+1}; N_{k+1}) ≤ A(x_k; N_k) + δ_k` at every `k`.
* `coldSequence_of_entry_and_equalCoupling_tilt_paying_the_rise`: from one box under the bar by
  `Δ` at `x₀` and that statement with losses whose partial sums are at most `Δ`: a cold sequence
  with summable two-loop steps.
* `su2_coldSequence_of_equalCoupling_tilt_paying_the_rise`: for SU(2) the entry box is in the
  library. For every margin `Δ < 1 / 80` there is a base side `M > 0` such that, from every
  coupling `0 < x₀ ≤ 241 / 2000`, the statement on the tilt with losses whose partial sums are
  at most `Δ` gives a cold sequence with summable two-loop steps on the base `M`.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.FallOfTheTiltAtEqualCouplingsOnColdBoxesAndTheMatchingAlongTheTwoLoopOrbit4D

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
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.CouplingInterpolationBoundsAndTheBridgeFromTheColdWindowToTheTwoLoopThreshold4D
open Aperanton.WeightedIntegralOfTheCurvatureOfTheStapledTiltAndTheStepFromTheSlopeAtTiltZero4D
open Aperanton.FallOfTheReadingUnderADoublingAtOneCouplingGivesColdBoxesAtUnboundedCouplings4D
open Aperanton.AnchorOfTheTargetFromAFallOfTheReadingAtOneCouplingAndTheConverseOfTheFall4D

noncomputable section

section Rep

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The tilt at equal couplings and the reading, at one side -/

/-- **At one side the fall of the tilt and the fall of the reading are one statement.** For
    every continuous plaquette function, every coupling `β ≥ 0`, every side `L` and every `δ`:
    some sharpness `a` and some ceiling `κ` of the curvature of the tilt of the stapled step
    from `β` to `β`, with `(1 - τ) κ τ` integrable on `[0, 1]`, have
    `tiltSlope a β β L 0 + ∫ τ in 0..1, (1 - τ) κ τ ≤ -δ`, if and only if
    `A(β; 2L) ≤ A(β; L) - δ`. -/
theorem equalCoupling_tilt_fall_iff {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (δ : ℝ) :
    (∃ (a : ℝ) (κ : ℝ → ℝ),
        IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) * κ τ) volume 0 1 ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, tiltCurvature G s a β β L τ ≤ κ τ) ∧
        tiltSlope G s a β β L 0 + ∫ τ in (0 : ℝ)..1, (1 - τ) * κ τ ≤ -δ) ↔
      swapDefect4D G s β (2 * L) ≤ swapDefect4D G s β L - δ := by
  constructor
  · rintro ⟨a, κ, hκ, hcurv, hbud⟩
    have h := swapDefect4D_double_le_of_equalCoupling_tilt_ceiling G hs a hβ L hκ hcurv
    linarith
  · intro h
    refine ⟨0, tiltCurvature G s 0 β β L, ?_, fun τ _ ↦ le_rfl, ?_⟩
    · exact ((continuous_const.sub continuous_id').mul
        (continuous_tiltCurvature G hs 0 β β L)).intervalIntegrable 0 1
    · have e := swapDefect4D_double_sub_eq_equalCoupling_tilt G hs 0 hβ L
      linarith

/-- **THE FALL OF THE TILT AT EQUAL COUPLINGS ON EVERY BOX THAT READS AT MOST `1 / 45`.** For
    the plaquette function of a representation, every sharpness `a`, every coupling `β ≥ 0` and
    every side `L` whose box reads at most `1 / 45` at `β`: the slope at tilt zero of the
    stapled step from `β` to `β` plus the integral of `(1 - τ)` times the curvature of its tilt
    is at most `-(A(β; L) / 20)`. -/
theorem equalCoupling_tilt_le_of_le_one_fortyfifth {d : ℕ} (R : ContUnitaryRep G d) (a : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (hA : swapDefect4D G (charPlaq G R) β L ≤ 1 / 45) :
    tiltSlope G (charPlaq G R) a β β L 0 +
        ∫ τ in (0 : ℝ)..1, (1 - τ) * tiltCurvature G (charPlaq G R) a β β L τ ≤
      -(swapDefect4D G (charPlaq G R) β L / 20) := by
  have h0 : 0 ≤ swapDefect4D G (charPlaq G R) β L :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β L
  have h1 := swapDefect4D_double_le_sq_of_le_one_fortyfifth G R β L hA
  have e := swapDefect4D_double_sub_eq_equalCoupling_tilt G (continuous_charPlaq G R) a hβ L
  have h2 : swapDefect4D G (charPlaq G R) β L ^ 2 ≤
      1 / 45 * swapDefect4D G (charPlaq G R) β L := by
    have := mul_le_mul_of_nonneg_right hA h0
    nlinarith
  linarith

/-! ## Section 2. On a base side given in advance -/

/-- **ON A BASE SIDE GIVEN IN ADVANCE THE FALL IS A COLD COUPLING AND A STRICT FALL ON FINITELY
    MANY SIDES.** For the plaquette function of a representation, a coupling `β` and a base
    side `N₀ > 0`: there is a `δ > 0` such that each doubling of the side lowers the reading at
    `β` by `δ` while it is above `1 / 45`, if and only if some box is cold at `β` and the
    reading falls strictly at each side `2 ^ k N₀` that reads above `1 / 45`. -/
theorem fall_on_base_iff_coldCoupling_and_strict {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    {N₀ : ℕ} (hN₀ : 0 < N₀) :
    (∃ δ : ℝ, 0 < δ ∧
      ∀ k : ℕ, 1 / 45 < swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) →
        swapDefect4D G (charPlaq G R) β (2 ^ (k + 1) * N₀) ≤
          swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) - δ) ↔
      ColdCoupling (swapDefect4D G (charPlaq G R)) β ∧
        ∀ k : ℕ, 1 / 45 < swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) →
          swapDefect4D G (charPlaq G R) β (2 ^ (k + 1) * N₀) <
            swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) := by
  classical
  constructor
  · rintro ⟨δ, hδ, hfall⟩
    refine ⟨?_, fun k hk ↦ ?_⟩
    · obtain ⟨k, -, hk⟩ := swapDefect4D_cold_of_fall_above_one_fortyfifth G R β hδ hfall
      exact ⟨16 * (2 ^ k * N₀),
        Nat.mul_pos (by norm_num) (Nat.mul_pos (pow_pos two_pos k) hN₀), hk⟩
    · have := hfall k hk
      linarith
  · rintro ⟨⟨N, hN, hc⟩, hstrict⟩
    have hfar : ∀ k : ℕ, 32 * N ≤ k →
        swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) ≤ 1 / 700 := by
      intro k hk
      have hM : 32 * N ≤ 2 ^ k * N₀ :=
        hk.trans (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hN₀))
      exact (far_of_laws (interfaceICrit_swapDefect4D_char G R)
        (enlargementLaws_swapDefect4D_char R) β hN hc hM).2
    let dfun : ℕ → ℝ := fun k ↦
      if 1 / 45 < swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) then
        swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) -
          swapDefect4D G (charPlaq G R) β (2 ^ (k + 1) * N₀)
      else 1
    have hdpos : ∀ k : ℕ, 0 < dfun k := by
      intro k
      by_cases h : 1 / 45 < swapDefect4D G (charPlaq G R) β (2 ^ k * N₀)
      · have := hstrict k h
        simp only [dfun, h, ↓reduceIte]
        linarith
      · simp only [dfun, h, ↓reduceIte]
        exact one_pos
    have hne : (Finset.range (32 * N + 1)).Nonempty := ⟨0, by simp⟩
    refine ⟨(Finset.range (32 * N + 1)).inf' hne dfun,
      (Finset.lt_inf'_iff hne).mpr fun k _ ↦ hdpos k, fun k hk ↦ ?_⟩
    have hklt : k < 32 * N := by
      by_contra hge
      have := hfar k (not_lt.mp hge)
      linarith
    have hle : (Finset.range (32 * N + 1)).inf' hne dfun ≤ dfun k :=
      Finset.inf'_le dfun (Finset.mem_range.mpr (by omega))
    have hdk : dfun k = swapDefect4D G (charPlaq G R) β (2 ^ k * N₀) -
        swapDefect4D G (charPlaq G R) β (2 ^ (k + 1) * N₀) := by
      simp only [dfun, hk, ↓reduceIte]
    rw [hdk] at hle
    linarith

/-! ## Section 3. From a step between two couplings and the rise of the reading -/

/-- **The fall of the tilt at equal couplings from a step between two couplings and the rise
    of the reading.** If the box of the side `2L` at `β` reads at most the box of the side `L`
    at a coupling `b` plus a loss `ℓ`, and the box of the side `L` reads at `β` at least `ℓ + δ`
    above its reading at `b`, then the tilt of the stapled step at equal couplings `β`, at
    every sharpness, is at most `-δ`. -/
theorem equalCoupling_tilt_le_of_step_and_rise {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {β b ℓ δ : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (hstep : swapDefect4D G s β (2 * L) ≤ swapDefect4D G s b L + ℓ)
    (hrise : swapDefect4D G s b L + ℓ + δ ≤ swapDefect4D G s β L) :
    tiltSlope G s a β β L 0 +
        ∫ τ in (0 : ℝ)..1, (1 - τ) * tiltCurvature G s a β β L τ ≤ -δ := by
  have e := swapDefect4D_double_sub_eq_equalCoupling_tilt G hs a hβ L
  linarith

/-- **The rise of the reading from a floor of its slope.** For every continuous plaquette
    function, every side and `0 ≤ b ≤ β`: if the slope of the reading in the coupling is at
    least `σ` on `[b, β]`, the reading at `β` is at least the reading at `b` plus
    `σ (β - b)`. -/
theorem swapDefect4D_add_le_of_defectSlope_ge {s : G → ℝ} (hs : Continuous s) {b β σ : ℝ}
    (hb : 0 ≤ b) (hbβ : b ≤ β) (L : ℕ)
    (hσ : ∀ t ∈ Set.Icc b β, σ ≤ defectSlope s t L) :
    swapDefect4D G s b L + σ * (β - b) ≤ swapDefect4D G s β L := by
  have e := swapDefect4D_sub_eq_integral_defectSlope (G := G) hs hb hbβ L
  have hcont : Continuous fun t : ℝ ↦ defectSlope s t L :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_defectSlope hs t L).continuousAt
  have hmono : ∫ _t in b..β, σ ≤ ∫ t in b..β, defectSlope s t L :=
    intervalIntegral.integral_mono_on hbβ intervalIntegrable_const
      (hcont.intervalIntegrable b β) hσ
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hcomm : σ * (β - b) = (β - b) * σ := mul_comm _ _
  linarith

/-- **The fall of the tilt at equal couplings from a step between two couplings and a floor of
    the slope of the reading.** For `0 ≤ b ≤ β`: if `A(β; 2L) ≤ A(b; L) + ℓ`, the slope of the
    reading in the coupling at the side `L` is at least `σ` on `[b, β]`, and
    `ℓ + δ ≤ σ (β - b)`, then the tilt of the stapled step at equal couplings `β`, at every
    sharpness, is at most `-δ`. -/
theorem equalCoupling_tilt_le_of_step_and_slope {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {β b ℓ δ σ : ℝ} (hb : 0 ≤ b) (hbβ : b ≤ β) (L : ℕ) [NeZero L]
    (hstep : swapDefect4D G s β (2 * L) ≤ swapDefect4D G s b L + ℓ)
    (hσ : ∀ t ∈ Set.Icc b β, σ ≤ defectSlope s t L)
    (hsize : ℓ + δ ≤ σ * (β - b)) :
    tiltSlope G s a β β L 0 +
        ∫ τ in (0 : ℝ)..1, (1 - τ) * tiltCurvature G s a β β L τ ≤ -δ := by
  have hrise := swapDefect4D_add_le_of_defectSlope_ge G hs hb hbβ L hσ
  exact equalCoupling_tilt_le_of_step_and_rise G hs a (hb.trans hbβ) L hstep (by linarith)

/-! ## Section 4. The matching along the orbit of the two-loop step -/

/-- **The tilt at equal couplings pays the rise along the orbit.** For a faithful carrier `F`,
    a base side `M`, a coupling `x₀` and losses `δ`: at every `k`, with `x_k` the `k`-th point
    of the orbit of `x₀` under the explicit two-loop step and `N_k = 2 ^ k M`, some sharpness
    `a` and some ceiling `κ` of the curvature of the tilt of the stapled step from `x_{k+1}` to
    `x_{k+1}` on the side `N_k`, with `(1 - τ) κ τ` integrable on `[0, 1]`, have

    `tiltSlope a x_{k+1} x_{k+1} N_k 0 + (∫ (1 - τ) κ) + (A(x_{k+1}; N_k) - A(x_k; N_k)) ≤ δ k`. -/
def EqualCouplingTiltPaysTheRise {d : ℕ} (F : FaithfulGaugeCarrier G d) (M : ℕ) (x₀ : ℝ)
    (δ : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) [NeZero (dyadicConfBase M k)],
    ∃ (a : ℝ) (κ : ℝ → ℝ),
      IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) * κ τ) volume 0 1 ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        tiltCurvature G F.wilsonPlaq a ((carrierTwoLoopStep F)^[k + 1] x₀)
          ((carrierTwoLoopStep F)^[k + 1] x₀) (dyadicConfBase M k) τ ≤ κ τ) ∧
      tiltSlope G F.wilsonPlaq a ((carrierTwoLoopStep F)^[k + 1] x₀)
            ((carrierTwoLoopStep F)^[k + 1] x₀) (dyadicConfBase M k) 0 +
          (∫ τ in (0 : ℝ)..1, (1 - τ) * κ τ) +
          (swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k + 1] x₀)
              (dyadicConfBase M k) -
            swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀)
              (dyadicConfBase M k)) ≤ δ k

/-- **THE MATCHING ALONG THE ORBIT IS THE TILT AT EQUAL COUPLINGS PAYING THE RISE.** For a
    faithful carrier, a base side `M > 0` and a coupling `x₀ > 0`: the tilt at equal couplings
    pays the rise along the orbit with the losses `δ` if and only if, at every `k`, the box of
    the side `2 ^ (k + 1) M` at `x_{k+1}` reads at most the box of the side `2 ^ k M` at `x_k`
    plus `δ k`. -/
theorem equalCouplingTiltPaysTheRise_iff_oneSided_matching {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {M : ℕ} (hM : 0 < M) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (δ : ℕ → ℝ) :
    EqualCouplingTiltPaysTheRise G F M x₀ δ ↔
      ∀ k : ℕ,
        swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k + 1] x₀)
            (dyadicConfBase M (k + 1)) ≤
          swapDefect4D G F.wilsonPlaq ((carrierTwoLoopStep F)^[k] x₀) (dyadicConfBase M k) +
            δ k := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hside : ∀ k : ℕ, dyadicConfBase M (k + 1) = 2 * dyadicConfBase M k := by
    intro k
    unfold dyadicConfBase
    ring
  have hx : ∀ k : ℕ, 0 ≤ (carrierTwoLoopStep F)^[k + 1] x₀ := fun k ↦
    (iterate_carrierTwoLoopStep_pos F hx₀ (k + 1)).le
  constructor
  · intro hpay k
    have : NeZero (dyadicConfBase M k) := ⟨(dyadicConfBase_pos hM k).ne'⟩
    obtain ⟨a, κ, hκ, hcurv, hbud⟩ := hpay k
    have hle := swapDefect4D_double_le_of_equalCoupling_tilt_ceiling G hs a (hx k)
      (dyadicConfBase M k) hκ hcurv
    rw [hside k]
    linarith
  · intro hmatch k _
    refine ⟨0, tiltCurvature G F.wilsonPlaq 0 ((carrierTwoLoopStep F)^[k + 1] x₀)
      ((carrierTwoLoopStep F)^[k + 1] x₀) (dyadicConfBase M k), ?_, fun τ _ ↦ le_rfl, ?_⟩
    · exact ((continuous_const.sub continuous_id').mul
        (continuous_tiltCurvature G hs 0 _ _ (dyadicConfBase M k))).intervalIntegrable 0 1
    · have e := swapDefect4D_double_sub_eq_equalCoupling_tilt G hs 0 (hx k)
        (dyadicConfBase M k)
      have hm := hmatch k
      rw [hside k] at hm
      linarith

/-- **A COLD SEQUENCE FROM THE TILT AT EQUAL COUPLINGS PAYING THE RISE.** For a faithful
    carrier, a base side `M > 0` and a coupling `x₀ > 0`: from the box of the side `M` at `x₀`
    under the bar by `Δ`, and the tilt at equal couplings paying the rise along the orbit of
    `x₀` with losses whose partial sums are at most `Δ`: a cold sequence with summable two-loop
    steps on the base `M`. -/
theorem coldSequence_of_entry_and_equalCoupling_tilt_paying_the_rise {d : ℕ}
    (F : FaithfulGaugeCarrier G d) {M : ℕ} (hM : 0 < M) {x₀ Δ : ℝ} {δ : ℕ → ℝ}
    (hx₀ : 0 < x₀)
    (hΔ : ∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ Δ)
    (hentry : swapDefect4D G F.wilsonPlaq x₀ (dyadicConfBase M 0) + Δ ≤ 1 / 80)
    (hpay : EqualCouplingTiltPaysTheRise G F M x₀ δ) :
    ColdSequenceWithSummableTwoLoopSteps F M :=
  coldSequence_of_entry_and_oneSided_matching_of_pos F hM hx₀ hΔ hentry
    ((equalCouplingTiltPaysTheRise_iff_oneSided_matching G F hM hx₀ δ).mp hpay)

end Rep

/-! ## Section 5. SU(2): the entry box is in the library -/

/-- **FOR SU(2) THE COLD SEQUENCE FROM THE TILT AT EQUAL COUPLINGS ALONE.** For every margin
    `Δ < 1 / 80` there is a base side `M > 0` such that, from every coupling
    `0 < x₀ ≤ 241 / 2000`, the tilt at equal couplings paying the rise along the orbit of `x₀`
    under the explicit two-loop step, with losses whose partial sums are at most `Δ`, gives a
    cold sequence with summable two-loop steps on the base `M`. -/
theorem su2_coldSequence_of_equalCoupling_tilt_paying_the_rise {Δ : ℝ} (hΔ : Δ < 1 / 80) :
    ∃ M : ℕ, 0 < M ∧ ∀ {x₀ : ℝ} {δ : ℕ → ℝ}, 0 < x₀ → x₀ ≤ 241 / 2000 →
      (∀ k : ℕ, ∑ j ∈ Finset.range k, δ j ≤ Δ) →
      EqualCouplingTiltPaysTheRise SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful) M x₀ δ →
      ColdSequenceWithSummableTwoLoopSteps
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful) M := by
  obtain ⟨M, hM, h⟩ := su2_coldSequence_of_oneSided_matching hΔ
  refine ⟨M, hM, ?_⟩
  intro x₀ δ hx hx' hsum hpay
  exact h hx hx' hsum
    ((equalCouplingTiltPaysTheRise_iff_oneSided_matching SU2Group _ hM hx δ).mp hpay)

end

end Aperanton.FallOfTheTiltAtEqualCouplingsOnColdBoxesAndTheMatchingAlongTheTwoLoopOrbit4D
