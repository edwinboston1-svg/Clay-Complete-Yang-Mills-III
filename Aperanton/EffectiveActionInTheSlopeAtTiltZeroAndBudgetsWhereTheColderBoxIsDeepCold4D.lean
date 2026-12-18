/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
import Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D
import Aperanton.GapAlongTheLastColdCouplingsFromTheSlopeAtTiltZeroAndTheCurvatureOfTheTilt4D

/-!
# The mean of the coarse effective action in the slope at tilt zero of the stapled step, and
the budgets of the step asked only where the colder box is deep cold

Namespace
`Aperanton.EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D`.

For one stapled block step from the side `2L` at the coupling `β` to the side `L` at the
reference coupling `b`, the remainder is the coarse effective action less Wilson's action at
`b`: `R = log P - b S`, `P` the coarse Boltzmann weight and `S` the plaquette sum. The slope of
the tilted comparison at tilt zero, `2 ⟨R_half⟩ - ⟨R_full⟩` under Wilson's weight at `b`, splits
exactly into the part of `log P` and the part of `S`, and the part of `S` is `b` times the slope
of the comparison of Wilson's theory at `b`, which the layer bounds hold between two multiples
of `exp A - 1`.

* `effShift`: `2 ⟨log P_half⟩ - ⟨log P_full⟩`, the means of the coarse effective action of the
  half box and of the full box under Wilson's weight at `b`.
* `polymerRem_stapled_eq`, `continuous_coarseEffAction_stapled`,
  `continuous_wilsonAction4D_eff`, `ymExpect4D_polymerRem_stapled`: the remainder as a
  difference, and its mean.
* `tiltSlope_zero_eq_effShift_sub`: for every continuous plaquette function, every sharpness and
  all couplings, `tiltSlope a β b L 0 = effShift a β b L - b · defectSlope b L`.
* `tiltSlope_zero_le_effShift_add`, `effShift_sub_le_tiltSlope_zero`: at the side `2N`, the
  plaquette function of a representation and `b > 0`, the slope at tilt zero lies between
  `effShift - b · 4N (2d+1) c (exp A₀(b; N) - 1)` and
  `effShift + b · 4N (2d+1) c (exp A(b; 2N) - 1)`.
* `swapDefect4D_le_of_effShift_and_curvature`: THE STEP. With a bound `c_hi` of the curvature
  of the tilt on `[0, 1]`,

  `A(β; 4N) ≤ A(b; 2N) + effShift + b · 4N (2d+1) c (exp A(b; 2N) - 1) + c_hi / 2`.

The gap statements of this module ask their budget only at a colder coupling where the box of
the side `2K`, `K = 2 ^ J N · N`, reads at most `deepBar (J N + 1)`; `J` is any function of the
side.

* `simple_gap_along_lastCold_and_tendsto_of_deep_step_below`: the three conclusions (cold boxes
  at unbounded couplings, the mass gap `(13 / 80) / (M a_UV)` along the last cold couplings,
  their divergence) from the step asked at a depth at one colder coupling.
* `simple_gap_along_lastCold_and_tendsto_of_sliceTermStep_where_cold_at_a_depth`: from the step
  by slice terms.
* `simple_gap_along_lastCold_and_tendsto_of_tiltZeroSlopeBound_where_cold_at_a_depth`: from the
  bound at tilt zero with the loss `1 / 45 - deepBar (J N + 1)`.
* `simple_gap_along_lastCold_and_tendsto_of_effShift_and_curvature_where_cold_at_a_depth`: from

  `effShift + c_hi / 2 + (8 β_c K (2d + 1) c + 1) deepBar (J N + 1) ≤ 1 / 45`

  for the stapled step at one sharpness, `c` the number of plaquettes of one layer of the slice
  of the side `4K`: the part of Wilson's action in the slope is paid at the depth.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D
open Aperanton.MultiscaleUVRGBlockPolymerEngine4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement Aperanton.Klitys
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
open Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D
open Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D

noncomputable section

/-- The doubled side of a positive side is positive. -/
local instance instNeZeroTwoMulEff (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-! ## Section 1. The slope at tilt zero through the mean of the coarse effective action -/

section General

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The shift of the mean of the coarse effective action.** For one stapled block step from
    the side `2L` at the coupling `β` to the side `L`: twice the mean of the coarse effective
    action of the half box less its mean on the full box, under Wilson's weight at the
    reference coupling `b`. -/
def effShift (s : G → ℝ) (a β b : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  2 * ymExpect4D G s b (boxHalf4D L)
      (coarseEffAction G
        (stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s a) s β) -
    ymExpect4D G s b (boxFull4D L)
      (coarseEffAction G
        (stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) s a) s β)

/-- The remainder of the stapled step is the coarse effective action less Wilson's action at
    the reference coupling. -/
lemma polymerRem_stapled_eq {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) (V : Link4D Nc → G) :
    polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b V =
      coarseEffAction G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V -
        wilsonAction4D s b V := by
  unfold polymerRem coarseEffAction decoration wilsonBoltzmann4D
  have hcb := coarseBoltzmann4D_stapled_pos G (Nf := Nf) (Nc := Nc) hs a β V
  rw [Real.log_div hcb.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- The coarse effective action of the stapled step is continuous. -/
lemma continuous_coarseEffAction_stapled {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a β : ℝ) :
    Continuous (coarseEffAction G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β) := by
  unfold coarseEffAction
  exact Continuous.log
    (PolymerSoftBlockAndCovariantWalsh4D.continuous_coarseBoltzmann4D G
      (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a) hs β)
    fun V ↦ (coarseBoltzmann4D_stapled_pos G (Nf := Nf) (Nc := Nc) hs a β V).ne'

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- Wilson's action is continuous. -/
lemma continuous_wilsonAction4D_eff {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (b : ℝ) :
    Continuous (wilsonAction4D s b : (Link4D N → G) → ℝ) := by
  unfold wilsonAction4D
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
    hs.comp (continuous_plaquetteHolonomy4D G p))

/-- The mean of the remainder of the stapled step under Wilson's weight at the reference
    coupling: the mean of the coarse effective action less `b` times the mean of the plaquette
    sum. -/
lemma ymExpect4D_polymerRem_stapled {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) :
    ymExpect4D G s b Nc (polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b) =
      ymExpect4D G s b Nc
          (coarseEffAction G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β) -
        b * ymExpect4D G s b Nc (plaqSum s) := by
  have hfun : polymerRem G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β b =
      fun V ↦ coarseEffAction G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V -
        wilsonAction4D s b V := funext (polymerRem_stapled_eq G hs a β b)
  have hW : (wilsonAction4D s b : (Link4D Nc → G) → ℝ) = fun U ↦ b * plaqSum s U := rfl
  rw [hfun, Aperanton.Peristrophe.ymExpect4D_sub hs b
    (continuous_coarseEffAction_stapled G hs a β) (continuous_wilsonAction4D_eff G hs b), hW,
    ymExpect4D_const_mul G s b Nc b (plaqSum s)]

/-- **The slope at tilt zero of the stapled step.** For every continuous plaquette function,
    every sharpness `a`, all couplings `β`, `b` and every side `L`: the slope of the tilted
    comparison at tilt zero is the shift of the mean of the coarse effective action less `b`
    times the slope of the comparison of the side `L` at `b`. -/
theorem tiltSlope_zero_eq_effShift_sub {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) (L : ℕ)
    [NeZero L] :
    tiltSlope G s a β b L 0 = effShift G s a β b L - b * defectSlope s b L := by
  have h0 := (tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature hs a β b L).1
  have hL : 0 < L := NeZero.pos L
  have hh : meanActionHalf s b L = ymExpect4D G s b (boxHalf4D L) (plaqSum s) :=
    meanActionHalf_of_pos s b hL
  have hf : meanActionFull s b L = ymExpect4D G s b (boxFull4D L) (plaqSum s) :=
    meanActionFull_of_pos s b hL
  have e1 := ymExpect4D_polymerRem_stapled G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L)
    hs a β b
  have e2 := ymExpect4D_polymerRem_stapled G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L)
    hs a β b
  have h1 : tiltSlope G s a β b L 0 =
      2 * ymExpect4D G s b (boxHalf4D L)
          (polymerRem G (stapledBlockKer G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) s a)
            s β b) -
        ymExpect4D G s b (boxFull4D L)
          (polymerRem G (stapledBlockKer G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) s a)
            s β b) := h0
  rw [h1, e1, e2]
  unfold effShift defectSlope
  rw [hh, hf]
  ring

end General

/-! ## Section 2. The part of Wilson's action between two multiples of `exp A - 1` -/

section Rep

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The slope at tilt zero from above.** At the side `2N`, for the plaquette function of a
    representation and `b > 0`: the slope at tilt zero is at most the shift of the mean of the
    coarse effective action plus `b · 4N (2d + 1) c (exp A - 1)`,
    `A = swapDefect4D G (charPlaq G R) b (2N)` the comparison of the colder box. -/
theorem tiltSlope_zero_le_effShift_add {d : ℕ} (R : ContUnitaryRep G d) {b : ℝ} (hb : 0 < b)
    (a β : ℝ) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] :
    tiltSlope G (charPlaq G R) a β b (2 * N) 0 ≤
      effShift G (charPlaq G R) a β b (2 * N) +
        b * (4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
            (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
          (Real.exp (swapDefect4D G (charPlaq G R) b (2 * N)) - 1)) := by
  rw [tiltSlope_zero_eq_effShift_sub G (continuous_charPlaq G R) a β b (2 * N)]
  have h := neg_le_defectSlope_of_half_box G R hb N
  have h2 := mul_le_mul_of_nonneg_left h hb.le
  linarith

/-- **The slope at tilt zero from below.** With the comparison of the quarter box in the place
    of the comparison of the half box. -/
theorem effShift_sub_le_tiltSlope_zero {d : ℕ} (R : ContUnitaryRep G d) {b : ℝ} (hb : 0 < b)
    (a β : ℝ) (N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))] :
    effShift G (charPlaq G R) a β b (2 * N) -
        b * (4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
            (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
          (Real.exp (exactAxis0Defect G R b N (slice4 N)) - 1)) ≤
      tiltSlope G (charPlaq G R) a β b (2 * N) 0 := by
  rw [tiltSlope_zero_eq_effShift_sub G (continuous_charPlaq G R) a β b (2 * N)]
  have h := defectSlope_le_of_quarter_box G R hb N
  have h2 := mul_le_mul_of_nonneg_left h hb.le
  linarith

/-- **The step of the stapled kernel from the shift of the mean of the coarse effective action
    and the curvature.** At the side `2N`, `b > 0`, `β ≥ 0`, any sharpness `a` and a bound
    `c_hi` of the curvature of the tilt on `[0, 1]`:

    `A(β; 4N) ≤ A(b; 2N) + effShift + b · 4N (2d + 1) c (exp A(b; 2N) - 1) + c_hi / 2`. -/
theorem swapDefect4D_le_of_effShift_and_curvature {d : ℕ} (R : ContUnitaryRep G d) {b β : ℝ}
    (hb : 0 < b) (hβ : 0 ≤ β) (a : ℝ) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] {c_hi : ℝ}
    (hcurv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      tiltCurvature G (charPlaq G R) a β b (2 * N) τ ≤ c_hi) :
    swapDefect4D G (charPlaq G R) β (2 * (2 * N)) ≤
      swapDefect4D G (charPlaq G R) b (2 * N) + effShift G (charPlaq G R) a β b (2 * N) +
        b * (4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
            (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
          (Real.exp (swapDefect4D G (charPlaq G R) b (2 * N)) - 1)) +
        (1 / 2 : ℝ) * c_hi := by
  obtain ⟨_, hup, _⟩ := tiltSlope_zero_and_twoSided_bounds_of_tiltCurvature
    (continuous_charPlaq G R) a β b (2 * N)
  have h2 := (hup hcurv).2 hβ hb.le
  have h3 := tiltSlope_zero_le_effShift_add G R hb a β N
  linarith

end Rep

/-! ## Section 3. The budgets asked where the colder box is deep cold -/

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from the step asked at a depth, at one colder coupling.** Let `(G, L)` be a compact
    connected simple Lie group, `M > 0` a base side, `a_UV > 0` a spacing, `Δ > 0` a shift and
    `J` any function of the side. If every coupling `β_f ≥ dobrushinColdCeiling d` and every side
    `N ≥ 32 · 13728` admit a coupling `β_c` of `[0, β_f - Δ]` for which the box of the side
    `2 (2 (2 ^ J N · N))` at `β_f` is at most `1 / 45` whenever the box of the side
    `2 (2 ^ J N · N)` at `β_c` is at most `deepBar (J N + 1)`, then cold boxes exist at unbounded
    couplings, the datum of the time-slice fields along the last cold couplings of the base has
    the mass gap `(13 / 80) / (M a_UV)`, and the last cold couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_deep_step_below
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          swapDefect4D G L.carrier.wilsonPlaq β_f (2 * (2 * (2 ^ J N * N))) ≤ 1 / 45)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hunb := simple_unboundedCold_of_deep_step_below L J hΔ hstep
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

/-- **The three conclusions from the step by slice terms, asked where the colder box is deep
    cold.** With the group, the base side, the spacing, the shift and the function `J` as
    before: suppose that for every coupling `β_f ≥ dobrushinColdCeiling d` and every side
    `N ≥ 32 · 13728`, with `K = 2 ^ J N · N`, there is a coupling `β_c` of `[0, β_f - Δ]` such
    that, if the box of the side `2K` at `β_c` is at most `deepBar (J N + 1)`, the step by slice
    terms holds at the half side `K` with the factor `4 deepBar (J N + 1)` and the budget
    `1 / 45 - deepBar (J N + 1)`. Then the three conclusions hold. -/
theorem simple_gap_along_lastCold_and_tendsto_of_sliceTermStep_where_cold_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero (2 ^ J N * N)] [NeZero (2 * (2 ^ J N * N))]
        [NeZero (2 * (2 * (2 ^ J N * N)))],
      32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          SliceTermStep L.carrier.rep β_c β_f (4 * deepBar (J N + 1))
            (1 / 45 - deepBar (J N + 1)) (2 ^ J N * N))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_deep_step_below L M ha hΔ J ?_
  intro β_f N hN hβ
  have hK : 0 < 2 ^ J N * N := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (by omega)
  have i1 : NeZero (2 ^ J N * N) := ⟨hK.ne'⟩
  have i2 : NeZero (2 * (2 ^ J N * N)) := ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  have i4 : NeZero (2 * (2 * (2 ^ J N * N))) :=
    ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero hK.ne')⟩
  obtain ⟨β_c, h1, h2, hS⟩ := hstep β_f N hN hβ
  refine ⟨β_c, h1, h2, fun hcold ↦ ?_⟩
  have hS' := hS hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  rw [hplaq] at hcold ⊢
  have hy' : 0 ≤ β_f := by
    have h0 := (simple_dobrushin_cold_window G L).1
    linarith
  have hbar := deepBar_le (J N + 1)
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G L.carrier.rep) β_c (2 * (2 ^ J N * N)) :=
    (interfaceICrit_swapDefect4D_char G L.carrier.rep).hA_nonneg β_c (2 * (2 ^ J N * N))
  have hx := UnboundedCold.exp_sub_one_le_two_mul hA0 (by linarith)
  have hσ : 2 * (Real.exp (swapDefect4D G (charPlaq G L.carrier.rep) β_c
      (2 * (2 ^ J N * N))) - 1) ≤ 4 * deepBar (J N + 1) := by linarith
  have hw := swapDefect4D_le_of_sliceTermStep L.carrier.rep h1 hy' (2 ^ J N * N) hσ hS'
  linarith

/-- **The three conclusions from the bound at tilt zero, asked where the colder box is deep
    cold.** With the group, the base side, the spacing, the shift and the function `J` as
    before: suppose that for every coupling `β_f ≥ dobrushinColdCeiling d` and every side
    `N ≥ 32 · 13728`, with `K = 2 ^ J N · N`, there is a coupling `β_c` of `[0, β_f - Δ]` such
    that, if the box of the side `2K` at `β_c` is at most `deepBar (J N + 1)`, the bound at tilt
    zero of the stapled step from `(β_c, 2K)` to `(β_f, 4K)` holds with the loss
    `1 / 45 - deepBar (J N + 1)`. Then the three conclusions hold. -/
theorem simple_gap_along_lastCold_and_tendsto_of_tiltZeroSlopeBound_where_cold_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero (2 * (2 ^ J N * N))],
      32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          TiltZeroSlopeBound G L.carrier.wilsonPlaq β_c β_f (1 / 45 - deepBar (J N + 1))
            (2 * (2 ^ J N * N)))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_deep_step_below L M ha hΔ J ?_
  intro β_f N hN hβ
  have hK : 0 < 2 ^ J N * N := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (by omega)
  have i2 : NeZero (2 * (2 ^ J N * N)) := ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  obtain ⟨β_c, h1, h2, hT⟩ := hstep β_f N hN hβ
  refine ⟨β_c, h1, h2, fun hcold ↦ ?_⟩
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  have hs : Continuous L.carrier.wilsonPlaq := by
    rw [hplaq]
    exact continuous_charPlaq G L.carrier.rep
  have hy' : 0 ≤ β_f := by
    have h0 := (simple_dobrushin_cold_window G L).1
    linarith
  have hw := swapDefect4D_le_of_tiltZeroSlopeBound hs hy' h1 (hT hcold)
  linarith

/-- **The three conclusions from the shift of the mean of the coarse effective action and the
    curvature of the tilt, asked where the colder box is deep cold.** With the group, the base
    side, the spacing, the shift and the function `J` as before, `d` the dimension of the
    carrier: suppose that for every coupling `β_f ≥ dobrushinColdCeiling d` and every side
    `N ≥ 32 · 13728`, with `K = 2 ^ J N · N`, there is a coupling `β_c` of `(0, β_f - Δ]` such
    that, if the box of the side `2K` at `β_c` is at most `deepBar (J N + 1)`, there are a
    sharpness `a` of the stapled kernel and a number `c_hi` with: the curvature of the tilt of
    the stapled step from the side `4K` at `β_f` to the side `2K` at `β_c` is at most `c_hi` on
    `[0, 1]`, and

    `effShift + c_hi / 2 + (8 β_c K (2d + 1) c + 1) deepBar (J N + 1) ≤ 1 / 45`,

    `effShift` the shift of the mean of the coarse effective action of that step and `c` the
    number of plaquettes of one layer of the slice `slice4 K`. Then the three conclusions
    hold. -/
theorem simple_gap_along_lastCold_and_tendsto_of_effShift_and_curvature_where_cold_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero (2 ^ J N * N)] [NeZero (2 * (2 ^ J N * N))]
        [NeZero (2 * (2 * (2 ^ J N * N)))],
      32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 < β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          ∃ a c_hi : ℝ,
            (∀ τ ∈ Set.Icc (0 : ℝ) 1,
              tiltCurvature G (charPlaq G L.carrier.rep) a β_f β_c (2 * (2 ^ J N * N)) τ ≤
                c_hi) ∧
            effShift G (charPlaq G L.carrier.rep) a β_f β_c (2 * (2 ^ J N * N)) +
                (1 / 2 : ℝ) * c_hi +
                (8 * β_c * ((2 ^ J N * N : ℕ) : ℝ) * (2 * (L.repDim : ℝ) + 1) *
                    (Fintype.card (Link3D (slice4 (2 ^ J N * N)) ⊕
                      Plaquette3D (slice4 (2 ^ J N * N))) : ℝ) + 1) *
                  deepBar (J N + 1) ≤ 1 / 45)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_deep_step_below L M ha hΔ J ?_
  intro β_f N hN hβ
  have hK : 0 < 2 ^ J N * N := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) (by omega)
  have i1 : NeZero (2 ^ J N * N) := ⟨hK.ne'⟩
  have i2 : NeZero (2 * (2 ^ J N * N)) := ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  have i4 : NeZero (2 * (2 * (2 ^ J N * N))) :=
    ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero hK.ne')⟩
  obtain ⟨β_c, h1, h2, hE⟩ := hstep β_f N hN hβ
  refine ⟨β_c, h1.le, h2, fun hcold ↦ ?_⟩
  obtain ⟨a, c_hi, hcurv, hbud⟩ := hE hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  rw [hplaq] at hcold ⊢
  have hy' : 0 ≤ β_f := by
    have h0 := (simple_dobrushin_cold_window G L).1
    linarith
  have hbar := deepBar_le (J N + 1)
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G L.carrier.rep) β_c (2 * (2 ^ J N * N)) :=
    (interfaceICrit_swapDefect4D_char G L.carrier.rep).hA_nonneg β_c (2 * (2 ^ J N * N))
  have hx := UnboundedCold.exp_sub_one_le_two_mul hA0 (by linarith)
  have hx' : Real.exp (swapDefect4D G (charPlaq G L.carrier.rep) β_c
      (2 * (2 ^ J N * N))) - 1 ≤ 2 * deepBar (J N + 1) := by linarith
  have hw := swapDefect4D_le_of_effShift_and_curvature G L.carrier.rep h1 hy' a
    (2 ^ J N * N) hcurv
  have hQ0 : 0 ≤ β_c * (4 * ((2 ^ J N * N : ℕ) : ℝ) * (2 * (L.repDim : ℝ) + 1) *
      (Fintype.card (Link3D (slice4 (2 ^ J N * N)) ⊕
        Plaquette3D (slice4 (2 ^ J N * N))) : ℝ)) := by positivity
  have h5 := mul_le_mul_of_nonneg_left hx' hQ0
  linarith

end Simple

end

end Aperanton.EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D
