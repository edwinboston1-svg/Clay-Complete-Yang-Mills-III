/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D
import Aperanton.CouplingInterpolationBoundsAndTheBridgeFromTheColdWindowToTheTwoLoopThreshold4D

/-!
# The stapled block step from the slope at tilt zero and the weighted integral of the curvature
of the tilt

Namespace
`Aperanton.WeightedIntegralOfTheCurvatureOfTheStapledTiltAndTheStepFromTheSlopeAtTiltZero4D`.

For one stapled block step from the side `2L` at the coupling `β` to the side `L` at the
reference coupling `b`, the tilted comparison `tiltDefect` (root 802) has the slope `tiltSlope`
and the curvature `tiltCurvature` (root 955), and its values at the tilts `0` and `1` are the
comparisons `A(b; L)` and `A(β; 2L)`. Roots 955, 1462 and 1471 bound the value at tilt `1` by
the value at tilt `0`, the slope at tilt `0` and half of a bound of the curvature on `[0, 1]`.
This module replaces that half by the weighted integral: the weight is `1 - τ`.

* `continuous_tiltCurvature`: the curvature of the tilt is a continuous function of the tilt.
* `swapDefect4D_eq_tiltSlope_zero_add_integral_tiltCurvature`: THE IDENTITY. For `β, b ≥ 0`,

  `A(β; 2L) = A(b; L) + tiltSlope 0 + ∫ τ in 0..1, (1 - τ) tiltCurvature τ`.

* `swapDefect4D_le_of_tiltSlope_zero_and_ceiling`: THE STEP. If `tiltCurvature τ ≤ κ τ` on
  `[0, 1]` and `(1 - τ) κ τ` is integrable on `[0, 1]`, then

  `A(β; 2L) ≤ A(b; L) + tiltSlope 0 + ∫ τ in 0..1, (1 - τ) κ τ`.

* `swapDefect4D_le_of_tiltSlope_zero_and_affine_ceiling`: with `κ τ = c₀ + c₁ τ` the integral
  is `c₀ / 2 + c₁ / 6`. At `c₁ = 0` this is the bound `c₀ / 2` of root 955.
* `integral_one_sub_mul_const`, `swapDefect4D_le_of_tiltSlope_zero_and_pieces`: with `[0, 1]`
  cut in `m` equal pieces and a bound `c j` of the curvature on the piece `[j / m, (j + 1) / m]`
  the integral is at most the sum over `j < m` of `c j (2 (m - j) - 1) / (2 m ^ 2)`. The weights
  add up to `1 / 2`, and the weight of the last piece is `1 / (2 m ^ 2)`.
* `swapDefect4D_le_of_effShift_and_ceiling`: the step of root 1471 through the shift of the
  mean of the coarse effective action, with the weighted integral in the place of `c_hi / 2`.
* `simple_gap_along_lastCold_and_tendsto_of_stapled_slope_and_ceiling_below`: the
  three conclusions of root 1462 (cold boxes at unbounded couplings, the mass gap
  `(13 / 80) / (M a_UV)` of the datum of the time-slice fields along the last cold couplings,
  their divergence) from `tiltSlope 0 + ∫ τ in 0..1, (1 - τ) κ τ ≤ 131 / 6300` at one colder
  coupling, for every coupling `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728`.
* `simple_gap_along_lastCold_and_tendsto_of_effShift_and_ceiling_where_cold_at_a_depth`:
  the three conclusions of root 1471 from

  `effShift + ∫ τ in 0..1, (1 - τ) κ τ + (8 β_c K (2d + 1) c + 1) deepBar (J N + 1) ≤ 1 / 45`

  asked only where the box of the side `2K`, `K = 2 ^ J N · N`, at the colder coupling reads at
  most `deepBar (J N + 1)`.

The hypothesis of each statement with a ceiling `κ` follows from the hypothesis of the statement
of roots 955, 1462 or 1471 it stands beside, with the constant ceiling `κ τ = c_hi`: the integral
of `(1 - τ) c_hi` over `[0, 1]` is `c_hi / 2`.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.WeightedIntegralOfTheCurvatureOfTheStapledTiltAndTheStepFromTheSlopeAtTiltZero4D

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
open Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D
open Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D
open Aperanton.CouplingInterpolationBoundsAndTheBridgeFromTheColdWindowToTheTwoLoopThreshold4D

noncomputable section

/-- The doubled side of a positive side is positive. -/
local instance instNeZeroTwoMulWeighted (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-! ## Section 1. The integral of `(1 - τ) c` over an interval -/

/-- The integral of `(1 - τ) c` over `[u, v]`. -/
theorem integral_one_sub_mul_const (c u v : ℝ) :
    ∫ τ in u..v, (1 - τ) * c = c * ((v - v ^ 2 / 2) - (u - u ^ 2 / 2)) := by
  have hF : ∀ τ : ℝ, HasDerivAt (fun x : ℝ ↦ c * (x - x ^ 2 / 2)) ((1 - τ) * c) τ := by
    intro τ
    have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 τ := hasDerivAt_id τ
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * τ) τ := by
      simpa using hasDerivAt_pow 2 τ
    have h : HasDerivAt (fun x : ℝ ↦ c * (x - x ^ 2 / 2)) (c * (1 - 2 * τ / 2)) τ :=
      (h1.sub (h2.div_const 2)).const_mul c
    exact h.congr_deriv (by ring)
  have hcont : Continuous fun τ : ℝ ↦ (1 - τ) * c :=
    (continuous_const.sub continuous_id').mul continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hF τ)
    (hcont.intervalIntegrable u v)]
  ring

/-- The integral of `(1 - τ) (c₀ + c₁ τ)` over `[0, 1]` is `c₀ / 2 + c₁ / 6`. -/
theorem integral_one_sub_mul_affine (c₀ c₁ : ℝ) :
    ∫ τ in (0 : ℝ)..1, (1 - τ) * (c₀ + c₁ * τ) = c₀ / 2 + c₁ / 6 := by
  have hF : ∀ τ : ℝ, HasDerivAt
      (fun x : ℝ ↦ c₀ * (x - x ^ 2 / 2) + c₁ * (x ^ 2 / 2 - x ^ 3 / 3))
      ((1 - τ) * (c₀ + c₁ * τ)) τ := by
    intro τ
    have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 τ := hasDerivAt_id τ
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * τ) τ := by
      simpa using hasDerivAt_pow 2 τ
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * τ ^ 2) τ := by
      simpa using hasDerivAt_pow 3 τ
    have h : HasDerivAt
        (fun x : ℝ ↦ c₀ * (x - x ^ 2 / 2) + c₁ * (x ^ 2 / 2 - x ^ 3 / 3))
        (c₀ * (1 - 2 * τ / 2) + c₁ * (2 * τ / 2 - 3 * τ ^ 2 / 3)) τ :=
      ((h1.sub (h2.div_const 2)).const_mul c₀).add
        (((h2.div_const 2).sub (h3.div_const 3)).const_mul c₁)
    exact h.congr_deriv (by ring)
  have hcont : Continuous fun τ : ℝ ↦ (1 - τ) * (c₀ + c₁ * τ) :=
    (continuous_const.sub continuous_id').mul
      (continuous_const.add (continuous_const.mul continuous_id'))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hF τ)
    (hcont.intervalIntegrable 0 1)]
  ring

/-! ## Section 2. The identity and the step with a ceiling of the curvature -/

section General

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The curvature of the tilt of the stapled step is continuous in the tilt.** -/
theorem continuous_tiltCurvature {s : G → ℝ} (hs : Continuous s) (a β b : ℝ) (L : ℕ)
    [NeZero L] : Continuous (tiltCurvature G s a β b L) := by
  have hSh : Continuous fun V : Link4D (boxHalf4D L) → G ↦ wilsonAction4D s b V :=
    continuous_wilsonAction4D_tilt G hs b
  have hSf : Continuous fun W : Link4D (boxFull4D L) → G ↦ wilsonAction4D s b W :=
    continuous_wilsonAction4D_tilt G hs b
  have hRh : Continuous (remHalf G s a β b L) :=
    (exp_polymerRem_stapled G (Nf := boxHalf4D (2 * L)) (Nc := boxHalf4D L) hs a β b).1
  have hRf : Continuous (remFull G s a β b L) :=
    (exp_polymerRem_stapled G (Nf := boxFull4D (2 * L)) (Nc := boxFull4D L) hs a β b).1
  have h1 : Continuous fun t : ℝ ↦
      expCov G (fun V ↦ wilsonAction4D s b V + t * remHalf G s a β b L V)
        (remHalf G s a β b L) (remHalf G s a β b L) :=
    continuous_expCov_tilt G hSh hRh hRh
  have h2 : Continuous fun t : ℝ ↦
      expCov G (fun W ↦ wilsonAction4D s b W + t * remFull G s a β b L W)
        (remFull G s a β b L) (remFull G s a β b L) :=
    continuous_expCov_tilt G hSf hRf hRf
  exact (continuous_const.mul h1).sub h2

/-- **THE IDENTITY.** For every continuous plaquette function, every sharpness `a`, couplings
    `β, b ≥ 0` and every side `L`: the comparison of the side `2L` at `β` is the comparison of
    the side `L` at `b` plus the slope of the tilt of the stapled step at tilt zero plus the
    integral over `[0, 1]` of `(1 - τ)` times the curvature of the tilt. -/
theorem swapDefect4D_eq_tiltSlope_zero_add_integral_tiltCurvature {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) (L : ℕ) [NeZero L] :
    swapDefect4D G s β (2 * L) =
      swapDefect4D G s b L + tiltSlope G s a β b L 0 +
        ∫ τ in (0 : ℝ)..1, (1 - τ) * tiltCurvature G s a β b L τ := by
  have h := eq_add_slope_add_integral_tangent
    (f := tiltDefect G s a β b L) (g := tiltSlope G s a β b L)
    (h := tiltCurvature G s a β b L)
    (fun t ↦ hasDerivAt_tiltDefect G hs a β b L t)
    (fun t ↦ (hasDerivAt_tiltSlope_eq_two_expVar_sub_expVar hs a β b L t).2)
    (continuous_tiltCurvature G hs a β b L)
  rw [tiltDefect_one G hs a hβ hb L, tiltDefect_zero G s a β b L] at h
  exact h

/-- **THE STEP WITH A CEILING OF THE CURVATURE.** If the curvature of the tilt is at most
    `κ τ` at every tilt of `[0, 1]`, and `(1 - τ) κ τ` is integrable on `[0, 1]`, then

    `A(β; 2L) ≤ A(b; L) + tiltSlope 0 + ∫ τ in 0..1, (1 - τ) κ τ`. -/
theorem swapDefect4D_le_of_tiltSlope_zero_and_ceiling {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) (L : ℕ) [NeZero L] {κ : ℝ → ℝ}
    (hκ : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) * κ τ) volume 0 1)
    (hcurv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, tiltCurvature G s a β b L τ ≤ κ τ) :
    swapDefect4D G s β (2 * L) ≤
      swapDefect4D G s b L + tiltSlope G s a β b L 0 +
        ∫ τ in (0 : ℝ)..1, (1 - τ) * κ τ := by
  rw [swapDefect4D_eq_tiltSlope_zero_add_integral_tiltCurvature G hs a hβ hb L]
  have hc : Continuous fun τ : ℝ ↦ (1 - τ) * tiltCurvature G s a β b L τ :=
    (continuous_const.sub continuous_id').mul (continuous_tiltCurvature G hs a β b L)
  have hmono := intervalIntegral.integral_mono_on (zero_le_one' ℝ)
    (hc.intervalIntegrable 0 1) hκ
    (fun τ hτ ↦ mul_le_mul_of_nonneg_left (hcurv τ hτ) (by linarith [hτ.2]))
  linarith

/-- **The step with an affine ceiling.** If the curvature of the tilt is at most `c₀ + c₁ τ` on
    `[0, 1]`, then `A(β; 2L) ≤ A(b; L) + tiltSlope 0 + c₀ / 2 + c₁ / 6`. -/
theorem swapDefect4D_le_of_tiltSlope_zero_and_affine_ceiling {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) (L : ℕ) [NeZero L] {c₀ c₁ : ℝ}
    (hcurv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, tiltCurvature G s a β b L τ ≤ c₀ + c₁ * τ) :
    swapDefect4D G s β (2 * L) ≤
      swapDefect4D G s b L + tiltSlope G s a β b L 0 + (c₀ / 2 + c₁ / 6) := by
  have hcont : Continuous fun τ : ℝ ↦ (1 - τ) * (c₀ + c₁ * τ) :=
    (continuous_const.sub continuous_id').mul
      (continuous_const.add (continuous_const.mul continuous_id'))
  have h := swapDefect4D_le_of_tiltSlope_zero_and_ceiling G hs a hβ hb L
    (κ := fun τ ↦ c₀ + c₁ * τ) (hcont.intervalIntegrable 0 1) hcurv
  rw [integral_one_sub_mul_affine] at h
  exact h

/-- **The step with a ceiling on each of `m` equal pieces.** If the curvature of the tilt is at
    most `c j` on the piece `[j / m, (j + 1) / m]`, for every `j < m`, then

    `A(β; 2L) ≤ A(b; L) + tiltSlope 0 + ∑ j < m, c j (2 (m - j) - 1) / (2 m ^ 2)`. -/
theorem swapDefect4D_le_of_tiltSlope_zero_and_pieces {s : G → ℝ} (hs : Continuous s)
    (a : ℝ) {β b : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) (L : ℕ) [NeZero L] {m : ℕ} (hm : 0 < m)
    (c : ℕ → ℝ)
    (hcurv : ∀ j < m, ∀ τ ∈ Set.Icc ((j : ℝ) / m) (((j : ℝ) + 1) / m),
      tiltCurvature G s a β b L τ ≤ c j) :
    swapDefect4D G s β (2 * L) ≤
      swapDefect4D G s b L + tiltSlope G s a β b L 0 +
        ∑ j ∈ Finset.range m, c j * ((2 * ((m : ℝ) - j) - 1) / (2 * (m : ℝ) ^ 2)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hfc : Continuous fun τ : ℝ ↦ (1 - τ) * tiltCurvature G s a β b L τ :=
    (continuous_const.sub continuous_id').mul (continuous_tiltCurvature G hs a β b L)
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun τ : ℝ ↦ (1 - τ) * tiltCurvature G s a β b L τ) (μ := volume)
    (a := fun k : ℕ ↦ (k : ℝ) / m) (n := m)
    (fun k _ ↦ hfc.intervalIntegrable _ _)
  simp only [Nat.cast_zero, zero_div, div_self hm0.ne'] at hsplit
  have hpiece : ∀ j ∈ Finset.range m,
      ∫ τ in ((j : ℝ) / m)..(((j + 1 : ℕ) : ℝ) / m),
          (1 - τ) * tiltCurvature G s a β b L τ ≤
        c j * ((2 * ((m : ℝ) - j) - 1) / (2 * (m : ℝ) ^ 2)) := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hjm' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hjm
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hcast : (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 := by push_cast; ring
    have hu : (j : ℝ) / m ≤ ((j + 1 : ℕ) : ℝ) / m := by
      rw [hcast]
      exact div_le_div_of_nonneg_right (by linarith) hm0.le
    have hv1 : ((j + 1 : ℕ) : ℝ) / m ≤ 1 := by
      rw [hcast, div_le_one hm0]
      exact hjm'
    have hcc : Continuous fun τ : ℝ ↦ (1 - τ) * c j :=
      (continuous_const.sub continuous_id').mul continuous_const
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hu
      (hfc.intervalIntegrable _ _) (hcc.intervalIntegrable _ _)
      (fun τ hτ ↦ mul_le_mul_of_nonneg_left
        (hcurv j hjm τ ⟨hτ.1, by rw [← hcast]; exact hτ.2⟩) (by linarith [hτ.2]))
    rw [integral_one_sub_mul_const] at hmono
    refine hmono.trans (le_of_eq ?_)
    rw [hcast]
    have hr : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hm0.ne'
    simp only [div_eq_mul_inv]
    linear_combination (-(c j) * (m : ℝ)⁻¹) * hr
  rw [swapDefect4D_eq_tiltSlope_zero_add_integral_tiltCurvature G hs a hβ hb L]
  have hsum := hsplit.symm.trans_le (Finset.sum_le_sum hpiece)
  linarith

end General

/-! ## Section 3. The step through the shift of the mean of the coarse effective action -/

section Rep

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The step of the stapled kernel from the shift of the mean of the coarse effective action
    and a ceiling of the curvature.** At the side `2N`, `b > 0`, `β ≥ 0`, any sharpness `a` and
    a ceiling `κ` of the curvature of the tilt on `[0, 1]` with `(1 - τ) κ τ` integrable:

    `A(β; 4N) ≤ A(b; 2N) + effShift + b · 4N (2d + 1) c (exp A(b; 2N) - 1)
        + ∫ τ in 0..1, (1 - τ) κ τ`. -/
theorem swapDefect4D_le_of_effShift_and_ceiling {d : ℕ} (R : ContUnitaryRep G d) {b β : ℝ}
    (hb : 0 < b) (hβ : 0 ≤ β) (a : ℝ) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] {κ : ℝ → ℝ}
    (hκ : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) * κ τ) volume 0 1)
    (hcurv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      tiltCurvature G (charPlaq G R) a β b (2 * N) τ ≤ κ τ) :
    swapDefect4D G (charPlaq G R) β (2 * (2 * N)) ≤
      swapDefect4D G (charPlaq G R) b (2 * N) + effShift G (charPlaq G R) a β b (2 * N) +
        b * (4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
            (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
          (Real.exp (swapDefect4D G (charPlaq G R) b (2 * N)) - 1)) +
        ∫ τ in (0 : ℝ)..1, (1 - τ) * κ τ := by
  have h2 := swapDefect4D_le_of_tiltSlope_zero_and_ceiling G (continuous_charPlaq G R) a hβ
    hb.le (2 * N) hκ hcurv
  have h3 := tiltSlope_zero_le_effShift_add G R hb a β N
  linarith

end Rep

/-! ## Section 4. The three conclusions from the weighted integral of a ceiling -/

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from the slope at tilt zero and the weighted integral of a ceiling of the
    curvature, at any colder coupling.** Let `(G, L)` be a compact connected simple Lie group,
    `M > 0` a base side, `a_UV > 0` a spacing and `Δ > 0` a shift. Suppose that for every
    coupling `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there are a colder
    coupling `β_c` of `[0, β_f - Δ]`, a sharpness `a` of the stapled kernel and a function `κ`
    with `(1 - τ) κ τ` integrable on `[0, 1]` such that the curvature of the tilt of the stapled
    step from the side `2N` at `β_f` to the side `N` at `β_c` is at most `κ τ` on `[0, 1]`, and

    `tiltSlope 0 + ∫ τ in 0..1, (1 - τ) κ τ ≤ 131 / 6300`.

    Then cold boxes exist at unbounded couplings, the datum of the time-slice fields along the
    last cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`, and the last cold
    couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_stapled_slope_and_ceiling_below
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero N], 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        ∃ (a : ℝ) (κ : ℝ → ℝ),
          IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) * κ τ) volume 0 1 ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1,
            tiltCurvature G L.carrier.wilsonPlaq a β_f β_c N τ ≤ κ τ) ∧
          tiltSlope G L.carrier.wilsonPlaq a β_f β_c N 0 +
              ∫ τ in (0 : ℝ)..1, (1 - τ) * κ τ ≤ 131 / 6300) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hcoarse : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        swapDefect4D G L.carrier.wilsonPlaq β_f (2 * N) ≤
          swapDefect4D G L.carrier.wilsonPlaq β_c N + 131 / 6300 := by
    intro β_f N hN hβ
    have : NeZero N := ⟨by omega⟩
    obtain ⟨β_c, h1, h2, a, κ, hκ, hcurv, hbud⟩ := hstep β_f N hN hβ
    have hy' : 0 ≤ β_f := by linarith
    have hw := swapDefect4D_le_of_tiltSlope_zero_and_ceiling G
      L.carrier.continuous_wilsonPlaq a hy' h1 N hκ hcurv
    exact ⟨β_c, h1, h2, by linarith⟩
  have hunb := simple_unboundedCold_of_coarse_step_below L (b := 2) (by norm_num) hΔ hcoarse
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

/-- **The three conclusions from the shift of the mean of the coarse effective action and the
    weighted integral of a ceiling of the curvature, asked where the colder box is deep cold.**
    With the group, the base side, the spacing, the shift as before, `J` any function of the
    side and `d` the dimension of the carrier: suppose that for every coupling
    `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728`, with `K = 2 ^ J N · N`,
    there is a coupling `β_c` of `(0, β_f - Δ]` such that, if the box of the side `2K` at `β_c`
    is at most `deepBar (J N + 1)`, there are a sharpness `a` of the stapled kernel and a
    function `κ` with `(1 - τ) κ τ` integrable on `[0, 1]` with: the curvature of the tilt of
    the stapled step from the side `4K` at `β_f` to the side `2K` at `β_c` is at most `κ τ` on
    `[0, 1]`, and

    `effShift + ∫ τ in 0..1, (1 - τ) κ τ + (8 β_c K (2d + 1) c + 1) deepBar (J N + 1) ≤ 1 / 45`,

    `effShift` the shift of the mean of the coarse effective action of that step and `c` the
    number of plaquettes of one layer of the slice `slice4 K`. Then the three conclusions
    hold. -/
theorem simple_gap_along_lastCold_and_tendsto_of_effShift_and_ceiling_where_cold_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero (2 ^ J N * N)] [NeZero (2 * (2 ^ J N * N))]
        [NeZero (2 * (2 * (2 ^ J N * N)))],
      32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 < β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          ∃ (a : ℝ) (κ : ℝ → ℝ),
            IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) * κ τ) volume 0 1 ∧
            (∀ τ ∈ Set.Icc (0 : ℝ) 1,
              tiltCurvature G (charPlaq G L.carrier.rep) a β_f β_c (2 * (2 ^ J N * N)) τ ≤
                κ τ) ∧
            effShift G (charPlaq G L.carrier.rep) a β_f β_c (2 * (2 ^ J N * N)) +
                (∫ τ in (0 : ℝ)..1, (1 - τ) * κ τ) +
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
  obtain ⟨a, κ, hκ, hcurv, hbud⟩ := hE hcold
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
  have hw := swapDefect4D_le_of_effShift_and_ceiling G L.carrier.rep h1 hy' a
    (2 ^ J N * N) hκ hcurv
  have hQ0 : 0 ≤ β_c * (4 * ((2 ^ J N * N : ℕ) : ℝ) * (2 * (L.repDim : ℝ) + 1) *
      (Fintype.card (Link3D (slice4 (2 ^ J N * N)) ⊕
        Plaquette3D (slice4 (2 ^ J N * N))) : ℝ)) := by positivity
  have h5 := mul_le_mul_of_nonneg_left hx' hQ0
  linarith

end Simple

end

end Aperanton.WeightedIntegralOfTheCurvatureOfTheStapledTiltAndTheStepFromTheSlopeAtTiltZero4D
