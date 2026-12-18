/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D

/-!
# The step of the comparison from a bound of the slope along the tilt that is relative to the
comparison and its logarithm, and the rates that a depth pays

The tilt of the stapled step joins Wilson's weight at a colder coupling `b` on the side `L`
(tilt `0`) to the blocked weight of Wilson's theory at `β` on the side `2L` (tilt `1`). Its
comparison `D(t) = tiltDefect G s a β b L t` has the slope `tiltSlope G s a β b L t`:
`D(0) = swapDefect4D G s b L`, `D(1) = swapDefect4D G s β (2L)`.

## What is proved

* **The relative size of a slope** (`relRate`, `relRate_pos`):
  `relRate x = (exp x - 1) log (1 / (1 - exp (-x)))`. With `u = 1 - exp (-x)` it is
  `u log (1/u) / (1 - u)`, and `D' ≤ κ relRate D` reads `u' ≤ κ u log (1/u)`.
* **The law for real functions, with a rate that is a function of the tilt**
  (`one_sub_exp_neg_le_rpow_of_deriv_lt_rate_mul_relRate`). Let `f` have the derivative `f'`
  and `K` the derivative `k` everywhere, `K 0 = 0`, `0 < w < 1`, `1 - exp (-f 0) ≤ w`, and
  `w ^ exp (-K t) ≤ ū` on `[0, 1)`. If `f' t < k t · relRate (f t)` at every `t` of `[0, 1)`
  with `0 < f t` and `1 - exp (-f t) ≤ ū`, then `1 - exp (-f 1) ≤ w ^ exp (-K 1)`. The barrier
  is `-log (1 - w ^ exp (-K t))` (`barW`, `barB`); where the function meets it the function is
  positive and under `ū`, and the slope of the barrier is `k t` times the relative size there.
  With one rate (`one_sub_exp_neg_le_rpow_of_deriv_le_relRate`): `f' ≤ κ relRate f` there and
  `κ < κ'`, `0 ≤ κ'` give `1 - exp (-f 1) ≤ w ^ exp (-κ')`.
* **The bounds asked of the stapled step** (`RelativeSlopeRateAtCold`,
  `RelativeSlopeBoundAtCold`, `relativeSlopeRateAtCold_mono`): at every tilt `t` of `[0, 1)`
  with `0 < D(t)` and `1 - exp (-D(t)) ≤ ū`, `tiltSlope t ≤ k t · relRate (D(t))`; with one
  rate, `k t = κ`.
* **The step** (`one_sub_exp_neg_swapDefect4D_le_rpow_of_relativeSlopeRateAtCold`,
  `exp_neg_mul_log_le_log_of_relativeSlopeRateAtCold`,
  `one_sub_exp_neg_swapDefect4D_le_rpow_of_relativeSlopeBoundAtCold`). For a continuous
  plaquette function and couplings `β, b ≥ 0`: with `1 - exp (-A(b; L)) ≤ w`, a function `K`
  with `K 0 = 0` whose derivative is above the rate on `[0, 1)`, and `w ^ exp (-K t) ≤ ū` on
  `[0, 1)`,

  `1 - exp (-A(β; 2L)) ≤ w ^ exp (-K 1)`,

  and, where `A(β; 2L) > 0`, `exp (-K 1) log (1/w) ≤ log (1 / (1 - exp (-A(β; 2L))))`: the
  logarithm of `1 / (1 - exp (-A))` falls by at most the factor `exp (-K 1)` over the step.
* **The step to the bar** (`le_of_one_sub_exp_neg_le_one_div_46`,
  `swapDefect4D_le_of_relativeSlopeRateAtCold`, `swapDefect4D_le_of_relativeSlopeBoundAtCold`):
  `A(β; 2L) ≤ 1/45` when `A(b; L) ≤ w`, `w ^ exp (-K t) ≤ 1/46` on `[0, 1]` and the bound holds
  with `ū = 1/46`.
* **What a depth pays** (`deepBar_succ_rpow_le`): `deepBar (j + 1) ^ exp (-x) ≤ 1/46` whenever
  `exp x ≤ 2 ^ j + 1`, since `deepBar (j + 1) ≤ (1/46) ^ (2 ^ j + 1)`.
* **The gap** (`simple_gap_along_lastCold_and_tendsto_of_relative_rate_where_cold_at_a_depth`,
  `simple_gap_along_lastCold_and_tendsto_of_relative_rate_integral_where_cold_at_a_depth`,
  `simple_gap_along_lastCold_and_tendsto_of_relative_slope_where_cold_at_a_depth`). For every
  compact connected simple Lie group, `J` any function of the side and `K = 2 ^ J N · N`: cold
  boxes at unbounded couplings, the mass gap `(13/80) / (M a_UV)` of the time-slice datum along
  the last cold couplings and the divergence of those couplings, if every coupling
  `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` admit a colder coupling `β_c`
  of `[0, β_f - Δ]` such that, where the box of the side `2K` at `β_c` is at most
  `deepBar (J N + 1)`, some sharpness of the stapled kernel has the bound with `ū = 1/46` for
  the step from `(β_c, 2K)` to `(β_f, 4K)` with a continuous rate `κ(t) ≥ 0` on `[0, 1]` and
  `exp (∫₀¹ κ) < 2 ^ J N + 1`; with one rate `κ ≥ 0`, `exp κ < 2 ^ J N + 1`.

## The sizes

A comparison of the form `u = 2 exp (-m L)` whose rate `m` moves along the tilt has the slope
`-(m'/m) u log (2/u)`: the slope is the relative speed of the rate times `u log (2/u)`. At the
value `1/45` of the comparison a slope `ε` is `ε / relRate (1/45)` times the relative size,
about `0.26` for `ε = 1/45`; at the depth `J` every rate whose integral over the tilt is below
`log (2 ^ J + 1)` is paid: below `log 2` where `J = 0`, the walk of the ratio four.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.RelativeSlopeAlongTheTiltOfTheStapledStepAndRatesPaidByADepth4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledStepAtColdTiltsAndSelfResettingGain4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D

noncomputable section

/-- The doubled side of a positive side is positive. -/
local instance instNeZeroTwoMulRel (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

/-! ## Part 1. Real functions: a slope relative to the function and its logarithm -/

/-- **The relative size of a slope** at the value `x` of a comparison:
    `(exp x - 1) log (1 / (1 - exp (-x)))`. With `u = 1 - exp (-x)` it is
    `u log (1/u) / (1 - u)`. -/
def relRate (x : ℝ) : ℝ := (Real.exp x - 1) * Real.log (1 / (1 - Real.exp (-x)))

/-- The relative size is positive at a positive value. -/
lemma relRate_pos {x : ℝ} (hx : 0 < x) : 0 < relRate x := by
  have h1 : 1 < Real.exp x := by
    have := Real.add_one_lt_exp hx.ne'
    linarith
  have h2 : Real.exp (-x) < 1 := by
    have h := Real.exp_lt_exp.mpr (by linarith : -x < 0)
    rwa [Real.exp_zero] at h
  have h3 : 0 < 1 - Real.exp (-x) := by linarith
  have h4 : 1 < 1 / (1 - Real.exp (-x)) := by
    rw [lt_div_iff₀ h3]
    linarith [Real.exp_pos (-x)]
  exact mul_pos (by linarith) (Real.log_pos h4)

/-- The barrier of the relative law in the variable `1 - exp (-D)`, at the value `x` of the
    integral of the rate: `w ^ exp (-x)`, written through the exponential. -/
def barW (w x : ℝ) : ℝ := Real.exp (Real.log w * Real.exp (-x))

lemma barW_pos (w x : ℝ) : 0 < barW w x := Real.exp_pos _

lemma barW_lt_one {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (x : ℝ) : barW w x < 1 := by
  have hneg : Real.log w * Real.exp (-x) < 0 :=
    mul_neg_of_neg_of_pos (Real.log_neg hw0 hw1) (Real.exp_pos _)
  have h := Real.exp_lt_exp.mpr hneg
  rwa [Real.exp_zero] at h

lemma barW_zero {w : ℝ} (hw0 : 0 < w) : barW w 0 = w := by
  unfold barW
  rw [neg_zero, Real.exp_zero, mul_one, Real.exp_log hw0]

lemma barW_eq_rpow {w : ℝ} (hw0 : 0 < w) (x : ℝ) : barW w x = w ^ Real.exp (-x) := by
  unfold barW
  rw [Real.rpow_def_of_pos hw0]

lemma log_barW (w x : ℝ) : Real.log (barW w x) = Real.log w * Real.exp (-x) := by
  unfold barW
  rw [Real.log_exp]

/-- The derivative of the barrier `barW` along a function `K` of the derivative `k`: `k` times
    the barrier times the logarithm of its inverse. -/
lemma hasDerivAt_barW_comp (w : ℝ) {K : ℝ → ℝ} {k t : ℝ} (hK : HasDerivAt K k t) :
    HasDerivAt (fun y : ℝ ↦ barW w (K y))
      (k * (barW w (K t) * (-Real.log (barW w (K t))))) t := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -K y) (-k) t := hK.neg
  have h3 := ((h1.exp).const_mul (Real.log w)).exp
  rw [log_barW]
  unfold barW
  convert h3 using 1
  ring

/-- The barrier of the relative law in the comparison itself: `-log (1 - barW)`. -/
def barB (w x : ℝ) : ℝ := -Real.log (1 - barW w x)

lemma barB_pos {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (x : ℝ) : 0 < barB w x := by
  unfold barB
  have h1 := barW_pos w x
  have h2 := barW_lt_one hw0 hw1 x
  have h3 := Real.log_neg (by linarith : (0 : ℝ) < 1 - barW w x) (by linarith)
  linarith

lemma exp_neg_barB {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (x : ℝ) :
    Real.exp (-barB w x) = 1 - barW w x := by
  unfold barB
  have h2 := barW_lt_one hw0 hw1 x
  rw [neg_neg, Real.exp_log (by linarith)]

lemma hasDerivAt_barB_comp {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) {K : ℝ → ℝ} {k t : ℝ}
    (hK : HasDerivAt K k t) :
    HasDerivAt (fun y : ℝ ↦ barB w (K y))
      (k * (barW w (K t) * (-Real.log (barW w (K t)))) / (1 - barW w (K t))) t := by
  have hne : 1 - barW w (K t) ≠ 0 := by
    have := barW_lt_one hw0 hw1 (K t)
    linarith
  have h2 := (((hasDerivAt_barW_comp w hK).const_sub 1).log hne).neg
  unfold barB
  convert h2 using 1
  ring

/-- **The law for real functions, with a rate that is a function of the tilt.** Let `f` have
    the derivative `f'` and `K` the derivative `k` everywhere, `K 0 = 0`, `0 < w < 1`,
    `1 - exp (-f 0) ≤ w`, and `w ^ exp (-K t) ≤ ū` on `[0, 1)`. If
    `f' t < k t · relRate (f t)` at every `t` of `[0, 1)` with `0 < f t` and
    `1 - exp (-f t) ≤ ū`, then `1 - exp (-f 1) ≤ w ^ exp (-K 1)`. -/
theorem one_sub_exp_neg_le_rpow_of_deriv_lt_rate_mul_relRate {f f' K k : ℝ → ℝ} {w ū : ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (hK : ∀ t : ℝ, HasDerivAt K (k t) t)
    (hK0 : K 0 = 0) (hw0 : 0 < w) (hw1 : w < 1) (h0 : 1 - Real.exp (-f 0) ≤ w)
    (hū : ∀ t ∈ Set.Ico (0 : ℝ) 1, w ^ Real.exp (-K t) ≤ ū)
    (h : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < f t → 1 - Real.exp (-f t) ≤ ū →
      f' t < k t * relRate (f t)) :
    1 - Real.exp (-f 1) ≤ w ^ Real.exp (-K 1) := by
  have hfc : ContinuousOn f (Set.Icc 0 1) := fun t _ ↦
    (hf t).continuousAt.continuousWithinAt
  have hf' : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Set.Ici x) x :=
    fun x _ ↦ (hf x).hasDerivWithinAt
  have hBc : ContinuousOn (fun y : ℝ ↦ barB w (K y)) (Set.Icc 0 1) := fun t _ ↦
    (hasDerivAt_barB_comp hw0 hw1 (hK t)).continuousAt.continuousWithinAt
  have hB' : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt (fun y : ℝ ↦ barB w (K y))
      (k x * (barW w (K x) * (-Real.log (barW w (K x)))) / (1 - barW w (K x)))
      (Set.Ici x) x :=
    fun x _ ↦ (hasDerivAt_barB_comp hw0 hw1 (hK x)).hasDerivWithinAt
  have ha : f 0 ≤ barB w (K 0) := by
    unfold barB
    rw [hK0, barW_zero hw0]
    have h1 : 1 - w ≤ Real.exp (-f 0) := by linarith
    have h2 : Real.log (1 - w) ≤ -f 0 :=
      (Real.log_le_iff_le_exp (by linarith)).mpr h1
    linarith
  have hbound : ∀ x ∈ Set.Ico (0 : ℝ) 1, f x = barB w (K x) →
      f' x < k x * (barW w (K x) * (-Real.log (barW w (K x)))) / (1 - barW w (K x)) := by
    intro x hx heq
    have hWl := barW_lt_one hw0 hw1 (K x)
    have hfx : 0 < f x := by
      rw [heq]
      exact barB_pos hw0 hw1 (K x)
    have hexp : Real.exp (-f x) = 1 - barW w (K x) := by
      rw [heq]
      exact exp_neg_barB hw0 hw1 (K x)
    have hu : 1 - Real.exp (-f x) = barW w (K x) := by linarith
    have hle : 1 - Real.exp (-f x) ≤ ū := by
      rw [hu, barW_eq_rpow hw0]
      exact hū x hx
    have hs := h x hx hfx hle
    have hne : 1 - barW w (K x) ≠ 0 := by linarith
    have hex : Real.exp (f x) = 1 / (1 - barW w (K x)) := by
      have h1 : Real.exp (f x) = (Real.exp (-f x))⁻¹ := by rw [Real.exp_neg, inv_inv]
      rw [h1, hexp, one_div]
    have hlog : Real.log (1 / barW w (K x)) = -Real.log (barW w (K x)) := by
      rw [one_div, Real.log_inv]
    have hrel : relRate (f x) =
        barW w (K x) * (-Real.log (barW w (K x))) / (1 - barW w (K x)) := by
      unfold relRate
      rw [hex, hu, hlog]
      field_simp
      ring
    rw [hrel] at hs
    calc f' x < k x * (barW w (K x) * (-Real.log (barW w (K x))) / (1 - barW w (K x))) := hs
      _ = k x * (barW w (K x) * (-Real.log (barW w (K x)))) / (1 - barW w (K x)) := by ring
  have key := image_le_of_deriv_right_lt_deriv_boundary' (f := f) (f' := f') (a := 0) (b := 1)
    hfc hf' (B := fun y : ℝ ↦ barB w (K y))
    (B' := fun x : ℝ ↦
      k x * (barW w (K x) * (-Real.log (barW w (K x)))) / (1 - barW w (K x)))
    ha hBc hB' hbound
  have h1 : f 1 ≤ barB w (K 1) := key (Set.right_mem_Icc.mpr zero_le_one)
  have h2 : Real.exp (-barB w (K 1)) ≤ Real.exp (-f 1) := Real.exp_le_exp.mpr (by linarith)
  rw [exp_neg_barB hw0 hw1, barW_eq_rpow hw0] at h2
  linarith

/-- **The law for real functions, with one rate.** Let `f` have the derivative `f'`
    everywhere, `0 < w < 1`, `1 - exp (-f 0) ≤ w`, `κ < κ'`, `0 ≤ κ'` and `w ^ exp (-κ') ≤ ū`.
    If `f' t ≤ κ relRate (f t)` at every `t` of `[0, 1)` with `0 < f t` and
    `1 - exp (-f t) ≤ ū`, then `1 - exp (-f 1) ≤ w ^ exp (-κ')`. -/
theorem one_sub_exp_neg_le_rpow_of_deriv_le_relRate {f f' : ℝ → ℝ} {w κ κ' ū : ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hw0 : 0 < w) (hw1 : w < 1) (h0 : 1 - Real.exp (-f 0) ≤ w)
    (hκ : κ < κ') (hκ' : 0 ≤ κ') (hū : w ^ Real.exp (-κ') ≤ ū)
    (h : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < f t → 1 - Real.exp (-f t) ≤ ū →
      f' t ≤ κ * relRate (f t)) :
    1 - Real.exp (-f 1) ≤ w ^ Real.exp (-κ') := by
  have hK : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ κ' * y) κ' t := fun t ↦ by
    have h1 := (hasDerivAt_id' t).const_mul κ'
    rwa [mul_one] at h1
  have hbar : ∀ t ∈ Set.Ico (0 : ℝ) 1, w ^ Real.exp (-(κ' * t)) ≤ ū := by
    intro t ht
    have hkt : κ' * t ≤ κ' := by
      have := mul_le_mul_of_nonneg_left ht.2.le hκ'
      linarith
    have he : Real.exp (-κ') ≤ Real.exp (-(κ' * t)) := Real.exp_le_exp.mpr (by linarith)
    exact le_trans (Real.rpow_le_rpow_of_exponent_ge hw0 hw1.le he) hū
  have key := one_sub_exp_neg_le_rpow_of_deriv_lt_rate_mul_relRate
    (K := fun y : ℝ ↦ κ' * y) (k := fun _ ↦ κ') hf hK (mul_zero κ') hw0 hw1 h0 hbar
    (fun t ht hpos hle ↦ lt_of_le_of_lt (h t ht hpos hle)
      (mul_lt_mul_of_pos_right hκ (relRate_pos hpos)))
  simp only [mul_one] at key
  exact key

/-- A value whose `1 - exp (-x)` is at most `1/46` is at most `1/45`. -/
lemma le_of_one_sub_exp_neg_le_one_div_46 {x : ℝ} (h : 1 - Real.exp (-x) ≤ 1 / 46) :
    x ≤ 1 / 45 := by
  by_contra hcon
  have hx : 1 / 45 < x := not_le.mp hcon
  have h1 : Real.exp (-x) < Real.exp (-(1 / 45 : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
  have h2 : (1 / 45 : ℝ) + 1 ≤ Real.exp (1 / 45) := Real.add_one_le_exp _
  have hp := Real.exp_pos (1 / 45 : ℝ)
  have h3 : Real.exp (-(1 / 45 : ℝ)) ≤ 45 / 46 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ hp]
    linarith
  linarith

/-! ## Part 2. The stapled step: the bound of the slope relative to the comparison -/

section Tilt

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The bound of the slope of the tilt relative to the comparison, with a rate that is a
    function of the tilt.** At every tilt `t` of `[0, 1)` at which the tilted comparison is
    positive and has `1 - exp (-D(t)) ≤ ū`, the tilted slope is at most `k t` times the
    relative size at `D(t)`. -/
def RelativeSlopeRateAtCold (s : G → ℝ) (a b β : ℝ) (k : ℝ → ℝ) (ū : ℝ) (L : ℕ) [NeZero L] :
    Prop :=
  ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < tiltDefect G s a β b L t →
    1 - Real.exp (-tiltDefect G s a β b L t) ≤ ū →
    tiltSlope G s a β b L t ≤ k t * relRate (tiltDefect G s a β b L t)

/-- **The bound of the slope of the tilt relative to the comparison, with one rate `κ`.** -/
def RelativeSlopeBoundAtCold (s : G → ℝ) (a b β κ ū : ℝ) (L : ℕ) [NeZero L] : Prop :=
  RelativeSlopeRateAtCold G s a b β (fun _ ↦ κ) ū L

omit [T2Space G] [SecondCountableTopology G] in
/-- The bound with a rate holds with every larger rate, and on every smaller set of tilts. -/
theorem relativeSlopeRateAtCold_mono {s : G → ℝ} {a b β ū ū₂ : ℝ} {k k₂ : ℝ → ℝ} {L : ℕ}
    [NeZero L] (hk : ∀ t ∈ Set.Ico (0 : ℝ) 1, k t ≤ k₂ t) (hū : ū₂ ≤ ū)
    (h : RelativeSlopeRateAtCold G s a b β k ū L) :
    RelativeSlopeRateAtCold G s a b β k₂ ū₂ L := by
  intro t ht hpos hle
  have h1 := h t ht hpos (le_trans hle hū)
  have h2 := mul_le_mul_of_nonneg_right (hk t ht) (relRate_pos hpos).le
  linarith

/-- **The step, with a rate that is a function of the tilt.** For a continuous plaquette
    function and couplings `β, b ≥ 0`: with `0 < w < 1`, `1 - exp (-A(b; L)) ≤ w`, a function
    `K` with `K 0 = 0` whose derivative is above the rate on `[0, 1)`, and
    `w ^ exp (-K t) ≤ ū` on `[0, 1)`, the bound of the slope relative to the comparison on the
    tilts under `ū` gives

    `1 - exp (-A(β; 2L)) ≤ w ^ exp (-K 1)`. -/
theorem one_sub_exp_neg_swapDefect4D_le_rpow_of_relativeSlopeRateAtCold {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) {β b w ū : ℝ} {k K kK : ℝ → ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hK : ∀ t : ℝ, HasDerivAt K (kK t) t) (hK0 : K 0 = 0)
    (hlt : ∀ t ∈ Set.Ico (0 : ℝ) 1, k t < kK t)
    (hw0 : 0 < w) (hw1 : w < 1) (L : ℕ) [NeZero L]
    (hcold : 1 - Real.exp (-swapDefect4D G s b L) ≤ w)
    (hū : ∀ t ∈ Set.Ico (0 : ℝ) 1, w ^ Real.exp (-K t) ≤ ū)
    (hbnd : RelativeSlopeRateAtCold G s a b β k ū L) :
    1 - Real.exp (-swapDefect4D G s β (2 * L)) ≤ w ^ Real.exp (-K 1) := by
  rw [← tiltDefect_one G hs a hβ hb L]
  refine one_sub_exp_neg_le_rpow_of_deriv_lt_rate_mul_relRate (f := tiltDefect G s a β b L)
    (f' := tiltSlope G s a β b L) (fun t ↦ hasDerivAt_tiltDefect G hs a β b L t) hK hK0
    hw0 hw1 ?_ hū ?_
  · rw [tiltDefect_zero]
    exact hcold
  · intro t ht hpos hle
    exact lt_of_le_of_lt (hbnd t ht hpos hle)
      (mul_lt_mul_of_pos_right (hlt t ht) (relRate_pos hpos))

/-- **The step in the logarithm.** With the hypotheses of the step and a positive comparison
    on the doubled side: `exp (-K 1) log (1/w) ≤ log (1 / (1 - exp (-A(β; 2L))))`. -/
theorem exp_neg_mul_log_le_log_of_relativeSlopeRateAtCold {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) {β b w ū : ℝ} {k K kK : ℝ → ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hK : ∀ t : ℝ, HasDerivAt K (kK t) t) (hK0 : K 0 = 0)
    (hlt : ∀ t ∈ Set.Ico (0 : ℝ) 1, k t < kK t)
    (hw0 : 0 < w) (hw1 : w < 1) (L : ℕ) [NeZero L]
    (hcold : 1 - Real.exp (-swapDefect4D G s b L) ≤ w)
    (hū : ∀ t ∈ Set.Ico (0 : ℝ) 1, w ^ Real.exp (-K t) ≤ ū)
    (hbnd : RelativeSlopeRateAtCold G s a b β k ū L)
    (hpos : 0 < swapDefect4D G s β (2 * L)) :
    Real.exp (-K 1) * Real.log (1 / w) ≤
      Real.log (1 / (1 - Real.exp (-swapDefect4D G s β (2 * L)))) := by
  have h := one_sub_exp_neg_swapDefect4D_le_rpow_of_relativeSlopeRateAtCold G hs a hβ hb
    hK hK0 hlt hw0 hw1 L hcold hū hbnd
  have hu0 : 0 < 1 - Real.exp (-swapDefect4D G s β (2 * L)) := by
    have h1 := Real.exp_lt_exp.mpr (by linarith : -swapDefect4D G s β (2 * L) < 0)
    rw [Real.exp_zero] at h1
    linarith
  have h1 := Real.log_le_log hu0 h
  rw [Real.log_rpow hw0] at h1
  have e1 : Real.log (1 / w) = -Real.log w := by rw [one_div, Real.log_inv]
  have e2 : Real.log (1 / (1 - Real.exp (-swapDefect4D G s β (2 * L)))) =
      -Real.log (1 - Real.exp (-swapDefect4D G s β (2 * L))) := by
    rw [one_div, Real.log_inv]
  rw [e1, e2]
  linarith

/-- **The step, with one rate.** With `0 < w < 1`, `1 - exp (-A(b; L)) ≤ w`, `κ < κ'`,
    `0 ≤ κ'` and `w ^ exp (-κ') ≤ ū`, the bound of the slope relative to the comparison with
    the rate `κ` on the tilts under `ū` gives `1 - exp (-A(β; 2L)) ≤ w ^ exp (-κ')`. -/
theorem one_sub_exp_neg_swapDefect4D_le_rpow_of_relativeSlopeBoundAtCold {s : G → ℝ}
    (hs : Continuous s) (a : ℝ) {β b κ κ' w ū : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hκ : κ < κ') (hκ' : 0 ≤ κ') (hw0 : 0 < w) (hw1 : w < 1) (L : ℕ) [NeZero L]
    (hcold : 1 - Real.exp (-swapDefect4D G s b L) ≤ w)
    (hū : w ^ Real.exp (-κ') ≤ ū)
    (hbnd : RelativeSlopeBoundAtCold G s a b β κ ū L) :
    1 - Real.exp (-swapDefect4D G s β (2 * L)) ≤ w ^ Real.exp (-κ') := by
  rw [← tiltDefect_one G hs a hβ hb L]
  refine one_sub_exp_neg_le_rpow_of_deriv_le_relRate (f := tiltDefect G s a β b L)
    (f' := tiltSlope G s a β b L) (fun t ↦ hasDerivAt_tiltDefect G hs a β b L t)
    hw0 hw1 ?_ hκ hκ' hū hbnd
  rw [tiltDefect_zero]
  exact hcold

/-- **The step to the bar, with a rate that is a function of the tilt.** With `A(b; L) ≤ w`,
    `0 < w < 1`, a function `K` with `K 0 = 0` whose derivative is above the rate on `[0, 1)`,
    `w ^ exp (-K t) ≤ 1/46` on `[0, 1]` and the bound of the slope relative to the comparison
    on the tilts under `1/46`: `A(β; 2L) ≤ 1/45`. -/
theorem swapDefect4D_le_of_relativeSlopeRateAtCold {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {β b w : ℝ} {k K kK : ℝ → ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b)
    (hK : ∀ t : ℝ, HasDerivAt K (kK t) t) (hK0 : K 0 = 0)
    (hlt : ∀ t ∈ Set.Ico (0 : ℝ) 1, k t < kK t)
    (hw0 : 0 < w) (hw1 : w < 1) (L : ℕ) [NeZero L]
    (hcold : swapDefect4D G s b L ≤ w)
    (hbud : ∀ t ∈ Set.Icc (0 : ℝ) 1, w ^ Real.exp (-K t) ≤ 1 / 46)
    (hbnd : RelativeSlopeRateAtCold G s a b β k (1 / 46) L) :
    swapDefect4D G s β (2 * L) ≤ 1 / 45 := by
  have hc : 1 - Real.exp (-swapDefect4D G s b L) ≤ w := by
    have := Real.add_one_le_exp (-swapDefect4D G s b L)
    linarith
  have h := one_sub_exp_neg_swapDefect4D_le_rpow_of_relativeSlopeRateAtCold G hs a hβ hb
    hK hK0 hlt hw0 hw1 L hc (fun t ht ↦ hbud t ⟨ht.1, ht.2.le⟩) hbnd
  exact le_of_one_sub_exp_neg_le_one_div_46
    (le_trans h (hbud 1 ⟨zero_le_one, le_rfl⟩))

/-- **The step to the bar, with one rate.** With `A(b; L) ≤ w`, `0 < w < 1`, `κ < κ'`,
    `0 ≤ κ'`, `w ^ exp (-κ') ≤ 1/46` and the bound of the slope relative to the comparison with
    the rate `κ` on the tilts under `1/46`: `A(β; 2L) ≤ 1/45`. -/
theorem swapDefect4D_le_of_relativeSlopeBoundAtCold {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {β b κ κ' w : ℝ} (hβ : 0 ≤ β) (hb : 0 ≤ b) (hκ : κ < κ') (hκ' : 0 ≤ κ')
    (hw0 : 0 < w) (hw1 : w < 1) (L : ℕ) [NeZero L]
    (hcold : swapDefect4D G s b L ≤ w)
    (hbud : w ^ Real.exp (-κ') ≤ 1 / 46)
    (hbnd : RelativeSlopeBoundAtCold G s a b β κ (1 / 46) L) :
    swapDefect4D G s β (2 * L) ≤ 1 / 45 := by
  have hc : 1 - Real.exp (-swapDefect4D G s b L) ≤ w := by
    have := Real.add_one_le_exp (-swapDefect4D G s b L)
    linarith
  have h := one_sub_exp_neg_swapDefect4D_le_rpow_of_relativeSlopeBoundAtCold G hs a hβ hb
    hκ hκ' hw0 hw1 L hc hbud hbnd
  exact le_of_one_sub_exp_neg_le_one_div_46 (le_trans h hbud)

end Tilt

/-! ## Part 3. What a depth pays, and the gap -/

/-- **What a depth pays.** If `exp x ≤ 2 ^ j + 1`, the power `exp (-x)` of the bar of the
    depth `j + 1` is at most `1/46`: that bar is at most `(1/46) ^ (2 ^ j + 1)`. -/
lemma deepBar_succ_rpow_le (j : ℕ) {x : ℝ} (h : Real.exp x ≤ 2 ^ j + 1) :
    deepBar (j + 1) ^ Real.exp (-x) ≤ 1 / 46 := by
  have hd0 := deepBar_pos (j + 1)
  have hd : deepBar (j + 1) ≤ (1 / 46 : ℝ) ^ (2 ^ j + 1) := by
    unfold deepBar
    have h1 : (68 / 700 : ℝ) ^ (2 ^ (j + 1)) = ((68 / 700 : ℝ) ^ 2) ^ (2 ^ j) := by
      rw [← pow_mul, show 2 * 2 ^ j = 2 ^ (j + 1) from by ring]
    rw [h1]
    have h2 : ((68 / 700 : ℝ) ^ 2) ^ (2 ^ j) ≤ (1 / 46 : ℝ) ^ (2 ^ j) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h5 : (0 : ℝ) ≤ (1 / 46 : ℝ) ^ (2 ^ j) := by positivity
    have h8 : (1 / 46 : ℝ) ^ (2 ^ j + 1) = (1 / 46 : ℝ) ^ (2 ^ j) * (1 / 46) := pow_succ _ _
    rw [h8]
    have h6 : ((68 / 700 : ℝ) ^ 2) ^ (2 ^ j) / 68 ≤ (1 / 46 : ℝ) ^ (2 ^ j) / 68 := by
      gcongr
    have h7 : (1 / 46 : ℝ) ^ (2 ^ j) / 68 ≤ (1 / 46 : ℝ) ^ (2 ^ j) * (1 / 46) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (by norm_num) h5
    linarith
  have he : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  have h1 : deepBar (j + 1) ^ Real.exp (-x) ≤
      ((1 / 46 : ℝ) ^ (2 ^ j + 1)) ^ Real.exp (-x) :=
    Real.rpow_le_rpow hd0.le hd he
  have h2 : ((1 / 46 : ℝ) ^ (2 ^ j + 1)) ^ Real.exp (-x) =
      (1 / 46 : ℝ) ^ (((2 ^ j + 1 : ℕ) : ℝ) * Real.exp (-x)) := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 46), Real.rpow_natCast]
  have hc : ((2 ^ j + 1 : ℕ) : ℝ) = (2 : ℝ) ^ j + 1 := by norm_cast
  have h3 : (1 : ℝ) ≤ ((2 ^ j + 1 : ℕ) : ℝ) * Real.exp (-x) := by
    have hp := Real.exp_pos x
    rw [hc, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hp]
    linarith
  have h4 : (1 / 46 : ℝ) ^ (((2 ^ j + 1 : ℕ) : ℝ) * Real.exp (-x)) ≤
      (1 / 46 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h3
  rw [Real.rpow_one] at h4
  rw [h2] at h1
  exact le_trans h1 h4

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The three conclusions from a bound of the slope along the tilt relative to the
    comparison, with a rate that is a function of the tilt, asked where the colder box is deep
    cold.** Let `(G, L)` be a compact connected simple Lie group, `M > 0` a base side,
    `a_UV > 0` a spacing, `Δ > 0` a shift and `J` any function of the side. Suppose that for
    every coupling `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728`, with
    `K = 2 ^ J N · N`, there is a coupling `β_c` of `[0, β_f - Δ]` such that, if the box of the
    side `2K` at `β_c` is at most `deepBar (J N + 1)`, there are a sharpness `a` of the stapled
    kernel, a rate `k` and a function `Kf` with `Kf 0 = 0`, a derivative above `k` on `[0, 1)`
    and `exp (Kf t) ≤ 2 ^ J N + 1` on `[0, 1]`, for which the slope of the tilt of the stapled
    step from `(β_c, 2K)` to `(β_f, 4K)` is at most `k t` times the relative size of the tilted
    comparison at every tilt `t` of `[0, 1)` where that comparison is positive and has
    `1 - exp (-D) ≤ 1/46`. Then cold boxes exist at unbounded couplings, the datum of the
    time-slice fields along the last cold couplings of the base has the mass gap
    `(13 / 80) / (M a_UV)`, and the last cold couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_relative_rate_where_cold_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero (2 * (2 ^ J N * N))],
      32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          ∃ (a : ℝ) (k Kf kK : ℝ → ℝ), (∀ t : ℝ, HasDerivAt Kf (kK t) t) ∧ Kf 0 = 0 ∧
            (∀ t ∈ Set.Ico (0 : ℝ) 1, k t < kK t) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, Real.exp (Kf t) ≤ 2 ^ J N + 1) ∧
            RelativeSlopeRateAtCold G L.carrier.wilsonPlaq a β_c β_f k (1 / 46)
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
  obtain ⟨a, k, Kf, kK, hKd, hK0, hlt, hexp, hbnd⟩ := hT hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  have hs : Continuous L.carrier.wilsonPlaq := by
    rw [hplaq]
    exact continuous_charPlaq G L.carrier.rep
  have hy' : 0 ≤ β_f := by
    have h0 := (simple_dobrushin_cold_window G L).1
    linarith
  have hd0 := deepBar_pos (J N + 1)
  have hd1 : deepBar (J N + 1) < 1 := by
    have := deepBar_le (J N + 1)
    linarith
  exact swapDefect4D_le_of_relativeSlopeRateAtCold G hs a hy' h1 hKd hK0 hlt hd0 hd1
    (2 * (2 ^ J N * N)) hcold (fun t ht ↦ deepBar_succ_rpow_le (J N) (hexp t ht)) hbnd

/-- **The three conclusions from a continuous rate whose integral over the tilt a depth
    pays.** With the group, the base side, the spacing, the shift and the function `J` as
    before: suppose that for every coupling `β_f ≥ dobrushinColdCeiling d` and every side
    `N ≥ 32 · 13728`, with `K = 2 ^ J N · N`, there is a coupling `β_c` of `[0, β_f - Δ]` such
    that, if the box of the side `2K` at `β_c` is at most `deepBar (J N + 1)`, there are a
    sharpness `a` of the stapled kernel and a continuous rate `k`, nonnegative on `[0, 1]`, with
    `exp (∫₀¹ k) < 2 ^ J N + 1`, for which the slope of the tilt of the stapled step from
    `(β_c, 2K)` to `(β_f, 4K)` is at most `k t` times the relative size of the tilted comparison
    at every tilt `t` of `[0, 1)` where that comparison is positive and has
    `1 - exp (-D) ≤ 1/46`. Then the three conclusions hold. -/
theorem simple_gap_along_lastCold_and_tendsto_of_relative_rate_integral_where_cold_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero (2 * (2 ^ J N * N))],
      32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          ∃ (a : ℝ) (k : ℝ → ℝ), Continuous k ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ k t) ∧
            Real.exp (∫ t in (0 : ℝ)..1, k t) < 2 ^ J N + 1 ∧
            RelativeSlopeRateAtCold G L.carrier.wilsonPlaq a β_c β_f k (1 / 46)
              (2 * (2 ^ J N * N)))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_relative_rate_where_cold_at_a_depth
    L M ha hΔ J ?_
  intro β_f N _ hN hβ
  obtain ⟨β_c, h1, h2, hT⟩ := hstep β_f N hN hβ
  refine ⟨β_c, h1, h2, fun hcold ↦ ?_⟩
  obtain ⟨a, k, hkc, hk0, hint, hbnd⟩ := hT hcold
  have hpow : (0 : ℝ) < 2 ^ J N + 1 := by positivity
  have hI : (∫ t in (0 : ℝ)..1, k t) < Real.log ((2 : ℝ) ^ J N + 1) := by
    apply Real.exp_lt_exp.mp
    rw [Real.exp_log hpow]
    exact hint
  -- the function of the tilt: the integral of the rate, plus the margin `η` times the tilt
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = Real.log ((2 : ℝ) ^ J N + 1) - ∫ t in (0 : ℝ)..1, k t :=
    ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    linarith
  refine ⟨a, k, fun u ↦ (∫ x in (0 : ℝ)..u, k x) + η * u, fun u ↦ k u + η,
    ?_, ?_, ?_, ?_, hbnd⟩
  · intro t
    have hA := intervalIntegral.integral_hasDerivAt_right (hkc.intervalIntegrable 0 t)
      (hkc.stronglyMeasurableAtFilter _ _) hkc.continuousAt
    have hB := (hasDerivAt_id' t).const_mul η
    rw [mul_one] at hB
    exact hA.add hB
  · simp
  · intro t _
    exact lt_add_of_pos_right (k t) hη
  · intro t ht
    have hsplit : (∫ x in (0 : ℝ)..t, k x) + ∫ x in t..(1 : ℝ), k x = ∫ x in (0 : ℝ)..1, k x :=
      intervalIntegral.integral_add_adjacent_intervals (hkc.intervalIntegrable 0 t)
        (hkc.intervalIntegrable t 1)
    have htail : 0 ≤ ∫ x in t..(1 : ℝ), k x :=
      intervalIntegral.integral_nonneg ht.2 (fun u hu ↦ hk0 u ⟨le_trans ht.1 hu.1, hu.2⟩)
    have hmul : η * t ≤ η := by
      have := mul_le_mul_of_nonneg_left ht.2 hη.le
      linarith
    have hle : (∫ x in (0 : ℝ)..t, k x) + η * t ≤ Real.log ((2 : ℝ) ^ J N + 1) := by
      linarith
    calc Real.exp ((∫ x in (0 : ℝ)..t, k x) + η * t)
        ≤ Real.exp (Real.log ((2 : ℝ) ^ J N + 1)) := Real.exp_le_exp.mpr hle
      _ = 2 ^ J N + 1 := Real.exp_log hpow

/-- **The three conclusions from one rate.** With the group, the base side, the spacing, the
    shift and the function `J` as before: suppose that for every coupling
    `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728`, with `K = 2 ^ J N · N`,
    there is a coupling `β_c` of `[0, β_f - Δ]` such that, if the box of the side `2K` at `β_c`
    is at most `deepBar (J N + 1)`, there are a sharpness `a` of the stapled kernel and a rate
    `κ ≥ 0` with `exp κ < 2 ^ J N + 1` for which the slope of the tilt of the stapled step from
    `(β_c, 2K)` to `(β_f, 4K)` is at most `κ` times the relative size of the tilted comparison
    at every tilt of `[0, 1)` where that comparison is positive and has
    `1 - exp (-D) ≤ 1/46`. Then the three conclusions hold. -/
theorem simple_gap_along_lastCold_and_tendsto_of_relative_slope_where_cold_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero (2 * (2 ^ J N * N))],
      32 * 13728 ≤ N → dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          ∃ a κ : ℝ, 0 ≤ κ ∧ Real.exp κ < 2 ^ J N + 1 ∧
            RelativeSlopeBoundAtCold G L.carrier.wilsonPlaq a β_c β_f κ (1 / 46)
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
  obtain ⟨a, κ, hκ0, hκJ, hbnd⟩ := hT hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  have hs : Continuous L.carrier.wilsonPlaq := by
    rw [hplaq]
    exact continuous_charPlaq G L.carrier.rep
  have hy' : 0 ≤ β_f := by
    have h0 := (simple_dobrushin_cold_window G L).1
    linarith
  have hpow : (0 : ℝ) < 2 ^ J N + 1 := by positivity
  have hκ'e : Real.exp (Real.log ((2 : ℝ) ^ J N + 1)) = 2 ^ J N + 1 := Real.exp_log hpow
  have hκlt : κ < Real.log ((2 : ℝ) ^ J N + 1) := by
    apply Real.exp_lt_exp.mp
    rw [hκ'e]
    exact hκJ
  have hd0 := deepBar_pos (J N + 1)
  have hd1 : deepBar (J N + 1) < 1 := by
    have := deepBar_le (J N + 1)
    linarith
  have hbud := deepBar_succ_rpow_le (J N) (x := Real.log ((2 : ℝ) ^ J N + 1)) hκ'e.le
  exact swapDefect4D_le_of_relativeSlopeBoundAtCold G hs a hy' h1 hκlt (by linarith) hd0 hd1
    (2 * (2 ^ J N * N)) hcold hbud hbnd

end Simple

end

end Aperanton.RelativeSlopeAlongTheTiltOfTheStapledStepAndRatesPaidByADepth4D
