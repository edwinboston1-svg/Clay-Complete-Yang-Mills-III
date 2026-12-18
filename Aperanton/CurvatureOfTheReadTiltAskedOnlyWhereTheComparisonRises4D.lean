/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvatureOfTheReadTiltAskedOnlyAtTheColdTilts4D

/-!
# The curvature of the read tilt asked only where the comparison rises

Namespace `Aperanton.CurvatureOfTheReadTiltAskedOnlyWhereTheComparisonRises4D`.

Along the read tilt the comparison `readDefect` of the two tilted boxes has the slope
`readShift` and the curvature `readCurv`. The step from a bound `w` of the curvature asks that
bound at every tilt of `[0, 1]` (`swapDefect4D_le_of_readCurv`) or at every cold tilt
(`swapDefect4D_le_of_readCurv_where_cold`). Here it is asked only at the cold tilts at which the
comparison RISES, `0 < readShift`: a tilt at which the comparison falls or stands does not enter,
whatever its curvature.

* `slope_le_of_second_deriv_le_where_pos`: for real functions with `g' = h`, `g 0 ≤ s₀`,
  `0 ≤ s₀`, `0 ≤ c`: if `h ≤ c` at the points of `(0, T)` at which `g` is positive, then
  `g T ≤ s₀ + c T`.
* `le_second_order_of_second_deriv_le_where_rising`,
  `le_second_order_of_second_deriv_le_where_le_and_rising`: with `f' = g` and `f 0 ≤ a`: the
  bound of the second order `f T ≤ a + s₀ T + (w / 2) T²` from `h ≤ w` asked where `g > 0`; and
  `f 1 ≤ a + s₀ + w / 2` from `h t ≤ w` asked only at the `t` of `[0, 1]` with `f t ≤ B` and
  `0 < g t`, for a bar `B` above the bound.
* `swapDefect4D_le_of_readCurv_where_cold_and_rising`,
  `swapDefect4D_le_of_readCurv_where_cold_and_rising_of_slope_nonneg`,
  `swapDefect4D_le_of_readCurv_where_cold_and_rising_of_half_box`: the step along the read tilt
  with the curvature asked where `readDefect ≤ B` and `0 < readShift`; where the comparison of
  the coarse boxes does not fall in its own setting the first-order term is zero; for Wilson's
  weight it is paid by the reading of the coarse box.
* `ReadCurvStepWhereRising`, `readCurvStepWhereRising_of_whereCold`,
  `swapDefect4D_le_of_readCurvStepWhereRising`,
  `simple_gap_along_lastCold_and_tendsto_of_readCurvStepWhereRising_at_the_stage_sides`: the
  statement at one box at the depth `j`, with the bar `1 / 44`; the statement asked at every
  cold tilt gives it; the step to `1 / 45`; and the three conclusions from the statement asked
  at the one box of each stage of a schedule.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Aperanton.CurvatureOfTheReadTiltAskedOnlyWhereTheComparisonRises4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung Aperanton.WilsonTimeSymmetries4D
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
open Aperanton.StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
open Aperanton.StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D
open Aperanton.RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D
open Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D
open Aperanton.ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D
open Aperanton.FineSquaresUnderTheBlockFieldAndTheSlopeOfTheReadTiltAtTiltZero4D
open Aperanton.CurvatureOfTheReadTiltAskedOnlyAtTheColdTilts4D
open Aperanton.Klitys (defectSlope)
open Aperanton.ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D
  (neg_le_defectSlope_of_half_box)

noncomputable section

/-! ## Part 1. Two derivatives of a real function, the second asked where the first is positive -/

section Real

/-- **The slope from a bound of the second derivative asked where the slope is positive.** For
    real functions with `g' = h` everywhere, `g 0 ≤ s₀`, `0 ≤ s₀` and `0 ≤ c`: if `h t ≤ c` at
    the points `t` of `(0, T)` at which `0 < g t`, then `g T ≤ s₀ + c T`. -/
theorem slope_le_of_second_deriv_le_where_pos {g h : ℝ → ℝ} {s₀ c T : ℝ} (hT : 0 ≤ T)
    (hg : ∀ t : ℝ, HasDerivAt g (h t) t) (hs : g 0 ≤ s₀) (hs0 : 0 ≤ s₀) (hc : 0 ≤ c)
    (hh : ∀ t ∈ Set.Ioo (0 : ℝ) T, 0 < g t → h t ≤ c) :
    g T ≤ s₀ + c * T := by
  by_contra hcon
  have hgt : s₀ + c * T < g T := lt_of_not_ge hcon
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt
  have hSc : IsClosed (Set.Icc (0 : ℝ) T ∩ {t : ℝ | g t ≤ s₀ + c * t}) :=
    isClosed_Icc.inter
      (isClosed_le hcont (continuous_const.add (continuous_const.mul continuous_id)))
  have hSne : (Set.Icc (0 : ℝ) T ∩ {t : ℝ | g t ≤ s₀ + c * t}).Nonempty :=
    ⟨0, ⟨le_refl 0, hT⟩, (by rw [mul_zero, add_zero]; exact hs : g 0 ≤ s₀ + c * 0)⟩
  have hSb : BddAbove (Set.Icc (0 : ℝ) T ∩ {t : ℝ | g t ≤ s₀ + c * t}) :=
    ⟨T, fun t ht ↦ ht.1.2⟩
  have hmem := hSc.csSup_mem hSne hSb
  have hup : ∀ t ∈ Set.Icc (0 : ℝ) T ∩ {t : ℝ | g t ≤ s₀ + c * t},
      t ≤ sSup (Set.Icc (0 : ℝ) T ∩ {t : ℝ | g t ≤ s₀ + c * t}) := fun t ht ↦ le_csSup hSb ht
  generalize sSup (Set.Icc (0 : ℝ) T ∩ {t : ℝ | g t ≤ s₀ + c * t}) = t₁ at hmem hup
  obtain ⟨⟨h10, h1T⟩, h1g⟩ := hmem
  have h1g' : g t₁ ≤ s₀ + c * t₁ := h1g
  -- after `t₁` the function `g` is above the line, so it is positive
  have habove : ∀ t ∈ Set.Ioc t₁ T, s₀ + c * t < g t := fun t ht ↦ by
    refine lt_of_not_ge fun hle ↦ ?_
    have h2 := hup t ⟨⟨h10.trans ht.1.le, ht.2⟩, hle⟩
    linarith [ht.1]
  have hφ : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ g y - c * y) (h t - c * 1) t := fun t ↦
    (hg t).sub ((hasDerivAt_id' t).const_mul c)
  have hanti : AntitoneOn (fun y : ℝ ↦ g y - c * y) (Set.Icc t₁ T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ T)
      (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hφ t).deriv]
    have h0t : 0 < t := lt_of_le_of_lt h10 ht.1
    have hpos : 0 < g t := by
      have h1 := habove t ⟨ht.1, ht.2.le⟩
      have h2 : 0 ≤ c * t := mul_nonneg hc h0t.le
      linarith
    have h3 := hh t ⟨h0t, ht.2⟩ hpos
    linarith
  have h1 : g T - c * T ≤ g t₁ - c * t₁ :=
    hanti (Set.left_mem_Icc.mpr h1T) (Set.right_mem_Icc.mpr h1T) h1T
  linarith

/-- A function whose derivative is at most the line `s₀ + w t` on `[0, T]` is at most the
    quadratic `a + s₀ T + (w / 2) T²` at `T`, where `f 0 ≤ a`. -/
private lemma le_quadratic_of_deriv_le_line {f g : ℝ → ℝ} {a s₀ w T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ t : ℝ, HasDerivAt f (g t) t) (h0 : f 0 ≤ a)
    (hslope : ∀ t ∈ Set.Icc (0 : ℝ) T, g t ≤ s₀ + w * t) :
    f T ≤ a + s₀ * T + w / 2 * (T * T) := by
  have hq : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ a + s₀ * y + w / 2 * (y * y)) (s₀ + w * t) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ a + s₀ * y) (s₀ * 1) t :=
        ((hasDerivAt_id' t).const_mul s₀).const_add a
      have h2 : HasDerivAt (fun y : ℝ ↦ w / 2 * (y * y)) (w / 2 * (1 * t + t * 1)) t :=
        ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (w / 2)
      have h3 : HasDerivAt (fun y : ℝ ↦ a + s₀ * y + w / 2 * (y * y))
          (s₀ * 1 + w / 2 * (1 * t + t * 1)) t := h1.add h2
      refine h3.congr_deriv ?_
      ring
  have hψ : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ f y - (a + s₀ * y + w / 2 * (y * y)))
      (g t - (s₀ + w * t)) t := fun t ↦ (hf t).sub (hq t)
  have hanti : AntitoneOn (fun y : ℝ ↦ f y - (a + s₀ * y + w / 2 * (y * y)))
      (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t _ ↦ (hψ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hψ t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hψ t).deriv]
    have := hslope t ⟨ht.1.le, ht.2.le⟩
    linarith
  have h1 : f T - (a + s₀ * T + w / 2 * (T * T)) ≤ f 0 - (a + s₀ * 0 + w / 2 * (0 * 0)) :=
    hanti (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  simp only [mul_zero, add_zero] at h1
  linarith

/-- **The bound of the second order with the second derivative asked where the function
    rises.** For real functions with `f' = g` and `g' = h` everywhere, `f 0 ≤ a`, `g 0 ≤ s₀`,
    `0 ≤ s₀`, `0 ≤ w`: if `h t ≤ w` at the points `t` of `(0, T)` at which `0 < g t`, then
    `f T ≤ a + s₀ T + (w / 2) T²`. -/
theorem le_second_order_of_second_deriv_le_where_rising {f g h : ℝ → ℝ} {a s₀ w T : ℝ}
    (hT : 0 ≤ T) (hf : ∀ t : ℝ, HasDerivAt f (g t) t) (hg : ∀ t : ℝ, HasDerivAt g (h t) t)
    (h0 : f 0 ≤ a) (hs : g 0 ≤ s₀) (hs0 : 0 ≤ s₀) (hw0 : 0 ≤ w)
    (hcurv : ∀ t ∈ Set.Ioo (0 : ℝ) T, 0 < g t → h t ≤ w) :
    f T ≤ a + s₀ * T + w / 2 * (T * T) :=
  le_quadratic_of_deriv_le_line hT hf h0 fun _ ht ↦
    slope_le_of_second_deriv_le_where_pos ht.1 hg hs hs0 hw0
      fun τ hτ hpos ↦ hcurv τ ⟨hτ.1, lt_of_lt_of_le hτ.2 ht.2⟩ hpos

/-- **A bound of the second derivative asked only where the function is under a bar and
    rises.** For real functions with `f' = g` and `g' = h` everywhere, `f 0 ≤ a`, `g 0 ≤ s₀`,
    `0 ≤ s₀`, `0 ≤ w` and a bar `B` with `a + s₀ + w / 2 < B`: if `h t ≤ w` at every `t` of
    `[0, 1]` at which `f t ≤ B` and `0 < g t`, then `f 1 ≤ a + s₀ + w / 2`. -/
theorem le_second_order_of_second_deriv_le_where_le_and_rising {f g h : ℝ → ℝ} {a s₀ w B : ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (g t) t) (hg : ∀ t : ℝ, HasDerivAt g (h t) t)
    (h0 : f 0 ≤ a) (hs : g 0 ≤ s₀) (hs0 : 0 ≤ s₀) (hw0 : 0 ≤ w)
    (hbud : a + s₀ + w / 2 < B)
    (hcurv : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ B → 0 < g t → h t ≤ w) :
    f 1 ≤ a + s₀ + w / 2 := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  have hlt : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t < B := by
    by_contra hcon
    obtain ⟨t₁, ht₁, hB₁⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, B ≤ f t := by
      by_contra hno
      exact hcon fun t ht ↦ lt_of_not_ge fun hge ↦ hno ⟨t, ht, hge⟩
    have hZc : IsClosed (Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | B ≤ f t}) :=
      isClosed_Icc.inter (isClosed_le continuous_const hcont)
    have hZne : (Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | B ≤ f t}).Nonempty := ⟨t₁, ht₁, hB₁⟩
    have hZb : BddBelow (Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | B ≤ f t}) := ⟨0, fun t ht ↦ ht.1.1⟩
    obtain ⟨⟨hT0, hT1⟩, hTB⟩ := hZc.csInf_mem hZne hZb
    have hTB' : B ≤ f (sInf (Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | B ≤ f t})) := hTB
    have hbound := le_second_order_of_second_deriv_le_where_rising hT0 hf hg h0 hs hs0 hw0
      fun t ht hpos ↦ by
        have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hT1⟩
        refine hcurv t htI (le_of_lt (lt_of_not_ge fun hge ↦ ?_)) hpos
        have hle := csInf_le hZb (⟨htI, hge⟩ : t ∈ Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | B ≤ f t})
        linarith [ht.2]
    have hTT : sInf (Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | B ≤ f t}) *
        sInf (Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | B ≤ f t}) ≤ 1 :=
      (mul_le_of_le_one_right hT0 hT1).trans hT1
    have h1 := mul_le_of_le_one_right hs0 hT1
    have h2 := mul_le_of_le_one_right (by linarith : (0 : ℝ) ≤ w / 2) hTT
    linarith
  have h1 := le_second_order_of_second_deriv_le_where_rising (T := 1) zero_le_one hf hg h0 hs
    hs0 hw0 fun t ht hpos ↦ hcurv t ⟨ht.1.le, ht.2.le⟩ (hlt t ⟨ht.1.le, ht.2.le⟩).le hpos
  linarith

end Real

/-! ## Part 2. The read tilt -/

section Read

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The step along the read tilt with the curvature asked only at the cold tilts at which the
    comparison rises.** For settings `b, β ≥ 0`, a number `s₀ ≥ 0` above the slope
    `-(b · defectSlope s b N)` of the tilt at tilt zero, `w ≥ 0` and a bar `B` with
    `A(b; N) + s₀ + w / 2 < B`: if the curvature of the read tilt is at most `w` at every tilt
    of `[0, 1]` at which the comparison of the two tilted boxes is at most `B` and its slope is
    positive, then `A(β; 2N) ≤ A(b; N) + s₀ + w / 2`. -/
theorem swapDefect4D_le_of_readCurv_where_cold_and_rising {s : G → ℝ} (hs : Continuous s)
    {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {s₀ w B : ℝ}
    (hslope : -(b * defectSlope s b N) ≤ s₀) (hs0 : 0 ≤ s₀) (hw0 : 0 ≤ w)
    (hbud : swapDefect4D G s b N + s₀ + w / 2 < B)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, readDefect G s b β N t ≤ B →
      0 < readShift G s b β N t → readCurv G s b β N t ≤ w) :
    swapDefect4D G s β (2 * N) ≤ swapDefect4D G s b N + s₀ + w / 2 := by
  have h := le_second_order_of_second_deriv_le_where_le_and_rising
    (f := readDefect G s b β N) (g := readShift G s b β N) (h := readCurv G s b β N)
    (fun t ↦ hasDerivAt_readDefect G hs b β N t) (fun t ↦ hasDerivAt_readShift G hs b β N t)
    (le_of_eq (readDefect_zero G hs hb β N))
    (by rw [readShift_zero G hs b β N]; exact hslope) hs0 hw0 hbud hw
  rwa [readDefect_one G s b hβ N] at h

/-- **Where the comparison of the coarse boxes does not fall in its own setting, the
    first-order term is zero.** For settings `b, β ≥ 0` with `0 ≤ defectSlope s b N`, `w ≥ 0`
    and a bar `B` with `A(b; N) + w / 2 < B`: if the curvature of the read tilt is at most `w`
    at every tilt of `[0, 1]` at which the comparison of the two tilted boxes is at most `B`
    and its slope is positive, then `A(β; 2N) ≤ A(b; N) + w / 2`. -/
theorem swapDefect4D_le_of_readCurv_where_cold_and_rising_of_slope_nonneg {s : G → ℝ}
    (hs : Continuous s) {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {w B : ℝ}
    (hslope : 0 ≤ defectSlope s b N) (hw0 : 0 ≤ w)
    (hbud : swapDefect4D G s b N + w / 2 < B)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, readDefect G s b β N t ≤ B →
      0 < readShift G s b β N t → readCurv G s b β N t ≤ w) :
    swapDefect4D G s β (2 * N) ≤ swapDefect4D G s b N + w / 2 := by
  have hmul := mul_nonneg hb hslope
  have h := swapDefect4D_le_of_readCurv_where_cold_and_rising G hs hb hβ N (s₀ := 0) (w := w)
    (B := B) (by linarith) le_rfl hw0 (by linarith) hw
  linarith

/-- **The same with the first-order term paid by the reading of the coarse box.** For Wilson's
    weight of a representation of the dimension `d`, settings `b, β ≥ 0` and the coarse side
    `2N`, with `A = A(b; 2N)` and `c` the number of the links and the squares of the slice: if
    `A + b · 4N (2d + 1) c · (exp A - 1) + w / 2 < B`, `0 ≤ w`, and the curvature of the read
    tilt is at most `w` at every tilt of `[0, 1]` at which the comparison of the two tilted
    boxes is at most `B` and its slope is positive, then

    `A(β; 4N) ≤ A + b · 4N (2d + 1) c · (exp A - 1) + w / 2`. -/
theorem swapDefect4D_le_of_readCurv_where_cold_and_rising_of_half_box {d : ℕ}
    (R : ContUnitaryRep G d) {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (N : ℕ) [NeZero N]
    [NeZero (2 * N)] [NeZero (2 * (2 * N))] {w B : ℝ} (hw0 : 0 ≤ w)
    (hbud : swapDefect4D G (charPlaq G R) b (2 * N) +
        b * (4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
          (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
          (Real.exp (swapDefect4D G (charPlaq G R) b (2 * N)) - 1)) + w / 2 < B)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, readDefect G (charPlaq G R) b β (2 * N) t ≤ B →
      0 < readShift G (charPlaq G R) b β (2 * N) t →
      readCurv G (charPlaq G R) b β (2 * N) t ≤ w) :
    swapDefect4D G (charPlaq G R) β (2 * (2 * N)) ≤
      swapDefect4D G (charPlaq G R) b (2 * N) +
        b * (4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
          (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
          (Real.exp (swapDefect4D G (charPlaq G R) b (2 * N)) - 1)) + w / 2 := by
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) b (2 * N) :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg b (2 * N)
  have hF : (0 : ℝ) ≤ 4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
      (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) := by positivity
  have hE : 0 ≤ Real.exp (swapDefect4D G (charPlaq G R) b (2 * N)) - 1 := by
    have := Real.add_one_le_exp (swapDefect4D G (charPlaq G R) b (2 * N))
    linarith
  have hfirst : -(b * defectSlope (charPlaq G R) b (2 * N)) ≤
      b * (4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
        (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
        (Real.exp (swapDefect4D G (charPlaq G R) b (2 * N)) - 1)) := by
    rcases hb.eq_or_lt with hb0 | hbpos
    · rw [← hb0]
      simp
    · have hlo := neg_le_defectSlope_of_half_box G R hbpos N
      have h2 := mul_le_mul_of_nonneg_left hlo hb
      linarith
  exact swapDefect4D_le_of_readCurv_where_cold_and_rising G (continuous_charPlaq G R) hb hβ
    (2 * N) hfirst (mul_nonneg hb (mul_nonneg hF hE)) hw0 hbud hw

/-- The statement asked at one box, at the depth `j`, with the curvature asked only at the
    cold tilts at which the comparison rises: for Wilson's weight of a representation of the
    dimension `d` and the coarse side `2N`, a number `w ≥ 0` with
    `deepBar (j + 1) + b · 4N (2d + 1) c · (exp (deepBar (j + 1)) - 1) + w / 2 ≤ 1/45` bounds the
    curvature of the read tilt from `b` to `β` at every tilt of `[0, 1]` at which the comparison
    of the two tilted boxes is at most `1/44` and its slope is positive. -/
def ReadCurvStepWhereRising {d : ℕ} (R : ContUnitaryRep G d) (b β : ℝ) (j N : ℕ) [NeZero N]
    [NeZero (2 * N)] : Prop :=
  ∃ w : ℝ, 0 ≤ w ∧ deepBar (j + 1) + b * (4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
        (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
        (Real.exp (deepBar (j + 1)) - 1)) + w / 2 ≤ 1 / 45 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, readDefect G (charPlaq G R) b β (2 * N) t ≤ 1 / 44 →
      0 < readShift G (charPlaq G R) b β (2 * N) t →
      readCurv G (charPlaq G R) b β (2 * N) t ≤ w

omit [T2Space G] [SecondCountableTopology G] in
/-- The statement with the curvature asked at every cold tilt gives the statement with the
    curvature asked at the cold tilts at which the comparison rises. -/
theorem readCurvStepWhereRising_of_whereCold {d : ℕ} (R : ContUnitaryRep G d) (b β : ℝ)
    (j N : ℕ) [NeZero N] [NeZero (2 * N)] (h : ReadCurvStepWhereCold G R b β j N) :
    ReadCurvStepWhereRising G R b β j N := by
  obtain ⟨w, hw0, hbud, hw⟩ := h
  exact ⟨w, hw0, hbud, fun t ht hD _ ↦ hw t ht hD⟩

/-- **The step at a depth from the curvature of the read tilt at the cold rising tilts.** For
    settings `b, β ≥ 0`: a box of the side `2N` at `b` that reads at most `deepBar (j + 1)`,
    with `ReadCurvStepWhereRising`, gives the box of the side `4N` at `β` at most `1/45`. -/
theorem swapDefect4D_le_of_readCurvStepWhereRising {d : ℕ} (R : ContUnitaryRep G d) {b β : ℝ}
    (hb : 0 ≤ b) (hβ : 0 ≤ β) (j N : ℕ) [NeZero N] [NeZero (2 * N)] [NeZero (2 * (2 * N))]
    (hcold : swapDefect4D G (charPlaq G R) b (2 * N) ≤ deepBar (j + 1))
    (h : ReadCurvStepWhereRising G R b β j N) :
    swapDefect4D G (charPlaq G R) β (2 * (2 * N)) ≤ 1 / 45 := by
  obtain ⟨w, hw0, hbud, hw⟩ := h
  have hF : (0 : ℝ) ≤ 4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
      (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) := by positivity
  have hexp : Real.exp (swapDefect4D G (charPlaq G R) b (2 * N)) - 1 ≤
      Real.exp (deepBar (j + 1)) - 1 := by
    have h3 := Real.exp_le_exp.mpr hcold
    linarith
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hF) hb
  have h44 : (1 / 45 : ℝ) < 1 / 44 := by norm_num
  have hlt : swapDefect4D G (charPlaq G R) b (2 * N) +
      b * (4 * (N : ℝ) * (2 * (d : ℝ) + 1) *
        (Fintype.card (Link3D (slice4 N) ⊕ Plaquette3D (slice4 N)) : ℝ) *
        (Real.exp (swapDefect4D G (charPlaq G R) b (2 * N)) - 1)) + w / 2 < 1 / 44 := by
    linarith
  have h1 := swapDefect4D_le_of_readCurv_where_cold_and_rising_of_half_box G R hb hβ N hw0 hlt hw
  linarith

end Read

/-! ## Part 3. The gap -/

section Simple

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The half side of the step of the stage `k` at the base side `13728` is positive. -/
private lemma stage_half_side_pos (J : ℕ → ℕ) (k : ℕ) :
    0 < 2 ^ J k * (32 * stageSide J 13728 k) :=
  Nat.mul_pos (pow_pos (by norm_num) _)
    (Nat.mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (le_stageSide J 13728 k)))

/-- **The three conclusions from a bound of the curvature of the read tilt at the cold rising
    tilts, asked at one box at each stage.** Let `(G, L)` be a compact connected simple Lie
    group, `M > 0` a base side, `a_UV > 0` a spacing, `b` a schedule of couplings `b k ≥ 0` that
    starts in `[0, dobrushinColdCeiling d]` and is unbounded above, and `J k` any depths.
    Suppose that at every stage `k`, with `K = 2 ^ J k · (32 · stageSide J 13728 k)`, where the
    boxes of the sides `K` and `2K` at `b k` read at most `deepBar (J k)` and
    `deepBar (J k + 1)`, the statement `ReadCurvStepWhereRising` holds from `b k` to
    `b (k + 1)` at the coarse side `2K` and the depth `J k`. Then cold boxes exist at unbounded
    couplings, the datum of the time-slice fields along the last cold couplings of the base has
    the mass gap `(13 / 80) / (M a_UV)`, and the last cold couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_readCurvStepWhereRising_at_the_stage_sides
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) (J : ℕ → ℕ) (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 ≤ b k)
    (hb0' : b 0 ≤ dobrushinColdCeiling L.repDim) (hb : ∀ B : ℝ, ∃ k : ℕ, B ≤ b k)
    (hstep : ∀ (k : ℕ) [NeZero (2 ^ J k * (32 * stageSide J 13728 k))]
        [NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k)))],
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 ^ J k * (32 * stageSide J 13728 k)) ≤
        deepBar (J k) →
      swapDefect4D G L.carrier.wilsonPlaq (b k) (2 * (2 ^ J k * (32 * stageSide J 13728 k))) ≤
        deepBar (J k + 1) →
      ReadCurvStepWhereRising G L.carrier.rep (b k) (b (k + 1)) (J k)
        (2 ^ J k * (32 * stageSide J 13728 k))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_step_at_the_stage_sides L M ha J b
    (hbpos 0) hb0' hb ?_
  intro k hcoldK hcold
  have hK := stage_half_side_pos J k
  have i1 : NeZero (2 ^ J k * (32 * stageSide J 13728 k)) := ⟨hK.ne'⟩
  have i2 : NeZero (2 * (2 ^ J k * (32 * stageSide J 13728 k))) :=
    ⟨Nat.mul_ne_zero two_ne_zero hK.ne'⟩
  have i3 : NeZero (2 * (2 * (2 ^ J k * (32 * stageSide J 13728 k)))) :=
    ⟨Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero two_ne_zero hK.ne')⟩
  have hT := hstep k hcoldK hcold
  exact swapDefect4D_le_of_readCurvStepWhereRising G L.carrier.rep (hbpos k) (hbpos (k + 1))
    (J k) (2 ^ J k * (32 * stageSide J 13728 k)) hcold hT

end Simple

end

end Aperanton.CurvatureOfTheReadTiltAskedOnlyWhereTheComparisonRises4D
