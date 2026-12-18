/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GapFromTheOneSidedFormsAtADepthAndTheFallOfTheirLossWithTheDepth4D
import Aperanton.EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D

/-!
# The second-order part of the centred step through the variance along the tilt

The step of the comparison with both boxes read from their means carries one term of the second
order, twice the logarithm of the mean of `exp (ε_h (E_h - m_h))` under the coarse weight `C_h`
of the half box. This file bounds that logarithm by `ε_h² / 2` times a bound of the variance of
`E_h` along the tilt from `C_h` to `C_h exp (ε_h (E_h - m_h))`: no supremum stands in an
exponent.

## What is proved

* **The second-order bound for real functions** (`le_taylor_two_of_deriv2_le`): if `g` has the
  derivative `g'`, `g'` has the derivative `g''`, and `g'' ≤ v` between `0` and `ε`, then
  `g ε ≤ g 0 + g' 0 ε + v ε² / 2`, for `ε` of either sign.
* **The moments of a tilted weight on the configurations of a box** (`tiltMom`,
  `hasDerivAt_tiltMom`, `tiltMom_zero_pos`): for continuous `C`, `X`,
  `tiltMom C X k t = ∫ exp (t X) X^k C`; its derivative in `t` is the moment of the order
  `k + 1`; for `C ≥ 0` of positive integral the moment of the order `0` is positive.
* **The variance along the tilt** (`tiltVar`, `hasDerivAt_log_tiltMom_zero`,
  `hasDerivAt_tiltMean`): `tiltVar C X t` is the variance of `X` under the weight
  `C exp (t X)`; the logarithm of the moment of the order `0` has the tilted mean as its
  derivative, and the tilted mean has the tilted variance as its derivative.
* **The variance does not see a constant** (`tiltVar_sub_const`):
  `tiltVar C (X - m) t = tiltVar C X t`.
* **The variance is at most the square of a bound** (`tiltVar_le_sq_of_abs_le`): if
  `|X| ≤ c` everywhere, `tiltVar C X t ≤ c²` at every `t`.
* **The logarithm of the tilted total** (`log_tiltMom_zero_le`): with `tiltVar C X t ≤ v`
  between `0` and `ε`,

  `log ∫ exp (ε X) C ≤ log ∫ C + ε ⟨X⟩ + v ε² / 2`.

* **The logarithm of a centred exponential mean**
  (`log_mean_exp_centred_le_of_tiltVar`, `log_mean_exp_centred_le_half_sq`): with `m` the mean
  of `E` under `C`,

  `log ⟨exp (ε (E - m))⟩ ≤ v ε² / 2`

  where `v` bounds the variance of `E - m` under `C exp (t (E - m))` between `0` and `ε`; and
  `log ⟨exp (ε (E - m))⟩ ≤ c² ε² / 2` where `|E - m| ≤ c`.
* **The step** (`comparison_step_le_of_doubly_centred_relative_bounds_and_tiltVar`,
  `comparison_step_le_of_doubly_centred_relative_bounds_and_range`): with the kernels and the
  two bounds of the doubly centred step, `Q_h ≥ 0` and `m_h` the mean of `E_h` under `C_h`,
  the comparison of the side `2N` at `y'` is at most the comparison of the side `N` at `y` plus

  `2 κ_h - κ_f + ε_h² v`,   or   `2 κ_h - κ_f + ε_h² c_h²` where `|E_h - m_h| ≤ c_h`.

* **The gap** (`simple_gap_along_lastCold_and_tendsto_of_doubly_centred_tiltVar_at_a_depth`,
  `simple_gap_along_lastCold_and_tendsto_of_doubly_centred_range_at_a_depth`,
  `simple_gap_along_lastCold_and_tendsto_of_doubly_centred_tiltVar_where_cold_at_a_depth`).
  For every compact connected simple Lie group: cold boxes at unbounded couplings, the mass gap
  `(13/80) / (M a_UV)` of the time-slice datum along the last cold couplings and the divergence
  of those couplings, from the two bounds with the budget `2 κ_h - κ_f + ε_h² v ≤ 131/6300`, or
  `2 κ_h - κ_f + ε_h² c_h² ≤ 131/6300`, at every coupling `β_f ≥ dobrushinColdCeiling d` and
  every side `N ≥ 32 · 13728`, at a colder coupling of `[0, β_f - Δ]`; and from the budget
  `2 κ_h - κ_f + ε_h² v ≤ 1/45 - deepBar (J N + 1)` on the boxes of the sides `2K`, `4K`,
  `K = 2 ^ J N · N`, asked only where the box of the side `2K` at the colder coupling is at
  most `deepBar (J N + 1)`.

## The sizes

For an energy `E_h` that is a sum over `n` places of terms bounded by `c₁`, the supremum of
`|E_h - m_h|` is of the order `n c₁`, and a variance with summable correlations is of the order
`n`. The bound through `exp (|ε_h| c_h)` times the variance at tilt zero grows like
`exp (|ε_h| n c₁)`; the bound through the variance along the tilt is of the order `ε_h² n`, and
the bound through the range is `ε_h² n² c₁²`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D
open Aperanton.BoundsOfTheRatioOfTheCoarseWeightsUnderAFurtherCommonKernel4D
open Aperanton.ComparisonStepFromTheMeansOfTheLogarithmOfTheRatio4D
open Aperanton.IdentityOfTheStepOfTheComparisonAndItsOneSidedFormsAtTheSideN4D
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
open Aperanton.GapFromTheOneSidedFormsAtADepthAndTheFallOfTheirLossWithTheDepth4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D

noncomputable section

/-! ## Part 1. Real functions: the bound of the second order -/

/-- The bound of the second order on `[0, ε]`. -/
private lemma taylor_two_le_of_nonneg {g g' g'' : ℝ → ℝ} {v ε : ℝ}
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t) (hg' : ∀ t : ℝ, HasDerivAt g' (g'' t) t)
    (hε : 0 ≤ ε) (hv : ∀ t ∈ Set.Icc (0 : ℝ) ε, g'' t ≤ v) :
    g ε ≤ g 0 + g' 0 * ε + v * ε ^ 2 / 2 := by
  have hk : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ g' y - g' 0 - v * y) (g'' t - v * 1) t :=
    fun t ↦ ((hg' t).sub_const (g' 0)).sub ((hasDerivAt_id' t).const_mul v)
  have hkanti : AntitoneOn (fun y : ℝ ↦ g' y - g' 0 - v * y) (Set.Icc 0 ε) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 ε)
      (fun t _ ↦ (hk t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hk t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hk t).deriv]
    have := hv t ⟨ht.1.le, ht.2.le⟩
    linarith
  have hkle : ∀ t ∈ Set.Icc (0 : ℝ) ε, g' t - g' 0 - v * t ≤ 0 := by
    intro t ht
    have h : g' t - g' 0 - v * t ≤ g' 0 - g' 0 - v * 0 :=
      hkanti (Set.left_mem_Icc.mpr hε) ht ht.1
    linarith
  have hh : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ g y - g 0 - g' 0 * y - v / 2 * (y * y))
      (g' t - g' 0 * 1 - v / 2 * (1 * t + t * 1)) t := fun t ↦
    (((hg t).sub_const (g 0)).sub ((hasDerivAt_id' t).const_mul (g' 0))).sub
      (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (v / 2))
  have hhanti : AntitoneOn (fun y : ℝ ↦ g y - g 0 - g' 0 * y - v / 2 * (y * y))
      (Set.Icc 0 ε) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 ε)
      (fun t _ ↦ (hh t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hh t).deriv]
    have h1 := hkle t ⟨ht.1.le, ht.2.le⟩
    have e : g' t - g' 0 * 1 - v / 2 * (1 * t + t * 1) = g' t - g' 0 - v * t := by ring
    rw [e]
    exact h1
  have h : g ε - g 0 - g' 0 * ε - v / 2 * (ε * ε) ≤ g 0 - g 0 - g' 0 * 0 - v / 2 * (0 * 0) :=
    hhanti (Set.left_mem_Icc.mpr hε) (Set.right_mem_Icc.mpr hε) hε
  have e3 : v / 2 * (ε * ε) = v * ε ^ 2 / 2 := by ring
  linarith

/-- The bound of the second order on `[ε, 0]`. -/
private lemma taylor_two_le_of_nonpos {g g' g'' : ℝ → ℝ} {v ε : ℝ}
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t) (hg' : ∀ t : ℝ, HasDerivAt g' (g'' t) t)
    (hε : ε ≤ 0) (hv : ∀ t ∈ Set.Icc ε (0 : ℝ), g'' t ≤ v) :
    g ε ≤ g 0 + g' 0 * ε + v * ε ^ 2 / 2 := by
  have hk : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ g' y - g' 0 - v * y) (g'' t - v * 1) t :=
    fun t ↦ ((hg' t).sub_const (g' 0)).sub ((hasDerivAt_id' t).const_mul v)
  have hkanti : AntitoneOn (fun y : ℝ ↦ g' y - g' 0 - v * y) (Set.Icc ε 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc ε 0)
      (fun t _ ↦ (hk t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hk t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hk t).deriv]
    have := hv t ⟨ht.1.le, ht.2.le⟩
    linarith
  have hkge : ∀ t ∈ Set.Icc ε (0 : ℝ), 0 ≤ g' t - g' 0 - v * t := by
    intro t ht
    have h : g' 0 - g' 0 - v * 0 ≤ g' t - g' 0 - v * t :=
      hkanti ht (Set.right_mem_Icc.mpr hε) ht.2
    linarith
  have hh : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ g y - g 0 - g' 0 * y - v / 2 * (y * y))
      (g' t - g' 0 * 1 - v / 2 * (1 * t + t * 1)) t := fun t ↦
    (((hg t).sub_const (g 0)).sub ((hasDerivAt_id' t).const_mul (g' 0))).sub
      (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (v / 2))
  have hhmono : MonotoneOn (fun y : ℝ ↦ g y - g 0 - g' 0 * y - v / 2 * (y * y))
      (Set.Icc ε 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ε 0)
      (fun t _ ↦ (hh t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hh t).deriv]
    have h1 := hkge t ⟨ht.1.le, ht.2.le⟩
    have e : g' t - g' 0 * 1 - v / 2 * (1 * t + t * 1) = g' t - g' 0 - v * t := by ring
    rw [e]
    exact h1
  have h : g ε - g 0 - g' 0 * ε - v / 2 * (ε * ε) ≤ g 0 - g 0 - g' 0 * 0 - v / 2 * (0 * 0) :=
    hhmono (Set.left_mem_Icc.mpr hε) (Set.right_mem_Icc.mpr hε) hε
  have e3 : v / 2 * (ε * ε) = v * ε ^ 2 / 2 := by ring
  linarith

/-- **The bound of the second order.** If `g` has the derivative `g'` and `g'` the derivative
    `g''` everywhere, and `g'' ≤ v` between `0` and `ε`, then
    `g ε ≤ g 0 + g' 0 ε + v ε² / 2`, for `ε` of either sign. -/
theorem le_taylor_two_of_deriv2_le {g g' g'' : ℝ → ℝ} {v : ℝ}
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t) (hg' : ∀ t : ℝ, HasDerivAt g' (g'' t) t) (ε : ℝ)
    (hv : ∀ t ∈ Set.uIcc (0 : ℝ) ε, g'' t ≤ v) :
    g ε ≤ g 0 + g' 0 * ε + v * ε ^ 2 / 2 := by
  rcases le_total 0 ε with hε | hε
  · exact taylor_two_le_of_nonneg hg hg' hε fun t ht ↦ hv t (by
      rw [Set.uIcc_of_le hε]
      exact ht)
  · exact taylor_two_le_of_nonpos hg hg' hε fun t ht ↦ hv t (by
      rw [Set.uIcc_of_ge hε]
      exact ht)

/-- A variance written over one denominator. -/
lemma var_form {a b c : ℝ} (hc : c ≠ 0) : a / c - (b / c) ^ 2 = (a * c - b * b) / c ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hc), div_eq_mul_inv, div_eq_mul_inv]
  have hinv : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  calc (a * c⁻¹ - (b * c⁻¹) ^ 2) * c ^ 2
      = a * c * (c⁻¹ * c) - b * b * (c⁻¹ * c) ^ 2 := by ring
    _ = a * c - b * b := by
        rw [hinv]
        ring

/-- The variance of three moments does not change under a shift of the variable by `m` and a
    common factor `e ≠ 0`. -/
lemma var_shift_real {M0 M1 M2 m e : ℝ} (he : e ≠ 0) (h0 : M0 ≠ 0) :
    e * (M2 - 2 * m * M1 + m ^ 2 * M0) / (e * M0) - (e * (M1 - m * M0) / (e * M0)) ^ 2 =
      M2 / M0 - (M1 / M0) ^ 2 := by
  rw [mul_div_mul_left _ _ he, mul_div_mul_left _ _ he]
  simp only [div_eq_mul_inv]
  have hinv : M0 * M0⁻¹ = 1 := mul_inv_cancel₀ h0
  calc (M2 - 2 * m * M1 + m ^ 2 * M0) * M0⁻¹ - ((M1 - m * M0) * M0⁻¹) ^ 2
      = M2 * M0⁻¹ - 2 * m * (M1 * M0⁻¹) + m ^ 2 * (M0 * M0⁻¹) -
          (M1 * M0⁻¹ - m * (M0 * M0⁻¹)) ^ 2 := by ring
    _ = M2 * M0⁻¹ - (M1 * M0⁻¹) ^ 2 := by
        rw [hinv]
        ring

/-! ## Part 2. The moments of a tilted weight on the configurations of a box -/

section Moments

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The moment of the order `k` of `X` under the weight `C` tilted by `exp (t X)`. -/
def tiltMom (C X : (Link4D N → G) → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ V : Link4D N → G, Real.exp (t * X V) * (X V ^ k * C V) ∂(linkHaar4D G N)

/-- The variance of `X` under the weight `C exp (t X)`. -/
def tiltVar (C X : (Link4D N → G) → ℝ) (t : ℝ) : ℝ :=
  tiltMom G C X 2 t / tiltMom G C X 0 t - (tiltMom G C X 1 t / tiltMom G C X 0 t) ^ 2

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ μ, NeZero (N μ)] in
/-- The integrand of a moment is continuous. -/
lemma continuous_tiltMom_integrand {C X : (Link4D N → G) → ℝ} (hC : Continuous C)
    (hX : Continuous X) (k : ℕ) (t : ℝ) :
    Continuous fun V : Link4D N → G ↦ Real.exp (t * X V) * (X V ^ k * C V) :=
  (Real.continuous_exp.comp (continuous_const.mul hX)).mul ((hX.pow k).mul hC)

/-- **The derivative of a moment is the next moment.** -/
theorem hasDerivAt_tiltMom {C X : (Link4D N → G) → ℝ} (hC : Continuous C) (hX : Continuous X)
    (k : ℕ) (t₀ : ℝ) :
    HasDerivAt (tiltMom G C X k) (tiltMom G C X (k + 1) t₀) t₀ := by
  have hcu : IsCompact (Set.univ : Set (Link4D N → G)) := isCompact_univ
  obtain ⟨BX, hBX⟩ := hcu.exists_bound_of_continuousOn hX.continuousOn
  have hY : Continuous fun V : Link4D N → G ↦ X V ^ (k + 1) * C V := (hX.pow (k + 1)).mul hC
  obtain ⟨BY, hBY⟩ := hcu.exists_bound_of_continuousOn hY.continuousOn
  have h_bound : ∀ᵐ V ∂(linkHaar4D G N), ∀ t ∈ Metric.ball t₀ 1,
      ‖Real.exp (t * X V) * (X V ^ (k + 1) * C V)‖ ≤ Real.exp ((|t₀| + 1) * BX) * BY := by
    refine Filter.Eventually.of_forall fun V t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have ht1 : |t| ≤ |t₀| + 1 := by linarith [abs_sub_abs_le_abs_sub t t₀]
    have hXV : |X V| ≤ BX := by simpa [Real.norm_eq_abs] using hBX V (Set.mem_univ V)
    have hYV : |X V ^ (k + 1) * C V| ≤ BY := by
      simpa [Real.norm_eq_abs] using hBY V (Set.mem_univ V)
    have hexp : Real.exp (t * X V) ≤ Real.exp ((|t₀| + 1) * BX) := by
      apply Real.exp_le_exp.mpr
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul ht1 hXV (abs_nonneg _) (by positivity))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp hYV (abs_nonneg _) (Real.exp_pos _).le
  have h_diff : ∀ᵐ V ∂(linkHaar4D G N), ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun τ : ℝ ↦ Real.exp (τ * X V) * (X V ^ k * C V))
        (Real.exp (t * X V) * (X V ^ (k + 1) * C V)) t := by
    refine Filter.Eventually.of_forall fun V t _ ↦ ?_
    have hm : HasDerivAt (fun τ : ℝ ↦ τ * X V) (1 * X V) t :=
      (hasDerivAt_id t).mul_const (X V)
    have he := (hm.exp).mul_const (X V ^ k * C V)
    convert he using 1
    rw [pow_succ]
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := linkHaar4D G N)
      (F := fun (t : ℝ) (V : Link4D N → G) ↦ Real.exp (t * X V) * (X V ^ k * C V))
      (F' := fun (t : ℝ) (V : Link4D N → G) ↦ Real.exp (t * X V) * (X V ^ (k + 1) * C V))
      (x₀ := t₀) (bound := fun _ ↦ Real.exp ((|t₀| + 1) * BX) * BY)
      (Metric.ball_mem_nhds t₀ one_pos)
      (Filter.Eventually.of_forall fun t ↦
        (continuous_tiltMom_integrand G hC hX k t).aestronglyMeasurable)
      (integrable_continuous_linkHaar4D G (continuous_tiltMom_integrand G hC hX k t₀))
      (continuous_tiltMom_integrand G hC hX (k + 1) t₀).aestronglyMeasurable
      h_bound (integrable_const _) h_diff).2
  exact hmain

/-- **The moment of the order zero is positive** for a weight `C ≥ 0` of positive integral. -/
theorem tiltMom_zero_pos {C X : (Link4D N → G) → ℝ} (hC : Continuous C) (hX : Continuous X)
    (hC0 : ∀ V, 0 ≤ C V) (hZ : 0 < ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) (t : ℝ) :
    0 < tiltMom G C X 0 t := by
  have hcu : IsCompact (Set.univ : Set (Link4D N → G)) := isCompact_univ
  obtain ⟨BX, hBX⟩ := hcu.exists_bound_of_continuousOn hX.continuousOn
  have hlow : ∀ V : Link4D N → G, Real.exp (-(|t| * BX)) * C V ≤
      Real.exp (t * X V) * (X V ^ 0 * C V) := by
    intro V
    have hXV : |X V| ≤ BX := by simpa [Real.norm_eq_abs] using hBX V (Set.mem_univ V)
    have h2 : |t * X V| ≤ |t| * BX := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hXV (abs_nonneg t)
    have h1 : -(|t| * BX) ≤ t * X V := by linarith [neg_abs_le (t * X V)]
    rw [pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (hC0 V)
  have hint1 : Integrable (fun V : Link4D N → G ↦ Real.exp (-(|t| * BX)) * C V)
      (linkHaar4D G N) := (integrable_continuous_linkHaar4D G hC).const_mul _
  have hint2 := integrable_continuous_linkHaar4D G (continuous_tiltMom_integrand G hC hX 0 t)
  have h := integral_mono hint1 hint2 hlow
  rw [integral_const_mul] at h
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZ) h

/-- The logarithm of the moment of the order zero has the tilted mean as its derivative. -/
theorem hasDerivAt_log_tiltMom_zero {C X : (Link4D N → G) → ℝ} (hC : Continuous C)
    (hX : Continuous X) (hC0 : ∀ V, 0 ≤ C V)
    (hZ : 0 < ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.log (tiltMom G C X 0 τ))
      (tiltMom G C X 1 t / tiltMom G C X 0 t) t :=
  (hasDerivAt_tiltMom G hC hX 0 t).log (tiltMom_zero_pos G hC hX hC0 hZ t).ne'

/-- The tilted mean has the tilted variance as its derivative. -/
theorem hasDerivAt_tiltMean {C X : (Link4D N → G) → ℝ} (hC : Continuous C)
    (hX : Continuous X) (hC0 : ∀ V, 0 ≤ C V)
    (hZ : 0 < ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ tiltMom G C X 1 τ / tiltMom G C X 0 τ) (tiltVar G C X t) t := by
  have hZ0 := (tiltMom_zero_pos G hC hX hC0 hZ t).ne'
  have h := (hasDerivAt_tiltMom G hC hX 1 t).div (hasDerivAt_tiltMom G hC hX 0 t) hZ0
  convert h using 1
  unfold tiltVar
  exact var_form hZ0

/-- **The logarithm of the tilted total, to the second order.** For a continuous weight
    `C ≥ 0` of positive integral and a continuous `X`: if the variance of `X` under
    `C exp (t X)` is at most `v` between `0` and `ε`, then
    `log ∫ exp (ε X) C ≤ log ∫ C + ε ⟨X⟩ + v ε² / 2`, the mean taken with `C`. -/
theorem log_tiltMom_zero_le {C X : (Link4D N → G) → ℝ} (hC : Continuous C)
    (hX : Continuous X) (hC0 : ∀ V, 0 ≤ C V)
    (hZ : 0 < ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) (ε : ℝ) {v : ℝ}
    (hv : ∀ t ∈ Set.uIcc (0 : ℝ) ε, tiltVar G C X t ≤ v) :
    Real.log (tiltMom G C X 0 ε) ≤ Real.log (tiltMom G C X 0 0) +
      tiltMom G C X 1 0 / tiltMom G C X 0 0 * ε + v * ε ^ 2 / 2 :=
  le_taylor_two_of_deriv2_le (g := fun τ : ℝ ↦ Real.log (tiltMom G C X 0 τ))
    (g' := fun τ : ℝ ↦ tiltMom G C X 1 τ / tiltMom G C X 0 τ) (g'' := tiltVar G C X)
    (fun t ↦ hasDerivAt_log_tiltMom_zero G hC hX hC0 hZ t)
    (fun t ↦ hasDerivAt_tiltMean G hC hX hC0 hZ t) ε hv

/-- **The variance is at most the square of a bound.** If `|X| ≤ c` everywhere, the variance
    of `X` under `C exp (t X)` is at most `c²` at every `t`. -/
theorem tiltVar_le_sq_of_abs_le {C X : (Link4D N → G) → ℝ} (hC : Continuous C)
    (hX : Continuous X) (hC0 : ∀ V, 0 ≤ C V)
    (hZ : 0 < ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) {c : ℝ} (hc : ∀ V, |X V| ≤ c)
    (t : ℝ) : tiltVar G C X t ≤ c ^ 2 := by
  have hM0 := tiltMom_zero_pos G hC hX hC0 hZ t
  have hpt : ∀ V : Link4D N → G, Real.exp (t * X V) * (X V ^ 2 * C V) ≤
      c ^ 2 * (Real.exp (t * X V) * (X V ^ 0 * C V)) := by
    intro V
    have h1 : X V ^ 2 ≤ c ^ 2 := by
      calc X V ^ 2 = |X V| ^ 2 := (sq_abs (X V)).symm
        _ ≤ c ^ 2 := pow_le_pow_left₀ (abs_nonneg (X V)) (hc V) 2
    have h3 : 0 ≤ Real.exp (t * X V) * C V := mul_nonneg (Real.exp_pos _).le (hC0 V)
    calc Real.exp (t * X V) * (X V ^ 2 * C V)
        = X V ^ 2 * (Real.exp (t * X V) * C V) := by ring
      _ ≤ c ^ 2 * (Real.exp (t * X V) * C V) := mul_le_mul_of_nonneg_right h1 h3
      _ = c ^ 2 * (Real.exp (t * X V) * (X V ^ 0 * C V)) := by rw [pow_zero, one_mul]
  have hM2 : tiltMom G C X 2 t ≤ c ^ 2 * tiltMom G C X 0 t := by
    have h := integral_mono
      (integrable_continuous_linkHaar4D G (continuous_tiltMom_integrand G hC hX 2 t))
      ((integrable_continuous_linkHaar4D G
        (continuous_tiltMom_integrand G hC hX 0 t)).const_mul (c ^ 2)) hpt
    rw [integral_const_mul] at h
    exact h
  have h4 : tiltMom G C X 2 t / tiltMom G C X 0 t ≤ c ^ 2 := by
    rw [div_le_iff₀ hM0]
    exact hM2
  have h5 : 0 ≤ (tiltMom G C X 1 t / tiltMom G C X 0 t) ^ 2 := sq_nonneg _
  unfold tiltVar
  linarith

/-- **The variance does not see a constant.** The variance of `X - m` under
    `C exp (t (X - m))` is the variance of `X` under `C exp (t X)`. -/
theorem tiltVar_sub_const {C X : (Link4D N → G) → ℝ} (hC : Continuous C) (hX : Continuous X)
    (hC0 : ∀ V, 0 ≤ C V) (hZ : 0 < ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) (m t : ℝ) :
    tiltVar G C (fun V ↦ X V - m) t = tiltVar G C X t := by
  have hi : ∀ j : ℕ, Integrable
      (fun V : Link4D N → G ↦ Real.exp (t * X V) * (X V ^ j * C V)) (linkHaar4D G N) :=
    fun j ↦ integrable_continuous_linkHaar4D G (continuous_tiltMom_integrand G hC hX j t)
  have hexp : ∀ V : Link4D N → G,
      Real.exp (t * (X V - m)) = Real.exp (-(t * m)) * Real.exp (t * X V) := by
    intro V
    rw [← Real.exp_add]
    congr 1
    ring
  have h0 : tiltMom G C (fun V ↦ X V - m) 0 t = Real.exp (-(t * m)) * tiltMom G C X 0 t := by
    have hpt : ∀ V : Link4D N → G, Real.exp (t * (X V - m)) * ((X V - m) ^ 0 * C V) =
        Real.exp (-(t * m)) * (Real.exp (t * X V) * (X V ^ 0 * C V)) := by
      intro V
      rw [hexp V]
      ring
    calc tiltMom G C (fun V ↦ X V - m) 0 t
        = ∫ V : Link4D N → G, Real.exp (-(t * m)) * (Real.exp (t * X V) * (X V ^ 0 * C V))
            ∂(linkHaar4D G N) := integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = Real.exp (-(t * m)) * tiltMom G C X 0 t := integral_const_mul _ _
  have h1 : tiltMom G C (fun V ↦ X V - m) 1 t =
      Real.exp (-(t * m)) * (tiltMom G C X 1 t - m * tiltMom G C X 0 t) := by
    have hpt : ∀ V : Link4D N → G, Real.exp (t * (X V - m)) * ((X V - m) ^ 1 * C V) =
        Real.exp (-(t * m)) * (Real.exp (t * X V) * (X V ^ 1 * C V)) -
          Real.exp (-(t * m)) * m * (Real.exp (t * X V) * (X V ^ 0 * C V)) := by
      intro V
      rw [hexp V]
      ring
    calc tiltMom G C (fun V ↦ X V - m) 1 t
        = ∫ V : Link4D N → G, (Real.exp (-(t * m)) * (Real.exp (t * X V) * (X V ^ 1 * C V)) -
            Real.exp (-(t * m)) * m * (Real.exp (t * X V) * (X V ^ 0 * C V)))
            ∂(linkHaar4D G N) := integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = Real.exp (-(t * m)) * tiltMom G C X 1 t -
            Real.exp (-(t * m)) * m * tiltMom G C X 0 t := by
          rw [integral_sub ((hi 1).const_mul _) ((hi 0).const_mul _), integral_const_mul,
            integral_const_mul]
          rfl
      _ = Real.exp (-(t * m)) * (tiltMom G C X 1 t - m * tiltMom G C X 0 t) := by ring
  have h2 : tiltMom G C (fun V ↦ X V - m) 2 t =
      Real.exp (-(t * m)) *
        (tiltMom G C X 2 t - 2 * m * tiltMom G C X 1 t + m ^ 2 * tiltMom G C X 0 t) := by
    have hpt : ∀ V : Link4D N → G, Real.exp (t * (X V - m)) * ((X V - m) ^ 2 * C V) =
        Real.exp (-(t * m)) * (Real.exp (t * X V) * (X V ^ 2 * C V)) -
          Real.exp (-(t * m)) * (2 * m) * (Real.exp (t * X V) * (X V ^ 1 * C V)) +
          Real.exp (-(t * m)) * m ^ 2 * (Real.exp (t * X V) * (X V ^ 0 * C V)) := by
      intro V
      rw [hexp V]
      ring
    calc tiltMom G C (fun V ↦ X V - m) 2 t
        = ∫ V : Link4D N → G, (Real.exp (-(t * m)) * (Real.exp (t * X V) * (X V ^ 2 * C V)) -
            Real.exp (-(t * m)) * (2 * m) * (Real.exp (t * X V) * (X V ^ 1 * C V)) +
            Real.exp (-(t * m)) * m ^ 2 * (Real.exp (t * X V) * (X V ^ 0 * C V)))
            ∂(linkHaar4D G N) := integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = Real.exp (-(t * m)) * tiltMom G C X 2 t -
            Real.exp (-(t * m)) * (2 * m) * tiltMom G C X 1 t +
            Real.exp (-(t * m)) * m ^ 2 * tiltMom G C X 0 t := by
          have hA := (hi 2).const_mul (Real.exp (-(t * m)))
          have hB := (hi 1).const_mul (Real.exp (-(t * m)) * (2 * m))
          have hD := (hi 0).const_mul (Real.exp (-(t * m)) * m ^ 2)
          have hAB : Integrable (fun V : Link4D N → G ↦
              Real.exp (-(t * m)) * (Real.exp (t * X V) * (X V ^ 2 * C V)) -
                Real.exp (-(t * m)) * (2 * m) * (Real.exp (t * X V) * (X V ^ 1 * C V)))
              (linkHaar4D G N) := hA.sub hB
          rw [integral_add hAB hD, integral_sub hA hB, integral_const_mul, integral_const_mul,
            integral_const_mul]
          rfl
      _ = Real.exp (-(t * m)) *
            (tiltMom G C X 2 t - 2 * m * tiltMom G C X 1 t + m ^ 2 * tiltMom G C X 0 t) := by
          ring
  have hM0 := (tiltMom_zero_pos G hC hX hC0 hZ t).ne'
  unfold tiltVar
  rw [h0, h1, h2]
  exact var_shift_real (Real.exp_pos _).ne' hM0

/-- **The logarithm of a centred exponential mean through the variance along the tilt.** For a
    continuous weight `C ≥ 0` of positive integral, a continuous `E` with the mean `m` under
    `C`, and every real `ε`: if the variance of `E - m` under `C exp (t (E - m))` is at most `v`
    between `0` and `ε`, then `log ⟨exp (ε (E - m))⟩ ≤ v ε² / 2`, the mean taken with `C`. -/
theorem log_mean_exp_centred_le_of_tiltVar {C E : (Link4D N → G) → ℝ} (hC : Continuous C)
    (hE : Continuous E) (hC0 : ∀ V, 0 ≤ C V)
    (hZ : 0 < ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) {m : ℝ}
    (hm : m = (∫ V : Link4D N → G, C V * E V ∂(linkHaar4D G N)) /
      ∫ V : Link4D N → G, C V ∂(linkHaar4D G N))
    (ε : ℝ) {v : ℝ}
    (hv : ∀ t ∈ Set.uIcc (0 : ℝ) ε, tiltVar G C (fun V ↦ E V - m) t ≤ v) :
    Real.log ((∫ V : Link4D N → G, Real.exp (ε * (E V - m)) * C V ∂(linkHaar4D G N)) /
        ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) ≤ v * ε ^ 2 / 2 := by
  have hX : Continuous fun V : Link4D N → G ↦ E V - m := hE.sub continuous_const
  have hCi : Integrable C (linkHaar4D G N) := integrable_continuous_linkHaar4D G hC
  have hCE : Integrable (fun V : Link4D N → G ↦ C V * E V) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (hC.mul hE)
  have e0 : tiltMom G C (fun V ↦ E V - m) 0 0 = ∫ V : Link4D N → G, C V ∂(linkHaar4D G N) := by
    unfold tiltMom
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    simp only [zero_mul, Real.exp_zero, pow_zero, one_mul]
  have e1 : tiltMom G C (fun V ↦ E V - m) 1 0 = 0 := by
    have hpt : ∀ V : Link4D N → G,
        Real.exp (0 * (E V - m)) * ((E V - m) ^ 1 * C V) = C V * E V - m * C V := by
      intro V
      rw [zero_mul, Real.exp_zero, pow_one]
      ring
    have hmZ : m * ∫ V : Link4D N → G, C V ∂(linkHaar4D G N) =
        ∫ V : Link4D N → G, C V * E V ∂(linkHaar4D G N) := by
      rw [hm]
      exact div_mul_cancel₀ _ hZ.ne'
    calc tiltMom G C (fun V ↦ E V - m) 1 0
        = ∫ V : Link4D N → G, (C V * E V - m * C V) ∂(linkHaar4D G N) :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = (∫ V : Link4D N → G, C V * E V ∂(linkHaar4D G N)) -
            m * ∫ V : Link4D N → G, C V ∂(linkHaar4D G N) := by
          rw [integral_sub hCE (hCi.const_mul m), integral_const_mul]
      _ = 0 := by linarith
  have eε : tiltMom G C (fun V ↦ E V - m) 0 ε =
      ∫ V : Link4D N → G, Real.exp (ε * (E V - m)) * C V ∂(linkHaar4D G N) := by
    unfold tiltMom
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    simp only [pow_zero, one_mul]
  have hpos := tiltMom_zero_pos G hC hX hC0 hZ ε
  have hmain := log_tiltMom_zero_le G hC hX hC0 hZ ε hv
  rw [e1, e0, zero_div, zero_mul, add_zero, eε] at hmain
  rw [eε] at hpos
  rw [Real.log_div hpos.ne' hZ.ne']
  linarith

/-- **The logarithm of a centred exponential mean through the range.** With `m` the mean of
    `E` under `C` and `|E - m| ≤ c`: `log ⟨exp (ε (E - m))⟩ ≤ c² ε² / 2`. -/
theorem log_mean_exp_centred_le_half_sq {C E : (Link4D N → G) → ℝ} (hC : Continuous C)
    (hE : Continuous E) (hC0 : ∀ V, 0 ≤ C V)
    (hZ : 0 < ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) {m c : ℝ}
    (hm : m = (∫ V : Link4D N → G, C V * E V ∂(linkHaar4D G N)) /
      ∫ V : Link4D N → G, C V ∂(linkHaar4D G N))
    (hc : ∀ V, |E V - m| ≤ c) (ε : ℝ) :
    Real.log ((∫ V : Link4D N → G, Real.exp (ε * (E V - m)) * C V ∂(linkHaar4D G N)) /
        ∫ V : Link4D N → G, C V ∂(linkHaar4D G N)) ≤ c ^ 2 * ε ^ 2 / 2 :=
  log_mean_exp_centred_le_of_tiltVar G hC hE hC0 hZ hm ε fun t _ ↦
    tiltVar_le_sq_of_abs_le G hC (hE.sub continuous_const) hC0 hZ hc t

end Moments

/-! ## Part 3. The step of the comparison -/

section Steps

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The step of the comparison with both energies read from their means, the second-order
    part through the variance along the tilt.** With the kernels of
    `comparison_step_le_of_doubly_centred_relative_bounds`, `Q_h ≥ 0`, the means `m_h`, `m_f` of
    the two energies under `C_h`, `C_f`, and a bound `v` of the variance of `E_h - m_h` under
    `C_h exp (t (E_h - m_h))` between `0` and `ε_h`: if `P_h ≤ exp (κ_h + ε_h (E_h - m_h)) C_h`
    and `exp (κ_f - ε_f (E_f - m_f)) C_f ≤ P_f`, the comparison of the side `2N` at `y'` is at
    most the comparison of the side `N` at `y` plus `2 κ_h - κ_f + ε_h² v`. -/
theorem comparison_step_le_of_doubly_centred_relative_bounds_and_tiltVar {s : G → ℝ}
    (hs : Continuous s) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) (hQh0 : ∀ U V, 0 ≤ Qh U V)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {Eh : (Link4D Mh → G) → ℝ} {Ef : (Link4D Mf → G) → ℝ} (hEhc : Continuous Eh)
    (hEfc : Continuous Ef) {κh κf εh εf mh mf v : ℝ}
    (hmh : mh = (∫ V, coarseBoltzmann4D G Qh s y V * Eh V ∂(linkHaar4D G Mh)) /
      wilsonPartition4D G s y (boxHalf4D N))
    (hv : ∀ t ∈ Set.uIcc (0 : ℝ) εh,
      tiltVar G (coarseBoltzmann4D G Qh s y) (fun V ↦ Eh V - mh) t ≤ v)
    (hmf : mf = (∫ V, coarseBoltzmann4D G Qf s y V * Ef V ∂(linkHaar4D G Mf)) /
      wilsonPartition4D G s y (boxFull4D N))
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + εh * (Eh V - mh)) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (κf - εf * (Ef V - mf)) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N + (2 * κh - κf + εh ^ 2 * v) := by
  have hCQh : Continuous (coarseBoltzmann4D G Qh s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQh hs y
  have h1h : ∫ V, coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh) =
      wilsonPartition4D G s y (boxHalf4D N) :=
    wilsonPartition4D_soft_block_eq G hQh hQhn hs y
  have hZpos : 0 < wilsonPartition4D G s y (boxHalf4D N) :=
    wilsonPartition4D_pos G hs y (boxHalf4D N)
  have hlog := log_mean_exp_centred_le_of_tiltVar G hCQh hEhc
    (fun V ↦ coarseBoltzmann4D_nonneg hQh0 s y V) (by rw [h1h]; exact hZpos)
    (by rw [h1h]; exact hmh) εh hv
  rw [h1h] at hlog
  have hstep := comparison_step_le_of_doubly_centred_relative_bounds hs hy hy' N hKh hKhn hKf
    hKfn hQh hQhn hQf hQfn hQf0 hEhc hEfc hmf hup hlo
  have e : εh ^ 2 * v = 2 * (v * εh ^ 2 / 2) := by ring
  rw [e]
  linarith

/-- **The same through the range.** With `|E_h - m_h| ≤ c_h` in the place of the bound of the
    variance: the comparison of the side `2N` at `y'` is at most the comparison of the side `N`
    at `y` plus `2 κ_h - κ_f + ε_h² c_h²`. -/
theorem comparison_step_le_of_doubly_centred_relative_bounds_and_range {s : G → ℝ}
    (hs : Continuous s) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) (hQh0 : ∀ U V, 0 ≤ Qh U V)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {Eh : (Link4D Mh → G) → ℝ} {Ef : (Link4D Mf → G) → ℝ} (hEhc : Continuous Eh)
    (hEfc : Continuous Ef) {κh κf εh εf mh mf ch : ℝ}
    (hmh : mh = (∫ V, coarseBoltzmann4D G Qh s y V * Eh V ∂(linkHaar4D G Mh)) /
      wilsonPartition4D G s y (boxHalf4D N))
    (hch : ∀ V, |Eh V - mh| ≤ ch)
    (hmf : mf = (∫ V, coarseBoltzmann4D G Qf s y V * Ef V ∂(linkHaar4D G Mf)) /
      wilsonPartition4D G s y (boxFull4D N))
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + εh * (Eh V - mh)) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (κf - εf * (Ef V - mf)) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N + (2 * κh - κf + εh ^ 2 * ch ^ 2) := by
  have hCQh : Continuous (coarseBoltzmann4D G Qh s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQh hs y
  have h1h : ∫ V, coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh) =
      wilsonPartition4D G s y (boxHalf4D N) :=
    wilsonPartition4D_soft_block_eq G hQh hQhn hs y
  have hZpos : 0 < wilsonPartition4D G s y (boxHalf4D N) :=
    wilsonPartition4D_pos G hs y (boxHalf4D N)
  exact comparison_step_le_of_doubly_centred_relative_bounds_and_tiltVar hs hy hy' N hKh hKhn
    hKf hKfn hQh hQhn hQh0 hQf hQfn hQf0 hEhc hEfc hmh
    (fun t _ ↦ tiltVar_le_sq_of_abs_le G hCQh (hEhc.sub continuous_const)
      (fun V ↦ coarseBoltzmann4D_nonneg hQh0 s y V) (by rw [h1h]; exact hZpos) hch t)
    hmf hup hlo

/-! ## Part 4. The gap -/

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from the two bounds with both boxes read from their means, the second-order part
    through the variance along the tilt.** Let `(G, L)` be a compact connected simple Lie
    group, `M > 0` a base side, `a_UV > 0` a spacing and `Δ > 0` a shift. Suppose that for
    every coupling `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there are a
    colder coupling `β_c` of `[0, β_f - Δ]`, block kernels and further kernels as in
    `simple_gap_along_lastCold_and_tendsto_of_doubly_centred_variance_at_a_depth`, continuous
    energies `E_h`, `E_f` of the coarser boxes with the means `m_h`, `m_f` under `C_h`, `C_f`,
    and a bound `v` of the variance of `E_h - m_h` under `C_h exp (t (E_h - m_h))` between `0`
    and `ε_h`, with

    `P_h ≤ exp (κ_h + ε_h (E_h - m_h)) C_h`,   `exp (κ_f - ε_f (E_f - m_f)) C_f ≤ P_f`,

    `2 κ_h - κ_f + ε_h² v ≤ 131 / 6300`.

    Then cold boxes exist at unbounded couplings, the datum of the time-slice fields along the
    last cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`, and the last cold
    couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_doubly_centred_tiltVar_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero N], 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        ∃ (Mh Mf : Fin 4 → ℕ) (_ : ∀ μ, NeZero (Mh μ)) (_ : ∀ μ, NeZero (Mf μ))
          (Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ)
          (Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ)
          (Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ)
          (Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ)
          (Eh : (Link4D Mh → G) → ℝ) (Ef : (Link4D Mf → G) → ℝ)
          (κh κf εh εf mh mf v : ℝ),
          Continuous (Function.uncurry Kh) ∧
          (∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1) ∧
          Continuous (Function.uncurry Kf) ∧
          (∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1) ∧
          Continuous (Function.uncurry Qh) ∧
          (∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) ∧
          (∀ U V, 0 ≤ Qh U V) ∧
          Continuous (Function.uncurry Qf) ∧
          (∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) ∧
          (∀ U V, 0 ≤ Qf U V) ∧ Continuous Eh ∧ Continuous Ef ∧
          mh = (∫ V, coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V * Eh V
              ∂(linkHaar4D G Mh)) /
            wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxHalf4D N) ∧
          (∀ t ∈ Set.uIcc (0 : ℝ) εh,
            tiltVar G (coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c)
              (fun V ↦ Eh V - mh) t ≤ v) ∧
          mf = (∫ V, coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V * Ef V
              ∂(linkHaar4D G Mf)) /
            wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxFull4D N) ∧
          (∀ V, pushWeight Qh (coarseBoltzmann4D G Kh L.carrier.wilsonPlaq β_f) V ≤
            Real.exp (κh + εh * (Eh V - mh)) *
              coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V) ∧
          (∀ V, Real.exp (κf - εf * (Ef V - mf)) *
              coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V ≤
            pushWeight Qf (coarseBoltzmann4D G Kf L.carrier.wilsonPlaq β_f) V) ∧
          2 * κh - κf + εh ^ 2 * v ≤ 131 / 6300) :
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
    obtain ⟨β_c, h1, h2, Mh, Mf, iMh, iMf, Kh, Kf, Qh, Qf, Eh, Ef, κh, κf, εh, εf, mh, mf, v,
      hKh, hKhn, hKf, hKfn, hQh, hQhn, hQh0, hQf, hQfn, hQf0, hEhc, hEfc, hmh, hv, hmf, hup,
      hlo, hloss⟩ := hstep β_f N hN hβ
    refine ⟨β_c, h1, h2, ?_⟩
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    have hs : Continuous L.carrier.wilsonPlaq := by
      rw [hplaq]
      exact continuous_charPlaq G L.carrier.rep
    have hy' : 0 ≤ β_f := by linarith
    have h := comparison_step_le_of_doubly_centred_relative_bounds_and_tiltVar hs h1 hy' N
      hKh hKhn hKf hKfn hQh hQhn hQh0 hQf hQfn hQf0 hEhc hEfc hmh hv hmf hup hlo
    linarith
  have hunb := simple_unboundedCold_of_coarse_step_below L (b := 2) (by norm_num) hΔ hcoarse
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

/-- **The same through the range.** With a bound `|E_h - m_h| ≤ c_h` in the place of the bound
    of the variance, the budget is `2 κ_h - κ_f + ε_h² c_h² ≤ 131 / 6300`: two constants and
    the square of a range, with no exponential. -/
theorem simple_gap_along_lastCold_and_tendsto_of_doubly_centred_range_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero N], 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        ∃ (Mh Mf : Fin 4 → ℕ) (_ : ∀ μ, NeZero (Mh μ)) (_ : ∀ μ, NeZero (Mf μ))
          (Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ)
          (Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ)
          (Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ)
          (Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ)
          (Eh : (Link4D Mh → G) → ℝ) (Ef : (Link4D Mf → G) → ℝ)
          (κh κf εh εf mh mf ch : ℝ),
          Continuous (Function.uncurry Kh) ∧
          (∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1) ∧
          Continuous (Function.uncurry Kf) ∧
          (∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1) ∧
          Continuous (Function.uncurry Qh) ∧
          (∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) ∧
          (∀ U V, 0 ≤ Qh U V) ∧
          Continuous (Function.uncurry Qf) ∧
          (∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) ∧
          (∀ U V, 0 ≤ Qf U V) ∧ Continuous Eh ∧ Continuous Ef ∧
          mh = (∫ V, coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V * Eh V
              ∂(linkHaar4D G Mh)) /
            wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxHalf4D N) ∧
          (∀ V, |Eh V - mh| ≤ ch) ∧
          mf = (∫ V, coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V * Ef V
              ∂(linkHaar4D G Mf)) /
            wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxFull4D N) ∧
          (∀ V, pushWeight Qh (coarseBoltzmann4D G Kh L.carrier.wilsonPlaq β_f) V ≤
            Real.exp (κh + εh * (Eh V - mh)) *
              coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V) ∧
          (∀ V, Real.exp (κf - εf * (Ef V - mf)) *
              coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V ≤
            pushWeight Qf (coarseBoltzmann4D G Kf L.carrier.wilsonPlaq β_f) V) ∧
          2 * κh - κf + εh ^ 2 * ch ^ 2 ≤ 131 / 6300) :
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
    obtain ⟨β_c, h1, h2, Mh, Mf, iMh, iMf, Kh, Kf, Qh, Qf, Eh, Ef, κh, κf, εh, εf, mh, mf, ch,
      hKh, hKhn, hKf, hKfn, hQh, hQhn, hQh0, hQf, hQfn, hQf0, hEhc, hEfc, hmh, hch, hmf, hup,
      hlo, hloss⟩ := hstep β_f N hN hβ
    refine ⟨β_c, h1, h2, ?_⟩
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    have hs : Continuous L.carrier.wilsonPlaq := by
      rw [hplaq]
      exact continuous_charPlaq G L.carrier.rep
    have hy' : 0 ≤ β_f := by linarith
    have h := comparison_step_le_of_doubly_centred_relative_bounds_and_range hs h1 hy' N
      hKh hKhn hKf hKfn hQh hQhn hQh0 hQf hQfn hQf0 hEhc hEfc hmh hch hmf hup hlo
    linarith
  have hunb := simple_unboundedCold_of_coarse_step_below L (b := 2) (by norm_num) hΔ hcoarse
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

/-- **The three conclusions with the budget asked where the colder box is deep cold.** With
    the group, the base side, the spacing and the shift as before and `J` any function of the
    side, `K = 2 ^ J N · N`: suppose that for every coupling `β_f ≥ dobrushinColdCeiling d` and
    every side `N ≥ 32 · 13728` there is a coupling `β_c` of `[0, β_f - Δ]` such that, if the
    box of the side `2K` at `β_c` is at most `deepBar (J N + 1)`, there are block kernels from
    the boxes of the side `4K` to the boxes of the side `2K`, further kernels, energies, means
    and a bound `v` of the variance along the tilt as in
    `simple_gap_along_lastCold_and_tendsto_of_doubly_centred_tiltVar_at_a_depth`, with the two
    bounds and

    `2 κ_h - κ_f + ε_h² v ≤ 1 / 45 - deepBar (J N + 1)`.

    Then the three conclusions hold. -/
theorem simple_gap_along_lastCold_and_tendsto_of_doubly_centred_tiltVar_where_cold_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ) (J : ℕ → ℕ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero (2 * (2 ^ J N * N))], 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        (swapDefect4D G L.carrier.wilsonPlaq β_c (2 * (2 ^ J N * N)) ≤ deepBar (J N + 1) →
          ∃ (Mh Mf : Fin 4 → ℕ) (_ : ∀ μ, NeZero (Mh μ)) (_ : ∀ μ, NeZero (Mf μ))
            (Kh : (Link4D (boxHalf4D (2 * (2 * (2 ^ J N * N)))) → G) →
              (Link4D (boxHalf4D (2 * (2 ^ J N * N))) → G) → ℝ)
            (Kf : (Link4D (boxFull4D (2 * (2 * (2 ^ J N * N)))) → G) →
              (Link4D (boxFull4D (2 * (2 ^ J N * N))) → G) → ℝ)
            (Qh : (Link4D (boxHalf4D (2 * (2 ^ J N * N))) → G) → (Link4D Mh → G) → ℝ)
            (Qf : (Link4D (boxFull4D (2 * (2 ^ J N * N))) → G) → (Link4D Mf → G) → ℝ)
            (Eh : (Link4D Mh → G) → ℝ) (Ef : (Link4D Mf → G) → ℝ)
            (κh κf εh εf mh mf v : ℝ),
            Continuous (Function.uncurry Kh) ∧
            (∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D (2 * (2 ^ J N * N)))) = 1) ∧
            Continuous (Function.uncurry Kf) ∧
            (∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D (2 * (2 ^ J N * N)))) = 1) ∧
            Continuous (Function.uncurry Qh) ∧
            (∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) ∧
            (∀ U V, 0 ≤ Qh U V) ∧
            Continuous (Function.uncurry Qf) ∧
            (∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) ∧
            (∀ U V, 0 ≤ Qf U V) ∧ Continuous Eh ∧ Continuous Ef ∧
            mh = (∫ V, coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V * Eh V
                ∂(linkHaar4D G Mh)) /
              wilsonPartition4D G L.carrier.wilsonPlaq β_c
                (boxHalf4D (2 * (2 ^ J N * N))) ∧
            (∀ t ∈ Set.uIcc (0 : ℝ) εh,
              tiltVar G (coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c)
                (fun V ↦ Eh V - mh) t ≤ v) ∧
            mf = (∫ V, coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V * Ef V
                ∂(linkHaar4D G Mf)) /
              wilsonPartition4D G L.carrier.wilsonPlaq β_c
                (boxFull4D (2 * (2 ^ J N * N))) ∧
            (∀ V, pushWeight Qh (coarseBoltzmann4D G Kh L.carrier.wilsonPlaq β_f) V ≤
              Real.exp (κh + εh * (Eh V - mh)) *
                coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V) ∧
            (∀ V, Real.exp (κf - εf * (Ef V - mf)) *
                coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V ≤
              pushWeight Qf (coarseBoltzmann4D G Kf L.carrier.wilsonPlaq β_f) V) ∧
            2 * κh - κf + εh ^ 2 * v ≤ 1 / 45 - deepBar (J N + 1))) :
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
  obtain ⟨Mh, Mf, iMh, iMf, Kh, Kf, Qh, Qf, Eh, Ef, κh, κf, εh, εf, mh, mf, v,
    hKh, hKhn, hKf, hKfn, hQh, hQhn, hQh0, hQf, hQfn, hQf0, hEhc, hEfc, hmh, hv, hmf, hup,
    hlo, hloss⟩ := hT hcold
  have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
  have hs : Continuous L.carrier.wilsonPlaq := by
    rw [hplaq]
    exact continuous_charPlaq G L.carrier.rep
  have hy' : 0 ≤ β_f := by linarith
  have h := comparison_step_le_of_doubly_centred_relative_bounds_and_tiltVar hs h1 hy'
    (2 * (2 ^ J N * N)) hKh hKhn hKf hKfn hQh hQhn hQh0 hQf hQfn hQf0 hEhc hEfc hmh hv hmf
    hup hlo
  linarith

end Steps

end

end Aperanton.SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D
