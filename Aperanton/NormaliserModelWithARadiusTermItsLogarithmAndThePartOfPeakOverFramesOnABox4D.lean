/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SlopesOfThePartOfPeakInTheRadiusAndTheDialAndTheirCompositesOnABox4D

/-!
# The model of a normaliser with a radius term, its logarithm and the part of `peak`, over frames

Namespace
`Aperanton.NormaliserModelWithARadiusTermItsLogarithmAndThePartOfPeakOverFramesOnABox4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

A term `W` of a doubled complex chart (the radius of the paths at a moved frame) and a term
`Wl` (its logarithm), differentiable and bounded on a ball of a gauge `N`, with the real values
of `W` in `[1 / 2, 3]` (`RadiusPair`); the real functionals `reVal`, `reTaylor2`, `reDefect`,
`reRay` of the slices `frameSlice` (root 2175) and their Lipschitz constants on a box
(root 2184); the part of `peak` `radialCorrection 1` and its slopes (roots 2114, 2191).

## What it proves

1. `RadiusPair`, `slice_ball`, `RadiusPair.zero_le`, `RadiusPair.bound_nonneg`,
   `RadiusPair.slice_kit`, `RadiusPair.slice_kit_log`, `RadiusPair.rad_mem`,
   `RadiusPair.rad_smul_mem`.
2. `normModel` (the model of the logarithm of the normaliser at a frame, less its value at
   the centre and `2 a` times the linear part of the radius:
   `2 a T2 (radius) - 3 / 2 (log radius, centred) - a⁻¹ (part of peak, centred)`), `dialAt`,
   `bracketModel` (the model of the bracket of the normaliser in the dial with the linear
   part of the radius: `2 a defect (radius) - 3 / 2 ray (log radius) - a⁻¹ (dial of the part
   of peak, centred)`).
3. THE POTENTIAL: `RadiusPair.lipOnBox_normModel_frame_sub` (the change between two frames is
   Lipschitz on the box), `RadiusPair.abs_normModel_frame_sub_le` (its supremum),
   `RadiusPair.lipOnBox_normModel_frame_add_sub_two` (the second difference over three frames
   is Lipschitz on the box).
4. THE DILATION DEFECT: `dial_const_le`, `dial_frame_const_le`, `dial_second_const_le`,
   `dialConst`, `dialFrameConst`, `dialSecondConst`, `RadiusPair.lipOnBox_bracketModel`
   (`(μ - 1)` times a constant), `RadiusPair.lipOnBox_bracketModel_frame_sub` (`(μ - 1)`
   times a constant of the first order in the move),
   `RadiusPair.abs_bracketModel_frame_add_sub_two_le` (`(μ - 1)` times a constant of the
   second order in the moves).

## The fields it works towards

The local terms `u±`, `u2` and `g`, `δ±`, `φ₂` of `LocalStepData` (root 2164) for the
normalisers of the active coarse links of SU(2). Through root 2164 the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

Every `D`, every gauge `N` of the complex chart `Fin D → ℂ` that is homogeneous, nonnegative
and subadditive, every pair of terms with `RadiusPair`; sharpness `a ≥ 1`, dial `1 ≤ μ ≤ μ₀`.
-/

set_option autoImplicit false

namespace Aperanton.NormaliserModelWithARadiusTermItsLogarithmAndThePartOfPeakOverFramesOnABox4D

noncomputable section

open Set
open Aperanton.InteractingCurvatureOfTheWilsonBlockAtTwoLoops4D (radialCorrection stepSize)
open Aperanton.NormaliserOfSU2InTheDial4D
open Aperanton.DilationDefectOfADifferentiableTermOnAComplexChartAndItsChangeAlongALine4D
open Aperanton.DilationDefectOnAGaugeBallOfAComplexChartOfATermWithADialAndOfATermWithNone4D
open Aperanton.RadiusOfThePathsAndTheNormaliserOfSU2OnTheChart4D
open Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D
open Aperanton.TermsOnADoubledChartAndTheirDifferencesOverFramesByCauchyEstimates4D
open Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.RealBoundsOfATermOfTheDoubledChartOverTwoAndThreeFrames4D
open Aperanton.LinkActionOfTheKernelAtAMovedFrameAsATermOfTheDoubledChart4D
open Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D
open Aperanton.LipschitzOnABoxOfTheRealFunctionalsOfATermAndOfADoubledTermOverFrames4D
open Aperanton.SlopesOfThePartOfPeakInTheRadiusAndTheDialAndTheirCompositesOnABox4D

variable {D : ℕ}

/-! ## Section 1. A radius term and its logarithm on a gauge ball of the doubled chart -/

/-- **The data of a radius term and of its logarithm.** A gauge `N` of the complex chart that
    is homogeneous, nonnegative, subadditive and at most `cN r'` at the real vectors of the box
    of the radius `r'`; two terms `W`, `Wl` of the doubled chart, differentiable and bounded by
    `M`, `Ml` where the gauges of the two entries sum to at most `r₀`; the real values of `W`
    at real entries lie in `[1 / 2, 3]`. -/
structure RadiusPair (N : (Fin D → ℂ) → ℝ) (cN r₀ M Ml : ℝ)
    (W Wl : (Fin D → ℂ) × (Fin D → ℂ) → ℂ) : Prop where
  smul : ∀ (z : ℂ) (y : Fin D → ℂ), N (z • y) = ‖z‖ * N y
  nonneg : ∀ y : Fin D → ℂ, 0 ≤ N y
  add_le : ∀ y y' : Fin D → ℂ, N (y + y') ≤ N y + N y'
  cN_nonneg : 0 ≤ cN
  box : ∀ (r' : ℝ) (x : Fin D → ℝ), 0 ≤ r' → (∀ j, |x j| ≤ r') →
    N (fun i ↦ (x i : ℂ)) ≤ cN * r'
  diff : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W (D', w)
  bound : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W (D', w)‖ ≤ M
  diffl : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ Wl (D', w)
  boundl : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖Wl (D', w)‖ ≤ Ml
  range : ∀ d y : Fin D → ℝ, N (fun i ↦ (d i : ℂ)) + N (fun i ↦ (y i : ℂ)) ≤ r₀ →
    reVal (frameSlice W d) y ∈ Set.Icc (1 / 2 : ℝ) 3

variable {N : (Fin D → ℂ) → ℝ} {cN r₀ M Ml : ℝ} {W Wl : (Fin D → ℂ) × (Fin D → ℂ) → ℂ}

/-- The slice at a real move of the gauge at most `r₀ / 4` of a term of the doubled chart is a
    term on the gauge ball of the radius `r₀ / 2`. -/
theorem slice_ball (hN0 : ∀ y : Fin D → ℂ, 0 ≤ N y)
    {W₂ : (Fin D → ℂ) × (Fin D → ℂ) → ℂ} {M' a' : ℝ}
    (hW : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → DifferentiableAt ℂ W₂ (D', w))
    (hM : ∀ D' w : Fin D → ℂ, N D' + N w ≤ r₀ → ‖W₂ (D', w)‖ ≤ M') (ha4 : 4 * a' ≤ r₀)
    (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a') :
    (∀ y : Fin D → ℂ, N y ≤ r₀ / 2 → DifferentiableAt ℂ (frameSlice W₂ d) y) ∧
      ∀ y : Fin D → ℂ, N y ≤ r₀ / 2 → ‖frameSlice W₂ d y‖ ≤ M' := by
  have h0 := hN0 (fun i ↦ (d i : ℂ))
  have hsum : ∀ y : Fin D → ℂ, N y ≤ r₀ / 2 → N (fun i ↦ (d i : ℂ)) + N y ≤ r₀ :=
    fun y hy ↦ by linarith
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ hM _ _ (hsum y hy)⟩
  have h1 : DifferentiableAt ℂ
      (fun w : Fin D → ℂ ↦ (((fun i ↦ (d i : ℂ)), w) : (Fin D → ℂ) × (Fin D → ℂ))) y :=
    (differentiableAt_const _).prodMk differentiableAt_id
  exact (hW _ _ (hsum y hy)).comp y h1

theorem RadiusPair.zero_le (h : RadiusPair N cN r₀ M Ml W Wl) {a' : ℝ} (ha' : 0 ≤ a') :
    N (fun i ↦ (((0 : Fin D → ℝ) i : ℝ) : ℂ)) ≤ a' := by
  rw [ofReal_zero_chart, gauge_zero h.smul]
  exact ha'

theorem RadiusPair.bound_nonneg (h : RadiusPair N cN r₀ M Ml W Wl) (hr₀ : 0 ≤ r₀) : 0 ≤ M :=
  bound_nonneg_of_doubled h.smul h.bound hr₀

theorem RadiusPair.boundl_nonneg (h : RadiusPair N cN r₀ M Ml W Wl) (hr₀ : 0 ≤ r₀) :
    0 ≤ Ml :=
  bound_nonneg_of_doubled h.smul h.boundl hr₀

theorem RadiusPair.slice_kit (h : RadiusPair N cN r₀ M Ml W Wl) {a' : ℝ} (ha4 : 4 * a' ≤ r₀)
    (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a') :
    (∀ y : Fin D → ℂ, N y ≤ r₀ / 2 → DifferentiableAt ℂ (frameSlice W d) y) ∧
      ∀ y : Fin D → ℂ, N y ≤ r₀ / 2 → ‖frameSlice W d y‖ ≤ M :=
  slice_ball h.nonneg h.diff h.bound ha4 d hd

theorem RadiusPair.slice_kit_log (h : RadiusPair N cN r₀ M Ml W Wl) {a' : ℝ}
    (ha4 : 4 * a' ≤ r₀) (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a') :
    (∀ y : Fin D → ℂ, N y ≤ r₀ / 2 → DifferentiableAt ℂ (frameSlice Wl d) y) ∧
      ∀ y : Fin D → ℂ, N y ≤ r₀ / 2 → ‖frameSlice Wl d y‖ ≤ Ml :=
  slice_ball h.nonneg h.diffl h.boundl ha4 d hd

/-- The radius at a frame lies in `[1 / 2, 3]` on the box. -/
theorem RadiusPair.rad_mem (h : RadiusPair N cN r₀ M Ml W Wl) {a' r : ℝ} (ha4 : 4 * a' ≤ r₀)
    (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a') (hr0 : 0 ≤ r) (h1 : cN * r ≤ r₀ / 2)
    (y : Fin D → ℝ) (hy : ∀ j, |y j| ≤ r) :
    reVal (frameSlice W d) y ∈ Set.Icc (1 / 2 : ℝ) 3 := by
  have h0 := h.nonneg (fun i ↦ (d i : ℂ))
  have hb := h.box r y hr0 hy
  exact h.range d y (by linarith)

/-- The radius at a frame at the dilated chart vector lies in `[1 / 2, 3]` on the box. -/
theorem RadiusPair.rad_smul_mem (h : RadiusPair N cN r₀ M Ml W Wl) {a' μ μ₀ r : ℝ}
    (ha4 : 4 * a' ≤ r₀) (d : Fin D → ℝ) (hd : N (fun i ↦ (d i : ℂ)) ≤ a') (hr0 : 0 ≤ r)
    (hμ0 : 0 ≤ μ) (hμ₀ : μ ≤ μ₀) (h1 : cN * (μ₀ * r) ≤ r₀ / 2) (y : Fin D → ℝ)
    (hy : ∀ j, |y j| ≤ r) :
    reVal (frameSlice W d) y + reRay (frameSlice W d) μ y ∈ Set.Icc (1 / 2 : ℝ) 3 := by
  have e : reVal (frameSlice W d) y + reRay (frameSlice W d) μ y =
      reVal (frameSlice W d) (μ • y) := by
    rw [reRay_eq]
    ring
  rw [e]
  refine h.rad_mem ha4 d hd (mul_nonneg (hμ0.trans hμ₀) hr0) h1 (μ • y) (fun j ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hμ0]
  exact mul_le_mul hμ₀ (hy j) (abs_nonneg _) (hμ0.trans hμ₀)

/-! ## Section 2. The two models -/

/-- The model of the logarithm of the normaliser at the frame `d`, less its value at the centre
    of the chart and `2 a` times the linear part of the radius. -/
def normModel (W Wl : (Fin D → ℂ) × (Fin D → ℂ) → ℂ) (a : ℝ) (d y : Fin D → ℝ) : ℝ :=
  2 * a * reTaylor2 (frameSlice W d) y -
    3 / 2 * (reVal (frameSlice Wl d) y - reVal (frameSlice Wl d) 0) -
    a⁻¹ * (radialCorrection 1 (stepSize a, reVal (frameSlice W d) y) -
      radialCorrection 1 (stepSize a, reVal (frameSlice W d) 0))

/-- The dial of the part of `peak` at the frame `d`, in the two slopes. -/
def dialAt (W : (Fin D → ℂ) × (Fin D → ℂ) → ℂ) (a μ : ℝ) (d y : Fin D → ℝ) : ℝ :=
  reRay (frameSlice W d) μ y *
      rcSlope (stepSize a, reVal (frameSlice W d) y + reRay (frameSlice W d) μ y,
        reVal (frameSlice W d) y) -
    (μ⁻¹ - 1) * dialSlope (μ⁻¹, stepSize a, reVal (frameSlice W d) y)

/-- The model of the bracket of the normaliser in the dial at the frame `d`, with the linear
    part of the radius. -/
def bracketModel (W Wl : (Fin D → ℂ) × (Fin D → ℂ) → ℂ) (a μ : ℝ) (d y : Fin D → ℝ) : ℝ :=
  2 * a * reDefect (frameSlice W d) μ y - 3 / 2 * reRay (frameSlice Wl d) μ y -
    a⁻¹ * (dialAt W a μ d y - dialAt W a μ d 0)

/-! ## Section 3. The potential: the model over two and three frames -/

/-- **THE CHANGE OF THE MODEL OF THE NORMALISER BETWEEN TWO FRAMES IS LIPSCHITZ ON THE BOX.** -/
theorem RadiusPair.lipOnBox_normModel_frame_sub (h : RadiusPair N cN r₀ M Ml W Wl)
    {a am R r : ℝ} (ha : 1 ≤ a) (ham : 0 < am) (ham4 : 4 * am ≤ r₀) (d : Fin D → ℝ)
    (hd : N (fun i ↦ (d i : ℂ)) ≤ am) (hr : 0 < r) (hR : 2 ≤ R)
    (hRr : R * (5 * (cN * r)) ≤ r₀ / 2) :
    LipOnBox D r (fun y ↦ normModel W Wl a d y - normModel W Wl a 0 y)
      (2 * a * (2 * (4 * M * am / r₀) / R ^ 2 / (2 * r)) +
        3 / 2 * (4 * Ml * am / r₀ / (2 * r)) +
        a⁻¹ * (peakLip * (4 * M * am / r₀ / (2 * r)) +
          peakMix * (2 * (4 * M * am / r₀) * (M / (2 * r))))) := by
  have hcr : 0 ≤ cN * r := mul_nonneg h.cN_nonneg hr.le
  have h5 : 5 * (cN * r) ≤ r₀ / 2 :=
    (le_mul_of_one_le_left (mul_nonneg (by norm_num) hcr) (by linarith)).trans hRr
  have h1 : cN * r ≤ r₀ / 2 := by linarith
  have ha0 : 0 < a := by linarith
  have ht0 := stepSize_nonneg a
  have ht1 := stepSize_le_one ha
  have hz := h.zero_le ham.le
  obtain ⟨hF0, hM0⟩ := h.slice_kit ham4 0 hz
  have hbx : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → ∀ j, |x j| ≤ r :=
    fun x hx j ↦ abs_le.mpr (hx j)
  have hpd : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      reVal (frameSlice W d) x ∈ Set.Icc (1 / 2 : ℝ) 3 :=
    fun x hx ↦ h.rad_mem ham4 d hd hr.le h1 x (hbx x hx)
  have hp0 : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      reVal (frameSlice W 0) x ∈ Set.Icc (1 / 2 : ℝ) 3 :=
    fun x hx ↦ h.rad_mem ham4 0 hz hr.le h1 x (hbx x hx)
  have hL0 : LipOnBox D r (reVal (frameSlice W 0)) (M / (2 * r)) :=
    lipOnBox_reVal h.smul h.nonneg h.add_le h.cN_nonneg h.box hF0 hM0 hr h5
  have hΛ := lipOnBox_reVal_frame_sub h.smul h.nonneg h.add_le h.cN_nonneg h.box h.diff
    h.bound ham ham4 d hd hr h5
  have hS : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |reVal (frameSlice W d) x - reVal (frameSlice W 0) x| ≤ 4 * M * am / r₀ :=
    fun x hx ↦ abs_reVal_frame_sub_le_on_box h.smul h.nonneg h.add_le h.box h.diff h.bound
      ham ham4 d hd hr.le h1 x (hbx x hx)
  have hP := lipOnBox_radialCorrection_sub ht0 ht1 hpd hp0 hL0 hΛ hS
  have hT := lipOnBox_reTaylor2_frame_sub h.smul h.nonneg h.add_le h.cN_nonneg h.box h.diff
    h.bound ham ham4 d hd hr hR hRr
  have hG := lipOnBox_reVal_frame_sub h.smul h.nonneg h.add_le h.cN_nonneg h.box h.diffl
    h.boundl ham ham4 d hd hr h5
  have hsum := LipOnBox.add
    (LipOnBox.sub (LipOnBox.sub (LipOnBox.const_mul hT (2 * a))
      (LipOnBox.const_mul hG (3 / 2))) (LipOnBox.const_mul hP a⁻¹))
    (lipOnBox_const (D := D) (r := r)
      (3 / 2 * (reVal (frameSlice Wl d) 0 - reVal (frameSlice Wl 0) 0) +
        a⁻¹ * (radialCorrection 1 (stepSize a, reVal (frameSlice W d) 0) -
          radialCorrection 1 (stepSize a, reVal (frameSlice W 0) 0))))
  refine (LipOnBox.congr_on_box hsum (fun y _ ↦ ?_)).mono (le_of_eq ?_)
  · simp only [normModel]
    ring
  · rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * a),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos (inv_pos.mpr ha0)]
    ring

/-- **The supremum of the change of the model of the normaliser between two frames.** -/
theorem RadiusPair.abs_normModel_frame_sub_le (h : RadiusPair N cN r₀ M Ml W Wl)
    {a am ρ r : ℝ} (ha : 1 ≤ a) (ham : 0 < am) (ham4 : 4 * am ≤ r₀) (d : Fin D → ℝ)
    (hd : N (fun i ↦ (d i : ℂ)) ≤ am) (hr0 : 0 ≤ r) (hρ : 2 ≤ ρ)
    (hρr : ρ * (cN * r) ≤ r₀ / 2) (y : Fin D → ℝ) (hy : ∀ j, |y j| ≤ r) :
    |normModel W Wl a d y - normModel W Wl a 0 y| ≤
      2 * a * (2 * (4 * M * am / r₀) / ρ ^ 2) + 3 / 2 * (2 * (4 * Ml * am / r₀)) +
        a⁻¹ * (2 * (peakLip * (4 * M * am / r₀))) := by
  have hcr : 0 ≤ cN * r := mul_nonneg h.cN_nonneg hr0
  have h1 : cN * r ≤ r₀ / 2 := (le_mul_of_one_le_left hcr (by linarith)).trans hρr
  have ha0 : 0 < a := by linarith
  have ht0 := stepSize_nonneg a
  have ht1 := stepSize_le_one ha
  have hz := h.zero_le ham.le
  have hy0 : ∀ j, |(0 : Fin D → ℝ) j| ≤ r := fun j ↦ by
    rw [Pi.zero_apply, abs_zero]
    exact hr0
  have t1 := abs_reTaylor2_frame_sub_le_on_box h.smul h.nonneg h.add_le h.box h.diff h.bound
    ham ham4 d hd hr0 hρ hρr y hy
  have t2 := abs_reVal_frame_sub_le_on_box h.smul h.nonneg h.add_le h.box h.diffl h.boundl
    ham ham4 d hd hr0 h1 y hy
  have t2' := abs_reVal_frame_sub_le_on_box h.smul h.nonneg h.add_le h.box h.diffl h.boundl
    ham ham4 d hd hr0 h1 0 hy0
  have s1 := abs_reVal_frame_sub_le_on_box h.smul h.nonneg h.add_le h.box h.diff h.bound
    ham ham4 d hd hr0 h1 y hy
  have s1' := abs_reVal_frame_sub_le_on_box h.smul h.nonneg h.add_le h.box h.diff h.bound
    ham ham4 d hd hr0 h1 0 hy0
  have t3 := abs_radialCorrection_sub_le_of_abs ht0 ht1 (h.rad_mem ham4 d hd hr0 h1 y hy)
    (h.rad_mem ham4 0 hz hr0 h1 y hy) s1
  have t3' := abs_radialCorrection_sub_le_of_abs ht0 ht1 (h.rad_mem ham4 d hd hr0 h1 0 hy0)
    (h.rad_mem ham4 0 hz hr0 h1 0 hy0) s1'
  have e : normModel W Wl a d y - normModel W Wl a 0 y =
      2 * a * (reTaylor2 (frameSlice W d) y - reTaylor2 (frameSlice W 0) y) -
        3 / 2 * ((reVal (frameSlice Wl d) y - reVal (frameSlice Wl 0) y) -
          (reVal (frameSlice Wl d) 0 - reVal (frameSlice Wl 0) 0)) -
        a⁻¹ * ((radialCorrection 1 (stepSize a, reVal (frameSlice W d) y) -
            radialCorrection 1 (stepSize a, reVal (frameSlice W 0) y)) -
          (radialCorrection 1 (stepSize a, reVal (frameSlice W d) 0) -
            radialCorrection 1 (stepSize a, reVal (frameSlice W 0) 0))) := by
    simp only [normModel]
    ring
  rw [e]
  have p1 : |2 * a * (reTaylor2 (frameSlice W d) y - reTaylor2 (frameSlice W 0) y)| ≤
      2 * a * (2 * (4 * M * am / r₀) / ρ ^ 2) := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * a)]
    exact mul_le_mul_of_nonneg_left t1 (by linarith)
  have p2 : |3 / 2 * ((reVal (frameSlice Wl d) y - reVal (frameSlice Wl 0) y) -
      (reVal (frameSlice Wl d) 0 - reVal (frameSlice Wl 0) 0))| ≤
      3 / 2 * (2 * (4 * Ml * am / r₀)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (by norm_num)
  have p3 : |a⁻¹ * ((radialCorrection 1 (stepSize a, reVal (frameSlice W d) y) -
        radialCorrection 1 (stepSize a, reVal (frameSlice W 0) y)) -
      (radialCorrection 1 (stepSize a, reVal (frameSlice W d) 0) -
        radialCorrection 1 (stepSize a, reVal (frameSlice W 0) 0)))| ≤
      a⁻¹ * (2 * (peakLip * (4 * M * am / r₀))) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr ha0)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith))
      (inv_pos.mpr ha0).le
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add p1 p2)) p3)

/-- **THE SECOND DIFFERENCE OVER THREE FRAMES OF THE MODEL OF THE NORMALISER IS LIPSCHITZ ON
    THE BOX.** -/
theorem RadiusPair.lipOnBox_normModel_frame_add_sub_two (h : RadiusPair N cN r₀ M Ml W Wl)
    {a am a₂ R r : ℝ} (ha : 1 ≤ a) (ham : 0 < am) (ham8 : 8 * am ≤ r₀) (ha₂ : 0 < a₂)
    (ha₂4 : 4 * a₂ ≤ r₀) (dp dm : Fin D → ℝ) (hdp : N (fun i ↦ (dp i : ℂ)) ≤ am)
    (hdm : N (fun i ↦ (dm i : ℂ)) ≤ am)
    (hsum : N (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) (hr : 0 < r) (hR : 2 ≤ R)
    (hRr : R * (5 * (cN * r)) ≤ r₀ / 2) :
    LipOnBox D r
      (fun y ↦ normModel W Wl a dp y + normModel W Wl a dm y - 2 * normModel W Wl a 0 y)
      (2 * a * (2 * (4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2) / R ^ 2 / (2 * r)) +
        3 / 2 * ((4 * Ml * a₂ / r₀ + 64 * Ml * am ^ 2 / r₀ ^ 2) / (2 * r)) +
        a⁻¹ * ((4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2) / (2 * r) * slopeSup +
          (4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2) *
            (slopeLip * (M / (2 * r) + M / (2 * r))) +
          (4 * M * am / r₀ / (2 * r) * (slopeLip * (2 * (4 * M * am / r₀))) +
            4 * M * am / r₀ * (slopeLip * (2 * (4 * M * am / r₀ / (2 * r))) +
              slopeMix * (2 * (2 * (4 * M * am / r₀)) * (M / (2 * r) + M / (2 * r))))))) := by
  have hcr : 0 ≤ cN * r := mul_nonneg h.cN_nonneg hr.le
  have h5 : 5 * (cN * r) ≤ r₀ / 2 :=
    (le_mul_of_one_le_left (mul_nonneg (by norm_num) hcr) (by linarith)).trans hRr
  have h1 : cN * r ≤ r₀ / 2 := by linarith
  have ham4 : 4 * am ≤ r₀ := by linarith
  have ha0 : 0 < a := by linarith
  have ht0 := stepSize_nonneg a
  have ht1 := stepSize_le_one ha
  have hz := h.zero_le ham.le
  obtain ⟨hF0, hM0⟩ := h.slice_kit ham4 0 hz
  obtain ⟨hFp, hMp⟩ := h.slice_kit ham4 dp hdp
  have hbx : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → ∀ j, |x j| ≤ r :=
    fun x hx j ↦ abs_le.mpr (hx j)
  have hpp : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      reVal (frameSlice W dp) x ∈ Set.Icc (1 / 2 : ℝ) 3 :=
    fun x hx ↦ h.rad_mem ham4 dp hdp hr.le h1 x (hbx x hx)
  have hpm : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      reVal (frameSlice W dm) x ∈ Set.Icc (1 / 2 : ℝ) 3 :=
    fun x hx ↦ h.rad_mem ham4 dm hdm hr.le h1 x (hbx x hx)
  have hp0 : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      reVal (frameSlice W 0) x ∈ Set.Icc (1 / 2 : ℝ) 3 :=
    fun x hx ↦ h.rad_mem ham4 0 hz hr.le h1 x (hbx x hx)
  have hL0 : LipOnBox D r (reVal (frameSlice W 0)) (M / (2 * r)) :=
    lipOnBox_reVal h.smul h.nonneg h.add_le h.cN_nonneg h.box hF0 hM0 hr h5
  have hLp : LipOnBox D r (reVal (frameSlice W dp)) (M / (2 * r)) :=
    lipOnBox_reVal h.smul h.nonneg h.add_le h.cN_nonneg h.box hFp hMp hr h5
  have hΛp := lipOnBox_reVal_frame_sub h.smul h.nonneg h.add_le h.cN_nonneg h.box h.diff
    h.bound ham ham4 dp hdp hr h5
  have hΛm := lipOnBox_reVal_frame_sub h.smul h.nonneg h.add_le h.cN_nonneg h.box h.diff
    h.bound ham ham4 dm hdm hr h5
  have hSp : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |reVal (frameSlice W dp) x - reVal (frameSlice W 0) x| ≤ 4 * M * am / r₀ :=
    fun x hx ↦ abs_reVal_frame_sub_le_on_box h.smul h.nonneg h.add_le h.box h.diff h.bound
      ham ham4 dp hdp hr.le h1 x (hbx x hx)
  have hSm : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |reVal (frameSlice W dm) x - reVal (frameSlice W 0) x| ≤ 4 * M * am / r₀ :=
    fun x hx ↦ abs_reVal_frame_sub_le_on_box h.smul h.nonneg h.add_le h.box h.diff h.bound
      ham ham4 dm hdm hr.le h1 x (hbx x hx)
  have hΛ₂ := lipOnBox_reVal_frame_add_sub_two h.smul h.nonneg h.add_le h.cN_nonneg h.box
    h.diff h.bound ham ham8 ha₂ ha₂4 dp dm hdp hdm hsum hr h5
  have hS₂ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |reVal (frameSlice W dp) x + reVal (frameSlice W dm) x -
        2 * reVal (frameSlice W 0) x| ≤ 4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2 :=
    fun x hx ↦ abs_reVal_frame_add_sub_two_le_on_box h.smul h.nonneg h.add_le h.box h.diff
      h.bound ham ham8 ha₂ ha₂4 dp dm hdp hdm hsum hr.le h1 x (hbx x hx)
  have hP := lipOnBox_radialCorrection_add_sub_two ht0 ht1 hpp hpm hp0 hLp hL0 hΛp hΛm hSp hSm
    hΛ₂ hS₂
  have hT := lipOnBox_reTaylor2_frame_add_sub_two h.smul h.nonneg h.add_le h.cN_nonneg h.box
    h.diff h.bound ham ham8 ha₂ ha₂4 dp dm hdp hdm hsum hr hR hRr
  have hG := lipOnBox_reVal_frame_add_sub_two h.smul h.nonneg h.add_le h.cN_nonneg h.box
    h.diffl h.boundl ham ham8 ha₂ ha₂4 dp dm hdp hdm hsum hr h5
  have hall := LipOnBox.add
    (LipOnBox.sub (LipOnBox.sub (LipOnBox.const_mul hT (2 * a))
      (LipOnBox.const_mul hG (3 / 2))) (LipOnBox.const_mul hP a⁻¹))
    (lipOnBox_const (D := D) (r := r)
      (3 / 2 * (reVal (frameSlice Wl dp) 0 + reVal (frameSlice Wl dm) 0 -
          2 * reVal (frameSlice Wl 0) 0) +
        a⁻¹ * (radialCorrection 1 (stepSize a, reVal (frameSlice W dp) 0) +
          radialCorrection 1 (stepSize a, reVal (frameSlice W dm) 0) -
          2 * radialCorrection 1 (stepSize a, reVal (frameSlice W 0) 0))))
  refine (LipOnBox.congr_on_box hall (fun y _ ↦ ?_)).mono (le_of_eq ?_)
  · simp only [normModel]
    ring
  · rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * a),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos (inv_pos.mpr ha0)]
    ring

/-! ## Section 4. Three inequalities of constants, and the constants of the dial -/

/-- The constant of the dial at one frame is at most `x` times its form with `x₀`. -/
theorem dial_const_le {x x₀ n l s Lr c₀ c₁ d₁ : ℝ} (hx : 0 ≤ x) (hx₀ : x ≤ x₀) (hn : n ≤ x)
    (hl : 0 ≤ l) (hs : 0 ≤ s) (hLr : 0 ≤ Lr) (hc₁ : 0 ≤ c₁) (hd₁ : 0 ≤ d₁) :
    x * l * c₀ + x * s * (c₁ * ((Lr + x * l) + Lr)) + n * (d₁ * (Lr + 0)) ≤
      x * (l * c₀ + s * (c₁ * ((Lr + x₀ * l) + Lr)) + d₁ * Lr) := by
  have h1 : x * l ≤ x₀ * l := mul_le_mul_of_nonneg_right hx₀ hl
  have h2 : x * s * (c₁ * ((Lr + x * l) + Lr)) ≤ x * s * (c₁ * ((Lr + x₀ * l) + Lr)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hc₁) (mul_nonneg hx hs)
  have h3 : n * (d₁ * (Lr + 0)) ≤ x * (d₁ * Lr) := by
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right hn (mul_nonneg hd₁ hLr)
  calc x * l * c₀ + x * s * (c₁ * ((Lr + x * l) + Lr)) + n * (d₁ * (Lr + 0))
      ≤ x * l * c₀ + x * s * (c₁ * ((Lr + x₀ * l) + Lr)) + x * (d₁ * Lr) :=
        add_le_add (add_le_add le_rfl h2) h3
    _ = x * (l * c₀ + s * (c₁ * ((Lr + x₀ * l) + Lr)) + d₁ * Lr) := by ring

/-- The constant of the change of the dial between two frames is at most `x` times its form
    with `x₀`. -/
theorem dial_frame_const_le {x x₀ n l s ld sd Lr b lr c₀ c₁ c₂ d₁ d₂ : ℝ} (hx : 0 ≤ x)
    (hx₀ : x ≤ x₀) (hn : n ≤ x) (hl : 0 ≤ l) (hs : 0 ≤ s) (hld : 0 ≤ ld) (hsd : 0 ≤ sd)
    (hLr : 0 ≤ Lr) (hb : 0 ≤ b) (hlr : 0 ≤ lr) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hd₁ : 0 ≤ d₁)
    (hd₂ : 0 ≤ d₂) :
    x * ld * c₀ + x * sd * (c₁ * ((Lr + x * l) + Lr)) +
        (x * l * (c₁ * ((b + x * sd) + b)) +
          x * s * (c₁ * ((lr + x * ld) + lr) +
            c₂ * (2 * ((b + x * sd) + b) * ((Lr + x * l) + Lr)))) +
        n * (d₁ * (lr + 0) + d₂ * (2 * (b + 0) * (Lr + 0))) ≤
      x * (ld * c₀ + sd * (c₁ * ((Lr + x₀ * l) + Lr)) +
        (l * (c₁ * ((b + x₀ * sd) + b)) +
          s * (c₁ * ((lr + x₀ * ld) + lr) +
            c₂ * (2 * ((b + x₀ * sd) + b) * ((Lr + x₀ * l) + Lr)))) +
        (d₁ * lr + d₂ * (2 * b * Lr))) := by
  have hx₀0 : 0 ≤ x₀ := hx.trans hx₀
  have hP : x * l ≤ x₀ * l := mul_le_mul_of_nonneg_right hx₀ hl
  have hQ : x * sd ≤ x₀ * sd := mul_le_mul_of_nonneg_right hx₀ hsd
  have hT : x * ld ≤ x₀ * ld := mul_le_mul_of_nonneg_right hx₀ hld
  have hP0 : 0 ≤ x * l := mul_nonneg hx hl
  have hQ0 : 0 ≤ x₀ * sd := mul_nonneg hx₀0 hsd
  have k1 : x * sd * (c₁ * ((Lr + x * l) + Lr)) ≤ x * sd * (c₁ * ((Lr + x₀ * l) + Lr)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hc₁)
      (mul_nonneg hx hsd)
  have k2 : x * l * (c₁ * ((b + x * sd) + b)) ≤ x * l * (c₁ * ((b + x₀ * sd) + b)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hc₁) hP0
  have k3a : 2 * ((b + x * sd) + b) * ((Lr + x * l) + Lr) ≤
      2 * ((b + x₀ * sd) + b) * ((Lr + x₀ * l) + Lr) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have k3 : x * s * (c₁ * ((lr + x * ld) + lr) +
        c₂ * (2 * ((b + x * sd) + b) * ((Lr + x * l) + Lr))) ≤
      x * s * (c₁ * ((lr + x₀ * ld) + lr) +
        c₂ * (2 * ((b + x₀ * sd) + b) * ((Lr + x₀ * l) + Lr))) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (by linarith) hc₁)
        (mul_le_mul_of_nonneg_left k3a hc₂)) (mul_nonneg hx hs)
  have k4 : n * (d₁ * (lr + 0) + d₂ * (2 * (b + 0) * (Lr + 0))) ≤
      x * (d₁ * lr + d₂ * (2 * b * Lr)) := by
    rw [add_zero, add_zero, add_zero]
    exact mul_le_mul_of_nonneg_right hn
      (add_nonneg (mul_nonneg hd₁ hlr)
        (mul_nonneg hd₂ (mul_nonneg (mul_nonneg (by norm_num) hb) hLr)))
  calc x * ld * c₀ + x * sd * (c₁ * ((Lr + x * l) + Lr)) +
        (x * l * (c₁ * ((b + x * sd) + b)) +
          x * s * (c₁ * ((lr + x * ld) + lr) +
            c₂ * (2 * ((b + x * sd) + b) * ((Lr + x * l) + Lr)))) +
        n * (d₁ * (lr + 0) + d₂ * (2 * (b + 0) * (Lr + 0)))
      ≤ x * ld * c₀ + x * sd * (c₁ * ((Lr + x₀ * l) + Lr)) +
        (x * l * (c₁ * ((b + x₀ * sd) + b)) +
          x * s * (c₁ * ((lr + x₀ * ld) + lr) +
            c₂ * (2 * ((b + x₀ * sd) + b) * ((Lr + x₀ * l) + Lr)))) +
        x * (d₁ * lr + d₂ * (2 * b * Lr)) :=
        add_le_add (add_le_add (add_le_add le_rfl k1) (add_le_add k2 k3)) k4
    _ = x * (ld * c₀ + sd * (c₁ * ((Lr + x₀ * l) + Lr)) +
        (l * (c₁ * ((b + x₀ * sd) + b)) +
          s * (c₁ * ((lr + x₀ * ld) + lr) +
            c₂ * (2 * ((b + x₀ * sd) + b) * ((Lr + x₀ * l) + Lr)))) +
        (d₁ * lr + d₂ * (2 * b * Lr))) := by ring

/-- The constant of the second difference of the dial over three frames is at most `x` times
    its form with `x₀`. -/
theorem dial_second_const_le {x x₀ n s s₂ sd B₁ B₂ c₀ c₁ c₂ d₁ d₂ : ℝ} (hx : 0 ≤ x)
    (hx₀ : x ≤ x₀) (hn : n ≤ x) (hs : 0 ≤ s) (hs₂ : 0 ≤ s₂) (hsd : 0 ≤ sd) (hB₁ : 0 ≤ B₁)
    (hB₂ : 0 ≤ B₂) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    x * s * (c₁ * (B₂ + x * s₂ + B₂) +
          c₂ * ((B₁ + x * sd + B₁ + (B₁ + x * sd + B₁)) * (B₁ + x * sd + B₁))) +
        c₀ * (x * s₂) + 2 * (x * sd * (c₁ * (B₁ + x * sd + B₁))) +
        n * (d₁ * B₂ + d₂ * ((B₁ + B₁) * B₁)) ≤
      x * (s * (c₁ * (B₂ + x₀ * s₂ + B₂) +
          c₂ * ((B₁ + x₀ * sd + B₁ + (B₁ + x₀ * sd + B₁)) * (B₁ + x₀ * sd + B₁))) +
        c₀ * s₂ + 2 * (sd * (c₁ * (B₁ + x₀ * sd + B₁))) +
        (d₁ * B₂ + d₂ * ((B₁ + B₁) * B₁))) := by
  have hx₀0 : 0 ≤ x₀ := hx.trans hx₀
  have hQ : x * sd ≤ x₀ * sd := mul_le_mul_of_nonneg_right hx₀ hsd
  have hQ0 : 0 ≤ x * sd := mul_nonneg hx hsd
  have hS : x * s₂ ≤ x₀ * s₂ := mul_le_mul_of_nonneg_right hx₀ hs₂
  have hU0 : 0 ≤ B₁ + x * sd + B₁ := by linarith
  have hU : B₁ + x * sd + B₁ ≤ B₁ + x₀ * sd + B₁ := by linarith
  have k1a : (B₁ + x * sd + B₁ + (B₁ + x * sd + B₁)) * (B₁ + x * sd + B₁) ≤
      (B₁ + x₀ * sd + B₁ + (B₁ + x₀ * sd + B₁)) * (B₁ + x₀ * sd + B₁) :=
    mul_le_mul (by linarith) hU hU0 (by linarith)
  have k1 : x * s * (c₁ * (B₂ + x * s₂ + B₂) +
        c₂ * ((B₁ + x * sd + B₁ + (B₁ + x * sd + B₁)) * (B₁ + x * sd + B₁))) ≤
      x * s * (c₁ * (B₂ + x₀ * s₂ + B₂) +
        c₂ * ((B₁ + x₀ * sd + B₁ + (B₁ + x₀ * sd + B₁)) * (B₁ + x₀ * sd + B₁))) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (by linarith) hc₁)
        (mul_le_mul_of_nonneg_left k1a hc₂)) (mul_nonneg hx hs)
  have k3 : 2 * (x * sd * (c₁ * (B₁ + x * sd + B₁))) ≤
      2 * (x * sd * (c₁ * (B₁ + x₀ * sd + B₁))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hc₁) hQ0) (by norm_num)
  have k4 : n * (d₁ * B₂ + d₂ * ((B₁ + B₁) * B₁)) ≤ x * (d₁ * B₂ + d₂ * ((B₁ + B₁) * B₁)) :=
    mul_le_mul_of_nonneg_right hn
      (add_nonneg (mul_nonneg hd₁ hB₂)
        (mul_nonneg hd₂ (mul_nonneg (by linarith) hB₁)))
  calc x * s * (c₁ * (B₂ + x * s₂ + B₂) +
          c₂ * ((B₁ + x * sd + B₁ + (B₁ + x * sd + B₁)) * (B₁ + x * sd + B₁))) +
        c₀ * (x * s₂) + 2 * (x * sd * (c₁ * (B₁ + x * sd + B₁))) +
        n * (d₁ * B₂ + d₂ * ((B₁ + B₁) * B₁))
      ≤ x * s * (c₁ * (B₂ + x₀ * s₂ + B₂) +
          c₂ * ((B₁ + x₀ * sd + B₁ + (B₁ + x₀ * sd + B₁)) * (B₁ + x₀ * sd + B₁))) +
        c₀ * (x * s₂) + 2 * (x * sd * (c₁ * (B₁ + x₀ * sd + B₁))) +
        x * (d₁ * B₂ + d₂ * ((B₁ + B₁) * B₁)) :=
        add_le_add (add_le_add (add_le_add k1 le_rfl) k3) k4
    _ = x * (s * (c₁ * (B₂ + x₀ * s₂ + B₂) +
          c₂ * ((B₁ + x₀ * sd + B₁ + (B₁ + x₀ * sd + B₁)) * (B₁ + x₀ * sd + B₁))) +
        c₀ * s₂ + 2 * (sd * (c₁ * (B₁ + x₀ * sd + B₁))) +
        (d₁ * B₂ + d₂ * ((B₁ + B₁) * B₁))) := by ring

/-- The constant of the dial of the part of `peak` at one frame. -/
def dialConst (M μ₀ R r : ℝ) : ℝ :=
  2 * M / R / (2 * r) * slopeSup +
    2 * M / R * (slopeLip * ((M / (2 * r) + (μ₀ - 1) * (2 * M / R / (2 * r))) + M / (2 * r))) +
    dialLip * (M / (2 * r))

/-- The constant of the change between two frames of the dial of the part of `peak`, for the
    bound `b` of the change of the radius. -/
def dialFrameConst (M b μ₀ R r : ℝ) : ℝ :=
  2 * b / R / (2 * r) * slopeSup +
    2 * b / R * (slopeLip * ((M / (2 * r) + (μ₀ - 1) * (2 * M / R / (2 * r))) + M / (2 * r))) +
    (2 * M / R / (2 * r) * (slopeLip * ((b + (μ₀ - 1) * (2 * b / R)) + b)) +
      2 * M / R * (slopeLip * ((b / (2 * r) + (μ₀ - 1) * (2 * b / R / (2 * r))) + b / (2 * r)) +
        slopeMix * (2 * ((b + (μ₀ - 1) * (2 * b / R)) + b) *
          ((M / (2 * r) + (μ₀ - 1) * (2 * M / R / (2 * r))) + M / (2 * r))))) +
    (dialLip * (b / (2 * r)) + dialMix * (2 * b * (M / (2 * r))))

/-- The constant of the second difference over three frames of the dial of the part of
    `peak`, for the bounds `b`, `b₂` of the change and of the second difference of the
    radius. -/
def dialSecondConst (M b b₂ μ₀ R : ℝ) : ℝ :=
  2 * M / R * (slopeLip * (b₂ + (μ₀ - 1) * (2 * b₂ / R) + b₂) +
      slopeMix * ((b + (μ₀ - 1) * (2 * b / R) + b + (b + (μ₀ - 1) * (2 * b / R) + b)) *
        (b + (μ₀ - 1) * (2 * b / R) + b))) +
    slopeSup * (2 * b₂ / R) + 2 * (2 * b / R * (slopeLip * (b + (μ₀ - 1) * (2 * b / R) + b))) +
    (dialLip * b₂ + dialMix * ((b + b) * b))

/-! ## Section 5. The dilation defect: the bracket model over one, two and three frames -/

/-- **THE MODEL OF THE BRACKET AT ONE FRAME IS LIPSCHITZ ON THE BOX WITH `(μ - 1)` TIMES A
    CONSTANT.** -/
theorem RadiusPair.lipOnBox_bracketModel (h : RadiusPair N cN r₀ M Ml W Wl) (hr₀ : 0 < r₀)
    {a μ μ₀ R r : ℝ} (ha : 1 ≤ a) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R) (hr : 0 < r)
    (hRr : R * (5 * (cN * r)) ≤ r₀ / 2) :
    LipOnBox D r (bracketModel W Wl a μ 0)
      ((μ - 1) * (2 * a * (2 * M * μ₀ ^ 2 / R ^ 3 / (2 * r)) +
        3 / 2 * (2 * Ml / R / (2 * r)) + a⁻¹ * dialConst M μ₀ R r)) := by
  have hcr : 0 ≤ cN * r := mul_nonneg h.cN_nonneg hr.le
  have hR0 : 0 < R := by linarith
  have h5 : 5 * (cN * r) ≤ r₀ / 2 :=
    (le_mul_of_one_le_left (mul_nonneg (by norm_num) hcr) (by linarith)).trans hRr
  have h1 : cN * r ≤ r₀ / 2 := by linarith
  have hR1 : R * (cN * r) ≤ r₀ / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith : cN * r ≤ 5 * (cN * r)) hR0.le).trans hRr
  have hμr : cN * (μ₀ * r) ≤ r₀ / 2 := by
    have e : cN * (μ₀ * r) = μ₀ * (cN * r) := by ring
    rw [e]
    exact (mul_le_mul_of_nonneg_right (by linarith) hcr).trans hR1
  have ha0 : 0 < a := by linarith
  have hμ0 : 0 < μ := by linarith
  have ht0 := stepSize_nonneg a
  have ht1 := stepSize_le_one ha
  have hν0 : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ0.le
  have hν1 : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ
  have hM0 := h.bound_nonneg hr₀.le
  have h44 : 4 * (r₀ / 4) ≤ r₀ := by linarith
  have hz := h.zero_le (by linarith : (0 : ℝ) ≤ r₀ / 4)
  obtain ⟨hF0, hMb0⟩ := h.slice_kit h44 0 hz
  obtain ⟨hFl0, hMl0⟩ := h.slice_kit_log h44 0 hz
  have hbx : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → ∀ j, |x j| ≤ r :=
    fun x hx j ↦ abs_le.mpr (hx j)
  have hp : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      reVal (frameSlice W 0) x ∈ Set.Icc (1 / 2 : ℝ) 3 :=
    fun x hx ↦ h.rad_mem h44 0 hz hr.le h1 x (hbx x hx)
  have hq : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      reVal (frameSlice W 0) x + reRay (frameSlice W 0) μ x ∈ Set.Icc (1 / 2 : ℝ) 3 :=
    fun x hx ↦ h.rad_smul_mem h44 0 hz hr.le hμ0.le hμ₀ hμr x (hbx x hx)
  have hL : LipOnBox D r (reVal (frameSlice W 0)) (M / (2 * r)) :=
    lipOnBox_reVal h.smul h.nonneg h.add_le h.cN_nonneg h.box hF0 hMb0 hr h5
  have hlam : LipOnBox D r (reRay (frameSlice W 0) μ) ((μ - 1) * (2 * M / R / (2 * r))) :=
    (lipOnBox_reRay h.smul h.nonneg h.add_le h.cN_nonneg h.box hF0 hMb0 hr hμ hμ₀ hR
      hRr).mono (le_of_eq (by ring))
  have hsig : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |reRay (frameSlice W 0) μ x| ≤ (μ - 1) * (2 * M / R) :=
    fun x hx ↦ abs_reRay_le_on_box h.smul h.nonneg h.box hF0 hMb0 hr.le hμ hμ₀ hR hR1 x
      (hbx x hx)
  have hE := lipOnBox_dial hν0 hν1 ht0 ht1 hp hq hL hlam hsig
  have hx : 0 ≤ μ - 1 := by linarith
  have hE' := hE.mono (dial_const_le (x₀ := μ₀ - 1) (c₀ := slopeSup) hx (by linarith)
    (abs_inv_sub_one_le hμ) (by positivity) (by positivity) (by positivity) slope_spec.2.1
    dial_spec.2.1)
  have hDf := lipOnBox_reDefect h.smul h.nonneg h.add_le h.cN_nonneg h.box hF0 hMb0 hr hμ hμ₀
    hR hRr
  have hRl := lipOnBox_reRay h.smul h.nonneg h.add_le h.cN_nonneg h.box hFl0 hMl0 hr hμ hμ₀
    hR hRr
  have hall := LipOnBox.sub
    (LipOnBox.sub (LipOnBox.const_mul hDf (2 * a)) (LipOnBox.const_mul hRl (3 / 2)))
    (LipOnBox.const_mul
      (LipOnBox.sub hE' (lipOnBox_const (D := D) (r := r) (dialAt W a μ 0 0))) a⁻¹)
  refine (LipOnBox.congr_on_box hall (fun y _ ↦ ?_)).mono (le_of_eq ?_)
  · simp only [bracketModel, dialAt]
  · rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * a),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos (inv_pos.mpr ha0)]
    unfold dialConst
    ring

/-- **THE CHANGE BETWEEN TWO FRAMES OF THE MODEL OF THE BRACKET IS LIPSCHITZ ON THE BOX WITH
    `(μ - 1)` TIMES A CONSTANT OF THE FIRST ORDER IN THE MOVE.** -/
theorem RadiusPair.lipOnBox_bracketModel_frame_sub (h : RadiusPair N cN r₀ M Ml W Wl)
    {a am μ μ₀ R r : ℝ} (ha : 1 ≤ a) (ham : 0 < am) (ham4 : 4 * am ≤ r₀) (d : Fin D → ℝ)
    (hd : N (fun i ↦ (d i : ℂ)) ≤ am) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀) (hR : 4 * μ₀ ≤ R)
    (hr : 0 < r) (hRr : R * (5 * (cN * r)) ≤ r₀ / 2) :
    LipOnBox D r (fun y ↦ bracketModel W Wl a μ d y - bracketModel W Wl a μ 0 y)
      ((μ - 1) * (2 * a * (2 * (4 * M * am / r₀) * μ₀ ^ 2 / R ^ 3 / (2 * r)) +
        3 / 2 * (2 * (4 * Ml * am / r₀) / R / (2 * r)) +
        a⁻¹ * dialFrameConst M (4 * M * am / r₀) μ₀ R r)) := by
  have hcr : 0 ≤ cN * r := mul_nonneg h.cN_nonneg hr.le
  have hR0 : 0 < R := by linarith
  have hr₀ : 0 < r₀ := by linarith
  have h5 : 5 * (cN * r) ≤ r₀ / 2 :=
    (le_mul_of_one_le_left (mul_nonneg (by norm_num) hcr) (by linarith)).trans hRr
  have h1 : cN * r ≤ r₀ / 2 := by linarith
  have hR1 : R * (cN * r) ≤ r₀ / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith : cN * r ≤ 5 * (cN * r)) hR0.le).trans hRr
  have hμr : cN * (μ₀ * r) ≤ r₀ / 2 := by
    have e : cN * (μ₀ * r) = μ₀ * (cN * r) := by ring
    rw [e]
    exact (mul_le_mul_of_nonneg_right (by linarith) hcr).trans hR1
  have ha0 : 0 < a := by linarith
  have hμ0 : 0 < μ := by linarith
  have ht0 := stepSize_nonneg a
  have ht1 := stepSize_le_one ha
  have hν0 : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ0.le
  have hν1 : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ
  have hM0 := h.bound_nonneg hr₀.le
  have hz := h.zero_le ham.le
  obtain ⟨hF0, hMb0⟩ := h.slice_kit ham4 0 hz
  obtain ⟨hFd, hMbd⟩ := h.slice_kit ham4 d hd
  have hbx : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → ∀ j, |x j| ≤ r :=
    fun x hx j ↦ abs_le.mpr (hx j)
  have hp₁ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      reVal (frameSlice W d) x ∈ Set.Icc (1 / 2 : ℝ) 3 :=
    fun x hx ↦ h.rad_mem ham4 d hd hr.le h1 x (hbx x hx)
  have hp₀ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      reVal (frameSlice W 0) x ∈ Set.Icc (1 / 2 : ℝ) 3 :=
    fun x hx ↦ h.rad_mem ham4 0 hz hr.le h1 x (hbx x hx)
  have hq₁ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      reVal (frameSlice W d) x + reRay (frameSlice W d) μ x ∈ Set.Icc (1 / 2 : ℝ) 3 :=
    fun x hx ↦ h.rad_smul_mem ham4 d hd hr.le hμ0.le hμ₀ hμr x (hbx x hx)
  have hq₀ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      reVal (frameSlice W 0) x + reRay (frameSlice W 0) μ x ∈ Set.Icc (1 / 2 : ℝ) 3 :=
    fun x hx ↦ h.rad_smul_mem ham4 0 hz hr.le hμ0.le hμ₀ hμr x (hbx x hx)
  have hL₁ : LipOnBox D r (reVal (frameSlice W d)) (M / (2 * r)) :=
    lipOnBox_reVal h.smul h.nonneg h.add_le h.cN_nonneg h.box hFd hMbd hr h5
  have hL₀ : LipOnBox D r (reVal (frameSlice W 0)) (M / (2 * r)) :=
    lipOnBox_reVal h.smul h.nonneg h.add_le h.cN_nonneg h.box hF0 hMb0 hr h5
  have hlam₁ : LipOnBox D r (reRay (frameSlice W d) μ) ((μ - 1) * (2 * M / R / (2 * r))) :=
    (lipOnBox_reRay h.smul h.nonneg h.add_le h.cN_nonneg h.box hFd hMbd hr hμ hμ₀ hR
      hRr).mono (le_of_eq (by ring))
  have hlam₀ : LipOnBox D r (reRay (frameSlice W 0) μ) ((μ - 1) * (2 * M / R / (2 * r))) :=
    (lipOnBox_reRay h.smul h.nonneg h.add_le h.cN_nonneg h.box hF0 hMb0 hr hμ hμ₀ hR
      hRr).mono (le_of_eq (by ring))
  have hsig : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |reRay (frameSlice W 0) μ x| ≤ (μ - 1) * (2 * M / R) :=
    fun x hx ↦ abs_reRay_le_on_box h.smul h.nonneg h.box hF0 hMb0 hr.le hμ hμ₀ hR hR1 x
      (hbx x hx)
  have hΛ := lipOnBox_reVal_frame_sub h.smul h.nonneg h.add_le h.cN_nonneg h.box h.diff
    h.bound ham ham4 d hd hr h5
  have hS : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |reVal (frameSlice W d) x - reVal (frameSlice W 0) x| ≤ 4 * M * am / r₀ :=
    fun x hx ↦ abs_reVal_frame_sub_le_on_box h.smul h.nonneg h.add_le h.box h.diff h.bound
      ham ham4 d hd hr.le h1 x (hbx x hx)
  have hlamd : LipOnBox D r
      (fun x ↦ reRay (frameSlice W d) μ x - reRay (frameSlice W 0) μ x)
      ((μ - 1) * (2 * (4 * M * am / r₀) / R / (2 * r))) :=
    (lipOnBox_reRay_frame_sub h.smul h.nonneg h.add_le h.cN_nonneg h.box h.diff h.bound ham
      ham4 d hd hr hμ hμ₀ hR hRr).mono (le_of_eq (by ring))
  have hsigd : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |reRay (frameSlice W d) μ x - reRay (frameSlice W 0) μ x| ≤
        (μ - 1) * (2 * (4 * M * am / r₀) / R) :=
    fun x hx ↦ abs_reRay_frame_sub_le_on_box h.smul h.nonneg h.add_le h.box h.diff h.bound
      ham ham4 d hd hr.le hμ hμ₀ hR hR1 x (hbx x hx)
  have hE := lipOnBox_dial_frame_sub hν0 hν1 ht0 ht1 hp₁ hp₀ hq₁ hq₀ hL₁ hL₀ hlam₁ hlam₀ hsig
    hΛ hS hlamd hsigd
  have hx : 0 ≤ μ - 1 := by linarith
  have hE' := hE.mono (dial_frame_const_le (x₀ := μ₀ - 1) (c₀ := slopeSup) hx (by linarith)
    (abs_inv_sub_one_le hμ) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) slope_spec.2.1 slope_spec.2.2.1
    dial_spec.2.1 dial_spec.2.2.1)
  have hDf := lipOnBox_reDefect_frame_sub h.smul h.nonneg h.add_le h.cN_nonneg h.box h.diff
    h.bound ham ham4 d hd hr hμ hμ₀ hR hRr
  have hRl := lipOnBox_reRay_frame_sub h.smul h.nonneg h.add_le h.cN_nonneg h.box h.diffl
    h.boundl ham ham4 d hd hr hμ hμ₀ hR hRr
  have hall := LipOnBox.sub
    (LipOnBox.sub (LipOnBox.const_mul hDf (2 * a)) (LipOnBox.const_mul hRl (3 / 2)))
    (LipOnBox.const_mul
      (LipOnBox.sub hE'
        (lipOnBox_const (D := D) (r := r) (dialAt W a μ d 0 - dialAt W a μ 0 0))) a⁻¹)
  refine (LipOnBox.congr_on_box hall (fun y _ ↦ ?_)).mono (le_of_eq ?_)
  · simp only [bracketModel, dialAt]
    ring
  · rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * a),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos (inv_pos.mpr ha0)]
    unfold dialFrameConst
    ring

/-- **THE SUPREMUM OF THE SECOND DIFFERENCE OVER THREE FRAMES OF THE MODEL OF THE BRACKET:
    `(μ - 1)` TIMES A CONSTANT OF THE SECOND ORDER IN THE MOVES.** -/
theorem RadiusPair.abs_bracketModel_frame_add_sub_two_le (h : RadiusPair N cN r₀ M Ml W Wl)
    {a am a₂ μ μ₀ R r : ℝ} (ha : 1 ≤ a) (ham : 0 < am) (ham8 : 8 * am ≤ r₀) (ha₂ : 0 < a₂)
    (ha₂4 : 4 * a₂ ≤ r₀) (dp dm : Fin D → ℝ) (hdp : N (fun i ↦ (dp i : ℂ)) ≤ am)
    (hdm : N (fun i ↦ (dm i : ℂ)) ≤ am)
    (hsum : N (fun i ↦ (((dp + dm) i : ℝ) : ℂ)) ≤ a₂) (hμ : 1 ≤ μ) (hμ₀ : μ ≤ μ₀)
    (hR : 4 * μ₀ ≤ R) (hr0 : 0 ≤ r) (hRr : R * (cN * r) ≤ r₀ / 2) (y : Fin D → ℝ)
    (hy : ∀ j, |y j| ≤ r) :
    |bracketModel W Wl a μ dp y + bracketModel W Wl a μ dm y -
        2 * bracketModel W Wl a μ 0 y| ≤
      (μ - 1) * (2 * a * (2 * (4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2) * μ₀ ^ 2 / R ^ 3) +
        3 / 2 * (2 * (4 * Ml * a₂ / r₀ + 64 * Ml * am ^ 2 / r₀ ^ 2) / R) +
        a⁻¹ * (2 * dialSecondConst M (4 * M * am / r₀)
          (4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2) μ₀ R)) := by
  have hcr : 0 ≤ cN * r := mul_nonneg h.cN_nonneg hr0
  have hR0 : 0 < R := by linarith
  have hr₀ : 0 < r₀ := by linarith
  have ham4 : 4 * am ≤ r₀ := by linarith
  have h1 : cN * r ≤ r₀ / 2 := (le_mul_of_one_le_left hcr (by linarith)).trans hRr
  have hμr : cN * (μ₀ * r) ≤ r₀ / 2 := by
    have e : cN * (μ₀ * r) = μ₀ * (cN * r) := by ring
    rw [e]
    exact (mul_le_mul_of_nonneg_right (by linarith) hcr).trans hRr
  have ha0 : 0 < a := by linarith
  have hμ0 : 0 < μ := by linarith
  have ht0 := stepSize_nonneg a
  have ht1 := stepSize_le_one ha
  have hν0 : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ0.le
  have hν1 : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ
  have hM0 := h.bound_nonneg hr₀.le
  have hz := h.zero_le ham.le
  obtain ⟨hF0, hMb0⟩ := h.slice_kit ham4 0 hz
  have hy0 : ∀ j, |(0 : Fin D → ℝ) j| ≤ r := fun j ↦ by
    rw [Pi.zero_apply, abs_zero]
    exact hr0
  have hx : 0 ≤ μ - 1 := by linarith
  -- the second difference of the dial at a point of the box
  have key : ∀ z : Fin D → ℝ, (∀ j, |z j| ≤ r) →
      |dialAt W a μ dp z + dialAt W a μ dm z - 2 * dialAt W a μ 0 z| ≤
        (μ - 1) * dialSecondConst M (4 * M * am / r₀)
          (4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2) μ₀ R := fun z hz' ↦ by
    have e1 := abs_dial_add_sub_two_le hν0 hν1 ht0 ht1
      (h.rad_mem ham4 dp hdp hr0 h1 z hz') (h.rad_mem ham4 dm hdm hr0 h1 z hz')
      (h.rad_mem ham4 0 hz hr0 h1 z hz')
      (h.rad_smul_mem ham4 dp hdp hr0 hμ0.le hμ₀ hμr z hz')
      (h.rad_smul_mem ham4 dm hdm hr0 hμ0.le hμ₀ hμr z hz')
      (h.rad_smul_mem ham4 0 hz hr0 hμ0.le hμ₀ hμr z hz')
      (abs_reRay_le_on_box h.smul h.nonneg h.box hF0 hMb0 hr0 hμ hμ₀ hR hRr z hz')
      (abs_reRay_frame_sub_le_on_box h.smul h.nonneg h.add_le h.box h.diff h.bound ham ham4
        dp hdp hr0 hμ hμ₀ hR hRr z hz')
      (abs_reRay_frame_sub_le_on_box h.smul h.nonneg h.add_le h.box h.diff h.bound ham ham4
        dm hdm hr0 hμ hμ₀ hR hRr z hz')
      (abs_reRay_frame_add_sub_two_le_on_box h.smul h.nonneg h.add_le h.box h.diff h.bound
        ham ham8 ha₂ ha₂4 dp dm hdp hdm hsum hr0 hμ hμ₀ hR hRr z hz')
      (abs_reVal_frame_sub_le_on_box h.smul h.nonneg h.add_le h.box h.diff h.bound ham ham4
        dp hdp hr0 h1 z hz')
      (abs_reVal_frame_sub_le_on_box h.smul h.nonneg h.add_le h.box h.diff h.bound ham ham4
        dm hdm hr0 h1 z hz')
      (abs_reVal_frame_add_sub_two_le_on_box h.smul h.nonneg h.add_le h.box h.diff h.bound
        ham ham8 ha₂ ha₂4 dp dm hdp hdm hsum hr0 h1 z hz')
    exact e1.trans (dial_second_const_le (x₀ := μ₀ - 1) hx (by linarith)
      (abs_inv_sub_one_le hμ) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) slope_spec.2.1 slope_spec.2.2.1 dial_spec.2.1 dial_spec.2.2.1)
  have ky := key y hy
  have k0 := key 0 hy0
  have t1 := abs_reDefect_frame_add_sub_two_le_on_box h.smul h.nonneg h.add_le h.box h.diff
    h.bound ham ham8 ha₂ ha₂4 dp dm hdp hdm hsum hr0 hμ hμ₀ hR hRr y hy
  have t2 := abs_reRay_frame_add_sub_two_le_on_box h.smul h.nonneg h.add_le h.box h.diffl
    h.boundl ham ham8 ha₂ ha₂4 dp dm hdp hdm hsum hr0 hμ hμ₀ hR hRr y hy
  have e : bracketModel W Wl a μ dp y + bracketModel W Wl a μ dm y -
      2 * bracketModel W Wl a μ 0 y =
      2 * a * (reDefect (frameSlice W dp) μ y + reDefect (frameSlice W dm) μ y -
          2 * reDefect (frameSlice W 0) μ y) -
        3 / 2 * (reRay (frameSlice Wl dp) μ y + reRay (frameSlice Wl dm) μ y -
          2 * reRay (frameSlice Wl 0) μ y) -
        a⁻¹ * ((dialAt W a μ dp y + dialAt W a μ dm y - 2 * dialAt W a μ 0 y) -
          (dialAt W a μ dp 0 + dialAt W a μ dm 0 - 2 * dialAt W a μ 0 0)) := by
    simp only [bracketModel]
    ring
  rw [e]
  have p1 : |2 * a * (reDefect (frameSlice W dp) μ y + reDefect (frameSlice W dm) μ y -
      2 * reDefect (frameSlice W 0) μ y)| ≤
      2 * a * ((μ - 1) *
        (2 * (4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2) * μ₀ ^ 2 / R ^ 3)) := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * a)]
    exact mul_le_mul_of_nonneg_left t1 (by linarith)
  have p2 : |3 / 2 * (reRay (frameSlice Wl dp) μ y + reRay (frameSlice Wl dm) μ y -
      2 * reRay (frameSlice Wl 0) μ y)| ≤
      3 / 2 * ((μ - 1) * (2 * (4 * Ml * a₂ / r₀ + 64 * Ml * am ^ 2 / r₀ ^ 2) / R)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    exact mul_le_mul_of_nonneg_left t2 (by norm_num)
  have p3 : |a⁻¹ * ((dialAt W a μ dp y + dialAt W a μ dm y - 2 * dialAt W a μ 0 y) -
      (dialAt W a μ dp 0 + dialAt W a μ dm 0 - 2 * dialAt W a μ 0 0))| ≤
      a⁻¹ * ((μ - 1) * dialSecondConst M (4 * M * am / r₀)
          (4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2) μ₀ R +
        (μ - 1) * dialSecondConst M (4 * M * am / r₀)
          (4 * M * a₂ / r₀ + 64 * M * am ^ 2 / r₀ ^ 2) μ₀ R) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr ha0)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ky k0))
      (inv_pos.mpr ha0).le
  refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add p1 p2)) p3)).trans
    (le_of_eq ?_)
  ring

end

end Aperanton.NormaliserModelWithARadiusTermItsLogarithmAndThePartOfPeakOverFramesOnABox4D
