/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LipschitzOnABoxOfTheRealFunctionalsOfATermAndOfADoubledTermOverFrames4D
import Aperanton.NormaliserOfSU2InTheDialAndThePartOfPeakOfTheOrderOfTheInverseSharpness4D

/-!
# Slopes of the part of `peak` in the radius and in the dial, and their composites on a box

Namespace
`Aperanton.SlopesOfThePartOfPeakInTheRadiusAndTheDialAndTheirCompositesOnABox4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The smooth function `radialCorrection 1` of the plane (`(t, r)`: the step size of the
sharpness and the radius of the paths), which is the part of `peak` of the order of the inverse
sharpness (`peakPart`, `peak_mul_eq`, root 2114); its dial `peakDial` (root 2114); the four-point
bound of a smooth function on a compact convex set (root 2114); `LipOnBox` (root 2164).

## What it proves

1. `rcSlope` (the mean over the segment from `r'` to `r` of the derivative in the radius),
   `rcSlope_smooth`, `radialCorrection_sub_eq_slope`:
   `radialCorrection 1 (t, r) - radialCorrection 1 (t, r') = (r - r') rcSlope (t, r, r')`;
   `dialDeriv`, `dialDeriv_smooth`, `dialSlope`, `dialSlope_smooth`, `hasDerivAt_dial`,
   `dial_sub_eq_slope`:
   `ν ^ 2 radialCorrection 1 (ν t, r) - radialCorrection 1 (t, r) = (ν - 1) dialSlope (ν, t, r)`;
   `peakDial_eq_slopes`: for `μ > 0`,
   `peakDial a μ r r' = (r - r') rcSlope (stepSize a, r, r') -
     (μ⁻¹ - 1) dialSlope (μ⁻¹, stepSize a, r')`; `abs_inv_sub_one_le`.
2. `slopeBox`, `dialBox`, `exists_sup_and_four_point_bound`, the constants `slopeSup`,
   `slopeLip`, `slopeMix` of `rcSlope` on `[0, 1] × [1 / 2, 3] × [1 / 2, 3]` and `dialSup`,
   `dialLip`, `dialMix` of `dialSlope` on `[0, 1] × [0, 1] × [1 / 2, 3]` (`slope_spec`,
   `dial_spec`).
3. `FourPt` (the four-point bound of a function of two reals on a square, with sums of
   absolute values), `fourPt_rcSlope`, `fourPt_radialCorrection`, `fourPt_dialSlope`,
   `FourPt.abs_sub_le`, `FourPt.abs_second_le`, `FourPt.lipOnBox_comp`,
   `FourPt.lipOnBox_sub_comp`, `lipOnBox_const`, `LipOnBox.mul_of_bounds`.
4. THE PART OF `peak` OVER FRAMES ON A BOX, for functions `p` of the box with values in
   `[1 / 2, 3]` (the radii at the frames): `lipOnBox_radialCorrection_sub` (the change between
   two frames is Lipschitz with `peakLip Λ + peakMix (2 S L)`),
   `abs_radialCorrection_sub_le_of_abs`, `lipOnBox_radialCorrection_add_sub_two` (the second
   difference over three frames is Lipschitz with
   `Λ₂ slopeSup + S₂ slopeLip (2 L) + Λ slopeLip (2 S) + S (slopeLip (2 Λ) +
     slopeMix (2 (2 S) (2 L)))`).
5. THE DIAL OF THE PART OF `peak` OVER FRAMES ON A BOX, for the composite
   `ray x rcSlope (t, p x + ray x, p x) - (ν - 1) dialSlope (ν, t, p x)`: `lipOnBox_dial`,
   `lipOnBox_dial_frame_sub`, `abs_dial_add_sub_two_le`.

## The fields it works towards

The local terms of the normalisers of the active coarse links of SU(2) in `LocalStepData`
(root 2164): the Lipschitz constants and the suprema of `u±`, `u2` (the potential) and of `g`,
`δ±`, `φ₂` (the dilation defect). Through root 2164 the hypothesis `hchart` of
`abs_natFreeSecondDiffFam_sub_le_of_chart_laws_inv_sqrt` (root 2066).

## Domain of the theorems

Real functions on a box of `Fin D → ℝ`, every `D`; `t` and `ν` in `[0, 1]`.
-/

set_option autoImplicit false

namespace Aperanton.SlopesOfThePartOfPeakInTheRadiusAndTheDialAndTheirCompositesOnABox4D

noncomputable section

open Set
open scoped ContDiff
open Aperanton.InteractingCurvatureOfTheWilsonBlockAtTwoLoops4D
  (radialCorrection radialCorrection_smooth unit_interval_smooth stepSize)
open Aperanton.NormaliserOfSU2InTheDial4D
open Aperanton.StepOfACurveOfChartLawsOfACleanRingGroupFromSumsOfLocalTerms4D
open Aperanton.TermsOfACoarseLinkThatReadItsTwoBlocksTheirShellsAndTheirCounts4D
open Aperanton.PlaquetteTermsOfTheDilationDefectAsLocalTermsOfTheChartOfARingGroup4D
open Aperanton.LipschitzOnABoxOfTheRealFunctionalsOfATermAndOfADoubledTermOverFrames4D

/-! ## Section 1. The slope in the radius and the slope in the dial -/

/-- The slope in the radius of `radialCorrection 1` at the triple `(t, r, r')`: the mean over
    the segment from `r'` to `r` of its derivative in the radius. -/
def rcSlope (z : ℝ × ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    fderiv ℝ (radialCorrection 1) (z.1, z.2.2 + s * (z.2.1 - z.2.2)) ((0 : ℝ), (1 : ℝ))

theorem rcSlope_smooth : ContDiff ℝ ∞ rcSlope := by
  have hRC : ContDiff ℝ ∞ (radialCorrection 1) := radialCorrection_smooth one_pos
  have hd : ContDiff ℝ ∞ (fderiv ℝ (radialCorrection 1)) :=
    hRC.fderiv_right (m := ∞) (by simp)
  have hpt : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
      ((p.1.1, p.1.2.2 + p.2 * (p.1.2.1 - p.1.2.2)) : ℝ × ℝ)) :=
    contDiff_fst.fst.prodMk
      (contDiff_fst.snd.snd.add (contDiff_snd.mul (contDiff_fst.snd.fst.sub contDiff_fst.snd.snd)))
  have hf : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
      fderiv ℝ (radialCorrection 1) (p.1.1, p.1.2.2 + p.2 * (p.1.2.1 - p.1.2.2))
        ((0 : ℝ), (1 : ℝ))) :=
    (hd.comp hpt).clm_apply contDiff_const
  exact unit_interval_smooth hf

/-- **The difference of `radialCorrection 1` at two radii is the difference of the radii times
    the slope.** -/
theorem radialCorrection_sub_eq_slope (t r r' : ℝ) :
    radialCorrection 1 (t, r) - radialCorrection 1 (t, r') = (r - r') * rcSlope (t, r, r') := by
  have hRC : ContDiff ℝ ∞ (radialCorrection 1) := radialCorrection_smooth one_pos
  have hdiff : Differentiable ℝ (radialCorrection 1) := hRC.differentiable (by simp)
  have hd : ContDiff ℝ ∞ (fderiv ℝ (radialCorrection 1)) :=
    hRC.fderiv_right (m := ∞) (by simp)
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ radialCorrection 1 (t, y))
      (fderiv ℝ (radialCorrection 1) (t, x) ((0 : ℝ), (1 : ℝ))) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ ((t, y) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    exact (hdiff (t, x)).hasFDerivAt.comp_hasDerivAt x h1
  have hpair : Continuous (fun x : ℝ ↦ ((t, x) : ℝ × ℝ)) :=
    continuous_const.prodMk continuous_id
  have hcont : Continuous (fun x : ℝ ↦
      fderiv ℝ (radialCorrection 1) (t, x) ((0 : ℝ), (1 : ℝ))) :=
    (hd.continuous.comp hpair).clm_apply continuous_const
  have hseg : Continuous (fun s : ℝ ↦ r' + s • (r - r')) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have key := intervalIntegral.integral_unitInterval_deriv_eq_sub
    (f := fun y : ℝ ↦ radialCorrection 1 (t, y))
    (f' := fun x : ℝ ↦ fderiv ℝ (radialCorrection 1) (t, x) ((0 : ℝ), (1 : ℝ)))
    (z₀ := r') (z₁ := r - r') (hcont.comp hseg).continuousOn
    (fun s _ ↦ hderiv (r' + s • (r - r')))
  simp only [smul_eq_mul] at key
  have e : r' + (r - r') = r := by ring
  rw [e] at key
  exact key.symm

/-- The derivative in the dial `ν` of `ν ^ 2 radialCorrection 1 (ν t, r)`. -/
def dialDeriv (ν t r : ℝ) : ℝ :=
  2 * ν * radialCorrection 1 (ν * t, r) +
    ν ^ 2 * (t * fderiv ℝ (radialCorrection 1) (ν * t, r) ((1 : ℝ), (0 : ℝ)))

theorem dialDeriv_smooth :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ ↦ dialDeriv z.1 z.2.1 z.2.2) := by
  have hRC : ContDiff ℝ ∞ (radialCorrection 1) := radialCorrection_smooth one_pos
  have hd : ContDiff ℝ ∞ (fderiv ℝ (radialCorrection 1)) :=
    hRC.fderiv_right (m := ∞) (by simp)
  have hν : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ ↦ z.1) := contDiff_fst
  have ht : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ ↦ z.2.1) := contDiff_snd.fst
  have hr : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ ↦ z.2.2) := contDiff_snd.snd
  have hpt : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ ↦ ((z.1 * z.2.1, z.2.2) : ℝ × ℝ)) :=
    (hν.mul ht).prodMk hr
  have h1 : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ ↦
      2 * z.1 * radialCorrection 1 (z.1 * z.2.1, z.2.2)) :=
    (contDiff_const.mul hν).mul (hRC.comp hpt)
  have h2 : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ ↦
      z.1 ^ 2 * (z.2.1 * fderiv ℝ (radialCorrection 1) (z.1 * z.2.1, z.2.2)
        ((1 : ℝ), (0 : ℝ)))) :=
    (hν.pow 2).mul (ht.mul ((hd.comp hpt).clm_apply contDiff_const))
  exact h1.add h2

/-- The slope in the dial at the triple `(ν, t, r)`: the mean over the segment from `1` to `ν`
    of `dialDeriv`. -/
def dialSlope (z : ℝ × ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, dialDeriv (1 + s * (z.1 - 1)) z.2.1 z.2.2

theorem dialSlope_smooth : ContDiff ℝ ∞ dialSlope := by
  have hpt : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
      ((1 + p.2 * (p.1.1 - 1), p.1.2.1, p.1.2.2) : ℝ × ℝ × ℝ)) :=
    (contDiff_const.add (contDiff_snd.mul (contDiff_fst.fst.sub contDiff_const))).prodMk
      (contDiff_fst.snd.fst.prodMk contDiff_fst.snd.snd)
  have hf : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × ℝ ↦
      dialDeriv (1 + p.2 * (p.1.1 - 1)) p.1.2.1 p.1.2.2) := dialDeriv_smooth.comp hpt
  exact unit_interval_smooth hf

theorem hasDerivAt_dial (t r ν : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 * radialCorrection 1 (x * t, r)) (dialDeriv ν t r) ν := by
  have hRC : ContDiff ℝ ∞ (radialCorrection 1) := radialCorrection_smooth one_pos
  have hdiff : Differentiable ℝ (radialCorrection 1) := hRC.differentiable (by simp)
  have h1 : HasDerivAt (fun x : ℝ ↦ ((x * t, r) : ℝ × ℝ)) (t • ((1 : ℝ), (0 : ℝ))) ν := by
    have h := ((hasDerivAt_id ν).mul_const t).prodMk (hasDerivAt_const ν r)
    refine h.congr_deriv ?_
    ext <;> simp
  have h2 := (hdiff (ν * t, r)).hasFDerivAt.comp_hasDerivAt ν h1
  rw [map_smul, smul_eq_mul] at h2
  have h3 := (hasDerivAt_pow 2 ν).mul h2
  refine h3.congr_deriv ?_
  unfold dialDeriv
  simp only [Function.comp_apply]
  norm_num

/-- **The change of `ν ^ 2 radialCorrection 1 (ν t, r)` from the dial one is `ν - 1` times
    the slope in the dial.** -/
theorem dial_sub_eq_slope (ν t r : ℝ) :
    ν ^ 2 * radialCorrection 1 (ν * t, r) - radialCorrection 1 (t, r) =
      (ν - 1) * dialSlope (ν, t, r) := by
  have h0 : Continuous (fun x : ℝ ↦ ((x, t, r) : ℝ × ℝ × ℝ)) :=
    continuous_id.prodMk continuous_const
  have hcont : Continuous (fun x : ℝ ↦ dialDeriv x t r) := dialDeriv_smooth.continuous.comp h0
  have hseg : Continuous (fun s : ℝ ↦ (1 : ℝ) + s • (ν - 1)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have key := intervalIntegral.integral_unitInterval_deriv_eq_sub
    (f := fun x : ℝ ↦ x ^ 2 * radialCorrection 1 (x * t, r))
    (f' := fun x : ℝ ↦ dialDeriv x t r) (z₀ := 1) (z₁ := ν - 1)
    (hcont.comp hseg).continuousOn (fun s _ ↦ hasDerivAt_dial t r (1 + s • (ν - 1)))
  simp only [smul_eq_mul] at key
  have e : (1 : ℝ) + (ν - 1) = ν := by ring
  rw [e] at key
  simp only [one_pow, one_mul] at key
  exact key.symm

/-- For `μ ≥ 1`: `|μ⁻¹ - 1| ≤ μ - 1`. -/
theorem abs_inv_sub_one_le {μ : ℝ} (hμ : 1 ≤ μ) : |μ⁻¹ - 1| ≤ μ - 1 := by
  have hμ0 : 0 < μ := by linarith
  have hinv : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ
  have hcan : μ⁻¹ * μ = 1 := inv_mul_cancel₀ hμ0.ne'
  have h1 : μ⁻¹ * (μ - 1) ≤ 1 * (μ - 1) := mul_le_mul_of_nonneg_right hinv (by linarith)
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have e : μ⁻¹ * (μ - 1) = μ⁻¹ * μ - μ⁻¹ := by ring
  rw [e, hcan] at h1
  linarith

/-- **THE DIAL OF THE PART OF `peak` IN THE TWO SLOPES.** -/
theorem peakDial_eq_slopes {a μ : ℝ} (hμ : 0 < μ) (r r' : ℝ) :
    peakDial a μ r r' =
      (r - r') * rcSlope (stepSize a, r, r') -
        (μ⁻¹ - 1) * dialSlope (μ⁻¹, stepSize a, r') := by
  have h1 := radialCorrection_sub_eq_slope (stepSize a) r r'
  have h2 := dial_sub_eq_slope μ⁻¹ (stepSize a) r'
  have e : (μ ^ 2)⁻¹ = μ⁻¹ ^ 2 := (inv_pow μ 2).symm
  unfold peakDial peakPart
  rw [stepSize_sq_mul hμ a, e]
  linarith

/-! ## Section 2. The constants of the two slopes on their boxes -/

/-- The triples `(t, r, r')` with `0 ≤ t ≤ 1` and both radii in `[1 / 2, 3]`. -/
def slopeBox : Set (ℝ × ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (1 / 2 : ℝ) 3 ×ˢ Set.Icc (1 / 2 : ℝ) 3)

/-- The triples `(ν, t, r)` with `0 ≤ ν ≤ 1`, `0 ≤ t ≤ 1` and the radius in `[1 / 2, 3]`. -/
def dialBox : Set (ℝ × ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) 3)

theorem mem_slopeBox {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a ∈ Set.Icc (1 / 2 : ℝ) 3)
    (hb : b ∈ Set.Icc (1 / 2 : ℝ) 3) : ((t, a, b) : ℝ × ℝ × ℝ) ∈ slopeBox :=
  ⟨⟨ht0, ht1⟩, ⟨ha, hb⟩⟩

theorem mem_dialBox {ν t a : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a ∈ Set.Icc (1 / 2 : ℝ) 3) : ((ν, t, a) : ℝ × ℝ × ℝ) ∈ dialBox :=
  ⟨⟨hν0, hν1⟩, ⟨⟨ht0, ht1⟩, ha⟩⟩

/-- A smooth function has a bound of its values and the two constants of the four-point bound
    on a compact convex set. -/
theorem exists_sup_and_four_point_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) :
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ (∀ P ∈ K, |f P| ≤ C₀) ∧
      ∀ P₁ P₂ P₃ P₄ : E, P₁ ∈ K → P₂ ∈ K → P₃ ∈ K → P₄ ∈ K →
        |f P₁ - f P₂ - f P₃ + f P₄| ≤
          C₁ * ‖P₁ - P₂ - P₃ + P₄‖ + C₂ * ((‖P₁ - P₃‖ + ‖P₂ - P₄‖) * ‖P₃ - P₄‖) := by
  obtain ⟨C₁, C₂, h1, h2, h4⟩ := exists_four_point_bound_of_contDiff hf hK hKc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨max C 0, C₁, C₂, le_max_right _ _, h1, h2, fun P hP ↦ ?_, h4⟩
  have h := hC P hP
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

theorem exists_rcSlope_bounds :
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ (∀ P ∈ slopeBox, |rcSlope P| ≤ C₀) ∧
      ∀ P₁ P₂ P₃ P₄ : ℝ × ℝ × ℝ, P₁ ∈ slopeBox → P₂ ∈ slopeBox → P₃ ∈ slopeBox →
        P₄ ∈ slopeBox →
        |rcSlope P₁ - rcSlope P₂ - rcSlope P₃ + rcSlope P₄| ≤
          C₁ * ‖P₁ - P₂ - P₃ + P₄‖ + C₂ * ((‖P₁ - P₃‖ + ‖P₂ - P₄‖) * ‖P₃ - P₄‖) :=
  exists_sup_and_four_point_bound rcSlope_smooth
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))

theorem exists_dialSlope_bounds :
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ (∀ P ∈ dialBox, |dialSlope P| ≤ C₀) ∧
      ∀ P₁ P₂ P₃ P₄ : ℝ × ℝ × ℝ, P₁ ∈ dialBox → P₂ ∈ dialBox → P₃ ∈ dialBox →
        P₄ ∈ dialBox →
        |dialSlope P₁ - dialSlope P₂ - dialSlope P₃ + dialSlope P₄| ≤
          C₁ * ‖P₁ - P₂ - P₃ + P₄‖ + C₂ * ((‖P₁ - P₃‖ + ‖P₂ - P₄‖) * ‖P₃ - P₄‖) :=
  exists_sup_and_four_point_bound dialSlope_smooth
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))

/-- The bound of the slope in the radius on `slopeBox`. -/
def slopeSup : ℝ := Classical.choose exists_rcSlope_bounds

/-- The Lipschitz constant of the slope in the radius on `slopeBox`. -/
def slopeLip : ℝ := Classical.choose (Classical.choose_spec exists_rcSlope_bounds)

/-- The constant of the mixed differences of the slope in the radius on `slopeBox`. -/
def slopeMix : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec exists_rcSlope_bounds))

theorem slope_spec :
    0 ≤ slopeSup ∧ 0 ≤ slopeLip ∧ 0 ≤ slopeMix ∧ (∀ P ∈ slopeBox, |rcSlope P| ≤ slopeSup) ∧
      ∀ P₁ P₂ P₃ P₄ : ℝ × ℝ × ℝ, P₁ ∈ slopeBox → P₂ ∈ slopeBox → P₃ ∈ slopeBox →
        P₄ ∈ slopeBox →
        |rcSlope P₁ - rcSlope P₂ - rcSlope P₃ + rcSlope P₄| ≤
          slopeLip * ‖P₁ - P₂ - P₃ + P₄‖ +
            slopeMix * ((‖P₁ - P₃‖ + ‖P₂ - P₄‖) * ‖P₃ - P₄‖) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec exists_rcSlope_bounds))

/-- The bound of the slope in the dial on `dialBox`. -/
def dialSup : ℝ := Classical.choose exists_dialSlope_bounds

/-- The Lipschitz constant of the slope in the dial on `dialBox`. -/
def dialLip : ℝ := Classical.choose (Classical.choose_spec exists_dialSlope_bounds)

/-- The constant of the mixed differences of the slope in the dial on `dialBox`. -/
def dialMix : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec exists_dialSlope_bounds))

theorem dial_spec :
    0 ≤ dialSup ∧ 0 ≤ dialLip ∧ 0 ≤ dialMix ∧ (∀ P ∈ dialBox, |dialSlope P| ≤ dialSup) ∧
      ∀ P₁ P₂ P₃ P₄ : ℝ × ℝ × ℝ, P₁ ∈ dialBox → P₂ ∈ dialBox → P₃ ∈ dialBox →
        P₄ ∈ dialBox →
        |dialSlope P₁ - dialSlope P₂ - dialSlope P₃ + dialSlope P₄| ≤
          dialLip * ‖P₁ - P₂ - P₃ + P₄‖ +
            dialMix * ((‖P₁ - P₃‖ + ‖P₂ - P₄‖) * ‖P₃ - P₄‖) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec exists_dialSlope_bounds))

/-- The norm of a triple with the first entry zero is at most the sum of the absolute values of
    the other two. -/
theorem norm_zero_triple_le (x y : ℝ) : ‖((0, x, y) : ℝ × ℝ × ℝ)‖ ≤ |x| + |y| := by
  rw [Prod.norm_mk, Prod.norm_mk, norm_zero, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

/-- The norm of a triple with the first two entries zero. -/
theorem norm_zero_zero_triple_le (x : ℝ) : ‖((0, 0, x) : ℝ × ℝ × ℝ)‖ ≤ |x| := by
  have h := norm_zero_triple_le 0 x
  rw [abs_zero, zero_add] at h
  exact h

/-! ## Section 3. The four-point bound of a function of two reals, and composites on a box -/

/-- A function of two reals with the four-point bound on a square, written with sums of
    absolute values. -/
def FourPt (f : ℝ → ℝ → ℝ) (J : Set ℝ) (C₁ C₂ : ℝ) : Prop :=
  ∀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ, a₁ ∈ J → a₂ ∈ J → a₃ ∈ J → a₄ ∈ J → b₁ ∈ J → b₂ ∈ J →
    b₃ ∈ J → b₄ ∈ J →
    |f a₁ b₁ - f a₂ b₂ - f a₃ b₃ + f a₄ b₄| ≤
      C₁ * (|a₁ - a₂ - a₃ + a₄| + |b₁ - b₂ - b₃ + b₄|) +
        C₂ * ((|a₁ - a₃| + |b₁ - b₃| + (|a₂ - a₄| + |b₂ - b₄|)) * (|a₃ - a₄| + |b₃ - b₄|))

/-- The slope in the radius at one `t` of `[0, 1]`, as a function of its two radii. -/
theorem fourPt_rcSlope {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    FourPt (fun a b ↦ rcSlope (t, a, b)) (Set.Icc (1 / 2 : ℝ) 3) slopeLip slopeMix := by
  intro a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄
  obtain ⟨-, hL, hM, -, h4⟩ := slope_spec
  have key := h4 (t, a₁, b₁) (t, a₂, b₂) (t, a₃, b₃) (t, a₄, b₄)
    (mem_slopeBox ht0 ht1 ha₁ hb₁) (mem_slopeBox ht0 ht1 ha₂ hb₂)
    (mem_slopeBox ht0 ht1 ha₃ hb₃) (mem_slopeBox ht0 ht1 ha₄ hb₄)
  have e0 : ((t, a₁, b₁) : ℝ × ℝ × ℝ) - (t, a₂, b₂) - (t, a₃, b₃) + (t, a₄, b₄) =
      (0, a₁ - a₂ - a₃ + a₄, b₁ - b₂ - b₃ + b₄) :=
    Prod.ext (show t - t - t + t = 0 by ring) rfl
  have e1 : ((t, a₁, b₁) : ℝ × ℝ × ℝ) - (t, a₃, b₃) = (0, a₁ - a₃, b₁ - b₃) :=
    Prod.ext (show t - t = 0 by ring) rfl
  have e2 : ((t, a₂, b₂) : ℝ × ℝ × ℝ) - (t, a₄, b₄) = (0, a₂ - a₄, b₂ - b₄) :=
    Prod.ext (show t - t = 0 by ring) rfl
  have e3 : ((t, a₃, b₃) : ℝ × ℝ × ℝ) - (t, a₄, b₄) = (0, a₃ - a₄, b₃ - b₄) :=
    Prod.ext (show t - t = 0 by ring) rfl
  rw [e0, e1, e2, e3] at key
  have n0 := norm_zero_triple_le (a₁ - a₂ - a₃ + a₄) (b₁ - b₂ - b₃ + b₄)
  have n1 := norm_zero_triple_le (a₁ - a₃) (b₁ - b₃)
  have n2 := norm_zero_triple_le (a₂ - a₄) (b₂ - b₄)
  have n3 := norm_zero_triple_le (a₃ - a₄) (b₃ - b₄)
  have t1 := mul_le_mul_of_nonneg_left n0 hL
  have t2 : (‖((0, a₁ - a₃, b₁ - b₃) : ℝ × ℝ × ℝ)‖ + ‖((0, a₂ - a₄, b₂ - b₄) : ℝ × ℝ × ℝ)‖) *
      ‖((0, a₃ - a₄, b₃ - b₄) : ℝ × ℝ × ℝ)‖ ≤
      (|a₁ - a₃| + |b₁ - b₃| + (|a₂ - a₄| + |b₂ - b₄|)) * (|a₃ - a₄| + |b₃ - b₄|) :=
    mul_le_mul (add_le_add n1 n2) n3 (norm_nonneg _)
      (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  have t3 := mul_le_mul_of_nonneg_left t2 hM
  exact key.trans (add_le_add t1 t3)

/-- `radialCorrection 1` at one `t` of `[0, 1]`, as a function of the radius. -/
theorem fourPt_radialCorrection {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    FourPt (fun a _ ↦ radialCorrection 1 (t, a)) (Set.Icc (1 / 2 : ℝ) 3) peakLip peakMix := by
  intro a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ha₁ ha₂ ha₃ ha₄ _ _ _ _
  have key := abs_radialCorrection_four_le ht0 ht1 ha₁ ha₂ ha₃ ha₄
  have t1 : peakLip * |a₁ - a₂ - a₃ + a₄| ≤
      peakLip * (|a₁ - a₂ - a₃ + a₄| + |b₁ - b₂ - b₃ + b₄|) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) peakLip_nonneg
  have t2 : (|a₁ - a₃| + |a₂ - a₄|) * |a₃ - a₄| ≤
      (|a₁ - a₃| + |b₁ - b₃| + (|a₂ - a₄| + |b₂ - b₄|)) * (|a₃ - a₄| + |b₃ - b₄|) :=
    mul_le_mul (by linarith [abs_nonneg (b₁ - b₃), abs_nonneg (b₂ - b₄)])
      (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
      (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  have t3 := mul_le_mul_of_nonneg_left t2 peakMix_nonneg
  exact key.trans (add_le_add t1 t3)

/-- The slope in the dial at one `(ν, t)` of `[0, 1] × [0, 1]`, as a function of the radius. -/
theorem fourPt_dialSlope {ν t : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    FourPt (fun a _ ↦ dialSlope (ν, t, a)) (Set.Icc (1 / 2 : ℝ) 3) dialLip dialMix := by
  intro a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ha₁ ha₂ ha₃ ha₄ _ _ _ _
  obtain ⟨-, hL, hM, -, h4⟩ := dial_spec
  have key := h4 (ν, t, a₁) (ν, t, a₂) (ν, t, a₃) (ν, t, a₄)
    (mem_dialBox hν0 hν1 ht0 ht1 ha₁) (mem_dialBox hν0 hν1 ht0 ht1 ha₂)
    (mem_dialBox hν0 hν1 ht0 ht1 ha₃) (mem_dialBox hν0 hν1 ht0 ht1 ha₄)
  have e0 : ((ν, t, a₁) : ℝ × ℝ × ℝ) - (ν, t, a₂) - (ν, t, a₃) + (ν, t, a₄) =
      (0, 0, a₁ - a₂ - a₃ + a₄) :=
    Prod.ext (show ν - ν - ν + ν = 0 by ring)
      (Prod.ext (show t - t - t + t = 0 by ring) rfl)
  have e1 : ((ν, t, a₁) : ℝ × ℝ × ℝ) - (ν, t, a₃) = (0, 0, a₁ - a₃) :=
    Prod.ext (show ν - ν = 0 by ring) (Prod.ext (show t - t = 0 by ring) rfl)
  have e2 : ((ν, t, a₂) : ℝ × ℝ × ℝ) - (ν, t, a₄) = (0, 0, a₂ - a₄) :=
    Prod.ext (show ν - ν = 0 by ring) (Prod.ext (show t - t = 0 by ring) rfl)
  have e3 : ((ν, t, a₃) : ℝ × ℝ × ℝ) - (ν, t, a₄) = (0, 0, a₃ - a₄) :=
    Prod.ext (show ν - ν = 0 by ring) (Prod.ext (show t - t = 0 by ring) rfl)
  rw [e0, e1, e2, e3] at key
  have n0 := norm_zero_zero_triple_le (a₁ - a₂ - a₃ + a₄)
  have n1 := norm_zero_zero_triple_le (a₁ - a₃)
  have n2 := norm_zero_zero_triple_le (a₂ - a₄)
  have n3 := norm_zero_zero_triple_le (a₃ - a₄)
  have t1 : dialLip * ‖((0, 0, a₁ - a₂ - a₃ + a₄) : ℝ × ℝ × ℝ)‖ ≤
      dialLip * (|a₁ - a₂ - a₃ + a₄| + |b₁ - b₂ - b₃ + b₄|) :=
    mul_le_mul_of_nonneg_left (n0.trans (le_add_of_nonneg_right (abs_nonneg _))) hL
  have t2 : (‖((0, 0, a₁ - a₃) : ℝ × ℝ × ℝ)‖ + ‖((0, 0, a₂ - a₄) : ℝ × ℝ × ℝ)‖) *
      ‖((0, 0, a₃ - a₄) : ℝ × ℝ × ℝ)‖ ≤
      (|a₁ - a₃| + |b₁ - b₃| + (|a₂ - a₄| + |b₂ - b₄|)) * (|a₃ - a₄| + |b₃ - b₄|) :=
    mul_le_mul (by linarith [abs_nonneg (b₁ - b₃), abs_nonneg (b₂ - b₄)])
      (n3.trans (le_add_of_nonneg_right (abs_nonneg _))) (norm_nonneg _)
      (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  have t3 := mul_le_mul_of_nonneg_left t2 hM
  exact key.trans (add_le_add t1 t3)

section Generic

variable {f : ℝ → ℝ → ℝ} {J : Set ℝ} {C₁ C₂ : ℝ}

/-- The Lipschitz bound of a function with the four-point bound. -/
theorem FourPt.abs_sub_le (hf : FourPt f J C₁ C₂) {a a' b b' : ℝ} (ha : a ∈ J) (ha' : a' ∈ J)
    (hb : b ∈ J) (hb' : b' ∈ J) : |f a b - f a' b'| ≤ C₁ * (|a - a'| + |b - b'|) := by
  have key := hf a a' a' a' b b' b' b' ha ha' ha' ha' hb hb' hb' hb'
  have e1 : f a b - f a' b' - f a' b' + f a' b' = f a b - f a' b' := by ring
  have e2 : a - a' - a' + a' = a - a' := by ring
  have e3 : b - b' - b' + b' = b - b' := by ring
  rw [e1, e2, e3] at key
  simp only [sub_self, abs_zero, add_zero, mul_zero] at key
  exact key

/-- The second difference at three points of a function with the four-point bound. -/
theorem FourPt.abs_second_le (hf : FourPt f J C₁ C₂) {a₁ a₀ a₂ b₁ b₀ b₂ : ℝ} (ha₁ : a₁ ∈ J)
    (ha₀ : a₀ ∈ J) (ha₂ : a₂ ∈ J) (hb₁ : b₁ ∈ J) (hb₀ : b₀ ∈ J) (hb₂ : b₂ ∈ J) :
    |f a₁ b₁ + f a₂ b₂ - 2 * f a₀ b₀| ≤
      C₁ * (|a₁ + a₂ - 2 * a₀| + |b₁ + b₂ - 2 * b₀|) +
        C₂ * ((|a₁ - a₀| + |b₁ - b₀| + (|a₀ - a₂| + |b₀ - b₂|)) * (|a₀ - a₂| + |b₀ - b₂|)) := by
  have key := hf a₁ a₀ a₀ a₂ b₁ b₀ b₀ b₂ ha₁ ha₀ ha₀ ha₂ hb₁ hb₀ hb₀ hb₂
  have e1 : f a₁ b₁ - f a₀ b₀ - f a₀ b₀ + f a₂ b₂ = f a₁ b₁ + f a₂ b₂ - 2 * f a₀ b₀ := by ring
  have e2 : a₁ - a₀ - a₀ + a₂ = a₁ + a₂ - 2 * a₀ := by ring
  have e3 : b₁ - b₀ - b₀ + b₂ = b₁ + b₂ - 2 * b₀ := by ring
  rw [e1, e2, e3] at key
  exact key

variable {D : ℕ} {r : ℝ}

/-- A constant function is Lipschitz on a box with the constant zero. -/
theorem lipOnBox_const (c : ℝ) : LipOnBox D r (fun _ : Fin D → ℝ ↦ c) 0 := by
  intro x x' _ _
  change |c - c| ≤ _
  simp only [sub_self, abs_zero, zero_mul, le_refl]

/-- **A composite with two functions that are Lipschitz on a box.** -/
theorem FourPt.lipOnBox_comp (hf : FourPt f J C₁ C₂) (hC₁ : 0 ≤ C₁) {Lp Lq : ℝ}
    {p q : (Fin D → ℝ) → ℝ}
    (hp : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → p x ∈ J)
    (hq : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → q x ∈ J)
    (hLp : LipOnBox D r p Lp) (hLq : LipOnBox D r q Lq) :
    LipOnBox D r (fun x ↦ f (p x) (q x)) (C₁ * (Lp + Lq)) := by
  intro x x' hx hx'
  have key := hf.abs_sub_le (hp x hx) (hp x' hx') (hq x hx) (hq x' hx')
  have h1 := hLp x x' hx hx'
  have h2 := hLq x x' hx hx'
  have t := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC₁
  change |f (p x) (q x) - f (p x') (q x')| ≤ _
  generalize Real.sqrt (∑ i, (x i - x' i) ^ 2) = d at h1 h2 t ⊢
  calc |f (p x) (q x) - f (p x') (q x')| ≤ C₁ * (|p x - p x'| + |q x - q x'|) := key
    _ ≤ C₁ * (Lp * d + Lq * d) := t
    _ = C₁ * (Lp + Lq) * d := by ring

/-- **The change between two frames of a composite, on a box.** For two pairs of functions
    `(p₁, q₁)` and `(p₀, q₀)` of the box with values in `J`: `p₀`, `q₀` Lipschitz with `Lp`,
    `Lq`, the differences `p₁ - p₀`, `q₁ - q₀` Lipschitz with `Λp`, `Λq` and at most `Sp`,
    `Sq`: the difference of the composites is Lipschitz with
    `C₁ (Λp + Λq) + C₂ (2 (Sp + Sq) (Lp + Lq))`. -/
theorem FourPt.lipOnBox_sub_comp (hf : FourPt f J C₁ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {Lp Lq Λp Λq Sp Sq : ℝ} {p₁ q₁ p₀ q₀ : (Fin D → ℝ) → ℝ}
    (hp₁ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → p₁ x ∈ J)
    (hq₁ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → q₁ x ∈ J)
    (hp₀ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → p₀ x ∈ J)
    (hq₀ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → q₀ x ∈ J)
    (hLp : LipOnBox D r p₀ Lp) (hLq : LipOnBox D r q₀ Lq)
    (hΛp : LipOnBox D r (fun x ↦ p₁ x - p₀ x) Λp) (hΛq : LipOnBox D r (fun x ↦ q₁ x - q₀ x) Λq)
    (hSp : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |p₁ x - p₀ x| ≤ Sp)
    (hSq : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |q₁ x - q₀ x| ≤ Sq) :
    LipOnBox D r (fun x ↦ f (p₁ x) (q₁ x) - f (p₀ x) (q₀ x))
      (C₁ * (Λp + Λq) + C₂ * (2 * (Sp + Sq) * (Lp + Lq))) := by
  intro x x' hx hx'
  have key := hf (p₁ x) (p₁ x') (p₀ x) (p₀ x') (q₁ x) (q₁ x') (q₀ x) (q₀ x') (hp₁ x hx)
    (hp₁ x' hx') (hp₀ x hx) (hp₀ x' hx') (hq₁ x hx) (hq₁ x' hx') (hq₀ x hx) (hq₀ x' hx')
  have h1 : |(p₁ x - p₀ x) - (p₁ x' - p₀ x')| ≤ Λp * Real.sqrt (∑ i, (x i - x' i) ^ 2) :=
    hΛp x x' hx hx'
  have h2 : |(q₁ x - q₀ x) - (q₁ x' - q₀ x')| ≤ Λq * Real.sqrt (∑ i, (x i - x' i) ^ 2) :=
    hΛq x x' hx hx'
  have h3 := hLp x x' hx hx'
  have h4 := hLq x x' hx hx'
  have s1 := hSp x hx
  have s2 := hSp x' hx'
  have s3 := hSq x hx
  have s4 := hSq x' hx'
  have e1 : p₁ x - p₁ x' - p₀ x + p₀ x' = (p₁ x - p₀ x) - (p₁ x' - p₀ x') := by ring
  have e2 : q₁ x - q₁ x' - q₀ x + q₀ x' = (q₁ x - q₀ x) - (q₁ x' - q₀ x') := by ring
  have e3 : f (p₁ x) (q₁ x) - f (p₀ x) (q₀ x) - (f (p₁ x') (q₁ x') - f (p₀ x') (q₀ x')) =
      f (p₁ x) (q₁ x) - f (p₁ x') (q₁ x') - f (p₀ x) (q₀ x) + f (p₀ x') (q₀ x') := by ring
  rw [e1, e2] at key
  change |f (p₁ x) (q₁ x) - f (p₀ x) (q₀ x) - (f (p₁ x') (q₁ x') - f (p₀ x') (q₀ x'))| ≤ _
  rw [e3]
  generalize Real.sqrt (∑ i, (x i - x' i) ^ 2) = d at h1 h2 h3 h4 ⊢
  have t1 : C₁ * (|(p₁ x - p₀ x) - (p₁ x' - p₀ x')| + |(q₁ x - q₀ x) - (q₁ x' - q₀ x')|) ≤
      C₁ * (Λp * d + Λq * d) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC₁
  have t2 : (|p₁ x - p₀ x| + |q₁ x - q₀ x| + (|p₁ x' - p₀ x'| + |q₁ x' - q₀ x'|)) *
      (|p₀ x - p₀ x'| + |q₀ x - q₀ x'|) ≤ (Sp + Sq + (Sp + Sq)) * (Lp * d + Lq * d) :=
    mul_le_mul (add_le_add (add_le_add s1 s3) (add_le_add s2 s4)) (add_le_add h3 h4)
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (by linarith [abs_nonneg (p₁ x - p₀ x), abs_nonneg (q₁ x - q₀ x)])
  have t3 := mul_le_mul_of_nonneg_left t2 hC₂
  calc |f (p₁ x) (q₁ x) - f (p₁ x') (q₁ x') - f (p₀ x) (q₀ x) + f (p₀ x') (q₀ x')|
      ≤ C₁ * (|(p₁ x - p₀ x) - (p₁ x' - p₀ x')| + |(q₁ x - q₀ x) - (q₁ x' - q₀ x')|) +
          C₂ * ((|p₁ x - p₀ x| + |q₁ x - q₀ x| + (|p₁ x' - p₀ x'| + |q₁ x' - q₀ x'|)) *
            (|p₀ x - p₀ x'| + |q₀ x - q₀ x'|)) := key
    _ ≤ C₁ * (Λp * d + Λq * d) + C₂ * ((Sp + Sq + (Sp + Sq)) * (Lp * d + Lq * d)) :=
        add_le_add t1 t3
    _ = (C₁ * (Λp + Λq) + C₂ * (2 * (Sp + Sq) * (Lp + Lq))) * d := by ring

/-- **A product of two functions that are Lipschitz and bounded on a box.** -/
theorem LipOnBox.mul_of_bounds {Lf Lg Mf Mg : ℝ} {u v : (Fin D → ℝ) → ℝ}
    (hu : LipOnBox D r u Lf) (hv : LipOnBox D r v Lg)
    (hMu : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |u x| ≤ Mf)
    (hMv : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |v x| ≤ Mg) :
    LipOnBox D r (fun x ↦ u x * v x) (Lf * Mg + Mf * Lg) := by
  intro x x' hx hx'
  have h1 := hu x x' hx hx'
  have h2 := hv x x' hx hx'
  have m1 := hMv x hx
  have m2 := hMu x' hx'
  have e : u x * v x - u x' * v x' = (u x - u x') * v x + u x' * (v x - v x') := by ring
  change |u x * v x - u x' * v x'| ≤ _
  rw [e]
  generalize Real.sqrt (∑ i, (x i - x' i) ^ 2) = d at h1 h2 ⊢
  have a1 : |(u x - u x') * v x| ≤ Lf * d * Mg := by
    rw [abs_mul]
    exact mul_le_mul h1 m1 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have a2 : |u x' * (v x - v x')| ≤ Mf * (Lg * d) := by
    rw [abs_mul]
    exact mul_le_mul m2 h2 (abs_nonneg _) ((abs_nonneg _).trans m2)
  calc |(u x - u x') * v x + u x' * (v x - v x')|
      ≤ |(u x - u x') * v x| + |u x' * (v x - v x')| := abs_add_le _ _
    _ ≤ Lf * d * Mg + Mf * (Lg * d) := add_le_add a1 a2
    _ = (Lf * Mg + Mf * Lg) * d := by ring

end Generic

/-! ## Section 4. The part of `peak` over two and three frames on a box -/

section Peak

variable {D : ℕ} {r : ℝ}

theorem one_mem_Icc : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 3 := ⟨by norm_num, by norm_num⟩

/-- **The supremum of the change of the part of `peak` between two radii.** -/
theorem abs_radialCorrection_sub_le_of_abs {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {a a' S : ℝ}
    (ha : a ∈ Set.Icc (1 / 2 : ℝ) 3) (ha' : a' ∈ Set.Icc (1 / 2 : ℝ) 3) (h : |a - a'| ≤ S) :
    |radialCorrection 1 (t, a) - radialCorrection 1 (t, a')| ≤ peakLip * S :=
  (abs_radialCorrection_sub_le ht0 ht1 ha ha').trans
    (mul_le_mul_of_nonneg_left h peakLip_nonneg)

/-- **THE CHANGE OF THE PART OF `peak` BETWEEN TWO FRAMES IS LIPSCHITZ ON THE BOX.** For two
    functions `p₁`, `p₀` of the box with values in `[1 / 2, 3]`: `p₀` Lipschitz with `L`,
    `p₁ - p₀` Lipschitz with `Λ` and at most `S`: the constant is
    `peakLip Λ + peakMix (2 S L)`. -/
theorem lipOnBox_radialCorrection_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {L Λ S : ℝ}
    {p₁ p₀ : (Fin D → ℝ) → ℝ}
    (hp₁ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → p₁ x ∈ Set.Icc (1 / 2 : ℝ) 3)
    (hp₀ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → p₀ x ∈ Set.Icc (1 / 2 : ℝ) 3)
    (hL : LipOnBox D r p₀ L) (hΛ : LipOnBox D r (fun x ↦ p₁ x - p₀ x) Λ)
    (hS : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |p₁ x - p₀ x| ≤ S) :
    LipOnBox D r (fun x ↦ radialCorrection 1 (t, p₁ x) - radialCorrection 1 (t, p₀ x))
      (peakLip * Λ + peakMix * (2 * S * L)) := by
  have h00 : LipOnBox D r (fun _ : Fin D → ℝ ↦ (1 : ℝ) - 1) 0 := lipOnBox_const _
  have hs0 : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |(1 : ℝ) - 1| ≤ 0 := fun _ _ ↦ by
    simp only [sub_self, abs_zero, le_refl]
  have key := (fourPt_radialCorrection ht0 ht1).lipOnBox_sub_comp peakLip_nonneg
    peakMix_nonneg (q₁ := fun _ ↦ (1 : ℝ)) (q₀ := fun _ ↦ (1 : ℝ)) hp₁
    (fun _ _ ↦ one_mem_Icc) hp₀ (fun _ _ ↦ one_mem_Icc) hL (lipOnBox_const 1) hΛ h00 hS hs0
  exact key.mono (le_of_eq (by ring))

/-- **THE SECOND DIFFERENCE OVER THREE FRAMES OF THE PART OF `peak` IS LIPSCHITZ ON THE BOX.**
    For three functions `p₁`, `p₂`, `p₀` of the box with values in `[1 / 2, 3]`: `p₁`, `p₀`
    Lipschitz with `L`, `p₁ - p₀` and `p₂ - p₀` Lipschitz with `Λ` and at most `S`,
    `p₁ + p₂ - 2 p₀` Lipschitz with `Λ₂` and at most `S₂`. -/
theorem lipOnBox_radialCorrection_add_sub_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {L Λ S Λ₂ S₂ : ℝ} {p₁ p₂ p₀ : (Fin D → ℝ) → ℝ}
    (hp₁ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → p₁ x ∈ Set.Icc (1 / 2 : ℝ) 3)
    (hp₂ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → p₂ x ∈ Set.Icc (1 / 2 : ℝ) 3)
    (hp₀ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → p₀ x ∈ Set.Icc (1 / 2 : ℝ) 3)
    (hL₁ : LipOnBox D r p₁ L) (hL₀ : LipOnBox D r p₀ L)
    (hΛ₁ : LipOnBox D r (fun x ↦ p₁ x - p₀ x) Λ) (hΛ₂' : LipOnBox D r (fun x ↦ p₂ x - p₀ x) Λ)
    (hS₁ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |p₁ x - p₀ x| ≤ S)
    (hS₂' : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |p₂ x - p₀ x| ≤ S)
    (hΛ₂ : LipOnBox D r (fun x ↦ p₁ x + p₂ x - 2 * p₀ x) Λ₂)
    (hS₂ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |p₁ x + p₂ x - 2 * p₀ x| ≤ S₂) :
    LipOnBox D r
      (fun x ↦ radialCorrection 1 (t, p₁ x) + radialCorrection 1 (t, p₂ x) -
        2 * radialCorrection 1 (t, p₀ x))
      (Λ₂ * slopeSup + S₂ * (slopeLip * (L + L)) +
        (Λ * (slopeLip * (2 * S)) +
          S * (slopeLip * (2 * Λ) + slopeMix * (2 * (2 * S) * (L + L))))) := by
  obtain ⟨-, hC₁, hC₂, hsup, -⟩ := slope_spec
  have hΓ := fourPt_rcSlope ht0 ht1
  have hG : LipOnBox D r (fun x ↦ rcSlope (t, p₁ x, p₀ x)) (slopeLip * (L + L)) :=
    hΓ.lipOnBox_comp hC₁ hp₁ hp₀ hL₁ hL₀
  have hGs : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |rcSlope (t, p₁ x, p₀ x)| ≤ slopeSup := fun x hx ↦
    hsup _ (mem_slopeBox ht0 ht1 (hp₁ x hx) (hp₀ x hx))
  have hd21 : LipOnBox D r (fun x ↦ p₂ x - p₁ x) (Λ + Λ) :=
    LipOnBox.congr_on_box (LipOnBox.sub hΛ₂' hΛ₁)
      (fun x _ ↦ show p₂ x - p₁ x = (p₂ x - p₀ x) - (p₁ x - p₀ x) by ring)
  have hS21 : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |p₂ x - p₁ x| ≤ 2 * S :=
    fun x hx ↦ by
      have h1 := abs_le.mp (hS₁ x hx)
      have h2 := abs_le.mp (hS₂' x hx)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h00 : LipOnBox D r (fun x ↦ p₀ x - p₀ x) 0 := fun x x' _ _ ↦ by
    change |p₀ x - p₀ x - (p₀ x' - p₀ x')| ≤ _
    simp only [sub_self, abs_zero, zero_mul, le_refl]
  have hs0 : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |p₀ x - p₀ x| ≤ 0 := fun x _ ↦ by
    simp only [sub_self, abs_zero, le_refl]
  have hH : LipOnBox D r (fun x ↦ rcSlope (t, p₂ x, p₀ x) - rcSlope (t, p₁ x, p₀ x))
      (slopeLip * ((Λ + Λ) + 0) + slopeMix * (2 * (2 * S + 0) * (L + L))) :=
    hΓ.lipOnBox_sub_comp hC₁ hC₂ hp₂ hp₀ hp₁ hp₀ hL₁ hL₀ hd21 h00 hS21 hs0
  have hHs : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |rcSlope (t, p₂ x, p₀ x) - rcSlope (t, p₁ x, p₀ x)| ≤ slopeLip * (2 * S) :=
    fun x hx ↦ by
      have h := hΓ.abs_sub_le (hp₂ x hx) (hp₁ x hx) (hp₀ x hx) (hp₀ x hx)
      simp only [sub_self, abs_zero, add_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hS21 x hx) hC₁)
  have hA := LipOnBox.mul_of_bounds hΛ₂ hG hS₂ hGs
  have hB := LipOnBox.mul_of_bounds hΛ₂' hH hS₂' hHs
  refine (LipOnBox.congr_on_box (LipOnBox.add hA hB) (fun x _ ↦ ?_)).mono (le_of_eq (by ring))
  have e1 := radialCorrection_sub_eq_slope t (p₁ x) (p₀ x)
  have e2 := radialCorrection_sub_eq_slope t (p₂ x) (p₀ x)
  change radialCorrection 1 (t, p₁ x) + radialCorrection 1 (t, p₂ x) -
      2 * radialCorrection 1 (t, p₀ x) =
    (p₁ x + p₂ x - 2 * p₀ x) * rcSlope (t, p₁ x, p₀ x) +
      (p₂ x - p₀ x) * (rcSlope (t, p₂ x, p₀ x) - rcSlope (t, p₁ x, p₀ x))
  linear_combination e1 + e2

end Peak

/-! ## Section 5. The dial of the part of `peak` over one, two and three frames on a box -/

section Dial

variable {D : ℕ} {r : ℝ}

/-- **THE DIAL OF THE PART OF `peak` AT ONE FRAME IS LIPSCHITZ ON THE BOX.** For a function
    `p` of the box (the radius at the chart vector) and a function `ray` (the radius at the
    dilated chart vector less the radius), `p` and `p + ray` with values in `[1 / 2, 3]`, `p`
    Lipschitz with `L`, `ray` Lipschitz with `lam` and at most `sig`. -/
theorem lipOnBox_dial {ν t : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {L lam sig : ℝ} {p ray : (Fin D → ℝ) → ℝ}
    (hp : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → p x ∈ Set.Icc (1 / 2 : ℝ) 3)
    (hq : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → p x + ray x ∈ Set.Icc (1 / 2 : ℝ) 3)
    (hL : LipOnBox D r p L) (hlam : LipOnBox D r ray lam)
    (hsig : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |ray x| ≤ sig) :
    LipOnBox D r
      (fun x ↦ ray x * rcSlope (t, p x + ray x, p x) - (ν - 1) * dialSlope (ν, t, p x))
      (lam * slopeSup + sig * (slopeLip * ((L + lam) + L)) +
        |ν - 1| * (dialLip * (L + 0))) := by
  obtain ⟨-, hC₁, -, hsup, -⟩ := slope_spec
  obtain ⟨-, hD₁, -, -, -⟩ := dial_spec
  have hΓ := fourPt_rcSlope ht0 ht1
  have hΞ := fourPt_dialSlope hν0 hν1 ht0 ht1
  have hLq : LipOnBox D r (fun x ↦ p x + ray x) (L + lam) := LipOnBox.add hL hlam
  have hG : LipOnBox D r (fun x ↦ rcSlope (t, p x + ray x, p x)) (slopeLip * ((L + lam) + L)) :=
    hΓ.lipOnBox_comp hC₁ hq hp hLq hL
  have hGs : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |rcSlope (t, p x + ray x, p x)| ≤ slopeSup := fun x hx ↦
    hsup _ (mem_slopeBox ht0 ht1 (hq x hx) (hp x hx))
  have hA := LipOnBox.mul_of_bounds hlam hG hsig hGs
  have hX : LipOnBox D r (fun x ↦ dialSlope (ν, t, p x)) (dialLip * (L + 0)) :=
    hΞ.lipOnBox_comp hD₁ (q := fun _ ↦ (1 : ℝ)) hp (fun _ _ ↦ one_mem_Icc) hL
      (lipOnBox_const 1)
  exact LipOnBox.sub hA (LipOnBox.const_mul hX (ν - 1))

/-- **THE CHANGE BETWEEN TWO FRAMES OF THE DIAL OF THE PART OF `peak` IS LIPSCHITZ ON THE
    BOX.** For the radii `p₁`, `p₀` and the rays `ray₁`, `ray₀` at two frames: the radii
    Lipschitz with `L`, the rays Lipschitz with `lam`, `ray₀` at most `sig`, `p₁ - p₀`
    Lipschitz with `Λ` and at most `S`, `ray₁ - ray₀` Lipschitz with `lamd` and at most
    `sigd`. -/
theorem lipOnBox_dial_frame_sub {ν t : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {L lam sig Λ S lamd sigd : ℝ} {p₁ p₀ ray₁ ray₀ : (Fin D → ℝ) → ℝ}
    (hp₁ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → p₁ x ∈ Set.Icc (1 / 2 : ℝ) 3)
    (hp₀ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → p₀ x ∈ Set.Icc (1 / 2 : ℝ) 3)
    (hq₁ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      p₁ x + ray₁ x ∈ Set.Icc (1 / 2 : ℝ) 3)
    (hq₀ : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      p₀ x + ray₀ x ∈ Set.Icc (1 / 2 : ℝ) 3)
    (hL₁ : LipOnBox D r p₁ L) (hL₀ : LipOnBox D r p₀ L)
    (hlam₁ : LipOnBox D r ray₁ lam) (hlam₀ : LipOnBox D r ray₀ lam)
    (hsig : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |ray₀ x| ≤ sig)
    (hΛ : LipOnBox D r (fun x ↦ p₁ x - p₀ x) Λ)
    (hS : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |p₁ x - p₀ x| ≤ S)
    (hlamd : LipOnBox D r (fun x ↦ ray₁ x - ray₀ x) lamd)
    (hsigd : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |ray₁ x - ray₀ x| ≤ sigd) :
    LipOnBox D r
      (fun x ↦ (ray₁ x * rcSlope (t, p₁ x + ray₁ x, p₁ x) -
          (ν - 1) * dialSlope (ν, t, p₁ x)) -
        (ray₀ x * rcSlope (t, p₀ x + ray₀ x, p₀ x) - (ν - 1) * dialSlope (ν, t, p₀ x)))
      (lamd * slopeSup + sigd * (slopeLip * ((L + lam) + L)) +
        (lam * (slopeLip * ((S + sigd) + S)) +
          sig * (slopeLip * ((Λ + lamd) + Λ) +
            slopeMix * (2 * ((S + sigd) + S) * ((L + lam) + L)))) +
        |ν - 1| * (dialLip * (Λ + 0) + dialMix * (2 * (S + 0) * (L + 0)))) := by
  obtain ⟨-, hC₁, hC₂, hsup, -⟩ := slope_spec
  obtain ⟨-, hD₁, hD₂, -, -⟩ := dial_spec
  have hΓ := fourPt_rcSlope ht0 ht1
  have hΞ := fourPt_dialSlope hν0 hν1 ht0 ht1
  have hLq₁ : LipOnBox D r (fun x ↦ p₁ x + ray₁ x) (L + lam) := LipOnBox.add hL₁ hlam₁
  have hLq₀ : LipOnBox D r (fun x ↦ p₀ x + ray₀ x) (L + lam) := LipOnBox.add hL₀ hlam₀
  -- the slope at the moved frame
  have hG : LipOnBox D r (fun x ↦ rcSlope (t, p₁ x + ray₁ x, p₁ x))
      (slopeLip * ((L + lam) + L)) := hΓ.lipOnBox_comp hC₁ hq₁ hp₁ hLq₁ hL₁
  have hGs : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |rcSlope (t, p₁ x + ray₁ x, p₁ x)| ≤ slopeSup := fun x hx ↦
    hsup _ (mem_slopeBox ht0 ht1 (hq₁ x hx) (hp₁ x hx))
  have hA := LipOnBox.mul_of_bounds hlamd hG hsigd hGs
  -- the change of the slope between the frames
  have hΛq : LipOnBox D r (fun x ↦ (p₁ x + ray₁ x) - (p₀ x + ray₀ x)) (Λ + lamd) :=
    LipOnBox.congr_on_box (LipOnBox.add hΛ hlamd)
      (fun x _ ↦ show (p₁ x + ray₁ x) - (p₀ x + ray₀ x) =
        (p₁ x - p₀ x) + (ray₁ x - ray₀ x) by ring)
  have hSq : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |(p₁ x + ray₁ x) - (p₀ x + ray₀ x)| ≤ S + sigd := fun x hx ↦ by
    have e : (p₁ x + ray₁ x) - (p₀ x + ray₀ x) = (p₁ x - p₀ x) + (ray₁ x - ray₀ x) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (hS x hx) (hsigd x hx))
  have hH : LipOnBox D r
      (fun x ↦ rcSlope (t, p₁ x + ray₁ x, p₁ x) - rcSlope (t, p₀ x + ray₀ x, p₀ x))
      (slopeLip * ((Λ + lamd) + Λ) + slopeMix * (2 * ((S + sigd) + S) * ((L + lam) + L))) :=
    hΓ.lipOnBox_sub_comp hC₁ hC₂ hq₁ hp₁ hq₀ hp₀ hLq₀ hL₀ hΛq hΛ hSq hS
  have hHs : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) →
      |rcSlope (t, p₁ x + ray₁ x, p₁ x) - rcSlope (t, p₀ x + ray₀ x, p₀ x)| ≤
        slopeLip * ((S + sigd) + S) := fun x hx ↦
    (hΓ.abs_sub_le (hq₁ x hx) (hq₀ x hx) (hp₁ x hx) (hp₀ x hx)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hSq x hx) (hS x hx)) hC₁)
  have hB := LipOnBox.mul_of_bounds hlam₀ hH hsig hHs
  -- the slope in the dial
  have h00 : LipOnBox D r (fun _ : Fin D → ℝ ↦ (1 : ℝ) - 1) 0 := lipOnBox_const _
  have hs0 : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc (-r) r) → |(1 : ℝ) - 1| ≤ 0 := fun _ _ ↦ by
    simp only [sub_self, abs_zero, le_refl]
  have hX : LipOnBox D r (fun x ↦ dialSlope (ν, t, p₁ x) - dialSlope (ν, t, p₀ x))
      (dialLip * (Λ + 0) + dialMix * (2 * (S + 0) * (L + 0))) :=
    hΞ.lipOnBox_sub_comp hD₁ hD₂ (q₁ := fun _ ↦ (1 : ℝ)) (q₀ := fun _ ↦ (1 : ℝ)) hp₁
      (fun _ _ ↦ one_mem_Icc) hp₀ (fun _ _ ↦ one_mem_Icc) hL₀ (lipOnBox_const 1) hΛ h00 hS hs0
  have hC := LipOnBox.const_mul hX (ν - 1)
  refine LipOnBox.congr_on_box (LipOnBox.sub (LipOnBox.add hA hB) hC) (fun x _ ↦ ?_)
  ring

/-- **THE SECOND DIFFERENCE OVER THREE FRAMES OF THE DIAL OF THE PART OF `peak`, AT ONE
    POINT.** For the radii `p₁`, `p₂`, `p₀` and the rays `ρ₁`, `ρ₂`, `ρ₀` at three frames:
    `|ρ₀| ≤ sig`, `|ρ₁ - ρ₀|, |ρ₂ - ρ₀| ≤ sigd`, `|ρ₁ + ρ₂ - 2 ρ₀| ≤ sig₂`,
    `|p₁ - p₀|, |p₂ - p₀| ≤ S`, `|p₁ + p₂ - 2 p₀| ≤ S₂`. -/
theorem abs_dial_add_sub_two_le {ν t : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {p₁ p₂ p₀ ρ₁ ρ₂ ρ₀ S S₂ sig sigd sig₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc (1 / 2 : ℝ) 3) (hp₂ : p₂ ∈ Set.Icc (1 / 2 : ℝ) 3)
    (hp₀ : p₀ ∈ Set.Icc (1 / 2 : ℝ) 3) (hq₁ : p₁ + ρ₁ ∈ Set.Icc (1 / 2 : ℝ) 3)
    (hq₂ : p₂ + ρ₂ ∈ Set.Icc (1 / 2 : ℝ) 3) (hq₀ : p₀ + ρ₀ ∈ Set.Icc (1 / 2 : ℝ) 3)
    (hsig : |ρ₀| ≤ sig) (hsig₁ : |ρ₁ - ρ₀| ≤ sigd) (hsig₂' : |ρ₂ - ρ₀| ≤ sigd)
    (hsig₂ : |ρ₁ + ρ₂ - 2 * ρ₀| ≤ sig₂) (hS₁ : |p₁ - p₀| ≤ S) (hS₂' : |p₂ - p₀| ≤ S)
    (hS₂ : |p₁ + p₂ - 2 * p₀| ≤ S₂) :
    |(ρ₁ * rcSlope (t, p₁ + ρ₁, p₁) - (ν - 1) * dialSlope (ν, t, p₁)) +
        (ρ₂ * rcSlope (t, p₂ + ρ₂, p₂) - (ν - 1) * dialSlope (ν, t, p₂)) -
        2 * (ρ₀ * rcSlope (t, p₀ + ρ₀, p₀) - (ν - 1) * dialSlope (ν, t, p₀))| ≤
      sig * (slopeLip * (S₂ + sig₂ + S₂) +
          slopeMix * ((S + sigd + S + (S + sigd + S)) * (S + sigd + S))) +
        slopeSup * sig₂ + 2 * (sigd * (slopeLip * (S + sigd + S))) +
        |ν - 1| * (dialLip * S₂ + dialMix * ((S + S) * S)) := by
  obtain ⟨hC₀, hC₁, hC₂, hsup, -⟩ := slope_spec
  obtain ⟨-, hD₁, hD₂, -, -⟩ := dial_spec
  have hΓ := fourPt_rcSlope ht0 ht1
  have hΞ := fourPt_dialSlope hν0 hν1 ht0 ht1
  have hS0 : 0 ≤ S := (abs_nonneg _).trans hS₁
  have hd0 : 0 ≤ sigd := (abs_nonneg _).trans hsig₁
  have hsig0 : 0 ≤ sig := (abs_nonneg _).trans hsig
  -- the radii at the dilated chart vector
  have q12 : |(p₁ + ρ₁) + (p₂ + ρ₂) - 2 * (p₀ + ρ₀)| ≤ S₂ + sig₂ := by
    have e : (p₁ + ρ₁) + (p₂ + ρ₂) - 2 * (p₀ + ρ₀) =
        (p₁ + p₂ - 2 * p₀) + (ρ₁ + ρ₂ - 2 * ρ₀) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add hS₂ hsig₂)
  have q1 : |(p₁ + ρ₁) - (p₀ + ρ₀)| ≤ S + sigd := by
    have e : (p₁ + ρ₁) - (p₀ + ρ₀) = (p₁ - p₀) + (ρ₁ - ρ₀) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add hS₁ hsig₁)
  have q2 : |(p₂ + ρ₂) - (p₀ + ρ₀)| ≤ S + sigd := by
    have e : (p₂ + ρ₂) - (p₀ + ρ₀) = (p₂ - p₀) + (ρ₂ - ρ₀) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add hS₂' hsig₂')
  have q2' : |(p₀ + ρ₀) - (p₂ + ρ₂)| ≤ S + sigd := by
    rw [abs_sub_comm]
    exact q2
  have hS₂'' : |p₀ - p₂| ≤ S := by
    rw [abs_sub_comm]
    exact hS₂'
  -- the slopes in the radius
  have B2 : |rcSlope (t, p₁ + ρ₁, p₁) + rcSlope (t, p₂ + ρ₂, p₂) -
      2 * rcSlope (t, p₀ + ρ₀, p₀)| ≤
      slopeLip * (S₂ + sig₂ + S₂) +
        slopeMix * ((S + sigd + S + (S + sigd + S)) * (S + sigd + S)) :=
    (hΓ.abs_second_le hq₁ hq₀ hq₂ hp₁ hp₀ hp₂).trans
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add q12 hS₂) hC₁)
        (mul_le_mul_of_nonneg_left
          (mul_le_mul (add_le_add (add_le_add q1 hS₁) (add_le_add q2' hS₂''))
            (add_le_add q2' hS₂'') (add_nonneg (abs_nonneg _) (abs_nonneg _))
            (by linarith)) hC₂))
  have B1 : |rcSlope (t, p₁ + ρ₁, p₁) - rcSlope (t, p₀ + ρ₀, p₀)| ≤
      slopeLip * (S + sigd + S) :=
    (hΓ.abs_sub_le hq₁ hq₀ hp₁ hp₀).trans
      (mul_le_mul_of_nonneg_left (add_le_add q1 hS₁) hC₁)
  have B1' : |rcSlope (t, p₂ + ρ₂, p₂) - rcSlope (t, p₀ + ρ₀, p₀)| ≤
      slopeLip * (S + sigd + S) :=
    (hΓ.abs_sub_le hq₂ hq₀ hp₂ hp₀).trans
      (mul_le_mul_of_nonneg_left (add_le_add q2 hS₂') hC₁)
  have B0 : |rcSlope (t, p₀ + ρ₀, p₀)| ≤ slopeSup :=
    hsup _ (mem_slopeBox ht0 ht1 hq₀ hp₀)
  -- the slope in the dial
  have X2 : |dialSlope (ν, t, p₁) + dialSlope (ν, t, p₂) - 2 * dialSlope (ν, t, p₀)| ≤
      dialLip * S₂ + dialMix * ((S + S) * S) := by
    have h := hΞ.abs_second_le hp₁ hp₀ hp₂ one_mem_Icc one_mem_Icc one_mem_Icc
    have e : (1 : ℝ) + 1 - 2 * 1 = 0 := by norm_num
    rw [e] at h
    simp only [sub_self, abs_zero, add_zero] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hS₂ hD₁)
      (mul_le_mul_of_nonneg_left
        (mul_le_mul (add_le_add hS₁ hS₂'') hS₂'' (abs_nonneg _) (by linarith)) hD₂))
  -- the five products
  generalize rcSlope (t, p₁ + ρ₁, p₁) = G₁ at B2 B1 ⊢
  generalize rcSlope (t, p₂ + ρ₂, p₂) = G₂ at B2 B1' ⊢
  generalize rcSlope (t, p₀ + ρ₀, p₀) = G₀ at B2 B1 B1' B0 ⊢
  generalize dialSlope (ν, t, p₁) = X₁ at X2 ⊢
  generalize dialSlope (ν, t, p₂) = Y₂ at X2 ⊢
  generalize dialSlope (ν, t, p₀) = X₀ at X2 ⊢
  have P1 : |ρ₀ * (G₁ + G₂ - 2 * G₀)| ≤ sig * (slopeLip * (S₂ + sig₂ + S₂) +
      slopeMix * ((S + sigd + S + (S + sigd + S)) * (S + sigd + S))) := by
    rw [abs_mul]
    exact mul_le_mul hsig B2 (abs_nonneg _) hsig0
  have P2 : |G₀ * (ρ₁ + ρ₂ - 2 * ρ₀)| ≤ slopeSup * sig₂ := by
    rw [abs_mul]
    exact mul_le_mul B0 hsig₂ (abs_nonneg _) hC₀
  have P3 : |(ρ₁ - ρ₀) * (G₁ - G₀)| ≤ sigd * (slopeLip * (S + sigd + S)) := by
    rw [abs_mul]
    exact mul_le_mul hsig₁ B1 (abs_nonneg _) hd0
  have P4 : |(ρ₂ - ρ₀) * (G₂ - G₀)| ≤ sigd * (slopeLip * (S + sigd + S)) := by
    rw [abs_mul]
    exact mul_le_mul hsig₂' B1' (abs_nonneg _) hd0
  have P5 : |(ν - 1) * (X₁ + Y₂ - 2 * X₀)| ≤
      |ν - 1| * (dialLip * S₂ + dialMix * ((S + S) * S)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left X2 (abs_nonneg _)
  have e : (ρ₁ * G₁ - (ν - 1) * X₁) + (ρ₂ * G₂ - (ν - 1) * Y₂) -
      2 * (ρ₀ * G₀ - (ν - 1) * X₀) =
      ρ₀ * (G₁ + G₂ - 2 * G₀) + G₀ * (ρ₁ + ρ₂ - 2 * ρ₀) + (ρ₁ - ρ₀) * (G₁ - G₀) +
        (ρ₂ - ρ₀) * (G₂ - G₀) - (ν - 1) * (X₁ + Y₂ - 2 * X₀) := by ring
  rw [e]
  have a1 := abs_le.mp P1
  have a2 := abs_le.mp P2
  have a3 := abs_le.mp P3
  have a4 := abs_le.mp P4
  have a5 := abs_le.mp P5
  exact abs_le.mpr ⟨by linarith [a1.1, a2.1, a3.1, a4.1, a5.2],
    by linarith [a1.2, a2.2, a3.2, a4.2, a5.1]⟩

end Dial

end

end Aperanton.SlopesOfThePartOfPeakInTheRadiusAndTheDialAndTheirCompositesOnABox4D
