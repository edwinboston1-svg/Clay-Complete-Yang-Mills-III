/-
  Aperanton.ClassAverageOnSU2WithTheClassWeightsComparedByTheirVariance4D
  The class average on SU(2) with the class weights compared by their variance, and the
  covariance bound in the frame of the test direction that it gives. For `t ≥ 0` with `3 t² ≥ 1`
  and a chordal-Lipschitz `ψ`, the covariance of `ψ` with the coordinate `sc` under the tilt
  `kp · sc + pr B₀` is at most that of `sc + excT t B₀`,
  `excT t B₀ g = (π/2 - arccos |sc g| - |sc g|) + t √(qn B₀) · sc g ²`.
-/
import Aperanton.TiltedMeansUnderAVarianceBoundOfTheTiltingFunction
import Aperanton.TiltedVarianceOfTheTransverseCoordinateOnAClassOfSU24D

set_option linter.style.header false

/-!
# The class average on SU(2) with the class weights compared by their variance

## What it binds
Root 1529's `cw`, `cnum`, `cavg`, `cavg_conj`, `cavg_neg`, `cavg_refl_ge`, `meridianA`, `exc`,
`dens`, `integral_cnum_mul`, `integral_cw_mul` and the proofs of its `meridianA`, `meridian`,
`frame_cov_le`; root 1527's `fold_cov_le`; root 1528's diagonal members, reflection and chords;
root 1526's `exists_midrange`; `tilt_change_le_var` of
`Aperanton.TiltedMeansUnderAVarianceBoundOfTheTiltingFunction`;
`tco`, `class_var_le` of
`Aperanton.TiltedVarianceOfTheTransverseCoordinateOnAClassOfSU24D`.

## The statement it supplies
Root 1529's `frame_cov_le` reduces the covariance of a chordal-Lipschitz function with the
coordinate to that of the class function `sc + exc B₀`, where the term `√(qn B₀) · sc²` of
`exc B₀` pays for the change of the class weights between two classes; there the change of a
class mean is bounded by the oscillation of the function on the class times the supremum of the
class coordinate. Here that change is bounded by the oscillation times the standard deviation
of the class coordinate under the tilted class laws, at most `2 √(qn B₀) / √3`, and the term
becomes `t √(qn B₀) · sc²` for every `t ≥ 1/√3`. `frame_cov_le_var` is the first step of
`frameCov_of_num5` in
`Aperanton.ColdWindowOfSU2UpTo157ThousandthsByTheVarianceOfTheClassWeights4D`,
with `t = 3/5`; its right side is evaluated by `frame_bound_var` of
`Aperanton.OneLinkCovarianceBoundOfSU2WithTheClassWeightsComparedByTheirVariance4D`.

## What it proves
* `class_tilt_var_le`: for `QShape B₀`, `pr B₀ 1 = 0` and every real `r`, the function
  `β k = pr B₀ (k t k⁻¹)` has `∫ e · ∫ β² e - (∫ β e)² ≤ (4/3) qn B₀ (∫ e)²`, `e = exp (r β)`.
* `meridianA_var`: for `t ≥ 0`, `3 t² ≥ 1` and `sin θ₂ ≥ 0`, the class averages at the diagonal
  members of angles `θ₁`, `θ₂` differ by at most their chord plus
  `|sin θ₁ - sin θ₂| · sin θ₂ · t · 2 √(qn B₀)`.
* `meridian_var`: for `sin θ₁ ≥ 0`, `sin θ₂ ≥ 0`, the two class averages differ in absolute
  value by at most `|θ₁ - θ₂| + t √(qn B₀) |cos² θ₁ - cos² θ₂|`.
* `excT`, `excT_conj`, `excT_refl`, `excT_eq`, `bm_excT`: the excess with the factor `t`; it is
  a class function, even under the reflection, equal to
  `(1 - t) (π/2 - arccos |sc| - |sc|) + t · exc B₀`, bounded and measurable.
* `frame_cov_le_var`: for `QShape B₀`, `pr B₀ 1 = 0`, `kp ≥ 0`, `t ≥ 0`, `3 t² ≥ 1` and a
  measurable `ψ` with `|ψ x - ψ y| ≤ su2ChordDist x y`:
  `∫ d · ∫ ψ sc d - ∫ ψ d · ∫ sc d ≤ ∫ d · ∫ (sc + excT t B₀) sc d - ∫ (sc + excT t B₀) d · ∫ sc d`,
  `d = dens B₀ kp`.

## How it is proved
The class coordinate of the tilt is `√(qn B₀) · tco u` for the polar member `u` of `B₀`, of
trace zero when `qn B₀ > 0`, so `class_var_le` gives its tilted variance. The proofs of root
1529 are followed line by line, with `tilt_change_le_var` in the place of `tilt_change_le`; when
`qn B₀ = 0` the class weights do not change and `meridianA` of root 1529 is the statement.

## From which hypotheses
As named in each statement.

## The domain of the theorems
SU(2) with its fundamental character and probability Haar measure.
-/

set_option autoImplicit false

namespace Aperanton.ClassAverageOnSU2WithTheClassWeightsComparedByTheirVariance4D

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.TiltedMeansUnderAVarianceBoundOfTheTiltingFunction
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.LawOfTheTransverseCoordinateOnTheClassOfTraceZeroOfSU24D
open Aperanton.TiltedVarianceOfTheTransverseCoordinateOnAClassOfSU24D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D (abs_pr_le)
open Aperanton.FoldingBoundOfACovarianceUnderAMeasurePreservingInvolution (fold_cov_le)

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

variable {B₀ : Matrix (Fin 2) (Fin 2) ℂ}

/-! ### The tilted variance of the class coordinate of a tilt -/

/-- **The tilted variance of the class coordinate.** For a tilt `pr B₀` with `pr B₀ 1 = 0`, the
function `k ↦ pr B₀ (k t k⁻¹)` on SU(2), `t` the diagonal member of trace zero, has under every
weight `exp (r ·)` a variance at most `(4/3) qn B₀`, in integrals with no division. -/
theorem class_tilt_var_le (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) (r : ℝ) :
    (∫ k, Real.exp (r * pr B₀ (k * tracelessRef * k⁻¹)) ∂μH) *
          (∫ k, pr B₀ (k * tracelessRef * k⁻¹) * pr B₀ (k * tracelessRef * k⁻¹) *
            Real.exp (r * pr B₀ (k * tracelessRef * k⁻¹)) ∂μH) -
        (∫ k, pr B₀ (k * tracelessRef * k⁻¹) *
          Real.exp (r * pr B₀ (k * tracelessRef * k⁻¹)) ∂μH) ^ 2 ≤
      4 / 3 * qn B₀ * (∫ k, Real.exp (r * pr B₀ (k * tracelessRef * k⁻¹)) ∂μH) ^ 2 := by
  obtain ⟨ϱ, u, hϱ0, hϱ2, hBu⟩ := exists_polar hB
  have hpr : ∀ g, pr B₀ g = ϱ * χ (u * g) := fun g ↦ by rw [hBu, pr_smul, pr_rho]
  have hβ : ∀ k, pr B₀ (k * tracelessRef * k⁻¹) = ϱ * tco u k := fun k ↦ by
    rw [hpr]
    rfl
  have ee : ∀ k, Real.exp (r * (ϱ * tco u k)) = Real.exp (r * ϱ * tco u k) := fun k ↦ by
    congr 1
    ring
  have e0 : ∫ k, Real.exp (r * pr B₀ (k * tracelessRef * k⁻¹)) ∂μH =
      ∫ k, Real.exp (r * ϱ * tco u k) ∂μH := by
    congr 1
    funext k
    rw [hβ, ee]
  have e1 : ∫ k, pr B₀ (k * tracelessRef * k⁻¹) *
        Real.exp (r * pr B₀ (k * tracelessRef * k⁻¹)) ∂μH =
      ϱ * ∫ k, tco u k * Real.exp (r * ϱ * tco u k) ∂μH := by
    rw [← integral_const_mul]
    congr 1
    funext k
    rw [hβ, ee]
    ring
  have e2 : ∫ k, pr B₀ (k * tracelessRef * k⁻¹) * pr B₀ (k * tracelessRef * k⁻¹) *
        Real.exp (r * pr B₀ (k * tracelessRef * k⁻¹)) ∂μH =
      ϱ ^ 2 * ∫ k, tco u k * tco u k * Real.exp (r * ϱ * tco u k) ∂μH := by
    rw [← integral_const_mul]
    congr 1
    funext k
    rw [hβ, ee]
    ring
  rw [e0, e1, e2, ← hϱ2]
  rcases hϱ0.eq_or_lt with h0 | hpos
  · rw [← h0]
    norm_num
  · have hχu : χ u = 0 := by
      have h1 := hpr 1
      rw [hB1, mul_one] at h1
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact absurd h2 hpos.ne'
      · exact h2
    have hv := class_var_le hχu (r * ϱ)
    have h := mul_le_mul_of_nonneg_left hv (sq_nonneg ϱ)
    linarith only [h]

/-! ### The meridian bound with the class weights compared by their variance -/

/-- One half of the meridian bound, with the change of the class weights bounded through the
variance of the class coordinate. -/
lemma meridianA_var (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {ψ : SU2Group → ℝ}
    (hψm : Measurable ψ) (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : 1 ≤ 3 * t ^ 2) (θ₁ : ℝ) {θ₂ : ℝ} (h₂ : 0 ≤ Real.sin θ₂) :
    cavg B₀ ψ (dg θ₁) - cavg B₀ ψ (dg θ₂) ≤
      su2ChordDist (dg θ₁) (dg θ₂) +
        |Real.sin θ₁ - Real.sin θ₂| * Real.sin θ₂ * (t * (2 * Real.sqrt (qn B₀))) := by
  rcases (Real.sqrt_nonneg (qn B₀)).eq_or_lt with hq0 | hqpos
  · have h := meridianA hB hB1 hψm hlip θ₁ h₂
    rw [← hq0] at h ⊢
    simp only [mul_zero, add_zero] at h ⊢
    exact h
  have htpos : 0 < t := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h] at ht
      norm_num at ht
    · exact h
  have hs : 0 < t * (2 * Real.sqrt (qn B₀)) := mul_pos htpos (mul_pos two_pos hqpos)
  have hψ := bm_of_chordLip hψm hlip
  obtain ⟨β, hβ'⟩ : ∃ β : SU2Group → ℝ, β = fun k ↦ pr B₀ (k * tracelessRef * k⁻¹) :=
    ⟨_, rfl⟩
  have hβ : ∀ k, β k = pr B₀ (k * tracelessRef * k⁻¹) := fun k ↦ by rw [hβ']
  have hβb : ∀ k, |β k| ≤ 2 * Real.sqrt (qn B₀) := fun k ↦ by
    rw [hβ k]
    exact abs_pr_le hB _
  have hβbm : BM β := by
    rw [hβ']
    exact ⟨(continuous_pr B₀).measurable.comp (measurable_conj _), 2 * Real.sqrt (qn B₀),
      fun k ↦ abs_pr_le hB _⟩
  have hwt : ∀ θ k, Real.exp (pr B₀ (k * dg θ * k⁻¹)) = Real.exp (Real.sin θ * β k) :=
    fun θ k ↦ by rw [pr_conj_dg, hB1, hβ k, mul_zero, zero_add]
  obtain ⟨f₁, hf₁'⟩ : ∃ f₁ : SU2Group → ℝ, f₁ = fun k ↦ ψ (k * dg θ₁ * k⁻¹) := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂'⟩ : ∃ f₂ : SU2Group → ℝ, f₂ = fun k ↦ ψ (k * dg θ₂ * k⁻¹) := ⟨_, rfl⟩
  have hf₁ : ∀ k, f₁ k = ψ (k * dg θ₁ * k⁻¹) := fun k ↦ by rw [hf₁']
  have hf₂ : ∀ k, f₂ k = ψ (k * dg θ₂ * k⁻¹) := fun k ↦ by rw [hf₂']
  have hf₁bm : BM f₁ := by
    rw [hf₁']
    exact hψ.comp (measurable_conj _)
  have hf₂bm : BM f₂ := by
    rw [hf₂']
    exact hψ.comp (measurable_conj _)
  have he : ∀ r : ℝ, BM (fun k ↦ Real.exp (r * β k)) := fun r ↦ (hβbm.const_mul r).exp
  have hcw : ∀ θ, cw B₀ (dg θ) = ∫ k, Real.exp (Real.sin θ * β k) ∂μH := fun θ ↦ by
    unfold cw
    exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦ hwt θ k)
  have hcn₁ : cnum B₀ ψ (dg θ₁) = ∫ k, f₁ k * Real.exp (Real.sin θ₁ * β k) ∂μH := by
    unfold cnum
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    change ψ (k * dg θ₁ * k⁻¹) * Real.exp (pr B₀ (k * dg θ₁ * k⁻¹)) =
      f₁ k * Real.exp (Real.sin θ₁ * β k)
    rw [hwt, hf₁]
  have hcn₂ : cnum B₀ ψ (dg θ₂) = ∫ k, f₂ k * Real.exp (Real.sin θ₂ * β k) ∂μH := by
    unfold cnum
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    change ψ (k * dg θ₂ * k⁻¹) * Real.exp (pr B₀ (k * dg θ₂ * k⁻¹)) =
      f₂ k * Real.exp (Real.sin θ₂ * β k)
    rw [hwt, hf₂]
  have hN₁ : 0 < ∫ k, Real.exp (Real.sin θ₁ * β k) ∂μH := by
    rw [← hcw θ₁]
    exact cw_pos hB _
  -- the first bracket: the same weights, the two members
  have hd : ∀ k, f₁ k - f₂ k ≤ su2ChordDist (dg θ₁) (dg θ₂) := fun k ↦ by
    rw [hf₁, hf₂]
    exact (le_abs_self _).trans ((hlip _ _).trans_eq (chord_conj k _ _))
  have hA : ∫ k, (f₁ k - f₂ k) * Real.exp (Real.sin θ₁ * β k) ∂μH ≤
      su2ChordDist (dg θ₁) (dg θ₂) * ∫ k, Real.exp (Real.sin θ₁ * β k) ∂μH :=
    avg_le_of_le (μ := μH) (hf₁bm.sub hf₂bm) (he (Real.sin θ₁))
      (fun k ↦ (Real.exp_pos _).le) hd
  have i1 : Integrable (fun k ↦ f₁ k * Real.exp (Real.sin θ₁ * β k)) μH :=
    (hf₁bm.mul (he (Real.sin θ₁))).integrable
  have i2 : Integrable (fun k ↦ f₂ k * Real.exp (Real.sin θ₁ * β k)) μH :=
    (hf₂bm.mul (he (Real.sin θ₁))).integrable
  have hsub : ∫ k, (f₁ k - f₂ k) * Real.exp (Real.sin θ₁ * β k) ∂μH =
      (∫ k, f₁ k * Real.exp (Real.sin θ₁ * β k) ∂μH) -
        ∫ k, f₂ k * Real.exp (Real.sin θ₁ * β k) ∂μH := by
    rw [← integral_sub i1 i2]
    congr 1
    funext k
    ring
  rw [hsub] at hA
  -- the second bracket: the same member, the two weights
  have hosc : ∀ k k', f₂ k - f₂ k' ≤ 2 * Real.sin θ₂ := fun k k' ↦ by
    rw [hf₂, hf₂]
    exact (le_abs_self _).trans ((hlip _ _).trans (chord_conj_dg_le h₂ k k'))
  obtain ⟨c, hc⟩ := exists_midrange (F := f₂) (C := |ψ 1| + 2) (D := 2 * Real.sin θ₂)
    (fun k ↦ by rw [hf₂]; exact abs_le_of_chordLip hlip _) hosc
  have hmid : ∀ k, |f₂ k - c| ≤ Real.sin θ₂ := fun k ↦ by
    have h := hc k
    linarith
  have hvar : ∀ r : ℝ,
      (∫ k, Real.exp (r * β k) ∂μH) * (∫ k, β k * β k * Real.exp (r * β k) ∂μH) -
          (∫ k, β k * Real.exp (r * β k) ∂μH) ^ 2 ≤
        (t * (2 * Real.sqrt (qn B₀))) ^ 2 * (∫ k, Real.exp (r * β k) ∂μH) ^ 2 := fun r ↦ by
    simp only [hβ]
    have h := class_tilt_var_le hB hB1 r
    have hsq : (t * (2 * Real.sqrt (qn B₀))) ^ 2 = 4 * t ^ 2 * qn B₀ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (qn_nonneg B₀)]
      ring
    rw [hsq]
    obtain ⟨N, hN⟩ : ∃ N : ℝ,
        N = ∫ k, Real.exp (r * pr B₀ (k * tracelessRef * k⁻¹)) ∂μH := ⟨_, rfl⟩
    rw [← hN] at h ⊢
    have h3 : 0 ≤ (3 * t ^ 2 - 1) * (qn B₀ * N ^ 2) :=
      mul_nonneg (by linarith only [ht]) (mul_nonneg (qn_nonneg B₀) (sq_nonneg N))
    linarith only [h, h3]
  have hT := tilt_change_le_var (μ := μH) hf₂bm hβbm hs hmid hvar (Real.sin θ₁) (Real.sin θ₂)
  unfold cavg
  rw [hcn₁, hcn₂, hcw θ₁, hcw θ₂]
  have h1 : (∫ k, f₁ k * Real.exp (Real.sin θ₁ * β k) ∂μH) /
        (∫ k, Real.exp (Real.sin θ₁ * β k) ∂μH) -
      (∫ k, f₂ k * Real.exp (Real.sin θ₁ * β k) ∂μH) /
        (∫ k, Real.exp (Real.sin θ₁ * β k) ∂μH) ≤ su2ChordDist (dg θ₁) (dg θ₂) := by
    rw [← sub_div, div_le_iff₀ hN₁]
    exact hA
  linarith

/-- **The meridian bound, with the class weights compared by their variance.** -/
lemma meridian_var (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {ψ : SU2Group → ℝ}
    (hψm : Measurable ψ) (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : 1 ≤ 3 * t ^ 2) {θ₁ θ₂ : ℝ} (h₁ : 0 ≤ Real.sin θ₁) (h₂ : 0 ≤ Real.sin θ₂) :
    |cavg B₀ ψ (dg θ₁) - cavg B₀ ψ (dg θ₂)| ≤
      |θ₁ - θ₂| + t * Real.sqrt (qn B₀) * |Real.cos θ₁ ^ 2 - Real.cos θ₂ ^ 2| := by
  have hlip' : ∀ x y, |(-ψ x) - (-ψ y)| ≤ su2ChordDist x y := fun x y ↦ by
    rw [neg_sub_neg, abs_sub_comm]
    exact hlip x y
  have hsym : su2ChordDist (dg θ₂) (dg θ₁) = su2ChordDist (dg θ₁) (dg θ₂) :=
    su2ChordDist_isBoundedPseudometric.2.1 _ _
  have a12 := meridianA_var hB hB1 hψm hlip ht0 ht θ₁ h₂
  have a21 := meridianA_var hB hB1 hψm hlip ht0 ht θ₂ h₁
  have hψn : Measurable (fun x ↦ -ψ x) := hψm.neg
  have b12 := meridianA_var hB hB1 hψn hlip' ht0 ht θ₁ h₂
  have b21 := meridianA_var hB hB1 hψn hlip' ht0 ht θ₂ h₁
  rw [cavg_neg, cavg_neg] at b12 b21
  have hsw : |Real.sin θ₂ - Real.sin θ₁| = |Real.sin θ₁ - Real.sin θ₂| := abs_sub_comm _ _
  rw [hsym, hsw] at a21 b21
  have hd := chord_dg_le θ₁ θ₂
  have hr : |Real.sin θ₁ - Real.sin θ₂| * (Real.sin θ₁ + Real.sin θ₂) =
      |Real.cos θ₁ ^ 2 - Real.cos θ₂ ^ 2| := by
    have e : Real.cos θ₁ ^ 2 - Real.cos θ₂ ^ 2 =
        -((Real.sin θ₁ - Real.sin θ₂) * (Real.sin θ₁ + Real.sin θ₂)) := by
      nlinarith [Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂]
    rw [e, abs_neg, abs_mul, abs_of_nonneg (add_nonneg h₁ h₂)]
  rw [← hr, abs_le]
  constructor <;> linarith only [a12, a21, b12, b21, hd]

/-! ### The comparison function and the covariance bound -/

/-- The excess of the comparison function over the coordinate, with the term of the class
weights multiplied by `t`. -/
noncomputable def excT (t : ℝ) (B₀ : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) : ℝ :=
  (Real.pi / 2 - Real.arccos |sc g| - |sc g|) + t * Real.sqrt (qn B₀) * sc g ^ 2

lemma excT_conj (t : ℝ) (B₀ : Matrix (Fin 2) (Fin 2) ℂ) (k g : SU2Group) :
    excT t B₀ (k * g * k⁻¹) = excT t B₀ g := by
  unfold excT
  rw [sc_conj]

lemma excT_refl (t : ℝ) (B₀ : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) :
    excT t B₀ (reflNeg g) = excT t B₀ g := by
  unfold excT
  rw [sc_refl, abs_neg, neg_sq]

lemma excT_eq (t : ℝ) (B₀ : Matrix (Fin 2) (Fin 2) ℂ) (g : SU2Group) :
    excT t B₀ g = (1 - t) * (Real.pi / 2 - Real.arccos |sc g| - |sc g|) + t * exc B₀ g := by
  unfold excT exc
  ring

lemma bm_excT (t : ℝ) (B₀ : Matrix (Fin 2) (Fin 2) ℂ) : BM (excT t B₀) := by
  have h0 : BM (fun g : SU2Group ↦ Real.pi / 2 - Real.arccos |sc g| - |sc g|) := by
    refine ⟨((continuous_const.sub (Real.continuous_arccos.comp continuous_sc.abs)).sub
      continuous_sc.abs).measurable, Real.pi / 2 + 1, fun g ↦ ?_⟩
    have h1 : 0 ≤ Real.arccos |sc g| := Real.arccos_nonneg _
    have h2 : Real.arccos |sc g| ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (abs_nonneg _)
    have h3 : |sc g| ≤ 1 := abs_sc_le g
    rw [abs_le]
    constructor <;> linarith only [h1, h2, h3, abs_nonneg (sc g), Real.pi_pos]
  have h := (h0.const_mul (1 - t)).add ((bm_exc B₀).const_mul t)
  have e : (fun g ↦ (1 - t) * (Real.pi / 2 - Real.arccos |sc g| - |sc g|) + t * exc B₀ g) =
      excT t B₀ := by
    funext g
    rw [excT_eq]
  rwa [e] at h

/-- **The covariance bound in the frame of the test direction, with the class weights compared
by their variance.** For `t ≥ 0` with `3 t² ≥ 1` the comparison function is `sc + excT t B₀`. -/
theorem frame_cov_le_var (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {kp : ℝ} (hkp : 0 ≤ kp)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : 1 ≤ 3 * t ^ 2) {ψ : SU2Group → ℝ} (hψm : Measurable ψ)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) :
    (∫ g, dens B₀ kp g ∂μH) * (∫ g, ψ g * sc g * dens B₀ kp g ∂μH) -
        (∫ g, ψ g * dens B₀ kp g ∂μH) * (∫ g, sc g * dens B₀ kp g ∂μH) ≤
      (∫ g, dens B₀ kp g ∂μH) * (∫ g, (sc g + excT t B₀ g) * sc g * dens B₀ kp g ∂μH) -
        (∫ g, (sc g + excT t B₀ g) * dens B₀ kp g ∂μH) * (∫ g, sc g * dens B₀ kp g ∂μH) := by
  have hψ := bm_of_chordLip hψm hlip
  have hcwpos : ∀ g, 0 < cw B₀ g := cw_pos hB
  have hexp : BM (fun g ↦ Real.exp (kp * sc g)) := (bm_sc.const_mul kp).exp
  -- conversions between the class weight and the density
  have conv_class : ∀ {Φ₀ : SU2Group → ℝ}, BM Φ₀ → (∀ k g, Φ₀ (k * g * k⁻¹) = Φ₀ g) →
      ∫ g, Φ₀ g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH = ∫ g, Φ₀ g * dens B₀ kp g ∂μH := by
    intro Φ₀ hΦ hΦc
    have hΦ' : BM (fun g ↦ Φ₀ g * Real.exp (kp * sc g)) := hΦ.mul hexp
    have h : ∫ g, cw B₀ g * (Φ₀ g * Real.exp (kp * sc g)) ∂μH =
        ∫ g, Real.exp (pr B₀ g) * (Φ₀ g * Real.exp (kp * sc g)) ∂μH :=
      integral_cw_mul hB hΦ' (fun k g ↦ by
        show Φ₀ (k * g * k⁻¹) * Real.exp (kp * sc (k * g * k⁻¹)) =
          Φ₀ g * Real.exp (kp * sc g)
        rw [hΦc k g, sc_conj k g])
    have e1 : (fun g ↦ Φ₀ g * (Real.exp (kp * sc g) * cw B₀ g)) =
        fun g ↦ cw B₀ g * (Φ₀ g * Real.exp (kp * sc g)) := by
      funext g
      ring
    have e2 : (fun g ↦ Φ₀ g * dens B₀ kp g) =
        fun g ↦ Real.exp (pr B₀ g) * (Φ₀ g * Real.exp (kp * sc g)) := by
      funext g
      unfold dens
      rw [Real.exp_add]
      ring
    rw [e1, e2]
    exact h
  have conv_psi : ∀ {Φ₀ : SU2Group → ℝ}, BM Φ₀ → (∀ k g, Φ₀ (k * g * k⁻¹) = Φ₀ g) →
      ∫ g, cavg B₀ ψ g * Φ₀ g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH =
        ∫ g, ψ g * Φ₀ g * dens B₀ kp g ∂μH := by
    intro Φ₀ hΦ hΦc
    have hΦ' : BM (fun g ↦ Φ₀ g * Real.exp (kp * sc g)) := hΦ.mul hexp
    have h : ∫ g, cnum B₀ ψ g * (Φ₀ g * Real.exp (kp * sc g)) ∂μH =
        ∫ g, ψ g * Real.exp (pr B₀ g) * (Φ₀ g * Real.exp (kp * sc g)) ∂μH :=
      integral_cnum_mul hB hψ hΦ' (fun k g ↦ by
        show Φ₀ (k * g * k⁻¹) * Real.exp (kp * sc (k * g * k⁻¹)) =
          Φ₀ g * Real.exp (kp * sc g)
        rw [hΦc k g, sc_conj k g])
    have e1 : (fun g ↦ cavg B₀ ψ g * Φ₀ g * (Real.exp (kp * sc g) * cw B₀ g)) =
        fun g ↦ cnum B₀ ψ g * (Φ₀ g * Real.exp (kp * sc g)) := by
      funext g
      have hne : cw B₀ g ≠ 0 := (hcwpos g).ne'
      unfold cavg
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hne]
      ring
    have e2 : (fun g ↦ ψ g * Φ₀ g * dens B₀ kp g) =
        fun g ↦ ψ g * Real.exp (pr B₀ g) * (Φ₀ g * Real.exp (kp * sc g)) := by
      funext g
      unfold dens
      rw [Real.exp_add]
      ring
    rw [e1, e2]
    exact h
  have hone : BM (fun _ : SU2Group ↦ (1 : ℝ)) := BM.const 1
  have c0 : ∫ g, Real.exp (kp * sc g) * cw B₀ g ∂μH = ∫ g, dens B₀ kp g ∂μH := by
    have h : ∫ g, (1 : ℝ) * (Real.exp (kp * sc g) * cw B₀ g) ∂μH =
        ∫ g, (1 : ℝ) * dens B₀ kp g ∂μH := conv_class hone (fun _ _ ↦ rfl)
    simpa only [one_mul] using h
  have c1 : ∫ g, sc g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH =
      ∫ g, sc g * dens B₀ kp g ∂μH := conv_class bm_sc sc_conj
  have c2 : ∫ g, (sc g + excT t B₀ g) * sc g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH =
      ∫ g, (sc g + excT t B₀ g) * sc g * dens B₀ kp g ∂μH :=
    conv_class (Φ₀ := fun g ↦ (sc g + excT t B₀ g) * sc g) ((bm_sc.add (bm_excT t B₀)).mul bm_sc)
      (fun k g ↦ by
        show (sc (k * g * k⁻¹) + excT t B₀ (k * g * k⁻¹)) * sc (k * g * k⁻¹) =
          (sc g + excT t B₀ g) * sc g
        rw [sc_conj, excT_conj])
  have c3 : ∫ g, (sc g + excT t B₀ g) * (Real.exp (kp * sc g) * cw B₀ g) ∂μH =
      ∫ g, (sc g + excT t B₀ g) * dens B₀ kp g ∂μH :=
    conv_class (Φ₀ := fun g ↦ sc g + excT t B₀ g) (bm_sc.add (bm_excT t B₀)) (fun k g ↦ by
      show sc (k * g * k⁻¹) + excT t B₀ (k * g * k⁻¹) = sc g + excT t B₀ g
      rw [sc_conj, excT_conj])
  have c4 : ∫ g, cavg B₀ ψ g * sc g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH =
      ∫ g, ψ g * sc g * dens B₀ kp g ∂μH := conv_psi bm_sc sc_conj
  have c5 : ∫ g, cavg B₀ ψ g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH =
      ∫ g, ψ g * dens B₀ kp g ∂μH := by
    have h : ∫ g, cavg B₀ ψ g * (1 : ℝ) * (Real.exp (kp * sc g) * cw B₀ g) ∂μH =
        ∫ g, ψ g * (1 : ℝ) * dens B₀ kp g ∂μH := conv_psi hone (fun _ _ ↦ rfl)
    simpa only [mul_one] using h
  -- the hypotheses of the folding lemma
  have hNpos : 0 < ∫ g, Real.exp (kp * sc g) * cw B₀ g ∂μH := by
    have hb : ∀ g, Real.exp (-kp) * Real.exp (-(2 * Real.sqrt (qn B₀))) ≤
        Real.exp (kp * sc g) * cw B₀ g := fun g ↦ by
      refine mul_le_mul (Real.exp_le_exp.mpr ?_) (cw_ge hB g) (Real.exp_pos _).le
        (Real.exp_pos _).le
      nlinarith [(abs_le.mp (abs_sc_le g)).1]
    have h := integral_mono (μ := μH)
      (integrable_const (Real.exp (-kp) * Real.exp (-(2 * Real.sqrt (qn B₀)))))
      (hexp.mul (bm_cw hB)).integrable hb
    simp only [integral_const, probReal_univ, one_smul] at h
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)) h
  have hrefl : ∀ x, 0 ≤ sc x → cavg B₀ ψ x - 2 * sc x ≤ cavg B₀ ψ (reflNeg x) :=
    fun x hx ↦ by
      have h := cavg_refl_ge hB hB1 hψm hlip x
      rwa [abs_of_nonneg hx] at h
  have hcos : ∀ x, Real.cos (Real.arccos (sc x)) = sc x := fun x ↦
    Real.cos_arccos (abs_le.mp (abs_sc_le x)).1 (abs_le.mp (abs_sc_le x)).2
  have hmod : ∀ x y, 0 ≤ sc x → 0 ≤ sc y →
      |cavg B₀ ψ x - cavg B₀ ψ y| ≤ |(sc x + excT t B₀ x) - (sc y + excT t B₀ y)| := by
    intro x y hx hy
    obtain ⟨vx, hvx⟩ := exists_conj_dg x
    obtain ⟨vy, hvy⟩ := exists_conj_dg y
    have hvx' : x = vx * dg (Real.arccos (sc x)) * vx⁻¹ := hvx
    have hvy' : y = vy * dg (Real.arccos (sc y)) * vy⁻¹ := hvy
    have hcx : cavg B₀ ψ x = cavg B₀ ψ (dg (Real.arccos (sc x))) := by
      have h := cavg_conj hB hψm vx (dg (Real.arccos (sc x)))
      rw [← hvx'] at h
      exact h
    have hcy : cavg B₀ ψ y = cavg B₀ ψ (dg (Real.arccos (sc y))) := by
      have h := cavg_conj hB hψm vy (dg (Real.arccos (sc y)))
      rw [← hvy'] at h
      exact h
    have hsx : 0 ≤ Real.sin (Real.arccos (sc x)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have hsy : 0 ≤ Real.sin (Real.arccos (sc y)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have hm := meridian_var hB hB1 hψm hlip ht0 ht hsx hsy
    rw [← hcx, ← hcy, hcos x, hcos y] at hm
    have e : (sc x + excT t B₀ x) - (sc y + excT t B₀ y) =
        (Real.arccos (sc y) - Real.arccos (sc x)) +
          t * Real.sqrt (qn B₀) * (sc x ^ 2 - sc y ^ 2) := by
      unfold excT
      rw [abs_of_nonneg hx, abs_of_nonneg hy]
      ring
    rw [e]
    rcases le_total (sc y) (sc x) with h | h
    · have h1 : Real.arccos (sc x) ≤ Real.arccos (sc y) := Real.arccos_le_arccos h
      have h2 : 0 ≤ sc x ^ 2 - sc y ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hx hy)]
      rw [abs_of_nonpos (by linarith : Real.arccos (sc x) - Real.arccos (sc y) ≤ 0),
        abs_of_nonneg h2] at hm
      rw [abs_of_nonneg (add_nonneg (by linarith)
        (mul_nonneg (mul_nonneg ht0 (Real.sqrt_nonneg _)) h2))]
      linarith
    · have h1 : Real.arccos (sc y) ≤ Real.arccos (sc x) := Real.arccos_le_arccos h
      have h2 : sc x ^ 2 - sc y ^ 2 ≤ 0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hx hy)]
      rw [abs_of_nonneg (by linarith : 0 ≤ Real.arccos (sc x) - Real.arccos (sc y)),
        abs_of_nonpos h2] at hm
      have h3 : t * Real.sqrt (qn B₀) * (sc x ^ 2 - sc y ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht0 (Real.sqrt_nonneg _)) h2
      rw [abs_of_nonpos (by linarith : Real.arccos (sc y) - Real.arccos (sc x) +
        t * Real.sqrt (qn B₀) * (sc x ^ 2 - sc y ^ 2) ≤ 0)]
      linarith
  have hcomon : ∀ x y, 0 ≤ sc x → 0 ≤ sc y →
      0 ≤ (excT t B₀ x - excT t B₀ y) * (sc x - sc y) := by
    intro x y hx hy
    have hlipc := abs_cos_sub_cos_le (Real.arccos (sc x)) (Real.arccos (sc y))
    rw [hcos x, hcos y] at hlipc
    have e : excT t B₀ x - excT t B₀ y =
        (Real.arccos (sc y) - Real.arccos (sc x)) - (sc x - sc y) +
          t * Real.sqrt (qn B₀) * (sc x ^ 2 - sc y ^ 2) := by
      unfold excT
      rw [abs_of_nonneg hx, abs_of_nonneg hy]
      ring
    rw [e]
    rcases le_total (sc y) (sc x) with h | h
    · have h1 : Real.arccos (sc x) ≤ Real.arccos (sc y) := Real.arccos_le_arccos h
      rw [abs_of_nonneg (sub_nonneg.mpr h),
        abs_of_nonpos (by linarith : Real.arccos (sc x) - Real.arccos (sc y) ≤ 0)] at hlipc
      have h2 : 0 ≤ sc x ^ 2 - sc y ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hx hy)]
      have h3 := mul_nonneg (mul_nonneg ht0 (Real.sqrt_nonneg (qn B₀))) h2
      exact mul_nonneg (by linarith) (sub_nonneg.mpr h)
    · have h1 : Real.arccos (sc y) ≤ Real.arccos (sc x) := Real.arccos_le_arccos h
      rw [abs_of_nonpos (sub_nonpos.mpr h),
        abs_of_nonneg (by linarith : 0 ≤ Real.arccos (sc x) - Real.arccos (sc y))] at hlipc
      have h2 : sc x ^ 2 - sc y ^ 2 ≤ 0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hx hy)]
      have h3 : t * Real.sqrt (qn B₀) * (sc x ^ 2 - sc y ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht0 (Real.sqrt_nonneg _)) h2
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr h)
  have hfold := fold_cov_le (μ := μH) (R := reflNeg) measurable_refl map_refl
    refl_refl (s := sc) (w := cw B₀) (H := cavg B₀ ψ) (a := excT t B₀)
    (E := fun g ↦ Real.exp (kp * sc g) * cw B₀ g)
    bm_sc (bm_cw hB) (bm_cavg hB hψ) (bm_excT t B₀) sc_refl (cw_refl hB1) (excT_refl t B₀)
    (fun g ↦ (hcwpos g).le) hkp (fun _ ↦ rfl) hNpos hrefl hmod hcomon
  have hfold' : (∫ g, Real.exp (kp * sc g) * cw B₀ g ∂μH) *
        (∫ g, cavg B₀ ψ g * sc g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH) -
      (∫ g, cavg B₀ ψ g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH) *
        (∫ g, sc g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH) ≤
      (∫ g, Real.exp (kp * sc g) * cw B₀ g ∂μH) *
          (∫ g, (sc g + excT t B₀ g) * sc g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH) -
        (∫ g, (sc g + excT t B₀ g) * (Real.exp (kp * sc g) * cw B₀ g) ∂μH) *
          (∫ g, sc g * (Real.exp (kp * sc g) * cw B₀ g) ∂μH) := hfold
  rw [c0, c1, c2, c3, c4, c5] at hfold'
  exact hfold'

end Aperanton.ClassAverageOnSU2WithTheClassWeightsComparedByTheirVariance4D
