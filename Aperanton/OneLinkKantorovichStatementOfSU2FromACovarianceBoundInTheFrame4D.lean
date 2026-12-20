/-
  Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D
  The one-link Kantorovich statement of SU(2) from a covariance bound in the frame of the test
  direction. `FrameCov K κmax`: for every tilt `kp · sc + pr B₀` in the frame, of norm at most
  `κmax / 2`, the covariance of a chordal Lipschitz function with `sc` is at most `K N²`. From
  `FrameCov K (2 R)` with `K ≥ 0`: `TiltKR K R`.
-/
import Aperanton.OneLinkKantorovichStatementOfSU2AndTheColdWindowUpToThirteenHundredths4D

set_option linter.style.header false

/-!
# The one-link Kantorovich statement of SU(2) from a covariance bound in the frame

## What it binds
`TiltKR`, `tiltDens` of `Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D`;
`tilt_mean_sub_le`, `integral_lin4` of
`Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds`; `sc`, `dens`,
`bm_of_chordLip`, `bm_exp_pr`, `abs_le_of_chordLip`, `integral_mul_left_eq` of
`Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D`;
`negOne_mul_self`, `negOne_inv`, `sqrt_qn_segment` and the proofs of `cov_dir_pos`, `cov_dir`,
`cov_pr`, `mean_diff_le`, `tiltKR_holds` of
`Aperanton.OneLinkKantorovichStatementOfSU2AndTheColdWindowUpToThirteenHundredths4D`;
root 482's `pr`, `qn`, `exists_polar`; root 468's `QShape`.

## The statement it supplies
`Aperanton.OneLinkKantorovichStatementOfSU2AndTheColdWindowUpToThirteenHundredths4D`
proves `TiltKR (307/1000) (78/100)` with the constants `307/1000`, `156/100`, `78/100` written
in every statement. Here the constant `K` and the radius `R` are variables and the covariance
bound in the frame is a hypothesis, so a sharper bound in the frame gives the one-link
statement without a second copy of the passage:
`Aperanton.ColdWindowOfSU2UpTo142ThousandthsByTheAnisotropyTermOfTheOneLinkBound4D`
applies `tiltKR_of_frameCov` at `K = 2819/10000`, `R = 852/1000`.

## What it proves
* `FrameCov K κmax`: for every `B₀` of the shape with `pr B₀ 1 = 0`, every `kp ≥ 0` with
  `2 √qn ((kp / 2) • 1 + B₀) ≤ κmax`, and every measurable `ψ` with
  `|ψ x - ψ y| ≤ su2ChordDist x y`: with `e = dens B₀ kp`,
  `∫ e · ∫ ψ sc e - ∫ ψ e · ∫ sc e ≤ K (∫ e)²`. A definition.
* `cov_dir_pos_of`, `cov_dir_of`: under `FrameCov K κmax`, for a tilt `M` of the shape with
  `2 √qn M ≤ κmax` and every member `w`, with `e = exp (pr M)`:
  `∫ e · ∫ ψ χ (w ·) e - ∫ ψ e · ∫ χ (w ·) e ≤ 2 K (∫ e)²`.
* `cov_pr_of`: under the same hypotheses, for every direction `D` of the shape:
  `∫ e · ∫ ψ (pr D) e - ∫ ψ e · ∫ (pr D) e ≤ 2 K √qn D (∫ e)²`.
* `mean_diff_le_of`: under `FrameCov K (2 R)`, for tilts `B`, `B'` of norm at most `R` the tilted
  means of `ψ` differ by at most `2 K √qn (B' - B)`.
* `tiltKR_of_frameCov`: `0 ≤ K` and `FrameCov K (2 R)` give `TiltKR K R`.

## From which hypotheses
`FrameCov K κmax` is a hypothesis of every theorem of the module.

## The domain of the theorems
SU(2) with its fundamental character and probability Haar measure.
-/

set_option autoImplicit false

namespace Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D
open Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D (abs_pr_le)
open Aperanton.OneLinkKantorovichStatementOfSU2AndTheColdWindowUpToThirteenHundredths4D
    (negOne_mul_self negOne_inv sqrt_qn_segment)

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group
local notation "negOne" => ClayYangMillsDefs.su2NegOne

/-- **The covariance bound in the frame of the test direction**, at the constant `K`, for the
tilts `kp · sc + pr B₀` whose norm is at most `κmax / 2`. -/
def FrameCov (K κmax : ℝ) : Prop :=
  ∀ B₀ : Matrix (Fin 2) (Fin 2) ℂ, QShape B₀ → pr B₀ 1 = 0 → ∀ kp : ℝ, 0 ≤ kp →
    2 * Real.sqrt (qn (((kp / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + B₀)) ≤ κmax →
    ∀ ψ : SU2Group → ℝ, Measurable ψ → (∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) →
      (∫ g, dens B₀ kp g ∂μH) * (∫ g, ψ g * sc g * dens B₀ kp g ∂μH) -
          (∫ g, ψ g * dens B₀ kp g ∂μH) * (∫ g, sc g * dens B₀ kp g ∂μH) ≤
        K * (∫ g, dens B₀ kp g ∂μH) ^ 2

/-- The covariance with the coordinate of a direction `w`, where the tilt has a nonnegative
component along `w`. -/
lemma cov_dir_pos_of {K κmax : ℝ} (hFC : FrameCov K κmax) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : QShape M) (hR : 2 * Real.sqrt (qn M) ≤ κmax) (w : SU2Group) (hsign : 0 ≤ pr M w⁻¹)
    {ψ : SU2Group → ℝ} (hψm : Measurable ψ)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) :
    (∫ g, Real.exp (pr M g) ∂μH) * (∫ g, ψ g * χ (w * g) * Real.exp (pr M g) ∂μH) -
        (∫ g, ψ g * Real.exp (pr M g) ∂μH) * (∫ g, χ (w * g) * Real.exp (pr M g) ∂μH) ≤
      2 * K * (∫ g, Real.exp (pr M g) ∂μH) ^ 2 := by
  obtain ⟨M', hM'def⟩ : ∃ M' : Matrix (Fin 2) (Fin 2) ℂ, M' = M * su2FundRep.ρ w⁻¹ :=
    ⟨_, rfl⟩
  have hM' : QShape M' := by
    rw [hM'def]
    exact qShape_mul hM (qShape_rho _)
  have hprM' : ∀ h, pr M' h = pr M (w⁻¹ * h) := fun h ↦ by rw [hM'def, pr_mul_left]
  have hqn : qn M' = qn M := by rw [hM'def, qn_mul hM (qShape_rho _), qn_rho, mul_one]
  obtain ⟨kp, hkpdef⟩ : ∃ kp : ℝ, kp = pr M' 1 := ⟨_, rfl⟩
  have hkp0 : 0 ≤ kp := by
    rw [hkpdef, hprM', mul_one]
    exact hsign
  obtain ⟨B₀, hB₀def⟩ : ∃ B₀ : Matrix (Fin 2) (Fin 2) ℂ,
      B₀ = M' - ((kp / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := ⟨_, rfl⟩
  have hB : QShape B₀ := by
    rw [hB₀def]
    exact qShape_sub hM' (qShape_smul qShape_one _)
  have hprB : ∀ h, pr B₀ h = pr M' h - kp * sc h := fun h ↦ by
    rw [hB₀def, pr_sub, pr_smul, pr_one]
    unfold sc
    ring
  have hB1 : pr B₀ 1 = 0 := by
    rw [hprB, ← hkpdef]
    unfold sc
    rw [chi_one]
    ring
  have hsum : ((kp / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + B₀ = M' := by
    rw [hB₀def]
    abel
  have hsmall : 2 * Real.sqrt (qn (((kp / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + B₀)) ≤
      κmax := by
    rw [hsum, hqn]
    exact hR
  have hdens : ∀ h, Real.exp (pr M (w⁻¹ * h)) = dens B₀ kp h := fun h ↦ by
    unfold dens
    rw [hprB, ← hprM']
    congr 1
    ring
  obtain ⟨ψ', hψ'def⟩ : ∃ ψ' : SU2Group → ℝ, ψ' = fun h ↦ ψ (w⁻¹ * h) := ⟨_, rfl⟩
  have hψ' : ∀ h, ψ' h = ψ (w⁻¹ * h) := fun h ↦ by rw [hψ'def]
  have hψ'm : Measurable ψ' := by
    rw [hψ'def]
    exact hψm.comp (measurable_const_mul _)
  have hlip' : ∀ x y, |ψ' x - ψ' y| ≤ su2ChordDist x y := fun x y ↦ by
    rw [hψ', hψ', ← (su2ChordDist_biinvariant_and_inv w⁻¹ x y).1]
    exact hlip _ _
  have hF := hFC B₀ hB hB1 kp hkp0 hsmall ψ' hψ'm hlip'
  have hmE : Measurable fun g : SU2Group ↦ Real.exp (pr M g) := (continuous_pr M).measurable.exp
  have hmχ : Measurable fun g : SU2Group ↦ χ (w * g) :=
    (continuous_chi.comp (continuous_const_mul w)).measurable
  have e0 : ∫ g, Real.exp (pr M g) ∂μH = ∫ h, dens B₀ kp h ∂μH := by
    have h : ∫ g, Real.exp (pr M g) ∂μH = ∫ h, Real.exp (pr M (w⁻¹ * h)) ∂μH :=
      (integral_mul_left_eq w⁻¹ (F := fun g ↦ Real.exp (pr M g)) hmE).symm
    rw [h]
    exact integral_congr_ae (Filter.Eventually.of_forall hdens)
  have e1 : ∫ g, ψ g * χ (w * g) * Real.exp (pr M g) ∂μH =
      2 * ∫ h, ψ' h * sc h * dens B₀ kp h ∂μH := by
    have h : ∫ g, ψ g * χ (w * g) * Real.exp (pr M g) ∂μH =
        ∫ h, ψ (w⁻¹ * h) * χ (w * (w⁻¹ * h)) * Real.exp (pr M (w⁻¹ * h)) ∂μH :=
      (integral_mul_left_eq w⁻¹ (F := fun g ↦ ψ g * χ (w * g) * Real.exp (pr M g))
        ((hψm.mul hmχ).mul hmE)).symm
    rw [h, ← integral_const_mul]
    congr 1
    funext h
    rw [mul_inv_cancel_left, hdens, hψ']
    unfold sc
    ring
  have e2 : ∫ g, ψ g * Real.exp (pr M g) ∂μH = ∫ h, ψ' h * dens B₀ kp h ∂μH := by
    have h : ∫ g, ψ g * Real.exp (pr M g) ∂μH =
        ∫ h, ψ (w⁻¹ * h) * Real.exp (pr M (w⁻¹ * h)) ∂μH :=
      (integral_mul_left_eq w⁻¹ (F := fun g ↦ ψ g * Real.exp (pr M g)) (hψm.mul hmE)).symm
    rw [h]
    congr 1
    funext h
    rw [hdens, hψ']
  have e3 : ∫ g, χ (w * g) * Real.exp (pr M g) ∂μH = 2 * ∫ h, sc h * dens B₀ kp h ∂μH := by
    have h : ∫ g, χ (w * g) * Real.exp (pr M g) ∂μH =
        ∫ h, χ (w * (w⁻¹ * h)) * Real.exp (pr M (w⁻¹ * h)) ∂μH :=
      (integral_mul_left_eq w⁻¹ (F := fun g ↦ χ (w * g) * Real.exp (pr M g))
        (hmχ.mul hmE)).symm
    rw [h, ← integral_const_mul]
    congr 1
    funext h
    rw [mul_inv_cancel_left, hdens]
    unfold sc
    ring
  rw [e0, e1, e2, e3]
  linarith

/-- The covariance with the coordinate of any direction. -/
lemma cov_dir_of {K κmax : ℝ} (hFC : FrameCov K κmax) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : QShape M) (hR : 2 * Real.sqrt (qn M) ≤ κmax) (w : SU2Group) {ψ : SU2Group → ℝ}
    (hψm : Measurable ψ) (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) :
    (∫ g, Real.exp (pr M g) ∂μH) * (∫ g, ψ g * χ (w * g) * Real.exp (pr M g) ∂μH) -
        (∫ g, ψ g * Real.exp (pr M g) ∂μH) * (∫ g, χ (w * g) * Real.exp (pr M g) ∂μH) ≤
      2 * K * (∫ g, Real.exp (pr M g) ∂μH) ^ 2 := by
  rcases le_total 0 (pr M w⁻¹) with h | h
  · exact cov_dir_pos_of hFC hM hR w h hψm hlip
  · have hw' : pr M (negOne * w)⁻¹ = -pr M w⁻¹ := by
      rw [mul_inv_rev, negOne_inv, ← negOne_comm, pr_negOne_mul]
    have hψn : Measurable (fun g ↦ -ψ g) := hψm.neg
    have hlipn : ∀ x y, |(-ψ x) - (-ψ y)| ≤ su2ChordDist x y := fun x y ↦ by
      rw [neg_sub_neg, abs_sub_comm]
      exact hlip x y
    have h' : (∫ g, Real.exp (pr M g) ∂μH) *
          (∫ g, -ψ g * χ (negOne * w * g) * Real.exp (pr M g) ∂μH) -
        (∫ g, -ψ g * Real.exp (pr M g) ∂μH) *
          (∫ g, χ (negOne * w * g) * Real.exp (pr M g) ∂μH) ≤
        2 * K * (∫ g, Real.exp (pr M g) ∂μH) ^ 2 :=
      cov_dir_pos_of hFC hM hR (negOne * w) (by rw [hw']; linarith) hψn hlipn
    have e1 : ∫ g, -ψ g * χ (negOne * w * g) * Real.exp (pr M g) ∂μH =
        ∫ g, ψ g * χ (w * g) * Real.exp (pr M g) ∂μH := by
      congr 1
      funext g
      rw [mul_assoc negOne w g, chi_negOne_mul]
      ring
    have e2 : ∫ g, -ψ g * Real.exp (pr M g) ∂μH = -∫ g, ψ g * Real.exp (pr M g) ∂μH := by
      rw [← integral_neg]
      congr 1
      funext g
      ring
    have e3 : ∫ g, χ (negOne * w * g) * Real.exp (pr M g) ∂μH =
        -∫ g, χ (w * g) * Real.exp (pr M g) ∂μH := by
      rw [← integral_neg]
      congr 1
      funext g
      rw [mul_assoc negOne w g, chi_negOne_mul]
      ring
    rw [e1, e2, e3] at h'
    linarith

/-- **The covariance of a test function with a pairing**, under a tilt of norm at most
`κmax / 2`. -/
theorem cov_pr_of {K κmax : ℝ} (hFC : FrameCov K κmax) {M D : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : QShape M) (hD : QShape D) (hR : 2 * Real.sqrt (qn M) ≤ κmax) {ψ : SU2Group → ℝ}
    (hψm : Measurable ψ)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) :
    (∫ g, Real.exp (pr M g) ∂μH) * (∫ g, ψ g * pr D g * Real.exp (pr M g) ∂μH) -
        (∫ g, ψ g * Real.exp (pr M g) ∂μH) * (∫ g, pr D g * Real.exp (pr M g) ∂μH) ≤
      2 * K * Real.sqrt (qn D) * (∫ g, Real.exp (pr M g) ∂μH) ^ 2 := by
  obtain ⟨δ, w, hδ0, hδ2, hDw⟩ := exists_polar hD
  have hδ : Real.sqrt (qn D) = δ := by
    rw [← hδ2]
    exact Real.sqrt_sq hδ0
  have hprD : ∀ g, pr D g = δ * χ (w * g) := fun g ↦ by rw [hDw, pr_smul, pr_rho]
  have h := cov_dir_of hFC hM hR w hψm hlip
  have e1 : ∫ g, ψ g * pr D g * Real.exp (pr M g) ∂μH =
      δ * ∫ g, ψ g * χ (w * g) * Real.exp (pr M g) ∂μH := by
    rw [← integral_const_mul]
    congr 1
    funext g
    rw [hprD]
    ring
  have e3 : ∫ g, pr D g * Real.exp (pr M g) ∂μH =
      δ * ∫ g, χ (w * g) * Real.exp (pr M g) ∂μH := by
    rw [← integral_const_mul]
    congr 1
    funext g
    rw [hprD]
    ring
  rw [e1, e3, hδ]
  have h2 := mul_le_mul_of_nonneg_left h hδ0
  linarith

/-- The tilted mean of a test function moves by at most `2 K √(qn (B' − B))` between two tilts
of norm at most `R`. -/
lemma mean_diff_le_of {K R : ℝ} (hFC : FrameCov K (2 * R)) {B B' : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : QShape B) (hB' : QShape B') (hBR : Real.sqrt (qn B) ≤ R)
    (hB'R : Real.sqrt (qn B') ≤ R)
    {ψ : SU2Group → ℝ} (hψm : Measurable ψ)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) :
    (∫ g, ψ g * Real.exp (pr B' g) ∂μH) / (∫ g, Real.exp (pr B' g) ∂μH) -
        (∫ g, ψ g * Real.exp (pr B g) ∂μH) / (∫ g, Real.exp (pr B g) ∂μH) ≤
      2 * K * Real.sqrt (qn (B' - B)) := by
  have hD : QShape (B' - B) := qShape_sub hB' hB
  have hcov : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (∫ g, ψ g * pr (B' - B) g * Real.exp (pr B g + τ * pr (B' - B) g) ∂μH) *
          (∫ g, Real.exp (pr B g + τ * pr (B' - B) g) ∂μH) -
        (∫ g, ψ g * Real.exp (pr B g + τ * pr (B' - B) g) ∂μH) *
          (∫ g, pr (B' - B) g * Real.exp (pr B g + τ * pr (B' - B) g) ∂μH) ≤
      2 * K * Real.sqrt (qn (B' - B)) *
        (∫ g, Real.exp (pr B g + τ * pr (B' - B) g) ∂μH) ^ 2 := by
    intro τ hτ
    have hMτ : QShape (B + (τ : ℂ) • (B' - B)) := qShape_add hB (qShape_smul hD τ)
    have hRτ : 2 * Real.sqrt (qn (B + (τ : ℂ) • (B' - B))) ≤ 2 * R := by
      have h := sqrt_qn_segment hτ.1 hτ.2 hBR hB'R
      linarith
    have hprτ : ∀ g, pr (B + (τ : ℂ) • (B' - B)) g = pr B g + τ * pr (B' - B) g := fun g ↦ by
      rw [pr_add, pr_smul]
    have h := cov_pr_of hFC hMτ hD hRτ hψm hlip
    simp only [hprτ] at h
    linarith
  have hT := tilt_mean_sub_le (μ := μH) (f := fun g ↦ pr B g) (h := fun g ↦ pr (B' - B) g)
    (continuous_pr B).measurable (continuous_pr (B' - B)).measurable hψm
    (abs_pr_le hB) (abs_pr_le hD) (abs_le_of_chordLip hlip) hcov
  have hBD : ∀ g, pr B g + pr (B' - B) g = pr B' g := fun g ↦ by
    rw [← pr_add]
    congr 1
    abel
  simp only [hBD] at hT
  exact hT

/-- **The one-link Kantorovich statement from a covariance bound in the frame.** -/
theorem tiltKR_of_frameCov {K R : ℝ} (hK0 : 0 ≤ K) (hFC : FrameCov K (2 * R)) : TiltKR K R := by
  intro B B' hB hB' hBR hB'R
  refine ⟨mul_nonneg (mul_nonneg zero_le_two hK0) (Real.sqrt_nonneg _), fun ψ hψm hlip ↦ ?_⟩
  have h1 := mean_diff_le_of hFC hB hB' hBR hB'R hψm hlip
  have hψn : Measurable (fun g ↦ -ψ g) := hψm.neg
  have hlipn : ∀ x y, |(-ψ x) - (-ψ y)| ≤ su2ChordDist x y := fun x y ↦ by
    rw [neg_sub_neg, abs_sub_comm]
    exact hlip x y
  have h2 : (∫ g, -ψ g * Real.exp (pr B' g) ∂μH) / (∫ g, Real.exp (pr B' g) ∂μH) -
      (∫ g, -ψ g * Real.exp (pr B g) ∂μH) / (∫ g, Real.exp (pr B g) ∂μH) ≤
      2 * K * Real.sqrt (qn (B' - B)) := mean_diff_le_of hFC hB hB' hBR hB'R hψn hlipn
  have en : ∀ C : Matrix (Fin 2) (Fin 2) ℂ, ∫ g, -ψ g * Real.exp (pr C g) ∂μH =
      -∫ g, ψ g * Real.exp (pr C g) ∂μH := fun C ↦ by
    rw [← integral_neg]
    congr 1
    funext g
    ring
  rw [en B', en B, neg_div, neg_div] at h2
  have hψ := bm_of_chordLip hψm hlip
  have iB : Integrable (fun g ↦ ψ g * Real.exp (pr B g)) μH := (hψ.mul (bm_exp_pr hB)).integrable
  have iB' : Integrable (fun g ↦ ψ g * Real.exp (pr B' g)) μH :=
    (hψ.mul (bm_exp_pr hB')).integrable
  have e : ∫ g, (tiltDens B g - tiltDens B' g) * ψ g ∂μH =
      (∫ g, ψ g * Real.exp (pr B g) ∂μH) / (∫ g, Real.exp (pr B g) ∂μH) -
        (∫ g, ψ g * Real.exp (pr B' g) ∂μH) / (∫ g, Real.exp (pr B' g) ∂μH) := by
    have e1 : (fun g ↦ (tiltDens B g - tiltDens B' g) * ψ g) = fun g ↦
        (1 / ∫ g', Real.exp (pr B g') ∂μH) * (ψ g * Real.exp (pr B g)) +
          (-(1 / ∫ g', Real.exp (pr B' g') ∂μH)) * (ψ g * Real.exp (pr B' g)) +
          0 * (ψ g * Real.exp (pr B g)) + 0 * (ψ g * Real.exp (pr B g)) := by
      funext g
      unfold tiltDens
      ring
    rw [e1, integral_lin4 iB iB' iB iB]
    ring
  rw [e, abs_le]
  constructor <;> linarith

end Aperanton.OneLinkKantorovichStatementOfSU2FromACovarianceBoundInTheFrame4D
