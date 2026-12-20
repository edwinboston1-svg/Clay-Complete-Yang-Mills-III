/-
  Aperanton.OneLinkKantorovichStatementOfSU2AndTheColdWindowUpToThirteenHundredths4D
  The one-link Kantorovich statement of SU(2), `TiltKR (307/1000) (78/100)`, and the cold
  window of SU(2) up to the coupling `13/100`: from some side on, every box of SU(2) with its
  fundamental character has `swapDefect4D ≤ 1/80` at every coupling `0 ≤ β ≤ 13/100`. Neither
  statement takes a hypothesis.
-/
import Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D
import Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D

set_option linter.style.header false

/-!
# The one-link Kantorovich statement of SU(2) and the cold window up to `13/100`

## What it binds
Root 1305's `SU2ColdWindowUpTo`; `TiltKR`, `tiltDens` of
`Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D`;
`su2ColdWindowUpTo_of_tiltKR` of `Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D`;
`frame_cov_le`, `frame_bound`, `num_bound` and `tilt_mean_sub_le` of the modules on the class
average, on its evaluation, on the numerical inequality and on tilted means; root 482's `pr`,
`qn`, `exists_polar`; root 468's `QShape`.

## The statement it supplies
`su2ColdWindowUpTo_thirteen_hundredths : SU2ColdWindowUpTo (13 / 100)`. Root 1305's
`exists_cold_box_of_window` and `anchor_of_window` take a window as their hypothesis: with
this one they give a cold box at the coupling `13/100` and, for every `β_uv ≤ 13/100`, a side
whose last cold coupling is at least `β_uv`. Root 1508 holds the window up to `2413/20000` by
the Dobrushin row `alphaD` of root 482, whose bound at `2413/20000` is `9999/10000`. Here the
row is the Kantorovich row `150 γ² / (1 - 6 γ²)`, `γ = 2 k β`, of the decimated weight; at
`k = 307/1000`, `β = 13/100` it is below `994/1000`. The end `13/100` lies above
`(11 · 4 / (24 π²)) · log 2 = 0.1288`, the one-loop shift of the coupling of SU(2) over one
doubling of the side.

## What it proves
* `frame_cov_const`: in the frame of the test direction (`B₀` of the shape, `pr B₀ 1 = 0`,
  `kp ≥ 0`), if `2 √qn ((kp / 2) • 1 + B₀) ≤ 156/100` then for every measurable `ψ` of chordal
  Lipschitz constant one, with `e = dens B₀ kp`:
  `∫ e · ∫ ψ sc e - ∫ ψ e · ∫ sc e ≤ (307/1000) (∫ e)²`.
* `negOne_mul_self`, `negOne_inv`, `cov_dir_pos`, `cov_dir`: for a tilt `M` of the shape with
  `2 √qn M ≤ 156/100` and every member `w`, with `e = exp (pr M)`:
  `∫ e · ∫ ψ χ (w ·) e - ∫ ψ e · ∫ χ (w ·) e ≤ 2 (307/1000) (∫ e)²`; the case
  `pr M w⁻¹ ≤ 0` is the case `≥ 0` for `-ψ` and `-w`.
* `cov_pr`: for a tilt `M` with `2 √qn M ≤ 156/100` and every direction `D` of the shape:
  `∫ e · ∫ ψ (pr D) e - ∫ ψ e · ∫ (pr D) e ≤ 2 (307/1000) √qn D (∫ e)²`.
* `sqrt_qn_segment`, `mean_diff_le`: the ball `√qn ≤ R` is convex; for tilts `B`, `B'` of norm
  at most `78/100` the tilted means of `ψ` differ by at most `2 (307/1000) √qn (B' - B)`.
* `tiltKR_holds`: `TiltKR (307 / 1000) (78 / 100)`.
* `su2ColdWindowUpTo_thirteen_hundredths`: `SU2ColdWindowUpTo (13 / 100)`.

## From which hypotheses
None: `tiltKR_holds` and `su2ColdWindowUpTo_thirteen_hundredths` are closed statements.

## How it is proved
A tilt of norm at most `78/100` and a direction `w` are brought to the frame of the test
direction by the translation `g ↦ w⁻¹ g` of the group; there the covariance is at most
`307/1000` by the class average, the folding bound, the exact class moments, the Haar moment
`1 / (20 π)` and the numerical inequality on `κ ≤ 156/100`. The segment lemma integrates the
covariance along the segment from `B` to `B'`. The window follows by the Kantorovich row of
the decimated weight at `6 · (13/100) = 78/100` and `156 (2 · (307/1000) · (13/100))² < 1`.

## The domain of the theorems
SU(2) with its fundamental character on the periodic four-dimensional lattice.
-/

set_option autoImplicit false

namespace Aperanton.OneLinkKantorovichStatementOfSU2AndTheColdWindowUpToThirteenHundredths4D

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D
open Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D
open Aperanton.NumericalInequalityOfTheOneLinkKantorovichResponseOfSU24D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.FluxSurfaceGasTable
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D (abs_pr_le)
open Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatement4D (su2ColdWindowUpTo_of_tiltKR)

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group
local notation "negOne" => ClayYangMillsDefs.su2NegOne

/-- **The covariance bound in the frame, with the constant.** -/
theorem frame_cov_const {B₀ : Matrix (Fin 2) (Fin 2) ℂ} (hB : QShape B₀) (hB1 : pr B₀ 1 = 0)
    {kp : ℝ} (hkp : 0 ≤ kp)
    (hsmall : 2 * Real.sqrt (qn (((kp / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + B₀)) ≤
      156 / 100)
    {ψ : SU2Group → ℝ} (hψm : Measurable ψ)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) :
    (∫ g, dens B₀ kp g ∂μH) * (∫ g, ψ g * sc g * dens B₀ kp g ∂μH) -
        (∫ g, ψ g * dens B₀ kp g ∂μH) * (∫ g, sc g * dens B₀ kp g ∂μH) ≤
      307 / 1000 * (∫ g, dens B₀ kp g ∂μH) ^ 2 := by
  have h1 := frame_cov_le hB hB1 hkp hψm hlip
  obtain ⟨κ, a, b, v, hκ0, ha0, hb0, hab, hkpκ, -, hκM, hv0, -, hvan, hN, hmain⟩ :=
    frame_bound hB hB1 hkp
  have hκ : κ ≤ 156 / 100 := by
    rw [hκM]
    exact hsmall
  have hnum := num_bound hκ0 hκ ha0 hb0 hab hv0 hvan
  unfold Tfun at hnum
  rw [← hkpκ] at hnum
  have hXb0 : 0 ≤ kp * ((shc (2 * kp) + shc kp) / 2) * shc (κ * b) ^ 2 *
      (1 / (20 * Real.pi)) := by
    have h2 := shc_pos (2 * kp)
    have h3 := shc_pos kp
    have h4 := Real.pi_pos
    exact mul_nonneg (mul_nonneg (mul_nonneg hkp (by linarith)) (sq_nonneg _)) (by positivity)
  obtain ⟨Xb, hXb⟩ : ∃ Xb : ℝ, Xb = kp * ((shc (2 * kp) + shc kp) / 2) * shc (κ * b) ^ 2 *
      (1 / (20 * Real.pi)) := ⟨_, rfl⟩
  rw [← hXb] at hmain hnum hXb0
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ∫ g, dens B₀ kp g ∂μH := ⟨_, rfl⟩
  rw [← hNdef] at h1 hmain hN ⊢
  have hN1 : 0 < 1 + κ ^ 2 / 8 := by positivity
  have hD : 0 < (1 + κ ^ 2 / 8) ^ 2 := by positivity
  have hNsq : (1 + κ ^ 2 / 8) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hN1.le hN 2
  have hq0 : 0 ≤ Xb / (1 + κ ^ 2 / 8) ^ 2 := div_nonneg hXb0 hD.le
  have hXle : Xb ≤ N ^ 2 * (Xb / (1 + κ ^ 2 / 8) ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hNsq hq0
    have e : (1 + κ ^ 2 / 8) ^ 2 * (Xb / (1 + κ ^ 2 / 8) ^ 2) = Xb := by
      field_simp
    linarith
  have hfinal := mul_le_mul_of_nonneg_left hnum (sq_nonneg N)
  linarith

lemma negOne_mul_self : negOne * negOne = (1 : SU2Group) := by
  rw [su2_ext_iff, su2_coe_mul, ClayYangMillsDefs.su2NegOne_val, su2_coe_one]
  simp

lemma negOne_inv : (negOne : SU2Group)⁻¹ = negOne :=
  inv_eq_of_mul_eq_one_right negOne_mul_self

/-- The covariance with the coordinate of a direction `w`, where the tilt has a nonnegative
component along `w`. -/
lemma cov_dir_pos {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : QShape M)
    (hR : 2 * Real.sqrt (qn M) ≤ 156 / 100) (w : SU2Group) (hsign : 0 ≤ pr M w⁻¹)
    {ψ : SU2Group → ℝ} (hψm : Measurable ψ)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) :
    (∫ g, Real.exp (pr M g) ∂μH) * (∫ g, ψ g * χ (w * g) * Real.exp (pr M g) ∂μH) -
        (∫ g, ψ g * Real.exp (pr M g) ∂μH) * (∫ g, χ (w * g) * Real.exp (pr M g) ∂μH) ≤
      2 * (307 / 1000) * (∫ g, Real.exp (pr M g) ∂μH) ^ 2 := by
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
      156 / 100 := by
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
  have hF := frame_cov_const hB hB1 hkp0 hsmall hψ'm hlip'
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
lemma cov_dir {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : QShape M)
    (hR : 2 * Real.sqrt (qn M) ≤ 156 / 100) (w : SU2Group) {ψ : SU2Group → ℝ}
    (hψm : Measurable ψ) (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) :
    (∫ g, Real.exp (pr M g) ∂μH) * (∫ g, ψ g * χ (w * g) * Real.exp (pr M g) ∂μH) -
        (∫ g, ψ g * Real.exp (pr M g) ∂μH) * (∫ g, χ (w * g) * Real.exp (pr M g) ∂μH) ≤
      2 * (307 / 1000) * (∫ g, Real.exp (pr M g) ∂μH) ^ 2 := by
  rcases le_total 0 (pr M w⁻¹) with h | h
  · exact cov_dir_pos hM hR w h hψm hlip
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
        2 * (307 / 1000) * (∫ g, Real.exp (pr M g) ∂μH) ^ 2 :=
      cov_dir_pos hM hR (negOne * w) (by rw [hw']; linarith) hψn hlipn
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

/-- **The covariance of a test function with a pairing, under a tilt of norm at most `78/100`.** -/
theorem cov_pr {M D : Matrix (Fin 2) (Fin 2) ℂ} (hM : QShape M) (hD : QShape D)
    (hR : 2 * Real.sqrt (qn M) ≤ 156 / 100) {ψ : SU2Group → ℝ} (hψm : Measurable ψ)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) :
    (∫ g, Real.exp (pr M g) ∂μH) * (∫ g, ψ g * pr D g * Real.exp (pr M g) ∂μH) -
        (∫ g, ψ g * Real.exp (pr M g) ∂μH) * (∫ g, pr D g * Real.exp (pr M g) ∂μH) ≤
      2 * (307 / 1000) * Real.sqrt (qn D) * (∫ g, Real.exp (pr M g) ∂μH) ^ 2 := by
  obtain ⟨δ, w, hδ0, hδ2, hDw⟩ := exists_polar hD
  have hδ : Real.sqrt (qn D) = δ := by
    rw [← hδ2]
    exact Real.sqrt_sq hδ0
  have hprD : ∀ g, pr D g = δ * χ (w * g) := fun g ↦ by rw [hDw, pr_smul, pr_rho]
  have h := cov_dir hM hR w hψm hlip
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

/-- The norm along a segment of tilts. -/
lemma sqrt_qn_segment {B B' : Matrix (Fin 2) (Fin 2) ℂ} {R τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hBR : Real.sqrt (qn B) ≤ R) (hB'R : Real.sqrt (qn B') ≤ R) :
    Real.sqrt (qn (B + (τ : ℂ) • (B' - B))) ≤ R := by
  have e : B + (τ : ℂ) • (B' - B) = ((1 - τ : ℝ) : ℂ) • B + (τ : ℂ) • B' := by
    push_cast
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [e]
  have h1 : Real.sqrt (qn (((1 - τ : ℝ) : ℂ) • B)) = (1 - τ) * Real.sqrt (qn B) := by
    rw [qn_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have h2 : Real.sqrt (qn ((τ : ℂ) • B')) = τ * Real.sqrt (qn B') := by
    rw [qn_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hτ0]
  have h3 := sqrt_qn_add_le (((1 - τ : ℝ) : ℂ) • B) ((τ : ℂ) • B')
  rw [h1, h2] at h3
  have h4 := mul_le_mul_of_nonneg_left hBR (sub_nonneg.mpr hτ1)
  have h5 := mul_le_mul_of_nonneg_left hB'R hτ0
  linarith

/-- The tilted mean of a test function moves by at most `2 (307/1000) √(qn (B' − B))` between two
tilts of norm at most `78/100`. -/
lemma mean_diff_le {B B' : Matrix (Fin 2) (Fin 2) ℂ} (hB : QShape B) (hB' : QShape B')
    (hBR : Real.sqrt (qn B) ≤ 78 / 100) (hB'R : Real.sqrt (qn B') ≤ 78 / 100)
    {ψ : SU2Group → ℝ} (hψm : Measurable ψ)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ su2ChordDist x y) :
    (∫ g, ψ g * Real.exp (pr B' g) ∂μH) / (∫ g, Real.exp (pr B' g) ∂μH) -
        (∫ g, ψ g * Real.exp (pr B g) ∂μH) / (∫ g, Real.exp (pr B g) ∂μH) ≤
      2 * (307 / 1000) * Real.sqrt (qn (B' - B)) := by
  have hD : QShape (B' - B) := qShape_sub hB' hB
  have hcov : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (∫ g, ψ g * pr (B' - B) g * Real.exp (pr B g + τ * pr (B' - B) g) ∂μH) *
          (∫ g, Real.exp (pr B g + τ * pr (B' - B) g) ∂μH) -
        (∫ g, ψ g * Real.exp (pr B g + τ * pr (B' - B) g) ∂μH) *
          (∫ g, pr (B' - B) g * Real.exp (pr B g + τ * pr (B' - B) g) ∂μH) ≤
      2 * (307 / 1000) * Real.sqrt (qn (B' - B)) *
        (∫ g, Real.exp (pr B g + τ * pr (B' - B) g) ∂μH) ^ 2 := by
    intro τ hτ
    have hMτ : QShape (B + (τ : ℂ) • (B' - B)) := qShape_add hB (qShape_smul hD τ)
    have hRτ : 2 * Real.sqrt (qn (B + (τ : ℂ) • (B' - B))) ≤ 156 / 100 := by
      have h := sqrt_qn_segment hτ.1 hτ.2 hBR hB'R
      linarith
    have hprτ : ∀ g, pr (B + (τ : ℂ) • (B' - B)) g = pr B g + τ * pr (B' - B) g := fun g ↦ by
      rw [pr_add, pr_smul]
    have h := cov_pr hMτ hD hRτ hψm hlip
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

/-- **The one-link Kantorovich statement.** -/
theorem tiltKR_holds : TiltKR (307 / 1000) (78 / 100) := by
  intro B B' hB hB' hBR hB'R
  refine ⟨by positivity, fun ψ hψm hlip ↦ ?_⟩
  have h1 := mean_diff_le hB hB' hBR hB'R hψm hlip
  have hψn : Measurable (fun g ↦ -ψ g) := hψm.neg
  have hlipn : ∀ x y, |(-ψ x) - (-ψ y)| ≤ su2ChordDist x y := fun x y ↦ by
    rw [neg_sub_neg, abs_sub_comm]
    exact hlip x y
  have h2 : (∫ g, -ψ g * Real.exp (pr B' g) ∂μH) / (∫ g, Real.exp (pr B' g) ∂μH) -
      (∫ g, -ψ g * Real.exp (pr B g) ∂μH) / (∫ g, Real.exp (pr B g) ∂μH) ≤
      2 * (307 / 1000) * Real.sqrt (qn (B' - B)) := mean_diff_le hB hB' hBR hB'R hψn hlipn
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

/-- **The cold window up to `13/100`.** -/
theorem su2ColdWindowUpTo_thirteen_hundredths : SU2ColdWindowUpTo (13 / 100) :=
  su2ColdWindowUpTo_of_tiltKR (β_max := 13 / 100) (k := 307 / 1000)
    (by norm_num) (by norm_num)
    (by
      rw [show (6 : ℝ) * (13 / 100) = 78 / 100 by norm_num]
      exact tiltKR_holds)
    (by norm_num)

end Aperanton.OneLinkKantorovichStatementOfSU2AndTheColdWindowUpToThirteenHundredths4D
