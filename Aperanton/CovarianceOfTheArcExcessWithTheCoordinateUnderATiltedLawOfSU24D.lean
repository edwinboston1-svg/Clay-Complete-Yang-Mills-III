/-
  Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D
  The covariance of the excess of the arc over the chord with the coordinate under a tilted
  law of SU(2), in the frame of the test direction. With `dens B₀ kp g = exp (kp · sc g +
  pr B₀ g)`, `pr B₀ 1 = 0`, `kp ≥ 0` and `F g = fhat (χ g)`:
  `∫ dens · ∫ F sc dens - ∫ F dens · ∫ sc dens ≤
  kp · (shc (2 kp) + shc kp) / 2 · shc (2 √qn B₀)² / (20 π)`.
-/
import Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D

set_option linter.style.header false

/-!
# The covariance of the arc excess with the coordinate under a tilted law of SU(2)

## What it binds
Root 482's `shc`, `shc_mono`, `pair_law`; `weighted_two_point_le` and
`weight_transfer_two_point` of
`Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds`; `fhat`, `fhat_comon`
and `haar_moment` of `Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D`;
`sc`, `dens` and the reflection of the two modules on the class average.

## The statement it supplies
`X_le` is the second term of the right side of `frame_bound` in
`Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D`.

## What it proves
* `sinh_le_mul_shc`, `kernel_le`: `sinh z ≤ z · shc Z` for `0 ≤ z ≤ Z`; for `κ ≥ 0`,
  `|t| ≤ |u| ≤ 1`,
  `u sinh (κ u) cosh (κ t) - t sinh (κ t) cosh (κ u) ≤ κ (shc (2 κ) + shc κ) / 2 · (u² - t²)`.
* `bm_congr`, `bm_F`, `bm_sinh`, `bm_cosh`, `bm_sq`, `bm_pr`, `bm_dens`: boundedness and
  measurability of the functions that occur.
* `fhat_neg`, `chi_refl'`, `integral_comp_refl`, `integral_dens_even`, `integral_dens_odd`:
  under the reflection, `χ` changes sign and Haar integrals are unchanged; against a function
  even under the reflection the density `dens B₀ kp` integrates as `cosh (kp · sc) exp (pr B₀)`,
  against an odd one as `sinh (kp · sc) exp (pr B₀)`.
* `class_weight_le`: for `H` continuous and nonnegative on `[-2, 2]`,
  `∫ H (χ g) exp (pr B₀ g) ≤ shc (2 √qn B₀) · ∫ H (χ g)`.
* `X_le`: for `B₀` of the shape with `pr B₀ 1 = 0` and `kp ≥ 0`, with `e = dens B₀ kp` and
  `F g = fhat (χ g)`:
  `∫ e · ∫ F sc e - ∫ F e · ∫ sc e ≤ kp (shc (2 kp) + shc kp) / 2 · shc (2 √qn B₀)² / (20 π)`.

## How it is proved
The two integrals are symmetrised under the reflection; the weighted two-point comparison
with the kernel bound reduces the covariance to that of `F` with `sc²` under the transverse
weight; the transverse weight is removed by the pair law of root 482 at the cost of
`shc (2 √qn B₀)` twice; what remains is the Haar moment `1 / (20 π)`.

## The domain of the theorems
SU(2) with its fundamental character and probability Haar measure.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D (abs_pr_le)

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-! ### The kernel -/

lemma sinh_le_mul_shc {z Z : ℝ} (hz : 0 ≤ z) (hzZ : z ≤ Z) : Real.sinh z ≤ z * shc Z := by
  rcases hz.eq_or_lt with h | h
  · rw [← h]
    simp
  · have h1 := shc_mono hz hzZ
    rw [shc_eq h.ne'] at h1
    have h2 := (div_le_iff₀ h).mp h1
    linarith

lemma kernel_le {κ u t : ℝ} (hκ : 0 ≤ κ) (h : |t| ≤ |u|) (hu : |u| ≤ 1) :
    u * Real.sinh (κ * u) * Real.cosh (κ * t) - t * Real.sinh (κ * t) * Real.cosh (κ * u) ≤
      κ * ((shc (2 * κ) + shc κ) / 2) * (u ^ 2 - t ^ 2) := by
  have ev : ∀ z : ℝ, z * Real.sinh (κ * z) = |z| * Real.sinh (κ * |z|) := by
    intro z
    rcases abs_cases z with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
    · rw [h1, mul_neg, Real.sinh_neg]
      ring
  have evc : ∀ z : ℝ, Real.cosh (κ * z) = Real.cosh (κ * |z|) := by
    intro z
    rcases abs_cases z with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
    · rw [h1, mul_neg, Real.cosh_neg]
  rw [ev u, ev t, evc u, evc t, ← sq_abs u, ← sq_abs t]
  have hU := abs_nonneg u
  have hV := abs_nonneg t
  have hκU : κ * |u| ≤ κ := by
    have h3 := mul_le_mul_of_nonneg_left hu hκ
    linarith
  have hκV : κ * |t| ≤ κ * |u| := mul_le_mul_of_nonneg_left h hκ
  have hκV0 : 0 ≤ κ * |t| := mul_nonneg hκ hV
  have h1 := Real.sinh_add (κ * |u|) (κ * |t|)
  have h2 := Real.sinh_sub (κ * |u|) (κ * |t|)
  have key : |u| * Real.sinh (κ * |u|) * Real.cosh (κ * |t|) -
      |t| * Real.sinh (κ * |t|) * Real.cosh (κ * |u|) =
      (|u| - |t|) / 2 * Real.sinh (κ * |u| + κ * |t|) +
        (|u| + |t|) / 2 * Real.sinh (κ * |u| - κ * |t|) := by
    rw [h1, h2]
    ring
  rw [key]
  have b1 : Real.sinh (κ * |u| + κ * |t|) ≤ (κ * |u| + κ * |t|) * shc (2 * κ) :=
    sinh_le_mul_shc (by linarith) (by linarith)
  have b2 : Real.sinh (κ * |u| - κ * |t|) ≤ (κ * |u| - κ * |t|) * shc κ :=
    sinh_le_mul_shc (by linarith) (by linarith)
  have c1 := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ (|u| - |t|) / 2)
  have c2 := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ (|u| + |t|) / 2)
  calc (|u| - |t|) / 2 * Real.sinh (κ * |u| + κ * |t|) +
        (|u| + |t|) / 2 * Real.sinh (κ * |u| - κ * |t|)
      ≤ (|u| - |t|) / 2 * ((κ * |u| + κ * |t|) * shc (2 * κ)) +
        (|u| + |t|) / 2 * ((κ * |u| - κ * |t|) * shc κ) := add_le_add c1 c2
    _ = κ * ((shc (2 * κ) + shc κ) / 2) * (|u| ^ 2 - |t| ^ 2) := by ring

/-! ### Bounded measurable functions of the frame -/

lemma bm_congr {Ω : Type*} [MeasurableSpace Ω] {F G : Ω → ℝ} (h : BM F)
    (hfg : ∀ x, G x = F x) : BM G := by
  have e : G = F := funext hfg
  rw [e]
  exact h

variable {B₀ : Matrix (Fin 2) (Fin 2) ℂ}

lemma bm_F : BM (fun g : SU2Group ↦ fhat (χ g)) :=
  ⟨(continuous_fhat.comp continuous_chi).measurable, Real.pi / 2 + 1, fun g ↦
    abs_fhat_le (show |χ g / 2| ≤ 1 from abs_sc_le g)⟩

lemma bm_sinh (kp : ℝ) : BM (fun g : SU2Group ↦ Real.sinh (kp * sc g)) :=
  bm_congr ((((bm_sc.const_mul kp).exp).sub ((bm_sc.const_mul kp).neg.exp)).const_mul (1 / 2))
    (fun g ↦ by
      show Real.sinh (kp * sc g) =
        1 / 2 * (Real.exp (kp * sc g) - Real.exp (-(kp * sc g)))
      rw [Real.sinh_eq]
      ring)

lemma bm_cosh (kp : ℝ) : BM (fun g : SU2Group ↦ Real.cosh (kp * sc g)) :=
  bm_congr ((((bm_sc.const_mul kp).exp).add ((bm_sc.const_mul kp).neg.exp)).const_mul (1 / 2))
    (fun g ↦ by
      show Real.cosh (kp * sc g) =
        1 / 2 * (Real.exp (kp * sc g) + Real.exp (-(kp * sc g)))
      rw [Real.cosh_eq]
      ring)

lemma bm_sq : BM (fun g : SU2Group ↦ sc g ^ 2) :=
  bm_congr (bm_sc.mul bm_sc) (fun g ↦ by
    show sc g ^ 2 = sc g * sc g
    ring)

lemma bm_pr (hB : QShape B₀) : BM (fun g : SU2Group ↦ pr B₀ g) :=
  ⟨(continuous_pr B₀).measurable, 2 * Real.sqrt (qn B₀), abs_pr_le hB⟩

lemma bm_dens (hB : QShape B₀) (kp : ℝ) : BM (dens B₀ kp) :=
  bm_congr (((bm_sc.const_mul kp).add (bm_pr hB)).exp) (fun _ ↦ rfl)

lemma fhat_neg (t : ℝ) : fhat (-t) = fhat t := by
  unfold fhat
  rw [neg_div, abs_neg]

lemma chi_refl' (g : SU2Group) : χ (reflNeg g) = -χ g := by
  have h := chi_refl g
  linarith

/-! ### Symmetrisation -/

lemma integral_comp_refl {T : SU2Group → ℝ} (hT : BM T) :
    ∫ g, T (reflNeg g) ∂μH = ∫ g, T g ∂μH := by
  have h := integral_map (μ := μH) measurable_refl.aemeasurable (f := T)
    (by rw [map_refl]; exact hT.1.aestronglyMeasurable)
  rw [map_refl] at h
  exact h.symm

lemma integral_dens_even (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) (kp : ℝ) {Φ : SU2Group → ℝ}
    (hΦ : BM Φ) (hev : ∀ g, Φ (reflNeg g) = Φ g) :
    ∫ g, Φ g * dens B₀ kp g ∂μH =
      ∫ g, Φ g * Real.cosh (kp * sc g) * Real.exp (pr B₀ g) ∂μH := by
  have hdbm : BM (fun g ↦ Φ g * dens B₀ kp g) := hΦ.mul (bm_dens hB kp)
  have hR : ∫ g, Φ (reflNeg g) * dens B₀ kp (reflNeg g) ∂μH =
      ∫ g, Φ g * dens B₀ kp g ∂μH := integral_comp_refl hdbm
  have hsum : ∫ g, Φ g * dens B₀ kp g ∂μH = ∫ g, (1 / 2 : ℝ) *
      (Φ g * dens B₀ kp g + Φ (reflNeg g) * dens B₀ kp (reflNeg g)) ∂μH := by
    rw [integral_const_mul, integral_add hdbm.integrable (hdbm.comp measurable_refl).integrable,
      hR]
    ring
  rw [hsum]
  congr 1
  funext g
  rw [hev g]
  unfold dens
  rw [sc_refl, pr_refl hB1, Real.cosh_eq, mul_neg, Real.exp_add, Real.exp_add]
  ring

lemma integral_dens_odd (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) (kp : ℝ) {Φ : SU2Group → ℝ}
    (hΦ : BM Φ) (hodd : ∀ g, Φ (reflNeg g) = -Φ g) :
    ∫ g, Φ g * dens B₀ kp g ∂μH =
      ∫ g, Φ g * Real.sinh (kp * sc g) * Real.exp (pr B₀ g) ∂μH := by
  have hdbm : BM (fun g ↦ Φ g * dens B₀ kp g) := hΦ.mul (bm_dens hB kp)
  have hR : ∫ g, Φ (reflNeg g) * dens B₀ kp (reflNeg g) ∂μH =
      ∫ g, Φ g * dens B₀ kp g ∂μH := integral_comp_refl hdbm
  have hsum : ∫ g, Φ g * dens B₀ kp g ∂μH = ∫ g, (1 / 2 : ℝ) *
      (Φ g * dens B₀ kp g + Φ (reflNeg g) * dens B₀ kp (reflNeg g)) ∂μH := by
    rw [integral_const_mul, integral_add hdbm.integrable (hdbm.comp measurable_refl).integrable,
      hR]
    ring
  rw [hsum]
  congr 1
  funext g
  rw [hodd g]
  unfold dens
  rw [sc_refl, pr_refl hB1, Real.sinh_eq, mul_neg, Real.exp_add, Real.exp_add]
  ring

/-! ### Removal of the transverse weight -/

/-- Against a nonnegative class function the transverse weight costs at most the factor
`shc (2 √(qn B₀))`. -/
lemma class_weight_le (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {H : ℝ → ℝ} (hH : Continuous H)
    (hH0 : ∀ t ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ H t) :
    ∫ g, H (χ g) * Real.exp (pr B₀ g) ∂μH ≤
      shc (2 * Real.sqrt (qn B₀)) * ∫ g, H (χ g) ∂μH := by
  obtain ⟨r, u, hr0, hr2, hBu⟩ := exists_polar hB
  have hr : Real.sqrt (qn B₀) = r := by
    rw [← hr2]
    exact Real.sqrt_sq hr0
  have hpr : ∀ g, pr B₀ g = r * χ (u * g) := fun g ↦ by rw [hBu, pr_smul, pr_rho]
  rw [hr]
  rcases hr0.eq_or_lt with h0 | hpos
  · have he : ∀ g, Real.exp (pr B₀ g) = 1 := fun g ↦ by
      rw [hpr, ← h0, zero_mul, Real.exp_zero]
    have hs : shc (2 * r) = 1 := by rw [← h0, mul_zero, shc_zero]
    have e0 : ∫ g, H (χ g) * Real.exp (pr B₀ g) ∂μH = ∫ g, H (χ g) ∂μH := by
      simp only [he, mul_one]
    exact le_of_eq (by rw [e0, hs, one_mul])
  · have hχu : χ u = 0 := by
      have h1 := hpr 1
      rw [hB1, mul_one] at h1
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact absurd h2 hpos.ne'
      · exact h2
    have hp : ∫ g, H (χ g) * Real.exp (r * χ (u * g)) ∂μH =
        1 / Real.pi * ∫ t in (-1 : ℝ)..1, H (2 * t) * Psi (2 * r) (1 - t ^ 2) :=
      pair_law hχu r hH
    have hp0 : ∫ g, H (χ g) ∂μH =
        1 / Real.pi * ∫ t in (-1 : ℝ)..1, H (2 * t) * Psi 0 (1 - t ^ 2) := by
      have h := pair_law hχu 0 hH
      simp only [zero_mul, Real.exp_zero, mul_one, mul_zero] at h
      exact h
    have e1 : ∫ g, H (χ g) * Real.exp (pr B₀ g) ∂μH =
        ∫ g, H (χ g) * Real.exp (r * χ (u * g)) ∂μH := by
      congr 1
      funext g
      rw [hpr]
    rw [e1, hp, hp0]
    have hcΨ : ∀ k : ℝ, Continuous fun t : ℝ ↦ H (2 * t) * Psi k (1 - t ^ 2) := fun k ↦
      (hH.comp (continuous_const.mul continuous_id)).mul
        ((continuous_Psi k).comp (continuous_const.sub (continuous_id.pow 2)))
    have hmono : ∫ t in (-1 : ℝ)..1, H (2 * t) * Psi (2 * r) (1 - t ^ 2) ≤
        ∫ t in (-1 : ℝ)..1, shc (2 * r) * (H (2 * t) * Psi 0 (1 - t ^ 2)) := by
      refine intervalIntegral.integral_mono_on (by norm_num) ((hcΨ _).intervalIntegrable _ _)
        ((continuous_const.mul (hcΨ 0)).intervalIntegrable _ _) fun t ht ↦ ?_
      have hv0 : 0 ≤ 1 - t ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (by linarith [ht.1] : (0 : ℝ) ≤ 1 + t)]
      have hv1 : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
      have hs1 : Real.sqrt (1 - t ^ 2) ≤ 1 := Real.sqrt_le_one.mpr hv1
      have hs0 : 0 ≤ Real.sqrt (1 - t ^ 2) := Real.sqrt_nonneg _
      have hH2 : 0 ≤ H (2 * t) := hH0 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2r : 0 ≤ 2 * r := by linarith
      have hsh : shc (2 * r * Real.sqrt (1 - t ^ 2)) ≤ shc (2 * r) :=
        shc_mono (mul_nonneg h2r hs0) (by nlinarith [mul_le_mul_of_nonneg_left hs1 h2r])
      unfold Psi
      rw [zero_mul, shc_zero, mul_one]
      have h3 := mul_le_mul_of_nonneg_left hsh
        (mul_nonneg hH2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs0))
      linarith
    rw [intervalIntegral.integral_const_mul] at hmono
    have hπ : 0 ≤ 1 / Real.pi := by positivity
    calc 1 / Real.pi * ∫ t in (-1 : ℝ)..1, H (2 * t) * Psi (2 * r) (1 - t ^ 2)
        ≤ 1 / Real.pi * (shc (2 * r) * ∫ t in (-1 : ℝ)..1, H (2 * t) * Psi 0 (1 - t ^ 2)) :=
          mul_le_mul_of_nonneg_left hmono hπ
      _ = shc (2 * r) * (1 / Real.pi * ∫ t in (-1 : ℝ)..1, H (2 * t) * Psi 0 (1 - t ^ 2)) := by
          ring

/-! ### The bound -/

/-- **The covariance of the arc excess with the coordinate.** -/
theorem X_le (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {kp : ℝ} (hkp : 0 ≤ kp) :
    (∫ g, dens B₀ kp g ∂μH) * (∫ g, fhat (χ g) * sc g * dens B₀ kp g ∂μH) -
        (∫ g, fhat (χ g) * dens B₀ kp g ∂μH) * (∫ g, sc g * dens B₀ kp g ∂μH) ≤
      kp * ((shc (2 * kp) + shc kp) / 2) * shc (2 * Real.sqrt (qn B₀)) ^ 2 *
        (1 / (20 * Real.pi)) := by
  have hcf := continuous_fhat
  have he0 : ∀ g : SU2Group, 0 ≤ Real.exp (pr B₀ g) := fun g ↦ (Real.exp_pos _).le
  have hA : BM (fun g : SU2Group ↦ sc g * Real.sinh (kp * sc g)) := bm_sc.mul (bm_sinh kp)
  -- symmetrisation
  have s0 : ∫ g, dens B₀ kp g ∂μH =
      ∫ g, Real.cosh (kp * sc g) * Real.exp (pr B₀ g) ∂μH := by
    have h := integral_dens_even hB hB1 kp (Φ := fun _ ↦ (1 : ℝ)) (BM.const 1) (fun _ ↦ rfl)
    simp only [one_mul] at h
    exact h
  have s1 : ∫ g, fhat (χ g) * sc g * dens B₀ kp g ∂μH =
      ∫ g, fhat (χ g) * (sc g * Real.sinh (kp * sc g)) * Real.exp (pr B₀ g) ∂μH := by
    have h : ∫ g, fhat (χ g) * sc g * dens B₀ kp g ∂μH =
        ∫ g, fhat (χ g) * sc g * Real.sinh (kp * sc g) * Real.exp (pr B₀ g) ∂μH :=
      integral_dens_odd hB hB1 kp (Φ := fun g ↦ fhat (χ g) * sc g) (bm_F.mul bm_sc)
        (fun g ↦ by
          show fhat (χ (reflNeg g)) * sc (reflNeg g) = -(fhat (χ g) * sc g)
          rw [chi_refl', fhat_neg, sc_refl]
          ring)
    rw [h]
    congr 1
    funext g
    ring
  have s2 : ∫ g, fhat (χ g) * dens B₀ kp g ∂μH =
      ∫ g, fhat (χ g) * Real.cosh (kp * sc g) * Real.exp (pr B₀ g) ∂μH :=
    integral_dens_even hB hB1 kp (Φ := fun g ↦ fhat (χ g)) bm_F (fun g ↦ by
      show fhat (χ (reflNeg g)) = fhat (χ g)
      rw [chi_refl', fhat_neg])
  have s3 : ∫ g, sc g * dens B₀ kp g ∂μH =
      ∫ g, sc g * Real.sinh (kp * sc g) * Real.exp (pr B₀ g) ∂μH :=
    integral_dens_odd hB hB1 kp (Φ := sc) bm_sc sc_refl
  -- the weighted two-point comparison with the kernel bound
  have hc0 : 0 ≤ kp * ((shc (2 * kp) + shc kp) / 2) := by
    have h1 := shc_pos (2 * kp)
    have h2 := shc_pos kp
    exact mul_nonneg hkp (by linarith)
  have hpt : ∀ x y : SU2Group, (fhat (χ x) - fhat (χ y)) *
      (sc x * Real.sinh (kp * sc x) * Real.cosh (kp * sc y) -
        sc y * Real.sinh (kp * sc y) * Real.cosh (kp * sc x)) ≤
      kp * ((shc (2 * kp) + shc kp) / 2) * ((fhat (χ x) - fhat (χ y)) * (sc x ^ 2 - sc y ^ 2)) := by
    intro x y
    rcases le_total (|sc y|) (|sc x|) with h | h
    · have hF : fhat (χ y) ≤ fhat (χ x) :=
        fhat_mono (show |χ y / 2| ≤ |χ x / 2| from h) (show |χ x / 2| ≤ 1 from abs_sc_le x)
      have hk := kernel_le hkp h (abs_sc_le x)
      calc (fhat (χ x) - fhat (χ y)) *
            (sc x * Real.sinh (kp * sc x) * Real.cosh (kp * sc y) -
              sc y * Real.sinh (kp * sc y) * Real.cosh (kp * sc x))
          ≤ (fhat (χ x) - fhat (χ y)) *
            (kp * ((shc (2 * kp) + shc kp) / 2) * (sc x ^ 2 - sc y ^ 2)) :=
            mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hF)
        _ = kp * ((shc (2 * kp) + shc kp) / 2) *
            ((fhat (χ x) - fhat (χ y)) * (sc x ^ 2 - sc y ^ 2)) := by ring
    · have hF : fhat (χ x) ≤ fhat (χ y) :=
        fhat_mono (show |χ x / 2| ≤ |χ y / 2| from h) (show |χ y / 2| ≤ 1 from abs_sc_le y)
      have hk := kernel_le hkp h (abs_sc_le y)
      have hk' : kp * ((shc (2 * kp) + shc kp) / 2) * (sc x ^ 2 - sc y ^ 2) ≤
          sc x * Real.sinh (kp * sc x) * Real.cosh (kp * sc y) -
            sc y * Real.sinh (kp * sc y) * Real.cosh (kp * sc x) := by linarith
      calc (fhat (χ x) - fhat (χ y)) *
            (sc x * Real.sinh (kp * sc x) * Real.cosh (kp * sc y) -
              sc y * Real.sinh (kp * sc y) * Real.cosh (kp * sc x))
          ≤ (fhat (χ x) - fhat (χ y)) *
            (kp * ((shc (2 * kp) + shc kp) / 2) * (sc x ^ 2 - sc y ^ 2)) :=
            mul_le_mul_of_nonpos_left hk' (sub_nonpos.mpr hF)
        _ = kp * ((shc (2 * kp) + shc kp) / 2) *
            ((fhat (χ x) - fhat (χ y)) * (sc x ^ 2 - sc y ^ 2)) := by ring
  have h2 : (∫ g, fhat (χ g) * (sc g * Real.sinh (kp * sc g)) * Real.exp (pr B₀ g) ∂μH) *
        (∫ g, Real.cosh (kp * sc g) * Real.exp (pr B₀ g) ∂μH) -
      (∫ g, fhat (χ g) * Real.cosh (kp * sc g) * Real.exp (pr B₀ g) ∂μH) *
        (∫ g, sc g * Real.sinh (kp * sc g) * Real.exp (pr B₀ g) ∂μH) ≤
      kp * ((shc (2 * kp) + shc kp) / 2) *
        ((∫ g, fhat (χ g) * sc g ^ 2 * Real.exp (pr B₀ g) ∂μH) *
            (∫ g, Real.exp (pr B₀ g) ∂μH) -
          (∫ g, fhat (χ g) * Real.exp (pr B₀ g) ∂μH) *
            (∫ g, sc g ^ 2 * Real.exp (pr B₀ g) ∂μH)) :=
    weighted_two_point_le (μ := μH) bm_F hA (bm_cosh kp) bm_sq (bm_exp_pr hB) he0 hpt
  -- removal of the transverse weight
  have hT1 : ∀ x : SU2Group,
      ∫ y, (fhat (χ x) - fhat (χ y)) * (sc x ^ 2 - sc y ^ 2) * Real.exp (pr B₀ y) ∂μH ≤
        shc (2 * Real.sqrt (qn B₀)) *
          ∫ y, (fhat (χ x) - fhat (χ y)) * (sc x ^ 2 - sc y ^ 2) ∂μH := fun x ↦
    class_weight_le hB hB1 (H := fun t ↦ (fhat (χ x) - fhat t) * (sc x ^ 2 - (t / 2) ^ 2))
      (by fun_prop) (fun t ht ↦
        fhat_comon (show |χ x / 2| ≤ 1 from abs_sc_le x)
          (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  have h1c : ∫ _y : SU2Group, (1 : ℝ) ∂μH = 1 := by simp
  have hT2 : ∫ x, (fhat (χ x) * sc x ^ 2 - fhat (χ x) * (∫ y, sc y ^ 2 ∂μH) -
        sc x ^ 2 * (∫ y, fhat (χ y) ∂μH) + ∫ y, fhat (χ y) * sc y ^ 2 ∂μH) *
          Real.exp (pr B₀ x) ∂μH ≤
      shc (2 * Real.sqrt (qn B₀)) *
        ∫ x, (fhat (χ x) * sc x ^ 2 - fhat (χ x) * (∫ y, sc y ^ 2 ∂μH) -
          sc x ^ 2 * (∫ y, fhat (χ y) ∂μH) + ∫ y, fhat (χ y) * sc y ^ 2 ∂μH) ∂μH :=
    class_weight_le hB hB1
      (H := fun t ↦ fhat t * (t / 2) ^ 2 - fhat t * (∫ y, sc y ^ 2 ∂μH) -
        (t / 2) ^ 2 * (∫ y, fhat (χ y) ∂μH) + ∫ y, fhat (χ y) * sc y ^ 2 ∂μH)
      (by fun_prop) (fun t ht ↦ by
        have ht' : |t / 2| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have e : fhat t * (t / 2) ^ 2 - fhat t * (∫ y, sc y ^ 2 ∂μH) -
            (t / 2) ^ 2 * (∫ y, fhat (χ y) ∂μH) + ∫ y, fhat (χ y) * sc y ^ 2 ∂μH =
            ∫ y, (fhat t - fhat (χ y)) * ((t / 2) ^ 2 - sc y ^ 2) ∂μH := by
          have e2 : (fun y : SU2Group ↦ (fhat t - fhat (χ y)) * ((t / 2) ^ 2 - sc y ^ 2)) =
              fun y ↦ (fhat t * (t / 2) ^ 2) * (1 : ℝ) + (-(fhat t)) * sc y ^ 2 +
                (-((t / 2) ^ 2)) * fhat (χ y) + 1 * (fhat (χ y) * sc y ^ 2) := by
            funext y
            ring
          rw [e2, integral_lin4 (integrable_const 1) bm_sq.integrable bm_F.integrable
            (bm_F.mul bm_sq).integrable, h1c]
          ring
        rw [e]
        exact integral_nonneg fun y ↦
          fhat_comon ht' (show |χ y / 2| ≤ 1 from abs_sc_le y))
  have h3 : (∫ g, fhat (χ g) * sc g ^ 2 * Real.exp (pr B₀ g) ∂μH) *
        (∫ g, Real.exp (pr B₀ g) ∂μH) -
      (∫ g, fhat (χ g) * Real.exp (pr B₀ g) ∂μH) *
        (∫ g, sc g ^ 2 * Real.exp (pr B₀ g) ∂μH) ≤
      shc (2 * Real.sqrt (qn B₀)) ^ 2 *
        ((∫ g, fhat (χ g) * sc g ^ 2 ∂μH) -
          (∫ g, fhat (χ g) ∂μH) * (∫ g, sc g ^ 2 ∂μH)) :=
    weight_transfer_two_point (μ := μH) bm_F bm_sq (bm_exp_pr hB) he0 (shc_pos _).le hT1 hT2
  -- the Haar moment
  have h4 : (∫ g, fhat (χ g) * sc g ^ 2 ∂μH) -
      (∫ g, fhat (χ g) ∂μH) * (∫ g, sc g ^ 2 ∂μH) = 1 / (20 * Real.pi) := by
    have hm := haar_moment
    have e : (fun g : SU2Group ↦ fhat (χ g) * (sc g ^ 2 - 1 / 4)) = fun g ↦
        1 * (fhat (χ g) * sc g ^ 2) + (-(1 / 4)) * fhat (χ g) + 0 * fhat (χ g) +
          0 * fhat (χ g) := by
      funext g
      ring
    rw [e, integral_lin4 (bm_F.mul bm_sq).integrable bm_F.integrable bm_F.integrable
      bm_F.integrable] at hm
    rw [integral_sc_sq]
    linarith
  rw [h4] at h3
  have h5 := mul_le_mul_of_nonneg_left h3 hc0
  rw [s0, s1, s2, s3]
  calc (∫ g, Real.cosh (kp * sc g) * Real.exp (pr B₀ g) ∂μH) *
        (∫ g, fhat (χ g) * (sc g * Real.sinh (kp * sc g)) * Real.exp (pr B₀ g) ∂μH) -
      (∫ g, fhat (χ g) * Real.cosh (kp * sc g) * Real.exp (pr B₀ g) ∂μH) *
        (∫ g, sc g * Real.sinh (kp * sc g) * Real.exp (pr B₀ g) ∂μH)
      ≤ kp * ((shc (2 * kp) + shc kp) / 2) *
        (shc (2 * Real.sqrt (qn B₀)) ^ 2 * (1 / (20 * Real.pi))) := by linarith
    _ = kp * ((shc (2 * kp) + shc kp) / 2) * shc (2 * Real.sqrt (qn B₀)) ^ 2 *
        (1 / (20 * Real.pi)) := by ring

end Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D
