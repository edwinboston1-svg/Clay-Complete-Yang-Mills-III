/-
  Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D
  The covariance bound in the frame of the test direction, with the anisotropy term of the exact
  class moments kept. With `κ` twice the norm of the tilt, `a`, `b` the cosine and sine of its
  angle to the test direction, `v` the transverse variance of root 482 and
  `c = a (a - (3/2) b (a² - b²))`, the covariance of `sc + exc` with `sc` under the tilted
  density is at most `N² (v + a b³ κ² v² - (κ² v² - 1 + 4 v) c)` plus the term of the arc
  excess, and `(κ² + 4) v² + 3 v ≥ 1`.
-/
import Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D
import Aperanton.SharperLowerTuranBoundOfTheOneLinkIntegralsOfSU24D

set_option linter.style.header false

/-!
# The one-link covariance bound of SU(2) with the anisotropy term kept

## What it binds
Root 482's `class_moments_exact`, `hbJ`, `hbK`, `ibp_a`, `ibp_b`, `J_pos`, `aniso_ge`, `vq`,
`vq_pos`, `vq_le`, `hbJ4_eq_vq`, `shc`; `X_le` of
`Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D`; `exists_polar_nonneg`,
`exists_decomp`, `integral_exp_sc_ge`, `bm_cube` and the proof of `frame_bound` of
`Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D`;
`vq_lower_sharp` of `Aperanton.SharperLowerTuranBoundOfTheOneLinkIntegralsOfSU24D`.

## The statement it supplies
The certificate of `frame_bound` is
`E - (J L / 3 + a b³ κ² L² / 9) = -Δ · a (a - (3/2) b (a² - b²)) + (J L / 3) (a² + b² - 1)`,
`9 Δ = κ² L² - 9 J² + 12 J L ≥ 0`, and `frame_bound` leaves the term of `Δ` out. With
`L = 3 v J` that term is `-J² δ c`, `δ = κ² v² - 1 + 4 v`, `c = a (a - (3/2) b (a² - b²))`. Here
it is kept: the first part of the bound is the exact value `v + a b³ κ² v² - δ c`, which
decreases in `v` where `c ≥ 1/4`, and the lower bound of `v` is the sharper Turán bound
`(κ² + 4) v² + 3 v ≥ 1`. `frame_bound_kept` is the statement that the numerical inequality of
`Aperanton.TableOfCellsOfTheOneLinkResponseOfSU2WithTheAnisotropyTermKept4D` closes.

## What it proves
* `ab_cube_le`: for `a ≥ 0`, `b ≥ 0` with `a² + b² = 1`,
  `a b³ ≤ a (a - (3/2) b (a² - b²))`.
* `frame_bound_kept`: for `B₀` of the shape with `pr B₀ 1 = 0` and `kp ≥ 0` there are `κ`, `a`,
  `b`, `v` with `κ ≥ 0`, `a ≥ 0`, `b ≥ 0`, `a² + b² = 1`, `kp = κ a`, `2 √qn B₀ = κ b`,
  `κ = 2 √qn ((kp / 2) • 1 + B₀)`, `0 < v ≤ 1/4`, `1 ≤ (κ² + 4) v² + 3 v`,
  `(2/3) κ² v² + 4 v ≤ 1`, `1 + κ² / 8 ≤ ∫ dens B₀ kp`, and, with `e = dens B₀ kp`,
  `∫ e · ∫ (sc + exc B₀) sc e - ∫ (sc + exc B₀) e · ∫ sc e`
  `≤ (∫ e)² (v + a b³ κ² v² - (κ² v² - 1 + 4 v) · a (a - (3/2) b (a² - b²)))`
  `+ kp (shc (2 kp) + shc kp) / 2 · shc (κ b)² / (20 π)`.

## From which hypotheses
`QShape B₀`, `pr B₀ 1 = 0`, `kp ≥ 0`.

## The domain of the theorems
SU(2) with its fundamental character and probability Haar measure.
-/

set_option autoImplicit false

namespace Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open Aperanton.HaarMomentOfTheArcExcessOverTheChordOnSU2IsOneOverTwentyPi4D
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateUnderATiltedLawOfSU24D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.CanonicalStarOfSU2AndTheOneLinkKantorovichStatement4D (sqrt_qn_smul_rho)
open Aperanton.OneLinkCovarianceBoundOfSU2EvaluatedByTheExactClassMoments4D
open Aperanton.SharperLowerTuranBoundOfTheOneLinkIntegralsOfSU24D (vq_lower_sharp)

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-- On the quarter circle `a b³ ≤ a (a - (3/2) b (a² - b²))`: the difference is
`(a / 2) (2 a³ - 3 a² b + 2 a b² + b³)`, and
`2 a³ - 3 a² b + 2 a b² + b³ = a (2 (a - (3/4) b)² + (7/8) b²) + b³`. -/
lemma ab_cube_le {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) :
    a * b ^ 3 ≤ a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2)) := by
  have e : 2 * a ^ 3 - 3 * a ^ 2 * b + 2 * a * b ^ 2 + b ^ 3 =
      a * (2 * (a - 3 / 4 * b) ^ 2 + 7 / 8 * b ^ 2) + b ^ 3 := by ring
  have h1 : 0 ≤ 2 * a ^ 3 - 3 * a ^ 2 * b + 2 * a * b ^ 2 + b ^ 3 := by
    rw [e]
    exact add_nonneg (mul_nonneg ha0 (by positivity)) (pow_nonneg hb0 3)
  have h2 : a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2)) - a * b ^ 3 =
      a / 2 * (2 * a ^ 3 - 3 * a ^ 2 * b + 2 * a * b ^ 2 + b ^ 3) := by
    linear_combination (-(a ^ 2)) * hab
  have h3 : 0 ≤ a / 2 * (2 * a ^ 3 - 3 * a ^ 2 * b + 2 * a * b ^ 2 + b ^ 3) :=
    mul_nonneg (by linarith) h1
  linarith

variable {B₀ : Matrix (Fin 2) (Fin 2) ℂ}

/-- **The covariance bound in the frame, with the anisotropy term kept.** -/
theorem frame_bound_kept (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {kp : ℝ} (hkp : 0 ≤ kp) :
    ∃ κ a b v : ℝ, 0 ≤ κ ∧ 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 + b ^ 2 = 1 ∧ kp = κ * a ∧
      2 * Real.sqrt (qn B₀) = κ * b ∧
      κ = 2 * Real.sqrt (qn (((kp / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + B₀)) ∧
      0 < v ∧ v ≤ 1 / 4 ∧
      1 ≤ (κ ^ 2 + 4) * v ^ 2 + 3 * v ∧
      2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1 ∧
      1 + κ ^ 2 / 8 ≤ ∫ g, dens B₀ kp g ∂μH ∧
      (∫ g, dens B₀ kp g ∂μH) * (∫ g, (sc g + exc B₀ g) * sc g * dens B₀ kp g ∂μH) -
          (∫ g, (sc g + exc B₀ g) * dens B₀ kp g ∂μH) * (∫ g, sc g * dens B₀ kp g ∂μH) ≤
        (∫ g, dens B₀ kp g ∂μH) ^ 2 * (v + a * b ^ 3 * κ ^ 2 * v ^ 2 -
            (κ ^ 2 * v ^ 2 - 1 + 4 * v) * (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2)))) +
          kp * ((shc (2 * kp) + shc kp) / 2) * shc (κ * b) ^ 2 * (1 / (20 * Real.pi)) := by
  -- the tilt as one matrix, in polar form
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      M = ((kp / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + B₀ := ⟨_, rfl⟩
  have hM : QShape M := by
    rw [hMdef]
    exact qShape_add (qShape_smul qShape_one _) hB
  have hprM : ∀ g, pr M g = kp * sc g + pr B₀ g := fun g ↦ by
    rw [hMdef, pr_add, pr_smul, pr_one]
    unfold sc
    ring
  have hM1 : pr M 1 = kp := by
    rw [hprM, hB1]
    unfold sc
    rw [chi_one]
    ring
  obtain ⟨ϱ, u₀, hϱ0, hϱ2, hMu, hχu⟩ := exists_polar_nonneg hM (by rw [hM1]; exact hkp)
  have hpru : ∀ g, pr M g = ϱ * χ (u₀ * g) := fun g ↦ by rw [hMu, pr_smul, pr_rho]
  have hdens : ∀ g, dens B₀ kp g = Real.exp (ϱ * χ (u₀ * g)) := fun g ↦ by
    unfold dens
    rw [← hprM, hpru]
  -- the angle between the tilt and the test direction
  have hu1 : |χ u₀ / 2| ≤ 1 := abs_sc_le u₀
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = Real.cos (Real.arccos (χ u₀ / 2)) := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = Real.sin (Real.arccos (χ u₀ / 2)) := ⟨_, rfl⟩
  have ha : a = χ u₀ / 2 := by
    rw [hadef]
    exact Real.cos_arccos (abs_le.mp hu1).1 (abs_le.mp hu1).2
  have ha0 : 0 ≤ a := by
    rw [ha]
    linarith
  have hb0 : 0 ≤ b := by
    rw [hbdef]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    rw [hadef, hbdef]
    exact Real.cos_sq_add_sin_sq _
  have hkp2 : kp = 2 * ϱ * a := by
    have h := hpru 1
    rw [hM1, mul_one] at h
    rw [h, ha]
    ring
  -- the transverse part in polar form
  obtain ⟨x', -, hρu⟩ := exists_decomp u₀
  rw [← hadef, ← hbdef] at hρu
  have hB0 : B₀ = ((ϱ * b : ℝ) : ℂ) • su2FundRep.ρ x' := by
    have h1 : B₀ = M - ((kp / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hMdef, add_sub_cancel_left]
    have h2 : kp / 2 = ϱ * a := by
      rw [hkp2]
      ring
    rw [h1, hMu, hρu, h2, smul_add, smul_smul, smul_smul]
    push_cast
    rw [add_sub_cancel_left]
  have hq : Real.sqrt (qn B₀) = ϱ * b := by
    rw [hB0]
    exact sqrt_qn_smul_rho (mul_nonneg hϱ0 hb0) x'
  have hq2 : 2 * Real.sqrt (qn B₀) = 2 * ϱ * b := by
    rw [hq]
    ring
  -- the inverse of the polar member, split
  obtain ⟨x, hx, hρui⟩ := exists_decomp u₀⁻¹
  rw [chi_inv_all u₀, ← hadef, ← hbdef] at hρui
  have hχ : ∀ h, χ (u₀⁻¹ * h) = a * χ h + b * χ (x * h) := fun h ↦ by
    rw [← pr_rho u₀⁻¹ h, hρui, pr_add, pr_smul, pr_smul, pr_one, pr_rho]
  have hsub : ∀ {T : SU2Group → ℝ}, Measurable T →
      ∫ g, T g ∂μH = ∫ h, T (u₀⁻¹ * h) ∂μH :=
    fun hT ↦ (integral_mul_left_eq u₀⁻¹ hT).symm
  have hd' : ∀ h, dens B₀ kp (u₀⁻¹ * h) = Real.exp (ϱ * χ h) := fun h ↦ by
    rw [hdens, mul_inv_cancel_left]
  have hs' : ∀ h, sc (u₀⁻¹ * h) = (a * χ h + b * χ (x * h)) / 2 := fun h ↦ by
    unfold sc
    rw [hχ]
  obtain ⟨c1, c2, c3⟩ := class_moments_exact ϱ a b hx
  have bd := bm_dens hB kp
  -- the four moments
  have hI0 : ∫ g, dens B₀ kp g ∂μH = 2 / Real.pi * hbJ 2 (2 * ϱ) := by
    have h : ∫ g, dens B₀ kp g ∂μH = ∫ h, dens B₀ kp (u₀⁻¹ * h) ∂μH := hsub bd.1
    rw [h, ← weyl_m0 ϱ]
    congr 1
    funext h
    exact hd' h
  have hI1 : ∫ g, sc g * dens B₀ kp g ∂μH = 2 / Real.pi * (a * hbK 2 (2 * ϱ)) := by
    have h : ∫ g, sc g * dens B₀ kp g ∂μH =
        ∫ h, sc (u₀⁻¹ * h) * dens B₀ kp (u₀⁻¹ * h) ∂μH :=
      hsub (T := fun g ↦ sc g * dens B₀ kp g) (bm_sc.mul bd).1
    have e : (fun h ↦ sc (u₀⁻¹ * h) * dens B₀ kp (u₀⁻¹ * h)) = fun h ↦
        (1 / 2 : ℝ) * ((a * χ h + b * χ (x * h)) * Real.exp (ϱ * χ h)) := by
      funext h
      rw [hd', hs']
      ring
    rw [h, e, integral_const_mul, c1]
    ring
  have hI2 : ∫ g, sc g ^ 2 * dens B₀ kp g ∂μH = 2 / Real.pi *
      (a ^ 2 * (hbJ 2 (2 * ϱ) - hbJ 4 (2 * ϱ)) + b ^ 2 * hbJ 4 (2 * ϱ) / 3) := by
    have h : ∫ g, sc g ^ 2 * dens B₀ kp g ∂μH =
        ∫ h, sc (u₀⁻¹ * h) ^ 2 * dens B₀ kp (u₀⁻¹ * h) ∂μH :=
      hsub (T := fun g ↦ sc g ^ 2 * dens B₀ kp g) (bm_sq.mul bd).1
    have e : (fun h ↦ sc (u₀⁻¹ * h) ^ 2 * dens B₀ kp (u₀⁻¹ * h)) = fun h ↦
        (1 / 4 : ℝ) * ((a * χ h + b * χ (x * h)) ^ 2 * Real.exp (ϱ * χ h)) := by
      funext h
      rw [hd', hs']
      ring
    rw [h, e, integral_const_mul, c2]
    ring
  have hI3 : ∫ g, sc g ^ 3 * dens B₀ kp g ∂μH = 2 / Real.pi *
      (a ^ 3 * (hbK 2 (2 * ϱ) - hbK 4 (2 * ϱ)) + a * b ^ 2 * hbK 4 (2 * ϱ)) := by
    have h : ∫ g, sc g ^ 3 * dens B₀ kp g ∂μH =
        ∫ h, sc (u₀⁻¹ * h) ^ 3 * dens B₀ kp (u₀⁻¹ * h) ∂μH :=
      hsub (T := fun g ↦ sc g ^ 3 * dens B₀ kp g) (bm_cube.mul bd).1
    have e : (fun h ↦ sc (u₀⁻¹ * h) ^ 3 * dens B₀ kp (u₀⁻¹ * h)) = fun h ↦
        (1 / 8 : ℝ) * ((a * χ h + b * χ (x * h)) ^ 3 * Real.exp (ϱ * χ h)) := by
      funext h
      rw [hd', hs']
      ring
    rw [h, e, integral_const_mul, c3]
    ring
  have hNge : 1 + (2 * ϱ) ^ 2 / 8 ≤ ∫ g, dens B₀ kp g ∂μH := by
    have h : ∫ g, dens B₀ kp g ∂μH = ∫ h, dens B₀ kp (u₀⁻¹ * h) ∂μH := hsub bd.1
    have e : (fun h ↦ dens B₀ kp (u₀⁻¹ * h)) = fun h ↦ Real.exp (2 * ϱ * sc h) := by
      funext h
      rw [hd']
      congr 1
      unfold sc
      ring
    rw [h, e]
    exact integral_exp_sc_ge (2 * ϱ)
  -- the relations of the library between the four integrals of the half-angle
  have hκ0 : 0 ≤ 2 * ϱ := by linarith
  have h3K : 3 * hbK 2 (2 * ϱ) = 2 * ϱ * hbJ 4 (2 * ϱ) := by
    have h := ibp_a 2 (2 * ϱ)
    norm_num at h
    linarith
  have hκK4 : 2 * ϱ * hbK 4 (2 * ϱ) = 3 * hbJ 2 (2 * ϱ) - 4 * hbJ 4 (2 * ϱ) := by
    have h := ibp_b 2 (2 * ϱ)
    norm_num at h
    linarith
  have hJpos : 0 < hbJ 2 (2 * ϱ) := J_pos 2 (2 * ϱ)
  have hL : hbJ 4 (2 * ϱ) = 3 * vq (2 * ϱ) * hbJ 2 (2 * ϱ) := hbJ4_eq_vq (2 * ϱ)
  have hvan : 2 / 3 * (2 * ϱ) ^ 2 * vq (2 * ϱ) ^ 2 + 4 * vq (2 * ϱ) ≤ 1 := by
    have h := aniso_ge hκ0
    rw [hL] at h
    have hJ2 : 0 < 9 * hbJ 2 (2 * ϱ) ^ 2 := by positivity
    have h' : 9 * hbJ 2 (2 * ϱ) ^ 2 *
        (2 / 3 * (2 * ϱ) ^ 2 * vq (2 * ϱ) ^ 2 + 4 * vq (2 * ϱ)) ≤
        9 * hbJ 2 (2 * ϱ) ^ 2 * 1 := by linarith
    exact le_of_mul_le_mul_left h' hJ2
  have hvlo := vq_lower_sharp hκ0
  -- the excess, split
  have hexc : ∀ g, exc B₀ g = fhat (χ g) + ϱ * b * sc g ^ 2 := fun g ↦ by
    unfold exc
    rw [hq]
    rfl
  have i0 : Integrable (fun g ↦ dens B₀ kp g) μH := bd.integrable
  have i1 : Integrable (fun g ↦ sc g * dens B₀ kp g) μH := (bm_sc.mul bd).integrable
  have i2 : Integrable (fun g ↦ sc g ^ 2 * dens B₀ kp g) μH := (bm_sq.mul bd).integrable
  have i3 : Integrable (fun g ↦ sc g ^ 3 * dens B₀ kp g) μH := (bm_cube.mul bd).integrable
  have iF0 : Integrable (fun g ↦ fhat (χ g) * dens B₀ kp g) μH := (bm_F.mul bd).integrable
  have iF1 : Integrable (fun g ↦ fhat (χ g) * sc g * dens B₀ kp g) μH :=
    ((bm_F.mul bm_sc).mul bd).integrable
  have hA1 : ∫ g, (sc g + exc B₀ g) * sc g * dens B₀ kp g ∂μH =
      1 * ∫ g, sc g ^ 2 * dens B₀ kp g ∂μH + 1 * ∫ g, fhat (χ g) * sc g * dens B₀ kp g ∂μH +
        (ϱ * b) * ∫ g, sc g ^ 3 * dens B₀ kp g ∂μH + 0 * ∫ g, dens B₀ kp g ∂μH := by
    have e : (fun g ↦ (sc g + exc B₀ g) * sc g * dens B₀ kp g) = fun g ↦
        1 * (sc g ^ 2 * dens B₀ kp g) + 1 * (fhat (χ g) * sc g * dens B₀ kp g) +
          (ϱ * b) * (sc g ^ 3 * dens B₀ kp g) + 0 * dens B₀ kp g := by
      funext g
      rw [hexc]
      ring
    rw [e, integral_lin4 i2 iF1 i3 i0]
  have hA0 : ∫ g, (sc g + exc B₀ g) * dens B₀ kp g ∂μH =
      1 * ∫ g, sc g * dens B₀ kp g ∂μH + 1 * ∫ g, fhat (χ g) * dens B₀ kp g ∂μH +
        (ϱ * b) * ∫ g, sc g ^ 2 * dens B₀ kp g ∂μH + 0 * ∫ g, dens B₀ kp g ∂μH := by
    have e : (fun g ↦ (sc g + exc B₀ g) * dens B₀ kp g) = fun g ↦
        1 * (sc g * dens B₀ kp g) + 1 * (fhat (χ g) * dens B₀ kp g) +
          (ϱ * b) * (sc g ^ 2 * dens B₀ kp g) + 0 * dens B₀ kp g := by
      funext g
      rw [hexc]
      ring
    rw [e, integral_lin4 i1 iF0 i2 i0]
  have hX := X_le hB hB1 hkp
  rw [hq2] at hX
  have hκM : 2 * ϱ = 2 * Real.sqrt (qn (((kp / 2 : ℝ) : ℂ) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) + B₀)) := by
    rw [← hMdef, ← hϱ2, Real.sqrt_sq hϱ0]
  refine ⟨2 * ϱ, a, b, vq (2 * ϱ), hκ0, ha0, hb0, hab, hkp2, hq2, hκM, vq_pos _, vq_le _, hvlo,
    hvan, hNge, ?_⟩
  rw [hA1, hA0]
  -- names for the integrals
  obtain ⟨XF1, hXF1⟩ : ∃ XF1 : ℝ, XF1 = ∫ g, fhat (χ g) * sc g * dens B₀ kp g ∂μH := ⟨_, rfl⟩
  obtain ⟨XF0, hXF0⟩ : ∃ XF0 : ℝ, XF0 = ∫ g, fhat (χ g) * dens B₀ kp g ∂μH := ⟨_, rfl⟩
  rw [← hXF1, ← hXF0] at hX ⊢
  rw [hI0, hI1] at hX
  rw [hI0, hI1, hI2, hI3]
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = hbJ 2 (2 * ϱ) := ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = hbJ 4 (2 * ϱ) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 = hbK 2 (2 * ϱ) := ⟨_, rfl⟩
  obtain ⟨K4, hK4⟩ : ∃ K4 : ℝ, K4 = hbK 4 (2 * ϱ) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2 / Real.pi := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = vq (2 * ϱ) := ⟨_, rfl⟩
  rw [← hJ] at hκK4 hL hX ⊢
  rw [← hLd] at h3K hκK4 hL ⊢
  rw [← hK2] at h3K hX ⊢
  rw [← hK4] at hκK4 ⊢
  rw [← hv] at hL ⊢
  rw [← hp] at hX ⊢
  have key : (p * J) * (p * (a ^ 2 * (J - L) + b ^ 2 * L / 3)) - (p * (a * K2)) ^ 2 +
      (ϱ * b) * ((p * J) * (p * (a ^ 3 * (K2 - K4) + a * b ^ 2 * K4)) -
        (p * (a ^ 2 * (J - L) + b ^ 2 * L / 3)) * (p * (a * K2))) =
      p ^ 2 * (J * L / 3 + a * b ^ 3 * (2 * ϱ) ^ 2 * L ^ 2 / 9) -
        p ^ 2 * ((2 * ϱ) ^ 2 * L ^ 2 / 9 - J ^ 2 + 4 / 3 * J * L) *
          (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2))) := by
    linear_combination (p ^ 2 * J * L / 3) * hab +
      (p ^ 2 * (-(a ^ 2 * (K2 + 2 * ϱ * L / 3)) +
        (2 * ϱ * b / 2) * a * (a ^ 2 * L - b ^ 2 * L / 3)) / 3) * h3K +
      (p ^ 2 * (b / 2) * J * a * (b ^ 2 - a ^ 2)) * hκK4
  have hfin : p ^ 2 * (J * L / 3 + a * b ^ 3 * (2 * ϱ) ^ 2 * L ^ 2 / 9) -
      p ^ 2 * ((2 * ϱ) ^ 2 * L ^ 2 / 9 - J ^ 2 + 4 / 3 * J * L) *
        (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2))) =
      (p * J) ^ 2 * (v + a * b ^ 3 * (2 * ϱ) ^ 2 * v ^ 2 -
        ((2 * ϱ) ^ 2 * v ^ 2 - 1 + 4 * v) * (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2)))) := by
    rw [hL]
    ring
  linarith [key, hfin, hX]

end Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D
