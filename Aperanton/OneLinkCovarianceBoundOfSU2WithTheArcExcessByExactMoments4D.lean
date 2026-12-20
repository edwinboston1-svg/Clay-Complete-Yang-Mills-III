/-
  Aperanton.OneLinkCovarianceBoundOfSU2WithTheArcExcessByExactMoments4D
  The one-link covariance bound of SU(2) in the frame of the test direction, with the arc
  excess bounded by exact Haar moments, the lower bound of the transverse variance of the next
  Turán level and the normalisation to the fourth order: the bound of `frame_bound_kept` with
  `kp · xpoly (shc (κ b) - 1) (lamK kp) / π` as its second term, for
  `(4 + κ² / √(36 + κ²)) v ≥ 1` and `∫ dens ≥ 1 + κ²/8 + κ⁴/192`.
-/
import Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D
import Aperanton.LowerTuranBoundOfTheOneLinkIntegralsOfSU2AtTheNextLevel4D
import Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D

set_option linter.style.header false

/-!
# The one-link covariance bound of SU(2), arc excess by exact Haar moments

## What it binds
`frame_bound_kept` and its proof in root 1538; `integral_exp_sc_ge` and its proof in root 1532;
`vq_lower_next` of
`Aperanton.LowerTuranBoundOfTheOneLinkIntegralsOfSU2AtTheNextLevel4D`;
`integral_sc_pow4` of
`Aperanton.HaarMomentsOfTheArcExcessAgainstTheFourthAndSixthPowersOfTheCoordinateOnSU24D`;
`X_le_exact`, `xpoly`, `lamK`, `bm_p4` of
`Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D`.

## The statement it supplies
`frame_bound_exact` is the bound that the cell lemmas of
`Aperanton.NumericalInequalityOfTheOneLinkResponseOfSU2WithTheArcExcessByExactMoments4D`
bound on cells. Against `frame_bound_kept` it changes three things: the term of the arc excess is
`kp · xpoly (shc (κ b) - 1) (lamK kp) / π`; the tuple carries `(4 + κ² / √(36 + κ²)) v ≥ 1`
beside `(κ² + 4) v² + 3 v ≥ 1`; and the normalisation is bounded below by
`1 + κ²/8 + κ⁴/192`.

## What it proves
* `one_add_sq_add_quart_le_cosh`: `cosh z ≥ 1 + z²/2 + z⁴/24`.
* `integral_exp_sc_ge4`: `∫ exp (c · sc) ≥ 1 + c²/8 + c⁴/192`.
* `frame_bound_exact`: for `B₀` of the shape with `pr B₀ 1 = 0` and `kp ≥ 0` there are
  `κ, a, b, v` with `κ ≥ 0`, `a, b ≥ 0`, `a² + b² = 1`, `kp = κ a`, `2 √qn B₀ = κ b`,
  `κ = 2 √qn (kp/2 + B₀)`, `0 < v ≤ 1/4`, `(κ² + 4) v² + 3 v ≥ 1`,
  `(4 + κ² / √(36 + κ²)) v ≥ 1`, `(2/3) κ² v² + 4 v ≤ 1`, `∫ dens ≥ 1 + κ²/8 + κ⁴/192` and
  `∫ e · ∫ (sc + exc) sc e - ∫ (sc + exc) e · ∫ sc e ≤
  (∫ e)² (v + a b³ κ² v² - (κ² v² - 1 + 4 v) a (a - (3/2) b (a² - b²))) +
  kp · xpoly (shc (κ b) - 1) (lamK kp) / π`.

## How it is proved
The proof of `frame_bound_kept`, with `X_le_exact` in the place of root 1531's `X_le`,
`vq_lower_next` beside root 1537's `vq_lower_sharp`, and three terms of the series of `cosh` in
the place of two.

## The domain of the theorems
SU(2) with its fundamental character and probability Haar measure.
-/

set_option autoImplicit false

namespace Aperanton.OneLinkCovarianceBoundOfSU2WithTheArcExcessByExactMoments4D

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
open Aperanton.OneLinkCovarianceBoundOfSU2WithTheAnisotropyTermKept4D (ab_cube_le)
open Aperanton.LowerTuranBoundOfTheOneLinkIntegralsOfSU2AtTheNextLevel4D (vq_lower_next)
open Aperanton.HaarMomentsOfTheArcExcessAgainstTheFourthAndSixthPowersOfTheCoordinateOnSU24D
open Aperanton.CovarianceOfTheArcExcessWithTheCoordinateOfSU2ByExactHaarMoments4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-- `cosh z ≥ 1 + z²/2 + z⁴/24`: three terms of the series, the others nonnegative. -/
lemma one_add_sq_add_quart_le_cosh (z : ℝ) : 1 + z ^ 2 / 2 + z ^ 4 / 24 ≤ Real.cosh z := by
  have h := sum_le_hasSum (Finset.range 3)
    (fun n _ ↦ (div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _) :
      (0 : ℝ) ≤ z ^ (2 * n) / ((2 * n).factorial : ℝ)))
    (Real.hasSum_cosh z)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- The normalisation of an exponential tilt of the coordinate is at least
`1 + c²/8 + c⁴/192`. -/
lemma integral_exp_sc_ge4 (c : ℝ) :
    1 + c ^ 2 / 8 + c ^ 4 / 192 ≤ ∫ g, Real.exp (c * sc g) ∂μH := by
  have he : BM (fun g : SU2Group ↦ Real.exp (c * sc g)) := (bm_sc.const_mul c).exp
  have hen : BM (fun g : SU2Group ↦ Real.exp (-(c * sc g))) := (bm_sc.const_mul c).neg.exp
  have hneg : ∫ g, Real.exp (c * sc (ClayYangMillsDefs.su2NegOne * g)) ∂μH =
      ∫ g, Real.exp (c * sc g) ∂μH :=
    integral_mul_left_eq _ (F := fun g ↦ Real.exp (c * sc g)) he.1
  have hsc : ∀ g, sc (ClayYangMillsDefs.su2NegOne * g) = -sc g := fun g ↦ by
    unfold sc
    rw [chi_negOne_mul]
    ring
  have h2 : ∫ g, Real.exp (-(c * sc g)) ∂μH = ∫ g, Real.exp (c * sc g) ∂μH := by
    rw [← hneg]
    congr 1
    funext g
    rw [hsc, mul_neg]
  have hcosh : ∫ g, Real.exp (c * sc g) ∂μH = ∫ g, Real.cosh (c * sc g) ∂μH := by
    have e : (fun g : SU2Group ↦ Real.cosh (c * sc g)) = fun g ↦
        (1 / 2) * Real.exp (c * sc g) + (1 / 2) * Real.exp (-(c * sc g)) +
          0 * Real.exp (c * sc g) + 0 * Real.exp (c * sc g) := by
      funext g
      rw [Real.cosh_eq]
      ring
    rw [e, integral_lin4 he.integrable hen.integrable he.integrable he.integrable, h2]
    ring
  rw [hcosh]
  have h1c : ∫ _g : SU2Group, (1 : ℝ) ∂μH = 1 := by simp
  have i1 : Integrable
      (fun g : SU2Group ↦ 1 + c ^ 2 / 2 * sc g ^ 2 + c ^ 4 / 24 * sc g ^ 4) μH :=
    (((BM.const 1).add (bm_sq.const_mul (c ^ 2 / 2))).add
      (bm_p4.const_mul (c ^ 4 / 24))).integrable
  have hlow : ∫ g, (1 + c ^ 2 / 2 * sc g ^ 2 + c ^ 4 / 24 * sc g ^ 4) ∂μH ≤
      ∫ g, Real.cosh (c * sc g) ∂μH :=
    integral_mono i1 (bm_cosh c).integrable (fun g ↦ by
      change 1 + c ^ 2 / 2 * sc g ^ 2 + c ^ 4 / 24 * sc g ^ 4 ≤ Real.cosh (c * sc g)
      have h := one_add_sq_add_quart_le_cosh (c * sc g)
      have e : (c * sc g) ^ 2 / 2 + (c * sc g) ^ 4 / 24 =
          c ^ 2 / 2 * sc g ^ 2 + c ^ 4 / 24 * sc g ^ 4 := by ring
      linarith)
  have e2 : ∫ g, (1 + c ^ 2 / 2 * sc g ^ 2 + c ^ 4 / 24 * sc g ^ 4) ∂μH =
      1 + c ^ 2 / 8 + c ^ 4 / 192 := by
    have e : (fun g : SU2Group ↦ 1 + c ^ 2 / 2 * sc g ^ 2 + c ^ 4 / 24 * sc g ^ 4) = fun g ↦
        1 * (1 : ℝ) + (c ^ 2 / 2) * sc g ^ 2 + (c ^ 4 / 24) * sc g ^ 4 + 0 * sc g ^ 2 := by
      funext g
      ring
    rw [e, integral_lin4 (integrable_const 1) bm_sq.integrable bm_p4.integrable
      bm_sq.integrable, h1c, integral_sc_sq, integral_sc_pow4]
    ring
  linarith

variable {B₀ : Matrix (Fin 2) (Fin 2) ℂ}

/-- **The covariance bound in the frame, with the arc excess by exact Haar moments.** -/
theorem frame_bound_exact (hB : QShape B₀) (hB1 : pr B₀ 1 = 0) {kp : ℝ} (hkp : 0 ≤ kp) :
    ∃ κ a b v : ℝ, 0 ≤ κ ∧ 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 + b ^ 2 = 1 ∧ kp = κ * a ∧
      2 * Real.sqrt (qn B₀) = κ * b ∧
      κ = 2 * Real.sqrt (qn (((kp / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + B₀)) ∧
      0 < v ∧ v ≤ 1 / 4 ∧
      1 ≤ (κ ^ 2 + 4) * v ^ 2 + 3 * v ∧
      1 ≤ (4 + κ ^ 2 / Real.sqrt (36 + κ ^ 2)) * v ∧
      2 / 3 * κ ^ 2 * v ^ 2 + 4 * v ≤ 1 ∧
      1 + κ ^ 2 / 8 + κ ^ 4 / 192 ≤ ∫ g, dens B₀ kp g ∂μH ∧
      (∫ g, dens B₀ kp g ∂μH) * (∫ g, (sc g + exc B₀ g) * sc g * dens B₀ kp g ∂μH) -
          (∫ g, (sc g + exc B₀ g) * dens B₀ kp g ∂μH) * (∫ g, sc g * dens B₀ kp g ∂μH) ≤
        (∫ g, dens B₀ kp g ∂μH) ^ 2 * (v + a * b ^ 3 * κ ^ 2 * v ^ 2 -
            (κ ^ 2 * v ^ 2 - 1 + 4 * v) * (a * (a - 3 / 2 * b * (a ^ 2 - b ^ 2)))) +
          kp * xpoly (shc (κ * b) - 1) (lamK kp) / Real.pi := by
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
  have hNge : 1 + (2 * ϱ) ^ 2 / 8 + (2 * ϱ) ^ 4 / 192 ≤ ∫ g, dens B₀ kp g ∂μH := by
    have h : ∫ g, dens B₀ kp g ∂μH = ∫ h, dens B₀ kp (u₀⁻¹ * h) ∂μH := hsub bd.1
    have e : (fun h ↦ dens B₀ kp (u₀⁻¹ * h)) = fun h ↦ Real.exp (2 * ϱ * sc h) := by
      funext h
      rw [hd']
      congr 1
      unfold sc
      ring
    rw [h, e]
    exact integral_exp_sc_ge4 (2 * ϱ)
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
  have hvnx := vq_lower_next hκ0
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
  have hX := X_le_exact hB hB1 hkp
  rw [hq2] at hX
  have hκM : 2 * ϱ = 2 * Real.sqrt (qn (((kp / 2 : ℝ) : ℂ) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) + B₀)) := by
    rw [← hMdef, ← hϱ2, Real.sqrt_sq hϱ0]
  refine ⟨2 * ϱ, a, b, vq (2 * ϱ), hκ0, ha0, hb0, hab, hkp2, hq2, hκM, vq_pos _, vq_le _, hvlo,
    hvnx, hvan, hNge, ?_⟩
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

end Aperanton.OneLinkCovarianceBoundOfSU2WithTheArcExcessByExactMoments4D
