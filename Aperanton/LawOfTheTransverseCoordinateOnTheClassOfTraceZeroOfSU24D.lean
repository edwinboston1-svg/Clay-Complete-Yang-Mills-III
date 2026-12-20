/-
  Aperanton.LawOfTheTransverseCoordinateOnTheClassOfTraceZeroOfSU24D
  The law of the transverse coordinate on the class of trace zero of SU(2). For a member `u`
  of trace zero and the diagonal member `t` of trace zero, the function `k ↦ χ (u · k t k⁻¹)` has
  under the Haar measure the exponential moments of twice a uniform variable on `[-1, 1]`:
  `∫ exp (s χ (u k t k⁻¹)) dk = shc (2 s)` for every real `s`.
-/
import Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D

set_option linter.style.header false

/-!
# The law of the transverse coordinate on the class of trace zero of SU(2)

## What it binds
Root 482's `pair_law`, `Psi`, `Psi_zero_eq`, `continuous_Psi`, `shc`, `continuous_shc`,
`qShape_smul`, `qShape_rho`, `pr_smul`, `pr_rho`, `chi_conj_all`; root 1528's `dg`,
`tracelessRef`, `pr_conj_dg`, `exists_conj_dg`, `chi_le_two`; root 1529's class weight `cw` with
`cw_conj`, `integral_cw_mul`; root 1526's `hasDerivAt_integral_tilt`.

## The statement it supplies
Root 482's `pair_law` holds the joint law of the trace and of a transverse coordinate on the
group. `class_law` is the law of the transverse coordinate on one conjugacy class, the one of
trace zero; the classes of the other traces carry the same law scaled by the sine of the class
angle (root 1528's `pr_conj_dg`). It is the exponential moment from which
`Aperanton.TiltedVarianceOfTheTransverseCoordinateOnAClassOfSU24D`
derives the first moments and the variance of the tilted class laws.

## What it proves
* `hsin`, `continuous_hsin`, `hsin_two_mul`, `hsin_zero`: `hsin y = √(1 - (y/2)²)`, the sine of
  the class angle as a function of the trace.
* `abs_chi_le`: `|χ g| ≤ 2`.
* `bm_comp_chi`: a continuous function of the trace is bounded and measurable on SU(2).
* `class_law`: for `χ u = 0` and every real `s`,
  `∫ exp (s χ (u · k t k⁻¹)) dk = shc (2 s)`.

## How it is proved
Let `z x = ∫ exp (x χ (u k t k⁻¹)) dk`; it is continuous in `x`. For the tilt `s χ (u ·)` the
class weight of root 1529 at a member `g` is `z (hsin (χ g) · s)`: `g` is conjugate to a diagonal
member, and on a diagonal member the tilt is the sine of the class angle times the tilt on `t`.
Against a continuous function `H` of the trace the class weight integrates as the tilt weight
does (`integral_cw_mul`), which `pair_law` evaluates at the parameter `s` and at the parameter
`0`. The two evaluations agree for `H y = z (hsin y · s) - shc (2 s · hsin y)` itself, so the
integral over `[-1, 1]` of `H (2 t)² · 2 √(1 - t²)` vanishes; the integrand is continuous and
nonnegative with compact support, hence zero at `t = 0`, which is `z s = shc (2 s)`.

## From which hypotheses
`χ u = 0`.

## The domain of the theorems
SU(2) with its fundamental character and probability Haar measure; real `s`.
-/

set_option autoImplicit false

namespace Aperanton.LawOfTheTransverseCoordinateOnTheClassOfTraceZeroOfSU24D

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.DiagonalMembersReflectionAndChordsOfSU2ForTheClassAverage4D
open Aperanton.ClassAverageOnSU2AndTheCovarianceBoundInTheFrameOfTheTestDirection4D
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.Su2SharpEquipartition4D (QShape)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "μH" => probHaar SU2Group

/-- The sine of the class angle as a function of the trace: `√(1 - (y/2)²)`. -/
noncomputable def hsin (y : ℝ) : ℝ := Real.sqrt (1 - (y / 2) ^ 2)

lemma continuous_hsin : Continuous hsin :=
  Real.continuous_sqrt.comp (continuous_const.sub ((continuous_id.div_const 2).pow 2))

lemma hsin_two_mul (t : ℝ) : hsin (2 * t) = Real.sqrt (1 - t ^ 2) := by
  unfold hsin
  congr 1
  ring

lemma hsin_zero : hsin 0 = 1 := by
  unfold hsin
  norm_num

lemma abs_chi_le (g : SU2Group) : |χ g| ≤ 2 := by
  have h := chi_le_two g
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1, h.2]

/-- A continuous function of the trace is bounded and measurable on SU(2). -/
lemma bm_comp_chi {G : ℝ → ℝ} (hG : Continuous G) : BM (fun g : SU2Group ↦ G (χ g)) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨(hG.comp continuous_chi).measurable, C, fun g ↦ ?_⟩
  have h2 := abs_le.mp (abs_chi_le g)
  have h3 := hC (χ g) ⟨h2.1, h2.2⟩
  rwa [Real.norm_eq_abs] at h3

/-- **The law of the transverse coordinate on the class of trace zero.** For a member `u` of
trace zero the exponential moments of `k ↦ χ (u · k t k⁻¹)`, `t` the diagonal member of trace
zero, under the Haar measure are those of twice a uniform variable on `[-1, 1]`:
`∫ exp (s χ (u k t k⁻¹)) dk = shc (2 s)`. -/
theorem class_law {u : SU2Group} (hu : χ u = 0) (s : ℝ) :
    ∫ k, Real.exp (s * χ (u * (k * tracelessRef * k⁻¹))) ∂μH = shc (2 * s) := by
  obtain ⟨h, hh'⟩ : ∃ h : SU2Group → ℝ, h = fun k ↦ χ (u * (k * tracelessRef * k⁻¹)) :=
    ⟨_, rfl⟩
  have hh : ∀ k, h k = χ (u * (k * tracelessRef * k⁻¹)) := fun k ↦ by rw [hh']
  have hhm : Measurable h := by
    rw [hh']
    exact continuous_chi.measurable.comp ((measurable_const_mul u).comp (measurable_conj _))
  have hhb : ∀ k, |h k| ≤ 2 := fun k ↦ by
    rw [hh]
    exact abs_chi_le _
  obtain ⟨zf, hzf'⟩ : ∃ zf : ℝ → ℝ, zf = fun x ↦ ∫ k, Real.exp (x * h k) ∂μH := ⟨_, rfl⟩
  have hzf : ∀ x, zf x = ∫ k, Real.exp (x * h k) ∂μH := fun x ↦ by rw [hzf']
  have hzc : Continuous zf := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hd := hasDerivAt_integral_tilt (μ := μH) (f := fun _ : SU2Group ↦ (0 : ℝ)) (h := h)
      (ψ := fun _ ↦ (1 : ℝ)) measurable_const hhm measurable_const (Cf := 0) (Ch := 2)
      (Cψ := 1) (fun _ ↦ by norm_num) hhb (fun _ ↦ by norm_num) x
    have e : (fun τ : ℝ ↦ ∫ k, (1 : ℝ) * Real.exp ((0 : ℝ) + τ * h k) ∂μH) = zf := by
      rw [hzf']
      funext τ
      congr 1
      funext k
      rw [one_mul, zero_add]
    rw [e] at hd
    exact hd.continuousAt
  -- the tilt `s χ (u ·)` as a matrix
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M = ((s : ℝ) : ℂ) • su2FundRep.ρ u :=
    ⟨_, rfl⟩
  have hM : QShape M := by
    rw [hMdef]
    exact qShape_smul (qShape_rho u) s
  have hpr : ∀ g, pr M g = s * χ (u * g) := fun g ↦ by rw [hMdef, pr_smul, pr_rho]
  have hM1 : pr M 1 = 0 := by rw [hpr, mul_one, hu, mul_zero]
  -- the class weight of a diagonal member, and of every member
  have hcwd : ∀ θ : ℝ, cw M (dg θ) = zf (Real.sin θ * s) := fun θ ↦ by
    rw [hzf]
    unfold cw
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    change Real.exp (pr M (k * dg θ * k⁻¹)) = Real.exp (Real.sin θ * s * h k)
    rw [pr_conj_dg, hM1, hpr, hh, mul_zero, zero_add]
    congr 1
    ring
  have hcw : ∀ g : SU2Group, cw M g = zf (hsin (χ g) * s) := fun g ↦ by
    obtain ⟨v, hv⟩ := exists_conj_dg g
    have hv' : g = v * dg (Real.arccos (χ g / 2)) * v⁻¹ := hv
    have h1 := cw_conj hM v (dg (Real.arccos (χ g / 2)))
    rw [← hv'] at h1
    rw [h1, hcwd, Real.sin_arccos]
    rfl
  -- the test function: the difference of the two forms of the class weight
  obtain ⟨H, hH'⟩ : ∃ H : ℝ → ℝ, H = fun y ↦ zf (hsin y * s) - shc (2 * s * hsin y) :=
    ⟨_, rfl⟩
  have hH : ∀ y, H y = zf (hsin y * s) - shc (2 * s * hsin y) := fun y ↦ by rw [hH']
  have hHc : Continuous H := by
    rw [hH']
    exact (hzc.comp (continuous_hsin.mul continuous_const)).sub
      (continuous_shc.comp (continuous_const.mul continuous_hsin))
  obtain ⟨H2, hH2'⟩ : ∃ H2 : ℝ → ℝ, H2 = fun y ↦ H y * zf (hsin y * s) := ⟨_, rfl⟩
  have hH2 : ∀ y, H2 y = H y * zf (hsin y * s) := fun y ↦ by rw [hH2']
  have hH2c : Continuous H2 := by
    rw [hH2']
    exact hHc.mul (hzc.comp (continuous_hsin.mul continuous_const))
  -- the integral of the class weight against the test function, in two ways
  have hc1 : ∫ g, cw M g * H (χ g) ∂μH = ∫ g, Real.exp (pr M g) * H (χ g) ∂μH :=
    integral_cw_mul hM (bm_comp_chi hHc) (fun k g ↦ by rw [chi_conj_all k g])
  have hc2 : ∫ g, Real.exp (pr M g) * H (χ g) ∂μH =
      1 / Real.pi * ∫ t in (-1 : ℝ)..1, H (2 * t) * Psi (2 * s) (1 - t ^ 2) := by
    rw [← pair_law hu s hHc]
    congr 1
    funext g
    rw [hpr, mul_comm]
  have hd1 : ∫ g, cw M g * H (χ g) ∂μH =
      1 / Real.pi * ∫ t in (-1 : ℝ)..1, H2 (2 * t) * Psi 0 (1 - t ^ 2) := by
    have hp := pair_law hu 0 hH2c
    simp only [zero_mul, Real.exp_zero, mul_one, mul_zero] at hp
    rw [← hp]
    congr 1
    funext g
    rw [hcw, hH2]
    ring
  have hπ : (1 / Real.pi : ℝ) ≠ 0 := one_div_ne_zero Real.pi_ne_zero
  have heq : ∫ t in (-1 : ℝ)..1, H (2 * t) * Psi (2 * s) (1 - t ^ 2) =
      ∫ t in (-1 : ℝ)..1, H2 (2 * t) * Psi 0 (1 - t ^ 2) :=
    mul_left_cancel₀ hπ (by rw [← hc2, ← hc1, hd1])
  -- the square of the test function against the Haar weight of the trace
  obtain ⟨G, hG'⟩ : ∃ G : ℝ → ℝ, G = fun t ↦ H (2 * t) ^ 2 * (2 * Real.sqrt (1 - t ^ 2)) :=
    ⟨_, rfl⟩
  have hG : ∀ t, G t = H (2 * t) ^ 2 * (2 * Real.sqrt (1 - t ^ 2)) := fun t ↦ by rw [hG']
  have hdiff : ∀ t : ℝ,
      H2 (2 * t) * Psi 0 (1 - t ^ 2) - H (2 * t) * Psi (2 * s) (1 - t ^ 2) = G t := fun t ↦ by
    rw [hG, hH2, hH, hsin_two_mul, Psi_zero_eq]
    unfold Psi
    ring
  have hGc : Continuous G := by
    rw [hG']
    exact ((hHc.comp (continuous_const.mul continuous_id)).pow 2).mul
      (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))))
  have hcΨ : Continuous fun t : ℝ ↦ H (2 * t) * Psi (2 * s) (1 - t ^ 2) :=
    (hHc.comp (continuous_const.mul continuous_id)).mul
      ((continuous_Psi _).comp (continuous_const.sub (continuous_id.pow 2)))
  have hcΨ0 : Continuous fun t : ℝ ↦ H2 (2 * t) * Psi 0 (1 - t ^ 2) :=
    (hH2c.comp (continuous_const.mul continuous_id)).mul
      ((continuous_Psi 0).comp (continuous_const.sub (continuous_id.pow 2)))
  have hG0 : ∫ t in (-1 : ℝ)..1, G t = 0 := by
    have h1 : ∫ t in (-1 : ℝ)..1, G t =
        (∫ t in (-1 : ℝ)..1, H2 (2 * t) * Psi 0 (1 - t ^ 2)) -
          ∫ t in (-1 : ℝ)..1, H (2 * t) * Psi (2 * s) (1 - t ^ 2) := by
      rw [← intervalIntegral.integral_sub (hcΨ0.intervalIntegrable _ _)
        (hcΨ.intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun t _ ↦ (hdiff t).symm
    rw [h1, heq, sub_self]
  have hGnn : 0 ≤ G := fun t ↦ by
    change (0 : ℝ) ≤ G t
    rw [hG]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  have hGout : ∀ t, t ∉ Set.Ioc (-1 : ℝ) 1 → G t = 0 := fun t ht ↦ by
    have h1 : 1 - t ^ 2 ≤ 0 := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h | h <;> nlinarith
    rw [hG, Real.sqrt_eq_zero_of_nonpos h1]
    ring
  have hGsupp : HasCompactSupport G :=
    HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht ↦
      hGout t fun h ↦ ht ⟨h.1.le, h.2⟩
  have hGall : ∫ t, G t = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hGout,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hG0
  have hH0 : H 0 = 0 := by
    by_contra hne
    have e : G 0 = H 0 ^ 2 * 2 := by
      rw [hG]
      norm_num
    have hG0ne : G 0 ≠ 0 := by
      rw [e]
      exact mul_ne_zero (pow_ne_zero 2 hne) two_ne_zero
    have hpos := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume)
      hGc hGsupp hGnn hG0ne
    rw [hGall] at hpos
    exact lt_irrefl _ hpos
  have hfin : zf s = shc (2 * s) := by
    have h1 := hH 0
    rw [hH0, hsin_zero, one_mul, mul_one] at h1
    linarith only [h1]
  rw [← hfin, hzf]
  congr 1
  funext k
  rw [hh]

end Aperanton.LawOfTheTransverseCoordinateOnTheClassOfTraceZeroOfSU24D
