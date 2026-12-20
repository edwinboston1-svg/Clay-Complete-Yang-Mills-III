/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SU2HaarBesselEnclosure4D
import Aperanton.StapledLinkKernelPathDeficitTwoSided4D
import Aperanton.HotDeconfinementAndLinkGap
import Aperanton.CovariantStapledBlockGauge4D

/-!
# The fundamental SU(2) normalizer at variable staple sharpness

The Weyl integrals of the fundamental character give barriers for its mean
through the second inverse power, with explicit error. Integration between
two sharpnesses retains cancellation of the common normalizing constant.

## The field it supplies

The order of work of 2026-12-19 on the stapled Wilson step asks, in its fourth proof, for the
sharpness of the stapled kernel of SU(2) as a function of the fine field.
`log_kernel_dispersion` holds it for every fine field, every coarse link value `v` and every
sharpness `a > 0`:
`log (stapledLinkKer a U ℓ v) = peak a - a * stapledPathDeficit U ℓ v + w * D + E` with
`w = a * su2CharRatio1 (2 * a)`, `D = dispersion U ℓ = 1 - pathRadius U ℓ ^ 2` and
`0 ≤ E ≤ w * D ^ 2`, also where the mean of the 192 paths vanishes.

## The statements added to the first text of this root

* `ratio_over_argument_antitone`: `su2CharRatio1 x / x` decreases on the positive half line
  (a Riccati comparison: `x ^ 3 * (x * I₁ ^ 2 + 4 * I₀ * I₁ - x * I₀ ^ 2)` has the derivative
  `2 * x ^ 3 * I₁ ^ 2` and vanishes at zero).
* `log_integral_sandwich`: for `0 ≤ s ≤ t` and `0 < t`,
  `su2CharRatio1 t / (2 * t) * (t ^ 2 - s ^ 2) ≤ log (I₀ t) - log (I₀ s)` and
  `log (I₀ t) - log (I₀ s) ≤ su2CharRatio1 t * (t - s)`.
* `dispersion_eq`, `radius_nonneg`: the mean of the path deficits over the 192 paths, halved,
  is `1 - pathRadius ^ 2`; the radius is not negative.
* `log_kernel_dispersion`: the statement above, with the second bound
  `E ≤ w * (1 - pathRadius U ℓ) ^ 2`.
-/

namespace Aperanton.SU2StapledNormalizer4D
open MeasureTheory Set Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SU2HaarBesselEnclosure4D Aperanton.CovariantStapledBlockGauge4D

set_option autoImplicit false

noncomputable section

private def p (x : ℝ) : ℝ := 1 - 3 / (2*x) + 3 / (8*x^2)
private def b (x : ℝ) : ℝ := x - 3/2 * Real.log x - 3 / (8*x)

private lemma db {x : ℝ} (hx : 0 < x) : HasDerivAt b (p x) x := by
  have h := ((hasDerivAt_id' x).sub ((Real.hasDerivAt_log hx.ne').const_mul (3/2))).sub
    ((hasDerivAt_const x (3:ℝ)).div ((hasDerivAt_id' x).const_mul 8)
      (show (8:ℝ)*x ≠ 0 by positivity))
  refine h.congr_deriv ?_
  unfold p
  field_simp
  ring

private def barrier (c x : ℝ) : ℝ :=
  Real.exp (b x) * (x^3 * su2WeylI1 x -
    (x^3 - 3/2 * x^2 + 3/8*x + c) * su2WeylI0 x)

private lemma dbarrier (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (barrier c)
      (Real.exp (b x) * su2WeylI0 x *
        (3/4 - 9/(64*x) - c * (p x + su2CharRatio1 x))) x := by
  have hpoly : HasDerivAt (fun y : ℝ => y^3 - 3/2 * y^2 + 3/8*y + c)
      (3*x^2 - 3*x + 3/8) x := by
    refine (((((hasDerivAt_pow 3 x).sub ((hasDerivAt_pow 2 x).const_mul (3/2))).add
      ((hasDerivAt_id' x).const_mul (3/8))).add_const c)).congr_deriv ?_
    push_cast
    ring
  have h := (db hx).exp.mul ((hasDerivAt_cube_mul_su2WeylI1 x).sub
    (hpoly.mul (hasDerivAt_su2WeylI0 x)))
  refine h.congr_deriv ?_
  have hi := (su2WeylI0_pos_and_ratio_lt_one x).1
  unfold p su2CharRatio1
  simp only [Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

private lemma estimates {x : ℝ} (hx : 2 ≤ x) :
    2/3 ≤ p x + su2CharRatio1 x ∧ 0 ≤ 3/4 - 9/(64*x) := by
  have hpos : 0 < x := by linarith
  have h1 : 11/32 ≤ p x := by
    unfold p
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ x-2 by linarith) (show 0 ≤ 21*x-6 by linarith)]
  have h2 : 1/3 ≤ x/(4+x) := by field_simp; linarith
  constructor
  · linarith [(su2CharRatio1_two_sided_bounds hpos).1]
  · field_simp
    linarith

private lemma barrier_sign {x : ℝ} (hx : 2 ≤ x) :
    barrier (5/4) x ≤ 0 ∧ 0 ≤ barrier (-5/4) x := by
  have hhi : AntitoneOn (barrier (5/4)) (Ici 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
    · exact fun y hy =>
        (dbarrier _ (lt_of_lt_of_le (by norm_num) hy)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici, mem_Ioi] at hy
      exact (dbarrier _ (show 0 < y by linarith)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici, mem_Ioi] at hy
      have hp : 0 < y := by linarith
      rw [(dbarrier _ hp).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.exp_pos _).le (su2WeylI0_pos_and_ratio_lt_one y).1.le)
      linarith [(estimates hy.le).1, show 0 ≤ 9/(64*y) by positivity]
  have hlo : MonotoneOn (barrier (-5/4)) (Ici 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 2)
    · exact fun y hy =>
        (dbarrier _ (lt_of_lt_of_le (by norm_num) hy)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici, mem_Ioi] at hy
      exact (dbarrier _ (show 0 < y by linarith)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici, mem_Ioi] at hy
      have hp : 0 < y := by linarith
      rw [(dbarrier _ hp).deriv]
      apply mul_nonneg (mul_nonneg (Real.exp_pos _).le (su2WeylI0_pos_and_ratio_lt_one y).1.le)
      linarith [(estimates hy.le).1, (estimates hy.le).2]
  have h2 := su2CharRatio1_two_sided_bounds (β := 2) (by norm_num)
  have hI := (su2WeylI0_pos_and_ratio_lt_one 2).1
  have hl := (lt_div_iff₀ hI).mp h2.1
  have hu := (div_lt_iff₀ hI).mp h2.2.1
  constructor
  · apply le_trans (hhi (show (2:ℝ) ∈ Ici (2:ℝ) from mem_Ici.mpr le_rfl) hx hx)
    unfold barrier
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    linarith
  · apply le_trans _ (hlo (show (2:ℝ) ∈ Ici (2:ℝ) from mem_Ici.mpr le_rfl) hx hx)
    unfold barrier
    apply mul_nonneg (Real.exp_pos _).le
    linarith

/-- A two-sided remainder for the exact character mean. -/
theorem ratio_bound {x : ℝ} (hx : 2 ≤ x) :
    |su2CharRatio1 x - (1 - 3/(2*x) + 3/(8*x^2))| ≤ 5/(4*x^3) := by
  have h := barrier_sign hx
  have hu := nonpos_of_mul_nonpos_right h.1 (Real.exp_pos (b x))
  have hl := nonneg_of_mul_nonneg_right h.2 (Real.exp_pos (b x))
  have hi := (su2WeylI0_pos_and_ratio_lt_one x).1
  have hp : 0 < x := by linarith
  unfold su2CharRatio1
  rw [abs_le]
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

private def residual (c x : ℝ) :=
  Real.log (su2WeylI0 x) - b x + c/(2*x^2)

private lemma dresidual (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (residual c) (su2CharRatio1 x - p x - c/x^3) x := by
  have hI := (su2WeylI0_pos_and_ratio_lt_one x).1
  have h := (((hasDerivAt_su2WeylI0 x).log hI.ne').sub (db hx)).add
    ((hasDerivAt_const x c).div ((hasDerivAt_pow 2 x).const_mul 2)
      (show 2*x^2 ≠ 0 by positivity))
  refine h.congr_deriv ?_
  unfold su2CharRatio1
  push_cast
  field_simp
  ring

private lemma log_est {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    |(Real.log (su2WeylI0 y) - b y) - (Real.log (su2WeylI0 x) - b x)| ≤
      5/(8*x^2) - 5/(8*y^2) := by
  have hneg : AntitoneOn (residual (5/4)) (Ici 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
    · exact fun z hz =>
        (dresidual _ (lt_of_lt_of_le (by norm_num) hz)).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici, mem_Ioi] at hz
      exact (dresidual _ (show 0 < z by linarith)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici, mem_Ioi] at hz
      rw [(dresidual _ (show 0 < z by linarith)).deriv]
      unfold p
      rw [show (5/4 : ℝ)/z^3 = 5/(4*z^3) by ring]
      exact sub_nonpos.mpr (abs_le.mp (ratio_bound hz.le)).2
  have hpos : MonotoneOn (residual (-5/4)) (Ici 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 2)
    · exact fun z hz =>
        (dresidual _ (lt_of_lt_of_le (by norm_num) hz)).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici, mem_Ioi] at hz
      exact (dresidual _ (show 0 < z by linarith)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici, mem_Ioi] at hz
      rw [(dresidual _ (show 0 < z by linarith)).deriv]
      unfold p
      rw [show (-5/4 : ℝ)/z^3 = -(5/(4*z^3)) by ring]
      exact sub_nonneg.mpr (abs_le.mp (ratio_bound hz.le)).1
  have ha := hneg hx (hx.trans hxy) hxy
  have hb := hpos hx (hx.trans hxy) hxy
  unfold residual at ha hb
  rw [abs_le]
  simp only [div_eq_mul_inv, mul_inv_rev] at ha hb ⊢
  constructor <;> linarith

/-- Log of the height at the preferred group element at effective sharpness t. -/
def peak (t : ℝ) : ℝ :=
  2*t - Real.log (∫ g : SU2Group, Real.exp (t * charPlaq SU2Group su2FundRep g)
    ∂(probHaar SU2Group))

private lemma peak_formula (t : ℝ) :
    peak t = 2*t - (Real.log (2/Real.pi) + Real.log (su2WeylI0 (2*t))) := by
  have h := Ekpyrosis.su2_probHaar_charPlaq_eq_weyl
    (fun x => Real.exp (t*x)) (by fun_prop)
  have he : (∫ g : SU2Group, Real.exp (t * charPlaq SU2Group su2FundRep g)
      ∂(probHaar SU2Group)) = (2/Real.pi) * su2WeylI0 (2*t) := by
    refine h.trans ?_
    unfold su2WeylI0
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [show t * (2 * Real.cos θ) = 2 * t * Real.cos θ by ring]
  unfold peak
  rw [he, Real.log_mul (by positivity) (su2WeylI0_pos_and_ratio_lt_one _).1.ne']

/-- Difference of two link heights with the common integration constant canceled. -/
theorem peak_difference {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    |peak t - peak s - 3/2 * (Real.log t - Real.log s) -
      (3/(16*t) - 3/(16*s))| ≤ 5/(32*s^2) - 5/(32*t^2) := by
  have hs' : 0 < s := by linarith
  have ht' : 0 < t := by linarith
  have h := log_est (x := 2*s) (y := 2*t) (by linarith) (by linarith)
  unfold b at h
  rw [Real.log_mul (by norm_num) hs'.ne', Real.log_mul (by norm_num) ht'.ne'] at h
  rw [peak_formula, peak_formula, ← abs_neg]
  convert h using 2 <;> ring

/-- Exact derivative of the normalized height, including the Haar factor. -/
theorem peak_deriv (a : ℝ) :
    HasDerivAt peak (2 - 2 * su2CharRatio1 (2*a)) a := by
  have h := (hasDerivAt_id' a).const_mul (2 : ℝ)
  have hI := (hasDerivAt_su2WeylI0 (2*a)).log (su2WeylI0_pos_and_ratio_lt_one _).1.ne'
  rw [show peak = _ from funext peak_formula]
  refine (h.sub ((hasDerivAt_const a (Real.log (2/Real.pi))).add (hI.comp a h))).congr_deriv ?_
  unfold su2CharRatio1
  ring

/-- Variation under a change of the path radius at the flat configuration.
The term 3/2 in the logarithmic derivative cancels the scalar Gaussian power. -/
theorem radial_response {a : ℝ} (ha : 1 ≤ a) :
    ∃ c : ℝ, HasDerivAt (fun r : ℝ => peak (a*r) - 3/2 * Real.log r) c 1 ∧
      |c + 3/(16*a)| ≤ 5/(16*a^2) := by
  have h := ((peak_deriv (a*1)).comp 1 ((hasDerivAt_id' (1:ℝ)).const_mul a)).sub
    ((Real.hasDerivAt_log (one_ne_zero : (1:ℝ) ≠ 0)).const_mul (3/2))
  refine ⟨_, h, ?_⟩
  simp only [mul_one, inv_one]
  have hp : 0 < a := by linarith
  have hh := abs_le.mp (ratio_bound (x := 2*a) (by linarith))
  rcases hh with ⟨hl,hu⟩
  generalize su2CharRatio1 (2*a) = R at hl hu ⊢
  field_simp at hl hu
  rw [abs_le]
  constructor <;> field_simp <;> linarith

/-- Riccati comparison for the normalized character mean. The multiplier
x³ I₀² makes its derivative estimate regular at the origin. -/
theorem ratio_over_argument_antitone :
    AntitoneOn (fun x ↦ su2CharRatio1 x / x) (Ioi 0) := by
  let Q := fun x ↦ x^3 * (x * su2WeylI1 x ^ 2 + 4 * su2WeylI0 x * su2WeylI1 x -
    x * su2WeylI0 x ^ 2)
  have hd (x : ℝ) : HasDerivAt Q (2*x^3 * su2WeylI1 x ^ 2) x := by
    have h₀ := hasDerivAt_su2WeylI0 x
    have h₁ := hasDerivAt_su2WeylI1 x
    have hi := hasDerivAt_id' x
    have hh := (hasDerivAt_pow 3 x).mul (((hi.mul (h₁.pow 2)).add
      ((h₀.const_mul 4).mul h₁)).sub (hi.mul (h₀.pow 2)))
    refine hh.congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    push_cast
    linear_combination (2*x^3*su2WeylI1 x + 4*x^2*su2WeylI0 x) *
      (su2Weyl_three_I1_eq_beta_sin4 x).2
  have hm : MonotoneOn Q (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ ↦ (hd x).continuousAt.continuousWithinAt
    · exact fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      rw [(hd x).deriv]
      positivity
  have hr (x : ℝ) (hx : 0 < x) : HasDerivAt (fun y ↦ su2CharRatio1 y / y)
      (-(x * su2WeylI1 x ^ 2 + 4 * su2WeylI0 x * su2WeylI1 x - x * su2WeylI0 x ^ 2) /
        (x ^ 2 * su2WeylI0 x ^ 2)) x := by
    have hi := (su2WeylI0_pos_and_ratio_lt_one x).1
    have e := (su2Weyl_three_I1_eq_beta_sin4 x).2
    have h3 : 3 * su2WeylI1 x / x = su2WeylI0 x - su2WeylI2 x := by
      rw [div_eq_iff hx.ne']
      linear_combination e
    have hC : su2WeylI2 x = su2WeylI0 x - 3 * su2WeylI1 x / x := by
      linear_combination h3
    have h := ((hasDerivAt_su2WeylI1 x).div (hasDerivAt_su2WeylI0 x) hi.ne').div
      (hasDerivAt_id' x) hx.ne'
    refine h.congr_deriv ?_
    simp only [Pi.div_apply, hC]
    field_simp
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun x hx ↦ (hr x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hr x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi, mem_Ioi] at hx
    rw [(hr x hx).deriv]
    have h0 : Q 0 = 0 := by
      change (0:ℝ)^3 * (0 * su2WeylI1 0 ^ 2 + 4 * su2WeylI0 0 * su2WeylI1 0 -
        0 * su2WeylI0 0 ^ 2) = 0
      ring
    have hq : 0 ≤ Q x := by
      have h := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx.le
      rwa [h0] at h
    dsimp only [Q] at hq
    have hu := nonneg_of_mul_nonneg_right hq (show 0 < x^3 by positivity)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (by positivity)

/-- Two different supporting lines, one in the argument and one in its square. -/
theorem log_integral_sandwich {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    su2CharRatio1 t / (2*t) * (t^2 - s^2) ≤
      Real.log (su2WeylI0 t) - Real.log (su2WeylI0 s) ∧
    Real.log (su2WeylI0 t) - Real.log (su2WeylI0 s) ≤ su2CharRatio1 t * (t-s) := by
  have dl (x : ℝ) : HasDerivAt (fun y ↦ Real.log (su2WeylI0 y)) (su2CharRatio1 x) x :=
    (hasDerivAt_su2WeylI0 x).log (su2WeylI0_pos_and_ratio_lt_one x).1.ne'
  have d₁ (x : ℝ) : HasDerivAt
      (fun y ↦ Real.log (su2WeylI0 y) - su2CharRatio1 t / (2*t) * y^2)
      (su2CharRatio1 x - su2CharRatio1 t / t * x) x := by
    refine ((dl x).sub
      ((hasDerivAt_pow 2 x).const_mul (su2CharRatio1 t / (2*t)))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have d₂ (x : ℝ) : HasDerivAt
      (fun y ↦ Real.log (su2WeylI0 y) - su2CharRatio1 t * y)
      (su2CharRatio1 x - su2CharRatio1 t) x := by
    refine ((dl x).sub
      ((hasDerivAt_id' x).const_mul (su2CharRatio1 t))).congr_deriv ?_
    rw [mul_one]
  have hl : MonotoneOn
      (fun x ↦ Real.log (su2WeylI0 x) - su2CharRatio1 t / (2*t) * x^2) (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun x _ ↦ (d₁ x).continuousAt.continuousWithinAt
    · exact fun x _ ↦ (d₁ x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc, mem_Ioo] at hx
      have h : su2CharRatio1 t / t ≤ su2CharRatio1 x / x :=
        ratio_over_argument_antitone (mem_Ioi.mpr hx.1) (mem_Ioi.mpr ht) hx.2.le
      rw [(d₁ x).deriv, sub_nonneg]
      exact (le_div_iff₀ hx.1).mp h
  have hu : AntitoneOn (fun x ↦ Real.log (su2WeylI0 x) - su2CharRatio1 t*x) (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · exact fun x _ ↦ (d₂ x).continuousAt.continuousWithinAt
    · exact fun x _ ↦ (d₂ x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc, mem_Ioo] at hx
      rw [(d₂ x).deriv, sub_nonpos]
      exact su2CharRatio1_mono hx.2.le
  have h₁ : Real.log (su2WeylI0 s) - su2CharRatio1 t / (2*t) * s^2 ≤
      Real.log (su2WeylI0 t) - su2CharRatio1 t / (2*t) * t^2 :=
    hl ⟨hs,hst⟩ ⟨ht.le,le_rfl⟩ hst
  have h₂ : Real.log (su2WeylI0 t) - su2CharRatio1 t * t ≤
      Real.log (su2WeylI0 s) - su2CharRatio1 t * s :=
    hu ⟨hs,hst⟩ ⟨ht.le,le_rfl⟩ hst
  constructor <;> linarith

section Staple
variable {Nf Nc : Fin 4 → ℕ}

abbrev chi := charPlaq SU2Group su2FundRep

/-- First column of the sum over eight wires and twenty-four path orders. -/
def pathColumn (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) (i : Fin 2) : ℂ :=
  ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    (stapledPathHolonomy U ℓ η σ).1.1 i 0

/-- Euclidean radius of the first column of the mean path matrix. -/
def pathRadius (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) : ℝ :=
  Real.sqrt (Complex.normSq (pathColumn U ℓ 0) + Complex.normSq (pathColumn U ℓ 1)) / 192

private lemma chi_pair (p v : SU2Group) :
    chi (p⁻¹ * v) = 2 * (star (p.1.1 0 0) * v.1.1 0 0 + star (p.1.1 1 0) * v.1.1 1 0).re := by
  change (Matrix.trace (p⁻¹ * v).1.1).re = _
  rw [su2_trace_re_eq_two_halfTrace]
  change 2 * (su2FundRep.ρ (p⁻¹ * v) 0 0).re = _
  rw [su2FundRep.ρ_mul, ρ_inv_eq_conjTranspose SU2Group su2FundRep p,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
  rfl

private lemma act_pair (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) (a : ℝ) (v : SU2Group) :
    stapledLinkAct chi a U ℓ v =
      a/192 * (2 * (star (pathColumn U ℓ 0) * v.1.1 0 0 +
        star (pathColumn U ℓ 1) * v.1.1 1 0).re) := by
  rw [stapledLinkAct_def]
  simp only [chi_pair, pathColumn, star_sum, Finset.sum_mul, Complex.add_re,
    Complex.re_sum, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Exact SU(2) alignment of the normalized sum. -/
theorem align (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) (hr : 0 < pathRadius U ℓ) :
    ∃ g : SU2Group, ∀ a v, stapledLinkAct chi a U ℓ v =
        a * pathRadius U ℓ * chi (g⁻¹ * v) := by
  let u := pathColumn U ℓ 0
  let w := pathColumn U ℓ 1
  let r := Real.sqrt (Complex.normSq u + Complex.normSq w)
  have he : pathRadius U ℓ = r / 192 := rfl
  rw [he] at hr
  have hp : 0 < r := by linarith
  have hr2 : r * r = Complex.normSq u + Complex.normSq w :=
    Real.mul_self_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  have hn : Complex.normSq (u / r) + Complex.normSq (w / r) = 1 := by
    rw [map_div₀, map_div₀, Complex.normSq_ofReal, ← add_div, ← hr2, div_self (by positivity)]
  refine ⟨su2OfPair _ _ hn, fun a v => ?_⟩
  rw [act_pair, chi_pair, he]
  change a/192 * (2 * (star u * v.1.1 0 0 + star w * v.1.1 1 0).re) =
    a * (r/192) * (2 * (star (u / (r : ℂ)) * v.1.1 0 0 +
      star (w / (r : ℂ)) * v.1.1 1 0).re)
  simp only [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
    ← add_div, Complex.div_ofReal_re]
  field_simp

/-- The entire normalizing integral at nonzero mean path. -/
theorem normalizer_eq (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) (hr : 0 < pathRadius U ℓ)
    (a : ℝ) :
    stapledLinkNorm SU2Group chi a U ℓ =
      ∫ v : SU2Group, Real.exp ((a * pathRadius U ℓ) * chi v) ∂(probHaar SU2Group) := by
  obtain ⟨g,hg⟩ := align U ℓ hr
  unfold stapledLinkNorm
  simp_rw [hg]
  exact integral_mul_left_eq_self (μ := probHaar SU2Group)
    (fun v => Real.exp ((a * pathRadius U ℓ) * chi v)) g⁻¹


theorem radius_le_one (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) :
    pathRadius U ℓ ≤ 1 := by
  by_cases hr : 0 < pathRadius U ℓ
  · obtain ⟨g, hg⟩ := align U ℓ hr
    have h1 := hg 1 g
    have hc : chi 1 = 2 := by
      change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re = 2
      simp
    rw [inv_mul_cancel, hc, stapledLinkAct_def] at h1
    have hb : ∀ v, chi v ≤ 2 := fun v => by
      have h := (abs_le.mp (abs_charPlaq_le_dim SU2Group su2FundRep v)).2
      norm_num at h
      exact h
    have hh : (∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
        chi ((stapledPathHolonomy U ℓ η σ)⁻¹ * g)) ≤
        ∑ _η ∈ faceOffsets4D ℓ.2, ∑ _σ : Equiv.Perm (Fin 4), (2:ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hb _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      card_faceOffsets4D, show Nat.factorial 4 = 24 by decide, nsmul_eq_mul] at hh
    push_cast at hh
    linarith
  · exact (le_of_not_gt hr).trans zero_le_one

/-- The background-dependent height of the actual normalized staple. -/
theorem stapled_peak_expansion (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc)
    {a : ℝ} (ha : 0 < a) (hlo : 1 ≤ a * pathRadius U ℓ) (hhi : pathRadius U ℓ ≤ 1) :
    let r := pathRadius U ℓ
    |(2*a*r - Real.log (stapledLinkNorm SU2Group chi a U ℓ)) - peak a -
        3/2 * Real.log r - 3/(16*a) * (1/r - 1)| ≤ 5/(32*a^2) * (1/r^2 - 1) := by
  intro r
  have hr : 0 < r := pos_of_mul_pos_right (zero_lt_one.trans_le hlo) ha.le
  have h := peak_difference hlo (mul_le_of_le_one_right ha.le hhi)
  change |peak a - peak (a*r) - 3/2 * (Real.log a - Real.log (a*r)) -
    (3/(16*a)-3/(16*(a*r)))| ≤ 5/(32*(a*r)^2) - 5/(32*a^2) at h
  rw [Real.log_mul ha.ne' hr.ne'] at h
  rw [normalizer_eq U ℓ hr, show 2*a*r = 2*(a*r) by ring]
  change |peak (a*r) - peak a - 3/2 * Real.log r - 3/(16*a) * (1/r - 1)| ≤ _
  rw [← abs_neg]
  convert h using 2 <;> field_simp
  ring

/-- A two-sided bound simultaneously at every coarse link value. Only the lower
cutoff on the effective sharpness is needed. The dependence on the link value
is exact. The error vanishes on a coherent family of paths. -/
theorem log_kernel_expansion (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc)
    {a : ℝ} (ha : 0 < a) (hlo : 1 ≤ a * pathRadius U ℓ) :
    let r := pathRadius U ℓ
    ∃ g : SU2Group, ∀ v : SU2Group,
      |Real.log (stapledLinkKer SU2Group chi a U ℓ v) - peak a +
        a*r * (2 - chi (g⁻¹ * v)) - 3/2 * Real.log r - 3/(16*a) * (1/r - 1)| ≤
          5/(32*a^2) * (1/r^2 - 1) := by
  intro r
  have hr : 0 < r := pos_of_mul_pos_right (zero_lt_one.trans_le hlo) ha.le
  obtain ⟨g,hg⟩ := align U ℓ hr
  refine ⟨g, fun v => ?_⟩
  have hp := stapledLinkNorm_pos SU2Group (continuous_charPlaq SU2Group su2FundRep) a U ℓ
  unfold stapledLinkKer
  rw [Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp, hg]
  have h := stapled_peak_expansion U ℓ ha hlo (radius_le_one U ℓ)
  dsimp only at h
  unfold r
  convert h using 2
  ring

open Aperanton.StapledLinkKernelPathDeficitTwoSided4D

/-- The path dispersion is half the mean trace deficit over pairs of paths. -/
def dispersion (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) :=
  (1/384 : ℝ) * ∑ η ∈ faceOffsets4D ℓ.2, ∑ σ : Equiv.Perm (Fin 4),
    stapledPathDeficit su2FundRep U ℓ (stapledPathHolonomy U ℓ η σ)

theorem dispersion_eq (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) :
    dispersion U ℓ = 1 - pathRadius U ℓ ^ 2 := by
  have hf (v : SU2Group) : stapledPathDeficit su2FundRep U ℓ v =
      2 - stapledLinkAct chi 1 U ℓ v := by
    unfold chi
    rw [stapledLinkAct_eq_mul_sub_deficit]
    push_cast
    ring
  have he : ∀ z : ℂ, (star z * z).re = Complex.normSq z := by
    intro z
    simp [Complex.mul_re, Complex.normSq_apply]
  unfold dispersion
  simp_rw [hf, act_pair]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, card_faceOffsets4D, show Nat.factorial 4 = 24 by decide, nsmul_eq_mul,
    ← Finset.mul_sum, ← Complex.re_sum, Finset.sum_add_distrib]
  push_cast
  change 1/384 * ((8:ℝ) * (24 * 2) - 1/192 * (2 *
    (star (pathColumn U ℓ 0) * pathColumn U ℓ 0 +
     star (pathColumn U ℓ 1) * pathColumn U ℓ 1).re)) = _
  rw [Complex.add_re, he, he, pathRadius, div_pow,
    Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]
  ring

theorem radius_nonneg (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) :
    0 ≤ pathRadius U ℓ := by unfold pathRadius; positivity

private lemma normalizer_all (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) (a : ℝ) :
    stapledLinkNorm SU2Group chi a U ℓ =
      ∫ v : SU2Group, Real.exp ((a * pathRadius U ℓ) * chi v) ∂(probHaar SU2Group) := by
  rcases (radius_nonneg U ℓ).eq_or_lt with h|h
  · have h₀ := h.symm
    unfold pathRadius at h₀
    have he := (div_eq_zero_iff.mp h₀).resolve_right (by norm_num)
    have hs := (Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg (pathColumn U ℓ 0))
      (Complex.normSq_nonneg (pathColumn U ℓ 1)))).symm
    rw [he, zero_pow (by decide : 2 ≠ 0)] at hs
    obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _)
      (Complex.normSq_nonneg _)).mp hs
    rw [Complex.normSq_eq_zero] at h₁ h₂
    unfold stapledLinkNorm
    simp only [act_pair, ← h, h₁, h₂, star_zero, zero_mul, mul_zero, add_zero, Complex.zero_re]
  · exact normalizer_eq U ℓ h a

/-- An all-background, signed quadratic remainder for the actual normalized
link kernel. There is no lower cutoff on the radius. Even a zero path mean
is allowed. The leading term contains the full Bessel ratio at sharpness a. -/
theorem log_kernel_dispersion (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc)
    {a : ℝ} (ha : 0 < a) (v : SU2Group) :
    let w := a * su2CharRatio1 (2*a)
    let D := dispersion U ℓ
    let E := Real.log (stapledLinkKer SU2Group chi a U ℓ v) - peak a +
      a * stapledPathDeficit su2FundRep U ℓ v - w * D
    0 ≤ E ∧ E ≤ w * (1 - pathRadius U ℓ)^2 ∧ E ≤ w * D^2 := by
  intro w D E
  let r := pathRadius U ℓ
  have hr : 0 ≤ r := radius_nonneg U ℓ
  have ht : r ≤ 1 := radius_le_one U ℓ
  have hd : D = 1 - r^2 := dispersion_eq U ℓ
  have hp := stapledLinkNorm_pos SU2Group (continuous_charPlaq SU2Group su2FundRep) a U ℓ
  have hw : 0 ≤ w := mul_nonneg ha.le (le_trans (by positivity)
    (su2CharRatio1_two_sided_bounds (show 0 < 2*a by positivity)).1.le)
  have he : E = Real.log (su2WeylI0 (2*a)) - Real.log (su2WeylI0 (2*(a*r))) - w * D := by
    have hk : 2*(a*r) - Real.log (stapledLinkNorm SU2Group chi a U ℓ) = peak (a*r) := by
      rw [normalizer_all]
      rfl
    rw [peak_formula] at hk
    unfold E stapledLinkKer
    rw [Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp, peak_formula]
    have heq : stapledLinkAct chi a U ℓ v = a * (2 - stapledPathDeficit su2FundRep U ℓ v) := by
      simpa only [Nat.cast_ofNat] using stapledLinkAct_eq_mul_sub_deficit su2FundRep a U ℓ v
    rw [heq]
    linarith
  obtain ⟨hl,hu⟩ := log_integral_sandwich (s := 2*(a*r)) (t := 2*a) (by positivity)
    (by nlinarith [mul_le_of_le_one_right ha.le ht]) (by positivity)
  have hlo : 0 ≤ E := by
    rw [he, sub_nonneg, hd]
    refine le_trans (le_of_eq ?_) hl
    unfold w
    field_simp
  have hhi : E ≤ w * (1-r)^2 := by
    rw [he, hd]
    unfold w
    linarith
  have hD : 1-r ≤ D := by rw [hd]; nlinarith
  exact ⟨hlo, hhi, hhi.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr ht) hD 2) hw)⟩

end Staple

end
end Aperanton.SU2StapledNormalizer4D
