/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheGapAndTheRowsOfTheBlockPotentialInCoordinates4D
import Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D
import Aperanton.OneBallForgetsWhatIsBeyondItByATwistedSecondDerivative4D
import Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
/-!
# A function without a preferred gauge is small near the unit field by its second derivatives

Namespace
`Aperanton.AFunctionWithoutAPreferredGaugeIsSmallNearTheUnitFieldByItsSecondDerivatives4D`.

## What it binds

A real function `Φ` of the link fields of SU(2) on a whole torus that no gauge transformation
changes. `unitChart z` is the field whose link `e` is the exponential of the coordinates `z (e, ·)`:
one chart for all fields near the unit field. `hess` is the table of the second derivatives of a
function of finitely many real variables.

## What it proves

1. `abs_sub_second_le`: THE SECOND ORDER AT A CRITICAL POINT. If the first derivative is zero at
   zero and the rows of the second derivatives change by at most `h s` over the box with the half
   side `s`, the function is its value and half the form of its second derivatives at zero, up to
   `h s` times the square of the point.
2. `exists_conj_inv`: every element of SU(2) is conjugate to its inverse. `exists_gauge_neg`: a
   constant gauge transformation turns one link into its inverse and leaves the unit on all others.
3. `fderiv_unit_eq_zero`: THE UNIT FIELD IS A CRITICAL POINT of `Φ`.
4. `exists_unitChart`: a field whose links are near the unit is a point of the chart, with
   coordinates of at most three times the distance.
5. `exists_second_order`: THE SECOND ORDER NEAR THE UNIT FIELD. If the rows of the second
   derivatives of `Φ` change by at most `h s` over the box with the half side `s`, then at every
   field with links within `ρ` of the unit `Φ` is its value at the unit field and half the form of
   its second derivatives there, up to `27 h ρ ^ 3` for each link.
6. `abs_sub_unit_le`: THE VALUE NEAR THE UNIT FIELD. If moreover these rows are at most `ε` at the
   unit field, the difference of the two values is at most `9 (ε / 2 + 3 h ρ) ρ ^ 2` for each link.

## The proof

Along one link `Φ` is an even function of the coordinates, because a constant gauge transformation
turns the link into its inverse. So every partial derivative at the unit field is zero. Then the
mean value theorem is used twice along the line from the unit field, and the form of a symmetric
table is at most its largest row times the square of the point.

## The row

A box of clean links is cut into tiles, and on a tile the field is small in one gauge (set 1222tf).
What is asked of a function there is one number: the bound of its values near the unit field. This
module gives this number from the second derivatives of the function near the unit field alone, in
one chart; nothing is asked of its derivatives at other clean fields.

## The constants at the values the hypotheses force

For the difference of the action of a level with the coupling `κ` and of its quadratic part the rows
at the unit field are at most `ε = κ ^ (3 / 4)`, and `h` is `κ` times a power of the logarithm of
the side. With `ρ` below an inverse power of this logarithm both parts are small against `κ`.

## The controls

The unit field: both sides are zero. The forged claim leaves out the change of the second
derivatives on the way: the square of Wilson's energy has zero second derivatives at the unit field
and is not constant.

## The field it works towards

The comparison of the action of a level with its quadratic part on clean fields, for the chance of a
rough place at the next level and the exchange of outsides (roots 2982, 3002) in the second
hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`abs_sub_second_le`; `exists_conj_of_turn`; `exists_conj_inv`; `unitChart`; `unitChart_of_zero`;
`unitChart_zero`; `unitChart_neg`; `exists_gauge_neg`; `fderiv_unit_eq_zero`; `exists_unitChart`;
`sum_sq_links_le`; `exists_second_order`; `abs_sub_unit_le`.

## The domain of the statements

Every torus; the group SU(2); functions with two derivatives on the box of the half side `R` of the
chart; fields with links within `ρ` of the unit, `3 ρ ≤ R` and `3 / 2 ρ` below the radius of the
logarithm of the group.
-/

set_option autoImplicit false

namespace Aperanton.AFunctionWithoutAPreferredGaugeIsSmallNearTheUnitFieldByItsSecondDerivatives4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.SimpleLieMatrixReduction4D (frobNorm frobNorm_nonneg)
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D (frobLogRadius
  expEucl_logVec_of_lt_frobLogRadius)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (exists_quat_eq)
open Aperanton.ATorusFieldReadOnTheLatticeAndTheEnergyOfOneCoarseSiteOfABlockStep4D
  (quat_injective)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (quat_inv_star)
open Aperanton.TwistedSecondDerivative4D (exists_deriv_eq_sub hasDerivAt_along
  hasDerivAt_fderiv_along hess hess_symm bilin_eq_sum sum_mul_le_of_rows)
open Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D (Tangent2 chartE
  chartE_zero mat two_mul_dist_sq)
open Aperanton.TheGapAndTheRowsOfTheBlockPotentialInCoordinates4D (dim2)

/-! ## Section 1. The second order of a function at a critical point -/

section Taylor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ} {r h : ℝ}

/-- **THE SECOND ORDER AT A CRITICAL POINT.** If the rows of the table of the second derivatives
    change by at most `h s` over the box with the half side `s`, then the function is its value and
    half the form of its second derivatives at zero, up to `h s` times the square of the point. -/
theorem abs_sub_second_le (hf : ∀ z : ι → ℝ, (∀ i, |z i| ≤ r) → ContDiffAt ℝ 2 f z)
    (h0 : fderiv ℝ f 0 = 0) {s : ℝ} (hsr : s ≤ r)
    (hh : ∀ z : ι → ℝ, (∀ i, |z i| ≤ s) → ∀ i, ∑ j, |hess f z i j - hess f 0 i j| ≤ h * s)
    {z : ι → ℝ} (hz : ∀ i, |z i| ≤ s) :
    |f z - f 0 - 1 / 2 * ∑ i, ∑ j, hess f 0 i j * (z i * z j)| ≤ h * s * ∑ i, z i ^ 2 := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ i, ∑ j, hess f 0 i j * (z i * z j) := ⟨_, rfl⟩
  have inbox : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, |(t • z) i| ≤ s := by
    intro t ht i
    change |t * z i| ≤ s
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hz i)
  have smooth : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (t • z) := fun t ht ↦
    hf _ fun i ↦ (inbox t ht i).trans hsr
  -- the first mean value
  have d1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ f (t • z) - f 0 - t ^ 2 / 2 * Q)
      (fderiv ℝ f (t • z) z - t * Q) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ ↦ f (t • z)) (fderiv ℝ f (t • z) z) t := by
      have h2 := hasDerivAt_along (W := f) (p := 0) (A := z) (c := 0) (s := t)
        (W' := fderiv ℝ f (t • z)) (by
          rw [zero_add, add_zero]
          exact ((smooth t ht).differentiableAt (by norm_num)).hasFDerivAt)
      simpa only [zero_add, add_zero] using h2
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 * Q) (t * Q) t := by
      have h4 := ((hasDerivAt_pow 2 t).div_const 2).mul_const Q
      refine h4.congr_deriv ?_
      norm_num
    exact (h1.sub_const (f 0)).sub h3
  obtain ⟨t₁, ht₁, e₁⟩ := exists_deriv_eq_sub d1
  have e₂ : fderiv ℝ f (t₁ • z) z - t₁ * Q = f z - f 0 - 1 / 2 * Q := by
    rw [e₁, one_smul, zero_smul]
    ring
  -- the second mean value
  have d2 : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ fderiv ℝ f (u • t₁ • z) z)
      (fderiv ℝ (fderiv ℝ f) (u • t₁ • z) (t₁ • z) z) u := by
    intro u hu
    have h1 : u • t₁ • z = (u * t₁) • z := smul_smul u t₁ z
    have h2 : u * t₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hu.1 ht₁.1, (mul_le_of_le_one_left ht₁.1 hu.2).trans ht₁.2⟩
    have h3 := hasDerivAt_fderiv_along (V := f) (p := 0) (A := z) (B := t₁ • z) (t := u) (by
      rw [zero_add, h1]
      exact smooth _ h2)
    simpa only [zero_add] using h3
  obtain ⟨u, hu, e₃⟩ := exists_deriv_eq_sub d2
  rw [one_smul, zero_smul, h0, zero_apply, sub_zero] at e₃
  obtain ⟨w, hw⟩ : ∃ w, w = u • t₁ • z := ⟨_, rfl⟩
  have hw1 : ∀ i, |w i| ≤ s := by
    have h2 : u * t₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hu.1 ht₁.1, (mul_le_of_le_one_left ht₁.1 hu.2).trans ht₁.2⟩
    rw [hw, smul_smul]
    exact inbox _ h2
  have e₄ : fderiv ℝ f (t₁ • z) z = t₁ * ∑ i, ∑ j, hess f w i j * (z i * z j) := by
    rw [← e₃, ← hw, map_smul, smul_apply, smul_eq_mul, bilin_eq_sum]
    rfl
  have e₅ : f z - f 0 - 1 / 2 * Q =
      t₁ * ∑ i, ∑ j, (hess f w i j - hess f 0 i j) * (z i * z j) := by
    rw [← e₂, e₄, hQ, ← mul_sub, ← sum_sub_distrib]
    refine congrArg (t₁ * ·) (sum_congr rfl fun i _ ↦ ?_)
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  have hs0 : ∀ i, |(0 : ι → ℝ) i| ≤ s := by
    intro i
    change |(0 : ℝ)| ≤ s
    rw [abs_zero]
    exact (abs_nonneg _).trans (hz i)
  have e₆ : |∑ i, ∑ j, (hess f w i j - hess f 0 i j) * (z i * z j)| ≤ h * s * ∑ i, z i ^ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _).trans ?_
    have h1 := sum_mul_le_of_rows (c := fun i j ↦ |hess f w i j - hess f 0 i j|)
      (fun i j ↦ abs_nonneg _) (fun i j ↦ by
        rw [hess_symm (hf w fun i ↦ (hw1 i).trans hsr) i j,
          hess_symm (hf 0 fun i ↦ (hs0 i).trans hsr) i j]) (hh w hw1) z
    refine le_trans (le_of_eq ?_) h1
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    exact abs_mul _ _
  rw [← hQ, e₅, abs_mul, abs_of_nonneg ht₁.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht₁.2).trans e₆

end Taylor

/-! ## Section 2. Every element of SU(2) is conjugate to its inverse -/

section Conjugate

/-- A quaternion that turns `q` into its conjugate gives a group element that does so. -/
theorem exists_conj_of_turn {a : SU2Group} {w : ℍ} (hw : w ≠ 0)
    (h : w * quat a = star (quat a) * w) : ∃ g : SU2Group, g * a * g⁻¹ = a⁻¹ := by
  have h1 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have h2 : ‖(‖w‖⁻¹ : ℝ) • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1]
  obtain ⟨g, hg⟩ := exists_quat_eq h2
  refine ⟨g, ?_⟩
  have h3 : g * a = a⁻¹ * g := by
    refine quat_injective ?_
    rw [quat_mul, quat_mul, quat_inv_star, hg, smul_mul_assoc, mul_smul_comm, h]
  rw [h3, mul_assoc, mul_inv_cancel, mul_one]

/-- **EVERY ELEMENT OF SU(2) IS CONJUGATE TO ITS INVERSE.** -/
theorem exists_conj_inv (a : SU2Group) : ∃ g : SU2Group, g * a * g⁻¹ = a⁻¹ := by
  obtain ⟨q, hq⟩ : ∃ q, q = quat a := ⟨_, rfl⟩
  by_cases h : q.imI = 0 ∧ q.imJ = 0
  · refine exists_conj_of_turn (a := a) (w := (⟨0, 1, 0, 0⟩ : ℍ)) ?_ ?_
    · intro h0
      have h1 : (1 : ℝ) = 0 := congrArg (fun p : ℍ ↦ p.imI) h0
      exact one_ne_zero h1
    · rw [← hq]
      refine Quaternion.ext _ _ ?_ ?_ ?_ ?_
      · simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
          Quaternion.imJ_star, Quaternion.imK_star, h.1, h.2]
        ring
      · simp only [Quaternion.imI_mul, Quaternion.re_star, Quaternion.imI_star,
          Quaternion.imJ_star, Quaternion.imK_star, h.1, h.2]
        ring
      · simp only [Quaternion.imJ_mul, Quaternion.re_star, Quaternion.imI_star,
          Quaternion.imJ_star, Quaternion.imK_star, h.1, h.2]
        ring
      · simp only [Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
          Quaternion.imJ_star, Quaternion.imK_star, h.1, h.2]
        ring
  · refine exists_conj_of_turn (a := a) (w := (⟨0, -q.imJ, q.imI, 0⟩ : ℍ)) ?_ ?_
    · intro h0
      have h1 : -q.imJ = 0 := congrArg (fun p : ℍ ↦ p.imI) h0
      have h2 : q.imI = 0 := congrArg (fun p : ℍ ↦ p.imJ) h0
      exact h ⟨h2, neg_eq_zero.mp h1⟩
    · rw [← hq]
      refine Quaternion.ext _ _ ?_ ?_ ?_ ?_
      · simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
          Quaternion.imJ_star, Quaternion.imK_star]
        ring
      · simp only [Quaternion.imI_mul, Quaternion.re_star, Quaternion.imI_star,
          Quaternion.imJ_star, Quaternion.imK_star]
        ring
      · simp only [Quaternion.imJ_mul, Quaternion.re_star, Quaternion.imI_star,
          Quaternion.imJ_star, Quaternion.imK_star]
        ring
      · simp only [Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
          Quaternion.imJ_star, Quaternion.imK_star]
        ring

end Conjugate

/-! ## Section 3. The chart of the unit field, and its critical point -/

section Unit

variable {N : Fin 4 → ℕ}

/-- THE CHART OF THE UNIT FIELD of SU(2) on the whole torus: every link is the exponential of its
    own coordinates. -/
def unitChart (z : Link4D N × Fin dim2 → ℝ) (e : Link4D N) : SU2Group :=
  chartE (WithLp.toLp 2 fun k ↦ z (e, k))

theorem unitChart_of_zero {z : Link4D N × Fin dim2 → ℝ} {e : Link4D N} (h : ∀ k, z (e, k) = 0) :
    unitChart z e = 1 := by
  have h1 : (fun k ↦ z (e, k)) = 0 := funext h
  unfold unitChart
  rw [h1, WithLp.toLp_zero]
  exact chartE_zero

theorem unitChart_zero : unitChart (0 : Link4D N × Fin dim2 → ℝ) = fun _ ↦ 1 :=
  funext fun _ ↦ unitChart_of_zero fun _ ↦ rfl

theorem unitChart_neg (z : Link4D N × Fin dim2 → ℝ) (e : Link4D N) :
    unitChart (-z) e = (unitChart z e)⁻¹ := by
  have h1 : WithLp.toLp 2 (fun k ↦ (-z) (e, k)) =
      -(WithLp.toLp 2 (fun k ↦ z (e, k)) : Tangent2) := rfl
  unfold unitChart
  rw [h1]
  exact expEucl_neg su2Subgroup isClosed_su2Subgroup _

/-- **ONE LINK IS TURNED INTO ITS INVERSE BY A CONSTANT GAUGE TRANSFORMATION**, and the unit on all
    other links stays the unit. -/
theorem exists_gauge_neg {z : Link4D N × Fin dim2 → ℝ} {e₀ : Link4D N}
    (hz : ∀ e k, e ≠ e₀ → z (e, k) = 0) :
    ∃ g : SU2Group, gaugeTransform4D (fun _ ↦ g) (unitChart z) = unitChart (-z) := by
  obtain ⟨g, hg⟩ := exists_conj_inv (unitChart z e₀)
  refine ⟨g, funext fun e ↦ ?_⟩
  rw [unitChart_neg]
  change g * unitChart z e * g⁻¹ = (unitChart z e)⁻¹
  by_cases h : e = e₀
  · rw [h]
    exact hg
  · rw [unitChart_of_zero fun k ↦ hz e k h, mul_one, mul_inv_cancel, inv_one]

variable [∀ μ, NeZero (N μ)] {Φ : (Link4D N → SU2Group) → ℝ}

/-- **THE UNIT FIELD IS A CRITICAL POINT** of every function of the link fields that no gauge
    transformation changes. -/
theorem fderiv_unit_eq_zero
    (hg : ∀ (g : Site4D N → SU2Group) V, Φ (gaugeTransform4D g V) = Φ V)
    (hd : DifferentiableAt ℝ (fun z : Link4D N × Fin dim2 → ℝ ↦ Φ (unitChart z)) 0) :
    fderiv ℝ (fun z : Link4D N × Fin dim2 → ℝ ↦ Φ (unitChart z)) 0 = 0 := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : (Link4D N × Fin dim2 → ℝ) → ℝ, f = fun z ↦ Φ (unitChart z) := ⟨_, rfl⟩
  rw [← hf] at hd ⊢
  have key : ∀ i, fderiv ℝ f 0 (Pi.single i 1) = 0 := by
    intro i
    obtain ⟨v, hv⟩ : ∃ v : Link4D N × Fin dim2 → ℝ, v = Pi.single i 1 := ⟨_, rfl⟩
    rw [← hv]
    have h1 : ∀ t : ℝ, f (t • v) = f (t • -v) := by
      intro t
      obtain ⟨g, h⟩ := exists_gauge_neg (z := t • v) (e₀ := i.1) (fun e k he ↦ by
        change t * v (e, k) = 0
        have h2 : ((e, k) : Link4D N × Fin dim2) ≠ i := fun h ↦ he (congrArg Prod.fst h)
        rw [hv, Pi.single_apply, ite_eq_right h2, mul_zero])
      rw [hf]
      change Φ (unitChart (t • v)) = Φ (unitChart (t • -v))
      rw [smul_neg, ← h, hg]
    have h2 : ∀ A : Link4D N × Fin dim2 → ℝ,
        HasDerivAt (fun t : ℝ ↦ f (t • A)) (fderiv ℝ f 0 A) 0 := by
      intro A
      have h3 := hasDerivAt_along (W := f) (p := 0) (A := A) (c := 0) (s := 0)
        (W' := fderiv ℝ f 0) (by
          rw [zero_add, add_zero, zero_smul]
          exact hd.hasFDerivAt)
      simpa only [zero_add, add_zero] using h3
    have h4 : fderiv ℝ f 0 v = fderiv ℝ f 0 (-v) :=
      (h2 v).unique ((h2 (-v)).congr_of_eventuallyEq (Filter.Eventually.of_forall h1))
    rw [map_neg] at h4
    linarith only [h4]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h5 : x = ∑ i, x i • (Pi.single i (1 : ℝ) : Link4D N × Fin dim2 → ℝ) := by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  rw [h5, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, key i, smul_zero, zero_apply]

end Unit

/-! ## Section 4. A field near the unit has coordinates, and its value is near that at the unit -/

section Near

variable {N : Fin 4 → ℕ}

/-- **A FIELD NEAR THE UNIT IS A POINT OF THE CHART**: its coordinates are at most three times the
    distance of the links from the unit. -/
theorem exists_unitChart {V : Link4D N → SU2Group} {ρ : ℝ} (h : ∀ e, ‖quat (V e) - 1‖ ≤ ρ)
    (hρ : 3 / 2 * ρ < frobLogRadius su2Subgroup isClosed_su2Subgroup) :
    ∃ z : Link4D N × Fin dim2 → ℝ, unitChart z = V ∧ ∀ e, ∑ k, z (e, k) ^ 2 ≤ (3 * ρ) ^ 2 := by
  have h1 : ∀ e, frobNorm (mat (V e) - 1) ≤ 3 / 2 * ‖quat (V e) - 1‖ := by
    intro e
    have h2 := two_mul_dist_sq (V e) 1
    rw [quat_one] at h2
    have h3 : mat (1 : SU2Group) = 1 := rfl
    rw [h3] at h2
    refine le_of_sq_le_sq ?_ (by positivity)
    linarith only [h2, sq_nonneg ‖quat (V e) - 1‖]
  have h4 : ∀ e, ∃ x : Tangent2, ‖x‖ ≤ 3 * ρ ∧ chartE x = V e := by
    intro e
    obtain ⟨h5, _, h6⟩ := expEucl_logVec_of_lt_frobLogRadius su2Subgroup isClosed_su2Subgroup
      (g := V e) (((h1 e).trans (mul_le_mul_of_nonneg_left (h e) (by norm_num))).trans_lt hρ)
    refine ⟨_, h5.trans ?_, h6⟩
    have h7 : frobNorm (((V e).1 : Matrix (Fin 2) (Fin 2) ℂ) - 1) ≤ 3 / 2 * ‖quat (V e) - 1‖ := h1 e
    linarith only [h7, h e]
  choose x hx hxe using h4
  refine ⟨fun p ↦ x p.1 p.2, funext hxe, fun e ↦ ?_⟩
  have h8 := EuclideanSpace.real_norm_sq_eq (x e)
  rw [← h8]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx e) 2

variable [∀ μ, NeZero (N μ)] {Φ : (Link4D N → SU2Group) → ℝ}

/-- The square of the coordinates of a field, link by link. -/
theorem sum_sq_links_le {z : Link4D N × Fin dim2 → ℝ} {b : ℝ}
    (hz : ∀ e, ∑ k, z (e, k) ^ 2 ≤ b) : ∑ i, z i ^ 2 ≤ b * Fintype.card (Link4D N) := by
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun e _ ↦ hz e).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- **THE SECOND ORDER OF A FUNCTION NEAR THE UNIT FIELD.** Let no gauge transformation change `Φ`,
    and let the rows of its second derivatives change by at most `h s` over the box with the half
    side `s` of the chart. A field with links within `ρ` of the unit has coordinates of at most
    `3 ρ` for each link, and there `Φ` is its value at the unit field and half the form of its
    second derivatives there, up to `27 h ρ ^ 3` for each link. -/
theorem exists_second_order {R h : ℝ}
    (hg : ∀ (g : Site4D N → SU2Group) V, Φ (gaugeTransform4D g V) = Φ V)
    (hd : ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ R) →
      ContDiffAt ℝ 2 (fun z ↦ Φ (unitChart z)) z)
    (hh : ∀ s, s ≤ R → ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ s) → ∀ i,
      ∑ j, |hess (fun z ↦ Φ (unitChart z)) z i j - hess (fun z ↦ Φ (unitChart z)) 0 i j| ≤ h * s)
    (h0 : 0 ≤ h) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hR : 3 * ρ ≤ R)
    (hρ : 3 / 2 * ρ < frobLogRadius su2Subgroup isClosed_su2Subgroup) {V : Link4D N → SU2Group}
    (hV : ∀ e, ‖quat (V e) - 1‖ ≤ ρ) :
    ∃ z : Link4D N × Fin dim2 → ℝ, unitChart z = V ∧
      (∀ e, ∑ k, z (e, k) ^ 2 ≤ (3 * ρ) ^ 2) ∧
        |Φ V - (Φ fun _ ↦ 1) - 1 / 2 * ∑ i, ∑ j,
          hess (fun z : Link4D N × Fin dim2 → ℝ ↦ Φ (unitChart z)) 0 i j * (z i * z j)| ≤
            27 * h * ρ ^ 3 * Fintype.card (Link4D N) := by
  classical
  obtain ⟨z, hz, hz2⟩ := exists_unitChart hV hρ
  obtain ⟨f, hf⟩ : ∃ f : (Link4D N × Fin dim2 → ℝ) → ℝ, f = fun z ↦ Φ (unitChart z) := ⟨_, rfl⟩
  refine ⟨z, hz, hz2, ?_⟩
  rw [← hf] at hd ⊢
  simp only [← hf] at hh
  have hR0 : 0 ≤ R := (by positivity : (0 : ℝ) ≤ 3 * ρ).trans hR
  have hzb : ∀ i, |z i| ≤ 3 * ρ := by
    intro i
    have h1 : z i ^ 2 ≤ (3 * ρ) ^ 2 := by
      refine le_trans ?_ (hz2 i.1)
      exact single_le_sum (f := fun k ↦ z (i.1, k) ^ 2) (fun k _ ↦ sq_nonneg _) (mem_univ i.2)
    refine abs_le_of_sq_le_sq h1 (by positivity)
  have hcrit : fderiv ℝ f 0 = 0 := by
    have h1 : DifferentiableAt ℝ f 0 := (hd 0 fun i ↦ by
      change |(0 : ℝ)| ≤ R
      rw [abs_zero]
      exact hR0).differentiableAt (by norm_num)
    rw [hf] at h1 ⊢
    exact fderiv_unit_eq_zero hg h1
  have e1 : f z = Φ V := by
    rw [hf]
    exact congrArg Φ hz
  have e2 : f 0 = Φ fun _ ↦ 1 := by
    rw [hf]
    exact congrArg Φ unitChart_zero
  have main := abs_sub_second_le hd hcrit hR (hh (3 * ρ) hR) hzb
  rw [e1, e2] at main
  refine main.trans ((mul_le_mul_of_nonneg_left (sum_sq_links_le hz2) (by positivity)).trans
    (le_of_eq ?_))
  ring

/-- **THE VALUE NEAR THE UNIT FIELD FROM THE SECOND DERIVATIVES AT IT.** If moreover the rows of the
    second derivatives of `Φ` at the unit field are at most `ε`, then at every field with links
    within `ρ` of the unit `Φ` differs from its value at the unit field by at most
    `9 (ε / 2 + 3 h ρ) ρ ^ 2` for each link. -/
theorem abs_sub_unit_le {R ε h : ℝ}
    (hg : ∀ (g : Site4D N → SU2Group) V, Φ (gaugeTransform4D g V) = Φ V)
    (hd : ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ R) →
      ContDiffAt ℝ 2 (fun z ↦ Φ (unitChart z)) z)
    (hε : ∀ i, ∑ j, |hess (fun z : Link4D N × Fin dim2 → ℝ ↦ Φ (unitChart z)) 0 i j| ≤ ε)
    (hh : ∀ s, s ≤ R → ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ s) → ∀ i,
      ∑ j, |hess (fun z ↦ Φ (unitChart z)) z i j - hess (fun z ↦ Φ (unitChart z)) 0 i j| ≤ h * s)
    (h0 : 0 ≤ h) (hε0 : 0 ≤ ε) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hR : 3 * ρ ≤ R)
    (hρ : 3 / 2 * ρ < frobLogRadius su2Subgroup isClosed_su2Subgroup) {V : Link4D N → SU2Group}
    (hV : ∀ e, ‖quat (V e) - 1‖ ≤ ρ) :
    |Φ V - Φ fun _ ↦ 1| ≤ 9 * (ε / 2 + 3 * h * ρ) * ρ ^ 2 * Fintype.card (Link4D N) := by
  classical
  obtain ⟨z, _, hz2, main⟩ := exists_second_order hg hd hh h0 hρ0 hR hρ hV
  obtain ⟨f, hf⟩ : ∃ f : (Link4D N × Fin dim2 → ℝ) → ℝ, f = fun z ↦ Φ (unitChart z) := ⟨_, rfl⟩
  rw [← hf] at hd hε main
  have hR0 : 0 ≤ R := (by positivity : (0 : ℝ) ≤ 3 * ρ).trans hR
  have quad : |∑ i, ∑ j, hess f 0 i j * (z i * z j)| ≤ ε * ∑ i, z i ^ 2 := by
    have hs : ∀ i j, |hess f 0 i j| = |hess f 0 j i| := by
      intro i j
      rw [hess_symm (hd 0 fun i ↦ by
        change |(0 : ℝ)| ≤ R
        rw [abs_zero]
        exact hR0) i j]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (le_of_eq ?_) (sum_mul_le_of_rows (fun i j ↦ abs_nonneg (hess f 0 i j)) hs hε z)
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ abs_mul _ _
  have total := mul_le_mul_of_nonneg_left (sum_sq_links_le hz2) hε0
  have h3 := abs_add_le (Φ V - (Φ fun _ ↦ 1) - 1 / 2 * ∑ i, ∑ j, hess f 0 i j * (z i * z j))
    (1 / 2 * ∑ i, ∑ j, hess f 0 i j * (z i * z j))
  rw [sub_add_cancel, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h3
  linarith only [h3, main, quad, total]

end Near

end

end Aperanton.AFunctionWithoutAPreferredGaugeIsSmallNearTheUnitFieldByItsSecondDerivatives4D
