/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D

/-!
# The minimum pair cost for a signed Wilson wall density

The ordered pair has probabilities 1/2, 1/4, 1/4 for pp, qp, pq.
Its marginals have density (3p+q)/4. The force is tested by its difference
on the pair. Project the pair coefficient onto differences at this exact
weight. The projection requires just one real correction. It removes a
nonnegative squared error while keeping every signed force pairing.
-/

namespace Aperanton.OptimizedPairCorrectionAtTheWilsonWall4D

open MeasureTheory
open Aperanton.WilsonSignedCurrentComparisonThroughOneLayer4D

set_option autoImplicit false
noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable (μ : Measure Y) [IsProbabilityMeasure μ]
variable {p q r f : Y → ℝ}

def total (p q : Y → ℝ) (y : Y) := 3 * p y + q y

def coeff (p q r : Y → ℝ) :=
  (∫ y, p y * (r y / total p q y) ∂μ) / (∫ y, p y * (p y / total p q y) ∂μ)

def potential (p q r : Y → ℝ) (y : Y) :=
  r y / total p q y - coeff μ p q r * (p y / total p q y)

def cost (p q r : Y → ℝ) :=
  2 * ∫ y, total p q y * potential μ p q r y ^ 2 ∂μ

def signal (p q r : Y → ℝ) :=
  2 * ∫ y, r y ^ 2 / (p y + q y) ∂μ

def variance (p q f : Y → ℝ) :=
  (∫ y, total p q y * (f y - response μ p f) ^ 2 ∂μ) / 2

omit [CompactSpace Y] [BorelSpace Y] [MeasurableSpace Y] in
theorem total_cont (hp : Continuous p) (hq : Continuous q) :
    Continuous (total p q) := (continuous_const.mul hp).add hq

omit [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y] [MeasurableSpace Y] in
theorem total_pos (pa : ∀ y, 0 < p y) (pb : ∀ y, 0 < q y) (y) :
    0 < total p q y := add_pos (mul_pos (by norm_num) (pa y)) (pb y)

omit [IsProbabilityMeasure μ] [CompactSpace Y] [BorelSpace Y] in
theorem potential_cont (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    (pa : ∀ y, 0 < p y) (pb : ∀ y, 0 < q y) :
    Continuous (potential μ p q r) := by
  have ht := total_cont hp hq
  have hn := fun y ↦ (total_pos pa pb y).ne'
  exact (hr.div ht hn).sub (continuous_const.mul (hp.div ht hn))

omit [IsProbabilityMeasure μ] [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y] in
theorem weighted_potential (pa : ∀ y, 0 < p y) (pb : ∀ y, 0 < q y) (r : Y → ℝ) (y) :
    total p q y * potential μ p q r y = r y - coeff μ p q r * p y := by
  unfold potential
  have ht := total_pos pa pb y
  field_simp

theorem centered (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    (pa : ∀ y, 0 < p y) (pb : ∀ y, 0 < q y) :
    response μ p (potential μ p q r) = 0 := by
  have ht := total_cont hp hq
  have hn := fun y ↦ (total_pos pa pb y).ne'
  have hw := hp.mul (hp.div ht hn)
  have pos (y) : 0 < p y * (p y / total p q y) :=
    mul_pos (pa y) (div_pos (pa y) (total_pos pa pb y))
  have hd : 0 < ∫ y, p y * (p y / total p q y) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ (pos y).le) (intC hw)]
    rw [show Function.support (fun y ↦ p y * (p y / total p q y)) = Set.univ from
      Set.eq_univ_of_forall fun y ↦ (pos y).ne', measure_univ]
    exact one_pos
  unfold response potential
  simp only [mul_sub, mul_left_comm (p _) (coeff μ p q r)]
  erw [integral_sub (intC (hp.mul (hr.div ht hn))) (intC (continuous_const.mul hw)),
    integral_const_mul]
  unfold coeff
  simp only [Pi.mul_apply, Pi.div_apply]
  rw [div_mul_cancel₀ _ hd.ne', sub_self]

omit [IsProbabilityMeasure μ] [TopologicalSpace Y] [CompactSpace Y] [BorelSpace Y] in
theorem cost_nonneg (pa : ∀ y, 0 < p y) (pb : ∀ y, 0 < q y) (r : Y → ℝ) :
    0 ≤ cost μ p q r := mul_nonneg (by norm_num) (integral_nonneg fun y ↦
  mul_nonneg (total_pos pa pb y).le (sq_nonneg _))

theorem response_sub (hp : Continuous p) (hr : Continuous r) (hf : Continuous f)
    (nr : (∫ y, r y ∂μ) = 0) (np : (∫ y, p y ∂μ) = 1) (u : ℝ) :
    (∫ y, (r y - u*p y) * (f y - response μ p f) ∂μ) = response μ r f := by
  let a := response μ p f
  have eq (y) : (r y-u*p y)*(f y-a) =
      r y*f y - r y*a - u*(p y*f y - p y*a) := by ring
  change (∫ y, (r y - u*p y) * (f y - a) ∂μ) = _
  simp_rw [eq]
  have hl := (hr.mul hf).sub (hr.mul (continuous_const (y := a)))
  have hk := (hp.mul hf).sub (hp.mul (continuous_const (y := a)))
  erw [integral_sub (intC hl) (intC (continuous_const.mul hk)), integral_const_mul,
    integral_sub (intC (hr.mul hf)) (intC (hr.mul continuous_const)),
    integral_sub (intC (hp.mul hf)) (intC (hp.mul continuous_const)),
    integral_mul_const, integral_mul_const, nr, np]
  unfold a response
  simp only [Pi.mul_apply]
  ring

/-- The force is centered once at the ordinary mean. The sign of the
density r is kept until after the integral. -/
theorem force_bound (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    (hf : Continuous f) (pa : ∀ y, 0 < p y) (pb : ∀ y, 0 < q y)
    (nr : (∫ y, r y ∂μ) = 0) (np : (∫ y, p y ∂μ) = 1) :
    response μ r f ^ 2 ≤ cost μ p q r * variance μ p q f := by
  let g := potential μ p q r
  let d := total p q
  let k := fun y ↦ f y - response μ p f
  let A := fun y ↦ d y * g y ^ 2
  let B := fun y ↦ (r y - coeff μ p q r * p y) * k y
  let C := fun y ↦ d y * k y ^ 2
  have cd : Continuous d := total_cont hp hq
  have cg : Continuous g := potential_cont μ hp hq hr pa pb
  have ck : Continuous k := hf.sub continuous_const
  have ca : Continuous A := cd.mul (cg.pow 2)
  have cb : Continuous B := (hr.sub (continuous_const.mul hp)).mul ck
  have cc : Continuous C := cd.mul (ck.pow 2)
  have hb : (∫ y, B y ∂μ) = response μ r f :=
    response_sub μ hp hr hf nr np _
  have quad (t : ℝ) : 0 ≤ (∫ y, A y ∂μ) * (t*t) +
      2 * response μ r f * t + ∫ y, C y ∂μ := by
    have aux (y) : 0 ≤ A y * (t*t) + B y * (2*t) + C y := by
      unfold A B C
      rw [← weighted_potential μ pa pb r y]
      change 0 ≤ d y * g y ^ 2 * (t*t) + d y * g y * k y * (2*t) + d y * k y ^ 2
      linarith only [mul_nonneg (show 0 ≤ d y from (total_pos pa pb y).le)
        (sq_nonneg (g y * t + k y))]
    have hu : 0 ≤ ∫ y, A y * (t*t) + B y * (2*t) + C y ∂μ := integral_nonneg aux
    erw [integral_add (intC ((ca.mul continuous_const).add (cb.mul continuous_const))) (intC cc),
      integral_add (intC (ca.mul continuous_const)) (intC (cb.mul continuous_const)),
      integral_mul_const, integral_mul_const, hb] at hu
    linarith only [hu]
  have hd := discrim_le_zero quad
  unfold discrim at hd
  change _ ≤ (2 * ∫ y, A y ∂μ) * ((∫ y, C y ∂μ) / 2)
  linarith only [hd]

theorem total_mean (hp : Continuous p) (hq : Continuous q)
    (np : (∫ y, p y ∂μ) = 1) (nq : (∫ y, q y ∂μ) = 1) :
    (∫ y, total p q y ∂μ) = 4 := by
  unfold total
  erw [integral_add (intC (continuous_const.mul hp)) (intC hq),
    integral_const_mul, np, nq]
  norm_num

theorem potential_response (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    (pa : ∀ y, 0 < p y) (pb : ∀ y, 0 < q y) :
    2 * response μ r (potential μ p q r) = cost μ p q r := by
  let g := potential μ p q r
  have cg : Continuous g := potential_cont μ hp hq hr pa pb
  have hz : (∫ y, p y * g y ∂μ) = 0 := centered μ hp hq hr pa pb
  have eq (y) : total p q y * g y ^ 2 =
      r y * g y - coeff μ p q r * (p y * g y) := by
    rw [sq, ← mul_assoc, show total p q y * g y = _ from weighted_potential μ pa pb r y]
    ring
  change 2 * (∫ y, r y * g y ∂μ) = 2 * ∫ y, total p q y * g y ^ 2 ∂μ
  simp_rw [eq]
  erw [integral_sub (intC (hr.mul cg)) (intC (continuous_const.mul (hp.mul cg))),
    integral_const_mul, hz, mul_zero, sub_zero]
  rfl

/-- Exact excess for any scalar multiple of the ordinary density. -/
theorem optimum (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    (pa : ∀ y, 0 < p y) (pb : ∀ y, 0 < q y) (u : ℝ) :
    2 * (∫ y, (r y - u * p y)^2 / total p q y ∂μ) =
      cost μ p q r + 2 * (coeff μ p q r - u)^2 * ∫ y, p y ^ 2 / total p q y ∂μ := by
  let g := potential μ p q r
  let a := coeff μ p q r - u
  have cg : Continuous g := potential_cont μ hp hq hr pa pb
  have cd := total_cont hp hq
  have hl := (hp.pow 2).div cd (fun y ↦ (total_pos pa pb y).ne')
  have hz : (∫ y, p y * g y ∂μ) = 0 := centered μ hp hq hr pa pb
  have eq (y) : (r y - u * p y)^2 / total p q y =
      total p q y * g y ^ 2 + (2*a)*(p y * g y) + a^2*(p y^2 / total p q y) := by
    have hd := total_pos pa pb y
    have he : r y - u * p y = total p q y * g y + a * p y := by
      unfold g a
      rw [weighted_potential μ pa pb r y]
      ring
    rw [he]
    field_simp
    ring
  simp_rw [eq]
  have ha := cd.mul (cg.pow 2)
  have hb := (hp.mul cg).const_mul (2*a)
  erw [integral_add (intC (ha.add hb)) (intC (continuous_const.mul hl)),
    integral_add (intC ha) (intC hb), integral_const_mul, integral_const_mul, hz]
  change 2 * ((∫ y, total p q y * g y ^ 2 ∂μ) + 2*a*0 +
    a^2*(∫ y, p y^2 / total p q y ∂μ)) = 2 * (∫ y, total p q y * g y ^ 2 ∂μ) +
      2 * a^2 * ∫ y, p y ^ 2 / total p q y ∂μ
  ring

theorem variance_expand (hp : Continuous p) (hq : Continuous q) (hf : Continuous f)
    (np : (∫ y, p y ∂μ) = 1) (nq : (∫ y, q y ∂μ) = 1) :
    variance μ p q f =
      ((∫ y, total p q y * f y ^ 2 ∂μ) - 2 * response μ p f *
        response μ (total p q) f + 4 * response μ p f ^ 2) / 2 := by
  let a := response μ p f
  have cd := total_cont hp hq
  have ei (y) : total p q y * (f y - a)^2 =
      total p q y * f y^2 - 2*a*(total p q y * f y) + a^2*total p q y := by ring
  change (∫ y, total p q y * (f y - a)^2 ∂μ) / 2 = _
  simp_rw [ei]
  have hl := cd.mul (hf.pow 2)
  have hk := (cd.mul hf).const_mul (2*a)
  erw [integral_add (intC (hl.sub hk)) (intC (continuous_const.mul cd)),
    integral_sub (intC hl) (intC hk), integral_const_mul, integral_const_mul,
    total_mean μ hp hq np nq]
  unfold a response
  simp only [Pi.mul_apply, Pi.pow_apply]
  ring

/-- The two factors are universal even for disjointly concentrated laws. -/
theorem sandwich (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    (pa : ∀ y, 0 < p y) (pb : ∀ y, 0 < q y)
    (np : (∫ y, p y ∂μ) = 1) (nq : (∫ y, q y ∂μ) = 1)
    (nr : (∫ y, r y ∂μ) = 0) :
    signal μ p q r ≤ 3 * cost μ p q r ∧ cost μ p q r ≤ signal μ p q r := by
  have cd := total_cont hp hq
  have cw : Continuous (fun y ↦ p y + q y) := hp.add hq
  have pw := fun y ↦ add_pos (pa y) (pb y)
  have cn := (hr.pow 2).div cw (fun y ↦ (pw y).ne')
  have pd := fun y ↦ (total_pos pa pb y).ne'
  constructor
  · let f := fun y ↦ r y / (p y + q y)
    let A := ∫ y, r y ^ 2 / (p y + q y) ∂μ
    have cf : Continuous f := hr.div cw (fun y ↦ (pw y).ne')
    have hrf : response μ r f = A := by
      unfold response A f
      simp only [← mul_div_assoc, sq]
    have he : response μ (total p q) f = 2 * response μ p f := by
      have eq (y) : total p q y * f y = 2 * (p y * f y) + r y := by
        unfold total f
        have hz := pw y
        field_simp
        ring
      unfold response
      simp_rw [eq]
      erw [integral_add (intC (continuous_const.mul (hp.mul cf))) (intC hr),
        integral_const_mul, nr, add_zero]
      rfl
    have hv : variance μ p q f ≤ 3 * A / 2 := by
      rw [variance_expand μ hp hq cf np nq, he]
      have hu : (∫ y, total p q y * f y ^ 2 ∂μ) ≤
          ∫ y, 3 * (r y ^ 2 / (p y + q y)) ∂μ := by
        refine integral_mono (intC (cd.mul (cf.pow 2))) (intC (continuous_const.mul cn)) ?_
        intro y
        change total p q y * f y ^ 2 ≤ 3 * (r y ^ 2 / (p y + q y))
        have hz := pw y
        have ht : total p q y ≤ 3 * (p y + q y) := by unfold total; linarith only [pb y]
        refine (mul_le_mul_of_nonneg_right ht (sq_nonneg (f y))).trans_eq ?_
        unfold f
        field_simp
      rw [integral_const_mul] at hu
      unfold A
      linarith only [hu]
    have ha := (force_bound μ hp hq hr cf pa pb nr np).trans
      (mul_le_mul_of_nonneg_left hv (cost_nonneg μ pa pb r))
    rw [hrf] at ha
    change 2 * A ≤ _
    by_cases hz : 0 < A
    · exact le_of_mul_le_mul_left (by linarith only [ha]) hz
    linarith only [le_of_not_gt hz, cost_nonneg μ pa pb r]
  have he := optimum μ hp hq hr pa pb 0
  simp only [zero_mul, sub_zero] at he
  have hz : 0 ≤ ∫ y, p y ^ 2 / total p q y ∂μ :=
    integral_nonneg fun y ↦ div_nonneg (sq_nonneg _) (total_pos pa pb y).le
  have hc : cost μ p q r ≤ 2 * (∫ y, r y ^ 2 / total p q y ∂μ) := by
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  refine hc.trans (mul_le_mul_of_nonneg_left
    (integral_mono (intC ((hr.pow 2).div cd pd)) (intC cn) ?_) (by norm_num))
  intro y
  exact div_le_div_of_nonneg_left (sq_nonneg _) (pw y) (by
    change p y + q y ≤ total p q y
    unfold total
    linarith only [pa y])

/-- Exact signed pairing after projection, including any modes of the
scalar that the selected force direction does not see. -/
theorem force_pairing (hp : Continuous p) (hr : Continuous r)
    (hf : Continuous f) (pa : ∀ y, 0 < p y) (pb : ∀ y, 0 < q y)
    (nr : (∫ y, r y ∂μ) = 0) (np : (∫ y, p y ∂μ) = 1) :
    (∫ y, total p q y * potential μ p q r y * (f y - response μ p f) ∂μ) =
      response μ r f := by
  simp_rw [weighted_potential μ pa pb r]
  exact response_sub μ hp hr hf nr np _

/-- The loss on passing from a physical force to an arbitrary force
is exactly a nonnegative square, for either sign of the scalar. -/
theorem force_loss (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    (hf : Continuous f) (pa : ∀ y, 0 < p y) (pb : ∀ y, 0 < q y)
    (nr : (∫ y, r y ∂μ) = 0) (np : (∫ y, p y ∂μ) = 1) (t : ℝ) :
    (∫ y, total p q y * (f y - response μ p f - t * potential μ p q r y)^2 ∂μ) =
      2 * variance μ p q f - 2*t*response μ r f + t^2*cost μ p q r/2 := by
  let d := total p q
  let g := potential μ p q r
  let k := fun y ↦ f y - response μ p f
  have cd : Continuous d := total_cont hp hq
  have cg : Continuous g := potential_cont μ hp hq hr pa pb
  have ck : Continuous k := hf.sub continuous_const
  have eq (y) : d y * (k y - t*g y)^2 =
      d y * k y ^ 2 - 2*t*(d y*g y*k y) + t^2*(d y*g y^2) := by ring
  change (∫ y, d y * (k y - t*g y)^2 ∂μ) =
    2 * ((∫ y, d y * k y ^ 2 ∂μ) / 2) - 2*t*response μ r f +
      t^2 * (2 * (∫ y, d y * g y^2 ∂μ)) / 2
  have hx : (∫ y, d y*g y*k y ∂μ) = response μ r f := force_pairing μ hp hr hf pa pb nr np
  have ca := cd.mul (ck.pow 2)
  have cb := ((cd.mul cg).mul ck).const_mul (2*t)
  simp_rw [eq]
  erw [integral_add (intC (ca.sub cb)) (intC (continuous_const.mul (cd.mul (cg.pow 2)))),
    integral_sub (intC ca) (intC cb), integral_const_mul, integral_const_mul, hx]
  simp only [Pi.mul_apply, Pi.pow_apply]
  ring

/-- No smaller nonnegative constant works for every continuous force.
This sharpness assertion does not vary a Wilson trial. -/
theorem least (hp : Continuous p) (hq : Continuous q) (hr : Continuous r)
    (pa : ∀ y, 0 < p y) (pb : ∀ y, 0 < q y)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ u : Y → ℝ, Continuous u → response μ r u ^ 2 ≤ B * variance μ p q u) :
    cost μ p q r ≤ B := by
  let g := potential μ p q r
  have h₁ := h g (potential_cont μ hp hq hr pa pb)
  have h₂ : 2 * response μ r g = cost μ p q r := potential_response μ hp hq hr pa pb
  have h₃ : 4 * variance μ p q g = cost μ p q r := by
    have hz : response μ p g = 0 := centered μ hp hq hr pa pb
    unfold variance
    simp only [hz, sub_zero]
    change 4 * ((∫ y, total p q y * g y ^ 2 ∂μ) / 2) =
      2 * ∫ y, total p q y * g y ^ 2 ∂μ
    ring
  by_cases hz : 0 < cost μ p q r
  · apply le_of_mul_le_mul_left _ hz
    rw [← h₂] at h₃
    rw [← h₂]
    linarith only [h₁, congrArg (fun x : ℝ ↦ B*x) h₃]
  exact (le_of_not_gt hz).trans hb

end
end Aperanton.OptimizedPairCorrectionAtTheWilsonWall4D
