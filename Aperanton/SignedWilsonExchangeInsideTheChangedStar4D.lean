/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.JointSixFaceTiltOfTheWilsonOccupation4D
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Signed exchange inside a simultaneous change of six couplings

The primitive of the contact determinant has a small boundary term near
zero. Evaluate that boundary on both boxes before estimating. Each changed
law has a universal leading occupation 6 y t up to a deficit in [0,6].
The leading occupations cancel with both partition ratios still present.
-/

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Psychrotes Aperanton.LatticeStressSliceAndWard4D
open Aperanton.OccupiedWilsonStar4D Aperanton.OccupiedStrip4D Aperanton.WardExchange4D
open Aperanton.JointWilsonTilt4D Aperanton.DirectionalWilsonContact4D
open MeasureTheory Finset
open private cosh_four first_four from Aperanton.OccupiedWilsonStarAndItsSignedExchange4D

namespace Aperanton.ChangedStarExchange4D

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep
local notation "hχ" => continuous_charPlaq SU2Group su2FundRep

variable {N M : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)] {t y : ℝ}

def moved (y : ℝ) (p : ℕ → ℝ) (a : ℕ) := (y ^ 2) ^ a * p a

/-- The endpoint term, including the outside factor y². -/
def boundary (k : ℕ) (y : ℝ) (p q : ℕ → ℝ) :=
  y ^ 2 * exchange k (moved y p) (moved y q)

theorem primitive (k : ℕ) (y : ℝ) (p q : ℕ → ℝ) :
    boundary k y p q = ∫ z in (0 : ℝ)..y ^ 2, det k p q z := by
  have he (r : ℕ → ℝ) (z : ℝ) : poly k (moved y r) z = poly k r (y ^ 2 * z) := by
    unfold poly moved
    simp only [mul_pow]
    exact sum_congr rfl fun a _ ↦ by ring
  have hc (r : ℕ → ℝ) : contact (moved y r) = moved y (contact r) := by
    funext a
    unfold moved contact
    ring
  rw [boundary, contact_identity, hc, hc]
  simp_rw [he]
  change y ^ 2 * (∫ z in (0 : ℝ)..1, det k p q (y ^ 2 * z)) = _
  simpa only [smul_eq_mul, mul_zero, mul_one] using
    intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (det k p q) (y ^ 2)

theorem moved_one (p : ℕ → ℝ) : moved 1 p = p := by
  funext a
  simp [moved]

theorem boundary_one (k : ℕ) (p q : ℕ → ℝ) : boundary k 1 p q = exchange k p q := by
  simp [boundary, moved_one]

private lemma shrink (hy : 0 ≤ y) (hu : y ≤ 1) (x : ℝ) : |y * x| ≤ |x| := by
  rw [abs_mul, abs_of_nonneg hy]
  exact mul_le_of_le_one_left (abs_nonneg _) hu

theorem moved_totals (h : Sides N) (t : ℝ) (e : Link4D N) (y : ℝ) :
    deleted t e (fun x ↦ Real.cosh (y * x)) = ratio t e y ∧
    deleted t e (fun x ↦ y * x / 2 * Real.sinh (y * x)) = bias t e y := by
  let f (x : ℝ) := Real.exp (y * x)
  let g (x : ℝ) := Real.exp (y * x) * (y * x / 2)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  constructor
  · rw [show (fun x ↦ Real.cosh (y * x)) = (fun x ↦ 1/2 * (f x + f (-x))) by
          funext x; unfold f; rw [Real.cosh_eq, mul_neg]; ring, even_projection h.large t e hf]
    unfold deleted f ratio
    congr 1
    funext U
    rw [← Real.exp_add]
    congr 1
    ring
  · rw [show (fun x ↦ y * x / 2 * Real.sinh (y * x)) = (fun x ↦ 1/2 * (g x + g (-x))) by
          funext x; unfold g; rw [Real.sinh_eq, mul_neg]; ring, even_projection h.large t e hg]
    unfold deleted g bias
    congr 1
    funext U
    rw [← mul_assoc, ← Real.exp_add, show -(arg t e U) + y * arg t e U =
      (y - 1) * arg t e U by ring]

theorem ratio_le_one (h : Sides N) (t : ℝ) (e : Link4D N) (hy : 0 ≤ y) (hu : y ≤ 1) :
    ratio t e y ≤ 1 := by
  rw [← (moved_totals h t e y).1, ← mass_complete h.large t e]
  have ha := cont_arg t e
  refine ymExpect4D_mono SU2Group hχ t N
    ((Real.continuous_exp.comp ha.neg).mul (Real.continuous_cosh.comp (continuous_const.mul ha)))
    ((Real.continuous_exp.comp ha.neg).mul (Real.continuous_cosh.comp ha)) fun U ↦ ?_
  exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (shrink hy hu _)) (Real.exp_pos _).le

private lemma scaled_coeff (a : ℕ) (x y : ℝ) : coeff a (y*x) = (y^2)^a * coeff a x := by
  rw [coeff, coeff, mul_pow, pow_mul y, mul_div_assoc]

theorem moved_tails (h : Sides N) (ht : 0 ≤ t) (hy : 0 ≤ y) (hu : y ≤ 1)
    (e : Link4D N) (k : ℕ) :
    0 ≤ ratio t e y - mass k (moved y (occupied t e)) ∧
    16 ^ k * (ratio t e y - mass k (moved y (occupied t e))) ≤ Real.exp (36*t) ∧
    0 ≤ bias t e y - first k (moved y (occupied t e)) ∧
    16 ^ k * (bias t e y - first k (moved y (occupied t e))) ≤ 24*t * Real.exp (36*t) := by
  have hm := deleted_tail h.large ht e k (fun a ↦ (y ^ 2) ^ a) (fun _ ↦ by positivity)
    (g := fun x ↦ Real.cosh (y*x)) (by fun_prop) (fun x ↦ by
      have hc : HasSum (fun a ↦ coeff a (y*x)) (Real.cosh (y*x)) := Real.hasSum_cosh _
      simpa only [scaled_coeff] using hc)
    (C := Real.exp (36*t)) (fun x hx ↦ by
      rw [mul_left_comm y]
      exact (cosh_four ((shrink hy hu x).trans hx)).trans
        (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (shrink hy hu x)) (Real.exp_pos _).le))
  have hb := deleted_tail h.large ht e k (fun a ↦ (a : ℝ) * (y ^ 2) ^ a)
    (fun _ ↦ by positivity) (g := fun x ↦ y*x/2 * Real.sinh (y*x)) (by fun_prop)
    (fun x ↦ by simpa only [scaled_coeff, mul_assoc] using sum_first (y*x))
    (C := 24*t * Real.exp (36*t)) (fun x hx ↦ by
      rw [mul_left_comm y]
      exact (first_four ((shrink hy hu x).trans hx)).trans
        (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (shrink hy hu x)) (by positivity)))
  rw [(moved_totals h t e y).1] at hm
  rw [(moved_totals h t e y).2] at hb
  exact ⟨hm.1, hm.2, by simpa only [first, moved, mul_assoc] using hb⟩

private lemma rectangle (h : Sides N) (hf : Sides M) (ht : 0 ≤ t) (hy : 0 ≤ y) (hu : y ≤ 1)
    (e : Link4D N) (f : Link4D M) (k : ℕ) :
    0 ≤ bias t e y * ratio t f y -
        first k (moved y (occupied t e)) * mass k (moved y (occupied t f)) ∧
    bias t e y * ratio t f y -
        first k (moved y (occupied t e)) * mass k (moved y (occupied t f)) ≤
        30*t * (Real.exp (36*t) / 16 ^ k) := by
  obtain ⟨-, -, h₁, h₂⟩ := moved_tails h ht hy hu e k
  obtain ⟨h₃, h₄, -⟩ := moved_tails hf ht hy hu f k
  have hn : 0 ≤ first k (moved y (occupied t e)) :=
    sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
      (occupied_nn _ _ _))
  have hc : first k (moved y (occupied t e)) ≤ 6*t := by
    refine (sub_nonneg.mp h₁).trans ((bias_cap h ht hy e).trans ?_)
    calc
      _ ≤ 6 * y * t := mul_le_of_le_one_right (by positivity) (ratio_le_one h t e hy hu)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hu ht]
  have hz := ratio_pos t f y
  constructor
  · linarith only [mul_nonneg h₁ hz.le, mul_nonneg hn h₃]
  · have ha := mul_le_of_le_one_right (mul_nonneg (by positivity : 0 ≤ (16 : ℝ)^k) h₁)
      (ratio_le_one hf t f hy hu)
    have hb := mul_le_mul hc h₄ (mul_nonneg (by positivity) h₃) (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [h₂, ha, hb]

theorem signed_boundary (h : Sides N) (hf : Sides M) (ht : 0 ≤ t) (hy : 0 ≤ y) (hu : y ≤ 1)
    (μ : Fin 4) (k : ℕ) :
    let e : Link4D N := (0, μ)
    let f : Link4D M := (0, μ)
    |boundary k y (occupied t e) (occupied t f)| ≤
      y ^ 2 * (6 * (ratio t e y * ratio t f y) + 30*t * (Real.exp (36*t) / 16 ^ k)) := by
  intro e f
  have hp := ratio_pos t e y
  have hq := ratio_pos t f y
  have hc := mul_le_mul_of_nonneg_right (bias_cap h ht hy e) hq.le
  have hd := mul_le_mul_of_nonneg_right (bias_cap hf ht hy f) hp.le
  have ha := mul_le_mul_of_nonneg_right (bias_floor h ht hy μ) hq.le
  have hb := mul_le_mul_of_nonneg_right (bias_floor hf ht hy μ) hp.le
  obtain ⟨h₁, h₂⟩ := rectangle h hf ht hy hu e f k
  obtain ⟨h₃, h₄⟩ := rectangle hf h ht hy hu f e k
  change (6*y*t*ratio t e y - bias t e y) * ratio t f y ≤ 6*ratio t e y*ratio t f y at ha
  change (6*y*t*ratio t f y - bias t f y) * ratio t e y ≤ 6*ratio t f y*ratio t e y at hb
  rw [boundary, abs_mul, abs_of_nonneg (sq_nonneg y), exchange_eq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄, hc, hd, ha, hb]

/-! The exact positive kernel paired with the signed star contact.
Use the changed star at y=(1+z)/2 to majorize both finite polynomials.
The lower estimate is the tangent to the reciprocal at 12t+2. -/

open private product_integral from Aperanton.WardExchangeWithTheStarCouplingVaried4D

theorem envelope (h : Sides N) (ht : 0 ≤ t) (μ : Fin 4) (k : ℕ) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    poly k (occupied t ((0 : Site4D N), μ)) z ≤ Real.exp ((6*t-12) * (z-1)) := by
  let s := (1+z)/2
  have h0 : 0 < s := by unfold s; linarith only [hz.1]
  have h1 : s ≤ 1 := by unfold s; linarith only [hz.2]
  let e : Link4D N := (0, μ)
  have hle : poly k (occupied t e) z ≤ mass k (moved s (occupied t e)) := by
    refine sum_le_sum fun a _ ↦ ?_
    unfold moved
    rw [mul_comm ((s ^ 2) ^ a)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hz.1 (show z ≤ s^2 by unfold s; nlinarith [sq_nonneg (1-z)]) a)
      (occupied_nn _ _ _)
  refine hle.trans ((sub_nonneg.mp (moved_tails h ht h0.le h1 e k).1).trans
    ((ratio_bound h ht h0 h1 μ).trans ?_))
  have hlog : -Real.log s ≤ 1-z := by
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h0)
    rw [Real.log_inv] at hl
    have hu : s⁻¹ ≤ 2-z := by
      rw [inv_le_iff_one_le_mul₀ h0]
      unfold s
      nlinarith only [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
    linarith only [hu, hl]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow,
    Real.log_exp, Real.log_exp]
  push_cast
  unfold s at *
  linarith only [hlog]

theorem kernel_upper (h : Sides N) (hf : Sides M) (ht : 2 ≤ t) (μ : Fin 4) (k : ℕ) :
    kernel k (occupied t ((0 : Site4D N), μ)) (occupied t ((0 : Site4D M), μ)) ≤
      1 / (12*t-23) := by
  let p := occupied t ((0 : Site4D N), μ)
  let q := occupied t ((0 : Site4D M), μ)
  let c := 12*t-23
  have hp : 0 < c := by unfold c; linarith
  have ht0 : 0 ≤ t := by linarith
  let F := fun z : ℝ ↦ Real.exp (c * (z-1))
  have hc : Continuous F := by unfold F; fun_prop
  have hu : kernel k p q ≤ ∫ z in (0 : ℝ)..1, F z := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((((continuous_id'.pow 1).mul (cont_poly k p)).mul (cont_poly k q)).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) fun z hz ↦ ?_
    have hn (r : ℕ → ℝ) (hr : ∀ a, 0 ≤ r a) : 0 ≤ poly k r z :=
      sum_nonneg fun a _ ↦ mul_nonneg (hr a) (pow_nonneg hz.1 _)
    have he := mul_le_mul (envelope h ht0 μ k hz) (envelope hf ht0 μ k hz)
      (hn q (occupied_nn _ _)) (Real.exp_pos _).le
    rw [pow_one, mul_assoc]
    refine (mul_le_mul (show z ≤ Real.exp (z-1) by linarith only [Real.add_one_le_exp (z-1)])
      he (mul_nonneg (hn p (occupied_nn _ _)) (hn q (occupied_nn _ _)))
      (Real.exp_pos _).le).trans ?_
    unfold F c
    rw [← Real.exp_add, ← Real.exp_add]
    apply le_of_eq
    congr 1
    ring
  have hd (z : ℝ) : HasDerivAt (fun u ↦ F u / c) (F z) z := by
    have hd' := (((hasDerivAt_id' z).sub_const 1).const_mul c).exp.div_const c
    simpa only [mul_one, mul_div_cancel_right₀ _ hp.ne'] using hd'
  refine hu.trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) (hc.intervalIntegrable _ _)]
  have h1 : F 1 = 1 := by simp [F]
  rw [h1]
  exact sub_le_self _ (div_nonneg (Real.exp_pos _).le hp.le)

private lemma tangent_kernel (k : ℕ) {p q : ℕ → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (d : ℝ) :
    (2*d-2) * mass k p * mass k q - first k p * mass k q - mass k p * first k q ≤
      d^2 * kernel k p q := by
  rw [kernel, product_integral]
  unfold mass first
  rw [mul_sum (range k) p (2*d-2), sum_mul, sum_mul, sum_mul, ← sum_sub_distrib,
    ← sum_sub_distrib, mul_sum _ _ (d^2)]
  refine sum_le_sum fun a _ ↦ ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun b _ ↦ ?_
  push_cast
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (sq_nonneg (d - ((a : ℝ)+b+2))) (mul_nonneg (hp a) (hq b))]

private theorem size_bound (h : Sides N) (ht : 0 ≤ t) (e : Link4D N) (k : ℕ) :
    first k (occupied t e) ≤ 6*t := by
  have hz := (sub_nonneg.mp (moved_tails h ht zero_le_one le_rfl e k).2.2.1).trans
    (bias_cap h ht zero_le_one e)
  simpa only [moved_one, ratio_one, mul_one] using hz

/-- Both constants have the same leading coefficient at large t. -/
theorem kernel_lower (h : Sides N) (hf : Sides M) (ht : 0 ≤ t) (μ : Fin 4) (k : ℕ) :
    1 - 4 * (Real.exp (36*t) / 16^k) ≤ (12*t+2) *
      kernel k (occupied t ((0 : Site4D N), μ)) (occupied t ((0 : Site4D M), μ)) := by
  let e : Link4D N := (0, μ)
  let f : Link4D M := (0, μ)
  let p := occupied t e
  let q := occupied t f
  let E := Real.exp (36*t) / 16^k
  have hm : 0 ≤ mass k p := sum_nonneg fun a _ ↦ occupied_nn _ _ _
  have hn : 0 ≤ mass k q := sum_nonneg fun a _ ↦ occupied_nn _ _ _
  obtain ⟨hp, hp'⟩ := mass_tail h.large ht e k
  obtain ⟨hq, hq'⟩ := mass_tail hf.large ht f k
  have h₁ : 1 - mass k p ≤ E := (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hp')
  have h₂ : 1 - mass k q ≤ E := (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hq')
  have h₃ : 1 - 2*E ≤ mass k p * mass k q := by
    change 0 ≤ 1 - mass k p at hp
    change 0 ≤ 1 - mass k q at hq
    linarith only [h₁, h₂, mul_nonneg hp hq]
  have h₄ : first k p * mass k q ≤ 6*t*1 :=
    mul_le_mul (size_bound h ht e k) (sub_nonneg.mp hq) hn (by positivity)
  have h₅ : mass k p * first k q ≤ 1*(6*t) := by
    rw [mul_comm, mul_comm (1 : ℝ)]
    exact mul_le_mul (size_bound hf ht f k) (sub_nonneg.mp hp) hm (by positivity)
  have h₆ := tangent_kernel k (p := p) (q := q) (occupied_nn _ _) (occupied_nn _ _) (12*t+2)
  have h₇ := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ 2*(12*t+2)-2 by linarith only [ht])
  change 1-4*E ≤ (12*t+2) * kernel k p q
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 12*t+2)
  linarith only [h₄, h₅, h₆, h₇, show 0 ≤ E by unfold E; positivity]

end

end Aperanton.ChangedStarExchange4D
