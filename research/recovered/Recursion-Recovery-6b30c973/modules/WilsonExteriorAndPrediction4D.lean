import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option autoImplicit false
namespace Aperanton.WilsonExteriorAndPrediction4D
open Finset

noncomputable def thinning (L v : ℝ) := min 1 (L/v)

/-- From the directional inequalities for one maximizing mixture obtain
    a single event for all exteriors. Mass and moment are not normalized here. -/
theorem common_exterior {α W : Type*} (s : Finset α) (p r : α → ℝ) (a : W → α → ℝ)
    (L B : ℝ) (hL : 0 < L) (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 < r x)
    (ha : ∀ w x, 0 ≤ a w x)
    (hmax : ∀ w, ∑ x ∈ s, p x * a w x * thinning L (r x) ≤
      ∑ x ∈ s, p x * min (r x) L)
    (hprice : ∑ x ∈ s, p x * min (r x) L ≤ B) :
    (∑ x ∈ s, (if L ≤ r x then p x else 0)) * L ≤ B ∧
    ∀ w, ∑ x ∈ s, (if r x < L then p x * a w x else 0) ≤ B := by
  constructor
  · rw [sum_mul]
    refine le_trans (sum_le_sum ?_) hprice
    intro x _
    by_cases h : L ≤ r x
    · rw [ite_eq_left h, min_eq_right h]
    · rw [ite_eq_right h, zero_mul]
      exact mul_nonneg (hp x) (le_min (hr x).le hL.le)
  · intro w
    refine le_trans (sum_le_sum ?_) (le_trans (hmax w) hprice)
    intro x _
    unfold thinning
    by_cases h : r x < L
    · rw [ite_eq_left h, min_eq_left ((one_le_div (hr x)).mpr h.le), mul_one]
    · rw [ite_eq_right h]
      exact mul_nonneg (mul_nonneg (hp x) (ha w x))
        (le_min zero_le_one (div_pos hL (hr x)).le)

/-- The unnormalized clipped tangent commutes with a deterministic exponential shift. -/
noncomputable def tangent (L z : ℝ) :=
  if Real.exp z ≤ L then Real.exp z else L * (1 + z - Real.log L)

theorem tangent_scale (L z b : ℝ) (hL : 0 < L) :
    Real.exp b * tangent L (z-b) = tangent (Real.exp b * L) z := by
  have h : Real.exp (z-b) ≤ L ↔ Real.exp z ≤ Real.exp b * L := by
    rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos b), mul_comm L]
  unfold tangent
  simp only [h]
  by_cases e : Real.exp z ≤ Real.exp b * L
  · rw [ite_eq_left e, ite_eq_left e, ← Real.exp_add]
    congr 1
    ring
  · rw [ite_eq_right e, ite_eq_right e, Real.log_mul (Real.exp_pos b).ne' hL.ne', Real.log_exp]
    ring

/-- Center both child contributions before the square. -/
theorem signed_children (p a i w b c : ℝ) :
    p * (w*(a-i)+b-(p*(w*(a-i)+b)+(1-p)*c))^2 +
      (1-p)*(c-(p*(w*(a-i)+b)+(1-p)*c))^2 =
      p*(1-p)*(w*(a-i)+b-c)^2 := by
  ring

/-- The noisy projection has the Jensen correction with negative sign. -/
theorem word_fee (m l z w : ℝ) :
    m-w*z = (m-w*l)-w*(z-l) := by
  ring

theorem signed_price {α : Type*} (s : Finset α) (p d : α → ℝ)
    (F : ℝ → ℝ) (z t k : ℝ) (h : ∑ x ∈ s, p x = 1)
    (hk : ∑ x ∈ s, p x * d x = k) :
    (∑ x ∈ s, p x * F (z+d x)) - F z =
      t*k + ∑ x ∈ s, p x * (F (z+d x)-F z-t*d x) := by
  have h1 : (∑ x ∈ s, p x * F z) = F z := by rw [← sum_mul, h, one_mul]
  have h2 : (∑ x ∈ s, p x * (t*d x)) = t*k := by
    have he (x : α) : p x * (t*d x) = t*(p x*d x) := by ring
    simp_rw [he]
    rw [← mul_sum, hk]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, sum_sub_distrib, h1, h2]
  ring

/-- The bad set in a change of sampling base is controlled by an actual test. -/
theorem likelihood_charge {α : Type*} (s : Finset α) (p q : α → ℝ)
    (h : ∀ x, 0 ≤ p x) (a : α → Prop) [DecidablePred a]
    (D : ℝ) (hd : 0 ≤ D) (hq : ∀ x, 0 ≤ q x) :
    (∑ x ∈ s, (if q x < D*p x then q x else 0)) ≤
    (∑ x ∈ s, (if a x then 0 else q x)) +
      D * ∑ x ∈ s, (if a x then p x else 0) := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro x _
  have hd' := mul_nonneg hd (h x)
  have hq' := hq x
  by_cases f : a x <;> by_cases g : q x < D*p x <;> simp only [f,g, ite_true, ite_false] <;> linarith

theorem spectral_floor (k : ℝ) (h : 1/343 ≤ k) :
    (1:ℝ)/(54*343^2) ≤ k^2/54 := by
  nlinarith

theorem filling_split (m X Y e u B : ℝ) (h : (1-u)*m ≤ (1-e)*Y+(1-u)*B) :
    (1-e)*X ≤ u*(1-e)*(X+Y)+(1-u)*((1-e)*(X+Y)-m+B) := by
  linarith

theorem relative_seam (l r : ℝ) (hr : 0 ≤ r) (hl : 400*l^2*r ≤ 1) :
    r + (4*16*l*r)^2/8 ≤ 3*r := by
  nlinarith [mul_le_mul_of_nonneg_right hl hr]

theorem projected_tail (S L g d : ℝ) (hs : 1 ≤ S)
    (hu : d ≤ S) (hl : 64*(S+1) ≤ L) (hg : L/2 ≤ g) :
    g/2 ≤ g-S-1-4*d-4-8*S := by
  linarith

theorem running_ceiling (β k b : ℝ) (n : ℕ) (h : k + n*b ≤ β) (hp : 0 ≤ k) :
    (n:ℝ)*b ≤ β := by
  linarith

end Aperanton.WilsonExteriorAndPrediction4D

#print axioms Aperanton.WilsonExteriorAndPrediction4D.common_exterior
#print axioms Aperanton.WilsonExteriorAndPrediction4D.tangent_scale
#print axioms Aperanton.WilsonExteriorAndPrediction4D.signed_children
#print axioms Aperanton.WilsonExteriorAndPrediction4D.word_fee
#print axioms Aperanton.WilsonExteriorAndPrediction4D.signed_price
#print axioms Aperanton.WilsonExteriorAndPrediction4D.likelihood_charge
#print axioms Aperanton.WilsonExteriorAndPrediction4D.spectral_floor
#print axioms Aperanton.WilsonExteriorAndPrediction4D.filling_split
#print axioms Aperanton.WilsonExteriorAndPrediction4D.relative_seam
#print axioms Aperanton.WilsonExteriorAndPrediction4D.projected_tail
#print axioms Aperanton.WilsonExteriorAndPrediction4D.running_ceiling
