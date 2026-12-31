import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace Aperanton.WilsonFreeInterior4D
open Finset

theorem inner_rank (l : ℕ) (hl : 1 ≤ l) :
    4*l*(l-1)^3 - (l-1)^4 = (3*l+1)*(l-1)^3 := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hl
  rw [ha, Nat.add_sub_cancel_left]
  apply Nat.sub_eq_of_eq_add
  ring

theorem fill_split (eps v x y m b t : ℝ) (ht : t = (1-eps)*(x+y)-m)
    (hg : (1-v)*m ≤ (1-eps)*y + (1-v)*b) :
    (1-eps)*x ≤ v*(1-eps)*(x+y)+(1-v)*(t+b) := by
  subst t
  linarith

theorem clearance_power : (1:ℝ)/4 + 3/47 < 1/3 := by
  norm_num

theorem pressure_damping : (8:ℝ)^4 * (2 * (2:ℝ)^(-60:ℤ) / (1 + (2:ℝ)^(-60:ℤ))) <
    (2:ℝ)^(-47:ℤ) := by norm_num

/-- The one-shell estimate after Cauchy in position. -/
theorem strip_scale (r a m : ℝ) (hr : 0 < r) :
    (1/r^3) * a * (r^2 * (r*m)) = a*m := by
  field_simp

theorem interior_absorb (M : ℕ → ℝ) (c s : ℝ)
    (step : ∀ i, M i ≤ c*s + M (i+1)/2) (n : ℕ) :
    M 0 - 2*c*s ≤ (M n - 2*c*s) / (2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine le_trans ih ?_
    rw [pow_succ, mul_comm ((2:ℝ)^n) 2, ← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [step n]

theorem contact_weight (beta f m : ℝ) (h : beta ≠ 0) :
    8 * (3 * (f/(2*beta))) - 8 * (3 * (m/(2*beta))) =
       12*(f-m)/beta := by
  field_simp
  ring

theorem radial_distance (s d : ℝ) (hd : d^2 = 2 - 2*|s|) (hm : |s| ≤ 1) :
    d^2 ≤ 2*(1-s^2) := by
  have hh := mul_le_mul_of_nonneg_left hm (abs_nonneg s)
  rw [← sq, sq_abs] at hh
  linarith

theorem forced_low_face (d f g : ℝ)
    (hf : f ≤ 35*d) (hg : g ≤ f + 4*147*(3/2)*d)
    (hd : d = 1/1024) : g < 1 := by linarith

theorem cap_cost (t B x : ℝ) (hx : 0 ≤ x) (hB : 0 ≤ B) (ht : B ≤ t) :
    B * min t x ≤ t * min B x := by
  rcases le_total B x with h | h
  · rw [min_eq_left h, mul_comm t B]
    exact mul_le_mul_of_nonneg_left (min_le_left t x) hB
  · rw [min_eq_right h, min_eq_right (h.trans ht)]
    exact mul_le_mul_of_nonneg_right ht hx

theorem rounded_ratio (u v a b d : ℝ) (hv : 0 ≤ v)
    (ha : 0 < a - d) (hb : a - d ≤ b) (hu : u ≤ v) :
    u / b ≤ v / (a - d) := by
  apply (div_le_iff₀ (ha.trans_le hb)).mpr
  have h := mul_le_mul_of_nonneg_left hb (div_nonneg hv ha.le)
  rw [div_mul_cancel₀ _ ha.ne'] at h
  exact hu.trans h

theorem deleted_expectation {ι : Type*} (s : Finset ι) (p x g : ι → ℝ) (m : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i) (hg : ∀ i, g i ≤ 1)
    (hm : ∀ i, x i ≤ m) :
    (∑ i ∈ s, p i*x i) - (∑ i ∈ s, p i*g i*x i) ≤ m * (∑ i ∈ s, p i*(1-g i)) := by
  rw [← sum_sub_distrib, mul_sum]
  refine sum_le_sum ?_
  intro i _
  have hz := mul_nonneg (hp i) (hx i)
  linarith [mul_nonneg (mul_nonneg (hp i) (sub_nonneg.mpr (hg i))) (sub_nonneg.mpr (hm i))]

theorem optimizer_price (t r c d phi x : ℝ)
    (ht : t = 1 + phi - c) (hc : -d ≤ c) (hp : phi ≤ x)
    (hr : r ≤ t) : r ≤ 1 + x + d := by linarith

/-- Sum of squared speeds for a constant time-link perturbation in the crossing chart. -/
theorem crossing_count (d : ℕ) :
    7 * (∑ j ∈ Finset.range d, (8:ℝ)^(j+1)) = 8 * ((8:ℝ)^d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- The normalized bound from testing a Hessian against the crossing velocity. -/
theorem crossing_curvature (m beta a c : ℝ) (hm : 0 < m) (hb : 0 < beta)
    (htest : c * beta * m ≤ 2*a + (2/3)*m) :
    c ≤ 2*a/(beta*m) + 2/(3*beta) := by
  calc
    c ≤ (2*a + (2/3)*m) / (beta*m) := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [← mul_assoc]
      exact htest
    _ = _ := by field_simp

/-- Algebra for the signed raw response, with a single preceding tangent slope.
The affine term of the site increment has zero ordinary conditional mean. -/
theorem signed_tangent {ι : Type*} (s : Finset ι) (p f l t : ι → ℝ)
    (z slope lam w : ℝ) (hf : ∑ i ∈ s, p i * f i = 0) :
    (∑ i ∈ s, p i * (t i - z)) =
      lam * slope * w * (∑ i ∈ s, p i * (-l i)) +
      ∑ i ∈ s, p i * (t i - z - slope * lam * (f i - w*l i)) := by
  calc
    _ = (∑ i ∈ s, p i * (t i - z)) - slope * lam * (∑ i ∈ s, p i * f i) := by rw [hf]; ring
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Bayes factors in (227), including both belt survival probabilities. -/
theorem retained_bit (p b l h g q : ℝ) (hb : 0 < b)
    (hg : 0 < g) (hjoint : p * g * q = h * l) :
    p * (q / b) = (h / g) * (l / b) := by
  field_simp
  nlinarith [hjoint]

end Aperanton.WilsonFreeInterior4D

#print axioms Aperanton.WilsonFreeInterior4D.inner_rank
#print axioms Aperanton.WilsonFreeInterior4D.fill_split
#print axioms Aperanton.WilsonFreeInterior4D.clearance_power
#print axioms Aperanton.WilsonFreeInterior4D.pressure_damping
#print axioms Aperanton.WilsonFreeInterior4D.strip_scale
#print axioms Aperanton.WilsonFreeInterior4D.interior_absorb
#print axioms Aperanton.WilsonFreeInterior4D.contact_weight
#print axioms Aperanton.WilsonFreeInterior4D.radial_distance
#print axioms Aperanton.WilsonFreeInterior4D.forced_low_face
#print axioms Aperanton.WilsonFreeInterior4D.cap_cost
#print axioms Aperanton.WilsonFreeInterior4D.rounded_ratio
#print axioms Aperanton.WilsonFreeInterior4D.deleted_expectation
#print axioms Aperanton.WilsonFreeInterior4D.optimizer_price
#print axioms Aperanton.WilsonFreeInterior4D.crossing_count
#print axioms Aperanton.WilsonFreeInterior4D.crossing_curvature
#print axioms Aperanton.WilsonFreeInterior4D.signed_tangent
#print axioms Aperanton.WilsonFreeInterior4D.retained_bit
