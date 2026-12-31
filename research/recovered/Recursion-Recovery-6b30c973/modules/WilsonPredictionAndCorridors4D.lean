import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace Aperanton.WilsonPredictionAndCorridors4D
open Finset

/-- Opposite full sources in one ordinary tree. -/
theorem opposite_costs (m l r a b : ℝ) (hl : m + l ≤ a) (hr : -m + r ≤ a)
    (hn : 0 ≤ l) (hp : 0 ≤ r) (hab : a ≤ b) :
    |m| ≤ b ∧ l + r ≤ 2*b := by
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · linarith

/-- Exact coefficients of the two Hölder interpolations. -/
theorem two_rates (h g l u c t d eta lam : ℝ)
    (hl : 0 < lam + u) (hd : 0 < d + eta) :
    u/(lam+u) * (lam*l) + lam/(lam+u) * (-u*l + c*((h+g)/2)) =
      lam*c/(2*(lam+u)) * (h+g) ∧
    eta/(d+eta)*(t*l - d*h) + d/(d+eta)*(eta*h) =
      (t*eta/(d+eta))*l := by
  constructor <;> field_simp <;> ring

/-- A restricted expectation deletes at most the range times the lost mass. -/
theorem restricted_mean {ι : Type*} (s : Finset ι) (p g v : ι → ℝ) (B t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hg : ∀ i, g i ≤ 1) (hv : ∀ i, v i ≤ B)
    (hm : t ≤ ∑ i ∈ s, p i * v i) :
    t - B * (∑ i ∈ s, p i * (1-g i)) ≤ ∑ i ∈ s, p i * g i * v i := by
  rw [mul_sum]
  refine le_trans (sub_le_sub hm (le_refl _)) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum ?_
  intro i _
  linarith [mul_nonneg (mul_nonneg (hp i) (sub_nonneg.mpr (hg i))) (sub_nonneg.mpr (hv i))]

/-- Exact projection price at a fresh block with its actual preceding slope. -/
theorem fresh_cost {ι : Type*} (s : Finset ι) (p f l y : ι → ℝ)
    (lam slope w base : ℝ) (hf : ∑ i ∈ s, p i * f i = 0) :
    (∑ i ∈ s, p i * (y i - base)) =
      lam * slope * w * (∑ i ∈ s, p i * (-l i)) +
      ∑ i ∈ s, p i * (y i - base - slope * (lam*(f i - w*l i))) := by
  have h := congrArg (fun x : ℝ => slope * lam * x) hf
  simp only [mul_sum, mul_zero] at h
  calc
    _ = (∑ i ∈ s, slope * lam * (p i * f i)) +
        (lam * slope * w * (∑ i ∈ s, p i * (-l i)) +
        ∑ i ∈ s, p i * (y i - base - slope * (lam*(f i - w*l i)))) := by
          rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          ring
    _ = _ := by rw [h, zero_add]

/-- A nonnegative extra price for the normalized comparison density.
    The tangent remainder is supplied separately. -/
theorem normalized_ratio {ι : Type*} (s : Finset ι) (p r b : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 < r i) (hb : ∀ i, 0 ≤ b i)
    (hn : ∑ i ∈ s, p i * r i = ∑ i ∈ s, p i) (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ ∑ i ∈ s, p i * (b i - a * Real.log (r i)) := by
  have hz : ∑ i ∈ s, a * (p i * r i - p i) = 0 := by
    rw [← mul_sum, sum_sub_distrib, hn, sub_self, mul_zero]
  conv_rhs =>
    rw [← add_zero (∑ i ∈ s, p i * (b i - a * Real.log (r i))), ← hz,
      ← sum_add_distrib]
  refine sum_nonneg ?_
  intro i _
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hr i))
    (mul_nonneg (hp i) ha)
  linarith [mul_nonneg (hp i) (hb i)]

/-- A cap-scaling identity for the initial deterministic shift. -/
theorem shifted_price (L v D : ℝ) (hD : 0 < D) :
    min L (v/D) = min (D*L) v / D := by
  apply (eq_div_iff hD.ne').mpr
  rw [min_mul_of_nonneg _ _ hD.le, div_mul_cancel₀ _ hD.ne', mul_comm L D]

/-- The width of the smaller unresolved annulus with floors. -/
theorem smaller_collar (r R : ℕ) (h : 3*r ≤ R) (hp : 1 ≤ r) :
    2*r + 1 < R+1 := by omega

/-- Every visited discount ball can save at most its diameter. -/
theorem corridor_count (d m k L : ℕ) (h : L ≤ k + 2*d*m)
    (hL : 2*k ≤ L) : L ≤ 4*d*m := by
  nlinarith

theorem chord_margin (f g r err : ℝ) (hfg : f ≤ g + 4*err)
    (hg : g < r - 4*err) : f < r := by linarith


/-- Normalized price per cap is nonincreasing in the cap. -/
theorem overlap_cost (x t B : ℝ) (hx : 0 ≤ x) (hB : 0 < B) (ht : B ≤ t) :
    B * min x t ≤ t * min x B := by
  rcases le_total x B with h|h
  · rw [min_eq_left h, min_eq_left (h.trans ht)]
    exact mul_le_mul_of_nonneg_right ht hx
  · rw [min_eq_right h, mul_comm t B]
    exact mul_le_mul_of_nonneg_left (min_le_right x t) hB.le

/-- New hemisphere estimate with angular speed 41/10 times l*s. -/
theorem relative_chord (l s : ℝ) (hs : 0 ≤ s) (h : 18*l^2*s ≤ 1) :
    s + (4*(41/10)*l*s)^2/8 ≤ 3*s := by
  nlinarith [mul_le_mul_of_nonneg_right h hs]

/-- The two-child contribution to a structure sum in all-level exchange. -/
theorem exchange_child_price (a z : ℝ) (hz : 0 ≤ z) (h : 8*a*z ≤ 1) :
    2*z + a*(4*z)^2 ≤ 4*z := by
  nlinarith [mul_le_mul_of_nonneg_right h hz]

end Aperanton.WilsonPredictionAndCorridors4D

#print axioms Aperanton.WilsonPredictionAndCorridors4D.opposite_costs
#print axioms Aperanton.WilsonPredictionAndCorridors4D.two_rates
#print axioms Aperanton.WilsonPredictionAndCorridors4D.restricted_mean
#print axioms Aperanton.WilsonPredictionAndCorridors4D.fresh_cost
#print axioms Aperanton.WilsonPredictionAndCorridors4D.normalized_ratio
#print axioms Aperanton.WilsonPredictionAndCorridors4D.shifted_price
#print axioms Aperanton.WilsonPredictionAndCorridors4D.smaller_collar
#print axioms Aperanton.WilsonPredictionAndCorridors4D.corridor_count
#print axioms Aperanton.WilsonPredictionAndCorridors4D.chord_margin
#print axioms Aperanton.WilsonPredictionAndCorridors4D.overlap_cost
#print axioms Aperanton.WilsonPredictionAndCorridors4D.relative_chord
#print axioms Aperanton.WilsonPredictionAndCorridors4D.exchange_child_price
