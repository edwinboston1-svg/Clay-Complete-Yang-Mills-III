import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Aperanton.WilsonGridPressure4D
open Finset

/-- Cancellation of the common cell determinant in a normalized density. -/
theorem grid_density (logG num den a b e m v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : m ≤ e)
    (hn : num ≤ logG - b*e + a*(v+b*e))
    (hd : logG - b*m - a*(v+b*m) ≤ den) :
    num - den ≤ -b*(e-m) + 2*a*(v+b*e) := by
  linarith [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hm)]

theorem pressure_absorb (logp b e m v a r : ℝ)
    (hb : 0 ≤ b) (he : 0 ≤ e) (hr : 2*a ≤ r)
    (h : logp ≤ -b*(e-m) + 2*a*(v+b*e)) :
    logp + b*((1-r)*e-m) ≤ 2*a*v := by
  linarith [mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg hb he)]

theorem growth_radius : (13:ℝ)/50*(1+12/47) < 1/3 := by norm_num

theorem cell_exponent : (5:ℝ) + 5/2 - 24/2 + 4 = -1/2 := by norm_num

theorem slab_exponent : (13:ℝ)/50-1/25 = 11/50 ∧
    (1:ℝ)-3*(13/50)=11/50 := by norm_num

theorem strip_exponent : (253:ℝ)/1000-2*(247/1000)-(7/1000)*(15/8) <
    -253/1000 ∧ (253:ℝ)/1000-1/2-1/48 < -253/1000 := by norm_num

theorem site_exponent : (1:ℝ)+253/1000-1/2000 = 501/400 := by norm_num

/-- Absorbing the quadratic error in the small gauge chart. -/
theorem gauge_absorb (u c w : ℝ) (hu : 0 ≤ u) (hc : c*u ≤ 1/2)
    (h : u ≤ c*(w+u^2)) : u ≤ 2*c*w := by
  linarith [mul_nonneg (sub_nonneg.mpr hc) hu]

/-- The loss of the linear Dirichlet replacement is controlled by the
nonlinear minimizing gap and two approximation errors. -/
theorem linear_replacement (energy minimum linear trial orth err : ℝ)
    (h1 : linear ≤ energy+err) (h2 : minimum ≤ trial+err)
    (h3 : orth = linear-trial) : orth ≤ energy-minimum+2*err := by
  linarith

theorem shrinking_boxes (u : ℕ → ℝ) (r a e : ℝ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (he : 0 ≤ e)
    (h0 : u 0 ≤ a) (step : ∀ j, u (j+1) ≤ r/2*u j + a/2*r^(j+1) + e)
    (j : ℕ) : u j ≤ a*r^j + 2*e := by
  induction j with
  | zero => simp only [pow_zero, mul_one]; linarith
  | succ j ih =>
    have hh := step j
    rw [pow_succ] at hh ⊢
    linarith [mul_le_mul_of_nonneg_left ih hr, mul_nonneg (sub_nonneg.mpr hr1) he]

/-- Pointwise conversion of the running log deficit outside recoveries. -/
theorem recovery_bound (z k d l : ℝ) (hz : 0 ≤ z) (hk : 0 ≤ k)
    (hl : -z ≤ l) (h : d ≤ k ∨ d ≤ 2*l) : d ≤ 2*l+k+2*z := by
  rcases h with h|h <;> linarith

/-- The two terms of the deterministic half-threshold rule. -/
theorem deterministic_deletion (x p g : ℝ) (hx : 0 ≤ x)
    (hp : 0 ≤ p) (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    (if 1/2 ≤ g then x else p) ≤ 2*(p*(1-g)+x*g) := by
  split
  · rename_i h
    linarith [mul_nonneg hp (sub_nonneg.mpr hg1), mul_nonneg hx (sub_nonneg.mpr h)]
  · rename_i h
    linarith [mul_nonneg hx hg, mul_nonneg hp (sub_nonneg.mpr (le_of_not_ge h))]

/-- Specifying a common conditional density on a fixed layer.
The truncated likelihood is integrated only after prior averaging. -/
theorem clipped_split {ι : Type*} (s : Finset ι) (p r a g : ι → ℝ) (B : ℝ)
    (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, 0 ≤ a i)
    (hg : ∀ i, 0 ≤ g i) (hg1 : ∀ i, g i ≤ 1) :
    (∑ i ∈ s, p i*a i*min B (r i)) ≤
      (∑ i ∈ s, p i*a i*g i*r i) + B * (∑ i ∈ s, p i*a i*(1-g i)) := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro i _
  have h := mul_nonneg (hp i) (ha i)
  linarith [mul_le_mul_of_nonneg_left (min_le_right B (r i)) (mul_nonneg h (hg i)),
    mul_le_mul_of_nonneg_left (min_le_left B (r i)) (mul_nonneg h (sub_nonneg.mpr (hg1 i)))]

/-- The exact real part of a conjugated unit-link pairing reduces to a
constant quadratic part and one signed current. -/
theorem frame_gap (q old grad mix err : ℝ) (he : err ≤ 1/4)
    (h : q-old = grad+mix) (hm : -err*grad ≤ mix) (hg : 0 ≤ grad) :
    3/4*grad ≤ q-old := by
  linarith [mul_nonneg (sub_nonneg.mpr he) hg]


/-- Residual of the six-staple energy estimate after the edge and row bounds. -/
theorem retained_star_floor (energy shell central Z r : ℝ)
    (hZ : 0 ≤ Z) (hE : central + shell ≤ energy)
    (hc : 12-2*r ≤ central)
    (hs : 24*(2*(19/12)-5/4-19/12*(437/465)) - 12/45 - 6/25
      - 2*(19/12)*(152/465)*r^2 + (19/12*(152/465)/2-1/6)*Z ≤ shell) :
    1089/50-2*r-26/25*r^2 ≤ energy := by
  linarith [sq_nonneg r]

/-- Scheduled lower bound at the radius 1/10, given a bound on pi. -/
theorem retained_exponent (p : ℝ) (hp : 0 < p) (hle : p ≤ 3141593/1000000) :
    40048/10000 < (1089/50-2/10-26/2500-1/100)*11/(6*p^2) := by
  rw [lt_div_iff₀ (by positivity : 0 < 6*p^2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 3141593/1000000+p by positivity)]

/-- Multiplication of conditional failure bounds at disjoint free patches. -/
theorem retained_failure (mass : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (h0 : mass 0 ≤ 1) (hs : ∀ j, mass (j+1) ≤ mass j * q)
    (n : ℕ) : mass n ≤ q^n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [pow_succ]
    exact (hs n).trans (mul_le_mul_of_nonneg_right ih hq)

/-- Retaining both normalized endpoints of the partition quotient. -/
theorem retained_partition (pt po z error : ℝ) (he : error ≤ 1) (hz : 0 ≤ z)
    (ht : 1-error ≤ pt) (ht1 : pt ≤ 1) (ho : 1-error ≤ po)
    (ho1 : po ≤ 1) (hop : 0 < po) :
    (1-error)*z ≤ z*pt/po ∧ (1-error)*(z*pt/po) ≤ z := by
  constructor
  · rw [le_div_iff₀ hop]
    have h := mul_le_mul_of_nonneg_left ho1 hz
    linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr he), mul_le_mul_of_nonneg_left ht hz]
  · rw [← mul_div_assoc, div_le_iff₀ hop]
    linarith [mul_le_mul_of_nonneg_left ht1 (mul_nonneg (sub_nonneg.mpr he) hz),
      mul_le_mul_of_nonneg_left ho hz]

end Aperanton.WilsonGridPressure4D

#print axioms Aperanton.WilsonGridPressure4D.grid_density
#print axioms Aperanton.WilsonGridPressure4D.pressure_absorb
#print axioms Aperanton.WilsonGridPressure4D.growth_radius
#print axioms Aperanton.WilsonGridPressure4D.cell_exponent
#print axioms Aperanton.WilsonGridPressure4D.slab_exponent
#print axioms Aperanton.WilsonGridPressure4D.strip_exponent
#print axioms Aperanton.WilsonGridPressure4D.site_exponent
#print axioms Aperanton.WilsonGridPressure4D.gauge_absorb
#print axioms Aperanton.WilsonGridPressure4D.linear_replacement
#print axioms Aperanton.WilsonGridPressure4D.shrinking_boxes
#print axioms Aperanton.WilsonGridPressure4D.recovery_bound
#print axioms Aperanton.WilsonGridPressure4D.deterministic_deletion
#print axioms Aperanton.WilsonGridPressure4D.clipped_split
#print axioms Aperanton.WilsonGridPressure4D.frame_gap
#print axioms Aperanton.WilsonGridPressure4D.retained_star_floor
#print axioms Aperanton.WilsonGridPressure4D.retained_exponent
#print axioms Aperanton.WilsonGridPressure4D.retained_failure
#print axioms Aperanton.WilsonGridPressure4D.retained_partition
