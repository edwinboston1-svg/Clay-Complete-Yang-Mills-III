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
  apply (le_div_iff₀ (show 0 < beta*m by positivity)).mp
    (a := c) (b := 2*a + (2/3)*m) |>.mpr
  all_goals first | assumption | ring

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
theorem retained_bit (p b l h g q : ℝ) (hp : 0 < p) (hb : 0 < b)
    (hh : 0 < h) (hg : 0 < g) (hjoint : p * g * q = h * l) :
    p * (q / b) = (h / g) * (l / b) := by
  field_simp
  nlinarith [hjoint]
