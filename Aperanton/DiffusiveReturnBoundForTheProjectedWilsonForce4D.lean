import Aperanton.WeightedWilsonGramComparisonOnTheSameTrial4D
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# A diffusive return bound for the projected force

For the force in the separating layer comparison, take the two L²
projections onto even and odd radial layers and the third onto the belt.
This file proves the Hilbert space part of the estimate. Its locality
hypothesis says that the belt projection of the short reflected words
has not changed. No decay of correlations or spectral gap is assumed.

The average of a rotation, its inverse and two holding steps is exactly
a two-block Gibbs step on the range of the first projection. Compare
the reflected words with an exponential supersolution of the scalar
lazy walk. This replaces the projected norm by a return at times up to
distance squared divided by 64 log R, plus a polynomially small error.
-/

namespace Aperanton.DiffusiveReturnBoundForTheProjectedWilsonForce4D

set_option autoImplicit false
noncomputable section

open Real

def barrier (u d t k : ℝ) :=
  exp (u*(k-d) + t*u^2/2) + exp (u*(-k-d) + t*u^2/2)

theorem barrier_step (u d t k : ℝ) :
    (barrier u d t (k-1) + barrier u d t k +
      (barrier u d t k + barrier u d t (k+1))) / 4 ≤
      barrier u d (t+1) k := by
  have hs (x : ℝ) :
      (exp (x-u) + exp x + (exp x + exp (x+u))) / 4 ≤ exp (x+u^2/2) := by
    have hm : (1 + cosh u)/2 ≤ exp (u^2/2) := by
      linarith only [cosh_le_exp_half_sq u, one_le_exp (show 0 ≤ u^2/2 by positivity)]
    rw [cosh_eq] at hm
    rw [sub_eq_add_neg, exp_add, exp_add, exp_add]
    linarith only [mul_le_mul_of_nonneg_left hm (exp_pos x).le]
  unfold barrier
  have h₁ := hs (u*(k-d) + t*u^2/2)
  have h₂ := hs (u*(-k-d) + t*u^2/2)
  ring_nf at h₁ h₂ ⊢
  linarith only [h₁, h₂]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (U : E ≃ₗᵢ[ℝ] E) (B : Submodule ℝ E) [B.HasOrthogonalProjection]

def walk (f : E) := (1/4 : ℝ) • ((U⁻¹) f + f + (f + U f))

def view (f : E) (t : ℕ) (k : ℤ) := B.starProjection ((U^k) ((walk U)^[t] f))

theorem view_step (f : E) (t : ℕ) (k : ℤ) :
    view U B f (t+1) k = (1/4 : ℝ) •
      (view U B f t (k-1) + view U B f t k + (view U B f t k + view U B f t (k+1))) := by
  unfold view
  rw [Function.iterate_succ_apply', zpow_sub, zpow_add, zpow_one]
  unfold walk
  simp only [map_smul, map_add, LinearIsometryEquiv.coe_mul, Function.comp_apply]

theorem norm_step (a b c x : E) :
    ‖(1/4 : ℝ) • (a+b+(b+c))-x‖ ≤ (‖a-x‖+‖b-x‖+(‖b-x‖+‖c-x‖))/4 := by
  rw [show (1/4 : ℝ) • (a+b+(b+c))-x =
      (1/4 : ℝ) • (a-x+(b-x)+(b-x+(c-x))) by module, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  have h := norm_add_le_of_le (norm_add_le (a-x) (b-x)) (norm_add_le (b-x) (c-x))
  linarith only [h]

theorem propagation {f : E} {d : ℝ}
    (locality : ∀ k : ℤ, |(k : ℝ)| ≤ d → B.starProjection ((U^k) f) = B.starProjection f)
    {u : ℝ} (hl : 0 ≤ u) (t : ℕ) (k : ℤ) :
    ‖view U B f t k - B.starProjection f‖ ≤
      2*‖f‖ * barrier u d t k := by
  induction t generalizing k with
  | zero =>
    have hu : ‖view U B f 0 k‖ ≤ ‖f‖ := by
      have hh := B.norm_starProjection_apply_le ((U^k) f)
      rw [LinearIsometryEquiv.norm_map] at hh
      exact hh
    by_cases hk : |(k : ℝ)| ≤ d
    · rw [show view U B f 0 k = B.starProjection f from locality k hk, sub_self, norm_zero]
      unfold barrier
      positivity
    have hb : 1 ≤ barrier u d 0 k := by
      unfold barrier
      have ho := lt_abs.mp (lt_of_not_ge hk)
      rcases ho with h | h
      · have h1 := one_le_exp (mul_nonneg hl (sub_nonneg.mpr h.le))
        simp only [zero_mul, zero_div, add_zero]
        exact h1.trans (le_add_of_nonneg_right (exp_pos _).le)
      · have h1 := one_le_exp (mul_nonneg hl (sub_nonneg.mpr (by linarith : d ≤ -(k:ℝ))))
        simp only [zero_mul, zero_div, add_zero]
        exact h1.trans (le_add_of_nonneg_left (exp_pos _).le)
    have ha := (norm_sub_le (view U B f 0 k) (B.starProjection f)).trans
      (add_le_add hu (B.norm_starProjection_apply_le f))
    rw [Nat.cast_zero]
    exact ha.trans (by nlinarith only [mul_le_mul_of_nonneg_left hb (norm_nonneg f)])
  | succ t ih =>
    rw [view_step, Nat.cast_succ]
    refine (norm_step _ _ _ _).trans ?_
    have h₁ := ih (k-1)
    have h₂ := ih k
    have h₃ := ih (k+1)
    rw [Int.cast_sub, Int.cast_one] at h₁
    rw [Int.cast_add, Int.cast_one] at h₃
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left
      (barrier_step u d t k) (show 0 ≤ 2 * ‖f‖ by positivity)]

theorem projected_return {f : E} {d : ℝ} (hd : 0 ≤ d)
    (locality : ∀ k : ℤ, |(k : ℝ)| ≤ d → B.starProjection ((U^k) f) = B.starProjection f)
    {t : ℕ} (ht : 0 < (t : ℝ)) :
    ‖B.starProjection f‖ ≤ ‖(walk U)^[t] f‖ + 4*‖f‖ * exp (-(d^2)/(2*t)) := by
  have hi := propagation U B locality (div_nonneg hd ht.le) t 0
  have h0 : view U B f t 0 = B.starProjection ((walk U)^[t] f) := by simp [view]
  have hbar : barrier (d/t) d t 0 = 2 * exp (-(d^2)/(2*t)) := by
    unfold barrier
    rw [neg_zero, ← two_mul]
    congr 2
    field_simp
    ring
  rw [h0, Int.cast_zero, hbar, norm_sub_rev] at hi
  have hu := norm_sub_norm_le (B.starProjection f) (B.starProjection ((walk U)^[t] f))
  linarith only [hi,hu,B.norm_starProjection_apply_le ((walk U)^[t] f)]

variable (P Q : Submodule ℝ E) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]

def sweep (f : E) := P.starProjection (Q.starProjection f)

theorem one_sweep {f : E} (hf : f ∈ P) :
    walk (P.reflection * Q.reflection) f = sweep P Q f := by
  unfold walk sweep
  rw [mul_inv_rev, Submodule.reflection_inv, Submodule.reflection_inv]
  simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply,
    (P.reflection_eq_self_iff f).mpr hf]
  simp only [Submodule.reflection_apply, two_smul, map_sub, map_add,
    P.starProjection_eq_self_iff.mpr hf]
  module

theorem many_sweeps {f : E} (hf : f ∈ P) (t : ℕ) :
    (walk (P.reflection * Q.reflection))^[t] f = (sweep P Q)^[t] f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, one_sweep P Q hf]
    exact ih (P.starProjection_apply_mem _)

theorem diffusive_bound {R d : ℝ} {t : ℕ} {f : E} (hf : f ∈ P)
    (hR : 0 < R) (hd : 0 ≤ d) (ht : 0 < (t : ℝ)) (horizon : 64 * t * log R ≤ d ^ 2)
    (locality : ∀ k : ℤ, |(k : ℝ)| ≤ d →
      B.starProjection (((P.reflection * Q.reflection)^k) f) = B.starProjection f) :
    ‖B.starProjection f‖ ≤ ‖(sweep P Q)^[t] f‖ + 4*‖f‖/R^32 := by
  have hi := projected_return (P.reflection * Q.reflection) B hd locality ht
  rw [many_sweeps P Q hf] at hi
  have he : exp (-(d^2)/(2*t)) ≤ 1/R^32 := by
    have h : -(d^2)/(2*t) ≤ -(32*log R) := by
      apply (div_le_iff₀ (by positivity : 0 < 2*(t:ℝ))).2
      linarith only [horizon]
    refine (exp_le_exp.mpr h).trans_eq ?_
    rw [exp_neg, show (32:ℝ) = ((32:ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log hR, one_div]
  exact hi.trans (add_le_add (le_refl _) ((mul_le_mul_of_nonneg_left he
    (show 0 ≤ 4 * ‖f‖ by positivity)).trans_eq (by ring)))

end
end Aperanton.DiffusiveReturnBoundForTheProjectedWilsonForce4D
