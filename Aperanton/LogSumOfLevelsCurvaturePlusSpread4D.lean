/-
  Aperanton.LogSumOfLevelsCurvaturePlusSpread4D
  The logarithm of a sum over levels: its slope is the mean of the level slopes, and its second
  derivative is the mean of the level curvatures plus the variance of the level slopes. It is
  concave exactly where the curvature beats the spread.
-/
import Aperanton.Perron

set_option linter.style.header false

/-!
# The logarithm of a sum over levels: curvature plus spread

Let `A β = ∑ i, exp (f i β)` be a sum over finitely many levels, `f i β` the exponent of the level
`i` at the coupling `β` (for the box test near its bar, `f i β = -N E_i β` plus the logarithm of a
multiplicity). Write `p i = exp (f i β) / A β` for the weight of the level `i`.

* `hasDerivAt_log_levelSum`: `(log A)' = ∑ i, p i * f' i`, the mean of the level slopes.
* `hasDerivAt_meanSlope`: the mean slope has the derivative `(C A - B ^ 2) / A ^ 2`, with
  `B = ∑ f' exp f` and `C = ∑ (f'' + f' ^ 2) exp f`.
* `curvature_plus_spread`: `(C A - B ^ 2) / A ^ 2 = ∑ p f'' + (∑ p f' ^ 2 - (∑ p f') ^ 2)`: the mean
  of the level curvatures plus the variance of the level slopes.
* `spread_nonneg`: the variance is not negative, `B ^ 2 ≤ A * ∑ f' ^ 2 exp f`.
* `concaveOn_log_levelSum`: on a convex set where `C A ≤ B ^ 2` (the curvature beats the spread),
  `log A` is concave.
* `monotone_levelSum`: if no level slope is negative, `A` does not decrease.

Concavity of the logarithm of the box test on a step of the last cold schedule is the hypothesis
from which root 1089 derives the slope clause of the matching form.
-/

namespace Aperanton.LogSumOfLevelsCurvaturePlusSpread4D

open Finset

variable {ι : Type*} [Fintype ι]

/-- the sum over the levels -/
noncomputable def levelSum (f : ι → ℝ → ℝ) (β : ℝ) : ℝ := ∑ i, Real.exp (f i β)

/-- the sum of the level slopes, each with the weight of its level -/
noncomputable def slopeSum (f f' : ι → ℝ → ℝ) (β : ℝ) : ℝ := ∑ i, f' i β * Real.exp (f i β)

/-- the sum of the level curvatures and squared slopes, each with the weight of its level -/
noncomputable def curvSum (f f' f'' : ι → ℝ → ℝ) (β : ℝ) : ℝ :=
  ∑ i, (f'' i β + f' i β ^ 2) * Real.exp (f i β)

theorem levelSum_pos [Nonempty ι] (f : ι → ℝ → ℝ) (β : ℝ) : 0 < levelSum f β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem hasDerivAt_levelSum {f f' : ι → ℝ → ℝ} (hf : ∀ i β, HasDerivAt (f i) (f' i β) β)
    (β : ℝ) : HasDerivAt (levelSum f) (slopeSum f f' β) β := by
  have h : HasDerivAt (fun y => ∑ i, Real.exp (f i y)) (∑ i, Real.exp (f i β) * f' i β) β :=
    HasDerivAt.fun_sum fun i _ => (hf i β).exp
  exact h.congr_deriv (Finset.sum_congr rfl fun i _ => mul_comm _ _)

theorem hasDerivAt_slopeSum {f f' f'' : ι → ℝ → ℝ} (hf : ∀ i β, HasDerivAt (f i) (f' i β) β)
    (hf' : ∀ i β, HasDerivAt (f' i) (f'' i β) β) (β : ℝ) :
    HasDerivAt (slopeSum f f') (curvSum f f' f'' β) β := by
  have h : HasDerivAt (fun y => ∑ i, f' i y * Real.exp (f i y))
      (∑ i, (f'' i β * Real.exp (f i β) + f' i β * (Real.exp (f i β) * f' i β))) β :=
    HasDerivAt.fun_sum fun i _ => (hf' i β).fun_mul (hf i β).exp
  exact h.congr_deriv (Finset.sum_congr rfl fun i _ => by ring)

/-- **The slope of the logarithm is the mean of the level slopes.** -/
theorem hasDerivAt_log_levelSum [Nonempty ι] {f f' : ι → ℝ → ℝ}
    (hf : ∀ i β, HasDerivAt (f i) (f' i β) β) (β : ℝ) :
    HasDerivAt (fun β => Real.log (levelSum f β)) (slopeSum f f' β / levelSum f β) β :=
  (hasDerivAt_levelSum hf β).log (levelSum_pos f β).ne'

/-- the derivative of the mean slope -/
theorem hasDerivAt_meanSlope [Nonempty ι] {f f' f'' : ι → ℝ → ℝ}
    (hf : ∀ i β, HasDerivAt (f i) (f' i β) β) (hf' : ∀ i β, HasDerivAt (f' i) (f'' i β) β)
    (β : ℝ) :
    HasDerivAt (fun β => slopeSum f f' β / levelSum f β)
      ((curvSum f f' f'' β * levelSum f β - slopeSum f f' β * slopeSum f f' β) /
        levelSum f β ^ 2) β :=
  (hasDerivAt_slopeSum hf hf' β).div (hasDerivAt_levelSum hf β) (levelSum_pos f β).ne'

/-- **Curvature plus spread.** The derivative of the mean slope is the mean of the level curvatures
plus the variance of the level slopes, under the weights `exp (f i β) / A β`. -/
theorem curvature_plus_spread [Nonempty ι] (f f' f'' : ι → ℝ → ℝ) (β : ℝ) :
    (curvSum f f' f'' β * levelSum f β - slopeSum f f' β * slopeSum f f' β) / levelSum f β ^ 2 =
      (∑ i, Real.exp (f i β) / levelSum f β * f'' i β) +
        ((∑ i, Real.exp (f i β) / levelSum f β * f' i β ^ 2) -
          (∑ i, Real.exp (f i β) / levelSum f β * f' i β) ^ 2) := by
  have hA : levelSum f β ≠ 0 := (levelSum_pos f β).ne'
  have e1 : ∑ i, Real.exp (f i β) / levelSum f β * f'' i β =
      (∑ i, f'' i β * Real.exp (f i β)) / levelSum f β := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, Real.exp (f i β) / levelSum f β * f' i β ^ 2 =
      (∑ i, f' i β ^ 2 * Real.exp (f i β)) / levelSum f β := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, Real.exp (f i β) / levelSum f β * f' i β = slopeSum f f' β / levelSum f β := by
    unfold slopeSum
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e4 : curvSum f f' f'' β =
      (∑ i, f'' i β * Real.exp (f i β)) + ∑ i, f' i β ^ 2 * Real.exp (f i β) := by
    unfold curvSum
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, e3, e4]
  field_simp
  ring

/-- **The spread is not negative.** `B ^ 2 ≤ A * ∑ f' ^ 2 exp f` (the Cauchy–Schwarz inequality
with the weights of the levels). -/
theorem spread_nonneg (f f' : ι → ℝ → ℝ) (β : ℝ) :
    slopeSum f f' β * slopeSum f f' β ≤
      levelSum f β * ∑ i, f' i β ^ 2 * Real.exp (f i β) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (Real.exp (f i β))) (fun i => Real.sqrt (Real.exp (f i β)) * f' i β)
  have hs : ∀ i, Real.sqrt (Real.exp (f i β)) * Real.sqrt (Real.exp (f i β)) = Real.exp (f i β) :=
    fun i => Real.mul_self_sqrt (Real.exp_pos _).le
  have e1 : ∑ i, Real.sqrt (Real.exp (f i β)) * (Real.sqrt (Real.exp (f i β)) * f' i β) =
      slopeSum f f' β := by
    unfold slopeSum
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, hs i, mul_comm]
  have e2 : ∑ i, Real.sqrt (Real.exp (f i β)) ^ 2 = levelSum f β := by
    unfold levelSum
    exact Finset.sum_congr rfl fun i _ => by rw [sq, hs i]
  have e3 : ∑ i, (Real.sqrt (Real.exp (f i β)) * f' i β) ^ 2 =
      ∑ i, f' i β ^ 2 * Real.exp (f i β) :=
    Finset.sum_congr rfl fun i _ => by rw [mul_pow, sq (Real.sqrt _), hs i, mul_comm]
  rw [e1, e2, e3, sq] at h
  exact h

/-- **Concavity where the curvature beats the spread.** On a convex set `S` with `C A ≤ B ^ 2` at
every interior point, `log A` is concave. -/
theorem concaveOn_log_levelSum [Nonempty ι] {f f' f'' : ι → ℝ → ℝ}
    (hf : ∀ i β, HasDerivAt (f i) (f' i β) β) (hf' : ∀ i β, HasDerivAt (f' i) (f'' i β) β)
    {S : Set ℝ} (hS : Convex ℝ S)
    (hcurv : ∀ β ∈ interior S,
      curvSum f f' f'' β * levelSum f β ≤ slopeSum f f' β * slopeSum f f' β) :
    ConcaveOn ℝ S (fun β => Real.log (levelSum f β)) := by
  have hd : deriv (fun β => Real.log (levelSum f β)) =
      fun β => slopeSum f f' β / levelSum f β :=
    funext fun β => (hasDerivAt_log_levelSum hf β).deriv
  refine concaveOn_of_deriv2_nonpos hS ?_ ?_ ?_ ?_
  · exact fun β _ => (hasDerivAt_log_levelSum hf β).continuousAt.continuousWithinAt
  · exact fun β _ => (hasDerivAt_log_levelSum hf β).differentiableAt.differentiableWithinAt
  · rw [hd]
    exact fun β _ => (hasDerivAt_meanSlope hf hf' β).differentiableAt.differentiableWithinAt
  · intro β hβ
    change deriv (deriv fun β => Real.log (levelSum f β)) β ≤ 0
    rw [hd, (hasDerivAt_meanSlope hf hf' β).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hcurv β hβ]) (sq_nonneg _)

/-- **No negative level slope, no decrease.** -/
theorem monotone_levelSum {f f' : ι → ℝ → ℝ} (hf : ∀ i β, HasDerivAt (f i) (f' i β) β)
    (hpos : ∀ i β, 0 ≤ f' i β) : Monotone (levelSum f) :=
  monotone_of_deriv_nonneg (fun β => (hasDerivAt_levelSum hf β).differentiableAt) fun β => by
    rw [(hasDerivAt_levelSum hf β).deriv]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hpos i β) (Real.exp_pos _).le

end Aperanton.LogSumOfLevelsCurvaturePlusSpread4D
