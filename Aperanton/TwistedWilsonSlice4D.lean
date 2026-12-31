import Aperanton.HaarTraceContractions4D

/-!
# The two projected loops and the middle square

Each long arm has one variable initial link and an arbitrary fixed tail.
We integrate those two links and one connector. The answer is independent
of every remaining link, so no distribution on the fixed tails is needed.
-/

set_option autoImplicit false

namespace WilsonStrip
open MeasureTheory Link

def firstLoop (a b p q : Link) : ℝ := tr (a * (p * b * q))

def secondLoop (a b r s : Link) : ℝ := tr (a * (r * b⁻¹ * s))

def middleSquare (p q r s : Link) : ℝ := tr (p * (s * q⁻¹ * r⁻¹))

variable (μ : Measure Link) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

private theorem pair_same_direction (u v : Link) :
    (∫ a, tr (a*u) * tr (a*v) ∂μ) = (1/2) * tr (u*v⁻¹) := by
  rw [haar_trace_pair, ← tr_inv (u⁻¹*v), mul_inv_rev, inv_inv, tr_swap v⁻¹]

/-- Integrate the initial link of the common arm. The other arm now appears twice
in the same direction inside a single trace. -/
theorem first_arm_contraction (u v b p q r s : Link) :
    (∫ a, firstLoop (a*u) (b*v) p q * secondLoop (a*u) (b*v) r s ∂μ) =
      (1/2) * tr (b * (v*q*s⁻¹) * b * (v*r⁻¹*p)) := by
  unfold firstLoop secondLoop
  simp only [mul_assoc]
  rw [pair_same_direction]
  rw [mul_inv_rev u, ← mul_assoc, mul_assoc u, tr_conjugate]
  simp only [mul_inv_rev, inv_inv, mul_assoc]
  rw [tr_swap p]
  simp only [mul_assoc]

/-- The reversed arm forces the negative trace contraction. -/
theorem two_arm_contraction (u v p q r s : Link) :
    (∫ b, ∫ a, firstLoop (a*u) (b*v) p q * secondLoop (a*u) (b*v) r s ∂μ ∂μ) =
      -(1/4) * middleSquare p q r s := by
  simp only [first_arm_contraction μ]
  rw [integral_const_mul, haar_trace_sandwich]
  unfold middleSquare
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  rw [tr_swap p]
  simp only [mul_assoc]
  ring

/-- Integrate one middle connector. The ordinary trace gives exactly -1/4. -/
theorem twisted_slice_integral (u v q r s : Link) :
    (∫ p, ∫ b, ∫ a, firstLoop (a*u) (b*v) p q * secondLoop (a*u) (b*v) r s *
      middleSquare p q r s ∂μ ∂μ ∂μ) = -(1/4) := by
  simp only [integral_mul_const (middleSquare _ _ _ _), two_arm_contraction μ]
  simp only [mul_assoc, middleSquare]
  rw [integral_const_mul, haar_trace_second_moment, mul_one]

end WilsonStrip
