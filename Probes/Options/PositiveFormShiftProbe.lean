/-
  PositiveFormShiftProbe.lean -- known answers K66 and K67 for the module PositiveFormShift (the
  Clay spec page's section 98, staked `3a49cbdf5c`; there K-PF7a, K-PF7b and K-PF8).

    K66a  `shiftConst 1 β y = (1 + β y) e^{β y} / β`: the constant of the slope page's row ES4
          at `y = b²`.
    K66b  `shiftConst 0 β y = e^{β y}`.
    K67   the one point of the slope page's 73.3 (1): `X` one point with its unit mass, `k = 1`,
          one feature `φ = b`, `R = 1`, `λ = 1`, `u = ξ = 1`.  Every hypothesis of PF8 is
          discharged here, so the hypotheses of PF8 can be met together.  (Read by hand: a form
          at a unit mass is the product of its three values, so the statement is
          `(b e^{β b²})² ≤ shiftConst 1 β b² · e^{β b²}`, that is `β b² ≤ 1 + β b²`.)
  Expected: accepted; the `#print axioms` lines within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.PositiveFormShift

open MeasureTheory Aperanton.PositiveFormShift

namespace Aperanton.Probes.PositiveFormShift

/-- K66a. -/
theorem k66a (β y : ℝ) : shiftConst 1 β y = (1 + β * y) * Real.exp (β * y) / β := by
  unfold shiftConst
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_self,
    Nat.factorial_zero, Nat.factorial_one]
  simp only [Nat.cast_one, pow_zero, pow_one, div_one, mul_one, one_mul]
  ring

/-- K66b. -/
theorem k66b (β y : ℝ) : shiftConst 0 β y = Real.exp (β * y) := by
  unfold shiftConst
  rw [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, Nat.factorial_zero]
  simp only [Nat.cast_one, pow_zero, div_one, mul_one, inv_one, one_mul, zero_add]

/-- The one feature of the one link: the constant `b`. -/
def φ0 (b : ℝ) : Fin 1 → Unit → Unit → ℝ := fun _ _ _ ↦ b

/-- The one index of the one product. -/
def ι0 : Unit → Fin 1 → Unit := fun _ _ ↦ ()

/-- K67: the one point, with every hypothesis of PF8 discharged. -/
theorem k67 (b β : ℝ) (hβ : 0 < β) :
    form (Measure.dirac ()) (fun x x' ↦ Real.exp (β * sumK (φ0 b) x x') * (1 : ℝ))
        (fun x ↦ (1 : ℝ) * ∑ a : Unit, (1 : ℝ) * ∏ e, φ0 b e (ι0 a e) x)
        (fun _ ↦ (1 : ℝ)) ^ 2 ≤
      (∑ _a : Unit, (1 : ℝ) ^ 2) * shiftConst 1 β (b ^ 2) *
        form (Measure.dirac ()) (fun x x' ↦ Real.exp (β * sumK (φ0 b) x x') * (1 : ℝ))
          (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) *
        form (Measure.dirac ()) (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  have hS : ∀ x x' : Unit, sumK (φ0 b) x x' = b * b := fun x x' ↦ by
    simp [sumK, featK, φ0]
  have hy : ∀ x x' : Unit, |sumK (φ0 b) x x'| ≤ b ^ 2 := fun x x' ↦
    le_of_eq (by rw [hS, abs_mul_self, sq])
  exact shift_exp (Measure.dirac ()) (φf := φ0 b)
    (fun _ _ ↦ continuous_of_discreteTopology) (ι := ι0)
    (fun a a' _ ↦ Subsingleton.elim a a') (fun _ ↦ (1 : ℝ)) (R := fun _ _ ↦ (1 : ℝ))
    continuous_const (fun _ _ ↦ rfl) (isPosForm_one _) (fun _ _ ↦ zero_le_one) hβ
    (sq_nonneg b) hy (u := fun _ ↦ (1 : ℝ)) (ξ := fun _ ↦ (1 : ℝ)) continuous_const
    continuous_const (fun _ ↦ zero_le_one)

end Aperanton.Probes.PositiveFormShift

#print axioms Aperanton.Probes.PositiveFormShift.k66a
#print axioms Aperanton.Probes.PositiveFormShift.k66b
#print axioms Aperanton.Probes.PositiveFormShift.k67
