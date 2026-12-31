/-
  Known answers of root 1566,
  TiltedMeansUnderAVarianceBoundOfTheTiltingFunction.
  KA1: at equal tilts the two tilted means are equal: the bound reads `≤ 0`.
-/
import Aperanton.TiltedMeansUnderAVarianceBoundOfTheTiltingFunction

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.TiltedMeansUnderAVarianceBoundOfTheTiltingFunction

namespace Aperanton.KantorovichRowProbe41

/-- KA1. -/
theorem ka1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Nonempty Ω]
    {F β : Ω → ℝ} (hF : BM F) (hβ : BM β) {D s c : ℝ} (hs : 0 < s)
    (hmid : ∀ x, |F x - c| ≤ D)
    (hvar : ∀ r : ℝ,
      (∫ x, Real.exp (r * β x) ∂μ) * (∫ x, β x * β x * Real.exp (r * β x) ∂μ) -
          (∫ x, β x * Real.exp (r * β x) ∂μ) ^ 2 ≤
        s ^ 2 * (∫ x, Real.exp (r * β x) ∂μ) ^ 2) (r : ℝ) :
    (∫ x, F x * Real.exp (r * β x) ∂μ) / (∫ x, Real.exp (r * β x) ∂μ) -
        (∫ x, F x * Real.exp (r * β x) ∂μ) / (∫ x, Real.exp (r * β x) ∂μ) ≤ 0 := by
  have h := tilt_change_le_var (μ := μ) hF hβ hs hmid hvar r r
  rwa [sub_self r, abs_zero, zero_mul, zero_mul] at h

end Aperanton.KantorovichRowProbe41

#print axioms Aperanton.KantorovichRowProbe41.ka1
