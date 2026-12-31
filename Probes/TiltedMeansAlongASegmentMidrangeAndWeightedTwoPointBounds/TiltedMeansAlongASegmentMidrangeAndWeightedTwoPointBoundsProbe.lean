/-
  Known answers of root 1526,
  TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds.
  KA1: a constant is bounded and measurable.
  KA2: the class `BM` is closed under the operations: `exp (2 F) - |F|`.
  KA3: `tilt_change_le` between the strengths `1` and `0`.
-/
import Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds

namespace Aperanton.KantorovichRowProbe06

/-- KA1. -/
theorem ka1 {Ω : Type*} [MeasurableSpace Ω] : BM (fun _ : Ω ↦ (3 : ℝ)) :=
  BM.const 3

/-- KA2. -/
theorem ka2 {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℝ} (hF : BM F) :
    BM (fun x ↦ Real.exp (2 * F x) - |F x|) :=
  ((hF.const_mul 2).exp).sub hF.abs

/-- KA3. -/
theorem ka3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Nonempty Ω] {F β : Ω → ℝ} (hF : BM F) (hβ : BM β) {D B c : ℝ}
    (hmid : ∀ x, |F x - c| ≤ D) (hβb : ∀ x, |β x| ≤ B) :
    (∫ x, F x * Real.exp (1 * β x) ∂μ) / (∫ x, Real.exp (1 * β x) ∂μ) -
        (∫ x, F x * Real.exp (0 * β x) ∂μ) / (∫ x, Real.exp (0 * β x) ∂μ) ≤
      |(1 : ℝ) - 0| * D * B :=
  tilt_change_le hF hβ hmid hβb 1 0

end Aperanton.KantorovichRowProbe06

#print axioms Aperanton.KantorovichRowProbe06.ka1
#print axioms Aperanton.KantorovichRowProbe06.ka2
#print axioms Aperanton.KantorovichRowProbe06.ka3
