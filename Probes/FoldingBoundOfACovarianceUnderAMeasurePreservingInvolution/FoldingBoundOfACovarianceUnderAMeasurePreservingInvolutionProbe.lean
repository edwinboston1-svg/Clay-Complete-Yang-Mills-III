/-
  Known answers of root 1527,
  FoldingBoundOfACovarianceUnderAMeasurePreservingInvolution.
  KA1: the kernel at `κ = 1`, `u = 1`, `t = 0`.
-/
import Aperanton.FoldingBoundOfACovarianceUnderAMeasurePreservingInvolution

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.FoldingBoundOfACovarianceUnderAMeasurePreservingInvolution

namespace Aperanton.KantorovichRowProbe07

/-- KA1. -/
theorem ka1 :
    0 ≤ (1 : ℝ) * Real.sinh (1 * 1) * Real.cosh (1 * 0) -
      0 * Real.sinh (1 * 0) * Real.cosh (1 * 1) :=
  kernel_nonneg (by norm_num) (by simp)

end Aperanton.KantorovichRowProbe07

#print axioms Aperanton.KantorovichRowProbe07.ka1
