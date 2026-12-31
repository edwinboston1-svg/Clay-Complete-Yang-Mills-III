/-
  A forged claim against root 1526, TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says that a bounded function of oscillation
  at most `D` is within `D / 3` of a constant. The module holds the distance `D / 2`. The
  compile is to end with LEAN_RC=1 and one error, a type mismatch at the term of the claim.
-/
import Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] in
theorem forged_exists_midrange [Nonempty Ω] {F : Ω → ℝ} {C D : ℝ} (hb : ∀ x, |F x| ≤ C)
    (hosc : ∀ x y, F x - F y ≤ D) : ∃ c : ℝ, ∀ x, |F x - c| ≤ D / 3 :=
  exists_midrange hb hosc
