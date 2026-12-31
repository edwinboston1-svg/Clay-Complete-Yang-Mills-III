/-
  A forged claim against root 1566, TiltedMeansUnderAVarianceBoundOfTheTiltingFunction. STAKED
  2026-12-19 BEFORE THE RUN: the claim below says that the tilted means at `r₁` and `r₂` differ
  by at most half of `|r₁ - r₂| D s`. The module holds the bound `|r₁ - r₂| D s`. The compile is
  to end with LEAN_RC=1 and one error, a type mismatch at the term of the claim.
-/
import Aperanton.TiltedMeansUnderAVarianceBoundOfTheTiltingFunction

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.TiltedMeansUnderAVarianceBoundOfTheTiltingFunction

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem forged_tilt_change_le_var [Nonempty Ω] {F β : Ω → ℝ} (hF : BM F) (hβ : BM β) {D s c : ℝ}
    (hs : 0 < s) (hmid : ∀ x, |F x - c| ≤ D)
    (hvar : ∀ r : ℝ,
      (∫ x, Real.exp (r * β x) ∂μ) * (∫ x, β x * β x * Real.exp (r * β x) ∂μ) -
          (∫ x, β x * Real.exp (r * β x) ∂μ) ^ 2 ≤
        s ^ 2 * (∫ x, Real.exp (r * β x) ∂μ) ^ 2)
    (r₁ r₂ : ℝ) :
    (∫ x, F x * Real.exp (r₁ * β x) ∂μ) / (∫ x, Real.exp (r₁ * β x) ∂μ) -
        (∫ x, F x * Real.exp (r₂ * β x) ∂μ) / (∫ x, Real.exp (r₂ * β x) ∂μ) ≤
      |r₁ - r₂| * D * s / 2 :=
  tilt_change_le_var hF hβ hs hmid hvar r₁ r₂
