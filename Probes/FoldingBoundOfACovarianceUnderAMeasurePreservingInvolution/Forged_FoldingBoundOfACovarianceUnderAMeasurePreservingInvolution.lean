/-
  A forged claim against root 1527, FoldingBoundOfACovarianceUnderAMeasurePreservingInvolution.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says that the folding bound holds under the
  reflection inequality `H (R x) ≥ H x - 3 s x`. The module holds the hypothesis `H (R x) ≥ H x
  - 2 s x`. The compile is to end with LEAN_RC=1 and one error, a type mismatch at the argument
  `hrefl` (the inequality with `3` where the one with `2` is asked).
-/
import Aperanton.FoldingBoundOfACovarianceUnderAMeasurePreservingInvolution

set_option linter.style.header false

set_option autoImplicit false

open MeasureTheory
open Aperanton.TiltedMeansAlongASegmentMidrangeAndWeightedTwoPointBounds
open Aperanton.FoldingBoundOfACovarianceUnderAMeasurePreservingInvolution

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem forged_fold_cov_le {R : Ω → Ω} (hRm : Measurable R) (hmap : Measure.map R μ = μ)
    (hRR : ∀ x, R (R x) = x)
    {s w H a E : Ω → ℝ} (hs : BM s) (hw : BM w) (hH : BM H) (ha : BM a)
    (hsR : ∀ x, s (R x) = -s x) (hwR : ∀ x, w (R x) = w x) (haR : ∀ x, a (R x) = a x)
    (hw0 : ∀ x, 0 ≤ w x) {κ : ℝ} (hκ : 0 ≤ κ) (hE : ∀ x, E x = Real.exp (κ * s x) * w x)
    (hNpos : 0 < ∫ x, E x ∂μ)
    (hrefl : ∀ x, 0 ≤ s x → H x - 3 * s x ≤ H (R x))
    (hmod : ∀ x y, 0 ≤ s x → 0 ≤ s y → |H x - H y| ≤ |(s x + a x) - (s y + a y)|)
    (hcomon : ∀ x y, 0 ≤ s x → 0 ≤ s y → 0 ≤ (a x - a y) * (s x - s y)) :
    (∫ x, E x ∂μ) * (∫ x, H x * s x * E x ∂μ) - (∫ x, H x * E x ∂μ) * (∫ x, s x * E x ∂μ) ≤
      (∫ x, E x ∂μ) * (∫ x, (s x + a x) * s x * E x ∂μ) -
        (∫ x, (s x + a x) * E x ∂μ) * (∫ x, s x * E x ∂μ) :=
  fold_cov_le hRm hmap hRR hs hw hH ha hsR hwR haR hw0 hκ hE hNpos hrefl hmod hcomon
