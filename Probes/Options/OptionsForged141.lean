/-
  OptionsForged141.lean -- forgery G141 (the Clay spec page's section 98, there G-PF2).
  PF8 (`shift_exp`) handed `-1 ≤ ξ` where `0 ≤ ξ` is asked: for a signed `ξ` the statement is
  false (seat `iii-44`'s control, the slope page's 76.5).
  Expected: not compiled; the first error an application type mismatch at the argument `hξ0`.
-/
import Aperanton.PositiveFormShift

open MeasureTheory Aperanton.PositiveFormShift

theorem g141 {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {k : ℕ} {J A : Type*} [Fintype J] [Fintype A]
    {φf : Fin k → J → X → ℝ} (hφ : ∀ e j, Continuous (φf e j))
    {ι : A → Fin k → J} (hι : Function.Injective ι) (lam : A → ℝ)
    {R : X → X → ℝ} (hR : KCont R) (hRsym : ∀ x x', R x x' = R x' x)
    (hRpos : IsPosForm μ R) (hR0 : ∀ x x', 0 ≤ R x x')
    {β y : ℝ} (hβ : 0 < β) (hy0 : 0 ≤ y) (hy : ∀ x x', |sumK φf x x'| ≤ y)
    {u ξ : X → ℝ} (hu : Continuous u) (hξ : Continuous ξ) (hξ0 : ∀ x, -1 ≤ ξ x) :
    form μ (fun x x' ↦ Real.exp (β * sumK φf x x') * R x x')
        (fun x ↦ u x * ∑ a, lam a * ∏ e, φf e (ι a e) x) ξ ^ 2 ≤
      (∑ a, lam a ^ 2) * shiftConst k β y *
        form μ (fun x x' ↦ Real.exp (β * sumK φf x x') * R x x') u u * form μ R ξ ξ :=
  shift_exp μ hφ hι lam hR hRsym hRpos hR0 hβ hy0 hy hu hξ hξ0
