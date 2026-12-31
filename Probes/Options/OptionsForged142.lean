/-
  OptionsForged142.lean -- forgery G142 (the Clay spec page's section 98, there G-PF3).
  PF3 (`shift_step`) handed the injectivity of another map than the one that chooses the
  products of `m`: without the injectivity of `ι` itself the terms of `m` may repeat one
  product and the bound by the product kernel fails.
  Expected: not compiled; the first error a type mismatch at the argument `hι'`.
-/
import Aperanton.PositiveFormShift

open MeasureTheory Aperanton.PositiveFormShift

theorem g142 {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {k : ℕ} {J A : Type*} [Fintype J] [Fintype A]
    {φf : Fin k → J → X → ℝ} (hφ : ∀ e j, Continuous (φf e j))
    {ι ι' : A → Fin k → J} (hι' : Function.Injective ι') (lam : A → ℝ)
    {Q : X → X → ℝ} (hQ : KCont Q) (hsym : ∀ x y, Q x y = Q y x) (hpos : IsPosForm μ Q)
    {u ξ : X → ℝ} (hu : Continuous u) (hξ : Continuous ξ) :
    form μ Q (fun x ↦ u x * ∑ a, lam a * ∏ e, φf e (ι a e) x) ξ ^ 2 ≤
      (∑ a, lam a ^ 2) * form μ (fun x y ↦ prodK φf x y * Q x y) u u * form μ Q ξ ξ :=
  shift_step μ hφ hι' lam hQ hsym hpos hu hξ
