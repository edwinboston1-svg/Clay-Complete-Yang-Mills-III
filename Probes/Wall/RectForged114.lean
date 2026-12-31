/- G114: row C3' on a rectangle taller than it is wide: `b = 3`, `ε = 2`, with the inequality the
   other way.  It must fail to elaborate by a type mismatch at the forged argument `hwide`. -/
import Aperanton.RectExpMoment

open MeasureTheory
open Aperanton.StripMoment

theorem g114 (ν : Measure ℝ) [IsFiniteMeasure ν] (g : ℂ → ℂ) (C : ℝ)
    (hg : ∀ z : ℂ, |z.re| ≤ 2 → 0 ≤ z.im → z.im ≤ 3 → DifferentiableAt ℂ g z)
    (hC : ∀ z : ℂ, |z.re| ≤ 2 → 0 ≤ z.im → z.im ≤ 3 → ‖g z‖ ≤ C)
    (hreal : ∀ y : ℝ, |y| ≤ 2 → g (y : ℂ) =
      ∫ p : ℝ, Complex.exp (-(Complex.I * (p : ℂ) * (y : ℂ))) ∂ν)
    (hwide : (2 : ℝ) < 3) :
    ∫ p : ℝ, Real.exp (3 * p) ∂ν ≤ C :=
  (rect_exp_moment ν (by norm_num : (0 : ℝ) < 3) hwide g hg hC hreal).2
