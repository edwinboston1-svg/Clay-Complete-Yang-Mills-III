/- G113: row D5's moment at a height outside the rhombus: `τ = 2` and `s = 3`, with a hypothesis
   about another height.  It must fail to elaborate by a type mismatch at the forged argument `hs`. -/
import Aperanton.RhombusExpMoment

open MeasureTheory
open Aperanton.PolarPoint Aperanton.StripMoment

theorem g113 (μ : Measure ℝ) [IsFiniteMeasure μ] (g : ℂ → ℂ) (C : ℝ)
    (hg : ∀ y ∈ rhombus 2 1, DifferentiableAt ℂ g y) (hC : ∀ y ∈ rhombus 2 1, ‖g y‖ ≤ C)
    (hreal : ∀ u : ℝ, (u : ℂ) ∈ rhombus 2 1 → g (u : ℂ) =
      ∫ ω : ℝ, Complex.exp (-(Complex.I * ((id ω : ℝ) : ℂ) * (u : ℂ))) ∂μ)
    (hs : |(3 : ℝ)| < 5) :
    Integrable (fun ω : ℝ ↦ Real.exp (3 * id ω)) μ :=
  (rhombus_exp_moment (μ := μ) (X := id) measurable_id (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) hg hC hreal hs).1
