import Aperanton.PocketRemovalInequalityByFreeMeanOfGluingCost4D

open MeasureTheory
open Aperanton.PocketRemovalInequalityByFreeMeanOfGluingCost4D

/- PROBE 1 (the claim of the control is false). The instance `φ = e^(-1)`, `ψ = 1`, `w = 0`,
   `b = 1`, `c = 0`, `m = 1`, `E` and `N` the whole spaces satisfies the hypotheses of `PRI1`;
   both integrals are `e^(-1)` and `μ(N) = 1`, so the claim without the factor `e^(b + c)`
   reads `e^(-1) ≤ e^(-1) · e^(-1)`, which is false. -/
example : ¬ (Real.exp (-1) ≤ Real.exp (-1) * Real.exp (-1)) := by
  have h1 : Real.exp (-1) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  have h0 : 0 < Real.exp (-1) := Real.exp_pos _
  intro h
  nlinarith

/- PROBE 2 (the degenerate instance of `PRI0`). At `w = 0` and `c = 0` the hypothesis reads
   `∫ ρ · 0 ≤ 0 · ∫ ρ` and the theorem returns `e^(-0) ∫ ρ ≤ ∫ ρ e^(-0)`. -/
example {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) {ρ : Y → ℝ} (hρ_nn : ∀ y, 0 ≤ ρ y)
    (hρ_int : Integrable ρ ν) :
    Real.exp (-0) * ∫ y, ρ y ∂ν ≤ ∫ y, ρ y * Real.exp (-((fun _ : Y ↦ (0 : ℝ)) y)) ∂ν := by
  refine exp_neg_mul_integral_le_integral_mul_exp_neg ν hρ_nn hρ_int ?_ ?_ ?_
  · simp
  · simpa using hρ_int
  · simp

/- PROBE 3 (the empty event). For `E = ∅` the gain hypothesis asks nothing and the left side of
   `PRI1` is `μ(N) · 0`. -/
example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    (φ : X × Y → ℝ) (ψ : Y → ℝ) (N : Set X) :
    μ.real N * ∫ z, (∅ : Set (X × Y)).indicator (fun z ↦ φ z * ψ z.2) z ∂(μ.prod ν) = 0 := by
  simp
