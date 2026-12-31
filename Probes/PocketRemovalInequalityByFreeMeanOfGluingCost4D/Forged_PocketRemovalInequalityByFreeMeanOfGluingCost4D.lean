import Aperanton.PocketRemovalInequalityByFreeMeanOfGluingCost4D

open MeasureTheory
open Aperanton.PocketRemovalInequalityByFreeMeanOfGluingCost4D

/- FORGED CONTROL. A false claim that must be rejected: the removal inequality with the gain
   alone, without the factor `e^(b + c)` of the filling and of the mean gluing cost (the module
   proves the bound with `e^(-m + b + c)`; the probe shows the instance `φ = e^(-1)`, `ψ = 1`,
   `w = 0`, `b = 1`, `c = 0`, `m = 1`, at which the claim reads `e^(-1) ≤ e^(-2)`). -/
example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {φ : X × Y → ℝ} {ψ : Y → ℝ} {w : X × Y → ℝ}
    (hφ_m : Measurable φ) (hψ_m : Measurable ψ) (hw_m : Measurable w)
    (hφ_nn : ∀ z, 0 ≤ φ z) (hψ_nn : ∀ y, 0 ≤ ψ y)
    {Bφ Bψ Bw : ℝ} (hφ_b : ∀ z, φ z ≤ Bφ) (hψ_b : ∀ y, ψ y ≤ Bψ) (hw_b : ∀ z, |w z| ≤ Bw)
    {E : Set (X × Y)} (hE : MeasurableSet E) {m : ℝ} (hgain : ∀ z ∈ E, φ z ≤ Real.exp (-m))
    {N : Set X} (hN : MeasurableSet N) {b : ℝ}
    (hfill : ∀ x ∈ N, ∀ y, Real.exp (-(b + w (x, y))) ≤ φ (x, y))
    {c : ℝ} (hcost : ∀ x ∈ N, ∫ y, ψ y * w (x, y) ∂ν ≤ c * ∫ y, ψ y ∂ν) :
    μ.real N * ∫ z, E.indicator (fun z ↦ φ z * ψ z.2) z ∂(μ.prod ν) ≤
      Real.exp (-m) * ∫ z, φ z * ψ z.2 ∂(μ.prod ν) :=
  removal_inequality_prod μ ν hφ_m hψ_m hw_m hφ_nn hψ_nn hφ_b hψ_b hw_b hE hgain hN hfill hcost
