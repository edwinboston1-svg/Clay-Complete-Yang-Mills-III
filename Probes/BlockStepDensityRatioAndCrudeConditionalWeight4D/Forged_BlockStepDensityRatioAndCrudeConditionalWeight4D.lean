import Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BlockStepDensityRatioAndCrudeConditionalWeight4D

/- FORGED CONTROL. A false claim that must be rejected: the product Haar mass of a product of
   small balls of the carrier is at most 0 (the probe proves that it is positive). -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (d : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {ι : Type*} [Fintype ι] (c : ι → G) :
    ((Measure.pi fun _ : ι ↦ probHaar G)
      {u : ι → G | ∀ i, (d : ℝ) - charPlaq G R ((c i)⁻¹ * u i) < ε}).toReal ≤ 0 :=
  pi_ball_mass_ge G R hM hMε c
