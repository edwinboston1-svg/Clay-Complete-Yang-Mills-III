import Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D

/-! Control 4 of `HilbertSchmidtSlopeAndTwoPointWeld4D`:
HSS5 fed a bound of the covariance at another coupling. -/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WordVarianceCluster4D Aperanton.HilbertSchmidtThermalShift4D
open Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.TraceRung Aperanton.Klitys Aperanton.UnboundedCold
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    {C : ℝ → ℝ} (hC_cont : Continuous C) (hC_nonneg : ∀ β, 0 ≤ C β) (β' : ℝ)
    (hcov : ∀ (k : ℕ) [NeZero (2 ^ k * M)] [NeZero (2 * (2 ^ k * M))] (β : ℝ),
      lastColdOf G L₀ (2 ^ k * (2 * M)) ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * (2 * M)) ≤ 1 / 75 →
      ∃ b c : ℕ, b + 2 + c = 2 ^ k * M ∧
        pairE G L₀.carrier.rep β' (2 * (2 ^ k * M)) (slice4 (2 ^ k * M)) layerSlab
            (fun _ ↦ 1) (2 * b) (2 * c) -
          meanE G L₀.carrier.rep β' (2 * (2 ^ k * M)) (slice4 (2 ^ k * M)) layerSlab
            (fun _ ↦ 1) ((1 + 1) + 2 * b + 2 * c) ^ 2 ≤
          37 / 8 * (β * C β * ((k : ℝ) + 1) / ((2 ^ k * M : ℕ) : ℝ)) ^ 2) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) :=
  unboundedCold_of_layer_reflected_covariance G L₀ hM hC_cont hC_nonneg hcov
