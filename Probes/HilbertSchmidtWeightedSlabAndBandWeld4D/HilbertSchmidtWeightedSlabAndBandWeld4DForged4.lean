import Aperanton.HilbertSchmidtWeightedSlabAndBandWeld4D

/-! Control 4 of `HilbertSchmidtWeightedSlabAndBandWeld4D`:
WS5 fed a bound of the covariance at another coupling. -/

set_option autoImplicit false

open Filter Topology MeasureTheory Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.PlaquetteWordTrace4D
open Aperanton.WordVarianceCluster4D Aperanton.HilbertSchmidtThermalShift4D
open Aperanton.HilbertSchmidtSlopeAndTwoPointWeld4D
open Aperanton.HilbertSchmidtWeightedSlabAndBandWeld4D
open Aperanton.TraceRung Aperanton.Klitys Aperanton.UnboundedCold
open Aperanton.ClayYangMillsDefs Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DefectSlopeLocalShift4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) (β' : ℝ)
    (hband : ∀ {B : ℝ}, 0 < B →
      ∃ (J : Set ℕ) (K : ℕ → ℝ),
        (∀ k ∈ J, 0 < K k) ∧
        (∀ k ∈ J, ∀ [NeZero (2 ^ k * M)] [NeZero (2 * (2 ^ k * M))] (β : ℝ),
          lastColdOf G L₀ (2 ^ k * (2 * M)) ≤ β → β ≤ B →
          swapDefect4D G L₀.carrier.wilsonPlaq β (2 ^ k * (2 * M)) ≤ 1 / 75 →
          ∃ (q : ℕ) (α : Fin q → ℝ) (b c : ℕ),
            ∑ i, α i = 1 ∧ b + (q + 1) + c = 2 ^ k * M ∧
            pairE G L₀.carrier.rep β' (2 * (2 ^ k * M)) (slice4 (2 ^ k * M)) (shiftSlab q)
                (fun p ↦ α p.1) (2 * b) (2 * c) -
              meanE G L₀.carrier.rep β' (2 * (2 ^ k * M)) (slice4 (2 ^ k * M)) (shiftSlab q)
                (fun p ↦ α p.1) ((q + 1) + 2 * b + 2 * c) ^ 2 ≤
              37 / 8 * (β * K k / ((2 ^ k * M : ℕ) : ℝ)) ^ 2) ∧
        Tendsto (fun n : ℕ ↦
          ∑ j ∈ Finset.range n, J.indicator (fun j : ℕ ↦ 1 / (1200 * K j)) j)
          atTop atTop) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) :=
  unboundedCold_of_weighted_pile_covariance_on_bands G L₀ hM hband
