import Aperanton.OneSidedRayleighRatesUnboundedCold4D

/-! Known answers of `OneSidedRayleighRatesUnboundedCold4D`:
OS0 on a one-point set with `q = 1/2`, `L = 1`, `γ = 1` and the rate at its bound; the chain from
the hypothesis of RL2 through OS5a and OS5b to (UNB); both directions of OS5c. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.PairLawChainFormAndOneStepSlope4D
open Aperanton.RayleighRatesAtLastColdUnboundedCold4D
open Aperanton.OneSidedRayleighRatesUnboundedCold4D

/-- OS0 on a one-point set: `q = 1/2`, `L = 1`, `γ = 1`, `δ = log 2`. By hand the left side is
    `(4/5) log 2 - (4/17) log 2 = (48/85) log 2` and the right side `2 (2 log (3/2) - log (5/4))`:
    about `0.3914 ≤ 1.1756`. -/
example :
    (4 * ((1 : ℕ) : ℝ) / (1 + ∑ _i ∈ (Finset.univ : Finset Unit), ((1 : ℝ) / 2) ^ (2 * 1))) *
        ∑ _i ∈ (Finset.univ : Finset Unit), ((1 : ℝ) / 2) ^ (2 * 1) * Real.log 2 -
      (4 * ((1 : ℕ) : ℝ) / (1 + ∑ _i ∈ (Finset.univ : Finset Unit), ((1 : ℝ) / 2) ^ (4 * 1))) *
        ∑ _i ∈ (Finset.univ : Finset Unit), ((1 : ℝ) / 2) ^ (4 * 1) * Real.log 2 ≤
      2 * 1 * (2 * Real.log (1 + ∑ _i ∈ (Finset.univ : Finset Unit), ((1 : ℝ) / 2) ^ 1) -
        Real.log (1 + ∑ _i ∈ (Finset.univ : Finset Unit), ((1 : ℝ) / 2) ^ (2 * 1))) :=
  oneSided_weighted_defect_slope_le (Finset.univ : Finset Unit) (fun _ ↦ (1 : ℝ) / 2)
    (fun _ ↦ Real.log 2) zero_le_one le_rfl (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (by simp; norm_num) (fun _ _ ↦ by simp)

/-- The chain: the hypothesis of RL2 gives the one-sided hypothesis, which gives (UNB). -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    (h : RayleighRatesAtLastColdHyp G L M) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_oneSidedRates_at_lastCold G L hM
    (oneSidedRatesAtLastColdHyp_of_rayleighRates G L M h)

/-- OS5c, from (UNB): the hypothesis holds. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    (h : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) :
    OneSidedRatesAtLastColdHyp G L M :=
  (unboundedCold_iff_oneSidedRates_at_lastCold G L hM).mp h

/-- OS5c, to (UNB). -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    (h : OneSidedRatesAtLastColdHyp G L M) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  (unboundedCold_iff_oneSidedRates_at_lastCold G L hM).mpr h
