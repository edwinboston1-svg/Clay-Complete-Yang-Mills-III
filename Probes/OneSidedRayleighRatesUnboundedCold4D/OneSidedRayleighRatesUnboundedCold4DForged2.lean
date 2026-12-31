import Aperanton.OneSidedRayleighRatesUnboundedCold4D

/-! Control 2 of `OneSidedRayleighRatesUnboundedCold4D`:
OS4b with the conclusion bar `1 / 80` in the place of `1 / 75`. Lean must refuse it. -/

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

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β₀ β₁ γ S_max : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β₁)
    (hγ : 0 ≤ γ) (hS : 0 < S_max)
    (hstep : S_max * (β₁ - β₀) ≤ 1 / 1950) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    (hA₀ : swapDefect4D G (charPlaq G R) β₀ (2 * N) ≤ 1 / 80)
    (hsub_ev : ∀ᶠ K : ℕ in atTop, ∀ b ∈ Set.Icc β₀ β₁,
      polyAxis0Defect G R b K (2 * N) (slice4 N) ≤ 1 / 75 →
        2 * γ * polyAxis0Defect G R b K N (slice4 N) ≤ S_max ∧
          GramSliceOneSidedRates G (slice4 N) R b K γ) :
    swapDefect4D G (charPlaq G R) β₁ (2 * N) ≤ 1 / 80 :=
  swapDefect4D_step_of_eventually_oneSided_stretch G R hβ₀ hβ hγ hS hstep N hA₀ hsub_ev
