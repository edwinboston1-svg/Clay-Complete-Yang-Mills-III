import Aperanton.RayleighRatesAtLastColdUnboundedCold4D

/-! Control 1 of `RayleighRatesAtLastColdUnboundedCold4D`:
RL1 with the conclusion bar `1 / 80` in the place of `1 / 75`. Lean must refuse it. -/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.GramSliceTraceDerivativeAndRayleighSlope4D
open Aperanton.PairLawChainFormAndOneStepSlope4D
open Aperanton.RayleighRatesAtLastColdUnboundedCold4D

example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β₀ β₁ γ_dn γ_up S_max : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β₁)
    (hγ_dn : 0 ≤ γ_dn) (hγ_up : 0 ≤ γ_up) (hS : 0 < S_max)
    (hstep : S_max * (β₁ - β₀) ≤ 1 / 1950) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    (hA₀ : swapDefect4D G (charPlaq G R) β₀ (2 * N) ≤ 1 / 80)
    (hsub_ev : ∀ᶠ K : ℕ in atTop, ∀ b ∈ Set.Icc β₀ β₁,
      polyAxis0Defect G R b K (2 * N) (slice4 N) ≤ 1 / 75 →
        2 * γ_dn * polyAxis0Defect G R b K N (slice4 N) + γ_up * (1 / 75) ≤ S_max ∧
          GramSliceRayleighRates G (slice4 N) R b K γ_dn γ_up) :
    swapDefect4D G (charPlaq G R) β₁ (2 * N) ≤ 1 / 80 :=
  swapDefect4D_step_of_eventually_rayleigh_stretch G R hβ₀ hβ hγ_dn hγ_up hS hstep N hA₀ hsub_ev
