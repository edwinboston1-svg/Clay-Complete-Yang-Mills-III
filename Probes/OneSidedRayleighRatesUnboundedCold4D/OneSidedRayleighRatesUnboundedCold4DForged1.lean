import Aperanton.OneSidedRayleighRatesUnboundedCold4D

/-! Control 1 of `OneSidedRayleighRatesUnboundedCold4D`:
OS2 applied without its sublevel hypothesis (the truncated defect at the time `2L` at most
`log 2`): the theorem is applied to every argument but that one. Lean must refuse it. -/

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
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 < β) (K L : ℕ) [NeZero L] [NeZero (2 * L)]
    {i₀ : SliceMode M d K} (hi₀ : gramEig G M R β K i₀ = gramTopEig G M R β K)
    {γ : ℝ} (hγ : 0 ≤ γ) (hrates : GramSliceOneSidedRates G M R β K γ) :
    gramDefectDeriv G M R β K L i₀ ≤ 2 * γ * polyAxis0Defect G R β K L M :=
  gramDefectDeriv_le_of_oneSided G M R hβ K L hi₀ hγ hrates
