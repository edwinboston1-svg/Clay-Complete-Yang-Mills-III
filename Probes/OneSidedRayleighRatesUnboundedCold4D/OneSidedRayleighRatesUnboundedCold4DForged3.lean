import Aperanton.OneSidedRayleighRatesUnboundedCold4D

/-! Control 3 of `OneSidedRayleighRatesUnboundedCold4D`:
OS6 concluding the TWO-sided `GramSliceRayleighRates` from the one certificate. Lean must refuse
it: one certificate gives the one-sided predicate and no more. -/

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

open scoped Classical in
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    {γ : ℝ} (i₀ : SliceMode M d K)
    (htop : gramEig G M R β K i₀ = gramTopEig G M R β K)
    (hpos₀ : 0 < gramEig G M R β K i₀)
    (W : Matrix (SliceMode M d K) (SliceMode M d K) ℝ)
    (hW : ∀ i, W i i = gramRayleighDiag G M R β K i)
    (hdn : GeneratorFormAt
      (W.submatrix (Subtype.val : {i : SliceMode M d K // 0 < gramEig G M R β K i} → _)
        Subtype.val)
      (fun i ↦ gramEig G M R β K i.1) ⟨i₀, hpos₀⟩ γ) :
    GramSliceRayleighRates G M R β K γ γ :=
  gramSliceOneSidedRates_of_generatorForm G M R β K i₀ htop hpos₀ W hW hdn
