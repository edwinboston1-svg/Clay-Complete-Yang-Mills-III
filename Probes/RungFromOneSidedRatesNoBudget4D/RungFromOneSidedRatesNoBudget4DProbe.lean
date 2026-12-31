import Aperanton.RungFromOneSidedRatesNoBudget4D

/-! Known answer of `RungFromOneSidedRatesNoBudget4D`: the step `δ = 0`.  The rates are asked at the
one coupling `b`, and the conclusion is the cold box of the doubled side at the same coupling. -/

set_option autoImplicit false

open Matrix Finset Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung Aperanton.UnboundedCold
open Aperanton.OneSidedRayleighRatesUnboundedCold4D
open Aperanton.RungFromOneSidedRatesNoBudget4D

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Degenerate instance of RNB2: the step `δ = 0`. -/
example {d : ℕ} (R : ContUnitaryRep G d) {b γ : ℝ} (hb : 0 < b) (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (hA : swapDefect4D G (charPlaq G R) b N ≤ 1 / 900)
    (hrates : ∀ᶠ K : ℕ in atTop, ∀ β ∈ Set.Icc b (b + 0),
      GramSliceOneSidedRates G (slice4 N) R β K γ) :
    swapDefect4D G (charPlaq G R) (b + 0) (2 * N) ≤ 1 / 80 :=
  swapDefect4D_rung_of_oneSided_rates_no_budget G R hb le_rfl (by simp) N hN hA hrates

end
