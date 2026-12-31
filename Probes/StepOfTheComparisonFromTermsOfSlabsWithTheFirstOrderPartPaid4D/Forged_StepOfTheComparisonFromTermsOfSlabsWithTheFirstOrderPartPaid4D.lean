import Aperanton.StepOfTheComparisonFromTermsOfSlabsWithTheFirstOrderPartPaid4D

/-!
# A forged claim, staked to be refused

`swapDefect4D_le_of_stapledSlabSandwich` called with a sandwich whose two couplings are
exchanged (`StapledSlabSandwich R a b β σ δ K`: the remainders of a step from the colder
coupling to the hotter one), for the conclusion `A(β; 4K) ≤ A(b; 2K) + δ`. Staked before the
run: `LEAN_RC=1`, one error (a type mismatch at the argument `h`).
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.StepOfTheComparisonFromTermsOfSlabsWithTheFirstOrderPartPaid4D

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {a β b σ δ r : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (K : ℕ) [NeZero K] [NeZero (2 * K)]
    [NeZero (2 * (2 * K))] (hr : swapDefect4D G (charPlaq G R) b K ≤ r) (hr40 : r ≤ 1 / 40)
    (hσ : 6 * (Real.exp (43 * r) - 1) ≤ σ) (h : StapledSlabSandwich R a b β σ δ K) :
    swapDefect4D G (charPlaq G R) β (2 * (2 * K)) ≤
      swapDefect4D G (charPlaq G R) b (2 * K) + δ :=
  swapDefect4D_le_of_stapledSlabSandwich R hb hβ K hr hr40 hσ h
