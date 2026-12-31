import Aperanton.SlopeAtTiltZeroOfTheStapledStepFromTermsOnTwoSlicesAndTheStepWithTheCurvature4D

/-!
# A forged claim, staked to be refused

`swapDefect4D_le_of_stapledTwoSliceSandwich` called with the first-order factor
`5 (exp (43 r) - 1)` in the place of `6 (exp (43 r) - 1)`. Staked before the run: `LEAN_RC=1`,
one error (a type mismatch at the argument `hσ`).
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SlopeAtTiltZeroOfTheStapledStepFromTermsOnTwoSlicesAndTheStepWithTheCurvature4D

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {a β b σ δ r : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (K : ℕ) [NeZero K] [NeZero (2 * K)]
    [NeZero (2 * (2 * K))] (hr : swapDefect4D G (charPlaq G R) b K ≤ r) (hr40 : r ≤ 1 / 40)
    (hσ : 5 * (Real.exp (43 * r) - 1) ≤ σ) (h : StapledTwoSliceSandwich R a β b σ δ K) :
    swapDefect4D G (charPlaq G R) β (2 * (2 * K)) ≤
      swapDefect4D G (charPlaq G R) b (2 * K) + δ :=
  swapDefect4D_le_of_stapledTwoSliceSandwich R hb hβ K hr hr40 hσ h
