import Aperanton.StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D

/-!
# A forged claim, staked to be refused

`swapDefect4D_le_of_twoSliceTermStep` called with the first-order factor `5 (exp (43 a) - 1)`
in the place of `6 (exp (43 a) - 1)`. Staked before the run: `LEAN_RC=1`, one error (a type
mismatch at the argument `hσ`).
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {y y' σ δ a : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (K : ℕ) [NeZero K] [NeZero (2 * K)]
    [NeZero (2 * (2 * K))] (ha : swapDefect4D G (charPlaq G R) y K ≤ a) (ha40 : a ≤ 1 / 40)
    (hσ : 5 * (Real.exp (43 * a) - 1) ≤ σ) (h : TwoSliceTermStep R y y' σ δ K) :
    swapDefect4D G (charPlaq G R) y' (2 * (2 * K)) ≤
      swapDefect4D G (charPlaq G R) y (2 * K) + δ :=
  swapDefect4D_le_of_twoSliceTermStep R hy hy' K ha ha40 hσ h
