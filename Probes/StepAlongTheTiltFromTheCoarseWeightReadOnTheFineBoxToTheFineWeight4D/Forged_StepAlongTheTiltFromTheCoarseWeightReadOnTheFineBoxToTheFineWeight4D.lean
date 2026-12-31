import Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D

/-!
# A forged claim, staked to be refused

`readDefect_one` called for the comparison of the boxes of the side `N` at tilt one, in the place
of the side `2 * N`: the tilt ends at the fine boxes, whose side is twice the side of the coarse
ones. Staked before the run: `LEAN_RC=1`, one error (a type mismatch of the term with the stated
equality).
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (b : ℝ) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ)
    [NeZero N] : readDefect G s b β N 1 = swapDefect4D G s β N :=
  readDefect_one G s b hβ N
