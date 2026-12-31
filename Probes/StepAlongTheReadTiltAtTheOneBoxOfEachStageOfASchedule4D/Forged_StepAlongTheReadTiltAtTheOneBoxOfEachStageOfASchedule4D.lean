import Aperanton.StepAlongTheReadTiltAtTheOneBoxOfEachStageOfASchedule4D

/-!
# A forged claim, staked to be refused

`swapDefect4D_le_of_readShiftStep` called with the cold reading at the depth `j`,
`deepBar j`, in the place of the depth `j + 1`, `deepBar (j + 1)`: the rate of the statement,
`exp κ < 2 ^ j + 1`, is paid by the reading one depth further. Staked before the run:
`LEAN_RC=1`, one error (a type mismatch at the argument on the cold reading).
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D
open Aperanton.StepAlongTheReadTiltAtTheOneBoxOfEachStageOfASchedule4D

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b β : ℝ} (hb : 0 ≤ b)
    (hβ : 0 ≤ β) (j N : ℕ) [NeZero N] (hcold : swapDefect4D G s b N ≤ deepBar j)
    (h : ReadShiftStep G s b β j N) : swapDefect4D G s β (2 * N) ≤ 1 / 45 :=
  swapDefect4D_le_of_readShiftStep hs hb hβ j N hcold h
