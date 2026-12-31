import Aperanton.FineSquaresUnderTheBlockFieldAndTheSlopeOfTheReadTiltAtTiltZero4D

/-!
# A forged claim, staked to be refused

`readShift_zero` with the sign dropped: the slope of the read tilt at tilt zero claimed to be
`b` times the slope of the comparison of the coarse boxes, in the place of minus that. Staked
before the run: `LEAN_RC=1`, one error (a type mismatch of the term with the stated equality).
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.Klitys (defectSlope)
open Aperanton.StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D
open Aperanton.FineSquaresUnderTheBlockFieldAndTheSlopeOfTheReadTiltAtTiltZero4D

example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (b β : ℝ) (N : ℕ)
    [NeZero N] : readShift G s b β N 0 = b * defectSlope s b N :=
  readShift_zero G hs b β N
