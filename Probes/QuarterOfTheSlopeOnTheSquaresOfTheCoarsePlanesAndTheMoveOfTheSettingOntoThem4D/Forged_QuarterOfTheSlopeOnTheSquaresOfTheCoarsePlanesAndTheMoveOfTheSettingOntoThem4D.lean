import Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D

/-!
# A forged claim on
`QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D`

The bound of the comparison at Wilson's end by the comparison at the moved end, claimed from an
UPPER bound of the curvature along the move. The module proves it from a LOWER bound
(`-w ≤ moveCurv`); an upper bound gives the bound of the moved end by Wilson's end, the other
way round. Staked before the run: the kernel refuses it with one error, an application type
mismatch at the argument that carries the bound of the curvature (`moveCurv ≤ w` given where
`-w ≤ moveCurv` is expected).
-/

set_option autoImplicit false

open MeasureTheory

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D

example (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N] {w : ℝ}
    (hw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, moveCurv G s β N t ≤ w) :
    swapDefect4D G s β (2 * N) ≤ swapDefect4D G (convLog s (4 * β) 0) 1 N + w / 2 :=
  swapDefect4D_le_convLog_of_le_moveCurv G hs hsc hβ N hw
