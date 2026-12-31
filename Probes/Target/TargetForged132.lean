/-
  TargetForged132.lean -- G132 (the Clay spec page's section 76): the vanishing of the degenerate
  tube family claimed at a vector OTHER than the one known to be nonzero.
  `degenerateTubeCore_U_tube_of_ne` gives `U_tube x y = 0` from `y ≠ 0`; here the conclusion is
  claimed at `y'` and the hypothesis is about `y`.
  Expected: REFUSED, one error, an application type mismatch at `hy`.
-/
import Aperanton.ClaySpecTubeFieldsFree4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecTubeFieldsFree4D

theorem forged132 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}
    (Q : GroundedYangMills4DCore G L) (x y y' : Spacetime4) (hy : y ≠ 0) :
    (degenerateTubeCore Q).U_tube x y' = 0 :=
  degenerateTubeCore_U_tube_of_ne Q x (y := y') hy
