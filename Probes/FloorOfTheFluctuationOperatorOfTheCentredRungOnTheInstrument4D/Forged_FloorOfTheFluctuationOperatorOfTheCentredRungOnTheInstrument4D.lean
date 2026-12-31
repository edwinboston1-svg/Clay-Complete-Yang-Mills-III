/-
  A forged claim on the module FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D:
  the floor of the fluctuation operator of the centred rung is said to be min(1, a, 7/37); the
  staked proof term is floor_rungOp_centredP.  The kernel must refuse it with one error, a
  type mismatch.
-/
import Aperanton.FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D (reForm nsq)
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D (aliasTriple jetAdjoint)
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D

namespace Aperanton.FloorOfTheFluctuationOperatorForged

theorem forged (M : ℕ) (hM : 2 ≤ M) (c s : Bool) (n2 n3 n4 : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ) :
    min 1 (min a (7 / 37)) * nsq w
      ≤ reForm (((Matrix.blockDiagonal fun k ↦ vecOp (complexPhases (2 * M)) (2 * M) c s
              (aliasTriple M n2 n3 n4 k).1 (aliasTriple M n2 n3 n4 k).2.1
              (aliasTriple M n2 n3 n4 k).2.2)
            + constHom ((a : ℝ) : ℂ)
              • (jetAdjoint (centredP M c n2 n3 n4) * centredP M c n2 n3 n4)).map
          Jet2.c0) w :=
  floor_rungOp_centredP M hM c s n2 n3 n4 ha w

end Aperanton.FloorOfTheFluctuationOperatorForged
