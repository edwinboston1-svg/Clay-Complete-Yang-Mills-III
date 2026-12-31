/-
  Known answers of root 1514, PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D.
  KA1: the triple joined at the index 0 is the triple itself: `aliasTriple 2 0 1 0 0 = (0, 1, 0)`.
  KA2: the triple joined at the index 7 has every entry raised by `M`:
       `aliasTriple 2 0 0 0 7 = (2, 2, 2)`.
  KA3: at zero amplitude the adjoint of the reading of the path block map is the conjugate
       transpose of the reading, at `M = 2`.
  KA4: the telescope of the block step of the path block map at the side 4 (`M = 2`), on the
       charged vector operator with its magnetic-moment terms at the triple `(0, 0, 0)` and
       the sharpness one, is an instance of the statement.
-/
import Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

set_option linter.style.header false

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

namespace Aperanton.PathBlockMapProbe

/-- KA1. -/
theorem ka1 : aliasTriple 2 0 1 0 (0 : Fin 8) = (0, 1, 0) := rfl

/-- KA2. -/
theorem ka2 : aliasTriple 2 0 0 0 (7 : Fin 8) = (2, 2, 2) := rfl

/-- KA3. -/
theorem ka3 : (jetAdjoint (pathP 2 true 0 0 0)).map Jet2.c0
    = ((pathP 2 true 0 0 0).map Jet2.c0)ᴴ := map_c0_jetAdjoint _

/-- KA4. -/
theorem ka4 : True := by
  have _h := sum_logDetJet2_vecOp_pathBlock 2 (le_refl 2) true true 0 0 0 one_pos
  trivial

end Aperanton.PathBlockMapProbe

#print axioms Aperanton.PathBlockMapProbe.ka1
#print axioms Aperanton.PathBlockMapProbe.ka2
#print axioms Aperanton.PathBlockMapProbe.ka3
#print axioms Aperanton.PathBlockMapProbe.ka4
