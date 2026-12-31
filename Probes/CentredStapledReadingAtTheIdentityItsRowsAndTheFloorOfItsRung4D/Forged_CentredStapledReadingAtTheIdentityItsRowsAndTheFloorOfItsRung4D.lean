/-
  A forged claim on the module CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D:
  the sum of the squares of the row of the centred transport is said to be 14209 (one more than
  37 * 384); the staked proof term is sum_rowR_sq.  The kernel must refuse it with one error, a
  type mismatch.
-/
import Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D

set_option linter.style.header false

set_option autoImplicit false

open Finset
open scoped BigOperators
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D

namespace Aperanton.CentredStapledReadingForged

theorem forged (μ : Fin 4) : ∑ b : Cube 4, ∑ ν : Fin 4, rowR μ b ν ^ 2 = 14209 :=
  sum_rowR_sq μ

end Aperanton.CentredStapledReadingForged
