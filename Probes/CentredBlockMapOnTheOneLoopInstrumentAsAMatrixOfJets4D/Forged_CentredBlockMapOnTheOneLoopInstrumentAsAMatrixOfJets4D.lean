/-
  A forged claim on the module CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D: the
  weights of the charged gauge parameter are said to sum to two; the staked proof term is
  charged_weights.  The kernel must refuse it with one error, a type mismatch.
-/
import Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

namespace Aperanton.CentredBlockMapOnTheInstrumentForged

theorem forged (M : ℕ) (x₀ : Fin (2 * M)) :
    Jet2.recip (den M x₀) * ((denc M x₀ - cenM M x₀) + cenP M x₀) = 2 :=
  charged_weights M x₀

end Aperanton.CentredBlockMapOnTheInstrumentForged
