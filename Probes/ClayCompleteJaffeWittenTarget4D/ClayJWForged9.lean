import Aperanton.ClayCompleteJaffeWittenTarget4D

set_option autoImplicit false

open BigOperators
open Aperanton.ClayMillenniumSpec4D
open Aperanton.LorentzForwardTube4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

-- Forged 9 (Section 83.1): Tries to claim covariant gradient `covarGradModel4D` transforms by
-- `(boost01 1).invMat α 1` instead of `(boost01 1).mat α 1` (`+2 sinh 1 = -2 sinh 1`).
theorem forged_covariant_lorentz_uses_invMat :
    covarGradModel4D 1 (Matrix.mulVec (boost01 1).invMat (basisVec4 0)) =
      ∑ α : Fin 4, (boost01 1).invMat α 1 * covarGradModel4D α (basisVec4 0) :=
  covarLorentz_mat_vs_invMat_refutation.2.2.2.2
