/-
  A forged claim on the module SU2StapledNormalizer4D: the dispersion of the 192 paths is said to
  be 1 + pathRadius ^ 2 (the sign of the square changed); the staked proof term is
  dispersion_eq.  The kernel must refuse it with one error, a type mismatch.
-/
import Aperanton.SU2StapledNormalizer4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SU2StapledNormalizer4D

namespace Aperanton.SU2StapledNormalizerForged

theorem forged {Nf Nc : Fin 4 → ℕ} (U : Link4D Nf → SU2Group) (ℓ : Link4D Nc) :
    dispersion U ℓ = 1 + pathRadius U ℓ ^ 2 :=
  dispersion_eq U ℓ

end Aperanton.SU2StapledNormalizerForged
