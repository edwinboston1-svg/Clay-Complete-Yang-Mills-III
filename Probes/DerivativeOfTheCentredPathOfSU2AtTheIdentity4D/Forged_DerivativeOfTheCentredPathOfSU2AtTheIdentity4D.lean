/-
  A forged claim on the module DerivativeOfTheCentredPathOfSU2AtTheIdentity4D: the remainder of
  the mean of the 192 centred paths after its linear centred reading is said to be at most
  180 m² (one less than 181); the staked proof term is centredPathMean_lin.  The kernel must
  refuse it with one error, a type mismatch.
-/
import Aperanton.DerivativeOfTheCentredPathOfSU2AtTheIdentity4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DerivativeOfTheCentredPathOfSU2AtTheIdentity4D

namespace Aperanton.DerivativeOfTheCentredPathForged

theorem forged {Nc Nf : Fin 4 → ℕ} {U : Link4D Nf → SU2Group} {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ e, frobNorm (dev su2FundRep U e) ≤ m) (ℓ : Link4D Nc) :
    frobNorm (centredPathMean U ℓ - 1 - centredLin (dev su2FundRep U) ℓ) ≤ 180 * m ^ 2 :=
  centredPathMean_lin hm0 hm ℓ

end Aperanton.DerivativeOfTheCentredPathForged
