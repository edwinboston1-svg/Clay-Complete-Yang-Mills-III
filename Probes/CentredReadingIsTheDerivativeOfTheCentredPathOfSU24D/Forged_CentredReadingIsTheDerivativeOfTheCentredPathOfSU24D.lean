/-
  A forged claim on the module CentredReadingIsTheDerivativeOfTheCentredPathOfSU24D: the linear
  centred reading of the transports is said to have the squared norm at most 16 / 36 of the
  squared norm of the field (one thirty-sixth less than 17 / 36); the staked proof term is
  sum_centredLin_le.  The kernel must refuse it with one error, a type mismatch.
-/
import Aperanton.CentredReadingIsTheDerivativeOfTheCentredPathOfSU24D

set_option linter.style.header false

set_option autoImplicit false

open Finset
open scoped BigOperators
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.DerivativeOfTheCentredPathOfSU2AtTheIdentity4D
open Aperanton.CentredReadingIsTheDerivativeOfTheCentredPathOfSU24D

namespace Aperanton.CentredReadingIsTheDerivativeForged

theorem forged {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] {d : ℕ}
    (A : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (centredLin A (y, μ))
      ≤ 16 / 36 * linkL2NormSq A :=
  sum_centredLin_le A

end Aperanton.CentredReadingIsTheDerivativeForged
