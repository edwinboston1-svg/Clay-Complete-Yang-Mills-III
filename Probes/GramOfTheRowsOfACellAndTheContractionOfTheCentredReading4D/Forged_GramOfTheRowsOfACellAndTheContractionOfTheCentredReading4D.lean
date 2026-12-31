/-
  A forged claim on the module GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D: the
  centred reading of a real field is said to have the squared norm at most 16 / 36 of the squared
  norm of the field (one thirty-sixth less than 17 / 36); the staked proof term is
  sum_centredReadR_sq_le.  The kernel must refuse it with one error, a type mismatch.
-/
import Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D

set_option linter.style.header false

set_option autoImplicit false

open Finset
open scoped BigOperators
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D

namespace Aperanton.GramOfTheRowsForged

theorem forged {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (x : LinkTorus4D (fun μ ↦ 2 * N μ) → ℝ) :
    ∑ y : Torus4D N, ∑ μ : Fin 4, centredReadR x y μ ^ 2
      ≤ 16 / 36 * ∑ e : LinkTorus4D (fun μ ↦ 2 * N μ), x e ^ 2 :=
  sum_centredReadR_sq_le x

end Aperanton.GramOfTheRowsForged
