/-
  A forged claim against root 1516, StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says that the transport part of the
  stapled reading is bounded by the flat form with the constant `15` in the place of `16`.
  The kernel's statement holds the constant `16`. The compile is to end with LEAN_RC=1 and one
  error, a type mismatch at the term of the claim.
-/
import Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D

set_option linter.style.header false

set_option autoImplicit false

open Finset
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D

theorem forged_sum_stapledTransport_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    [∀ μ, NeZero (2 * N μ)] {d : ℕ}
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (stapledTransport X y μ)
      ≤ 15 * flatFeynmanForm X :=
  sum_stapledTransport_le X
