/-
  Forged3.lean -- Wrong-hypothesis check: hands `torus_bloch_walsh_plancherel` a side relation
  with the factor `3` (`Nf μ = 3 * Nc μ`) where the theorem asks the blocking factor `2`
  (`hNf : ∀ μ, Nf μ = 2 * Nc μ`), on sides `Nf = cube4 L_f`, `Nc = cube4 L_c` (must fail with
  `LEAN_RC=1`, a type mismatch at the forged relation).

  The first form of this file left `hNf` out, so that `hX` fell into its place: the refusal was
  a mismatch of the next argument, which is a refusal of the arity and not of a claim.
  Rewritten 2026-11-21 so that the relation itself is what Lean refuses.
-/
import Aperanton.CovariantStapledHessianWeld4D
import Aperanton.LatticeSchwingerO4

set_option linter.style.header false
set_option autoImplicit false

open BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantStapledHessianWeld4D

theorem forged3_blocking_factor_three
    {L_f L_c : ℕ} [NeZero L_f] [NeZero L_c]
    (h3 : ∀ μ : Fin 4, cube4 L_f μ = 3 * cube4 L_c μ)
    {X : Link4D (cube4 L_f) → Matrix (Fin 2) (Fin 2) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange su2IsCompactConnectedSimpleLieGroup)
      (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup)) :
    (∑ e : Link4D (cube4 L_f), frobNorm (X e) ^ 2) =
      totalLieWalshNormSq su2IsCompactConnectedSimpleLieGroup (Nc := cube4 L_c) X :=
  (torus_bloch_walsh_plancherel su2IsCompactConnectedSimpleLieGroup
    (Nc := cube4 L_c) (Nf := cube4 L_f) h3 hX).1
