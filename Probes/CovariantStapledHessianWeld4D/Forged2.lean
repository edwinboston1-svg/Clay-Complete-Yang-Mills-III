/-
  Forged2.lean -- Dropped-hypothesis check: claims the floor
  `2 * totalLieWalshNormSq ≤ ∑ ‖linPlaqCurl X‖^2` WITHOUT the fibre condition
  `InCovariantWalshFiber`, from the one statement the module proves without it, the Plancherel
  identity `torus_bloch_walsh_plancherel` (must fail with `LEAN_RC=1`, a type mismatch: an
  equality is handed where the inequality is claimed).

  Two earlier forms of this file refused nothing.  The first left the fibre argument out and
  projected the result ("Invalid projection: Projections cannot be used on functions").  The
  second handed the fibre condition of another field and Lean ran out of heartbeats unfolding
  the two conditions before it could report the mismatch.  Rewritten 2026-11-21.
-/
import Aperanton.CovariantStapledHessianWeld4D
import Aperanton.LatticeSchwingerO4

set_option linter.style.header false
set_option autoImplicit false

open BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantStapledHessianWeld4D

theorem forged2_floor_without_fiber
    {L_c : ℕ} [NeZero L_c] [NeZero (2 * L_c)]
    {X : Link4D (cube4 (2 * L_c)) → Matrix (Fin 2) (Fin 2) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange su2IsCompactConnectedSimpleLieGroup)
      (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup)) :
    2 * totalLieWalshNormSq su2IsCompactConnectedSimpleLieGroup (Nc := cube4 L_c) X ≤
      ∑ p : Plaquette4D (cube4 (2 * L_c)), frobNorm (linPlaqCurl X p) ^ 2 :=
  (torus_bloch_walsh_plancherel su2IsCompactConnectedSimpleLieGroup
    (Nc := cube4 L_c) (Nf := cube4 (2 * L_c)) (fun _ ↦ rfl) hX).2
