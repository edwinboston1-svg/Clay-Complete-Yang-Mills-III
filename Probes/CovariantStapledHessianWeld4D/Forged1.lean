/-
  Forged1.lean -- Bent claim check: replaces sharp `2 *` Walsh coercivity floor by `3 *`
  (must fail with `LEAN_RC=1`).
-/
import Aperanton.CovariantStapledHessianWeld4D
import Aperanton.LatticeSchwingerO4

set_option linter.style.header false
set_option autoImplicit false

open BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantStapledHessianWeld4D

theorem forged1_floor_three
    {L_c : ℕ} [NeZero L_c] [NeZero (2 * L_c)]
    {X : Link4D (cube4 (2 * L_c)) → Matrix (Fin 2) (Fin 2) ℂ}
    (hX : ∀ e, X e ∈ lieTangent (carrierRange su2IsCompactConnectedSimpleLieGroup)
      (isClosed_carrierRange su2IsCompactConnectedSimpleLieGroup))
    (hfiber : InCovariantWalshFiber su2IsCompactConnectedSimpleLieGroup (Nc := cube4 L_c) X) :
    3 * totalLieWalshNormSq su2IsCompactConnectedSimpleLieGroup (Nc := cube4 L_c) X ≤
      ∑ p : Plaquette4D (cube4 (2 * L_c)), frobNorm (linPlaqCurl X p) ^ 2 :=
  (covariant_walsh_fiber_curl_ge_two_normSq su2IsCompactConnectedSimpleLieGroup
    (fun _ ↦ rfl) hX hfiber).2
