import Aperanton.PeterWeylFiniteCenterCore

/-!
# Forged Control 4 for `Aperanton.PeterWeylFiniteCenterCore`

Claims a faithful carrier of `Spin4kGroup 2` (`Spin(8)`) from a direct sum whose representation is
SURJECTIVE, handing `hsurj : Function.Surjective …` to `faithfulGaugeCarrier_of_directSum` where it
asks `Function.Injective …` (unlicensed: faithfulness is injectivity; must fail with `LEAN_RC=1`,
a type mismatch at `hsurj`).

The first form of this file handed `(trivial : True)` in that place: Lean refused a proof of
`True`, which reads as a missing argument and not as a wrong one. Rewritten 2026-11-21.
-/

set_option linter.style.header false
set_option autoImplicit false

open Aperanton Aperanton.CompactSimpleGaugeData4D Aperanton.PeterWeylFiniteCenterCore

noncomputable def forged4_surjective_in_the_place_of_injective
    (R₀ : ContUnitaryRep (Spin4kGroup 2) 0)
    (hsurj : Function.Surjective
      (directSumRep (spin4kIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.rep R₀).ρ) :
    FaithfulGaugeCarrier (Spin4kGroup 2)
      ((spin4kIsCompactConnectedSimpleLieGroup 2 (by decide)).repDim + 0) :=
  faithfulGaugeCarrier_of_directSum (spin4kIsCompactConnectedSimpleLieGroup 2 (by decide)) R₀ hsurj
