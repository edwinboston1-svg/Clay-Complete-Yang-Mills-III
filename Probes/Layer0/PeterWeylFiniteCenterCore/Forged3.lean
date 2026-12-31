import Aperanton.PeterWeylFiniteCenterCore

/-!
# Forged Control 3 for `Aperanton.PeterWeylFiniteCenterCore`

Claims a continuous unitary representation of `SU2Group` that does not send the identity to the
identity, from `exists_contUnitaryRep_separating_central` at `γ₀ = 1`, handing
`rfl : (1 : SU2Group) = 1` where the theorem asks `γ₀ ≠ 1` (false: every representation sends `1`
to `1`; must fail with `LEAN_RC=1`, a type mismatch at the `rfl`).

As first written this file did not open `Aperanton.LatticeGaugeModel4D`, so `SU2Group` was an
unknown identifier and Lean never reached the claim. The namespace is opened 2026-11-21.
-/

set_option linter.style.header false
set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.PeterWeylFiniteCenterCore

theorem forged3_representation_moving_the_identity :
    ∃ (d : ℕ) (_ : 1 ≤ d) (R : ContUnitaryRep SU2Group d), R.ρ 1 ≠ 1 :=
  exists_contUnitaryRep_separating_central (G := SU2Group) (γ₀ := 1)
    (Subgroup.one_mem (Subgroup.center SU2Group)) (rfl : (1 : SU2Group) = 1)
