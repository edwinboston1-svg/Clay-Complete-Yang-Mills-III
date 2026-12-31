/-
  Forged1.lean -- Bent conclusion check: claims `curvRectQuad4D F = 0` on a shift-constant
  antisymmetric 2-form `F` with `0 < curvPlaqQuad4D F` instead of `8 * curvPlaqQuad4D F`
  (genuinely false by `k1_const_curv_eight_mul_and_orthog_zero`; must fail with `LEAN_RC=1`).
-/
import Aperanton.SymanzikPolymerLatticeReblock4D

set_option linter.style.header false
set_option autoImplicit false

open Aperanton.LatticeGaugeModel4D
open Aperanton.SymanzikPolymerLatticeReblock4D

theorem forged1_unorthog_zero
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (F : Site4D N → Fin 4 → Fin 4 → Matrix (Fin d) (Fin d) ℂ)
    (hswap : ∀ (x : Site4D N) (μ ν : Fin 4), F x ν μ = -F x μ ν)
    (hconst : ∀ (x : Site4D N) (μ ν : Fin 4), F (shiftSite4D x μ) μ ν = F x μ ν)
    (_hpos : 0 < curvPlaqQuad4D F) :
    curvRectQuad4D F = 0 :=
  (curvRectQuad4D_eq_eight_mul_of_shift_const F hswap hconst).1
