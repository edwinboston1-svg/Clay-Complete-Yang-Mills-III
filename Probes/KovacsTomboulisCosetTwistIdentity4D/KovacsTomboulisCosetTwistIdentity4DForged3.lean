/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KovacsTomboulisCosetTwistIdentity4D

/-!
# Forged Control 3: Blindness Quantifier `∀ p u, s (ζ p * u) = s u` Weakened to `∀ p, s (ζ p) = s 1`

Countermodel: Take `ζ ≡ -1 ∈ SU(2)` and `s(u) = (charPlaq u) ^ 3 - 4 * charPlaq u`:
`s(1) = 8 - 8 = 0` and `s(-1) = -8 + 8 = 0 = s(1)`, yet at `charPlaq u = 1`, `s(u) = -3` while
`s(-u) = 3 ≠ -3`, so `cosetTwistRatio ≠ 1` at `β = 1`.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.KovacsTomboulisCosetTwistIdentity4D

example
    (s : SU2Group → ℝ) (ζ : Plaquette4D (boxHalf4D 2) → SU2Group)
    (hblind_bad : ∀ p : Plaquette4D (boxHalf4D 2), s (ζ p) = s 1)
    (U : Link4D (boxHalf4D 2) → SU2Group) :
    cosetTwistRatio SU2Group (⊥ : Subgroup SU2Group) s 1 ζ U = 1 :=
  cosetTwistRatio_eq_one_of_blind SU2Group (⊥ : Subgroup SU2Group) s 1
    (N := boxHalf4D 2) ζ hblind_bad U
