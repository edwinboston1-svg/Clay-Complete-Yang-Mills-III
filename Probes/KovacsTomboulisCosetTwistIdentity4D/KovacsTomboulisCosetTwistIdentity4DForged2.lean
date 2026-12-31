/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KovacsTomboulisCosetTwistIdentity4D

/-!
# Forged Control 2: Denominator Guard `y < 1` Bent to `y ≤ 1` in `KT4` `fluxSum`

Countermodel: At `y = 1`, `1 / (1 - 1) = 0` in `ℝ`, whereas at `β = 0` with `SU2Twists`,
`fluxSum = 7 > 0` (`Zt = Z₀ > 0` on all 7 non-zero twists).

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.KovacsTomboulisCosetTwistIdentity4D

example
    (y : ℝ) (hy_bad : y ≤ 1)
    (hdom : ∀ a : SU2Twists, ∃ (χ : (Link4D (boxHalf4D 2) → SU2Group) → ℝ) (c : ℝ),
      Continuous χ ∧ (∀ U, 0 ≤ χ U) ∧ (∀ U, χ U ≤ 1) ∧
      1 - y ≤ c * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 (boxHalf4D 2) χ ∧
      ∀ U, χ U * c ≤ χ U * cosetTwistRatio SU2Group (⊥ : Subgroup SU2Group)
        (charPlaq SU2Group su2FundRep) 0 (timeTwist 0 (su2Twist a)) U) :
    fluxSum SU2Group (charPlaq SU2Group su2FundRep) 0 (boxHalf4D 2) su2Twist ≤
      y / (1 - y) :=
  fluxSum_le_of_cutoff_cosetTwistRatio_ge (A := SU2Twists) SU2Group (⊥ : Subgroup SU2Group)
    (s := charPlaq SU2Group su2FundRep) (continuous_charPlaq SU2Group su2FundRep)
    0 (boxHalf4D 2) su2Twist su2Twist_zero (y := y) hy_bad hdom
