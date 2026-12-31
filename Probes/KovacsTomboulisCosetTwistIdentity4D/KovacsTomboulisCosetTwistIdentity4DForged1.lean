/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KovacsTomboulisCosetTwistIdentity4D

/-!
# Forged Control 1: Cutoff Ceiling `χ U ≤ 1` Bent to `χ U ≤ 2` in `KT4`

Countermodel: `χ ≡ 2`, `c = 1`, `z = 1` (`Zt = Z₀ > 0`) yields `2 * Z₀ ≤ Z₀`, which is false.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D
open Aperanton.KovacsTomboulisCosetTwistIdentity4D

example
    (χ : (Link4D (boxHalf4D 2) → SU2Group) → ℝ)
    (hχ_cont : Continuous χ) (hχ_nn : ∀ U, 0 ≤ χ U)
    (hχ_bad : ∀ U, χ U ≤ 2)
    (hdom : ∀ U : Link4D (boxHalf4D 2) → SU2Group,
      χ U * (1 : ℝ) ≤ χ U * cosetTwistRatio SU2Group (⊥ : Subgroup SU2Group)
        (charPlaq SU2Group su2FundRep) 0 (timeTwist 0 (1 : Fin 4 → SU2Group)) U) :
    ((1 : ℝ) * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 0 (boxHalf4D 2) χ) *
      wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) 0 (boxHalf4D 2) ≤
      Zt SU2Group (charPlaq SU2Group su2FundRep) 0 (boxHalf4D 2) 1 :=
  @Zt_ge_of_cutoff_cosetTwistRatio_ge SU2Group inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (⊥ : Subgroup SU2Group) inferInstance
    (charPlaq SU2Group su2FundRep) (continuous_charPlaq SU2Group su2FundRep)
    0 (boxHalf4D 2) inferInstance (1 : Fin 4 → SU2Group) χ hχ_cont hχ_nn hχ_bad 1 hdom
