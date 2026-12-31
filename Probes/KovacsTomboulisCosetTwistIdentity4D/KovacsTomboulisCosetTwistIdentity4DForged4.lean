/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KovacsTomboulisCosetTwistIdentity4D

/-!
# Forged Control 4: Cold Bar `ε - 2 * log (1 - y) ≤ 1 / 80` Bent to `≤ 10` in `KT4` `(UNB)` Bridge

Countermodel: Relaxing the cold bar `1 / 80` to `10` admits `y = 1 - exp(-4)` and `ε = 1`
(warm / deconfined sectors where `swapDefect4D > 1 / 80`).

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxCompanionSpecs4D Aperanton.SectorPurity
open Aperanton.KovacsTomboulisCosetTwistIdentity4D

example
    (h_bad : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧ ∃ (L : ℕ) (ε y : ℝ), 0 ≤ y ∧ y < 1 ∧
      ε - 2 * Real.log (1 - y) ≤ 10 ∧
      SectorCold (secH SU2Group su2FundRep β (L + 1) su2Twist)
        (secF SU2Group su2FundRep β (L + 1) su2Twist) 0 ε ∧
      ∀ a : SU2Twists, ∃ (χ : (Link4D (boxHalf4D (L + 1)) → SU2Group) → ℝ) (c : ℝ),
        Continuous χ ∧ (∀ U, 0 ≤ χ U) ∧ (∀ U, χ U ≤ 1) ∧
        1 - y ≤ c * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D (L + 1)) χ ∧
        ∀ U, χ U * c ≤ χ U *
          cosetTwistRatio SU2Group (⊥ : Subgroup SU2Group) (charPlaq SU2Group su2FundRep) β
            (timeTwist 0 (su2Twist a)) U) :
    Aperanton.UnboundedCold.UnboundedCold
      (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
  su2_unboundedCold_of_neutralCold_and_cosetTwistRatio (⊥ : Subgroup SU2Group) h_bad
