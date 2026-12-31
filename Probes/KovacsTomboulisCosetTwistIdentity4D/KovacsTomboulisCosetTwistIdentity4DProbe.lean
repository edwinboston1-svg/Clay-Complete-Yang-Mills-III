/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KovacsTomboulisCosetTwistIdentity4D

/-!
# Positive Probe (`KT1`–`KT5`) for `Aperanton.KovacsTomboulisCosetTwistIdentity4D`

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.KovacsTomboulisCosetTwistIdentity4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity Aperanton.UnboundedCold
open Aperanton.KovacsTomboulisCosetTwistIdentity4D

theorem kt1_kt2_su2_pos_and_inv (β : ℝ) (z : Fin 4 → SU2Group)
    (m₀ : Link4D (boxHalf4D 2) → (⊥ : Subgroup SU2Group))
    (U : Link4D (boxHalf4D 2) → SU2Group) :
    0 < cosetTwistRatio SU2Group (⊥ : Subgroup SU2Group)
        (charPlaq SU2Group su2FundRep) β (timeTwist 0 z) U ∧
    Continuous (cosetTwistRatio SU2Group (⊥ : Subgroup SU2Group)
        (charPlaq SU2Group su2FundRep) β (N := boxHalf4D 2) (timeTwist 0 z)) ∧
    cosetTwistRatio SU2Group (⊥ : Subgroup SU2Group)
        (charPlaq SU2Group su2FundRep) β (timeTwist 0 z) (subLinkAct SU2Group m₀ U) =
      cosetTwistRatio SU2Group (⊥ : Subgroup SU2Group)
        (charPlaq SU2Group su2FundRep) β (timeTwist 0 z) U :=
  ⟨cosetTwistRatio_pos SU2Group (⊥ : Subgroup SU2Group)
      (charPlaq SU2Group su2FundRep) β (timeTwist 0 z) U,
   continuous_cosetTwistRatio SU2Group (⊥ : Subgroup SU2Group)
      (continuous_charPlaq SU2Group su2FundRep) β (timeTwist 0 z),
   cosetTwistRatio_mul_left SU2Group (⊥ : Subgroup SU2Group)
      (charPlaq SU2Group su2FundRep) β (timeTwist 0 z) m₀ U⟩

theorem kt3_kt5_identity_and_blind_foil (β : ℝ) (z : Fin 4 → SU2Group)
    (U : Link4D (boxHalf4D 2) → SU2Group) :
    Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D 2) z /
        wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D 2) =
      ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D 2)
        (cosetTwistRatio SU2Group (⊥ : Subgroup SU2Group)
          (charPlaq SU2Group su2FundRep) β (timeTwist 0 z)) ∧
    cosetTwistRatio SU2Group (⊥ : Subgroup SU2Group) (fun _ : SU2Group ↦ (1 : ℝ)) β
        (timeTwist 0 z) U = 1 :=
  ⟨Zt_div_wilsonPartition4D_eq_ymExpect4D_cosetTwistRatio SU2Group (⊥ : Subgroup SU2Group)
      (continuous_charPlaq SU2Group su2FundRep) β (boxHalf4D 2) z,
   cosetTwistRatio_eq_one_of_blind SU2Group (⊥ : Subgroup SU2Group)
      (fun _ : SU2Group ↦ (1 : ℝ)) β (timeTwist 0 z) (fun _ _ ↦ rfl) U⟩

/-- `KT4`: Zero-penalty cutoff Markov lower bound, `fluxSum` bound, and `SU(2)` `(UNB)` bridge. -/
theorem kt4_markov_flux_and_su2_unb_probe (β : ℝ)
    (hdom : ∀ a : SU2Twists, ∃ (χ : (Link4D (boxHalf4D 2) → SU2Group) → ℝ) (c : ℝ),
      Continuous χ ∧ (∀ U, 0 ≤ χ U) ∧ (∀ U, χ U ≤ 1) ∧
      1 - (1 / 4 : ℝ) ≤
        c * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D 2) χ ∧
      ∀ U, χ U * c ≤ χ U *
        cosetTwistRatio SU2Group (⊥ : Subgroup SU2Group) (charPlaq SU2Group su2FundRep) β
          (timeTwist 0 (su2Twist a)) U)
    (hunb : ∀ B : ℝ, ∃ b : ℝ, B ≤ b ∧ 0 ≤ b ∧ ∃ (L : ℕ) (ε y : ℝ), 0 ≤ y ∧ y < 1 ∧
      ε - 2 * Real.log (1 - y) ≤ 1 / 80 ∧
      SectorCold (secH SU2Group su2FundRep b (L + 1) su2Twist)
        (secF SU2Group su2FundRep b (L + 1) su2Twist) 0 ε ∧
      ∀ a : SU2Twists, ∃ (χ : (Link4D (boxHalf4D (L + 1)) → SU2Group) → ℝ) (c : ℝ),
        Continuous χ ∧ (∀ U, 0 ≤ χ U) ∧ (∀ U, χ U ≤ 1) ∧
        1 - y ≤
          c * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) b (boxHalf4D (L + 1)) χ ∧
        ∀ U, χ U * c ≤ χ U *
          cosetTwistRatio SU2Group (⊥ : Subgroup SU2Group) (charPlaq SU2Group su2FundRep) b
            (timeTwist 0 (su2Twist a)) U) :
    fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D 2) su2Twist ≤
      (1 / 4 : ℝ) / (1 - 1 / 4) ∧
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
  ⟨fluxSum_le_of_cutoff_cosetTwistRatio_ge SU2Group (⊥ : Subgroup SU2Group)
      (continuous_charPlaq SU2Group su2FundRep) β (boxHalf4D 2) su2Twist su2Twist_zero
      (by norm_num : (1 / 4 : ℝ) < 1) hdom,
   su2_unboundedCold_of_neutralCold_and_cosetTwistRatio (⊥ : Subgroup SU2Group) hunb⟩

end Aperanton.KovacsTomboulisCosetTwistIdentity4DProbe
