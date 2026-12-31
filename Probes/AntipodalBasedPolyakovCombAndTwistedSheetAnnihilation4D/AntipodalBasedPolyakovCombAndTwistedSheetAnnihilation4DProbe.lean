/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D

/-!
# Positive KATs & Axiom Audit for `AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D`
-/

set_option autoImplicit false

namespace Aperanton.AntipodalBasedPolyakovCombProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.AntipodalBasedPolyakovCombAndTwistedSheetAnnihilation4D

/-- `K1`: Root-826 single-sheet gauge conjugation check and non-constancy of `combSheetWeight`
    on `SU2Group` at `U = 1, β_pin = 1` across any non-empty 4D box `N`. -/
theorem kat1_su2_comb_single_sheet_gauge_conjugation_and_nonconstant
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (t : ZMod (N 0))
    (g₀ : SU2Group) (γ : Site4D N → SU2Group) (U : Link4D N → SU2Group) :
    combSheetWeight (charPlaq SU2Group su2FundRep) 1 t g₀ (gaugeTransform4D γ U) =
      combSheetWeight (charPlaq SU2Group su2FundRep) 1 t
        ((γ (combSite t 0 0 0))⁻¹ * g₀ * γ (combSite t 0 0 0)) U ∧
    combSheetWeight (charPlaq SU2Group su2FundRep) 1 t su2NegOne
        (fun _ : Link4D N ↦ 1) ≠
      combSheetWeight (charPlaq SU2Group su2FundRep) 1 t 1
        (fun _ : Link4D N ↦ 1) :=
  ⟨(basedAxis1Polyakov_and_combSheetWeight_gaugeTransform4D
      (charPlaq_conj SU2Group su2FundRep) 1 t g₀ γ U).2,
    (combSheetWeight_center_eq_plain_and_su2_nonconstant (N := N) t).2 one_ne_zero⟩

/-- `K2`: Exact `(0, 1)`-twisted antipodal sheet annihilation on `SU2Group` (`N 0 = 4`) at
    fixed pin strength `β_pin = 1 / 2` and `β = 2`. -/
theorem kat2_su2_twisted_antipodal_sheet_annihilation
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN0 : N 0 = 4 * 1) :
    combTwoSheetTwistedZ SU2Group (charPlaq SU2Group su2FundRep) 2 (1 / 2)
        N (zAxis1 su2NegOne) ((1 : ℕ) : ZMod (N 0)) ((3 * 1 : ℕ) : ZMod (N 0)) 1 =
      combTwoSheetTwistedZ SU2Group (charPlaq SU2Group su2FundRep) 2 (1 / 2)
        N (zAxis1 su2NegOne) ((1 : ℕ) : ZMod (N 0)) ((3 * 1 : ℕ) : ZMod (N 0)) su2NegOne :=
  combTwoSheetTwistedZ_one_eq_center_involution SU2Group hN0 (le_refl 1)
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep)
    su2NegOne_mem_center su2NegOne_mul_self 2 (1 / 2)

/-- `K3`: Degenerate `β_pin = 0` and `β = 0` checks on `SU2Group` (`t_A ≠ t_B`). -/
theorem kat3_su2_degenerate_pinZero_and_betaZero
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {t_A t_B : ZMod (N 0)} (hne : t_A ≠ t_B) :
    combTwoSheetZ SU2Group (charPlaq SU2Group su2FundRep) 2 0 N t_A t_B su2NegOne =
      wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) 2 N ∧
    combTwoSheetZ SU2Group (charPlaq SU2Group su2FundRep) 0 (1 / 2) N t_A t_B 1 =
      combTwoSheetZ SU2Group (charPlaq SU2Group su2FundRep) 0 (1 / 2) N t_A t_B su2NegOne := by
  have hdeg := combTwoSheetZ_degenerate_pinZero_and_betaZero SU2Group (N := N)
    (continuous_charPlaq SU2Group su2FundRep) (charPlaq_conj SU2Group su2FundRep)
    2 (1 / 2) (zAxis1 su2NegOne) t_A t_B su2NegOne
  exact ⟨hdeg.1, hdeg.2.2 hne su2NegOne_mem_center su2NegOne_mul_self⟩


end Aperanton.AntipodalBasedPolyakovCombProbe
