/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MinimalLandauParamagneticTuranAndDipoleL2Weld4D

/-!
# Positive KAT & Axiom Probe for `MinimalLandauParamagneticTuranAndDipoleL2Weld4D`
-/

set_option autoImplicit false

namespace Aperanton.MinimalLandauTuranDipoleProbe

open Matrix
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ElectricLatticeChainFormEverySliceRates4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.MinimalLandauParamagneticTuranAndDipoleL2Weld4D

noncomputable section

/-- **K1:** Explicit `SU(2)` 3-4-5 star witness (`|S_para| = 64 / 25`) & `U(1)` vanishing (`= 0`)
    plus zero anti-Hermitian Minimal-Landau divergence. -/
theorem kat1_minimal_landau_and_paramagnetic :
    su2ParamagneticScore4 (fun _ : Fin 4 ↦ (1 : SU2Group)) = 0 ∧
    ∃ U₀ : Fin 4 → SU2Group,
      su2StapleNorm U₀ = 12 / 5 ∧
      |su2ParamagneticScore4 U₀| = 64 / 25 ∧
      ∑ i : Fin 4,
        ((su2MinimalLandauLink U₀ i).1.1 - ((su2MinimalLandauLink U₀ i).1.1)ᴴ) = 0 := by
  obtain ⟨_, hab, U₀, hr, hsp⟩ := su2ParamagneticScore4_gaugeInv_abelianZero_and_su2Nonzero
  refine ⟨hab _ (fun _ ↦ rfl), U₀, hr, hsp,
    (su2_minimalLandau_globalMax_divZero_and_gaugeInv U₀).2.1⟩

/-- **K2:** Pure Wilson `linkLevel` Turán (`β = 1`) vs smooth single-well `vesFoilWeight`
    Turán violation (`-1053 / 44402 < 0`). -/
theorem kat2_wilson_vs_ves_turan :
    0 ≤ (linkLevel 1 1) ^ 2 - linkLevel 2 1 ∧
    (∀ c : ℝ, 1 ≤ vesFoilWeight c) ∧
    ((12 / 149 : ℝ) ^ 2 - (9 / 298 : ℝ) = -1053 / 44402 ∧ (-1053 / 44402 : ℝ) < 0) := by
  refine ⟨(wilson_linkLevel_submul_and_turan one_pos).2,
    vesFoilWeight_pos_strictMonoOn_and_violates_turan.1, by norm_num⟩

/-- **K3:** Concrete `R = 2` check of `tentAnnulus_curl_link_l2_le_inv_pow6_and_pow4` on `W = 0`. -/
theorem kat3_tent_annulus_zero_weight :
    ∑ x ∈ boxZ4 (2 * 2 + 1),
        ((-(bwdDiffZ4 0 (fun _ ↦ (0 : ℝ)) x)) ^ 2 +
          (bwdDiffZ4 1 (fun _ ↦ (0 : ℝ)) x) ^ 2) ≤
      (4802 * (1 : ℝ) ^ 2) * ((2 : ℝ)⁻¹) ^ 6 := by
  exact (tentAnnulus_curl_link_l2_le_inv_pow6_and_pow4 (R := 2) (by decide)
    (fun _ ↦ 0) 0 1 zero_le_one (fun _ _ ↦ by unfold bwdDiffZ4; norm_num)).1


end

end Aperanton.MinimalLandauTuranDipoleProbe
