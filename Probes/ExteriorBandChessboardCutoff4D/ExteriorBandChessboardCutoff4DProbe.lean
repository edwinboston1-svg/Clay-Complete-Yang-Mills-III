/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExteriorBandChessboardCutoff4D

/-!
# Positive Probe (`EBC1`–`EBC5`) for `Aperanton.ExteriorBandChessboardCutoff4D`

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.ExteriorBandChessboardCutoff4DProbe

open Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.ExteriorBandChessboardCutoff4D

noncomputable section

private def su2Carrier : FaithfulGaugeCarrier SU2Group 2 :=
  sunFaithfulGaugeCarrier 2 le_rfl

/-- `EBC1`–`EBC3`: Ramp, exterior invariance, rough-density vanishing, and `6 * R ^ 4` count. -/
theorem ebc1_ebc2_ebc3_su2_probe
    {U₁ U₂ : Link4D (cube4 12) → SU2Group}
    (hU : ∀ e : Link4D (cube4 12), ¬ ballLinkPred 12 2 0 e → U₁ e = U₂ e) :
    unitRamp (1 / 4 : ℝ) = 1 ∧
    unitRamp (3 / 2 : ℝ) = 0 ∧
    extBandCutoff su2Carrier (1 / 10) (1 / 10) 12 2 5 U₁ =
      extBandCutoff su2Carrier (1 / 10) (1 / 10) 12 2 5 U₂ ∧
    6 * 2 ^ 4 ≤ (extBandPlaqs 12 2 (2 + 1 + 2)).card :=
  ⟨unitRamp_of_le_half (by norm_num),
   unitRamp_of_one_le (by norm_num),
   extBandCutoff_congr_exterior su2Carrier (1 / 10) (1 / 10) hU,
   six_mul_pow_four_le_card_extBandPlaqs (by omega : 1 ≤ 2) (by omega : 2 * (2 + 2 + 2) ≤ 12)⟩

/-- `EBC4` & `EBC5`: Concrete `SU(2)` extensive chessboard tail and `exp(2 * a)` elimination. -/
theorem ebc4_ebc5_su2_probe :
    (∃ C_rate : ℝ, 1 ≤ C_rate ∧
      ymExpect4D SU2Group su2Carrier.wilsonPlaq 2 (cube4 12)
        (fun U ↦ 1 - extBandCutoff su2Carrier (1 / 10) (1 / 10) 12 2 5 U) ≤
        24 * (C_rate * (2 : ℝ) ^ (8 * Module.finrank ℝ su2Carrier.lieAlg)) ^
            (extBandPlaqs 12 2 5).card *
          Real.exp (-2 * ((1 / 10 : ℝ) * (1 / 10) / 48) *
            ((extBandPlaqs 12 2 5).card : ℝ))) ∧
    (∃ β_star : ℝ, 1 ≤ β_star ∧
      ∀ {β : ℝ}, β_star ≤ β →
      ∀ {n M R : ℕ} [NeZero M], M = 2 * n → 1 ≤ R → 6 * R + 6 ≤ M →
        Real.exp (2 * (5 * (R : ℝ) ^ 4)) *
          (∑ k ∈ Finset.range R, ymExpect4D SU2Group su2Carrier.wilsonPlaq β (cube4 M)
            (fun U ↦ 1 - extBandCutoff su2Carrier (1 / 10) (1 / 10) M
              (R + k + 1) (R + k + 2 + R) U)) ≤ 1) := by
  refine ⟨?_, shellBandCutoff_sum_mul_exp_two_a_le_one_evenBox su2Carrier
    (by norm_num) (by norm_num) (by norm_num)⟩
  obtain ⟨C_rate, hCr1, hE4⟩ := extBandCutoff_one_sub_expect_le_evenBox su2Carrier
  have hcard : 0 < (extBandPlaqs 12 2 5).card := by
    have h6 : 6 * 2 ^ 4 ≤ (extBandPlaqs 12 2 (2 + 1 + 2)).card :=
      six_mul_pow_four_le_card_extBandPlaqs (by omega : 1 ≤ 2) (by omega)
    exact lt_of_lt_of_le (by norm_num : 0 < 6 * 2 ^ 4) h6
  exact ⟨C_rate, hCr1,
    hE4 (n := 6) (M := 12) rfl (by norm_num) (by norm_num) (by norm_num) hcard⟩

end

end Aperanton.ExteriorBandChessboardCutoff4DProbe
