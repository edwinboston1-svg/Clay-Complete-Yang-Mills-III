/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NeutralDefectLevelSplitAndLandauSlope4D
import Aperanton.CentreFluxSU2Sectors4D

/-!
# Positive Probe (`NDLS1`–`NDLS4b`) for `Aperanton.NeutralDefectLevelSplitAndLandauSlope4D`

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.NeutralDefectLevelSplitAndLandauSlope4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.ContinuumRungBridge4D
open Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.NeutralDefectLevelSplitAndLandauSlope4D

/-- `NDLS1a`, `NDLS1b`, & `NDLS1c`: Concrete `SU2Group` sandwich and quadratic `fluxSum` bound. -/
theorem ndls1_su2_probe :
    fluxSum SU2Group (charPlaq SU2Group su2FundRep) 0 (boxFull4D 2) su2Twist ≤
      Real.exp (neutralDefect SU2Group (charPlaq SU2Group su2FundRep) 0 2 su2Twist) *
        (fluxSum SU2Group (charPlaq SU2Group su2FundRep) 0 (boxHalf4D 2) su2Twist) ^ 2 ∧
    neutralDefect SU2Group (charPlaq SU2Group su2FundRep) 0 2 su2Twist ≤
      swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) 0 2 ∧
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) 0 2 ≤
      neutralDefect SU2Group (charPlaq SU2Group su2FundRep) 0 2 su2Twist +
        2 * fluxSum SU2Group (charPlaq SU2Group su2FundRep) 0 (boxHalf4D 2) su2Twist := by
  have h0_le_log2 : swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) 0 2 ≤ Real.log 2 := by
    rw [swapDefect4D_beta_zero]
    exact (Real.log_pos one_lt_two).le
  exact ⟨fluxSum_boxFull_le_exp_neutralDefect_mul_sq SU2Group su2FundRep le_rfl 2
      (fun a _ ↦ su2Twist_mem_center a _) su2Twist_ρ su2Eta_pm su2Eta_add,
    neutralDefect_le_swapDefect4D_of_le_log_two SU2Group su2FundRep le_rfl 2
      su2Twist_zero (fun a _ ↦ su2Twist_mem_center a _) su2Twist_ρ su2Eta_pm su2Eta_add h0_le_log2,
    swapDefect4D_le_neutralDefect_add_two_fluxSum_half SU2Group su2FundRep le_rfl 2
      su2Twist_zero su2Twist_mem_center su2Twist_ρ su2Eta_pm su2Eta_add⟩

/-- `NDLS2` & `NDLS3`: `SU2Group` specific-heat convexity and curvature bound at `β = 1`, `L = 2`.
-/
theorem ndls2_ndls3_su2_probe :
    0 ≤ sectorSpecificHeat SU2Group (charPlaq SU2Group su2FundRep) 1 (boxHalf4D 2) su2Twist ∧
    neutralCurvature SU2Group (charPlaq SU2Group su2FundRep) 1 2 su2Twist ≤
      2 * (48 * (2 : ℝ) * (2 : ℝ) ^ 4) ^ 2 :=
  ⟨(sectorSpecificHeat_bounds SU2Group (continuous_charPlaq SU2Group su2FundRep)
      (by norm_num : (0 : ℝ) ≤ 2) (abs_charPlaq_le_dim SU2Group su2FundRep)
      1 (boxHalf4D 2) su2Twist).1,
    neutralCurvature_le_two_mul_fortyeight_sq SU2Group (continuous_charPlaq SU2Group su2FundRep)
      (by norm_num : (0 : ℝ) ≤ 2) (abs_charPlaq_le_dim SU2Group su2FundRep)
      1 2 su2Twist⟩

/-- `NDLS3b` & `NDLS4b`: Concrete `SU(2)` Landau square-root slope bound and constant-flux
    `(UNB)` bridge. -/
theorem ndls3b_and_ndls4b_su2_probe {β : ℝ} (hβ : 0 < β)
    (hwin : Real.sqrt (neutralDefect SU2Group (charPlaq SU2Group su2FundRep) β 2 su2Twist) ≤
      48 * (2 : ℝ) * (2 : ℝ) ^ 4 * β)
    (hslope_neut : ∀ (k N : ℕ) [NeZero N] (b : ℝ),
      N = 2 ^ k * 2 →
      lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N ≤ b →
      neutralDefect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        b N su2Twist ≤ 19 / 1500 →
      neutralSlope SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        b N su2Twist ≤ Real.exp b * ((k : ℝ) + 1))
    (hflux_const : ∀ (k N : ℕ) [NeZero N] (b : ℝ),
      N = 2 ^ k * 2 →
      lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup N ≤ b →
      neutralDefect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        b N su2Twist ≤ 19 / 1500 →
      fluxSum SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        b (boxHalf4D N) su2Twist ≤ 1 / 3000) :
    neutralSlope SU2Group (charPlaq SU2Group su2FundRep) β 2 su2Twist ≤
      96 * (2 : ℝ) * (2 : ℝ) ^ 4 *
        Real.sqrt (neutralDefect SU2Group (charPlaq SU2Group su2FundRep) β 2 su2Twist) ∧
    UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) := by
  have hρ_su2 : ∀ a (b : Fin 3),
      su2IsCompactConnectedSimpleLieGroup.carrier.rep.ρ (su2Twist a (Fin.succ b)) =
        ((su2Eta a b : ℝ) : ℂ) •
          (1 : Matrix (Fin su2IsCompactConnectedSimpleLieGroup.repDim)
            (Fin su2IsCompactConnectedSimpleLieGroup.repDim) ℂ) := su2Twist_ρ
  exact ⟨neutralSlope_le_sqrt_neutralDefect SU2Group two_pos su2FundRep hβ 2
      (fun a _ ↦ su2Twist_mem_center a _) su2Twist_ρ su2Eta_pm su2Eta_add hwin,
    unboundedCold_of_neutralSlope_and_const_flux SU2Group su2IsCompactConnectedSimpleLieGroup
      two_pos su2Twist_zero su2Twist_mem_center hρ_su2 su2Eta_pm su2Eta_add Real.continuous_exp
      hslope_neut hflux_const⟩

end Aperanton.NeutralDefectLevelSplitAndLandauSlope4DProbe
