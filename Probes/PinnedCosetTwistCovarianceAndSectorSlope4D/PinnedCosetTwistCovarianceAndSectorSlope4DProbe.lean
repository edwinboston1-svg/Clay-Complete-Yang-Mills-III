/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D

/-!
# Positive Probe (`PCTC1`–`PCTC4c`) for `Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D`

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe Aperanton.DefectSlopeLocalShift4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.ColdBoxSectorMeans4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.Klitys Aperanton.MidpointLocalShiftUnwrapping4D
open Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D

/-- `PCTC1` & `PCTC2`: `SU2Group` positivity and `twRatio` covariance identity on `cube4 4`. -/
theorem pctc1_pctc2_su2_probe (β : ℝ) (ζ : Plaquette4D (cube4 4) → SU2Group)
    (U : Link4D (cube4 4) → SU2Group) :
    0 < pinnedCosetTwistRatio SU2Group (⊥ : Subgroup SU2Group) (sitePlaqLinks4D 0)
      (charPlaq SU2Group su2FundRep) β ζ U ∧
    ymCov4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 4)
        (twRatio (charPlaq SU2Group su2FundRep) β ζ)
        (sitePlaqSum SU2Group (charPlaq SU2Group su2FundRep) 0) =
      ymCov4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 4)
        (pinnedCosetTwistRatio SU2Group (⊥ : Subgroup SU2Group) (sitePlaqLinks4D 0)
          (charPlaq SU2Group su2FundRep) β ζ)
        (sitePlaqSum SU2Group (charPlaq SU2Group su2FundRep) 0) :=
  ⟨pinnedCosetTwistRatio_pos SU2Group (⊥ : Subgroup SU2Group) (sitePlaqLinks4D 0)
      (charPlaq SU2Group su2FundRep) β ζ U,
    ymCov4D_twRatio_eq_pinnedCosetTwistRatio SU2Group (⊥ : Subgroup SU2Group) (sitePlaqLinks4D 0)
      (continuous_charPlaq SU2Group su2FundRep) β ζ
      (continuous_sitePlaqSum SU2Group (continuous_charPlaq SU2Group su2FundRep) 0)
      (sitePlaqSum_pinnedLinkAct_eq SU2Group (charPlaq SU2Group su2FundRep) 0)⟩

/-- `PCTC3a` & `PCTC3b`: Real deficit identity and `SU2Group` `L¹` bound at `η = 1`, `χ ≡ 1`. -/
theorem pctc3_su2_probe (x β : ℝ) :
    |x - 1| = (x - 1) + 2 * max (1 - x) 0 ∧
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 4)
        (fun U ↦ |pinnedCosetTwistRatio SU2Group (⊥ : Subgroup SU2Group) (sitePlaqLinks4D 0)
          (charPlaq SU2Group su2FundRep) β (timeTwist 0 (1 : Fin 4 → SU2Group)) U - 1|) ≤
      2 * (1 : ℝ) + 2 * ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) β (cube4 4)
        (fun _ ↦ 1 - (1 : ℝ)) := by
  refine ⟨abs_sub_one_eq_sub_one_add_two_max x,
    ymExpect4D_abs_pinnedCosetTwistRatio_sub_one_le SU2Group (⊥ : Subgroup SU2Group)
      (n := 2) (by decide : cube4 4 0 = 2 * 2) (by decide : 0 < 2) (sitePlaqLinks4D 0)
      (continuous_charPlaq SU2Group su2FundRep)
      (charPlaq_conj SU2Group su2FundRep) (charPlaq_inv SU2Group su2FundRep)
      β 1 (fun _ ↦ Subgroup.one_mem _) (χ := fun _ ↦ 1)
      continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) zero_le_one fun U ↦ ?_⟩
  have hpos := pinnedCosetTwistRatio_pos SU2Group (⊥ : Subgroup SU2Group) (sitePlaqLinks4D 0)
    (charPlaq SU2Group su2FundRep) β (timeTwist 0 (1 : Fin 4 → SU2Group)) U
  linarith

/-- `PCTC4a` & `PCTC4b`: `SU2Group` neutral-sector shift bound on `L = 2` with `su2Twist`. -/
theorem pctc4_su2_probe (β : ℝ) :
    localShift (G := SU2Group) (charPlaq SU2Group su2FundRep) β 2 ≤
      (sectorMean SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D 2) su2Twist
          (0 : AddChar SU2Twists ℂ) (sitePlaqSum SU2Group (charPlaq SU2Group su2FundRep) 0) -
        sectorMean SU2Group (charPlaq SU2Group su2FundRep) β (boxFull4D 2) su2Twist
          (0 : AddChar SU2Twists ℂ) (sitePlaqSum SU2Group (charPlaq SU2Group su2FundRep) 0)) +
      (∑ a : SU2Twists, |ymCov4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D 2)
          (twRatio (charPlaq SU2Group su2FundRep) β (timeTwist 0 (su2Twist a)))
          (sitePlaqSum SU2Group (charPlaq SU2Group su2FundRep) 0)|) +
      (∑ a : SU2Twists, |ymCov4D SU2Group (charPlaq SU2Group su2FundRep) β (boxFull4D 2)
          (twRatio (charPlaq SU2Group su2FundRep) β (timeTwist 0 (su2Twist a)))
          (sitePlaqSum SU2Group (charPlaq SU2Group su2FundRep) 0)|) :=
  localShift_le_neutralShift_add_twistCovs SU2Group
    (continuous_charPlaq SU2Group su2FundRep) β (L := 2) su2Twist_zero

end Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4DProbe
