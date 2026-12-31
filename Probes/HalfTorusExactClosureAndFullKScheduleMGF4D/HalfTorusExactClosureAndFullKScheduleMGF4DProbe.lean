/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive Probe (`HTEC1`–`HTEC4`) for `Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D`

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4DProbe

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
open Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D

/-- `HTEC1`: Sharp antipodal distance `= 4` on `ZMod 8` and identical vanishing of
    `ballCondExpect ... 4 0 (plaqCubeCellField ...) - fieldMean` on `SU(2)`, `cube4 8`. -/
theorem htec1_su2_antipode_and_zero_rem_probe (U : Link4D (cube4 8) → SUNGroup 2) :
    torusCoordDist 8 0 ((8 / 2 : ℕ) : ZMod 8) = 4 ∧
    ballCondExpect (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq 2 8 4 0
      (plaqCubeCellField (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq 0) U -
      fieldMean (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq 2 (cube4 8)
        (plaqCubeCellField (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq) = 0 :=
  ⟨torusCoordDist_antipode_eq_half_side (M := 8) (by decide),
    ballCondExpect_plaqCube_sub_fieldMean_eq_zero_of_half_side_le (SUNGroup 2)
      (continuous_charPlaq (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).rep)
      2 (M := 8) (r := 4) (by decide) U⟩

/-- Concrete `SU(2)` faithful gauge carrier used by the `HTEC2` probe. -/
noncomputable abbrev su2Carrier : FaithfulGaugeCarrier (SUNGroup 2) 2 :=
  sunFaithfulGaugeCarrier 2 (by decide)

/-- `HTEC2`: `M_bad ≤ 1` holds along a sublinear schedule `K m = Nat.sqrt m` (`m ≤ K m` false!). -/
theorem htec2_sqrt_schedule_badTail_probe :
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR : 1 ≤ R),
      ymExpect4D (SUNGroup 2) su2Carrier.wilsonPlaq ((m : ℝ) + 1)
        (cube4 (twoLoopTorusSide 2 Nat.sqrt m))
        (((⋂ j ∈ Finset.range (Aperanton.NestedBallMartingaleMGFAndShellVariance4D.dyadicStepsTo
            R hR (torusSixteenthCutoff 2 Nat.sqrt m)),
          evenCollarBandGoodEvent4D su2Carrier (1 / 4) (twoLoopTorusSide 2 Nat.sqrt m)
            (2 ^ j * R))ᶜ).indicator
            (fun U ↦ Real.exp (((1 : ℝ)⁻¹ * (R : ℝ) ^ 4) *
              |ballCondExpect (SUNGroup 2) su2Carrier.wilsonPlaq ((m : ℝ) + 1)
                  (twoLoopTorusSide 2 Nat.sqrt m) R 0
                  (plaqCubeCellField su2Carrier.wilsonPlaq 0) U -
                fieldMean su2Carrier.wilsonPlaq ((m : ℝ) + 1)
                  (cube4 (twoLoopTorusSide 2 Nat.sqrt m))
                  (plaqCubeCellField su2Carrier.wilsonPlaq)|))) ≤ 1 := by
  have hsqrt_top : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b * b, fun n hn ↦ Nat.le_sqrt.mpr hn⟩
  have hβ_top : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact torusSixteenthCutoff_badTail_eventually_le_one
    su2Carrier (C_sh := 1) (δ_band := 1 / 4)
    zero_lt_one (by norm_num) (M₁ := 2) hsqrt_top hβ_top

/-- `HTEC3` & `HTEC4`: Signature check on `sunIsCompactConnectedSimpleLieGroup 2`. -/
theorem htec3_htec4_check :
    ∃ A_G : ℝ, 1 ≤ A_G := by
  obtain ⟨A_G, hAG, _⟩ :=
    spanningCutSet_hmgf_and_hoffB_allK_zeroCollarHyp
      (sunIsCompactConnectedSimpleLieGroup 2 (by decide))
  exact ⟨A_G, hAG⟩

end Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4DProbe
