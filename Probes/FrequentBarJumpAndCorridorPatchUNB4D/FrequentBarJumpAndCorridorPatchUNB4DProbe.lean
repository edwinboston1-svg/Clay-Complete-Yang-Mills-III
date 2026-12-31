/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FrequentBarJumpAndCorridorPatchUNB4D

/-!
# Positive Probe (`FBJC1`–`FBJC4`) for `Aperanton.FrequentBarJumpAndCorridorPatchUNB4D`

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.FrequentBarJumpAndCorridorPatchUNB4DProbe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.Peristrophe
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.UnboundedCold Aperanton.UnboundedColdRetype
open Aperanton.Klitys
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.CompactTorusU1DefectAndExitTubeScopedWeld4D
open Aperanton.FrequentBarJumpAndCorridorPatchUNB4D

/-- `FBJC1` & `FBJC3`: Concrete `SU(2)` frequent one-point bar jump and concrete Archimedean
    mesoscopic patch-side existence at `r₀ = 2`. -/
theorem fbjc1_fbjc3_su2_probe
    (hfreq : ∃ᶠ k : ℕ in atTop,
      swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * 4) + (1 / 10 : ℝ))
        (2 ^ k * 4) ≤ 1 / 75) :
    UnboundedCold
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) ∧
    UnboundedCold (cubicDefect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep) ∧
    (∃ m_patch : ℕ, 2 < m_patch ∧
      0 < taperedRoughSetGap4D 2 m_patch (1 / 10)
        (4 * (4 * ((2 + 1 : ℕ) : ℝ) ^ 8) + 10) 1) :=
  ⟨(unboundedCold_of_bar_step_frequently SU2Group su2IsCompactConnectedSimpleLieGroup
      (by norm_num : 0 < 4) (by norm_num : (0 : ℝ) < 1 / 10) hfreq).1,
   (unboundedCold_of_bar_step_frequently SU2Group su2IsCompactConnectedSimpleLieGroup
      (by norm_num : 0 < 4) (by norm_num : (0 : ℝ) < 1 / 10) hfreq).2,
   exists_mesoscopic_patch_side_for_positive_tb_gap (by norm_num : 2 ≤ 2)
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)⟩

/-- `FBJC2` & `FBJC4`: Concrete `SU(2)` (`SUNGroup 2`) four-foil separation (`4D U(1)` compact
    torus, `SO(3)` non-simply-connectedness, `#9 BC*` exclusion vs zero-patch, contrapositive). -/
theorem fbjc2_fbjc4_su2_probe :
    (∀ {β : ℝ}, 1 / (4 * Real.pi) ≤ β → 1 / 80 < u1CompactTorusOSDefect4D 2 4 β) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    (∀ P : PatchLinkIdx 2 → SUNGroup 2,
      |singleSiteAdjointPatch4D (sunFaithfulGaugeCarrier 2 (by decide))
        2 (by decide) (9 / 10) P| ≤ 18 / 5) ∧
    (¬ UnboundedCold
        (swapDefect4D (SUNGroup 2)
          (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq) →
      ∀ᶠ k : ℕ in atTop,
        1 / 75 <
          swapDefect4D (SUNGroup 2)
            (sunIsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq
            (lastColdOf (SUNGroup 2) (sunIsCompactConnectedSimpleLieGroup 2 (by decide))
              (2 ^ k * 4) + (1 / 10 : ℝ))
            (2 ^ k * 4)) := by
  have h := fbjc_four_foil_separation_and_candor_4D (SUNGroup 2)
    (sunIsCompactConnectedSimpleLieGroup 2 (by decide)) (sunFaithfulGaugeCarrier 2 (by decide))
    2 16 (by decide : 2 ≤ 2) (B_Φ := 4) (T_time := 2) (by decide : 1 ≤ 2)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, fun hnot ↦
    h.2.2.2.2.2.2 hnot (by decide : 0 < 4) (by norm_num : (0 : ℝ) < 1 / 10)⟩

end Aperanton.FrequentBarJumpAndCorridorPatchUNB4DProbe
