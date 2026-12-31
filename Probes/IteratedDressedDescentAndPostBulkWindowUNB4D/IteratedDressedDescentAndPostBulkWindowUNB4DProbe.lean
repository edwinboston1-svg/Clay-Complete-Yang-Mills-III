/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D

/-!
# Probe of `Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D` (`IDDP1`–`IDDP4`)
-/

set_option autoImplicit false

namespace Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4DProbe

open MeasureTheory Set Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.UnboundedCold
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D
open Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4D

/-- P1 (`IDDP1`): Concrete `SU(2)` vs `SO(3)` center-blindness and `#P1 SU(3)` (`β = 120 ≥ 108`)
volume-free center-core union suppression `≤ exp(-27)`. -/
theorem p1_su2_so3_and_su3_postBulk_centerCore :
    so3AdjointPlaq su2CenterNegOne = so3AdjointPlaq 1 ∧
    wilsonProb4D SU2Group (charPlaq SU2Group su2FundRep) 30 (boxFull4D 2)
      {U | charPlaq SU2Group su2FundRep (plaquetteHolonomy4D U (0, plane01_4D)) ≤ 0} ≤
      Real.exp (-10) ∧
    wilsonProb4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) 120 (boxFull4D 2)
      {U | ∃ z ∈ Subgroup.center (SUNGroup 3), z ≠ 1 ∧
        (3 : ℝ) - charPlaq (SUNGroup 3) (sunFundRep 3)
          (z⁻¹ * plaquetteHolonomy4D U (0, plane01_4D)) ≤ 1 / 150} ≤ Real.exp (-27) := by
  have ha := iddp_su2_su3_postBulk_foils_and_descent_anchor
  exact ⟨ha.1, ha.2.1 le_rfl, (ha.2.2.2.2.1 (by norm_num)).2⟩

/-- P2 (`IDDP2` & `IDDP3b`): Concrete `62.41(2)` single-step ratio-`3` Dobrushin violation and
super-exponential ratio-`3` wrapping-polymer sum `≤ 1 / 720`. -/
theorem p2_singleStep_violation_and_wrapping_sum (k : ℕ) :
    1 / 2 < gradedKPDobrushinAlpha 3 1 0 0 (1 / 2) ∧
    ∑ m ∈ Finset.range k,
      32 * ((2 * (3 ^ m * 1) : ℕ) : ℝ) ^ 4 *
        ((1 : ℝ) * (1 / 2 : ℝ) ^ (3 ^ m * ratio3WrappingPolymerCutoff 1 1 (1 / 2) + 1) /
          (1 - (1 / 2 : ℝ))) ≤ 1 / 720 := by
  have ha := iddp_su2_su3_postBulk_foils_and_descent_anchor
  exact ⟨ha.2.2.2.2.2.1 0 0 (1 / 2) le_rfl (by norm_num) (by norm_num),
    ha.2.2.2.2.2.2.1 k⟩

/-- P3 (`IDDP3c`): Concrete `#P1 SU(3)` iterated dressed descent + compact post-bulk window ->
`UnboundedCold`. -/
theorem p3_su3_iteratedDescent_to_unboundedCold
    (S : KlineIteratedDressedDescentSystem (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)))
    (hcold : CompactPostBulkDressedColdHyp S) :
    UnboundedCold (swapDefect4D (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq) ∧
    UnboundedCold (cubicDefect (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).rep) :=
  (unboundedCold_of_iteratedDressedDescent_and_postBulkWindow
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) S).2 hcold

/-- P4 (`IDDP3a` & `IDDP4`): Concrete `5D` UV coupling run-up and `SO(3)` topology guard. -/
theorem p4_fiveDim_runup_and_so3_guard :
    StrictMono (fiveDimClassicalIterCoupling 1 2) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  have ha := iddp_su2_su3_postBulk_foils_and_descent_anchor
  exact ⟨ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2⟩

end Aperanton.IteratedDressedDescentAndPostBulkWindowUNB4DProbe
