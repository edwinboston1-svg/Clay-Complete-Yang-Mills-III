/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

/-!
# Probe of `Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D` (`ASGK1`–`ASGK4`)
-/

set_option autoImplicit false

namespace Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DProbe

open MeasureTheory Set
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.UnboundedCold
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.Klitys
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.KlineBlockStepToGradedKPDressedEntrance4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D

/-- P1 (`ASGK1`): Concrete `#P1 SU(3)` `x₀ ↔ x₁` connected `ymCov4D` identity on `boxFull4D 4`
and `SU(2)` `3 + 3` electric-magnetic `defectSlope` decomposition. -/
theorem p1_su3_cov_and_su2_slope_split (β : ℝ) (d : ZMod 8) :
    ymCov4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β (boxFull4D 4)
        (timeSlice23Obs (charPlaq (SUNGroup 3) (sunFundRep 3)) 4 0)
        (timeSlice23Obs (charPlaq (SUNGroup 3) (sunFundRep 3)) 4 d) =
      ymCov4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) β (boxFull4D 4)
        (space1Slice23Obs (charPlaq (SUNGroup 3) (sunFundRep 3)) 4 0)
        (space1Slice23Obs (charPlaq (SUNGroup 3) (sunFundRep 3)) 4 d) ∧
    defectSlope (charPlaq (SUNGroup 2) (sunFundRep 2)) β 2 =
      48 * (2 : ℝ) ^ 4 *
        ((ymExpect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β (boxHalf4D 2)
            (fun U ↦ charPlaq (SUNGroup 2) (sunFundRep 2)
              (plaquetteHolonomy4D U (0, plane01_4D))) -
          ymExpect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β (boxFull4D 2)
            (fun U ↦ charPlaq (SUNGroup 2) (sunFundRep 2)
              (plaquetteHolonomy4D U (0, plane01_4D)))) +
         (ymExpect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β (boxHalf4D 2)
            (fun U ↦ charPlaq (SUNGroup 2) (sunFundRep 2)
              (plaquetteHolonomy4D U (0, plane23_4D))) -
          ymExpect4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) β (boxFull4D 2)
            (fun U ↦ charPlaq (SUNGroup 2) (sunFundRep 2)
              (plaquetteHolonomy4D U (0, plane23_4D))))) := by
  have ha := asgk_su2_su3_axisSwap_toron_and_balabanTail_anchor
  exact ⟨ha.1 β 4 d, ha.2.1 β 2⟩

/-- P2 (`ASGK2`): Concrete 6-plane Brillouin-zone dipole cancellation `= 3`, `SU(2)` vs
Bhanot–Creutz curvature sign flip, and `SU(3)` (`dim_g = 8`) `t = 0` refutation vs `∫_0^1`
interval integral. -/
theorem p2_dipole_toron_and_logConcave :
    freeSixPlanePlaqSymbol ![1, 2, 3, 4] = 3 ∧
    su2MixedPlaqLogCurv 0 (1 / 2) ≤ -1 ∧
    0 < su2MixedPlaqLogCurv 1 0 ∧
    (∃ k : ℕ, 1000 * ((k : ℝ) + 1) / ((2 ^ k * 1 : ℕ) : ℝ) ^ 7 <
      electricToronSeamCov 1 8 4 (2 ^ k * 1) 2 0) ∧
    (∫ t in (0 : ℝ)..1, electricToronSeamCov 1 8 4 2 2 t) =
      1 / (32 * (2 : ℝ) ^ 2 * (2 : ℝ) ^ 6 * (4 : ℝ)) := by
  have ha := asgk_su2_su3_axisSwap_toron_and_balabanTail_anchor
  refine ⟨ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1,
    electricToronSeamCov_tZero_refutes_L7_and_integral_recovers_L7.1 4
      one_ne_zero (by decide) (by norm_num) le_rfl 1000,
    ha.2.2.2.2.2.1 2 4 2 (by decide)⟩

/-- P3 (`ASGK3`): Concrete `#P1 SU(3)` `KlineCoarseSymanzikKPMatchHyp → KlineGradedKPEntranceHyp ∧
UnboundedCold`. -/
theorem p3_su3_coarseMatch_to_unboundedCold
    (hm : KlineCoarseSymanzikKPMatchHyp (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2))) :
    KlineGradedKPEntranceHyp (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) ∧
    UnboundedCold (swapDefect4D (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).wilsonPlaq) ∧
    UnboundedCold (cubicDefect (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)).rep) :=
  klineGradedKPEntrance_and_unboundedCold_of_coarseSymanzikKPMatch
    (sunFaithfulGaugeCarrier 3 (Nat.le_succ 2)) hm

/-- P4 (`ASGK3` & `ASGK4`): Unconditional `SU(3)` Bałaban tail `≤ 1 / 2881` at `β = 10`, `a = 0`
kernel identity, and `SO(3)` topology guard. -/
theorem p4_su3_balaban_tail_and_zeroWire :
    (3888 * ((2 * 1 : ℕ) : ℝ) ^ 4) * (carrierRateConst 3 * (10 : ℝ) ^ 144) *
      Real.exp (-((10 : ℝ) * klineBalabanEpsilon4D 3 1 10)) ≤ 1 / 2881 ∧
    (∀ (U : Link4D (boxFull4D 3) → SUNGroup 2) (V : Link4D (boxFull4D 1) → SUNGroup 2),
      klineGlobalBlockKer4D (SUNGroup 2) (charPlaq (SUNGroup 2) (sunFundRep 2)) 0 U V = 1) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  have ha := asgk_su2_su3_axisSwap_toron_and_balabanTail_anchor
  exact ⟨ha.2.2.2.2.2.2.1 1 (by decide) (by norm_num),
    ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2⟩

end Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4DProbe
