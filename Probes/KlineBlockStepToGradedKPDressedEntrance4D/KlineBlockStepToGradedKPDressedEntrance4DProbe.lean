/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KlineBlockStepToGradedKPDressedEntrance4D

/-!
# Probe of `Aperanton.KlineBlockStepToGradedKPDressedEntrance4D` (`KBGD1`–`KBGD4`)
-/

set_option autoImplicit false

namespace Aperanton.KlineBlockStepToGradedKPDressedEntrance4DProbe

open MeasureTheory Set
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.UnboundedCold
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.KlineBlockStepToGradedKPDressedEntrance4D

/-- P1 (`KBGD1`): Concrete `SU(3)` `klineDressedSaddleRef4D` normalization over `Ω_sf(1)` on
`(boxFull4D 3, boxFull4D 1)` (`q_fluct = 1`, zero polymer hierarchy). -/
theorem p1_su3_saddle_ref_integral_identity (c_bulk β_eff c_rect : ℝ)
    (V : Link4D (boxFull4D 1) → SUNGroup 3) :
    (∫ U in klineSmallFieldEvent4D (SUNGroup 3) (sunFundRep 3) (N := boxFull4D 3) 1,
        klineDressedSaddleRef4D (SUNGroup 3) (sunFundRep 3)
          (N := boxFull4D 3) (M := boxFull4D 1) c_bulk β_eff c_rect 1 2
          (fun _ _ ↦ 0) (fun _ _ ↦ 1) V U ∂(linkHaar4D (SUNGroup 3) (boxFull4D 3))) =
      klineCoarseSaddleTarget4D (SUNGroup 3) (sunFundRep 3) c_bulk β_eff c_rect 2
        (fun _ _ ↦ 0) V :=
  (klineDressedSaddleRef4D_pos_gaugeInv_and_klnl3_sandwich (SUNGroup 3) (sunFundRep 3)
    (N := boxFull4D 3) (M := boxFull4D 1) 1 1 c_bulk β_eff c_rect (by norm_num : (0 : ℝ) < 1) 2
    (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ ↦ continuous_const) (fun _ _ _ ↦ zero_lt_one)
    V).2.2.2.1

/-- P2 (`KBGD3`): Concrete `#P1 SU(3)` `KlineGradedKPEntranceHyp → UnboundedCold` on both
`swapDefect4D` and `cubicDefect`. -/
theorem p2_su3_unboundedCold_of_entrance
    (hent : KlineGradedKPEntranceHyp (sunFaithfulGaugeCarrier 3 (by decide))) :
    UnboundedCold (swapDefect4D (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq) ∧
    UnboundedCold (cubicDefect (SUNGroup 3)
      (sunFaithfulGaugeCarrier 3 (by decide)).rep) :=
  unboundedCold_of_klineGradedKPEntrance (sunFaithfulGaugeCarrier 3 (by decide)) hent

/-- P3 (`KBGD2` & `KBGD4`): Unconditional `SU(2)`/`SU(3)` strong-coupling cold base at `L = 512`,
`SU(3)` `β = 2` large-field tail bound, `ε = -1` empty-event foil, and `SO(3)` topology guard. -/
theorem p3_su2_su3_unconditional_anchor :
    0 < ((linkHaar4D (SUNGroup 3) (boxHalf4D 1536))
      (klineSmallFieldEvent4D (SUNGroup 3) (sunFundRep 3) 1)).toReal ∧
    |dressedSwapDefect4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) (1 / 200) (-1 / 2000)
      512 (localPatchAction4D (N := boxHalf4D 512) (gradedKPPatchPotential 2 (fun _ _ ↦ 0)))
      (localPatchAction4D (N := boxFull4D 512) (gradedKPPatchPotential 2 (fun _ _ ↦ 0)))| ≤
      1 / 160 ∧
    ((∫ V' : Link4D (boxHalf4D 2) → SUNGroup 3,
        klineLargeFieldEffBoltzmann4D (SUNGroup 3) (sunFundRep 3)
          (N := boxHalf4D 6) 2 1 1 V'
          ∂(linkHaar4D (SUNGroup 3) (boxHalf4D 2))) /
      wilsonPartition4D (SUNGroup 3) (charPlaq (SUNGroup 3) (sunFundRep 3)) 2 (boxHalf4D 6) ≤
      (3888 * ((2 * 1 : ℕ) : ℝ) ^ 4) * (carrierRateConst 3 * (2 : ℝ) ^ 144) *
        Real.exp (-(1 * 1 : ℝ))) ∧
    klineSmallFieldEvent4D (SUNGroup 2) (sunFundRep 2) (N := boxFull4D 1) (-1) = ∅ ∧
    ¬ SimplyConnectedSpace (SONGroup 3) := by
  have ha := kbgd_su2_su3_strongCoupling_and_all20_tail_anchor
  refine ⟨ha.2.1, ha.2.2.2.1 (1 / 200) (-1 / 2000) (by norm_num) (by norm_num)
      (fun _ _ ↦ 0) (fun _ _ ↦ continuous_const) (fun _ _ _ ↦ by norm_num),
    ha.2.2.2.2.1 1 (β := 2) (θ := 1) 1 1 (by norm_num) (by norm_num) (by norm_num),
    ha.2.2.2.2.2.1, ha.2.2.2.2.2.2⟩

end Aperanton.KlineBlockStepToGradedKPDressedEntrance4DProbe
