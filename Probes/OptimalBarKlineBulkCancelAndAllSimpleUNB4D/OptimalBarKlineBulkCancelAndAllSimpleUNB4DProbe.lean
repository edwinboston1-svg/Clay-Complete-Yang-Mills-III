/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4D

/-!
# Positive Probe (`OBKB1`–`OBKB4`) for `Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4D`

Instantiates `OBKB1`–`OBKB4` unconditionally on `SU(2)` (`SUNGroup 2`) and `SU(3)` (`SUNGroup 3`).

## What this file does not prove

Probe instantiation only; `(UNB)` is not proved and `hoffB` is not proved.
-/

set_option autoImplicit false

namespace Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4DProbe

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.NonlinearL3KLineLinkHaarBlockStep4D
open Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4D

/-- Concrete `SU(3)` (`SUNGroup 3`) unconditional instantiation of `OBKB1c` and `OBKB4b`. -/
theorem probe_su3_bar45_and_kline_largeField_tail :
    Fintype.card (Plaquette4D (boxFull4D 4)) = 2 * Fintype.card (Plaquette4D (boxHalf4D 4)) ∧
    swapDefect4D (SUNGroup 3)
        (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq
        (1 / 2000) 1 ≤ 1 / 45 ∧
    swapDefect4D (SUNGroup 3)
        (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq
        (1 / 2000) 16 ≤ 1 / 80 ∧
    (∫ V' : Link4D (boxFull4D 2) → SUNGroup 3,
      klineLargeFieldEffBoltzmann4D (SUNGroup 3)
        (sunFaithfulGaugeCarrier 3 (by decide)).rep
        (N := boxFull4D (3 * 2)) 2 1 (1 / 2) V'
        ∂(linkHaar4D (SUNGroup 3) (boxFull4D 2))) /
        wilsonPartition4D (SUNGroup 3)
          (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq 2 (boxFull4D (3 * 2)) ≤
      (96 * ((3 * 2 : ℕ) : ℝ) ^ 4) *
        (carrierRateConst 3 * (2 : ℝ) ^ (3 * 3 * 16)) * Real.exp (-(1 * (1 / 2 : ℝ))) := by
  have hmain := unconditional_bar45_and_allSimple_klineTail_4D (SUNGroup 3)
    (sunIsCompactConnectedSimpleLieGroup 3 (by decide))
    (sunFaithfulGaugeCarrier 3 (by decide))
  have hdim : (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).repDim = 3 := rfl
  have hβle : (1 / 2000 : ℝ) ≤
      1 / (430 * ((sunIsCompactConnectedSimpleLieGroup 3 (by decide)).repDim : ℝ)) := by
    rw [hdim]; norm_num
  obtain ⟨hc45, hc16⟩ := hmain.1 (by norm_num : (0 : ℝ) ≤ 1 / 2000) hβle
  exact ⟨(card_plaq_and_link_full_eq_two_half 4).1, hc45, hc16,
    hmain.2 2 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete `SU(2)` card doubling check from `OBKB1c` (`card_plaq_and_link_full_eq_two_half`). -/
theorem probe_su2_link_card_double :
    Fintype.card (Link4D (boxFull4D 8)) = 2 * Fintype.card (Link4D (boxHalf4D 8)) :=
  (card_plaq_and_link_full_eq_two_half 8).2

end Aperanton.OptimalBarKlineBulkCancelAndAllSimpleUNB4DProbe
