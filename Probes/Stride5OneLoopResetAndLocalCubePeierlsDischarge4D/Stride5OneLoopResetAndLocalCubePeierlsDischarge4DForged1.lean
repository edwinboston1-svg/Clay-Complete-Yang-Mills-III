/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D

set_option autoImplicit false

-- Forged1 (`Rule 15.6` `ymExpect4D` hypothesis bend, unbent copy `unbent_forged1` in `Probe.lean`):
-- Relaxes `slrpPeierlsBetaMin 2 2 4 ≤ β` to `0 ≤ β` in `SLRP1a.2.1` on `SUNGroup 2`, `boxFull4D 2`.
-- Refuted at `β = 0` by `SLRP4` (`4^1 * ymExpect4D ... 0 ... ≥ 2 > 1 = exp(0)`). Fails in row app.
namespace Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D.Forged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D
open Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D

theorem forged1_peierls_without_betaMin
    (β : ℝ) (hβ : (0 : ℝ) ≤ β) :
    (4 : ℝ) ^ (1 : ℕ) *
      ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq β (boxFull4D 2)
        ((roughPlaqAnimalEvent4D (sunFaithfulGaugeCarrier 2 le_rfl) 2
          {(0, plane01_4D)}).indicator fun _ ↦ (1 : ℝ)) ≤
      Real.exp (-((2 / 48) * β * ((1 : ℕ) : ℝ))) :=
  peierls_plaqAnimal_and_summedCluster_exp_le_evenBox.2.1
    (sunFaithfulGaugeCarrier 2 le_rfl) (fun _ ↦ 2) (fun μ ↦ by fin_cases μ <;> rfl)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (1 : ℝ) ≤ 4) hβ
    {(0, plane01_4D)} (Finset.card_singleton _).ge

end Aperanton.Stride5OneLoopResetAndLocalCubePeierlsDischarge4D.Forged1
