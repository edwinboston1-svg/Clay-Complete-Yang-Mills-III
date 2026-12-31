/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D

/-!
# Positive probe (`K1`–`K4`) for `Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D`

- `K1`: `PTWV5`, the bound on the swap defect of `SU2Group` from the neutral sector and the
  twist ratios, restated and applied.
- `K2`: `PTWV5`, the form of `(UNB)` in the two inputs, restated and applied.
- `K3`: known answer: `3 / 5 < exp (-(1 / 2))`.
- `K4`: typed references to the theorems stated for every group.
-/

set_option autoImplicit false

namespace Aperanton.PeriodicTwistWalshAndThickVortexStiffness4DProbe

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SectorPurity Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D

noncomputable section

/-- `K1`: the bound on the swap defect of `SU2Group`. -/
theorem probe_k1_su2_defect
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {ε y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hB : SectorCold (secH SU2Group su2FundRep β L su2Twist)
      (secF SU2Group su2FundRep β L su2Twist) 0 ε)
    (hrat : ∀ a : SU2Twists,
      (1 - y) * wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) ≤
        Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D L) (su2Twist a)) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β L ≤ ε - 2 * Real.log (1 - y) :=
  su2_swapDefect4D_le_of_neutralCold_of_twistRatio_ge hβ L hy0 hy1 hB hrat

/-- `K2`: the form of `(UNB)` in the two inputs. -/
theorem probe_k2_su2_unb
    (h : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧ ∃ (L : ℕ) (ε y : ℝ), 0 ≤ y ∧ y < 1 ∧
      ε - 2 * Real.log (1 - y) ≤ 1 / 80 ∧
      SectorCold (secH SU2Group su2FundRep β (L + 1) su2Twist)
        (secF SU2Group su2FundRep β (L + 1) su2Twist) 0 ε ∧
      ∀ a : SU2Twists,
        (1 - y) * wilsonPartition4D SU2Group (charPlaq SU2Group su2FundRep) β
            (boxHalf4D (L + 1)) ≤
          Zt SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D (L + 1)) (su2Twist a)) :
    Aperanton.UnboundedCold.UnboundedCold
      (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
  su2_unboundedCold_of_neutralCold_and_twistRatio h

/-- `K3`: a known answer. -/
theorem probe_k3_known_answer : (3 / 5 : ℝ) < Real.exp (-(1 / 2)) :=
  three_fifths_lt_exp_neg_half

/-- `K4`: typed references to the theorems stated for every group. -/
theorem probe_k4_refs : True := by
  have _ := @sector_zero_eq_avg.{0, 0}
  have _ := @walsh_hadamard_vacuum_sector_weight_eq.{0, 0}
  have _ := @fluxSum_le_of_twistRatio_ge.{0, 0}
  have _ := @twistRatio_ge_of_fluxSum_le.{0, 0}
  have _ := @fluxSum_tendsto_zero_of_twistRatio_tendsto_one.{0, 0}
  have _ := @swapDefect4D_le_of_neutralCold_of_twistRatio_ge.{0, 0}
  trivial

end

end Aperanton.PeriodicTwistWalshAndThickVortexStiffness4DProbe
