/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FrequentCompactWindowNeutralFluxUNB4D

/-!
# Positive Probe (`FCWN1`–`FCWN4`) for `Aperanton.FrequentCompactWindowNeutralFluxUNB4D`

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

namespace Aperanton.FrequentCompactWindowNeutralFluxUNB4DProbe

open Filter Set Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSU2Sectors4D
open Aperanton.FrequentCompactWindowNeutralFluxUNB4D

/-- `FCWN1` & `FCWN4`: Concrete `SU(2)` monotonicity, `↔` equivalence, and `β = 0` exact values. -/
theorem fcwn1_fcwn4_su2_probe :
    Monotone (fun k : ℕ ↦ lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * 2)) ∧
    (UnboundedCold (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) ↔
      ∀ {B : ℝ}, 0 < B →
        ∃ δ : ℝ, 0 < δ ∧
          ∃ᶠ k : ℕ in atTop,
            B ≤ lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * 2) ∨
              swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
                (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * 2) + δ)
                (2 ^ k * 2) ≤ 1 / 75) ∧
    fluxSum SU2Group (charPlaq SU2Group su2FundRep) 0 (boxHalf4D 2) su2Twist = 0 ∧
    neutralStepDefect SU2Group (charPlaq SU2Group su2FundRep) 0 2 su2Twist = 0 := by
  have hz := fluxSum_and_neutralStepDefect_beta_zero SU2Group (charPlaq SU2Group su2FundRep)
    (boxHalf4D 2) 2 su2Twist
  exact ⟨monotone_lastColdOf_dyadic SU2Group su2IsCompactConnectedSimpleLieGroup two_pos,
    unboundedCold_iff_frequent_compact_ceiling_step SU2Group
      su2IsCompactConnectedSimpleLieGroup two_pos,
    hz.2.1, hz.2.2⟩

/-- `FCWN2`: Concrete `SU(2)` representation-free neutral + half-box flux bound. -/
theorem fcwn2_su2_bound_probe {β : ℝ} (hβ : 0 ≤ β) :
    swapDefect4D SU2Group (charPlaq SU2Group su2FundRep) β 2 ≤
      neutralStepDefect SU2Group (charPlaq SU2Group su2FundRep) β 2 su2Twist +
        2 * fluxSum SU2Group (charPlaq SU2Group su2FundRep) β (boxHalf4D 2) su2Twist :=
  swapDefect4D_le_neutralStepDefect_add_two_fluxSum_half SU2Group
    (continuous_charPlaq SU2Group su2FundRep)
    (charPlaq_conj SU2Group su2FundRep) (charPlaq_inv SU2Group su2FundRep)
    hβ 2 su2Twist su2Twist_zero su2Twist_add su2Twist_mem_center

/-- `FCWN2b` & `FCWN3`: Concrete `SU(2)` single-point `lastColdOf` doubling step and compact-ceiling
    neutral + half-box flux `(UNB)` weld. -/
theorem fcwn2b_and_fcwn3_su2_probe {δ : ℝ}
    (hb_nn : 0 ≤ lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup 2 + δ)
    (hneut : neutralStepDefect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup 2 + δ) 2 su2Twist ≤ 19 / 1500)
    (hflux : fluxSum SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup 2 + δ) (boxHalf4D 2) su2Twist ≤
      1 / 3000)
    (hsteps : ∀ {B : ℝ}, 0 < B →
      ∃ (J : Set ℕ) (step : ℕ → ℝ),
        (∀ k ∈ J, 0 ≤ step k) ∧
        (∀ k ∈ J,
          lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * 2) < B →
            su2NeutralDefect
                (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * 2) + step k)
                (2 ^ k * 2) ≤ 19 / 1500 ∧
              su2FluxHalf
                (lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 ^ k * 2) + step k)
                (2 ^ k * 2) ≤ 1 / 3000) ∧
        Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, J.indicator step j) atTop atTop) :
    lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup 2 + δ ≤
      lastColdOf SU2Group su2IsCompactConnectedSimpleLieGroup (2 * 2) ∧
    UnboundedCold (swapDefect4D SU2Group (charPlaq SU2Group su2FundRep)) :=
  ⟨(lastColdOf_step_of_target_neutral_and_flux SU2Group su2IsCompactConnectedSimpleLieGroup
      (N := 2) su2Twist su2Twist_zero su2Twist_add su2Twist_mem_center hb_nn hneut hflux).2,
   su2_unboundedCold_of_compact_ceiling_neutral_and_flux_steps 2 hsteps⟩

end Aperanton.FrequentCompactWindowNeutralFluxUNB4DProbe
