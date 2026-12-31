/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D

/-!
# Forged Control 1 (`Rule 15.6` `swapDefect4D` Seed Bend) for
# `Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D`

Countermodel (`Rule 15.6` binding `swapDefect4D`): bends the cold seed hypothesis
`swapDefect4D (SUNGroup 3) ... β₀ L₀ ≤ 1 / 80` to `≤ 1 / 40` in
`unboundedCold_of_threshold_seed_and_weakCoupling_logSlope` (`68 * (1 / 40) ^ 2 = 17 / 400 >
1 / 80`, violating `general_double_of_two_bars`). Must fail with 1 error, 0 warnings, and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D.Forged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.UnboundedCold
open Aperanton.Klitys
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D

theorem forged_bend_seed_swapDefect4D_to_one_fortieth
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) {L₀ : ℕ} (hL₀ : 0 < L₀)
    (hseed_forged : swapDefect4D (SUNGroup 3)
      su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β₀ L₀ ≤ 1 / 40)
    {C : ℝ → ℝ}
    (hC_bdd : ∀ B : ℝ, β₀ ≤ B → ∃ c_B : ℝ, 0 < c_B ∧ ∀ β ∈ Set.Icc β₀ B, C β ≤ c_B)
    (hslope_weak : ∀ (k : ℕ) (β : ℝ),
      β₀ ≤ β →
      lastColdAt (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup (17 / 1600)
        (2 ^ k * (2 * L₀)) ≤ β →
      0 < swapDefect4D (SUNGroup 3)
        su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * (2 * L₀)) →
      swapDefect4D (SUNGroup 3)
        su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * (2 * L₀)) ≤ 1 / 80 →
      defectSlope su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * (2 * L₀)) ≤
        C β * swapDefect4D (SUNGroup 3)
            su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * (2 * L₀)) *
          Real.log (1 / swapDefect4D (SUNGroup 3)
            su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * (2 * L₀)))) :
    (∀ k : ℕ, β₀ ≤ lastColdAt (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup (17 / 1600)
      (2 ^ k * (2 * L₀))) ∧
    UnboundedCold
      (swapDefect4D (SUNGroup 3) su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) := by
  let i1 : Group (SUNGroup 3) := inferInstance
  let i2 : TopologicalSpace (SUNGroup 3) := inferInstance
  let i3 : IsTopologicalGroup (SUNGroup 3) := inferInstance
  let i4 : CompactSpace (SUNGroup 3) := inferInstance
  let i5 : T2Space (SUNGroup 3) := inferInstance
  let i6 : SecondCountableTopology (SUNGroup 3) := inferInstance
  let i7 : MeasurableSpace (SUNGroup 3) := inferInstance
  let i8 : BorelSpace (SUNGroup 3) := inferInstance
  exact @unboundedCold_of_threshold_seed_and_weakCoupling_logSlope
    (SUNGroup 3) i1 i2 i3 i4 i5 i6 i7 i8 su3IsCompactConnectedSimpleLieGroup
    β₀ hβ₀ L₀ hL₀ hseed_forged C hC_bdd hslope_weak

end Aperanton.PatchCombAxialGaugeAndLogSlopeWindowUNB4D.Forged1
