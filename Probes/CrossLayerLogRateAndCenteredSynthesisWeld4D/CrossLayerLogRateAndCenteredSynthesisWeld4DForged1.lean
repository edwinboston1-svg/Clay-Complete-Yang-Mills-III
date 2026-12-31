/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D

/-!
# Forged Control 1: Lattice-Measure `MeasurableSet G_good` Bent to `G_good.Nonempty`
-/

set_option autoImplicit false

open Set MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D

example
    (G_good : Set (Link4D (cube4 4) → SU2Group))
    (hG_bad : G_good.Nonempty)
    (hosc : ∀ r : ℕ, 1 ≤ r → r < 2 * 1 →
      ∀ W₀ ∈ G_good, ∀ W₁ ∈ G_good,
        |ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 2 4 r 0
            (fun _ ↦ (0 : ℝ)) W₁ -
          ballCondExpect SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 2 4 r 0
            (fun _ ↦ (0 : ℝ)) W₀| ≤ (1 : ℝ))
    (W : Link4D (cube4 4) → SU2Group) (hW : W ∈ G_good) :
    |annulusCondCentred SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 2 4 1
        (fun _ _ ↦ (0 : ℝ)) 0 W| ≤
      1 + 2 * 1 * ymExpect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 2
        (cube4 4) (Set.indicator G_goodᶜ fun _ ↦ (1 : ℝ)) := by
  have hB : ∀ _U : Link4D (cube4 4) → SU2Group, |(0 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
  exact (abs_annulusCondCentred_le_of_goodEvent SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq 2 4 1 0
    (fun _ _ ↦ (0 : ℝ)) (fun _ ↦ continuous_const) (fun _ _ _ ↦ rfl)
    (B_raw := 1) zero_le_one hB).2 G_good hG_bad zero_le_one hosc W hW
