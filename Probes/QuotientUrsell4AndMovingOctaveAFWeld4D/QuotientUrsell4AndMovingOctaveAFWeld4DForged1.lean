/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.RescaledUrsell4LowerBound4D Aperanton.NonGaussianUrsell4Bridge4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D

/- Forged1 (`QUAF1b`, genuine `SUNGroup 2`/`SU2Group` `linkHaar4D` control): `0 ≤ δ4_F`. -/

example
    (β_sc β_G : ℕ → ℝ) (C₀_sc : ℝ)
    (hoffB_sc_2 : ∀ {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ,
        y ∈ ballN 2 ((twoLoopTorusSide 1 id m : ℝ) * twoLoopSpacing 1 1 m / 4) →
        |siteCorr (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (β_sc m)
          (cube4 (twoLoopTorusSide 1 id m)) (twoLoopSpacing 1 1 m)
          (faithfulRescaledCubeField (sunFaithfulGaugeCarrier 2 le_rfl)
            (canonicalCubeScale (sunFaithfulGaugeCarrier 2 le_rfl).c_R
              (twoLoopSpacing 1 1) m) (β_sc m) (cube4 (twoLoopTorusSide 1 id m))) 2 y| ≤
          C₀_sc ^ 2 * (Nat.factorial 2 : ℝ) ^ 2 * (1 + δ ^ (-(4 * ((2 : ℕ) : ℤ) + 3))))
    (T₀ : SeparatedTestQuadruple4D) {δ4_F : ℝ} (hδ4_bad : 0 ≤ δ4_F)
    (hurs_F : ∀ᶠ m : ℕ in atTop,
      δ4_F ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam (sunFaithfulGaugeCarrier 2 le_rfl)
          (twoLoopTorusSide 1 id) (twoLoopSpacing 1 1) β_sc
          (canonicalCubeScale (sunFaithfulGaugeCarrier 2 le_rfl).c_R
            (twoLoopSpacing 1 1)) m) T₀‖)
    (hsite_diff24 : ∀ n ∈ ({2, 4} : Finset ℕ), ∀ {δ_s : ℝ}, 0 < δ_s →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ_s,
          (∀ i : Fin n,
            euclidNormSq4 (y i) ≤ ((twoLoopTorusSide 1 id m : ℝ) * twoLoopSpacing 1 1 m / 4) ^ 2) →
          |siteCorr su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (β_G m)
              (cube4 (twoLoopTorusSide 1 id m)) (twoLoopSpacing 1 1 m)
              (rescaledCubeField su2IsCompactConnectedSimpleLieGroup.carrier
                (canonicalCubeScale (killingRatio su2IsCompactConnectedSimpleLieGroup)
                  (twoLoopSpacing 1 1) m) (β_G m) (cube4 (twoLoopTorusSide 1 id m))) n y -
            siteCorr (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide 1 id m)) (twoLoopSpacing 1 1 m)
              (faithfulRescaledCubeField (sunFaithfulGaugeCarrier 2 le_rfl)
                (killingAmplitudeRatio (sunFaithfulGaugeCarrier 2 le_rfl)
                  su2IsCompactConnectedSimpleLieGroup *
                  canonicalCubeScale (sunFaithfulGaugeCarrier 2 le_rfl).c_R
                    (twoLoopSpacing 1 1) m) (β_sc m) (cube4 (twoLoopTorusSide 1 id m))) n y| ≤
              ε_seq m) :
    let δ4 := (killingAmplitudeRatio (sunFaithfulGaugeCarrier 2 le_rfl)
      su2IsCompactConnectedSimpleLieGroup) ^ 4 * δ4_F / 2
    0 < δ4 ∧
    ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (rescaledCubeFam su2IsCompactConnectedSimpleLieGroup.carrier
          (twoLoopTorusSide 1 id) (twoLoopSpacing 1 1) β_G
          (canonicalCubeScale (killingRatio su2IsCompactConnectedSimpleLieGroup)
            (twoLoopSpacing 1 1)) m) T₀‖ :=
  quotient_hUrsell4_lb_of_faithfulCover_and_siteDiff24
    (sunFaithfulGaugeCarrier 2 le_rfl) su2IsCompactConnectedSimpleLieGroup
    (ℓ_conf := 1) one_pos (M₁ := 1) id tendsto_id β_sc β_G (C₀_sc := C₀_sc)
    hoffB_sc_2 T₀ (δ4_F := δ4_F) hδ4_bad hurs_F hsite_diff24
