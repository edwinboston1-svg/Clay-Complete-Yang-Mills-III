/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MasterMinimalCoreContinuumGap4D

/-!
# Forged Control 2: `0 < c_AF` Bent to `0 ≤ c_AF` in `MMCG2a` on `SUNGroup 2`
-/

set_option autoImplicit false

open Filter Set Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MasterMinimalCoreContinuumGap4D

example
    (M₀ : ℕ) [NeZero M₀] (β_cross : ℝ)
    (hβc : 2 * oneLoopBetaSlope4D (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)) ≤ β_cross)
    (δβ : ℕ → ℝ)
    (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D (SUNGroup 2)
      (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)) ≤ δβ m)
    (hcold : ∀ m : ℕ,
      swapDefect4D (SUNGroup 2)
        (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq
        (twoLoopBetaSchedule (SUNGroup 2)
          (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)) β_cross δβ m)
        (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hUV_bad : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∃ (C₀ : ℝ) (_ : 1 ≤ C₀) (c_AF : ℝ) (_ : 0 ≤ c_AF)
        (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 < δ4),
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing 1 M₀ m / 4) →
            |siteCorr (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq
              (twoLoopBetaSchedule (SUNGroup 2)
                (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)) β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing 1 M₀ m)
              (rescaledCubeField (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier
                (canonicalCubeScale
                  (killingRatio (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)))
                  (twoLoopSpacing 1 M₀) m)
                (twoLoopBetaSchedule (SUNGroup 2)
                  (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)) β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
              C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
          Tendsto (fun m : ℕ ↦
            latticeSchwinger (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq
                (twoLoopBetaSchedule (SUNGroup 2)
                  (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)) β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing 1 M₀ m)
                (rescaledCubeField (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier
                  (canonicalCubeScale
                    (killingRatio (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)))
                    (twoLoopSpacing 1 M₀) m)
                  (twoLoopBetaSchedule (SUNGroup 2)
                    (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)) β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₀ K m))) k
                (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
              latticeSchwinger
                (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq
                (twoLoopBetaSchedule (SUNGroup 2)
                  (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)) β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing 1 M₀ m)
                (rescaledCubeField (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier
                  (canonicalCubeScale
                    (killingRatio (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)))
                    (twoLoopSpacing 1 M₀) m)
                  (twoLoopBetaSchedule (SUNGroup 2)
                    (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)) β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
            atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier.wilsonPlaq
                  (twoLoopBetaSchedule (SUNGroup 2)
                    (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)) β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing 1 M₀ m)
                  (rescaledCubeField (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier
                    (canonicalCubeScale
                      (killingRatio (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)))
                      (twoLoopSpacing 1 M₀) m)
                    (twoLoopBetaSchedule (SUNGroup 2)
                      (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)) β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
                twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
        (∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (rescaledCubeFam (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)).carrier
              (twoLoopTorusSide M₀ K) (twoLoopSpacing 1 M₀)
              (twoLoopBetaSchedule (SUNGroup 2)
                (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)) β_cross δβ)
              (canonicalCubeScale
                (killingRatio (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)))
                (twoLoopSpacing 1 M₀)) m) T₀‖)) :
    True := by
  have _ := groundedYangMills4D_of_twoLoop_minimal_four_walls (SUNGroup 2)
    (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2))
    (ℓ_conf := 1) (M₀ := M₀) (β_cross := β_cross) (δβ := δβ)
    one_pos hβc hδ_lo hcold hUV_bad
  trivial
