/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MasterMinimalCoreContinuumGap4D

/-!
# Forged Control 3: `0 < δ4` Bent to `0 ≤ δ4` in `MMCG2b` `StepI3` Weld on `SUNGroup 2`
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
open Aperanton.UVShortDistanceAFAndAnnulus4D Aperanton.UniqueCauchyLimitAndFlow4D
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
    (hSym_bad : ∀ (K : ℕ → ℕ), (∀ m : ℕ, m ≤ K m) → Tendsto K atTop atTop →
      ∃ (q_log : ℕ) (C₀ : ℝ) (_ : 1 ≤ C₀) (c_AF : ℝ) (_ : 0 < c_AF)
        (C_UV C_IR : ∀ n : ℕ, OffDiagSchwartzSubmodule n → ℝ)
        (_ : ∀ n F, 0 ≤ C_UV n F) (_ : ∀ n F, 0 ≤ C_IR n F)
        (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 ≤ δ4),
        let L := sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2)
        let N_m := twoLoopTorusSide M₀ K
        let a_m := twoLoopSpacing 1 M₀
        let β_m := twoLoopBetaSchedule (SUNGroup 2) L β_cross δβ
        let Z_m := canonicalCubeScale (killingRatio L) a_m
        let φ_m := fun m ↦ rescaledCubeField L.carrier (Z_m m) (β_m m) (cube4 (N_m m))
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((N_m m : ℝ) * a_m m / 4) →
            |siteCorr L.carrier.wilsonPlaq (β_m m) (cube4 (N_m m)) (a_m m) (φ_m m) k y| ≤
              C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ (m n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
          ‖latticeSchwinger L.carrier.wilsonPlaq (β_m (m + 1)) (cube4 (N_m (m + 1)))
              (a_m (m + 1)) (φ_m (m + 1)) n F_s.1 -
            latticeSchwinger L.carrier.wilsonPlaq (β_m m) (cube4 (N_m m))
              (a_m m) (φ_m m) n F_s.1‖ ≤
            C_UV n F_s * symanzikUVWeight q_log (a_m m) +
              C_IR n F_s * Real.exp (-(Real.log (20 / 17) / (1 : ℝ)) * ((N_m m : ℝ) * a_m m))) ∧
        (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
          Tendsto (fun m : ℕ ↦
            latticeSchwinger L.carrier.wilsonPlaq (β_m m) (cube4 (N_m m)) (a_m m) (φ_m m) n
                (schwartzO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
              latticeSchwinger L.carrier.wilsonPlaq (β_m m) (cube4 (N_m m)) (a_m m) (φ_m m) n F_s.1)
            atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr L.carrier.wilsonPlaq (β_m m) (cube4 (N_m m)) (a_m m) (φ_m m) 2 x -
                twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
        (∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4 (rescaledCubeFam L.carrier N_m a_m β_m Z_m m) T₀‖)) :
    True := by
  have _ := unique_fullSequence_groundedYangMills4D_of_symanzik_minimal (SUNGroup 2)
    (sunIsCompactConnectedSimpleLieGroup 2 (le_refl 2))
    (ℓ_conf := 1) (M₀ := M₀) (β_cross := β_cross) (δβ := δβ)
    one_pos hβc hδ_lo hcold hSym_bad
  trivial
