/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.LocalizedCollarCenterBridge4D

set_option autoImplicit false

namespace Aperanton.Probes.LocalizedCollarCenterBridge4DForged4

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LocalizedCollarCenterBridge4D

/-- Adversarial Forged4: bends `0 < r_UV` to `0 ≤ r_UV` in
    `quotient_offDiag_hLat_af_of_uvBall_site_diff_2` (must fail with 1 error, `0 ?m.`). -/
theorem forged4_uvBall_af_bent_radius
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf r_UV : ℝ} (hℓ : 0 < ℓ_conf) (hr_bad : 0 ≤ r_UV) {M₁ : ℕ} [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (β_sc Z_sc : ℕ → ℝ) (G_model : ℝ → ℝ)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop) {ν : ℕ → ℕ} (hν : StrictMono ν)
    (hLat_af_sc : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            G_model (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (hsite_diff_uv : ∀ {δ_s : ℝ}, 0 < δ_s → δ_s ≤ r_UV →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ_s,
          (∀ i : Fin 2, euclidNormSq4 (y i) ≤ r_UV ^ 2) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 y -
            siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 y| ≤ ε_seq m) :
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
                (twoLoopBetaSchedule G L β_cross δβ (ν k))
                (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
            G_model (euclidNorm4 (x 0 - x 1))| ≤ ε := by
  have hfn : 0 < r_UV →
      ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |siteCorr L.carrier.wilsonPlaq
                (twoLoopBetaSchedule G L β_cross δβ (ν k))
                (cube4 (twoLoopTorusSide M₁ K (ν k))) (twoLoopSpacing ℓ_conf M₁ (ν k))
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν k))
                  (twoLoopBetaSchedule G L β_cross δβ (ν k))
                  (cube4 (twoLoopTorusSide M₁ K (ν k)))) 2 x -
              G_model (euclidNorm4 (x 0 - x 1))| ≤ ε := fun hr ↦
    quotient_offDiag_hLat_af_of_uvBall_site_diff_2 F_sc L hℓ hr β_cross δβ β_sc
      Z_sc G_model K hK_top hν hLat_af_sc hsite_diff_uv
  exact hfn hr_bad

end Aperanton.Probes.LocalizedCollarCenterBridge4DForged4
