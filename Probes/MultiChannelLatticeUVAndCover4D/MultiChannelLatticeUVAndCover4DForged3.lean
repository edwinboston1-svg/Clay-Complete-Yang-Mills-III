/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelLatticeUVAndCover4D

/-!
# Control `Forged3` for `Aperanton.MultiChannelLatticeUVAndCover4D`

Bends the parametric short-distance asymptotic-freedom constant positivity hypothesis `0 < c_AF`
of `layer3B_multichannel_subseq_and_parametric_jw2` to `hc_AF_bad : 0 ≤ c_AF` (at `c_AF = 0`,
`ShortDistanceAsymptoticFreedomClause4D.hc_AF_pos` is violated). Lean must refuse `hc_AF_bad`
with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelLatticeUVAndCover4DForged3

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.MultiChannelLatticeUVAndCover4D

theorem forged3_parametric_jw2_with_nonneg_cAF
    (β_cross : ℝ) (hβc : 2 * oneLoopBetaSlope4D (SONGroup 3)
      so3IsCompactConnectedSimpleLieGroup ≤ β_cross)
    (δβ : ℕ → ℝ) (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D (SONGroup 3)
      so3IsCompactConnectedSimpleLieGroup ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (ν₀ : ℕ → ℕ) (hν₀ : StrictMono ν₀)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
          (twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross δβ (ν₀ k))
          (cube4 (twoLoopTorusSide 2 K (ν₀ k)))
          (twoLoopSpacing 1 2 (ν₀ k))
          (rescaledCubeField so3IsCompactConnectedSimpleLieGroup.carrier
            (canonicalCubeScale (killingRatio so3IsCompactConnectedSimpleLieGroup)
              (twoLoopSpacing 1 2) (ν₀ k))
            (twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross δβ
              (ν₀ k))
            (cube4 (twoLoopTorusSide 2 K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (C_OS : ℝ) (q_OS : ℕ) (hEuclid : EuclideanFields S C_OS q_OS)
    (Δ : ℝ) (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
    (hUrs : ∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0)
    (c_AF : ℝ) (hc_AF_bad : 0 ≤ c_AF)
    (hLat_af_ν₀ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross δβ
                (ν₀ k))
              (cube4 (twoLoopTorusSide 2 K (ν₀ k)))
              (twoLoopSpacing 1 2 (ν₀ k))
              (rescaledCubeField so3IsCompactConnectedSimpleLieGroup.carrier
                (canonicalCubeScale (killingRatio so3IsCompactConnectedSimpleLieGroup)
                  (twoLoopSpacing 1 2) (ν₀ k))
                (twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross δβ
                  (ν₀ k))
                (cube4 (twoLoopTorusSide 2 K (ν₀ k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (renorm : CurvatureRenormTower4D)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop,
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide 2 K (ν₀ k) : ℝ) * twoLoopSpacing 1 2 (ν₀ k) / 4) →
          |latticeMixedSiteCorr so3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
            (twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross δβ
              (ν₀ k))
            (cube4 (twoLoopTorusSide 2 K (ν₀ k)))
            (twoLoopSpacing 1 2 (ν₀ k)) n
            (fun i ↦ latticeChannelObs4D so3IsCompactConnectedSimpleLieGroup.carrier
              (sonFaithfulGaugeCarrier 3 (Nat.le_refl 3)).rep
              (fun j ↦ twoLoopTorusSide 2 K (ν₀ j))
              (fun j ↦ rescaledCubeField so3IsCompactConnectedSimpleLieGroup.carrier
                (canonicalCubeScale (killingRatio so3IsCompactConnectedSimpleLieGroup)
                  (twoLoopSpacing 1 2) (ν₀ j))
                (twoLoopBetaSchedule (SONGroup 3) so3IsCompactConnectedSimpleLieGroup β_cross δβ
                  (ν₀ j))
                (cube4 (twoLoopTorusSide 2 K (ν₀ j)))) renorm (αs i) k) y| ≤
            M_shell n αs δ) :
    0 < transmutedLambdaYM (SONGroup 3) so3IsCompactConnectedSimpleLieGroup 1 2 β_cross :=
  (@layer3B_multichannel_subseq_and_parametric_jw2 (SONGroup 3)
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    so3IsCompactConnectedSimpleLieGroup 3 (sonFaithfulGaugeCarrier 3 (Nat.le_refl 3))
    1 one_pos 2 inferInstance β_cross hβc δβ hδ_lo hδ_zero K hK_top ν₀ hν₀
    C₀ hC₀ S hlaws hconv_G ho4 hreal C_OS q_OS hEuclid Δ hgap hSchw1_zero hUrs
    c_AF hc_AF_bad hLat_af_ν₀ renorm M_shell hM_shell).1

end Aperanton.MultiChannelLatticeUVAndCover4DForged3
