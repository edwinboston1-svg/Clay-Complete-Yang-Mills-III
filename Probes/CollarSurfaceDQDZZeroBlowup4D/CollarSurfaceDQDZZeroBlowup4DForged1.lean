/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CollarSurfaceDQDZZeroBlowup4D

/-! # Forged control 1 of `CollarSurfaceDQDZZeroBlowup4D`: the bound of the two collar differences
of lattice site correlations is weakened by one (a hypothesis on the lattice measure); the
application must be refused at `hcollar_dqdz`. -/

set_option autoImplicit false

namespace Aperanton.CollarSurfaceDQDZZeroBlowup4DForged1

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.PeterWeylSU2
open Aperanton.CarrierSmallBallRate4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.CollarSurfaceDQDZZeroBlowup4D

theorem forged_collar_bound_plus_one
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf r_UV : ℝ} (hℓ : 0 < ℓ_conf) (hr_UV : 0 < r_UV) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (β_sc Z_sc : ℕ → ℝ) (G_model : ℝ → ℝ)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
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
    (hcollar_dqdz : ∀ {δ_s : ℝ}, 0 < δ_s → δ_s ≤ r_UV →
      ∃ (δ_step p_max C_tri C_1pt C_span κ : ℝ) (ε_op : ℕ → ℝ),
        0 ≤ δ_step ∧ p_max < 1 ∧ 0 ≤ C_tri ∧ 0 ≤ C_1pt ∧ 0 ≤ C_span ∧ 0 < κ ∧
        Tendsto ε_op atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D 2 δ_s,
          (∀ i : Fin 2, euclidNormSq4 (y i) ≤ r_UV ^ 2) →
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
          let R_m := uvCollarRadius ℓ_conf M₁ δ_s m
          let μ := linkHaar4D G_sc (cube4 M_m)
          let σ : Fin 2 → Site4D (cube4 M_m) := fun i ↦ idxSite (cube4 M_m) (cellIdx a_m 2 y i)
          ∃ (K_col : ℕ) (A_base : (Link4D (cube4 M_m) → G_sc) → ℝ)
            (Δ : ℕ → (Link4D (cube4 M_m) → G_sc) → ℝ)
            (G_p : ℕ → Set (Link4D (cube4 M_m) → G_sc))
            (O : Fin 2 → (Link4D (cube4 M_m) → G_sc) → ℝ)
            (B_A B_O : ℝ) (B_Δ : ℕ → ℝ),
            K_col ≤ (plaqDistShell M_m σ R_m).card ∧
            AEStronglyMeasurable A_base μ ∧ (∀ U, |A_base U| ≤ B_A) ∧
            (∀ r < K_col, AEStronglyMeasurable (Δ r) μ) ∧
            (∀ r < K_col, ∀ U, |Δ r U| ≤ B_Δ r) ∧
            (∀ r < K_col, ∀ U, Δ r U ≤ 0) ∧
            (∀ r < K_col, MeasurableSet (G_p r)) ∧
            (∀ r < K_col, ∀ U ∈ G_p r, -δ_step ≤ Δ r U) ∧
            (∀ r < K_col,
              csdzGibbsExpect μ (csdzStepAction A_base Δ r)
                ((G_p r)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤ p_max) ∧
            (∀ i : Fin 2, AEStronglyMeasurable (O i) μ) ∧
            (∀ i : Fin 2, ∀ U, |O i U| ≤ B_O) ∧
            (∀ r < K_col,
              let H_r := csdzStepAction A_base Δ r
              let Φ₀ := csdzGibbsCentered μ H_r Z_G (O 0)
              let Φ₁ := csdzGibbsCentered μ H_r Z_G (O 1)
              let m_r := csdzGibbsExpect μ H_r (fun U ↦ Real.exp (Δ r U))
              |csdzGibbsCov μ H_r Φ₁ (fun U ↦ Φ₀ U * (Real.exp (Δ r U) - m_r))| ≤
                C_tri / ((R_m : ℝ) ^ 4 * β_m)) ∧
            (∀ r < K_col, ∀ i : Fin 2,
              let H_r := csdzStepAction A_base Δ r
              |csdzGibbsCov μ H_r (csdzGibbsCentered μ H_r Z_G (O i))
                  (fun U ↦ Real.exp (Δ r U) - 1)| ≤ C_1pt / ((R_m : ℝ) ^ 4 * β_m)) ∧
            |siteCorr L.carrier.wilsonPlaq β_m (cube4 M_m) a_m
                (rescaledCubeField L.carrier Z_G β_m (cube4 M_m)) 2 y -
              csdzGibbsExpect μ (csdzStepAction A_base Δ 0)
                (fun U ↦ csdzGibbsCentered μ (csdzStepAction A_base Δ 0) Z_G (O 0) U *
                  csdzGibbsCentered μ (csdzStepAction A_base Δ 0) Z_G (O 1) U)| +
            |csdzGibbsExpect μ (csdzStepAction A_base Δ K_col)
                (fun U ↦ csdzGibbsCentered μ (csdzStepAction A_base Δ K_col) Z_G (O 0) U *
                  csdzGibbsCentered μ (csdzStepAction A_base Δ K_col) Z_G (O 1) U) -
              siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m
                (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 M_m)) 2 y| ≤
              C_span * Real.exp (-(κ * (R_m : ℝ))) + ε_op m + 1) :
    (∀ {δ_s : ℝ}, 0 < δ_s → δ_s ≤ r_UV →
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
                (cube4 (twoLoopTorusSide M₁ K m))) 2 y| ≤ ε_seq m) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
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
            G_model (euclidNorm4 (x 0 - x 1))| ≤ ε)
    :=
  hsite_diff_uv_and_af_of_collar_dqdz_2pt F_sc L hℓ hr_UV hβc hδ_lo β_sc Z_sc G_model K hK_top hν
    hLat_af_sc hcollar_dqdz

end Aperanton.CollarSurfaceDQDZZeroBlowup4DForged1
