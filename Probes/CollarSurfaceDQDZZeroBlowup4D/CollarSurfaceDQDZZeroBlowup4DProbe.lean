/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CollarSurfaceDQDZZeroBlowup4D

/-! # Probe of `CollarSurfaceDQDZZeroBlowup4D`: four of its theorems restated, each proved by one
application -/

set_option autoImplicit false

namespace Aperanton.CollarSurfaceDQDZZeroBlowup4DProbe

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

theorem probe_plaqDistShell_surface_card_le_cubic :
    (∀ {n M : ℕ} [NeZero M] (x : Fin n → Site4D (cube4 M)) (R : ℕ)
      (p : Plaquette4D (cube4 M)),
      p ∈ plaqDistShell M x R → ∀ i : Fin n, R ≤ torusInfDist M (x i) p.1) ∧
    (∀ {n M : ℕ} [NeZero M] (x : Fin n → Site4D (cube4 M)) (R : ℕ),
      (plaqDistShell M x R).card ≤ 48 * n * (2 * R + 1) ^ 3) ∧
    (∀ {n M : ℕ} [NeZero M] (x : Fin n → Site4D (cube4 M)) {R : ℕ},
      1 ≤ R → (plaqDistShell M x R).card ≤ 1296 * n * R ^ 3) ∧
    (∀ {M R : ℕ} [NeZero M], 1 ≤ R → 2 * R < M →
      1 ≤ (plaqDistShell M (fun _ : Fin 1 ↦ (0 : Site4D (cube4 M))) R).card)
    :=
  plaqDistShell_surface_card_le_cubic

theorem probe_collar_plaqShell_zeroBlowup_twoPoint_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M : ℕ} [NeZero M] (x : Fin 2 → Site4D (cube4 M)) {R K : ℕ} (hR1 : 1 ≤ R)
    (hK_shell : K ≤ (plaqDistShell M x R).card)
    {A_base : Ω → ℝ} (hA_m : AEStronglyMeasurable A_base μ)
    {B_A : ℝ} (hA_b : ∀ ω, |A_base ω| ≤ B_A)
    (Δ : ℕ → Ω → ℝ) (B_Δ : ℕ → ℝ)
    (hΔ_m : ∀ r < K, AEStronglyMeasurable (Δ r) μ)
    (hΔ_b : ∀ r < K, ∀ ω, |Δ r ω| ≤ B_Δ r)
    (hΔ_nonpos : ∀ r < K, ∀ ω, Δ r ω ≤ 0)
    (G_p : ℕ → Set Ω) (hG_m : ∀ r < K, MeasurableSet (G_p r))
    {δ_step p_max : ℝ} (hδ_nn : 0 ≤ δ_step) (hp_lt1 : p_max < 1)
    (hgood : ∀ r < K, ∀ ω ∈ G_p r, -δ_step ≤ Δ r ω)
    (hlf : ∀ r < K,
      csdzGibbsExpect μ (csdzStepAction A_base Δ r) ((G_p r)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
        p_max)
    (Z_G : ℝ) {O : Fin 2 → Ω → ℝ}
    (hO_m : ∀ i : Fin 2, AEStronglyMeasurable (O i) μ)
    {B_O : ℝ} (hO_b : ∀ i : Fin 2, ∀ ω, |O i ω| ≤ B_O)
    {β_G C_tri C_1pt : ℝ} (hβ_pos : 0 < β_G) (hCtri_nn : 0 ≤ C_tri) (hC1_nn : 0 ≤ C_1pt)
    (hconn_tri : ∀ r < K,
      let H_r := csdzStepAction A_base Δ r
      let Φ₀ := csdzGibbsCentered μ H_r Z_G (O 0)
      let Φ₁ := csdzGibbsCentered μ H_r Z_G (O 1)
      let m_r := csdzGibbsExpect μ H_r (fun ω ↦ Real.exp (Δ r ω))
      |csdzGibbsCov μ H_r Φ₁ (fun ω ↦ Φ₀ ω * (Real.exp (Δ r ω) - m_r))| ≤
        C_tri / ((R : ℝ) ^ 4 * β_G))
    (hconn_1pt : ∀ r < K, ∀ i : Fin 2,
      let H_r := csdzStepAction A_base Δ r
      let Φ_i := csdzGibbsCentered μ H_r Z_G (O i)
      |csdzGibbsCov μ H_r Φ_i (fun ω ↦ Real.exp (Δ r ω) - 1)| ≤
        C_1pt / ((R : ℝ) ^ 4 * β_G)) :
    let m₀ : ℝ := Real.exp (-δ_step) * (1 - p_max)
    let H_K := csdzStepAction A_base Δ K
    let H_0 := csdzStepAction A_base Δ 0
    0 < m₀ ∧
    |csdzGibbsExpect μ H_K
        (fun ω ↦ csdzGibbsCentered μ H_K Z_G (O 0) ω * csdzGibbsCentered μ H_K Z_G (O 1) ω) -
      csdzGibbsExpect μ H_0
        (fun ω ↦ csdzGibbsCentered μ H_0 Z_G (O 0) ω * csdzGibbsCentered μ H_0 Z_G (O 1) ω)| ≤
      2592 * C_tri / (m₀ * (R : ℝ) * β_G) +
        2592 * C_1pt ^ 2 / (m₀ ^ 2 * (R : ℝ) ^ 5 * β_G ^ 2)
    :=
  collar_plaqShell_zeroBlowup_twoPoint_le μ x hR1 hK_shell hA_m hA_b Δ B_Δ hΔ_m hΔ_b hΔ_nonpos G_p
    hG_m hδ_nn hp_lt1 hgood hlf Z_G hO_m hO_b hβ_pos hCtri_nn hC1_nn hconn_tri hconn_1pt

theorem probe_uvCollarRadius_tendsto_and_rate_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf δ_s r_UV : ℝ} (hℓ : 0 < ℓ_conf) (hδ : 0 < δ_s) (hr_UV : 0 ≤ r_UV)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (n : ℕ) (C₁ C₂ C_span : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    let a_lat := twoLoopSpacing ℓ_conf M₁
    let M_lat := twoLoopTorusSide M₁ K
    let R_lat := uvCollarRadius ℓ_conf M₁ δ_s
    let β_lat := twoLoopBetaSchedule G L β_cross δβ
    (∀ᶠ m : ℕ in atTop,
      1 ≤ R_lat m ∧
      δ_s / (16 * a_lat m) ≤ (R_lat m : ℝ) ∧
      (R_lat m : ℝ) ≤ δ_s / (8 * a_lat m) ∧
      4 * R_lat m < M_lat m) ∧
    (∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ_s,
      (∀ i : Fin n, euclidNormSq4 (y i) ≤ r_UV ^ 2) →
      ∀ i j : Fin n, i ≠ j →
        2 * R_lat m + 2 ≤ torusInfDist (M_lat m)
          (idxSite (cube4 (M_lat m)) (cellIdx (a_lat m) n y i))
          (idxSite (cube4 (M_lat m)) (cellIdx (a_lat m) n y j))) ∧
    Tendsto (fun m : ℕ ↦ (R_lat m : ℝ)) atTop atTop ∧
    Tendsto (fun m : ℕ ↦
      C₁ / ((R_lat m : ℝ) * β_lat m) +
        C₂ / ((R_lat m : ℝ) ^ 5 * (β_lat m) ^ 2) +
        C_span * Real.exp (-(κ * (R_lat m : ℝ)))) atTop (𝓝 0)
    :=
  uvCollarRadius_tendsto_and_rate_zero L hℓ hδ hr_UV hK_top hβc hδ_lo n C₁ C₂ C_span hκ

theorem probe_hsite_diff_uv_and_af_of_collar_dqdz_2pt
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
              C_span * Real.exp (-(κ * (R_m : ℝ))) + ε_op m) :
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

end Aperanton.CollarSurfaceDQDZZeroBlowup4DProbe
