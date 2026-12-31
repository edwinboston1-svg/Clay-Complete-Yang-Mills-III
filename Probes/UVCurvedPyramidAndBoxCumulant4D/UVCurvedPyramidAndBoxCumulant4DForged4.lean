/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCurvedPyramidAndBoxCumulant4D

/-!
# Forged Probe 4: Relaxed Coarse-Octave Tolerance `1 / 4` vs `1 / 16` on `UCPB4b` (`LEAN_RC=1`)

Hands `hdesc_bad` with coarse-octave `iterCoarseCumulant4` tolerance `(1 / 4 : ℝ) * (...)` where
`(1 / 16 : ℝ) * (...)` is required on the lattice measure in
`faithful_hUrsell4_lb_of_L8_goodEvent_and_coarse_box` (`UCPB4b`; must fail with a type mismatch).
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ContinuumUrsell4NonVanishing4D Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.UVCurvedPyramidAndBoxCumulant4D

theorem forged4_relaxed_coarse_tolerance_L8_weld
    {G_sc : Type*} [i1 : Group G_sc] [i2 : TopologicalSpace G_sc] [i3 : IsTopologicalGroup G_sc]
    [i4 : CompactSpace G_sc] [i5 : T2Space G_sc] [i6 : SecondCountableTopology G_sc]
    [i7 : MeasurableSpace G_sc] [i8 : BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [iM₁ : NeZero M₁]
    {β_sc₁ : ℝ} (hβ_sc₁ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁)
    {δβ_sc₁ : ℕ → ℝ} (hδ_sc₁_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m)
    (K : ℕ → ℕ)
    (s₀ : ℕ) {s₁ R : ℕ} (hs₁_pos : 1 ≤ s₁) (hR : 1 ≤ R)
    (hscale : 80 * (2 * R + 3) * 2 ^ s₀ ≤ 2 ^ s₁ * M₁)
    {C_Z : ℝ} (hC_Z : 0 ≤ C_Z)
    (hs₁_large : 1024 * C_Z ≤ (faithfulOneLoopSlope F_sc) ^ 2 * (s₁ : ℝ))
    (ε_jac aSeq : ℕ → ℕ → ℝ)
    (hε_jac : ∀ m j : ℕ, j < m - s₁ →
      |ε_jac m j| ≤ C_Z / (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ (s₁ + j)) ^ 2)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (Φ : ∀ m : ℕ, SpacetimeN 4 → Fin 4 →
      (Link4D (cube4 (uvCoarseSide M₁ K s₁ m)) → G_sc) → ℝ)
    (hΦ_cont : ∀ (m : ℕ) (x : SpacetimeN 4) (i : Fin 4), Continuous (Φ m x i))
    (M_8 ε_good p_bad : ℕ → ℝ)
    (G_good : ∀ m : ℕ, SpacetimeN 4 →
      Set (JointTrajCfg G_sc (cube4 (uvCoarseSide M₁ K s₁ m)) (m - s₁)))
    (hdesc_bad : ∀ᶠ m : ℕ in atTop,
      have : NeZero (uvCoarseSide M₁ K s₁ m) :=
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) (fun _ ↦ K m) s₁).ne'⟩
      let M_c := uvCoarseSide M₁ K s₁ m
      let Nc := cube4 M_c
      let r := m - s₁
      let β_m := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      let ζ := ∏ j ∈ Finset.range r, (1 + ε_jac m j)
      let r₀ := uvOctaveScale ℓ_conf s₀ / 20
      let ε_tot := (ε_good m ^ 4 + 16 * M_8 m ^ 4 * Real.sqrt (p_bad m)) ^ ((1 / 4 : ℝ))
      0 ≤ M_8 m ∧ 0 ≤ ε_good m ∧ 0 ≤ p_bad m ∧
      g_floor ≤ |g_eff m| ∧
      16 * M_8 m ^ 3 * ε_tot ≤
        (1 / 16 : ℝ) * (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4) ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        let σ_x : Fin 4 → Site4D (scaleBox4D r Nc) :=
          fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)
        let g_pyr : Fin 4 → JointTrajCfg G_sc Nc r → ℝ :=
          fun i p ↦ pyrCondExpect G_sc F_sc.wilsonPlaq (aSeq m) β_m M_c r R
            (coarseProjSite r (σ_x i))
            (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_m (scaleBox4D r Nc)
              (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U) p.1 p.2
        MeasurableSet (G_good m x) ∧
        jointTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r
            ((G_good m x)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤ p_bad m ∧
        (∀ i : Fin 4,
          jointTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r
            (fun p ↦ (g_pyr i p) ^ 8) ≤ M_8 m ^ 8) ∧
        (∀ i : Fin 4,
          jointTrajExpect G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r
            (fun p ↦ (ζ * Φ m x i p.1) ^ 8) ≤ M_8 m ^ 8) ∧
        (∀ (i : Fin 4) (p : JointTrajCfg G_sc Nc r), p ∈ G_good m x →
          |g_pyr i p - ζ * Φ m x i p.1| ≤ ε_good m) ∧
        |iterCoarseCumulant4 G_sc F_sc.wilsonPlaq (aSeq m) β_m Nc r (Φ m x) -
            ymFreeUrsell4 (simpleLieDim L_sc) x * (g_eff m) ^ 4| ≤
          (1 / 4 : ℝ) *
            (ymFreeUrsell4 (simpleLieDim L_sc) (squareConfig4D r₀) * (g_eff m) ^ 4)) :
    let T₀ := uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀
    ∃ δ4_F : ℝ, 0 < δ4_F ∧
      ∀ᶠ m : ℕ in atTop,
        δ4_F ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖ :=
  @faithful_hUrsell4_lb_of_L8_goodEvent_and_coarse_box G_sc i1 i2 i3 i4 i5 i6 i7 i8 L_sc d_sc
    F_sc ℓ_conf hℓ M₁ iM₁ β_sc₁ hβ_sc₁ δβ_sc₁ hδ_sc₁_lo K s₀ s₁ R hs₁_pos hR hscale C_Z hC_Z
    hs₁_large ε_jac aSeq hε_jac g_floor hg_floor g_eff Φ hΦ_cont M_8 ε_good p_bad G_good
    hdesc_bad
