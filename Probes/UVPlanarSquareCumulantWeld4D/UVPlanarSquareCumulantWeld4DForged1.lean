/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPlanarSquareCumulantWeld4D

/-!
# Forged Probe 1: Relaxed Cold Ceiling `swapDefect4D ≤ 1 / 40` Where `≤ 1 / 80` Is Required
# (`LEAN_RC=1`)

Hands `hcold_bad : ∀ m, swapDefect4D ... ≤ 1 / 40` to
`unpacked_continuum_and_grounded_of_faithfulFormB_cover` where `≤ 1 / 80` is required on the
lattice measure (must fail with a type mismatch at `hcold_bad`).
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.UVPlanarSquareCumulantWeld4D

theorem forged1_relaxed_swapDefect4D_ceiling
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {ρ : ℝ} (hρ : 0 < ρ)
    (Δβ_1loop : ℝ) (f_af_sc : ℝ → ℝ)
    {β_sc : ℝ} {δβ_sc : ℕ → ℝ}
    (hβ_sc : 2 * faithfulOneLoopSlope F_sc ≤ β_sc)
    (hβ_shift : 2 * faithfulOneLoopSlope F_sc ≤ β_sc - Δβ_1loop)
    (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_bad : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 40)
    (huv_sc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      let β_sc_seq := faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc
      ∃ (C₀_sc : ℝ) (_ : 1 ≤ C₀_sc)
        (s₀ : ℕ) (c_uv : ℝ) (_ : 0 < c_uv)
        (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 < δ4),
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
            |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc_seq m)
                (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
              C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
          ∃ (C_F : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
            let a_m := twoLoopSpacing ℓ_conf M₀ m
            let β_m := β_sc_seq m
            let φ_m := faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              β_m (cube4 (twoLoopTorusSide M₀ K m))
            ‖latticeSchwinger F_sc.wilsonPlaq β_m
                (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
              o4HaarIsoSchwinger F_sc.wilsonPlaq β_m
                (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1‖ ≤
              C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) ∧
        (∀ᶠ m : ℕ in atTop,
          let B := deepUVRefBump4D ℓ_conf hℓ s₀
          let β_m := β_sc_seq m
          ∀ x : SpacetimeN 2,
            (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
            c_uv ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
              siteCorr F_sc.wilsonPlaq β_m
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (centred F_sc.wilsonPlaq β_m
                  (cube4 (twoLoopTorusSide M₀ K m))
                  (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) ∧
        (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
                  (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                    (β_sc_seq m)
                    (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
                f_af_sc (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
        (∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
              β_sc_seq (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m) T₀‖))
    (hsite_diff_ge2 : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      let β_cross := (β_sc - Δβ_1loop) / killingCouplingRatio F_sc L
      let δβ := fun m : ℕ ↦ δβ_sc m / killingCouplingRatio F_sc L
      let β_sc_seq := faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            (∀ i : Fin n,
              euclidNormSq4 (y i) ≤
                ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) ^ 2) →
            |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₀ K m))) n y -
              siteCorr F_sc.wilsonPlaq (β_sc_seq m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (faithfulRescaledCubeField F_sc
                  (ρ * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                  (β_sc_seq m)
                  (cube4 (twoLoopTorusSide M₀ K m))) n y| ≤ ε_seq m) :
    Nonempty (GroundedYangMills4D G L) :=
  (unpacked_continuum_and_grounded_of_faithfulFormB_cover (M₀ := M₀) L_sc F_sc L hℓ hρ Δβ_1loop
    f_af_sc hβ_sc hβ_shift hδ_sc_lo hδ_sc_zero hcold_bad huv_sc hsite_diff_ge2).2.2.2.2.2.2.1
