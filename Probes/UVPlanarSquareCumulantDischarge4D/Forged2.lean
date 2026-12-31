/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPlanarSquareCumulantDischarge4D

/-!
# Forged2: a Box Hypothesis with the Tolerance `1 / 2` Where `1 / 4` Is Asked (`LEAN_RC=1`)

`rescaled_hUrsell4_lb_of_simple` takes the pointwise hypothesis `huv_box` on the lattice measure:
the rescaled connected four-point function `connSiteCumulant4` is within a QUARTER of the free
value. This file hands it the same hypothesis with the tolerance one HALF and claims the lower
bound (must fail with a type mismatch at `huv_box_bad`). The bent hypothesis is on `ymExpect4D`
through `connSiteCumulant4`.

The first form of this file left the hypothesis `hsc` of the `..._of_simplyConnected` form out, so
that the next argument fell into its place (Lean refused the arity, not a claim), and it did not
open the namespaces of `killingRatio`, `cube4` and `idxSite`. Rewritten 2026-11-21.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagOSDatum
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.ContinuumUrsell4NonVanishing4D Aperanton.NonGaussianUrsell4Bridge4D
open Aperanton.SuzukiEMTAndNonTrivial4D Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SchwingerCauchyAndComputedMask4D
open Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVPlanarSquareCumulantDischarge4D

theorem forged2_box_hypothesis_at_one_half
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (s₀ : ℕ) {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (huv_box_bad : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        |(canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 4 *
            connSiteCumulant4 G L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField L.carrier.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| ≤
          (1 / 2 : ℝ) *
            (ymFreeUrsell4 (lieDimOf G L)
              (squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20)) * (g_eff m) ^ 4)) :
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ), 0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4
          (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
            (twoLoopBetaSchedule G L β_cross δβ)
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m) T₀‖ :=
  rescaled_hUrsell4_lb_of_simple L hℓ β_cross δβ K s₀ hg_floor g_eff huv_box_bad
