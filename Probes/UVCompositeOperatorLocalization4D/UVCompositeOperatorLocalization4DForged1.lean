/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVCompositeOperatorLocalization4D

/-!
# Forged Probe 1: Non-Strict Separation `0 ≤ δ` Where `0 < δ` Is Required (`LEAN_RC=1`)

Hands `hδ_bad : 0 ≤ δ` to `(rescaled_hoffB_linear_factorial_of_simple ...).2 k` where `0 < δ` is
required (coincidence diagonal `δ = 0` singularity; must fail with a type mismatch at `hδ_bad`).
-/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D

theorem forged1_nonpos_delta_shell_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf C_ann δ_uv : ℝ} (hℓ : 0 < ℓ_conf) (hC_ann : 1 ≤ C_ann)
    (huv_pos : 0 < δ_uv) (huv_le1 : δ_uv ≤ 1)
    {M₀ : ℕ} [NeZero M₀] {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (β_lat : ℕ → ℝ)
    (hann_uv : ∀ (k : ℕ), 2 ≤ k → ∃ C_span : ℝ,
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₀ m ≤ δ_uv / 16 →
        ymExpect4D G L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
            (fun U ↦ |annulusCondCentred G L.carrier.wilsonPlaq (β_lat m)
              (twoLoopTorusSide M₀ K m) R
              (plaqCubeCellField L.carrier.wilsonPlaq) 0 U| ^ k) ≤
          (killingRatio L * C_ann) ^ k * (Nat.factorial k : ℝ) * ((R : ℝ)⁻¹) ^ (4 * k) +
            C_span * Real.exp (-(kappaBanachUV * (R : ℝ))))
    (k : ℕ) {δ : ℝ} (hδ_bad : 0 ≤ δ) :
    let C_lin := 2 * ((24 : ℝ) ^ 4 * C_ann) * (1 + δ_uv ^ (-7 : ℤ))
    ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
      |siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))
        (twoLoopSpacing ℓ_conf M₀ m)
        (rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
          (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
        C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
  (rescaled_hoffB_linear_factorial_of_simple L hℓ hC_ann huv_pos huv_le1
    hK_top β_lat hann_uv).2 k hδ_bad
