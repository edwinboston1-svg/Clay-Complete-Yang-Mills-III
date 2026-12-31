/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVPropagatorAndAnisotropySymanzik4D

/-!
# Forged Probe 4: A Datum with `pi1Order = 2` Where `pi1Order = 1` Is Asked (`LEAN_RC=1`)

Hands `rescaled_hrot_of_simplyConnected` the hypothesis `hsc_bad : L.quotientDatum.pi1Order = 2`
in the place of `hsc : L.quotientDatum.pi1Order = 1` and claims its conclusion (must fail with a
type mismatch at `hsc_bad`).

The first form of this file left `hsc` out, so that `hℓ` fell into its place: Lean refused the
arity, not a claim. Rewritten 2026-11-21. The theorem only returns `hsc` as a conjunct, so this
control tests the statement as written and nothing about topology (the module's header says so).
-/

set_option autoImplicit false

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D

-- Forged4: hands `pi1Order = 2` to `rescaled_hrot_of_simplyConnected`, which asks `pi1Order = 1`
-- (must fail typecheck with `LEAN_RC=1`, a type mismatch at `hsc_bad`).
theorem forged4_pi1Order_two
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hsc_bad : L.quotientDatum.pi1Order = 2)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (hsym_ge2 : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_F : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let β_m := twoLoopBetaSchedule G L β_cross δβ m
        let φ_m := rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
          β_m (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger L.carrier.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1 -
          o4HaarIsoSchwinger L.carrier.wilsonPlaq β_m (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k
            F_s.1‖ ≤
          C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) :
    L.quotientDatum.pi1Order = 1 ∧
    ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0) :=
  rescaled_hrot_of_simplyConnected L hsc_bad hℓ β_cross δβ K hsym_ge2
