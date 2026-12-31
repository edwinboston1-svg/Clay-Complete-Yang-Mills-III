/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientContinuumUniversality4D

/-!
# Control `Forged2` for `Aperanton.QuotientContinuumUniversality4D`

Bends the scale positivity hypothesis `0 < ρ` of `cover_uv_bounds_of_rescaled_Z_sc` to
`hρ_bad : 0 ≤ ρ` (at `ρ = 0`, `ρ ^ 2 * v₀ = 0` and `ρ ^ 4 * δ4 = 0`, destroying both `hv_floor`
and `hUrsell4_lb`). Lean must refuse `hρ_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientContinuumUniversality4DForged2

open Aperanton Aperanton.ClayMillenniumSpec4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.QuotientContinuumUniversality4D

theorem forged2_cover_uv_bounds_with_nonneg_rho
    {G_sc : Type*}
    [iG : Group G_sc] [iT : TopologicalSpace G_sc] [iTG : IsTopologicalGroup G_sc]
    [iC : CompactSpace G_sc] [iH : T2Space G_sc] [iS : SecondCountableTopology G_sc]
    [iM : MeasurableSpace G_sc] [iB : BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (N_lat : ℕ → ℕ) [iN : ∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_sc Z_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (ρ : ℝ) (hρ_bad : 0 ≤ ρ) (m : ℕ) (T : SeparatedTestQuadruple4D) :
    ursellCumulant4
        (faithfulRescaledCubeFam F_sc N_lat a_lat β_sc (fun j ↦ ρ * Z_sc j) m) T =
      ((ρ : ℂ) ^ 4) *
        ursellCumulant4 (faithfulRescaledCubeFam F_sc N_lat a_lat β_sc Z_sc m) T :=
  (@cover_uv_bounds_of_rescaled_Z_sc G_sc iG iT iTG iC iH iS iM iB d_sc
    F_sc N_lat iN a_lat β_sc Z_sc K ρ hρ_bad).2.2.1 m T

end Aperanton.QuotientContinuumUniversality4DForged2
