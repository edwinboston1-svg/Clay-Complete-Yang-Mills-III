/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NeutralDefectLevelSplitAndLandauSlope4D

/-!
# Forged Control 4: Constant Flux Ceiling `1 / 3000` Bent to `8` in `NDLS4a`

Countermodel: on `SU2Group` (`|SU2Twists| = 8`), `fluxSum ≤ 8` is automatic (`CB5`: `1 + fluxSum ≤
8`), which if admissible in `NDLS4a` would allow `swapDefect4D` to jump past `1 / 75` even when
`neutralSlope` is small.

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CentreFluxSwapSplit4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.NeutralDefectLevelSplitAndLandauSlope4D

example (L₀ : IsCompactConnectedSimpleLieGroup SU2Group)
    {A : Type} [AddCommGroup A] [Fintype A]
    {N : ℕ} [NeZero N] {K : ℝ} (hK : 0 < K)
    {τ : A → Fin 4 → SU2Group} {η : A → Fin 3 → ℝ}
    (hτ0 : τ 0 = 1)
    (hτc_all : ∀ a ν, τ a ν ∈ Subgroup.center SU2Group)
    (hρ : ∀ a (b : Fin 3), L₀.carrier.rep.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin L₀.repDim) (Fin L₀.repDim) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b)
    (hslope_neut : ∀ b : ℝ, lastColdOf SU2Group L₀ N ≤ b →
      neutralDefect SU2Group L₀.carrier.wilsonPlaq b N τ ≤ 19 / 1500 →
      neutralSlope SU2Group L₀.carrier.wilsonPlaq b N τ ≤ K)
    (hflux_bad : ∀ b : ℝ, lastColdOf SU2Group L₀ N ≤ b →
      neutralDefect SU2Group L₀.carrier.wilsonPlaq b N τ ≤ 19 / 1500 →
      fluxSum SU2Group L₀.carrier.wilsonPlaq b (boxHalf4D N) τ ≤ 8) :
    lastColdOf SU2Group L₀ N + 1 / (6000 * K) ≤ lastColdOf SU2Group L₀ (2 * N) :=
  lastColdOf_double_of_neutralSlope_and_const_flux SU2Group L₀ (A := A) (N := N) (K := K) hK
    hτ0 hτc_all hρ hη hmul hslope_neut hflux_bad
