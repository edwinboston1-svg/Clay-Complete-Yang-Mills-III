/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D

/-!
# Forged Control 1: Sublevel `1 / 75` Bent to `10` in `CSFH2b`

Countermodel: above the `1 / 75` contraction threshold, `swapDefect4D` need not contract along
dyadic doublings (`CR2` fails).

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.Klitys
open Aperanton.DefectCurvatureSlopeBound4D
open Aperanton.ColdSublevelSuperExpSlopeAndFeynmanHellmann4D

example (L₀ : IsCompactConnectedSimpleLieGroup SU2Group)
    {β : ℝ} (hβ : 0 < β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hsub_bad : swapDefect4D SU2Group L₀.carrier.wilsonPlaq β N₀ ≤ 10) :
    Tendsto (fun m : ℕ ↦ max (defectSlope L₀.carrier.wilsonPlaq β (2 ^ m * N₀)) 0)
      atTop (𝓝 0) :=
  tendsto_cold_sublevel_dyadic_defectSlope_posPart_zero SU2Group L₀
    (β := β) hβ (N₀ := N₀) hN₀ hsub_bad
