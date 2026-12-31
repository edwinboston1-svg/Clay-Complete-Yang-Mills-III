/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExteriorBandChessboardCutoff4D

/-!
# Forged Control 4: Rough Fraction `η₀ > 0` Bent to `η₀ ≥ 0` in `EBC5`

Countermodel: at `η₀ = 0`, division by `0` makes `extBandCutoff ≡ unitRamp 0 = 1`? No — wait: in
`EBC4`, `η₀ = 0` makes `exp(- β * (0 * ε_sf / 48) * K) = 1`, while at `η₀ = -1 < 0` (`hη_bad :
-1 ≤ η₀`), `1 - extBandCutoff` can equal `1` or in `EBC5` `η₀ = -1` sets `η₀ * ε_sf < 0` so
`unitRamp(sum / neg) = 1` or at `ε_sf < 0` `smoothPlaqRoughDeficit > 0` makes the ratio negative!
Even cleaner: bend `hc_mgf` or bend `hR1 : 1 ≤ R` or bend `6 * R + 6 ≤ M` to `2 * R ≤ M` in `EBC5`!
Countermodel for `2 * R ≤ M`: `M = 6`, `R = 2`, `k = 1` gives `r_in + 2 = 2 + 1 + 1 + 2 = 6 > 3 =
M / 2`, so `extBandPlaqs 6 4 7 = ∅`, `card = 0`, `extBandCutoff = unitRamp (0 / 0) = 1`? No: let's
bend `0 < η₀` in `extBandCutoff_eq_zero_of_rough_density` to `η₀ ≤ 0` (`η₀ = -1` gives negative
denominator, so `arg ≤ 0` and `extBandCutoff = unitRamp arg = 1 ≠ 0`!).

## What this file does not prove

Verification probe / control only; proves no new mathematical claims.
-/

set_option autoImplicit false

open Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Peristrophe
open Aperanton.CompactSimpleGaugeData4D Aperanton.CarrierSmallBallRate4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.ExteriorBandChessboardCutoff4D

example (F : FaithfulGaugeCarrier SU2Group 2) {η₀ : ℝ} (hη_bad : η₀ ≤ 0)
    (hcard : 0 < (extBandPlaqs 12 2 5).card)
    (U : Link4D (cube4 12) → SU2Group)
    (hrough : η₀ * (1 : ℝ) * ((extBandPlaqs 12 2 5).card : ℝ) ≤
      ∑ p ∈ extBandPlaqs 12 2 5, smoothPlaqRoughDeficit F 1 p U) :
    extBandCutoff F 1 η₀ 12 2 5 U = 0 :=
  extBandCutoff_eq_zero_of_rough_density F (ε_sf := 1) (η₀ := η₀)
    zero_lt_one hη_bad (M := 12) (r_in := 2) (r_out := 5) hcard U hrough
